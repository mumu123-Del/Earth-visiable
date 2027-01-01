(* ========================================================================= *)
(* Unit ns_pf_wavecurl: the linear wave bounds of the Sections 6-9           *)
(* construction, Proposition 9.1 (NS_PROP_9_1, fragment g29).  F0 (every     *)
(* wave is a curl, NS_PF_WAVE_CURL) is in ns_pf_wavecurl_f0.ml; F1 / F2      *)
(* (Lemma 9.2) are in ns_pf_wave_int_f1.ml and ns_pf_wave_int.ml.            *)
(*                                                                           *)
(* Fragment g0: header.  P9.1 continues from fragment g14 on.                *)
(* ========================================================================= *)

(* The first part of this unit (fragments g1-g13; it loads the F0 file,      *)
(* the phase unit, the Lemma 7.7 file and state_p81).                        *)
needs "src/ns_pf_wavecurl_p91a.ml";;

(* The wave layer of Lemma 9.8: physical jets of wave fields                 *)
(* (NS_PF_SB_WAVE_PHYS), cut-class jets (NS_PF_SB_WCUT_JETS_GEN), the base   *)
(* jets (ns_pf_sb_basejets.ml) and the label-constant bound LCONST_ALL.      *)
needs "src/ns_pf_stagebounds_wave.ml";;

(* The tail flatness of P9.1 (unit ns_pf_wavecurl_flat): the envelope        *)
(* ns_pf_wcf_ptail and NS_PF_WCF_TAIL_FLAT.                                  *)
needs "src/ns_pf_wavecurl_flat.ml";;

prioritize_real();;

type_invention_error := true;;

print_string "NS_PF_WC_G0_LOADED\n";;

(* ========================================================================= *)
(* Fragment g14: the linearized residual of a curl wave field (Proposition  *)
(* 9.1, part P2).  Wave-field algebra (sums, multiples, exponent shift; the *)
(* copies NS_PF_WC_WAVE_TERM_ADD / _CMUL / LABS_AT_FINITE are renamed from   *)
(* NS_PF_S1_WAVE_TERM_ADD / _CMUL of ns_pf_step1.ml and                      *)
(* NS_PF_CORE_LABS_AT_FINITE of ns_pf_cycle_core.ml), and the                *)
(* physical identity: the linearized residual about the base flow of the    *)
(* velocity gcurl(wave_pot D) and pressure wave_pr Pi is the wave field of   *)
(* lu(vamp D) + lp(Pi) + eps vamp(vamp(vamp D)) at exponent 2A + 1/2.       *)
(* ========================================================================= *)

let NS_PF_WC_WAVE_TERM_ADD = prove
 (`!Phi (a:num->complex) b (x:real^3).
     ns_wave_term Phi (\i. a i + b i) x = ns_wave_term Phi a x + ns_wave_term Phi b x`,
  REWRITE_TAC[ns_wave_term; ns_cyl2cart; VECTOR_3; COMPLEX_ADD_RDISTRIB; RE_ADD] THEN
  VECTOR_ARITH_TAC);;

let NS_PF_WC_WAVE_TERM_CMUL = prove
 (`!Phi k (a:num->complex) (x:real^3).
     ns_wave_term Phi (\i. Cx k * a i) x = k % ns_wave_term Phi a x`,
  REWRITE_TAC[ns_wave_term; ns_cyl2cart; VECTOR_3; GSYM COMPLEX_MUL_ASSOC; RE_MUL_CX] THEN
  VECTOR_ARITH_TAC);;

let NS_PF_WC_LABS_AT_FINITE = prove
 (`!(c:ns69ctx) (g:ns69geo) (z:real^(3,1)finite_sum) (y:real^2).
     ns69_fixed c /\ 1 <= ns69g_n0 g ==> FINITE (ns_labs_at c g z y)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ASM_CASES_TAC `drop(sndcart (z:real^(3,1)finite_sum)) < &1` THENL
   [ASM_CASES_TAC `&0 < ns_qq (ns69_h c) z` THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{lab | lab IN ns_labels c g /\ ns_qq (ns69_h c) z / &8 < ns_bQ (ns_lband lab)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_SB_LABELS_NEAR_FINITE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_PF_SB_LABS_AT_NEAR THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:num#(int#int#int)#bool->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; SUBSET; NOT_IN_EMPTY; ns_labs_at; IN_ELIM_THM; ns_Edom] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_SIMP_TAC[NS_PF_SB_LPT2_LDOM] THEN
    MP_TAC(SPEC `ns_lband lab` NS_PF_LABELS_BQ_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:num#(int#int#int)#bool->bool` THEN
  REWRITE_TAC[FINITE_EMPTY; SUBSET; NOT_IN_EMPTY; ns_labs_at; IN_ELIM_THM; ns_Edom] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
  REWRITE_TAC[ns_ldom; IN_ELIM_THM; ns_cdom; ns_lpt2; FSTCART_PASTECART; ns_chart; ns_mer; VECTOR_3] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `&0 < (&1 - drop(sndcart (z:real^(3,1)finite_sum))) / ns_bQ (ns_lband lab)` THEN
  SIMP_TAC[REAL_LT_RDIV_EQ; NS_PF_LABELS_BQ_POS] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_WC_WAVE_FIELD_ADD = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) e
    (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) f2 z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs
     ==> ns_wave_field c g us Hs e (\lab m i p. f1 lab m i p + f2 lab m i p) z y =
         ns_wave_field c g us Hs e f1 z y + ns_wave_field c g us Hs e f2 z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_field; NS_PF_WC_WAVE_TERM_ADD] THEN
  ASM_SIMP_TAC[NS_PF_WC_LABS_AT_FINITE; VSUM_ADD; VECTOR_ADD_LDISTRIB]);;

(* Exponent shift: Q^(-e1) a = Q^(-e2) (Q^(e2 - e1) a).                     *)
let NS_PF_WC_WAVE_FIELD_RESCALE = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) e1 e2
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) z y.
     ns_wave_field c g us Hs e1 f z y =
     ns_wave_field c g us Hs e2 (\lab m i p. Cx(ns_bQ (ns_lband lab) rpow (e2 - e1)) * f lab m i p) z y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wave_field; NS_PF_WC_WAVE_TERM_CMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  REWRITE_TAC[VSUM_LMUL; VECTOR_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPEC `ns_lband lab` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* A physical field smooth on {t < 1}, lifted along the first slot.        *)
let NS_PF_WC_SMOOTH_LIFT_FST = prove
 (`!S (u:real^(3,1)finite_sum->real^N).
     open S /\ (!w:real^((3,1)finite_sum,2)finite_sum. w IN S ==> drop(sndcart(fstcart w)) < &1) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} u
     ==> smooth_map_on S (\w. u (fstcart w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. (u:real^(3,1)finite_sum->real^N) (fstcart w)) = u o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ASM_SIMP_TAC[NS_PF_SB_OPEN_T1; NS_PF_SB_SMOOTH_FSTCART] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

(* The physical linearized residual about the base flow.                    *)
let NS_PF_WC_PHYS_GLIN_RES = prove
 (`!(c:ns69ctx) (W:real^(3,1)finite_sum->real^2->real^3) (Pw:real^(3,1)finite_sum->real^2->real^1) S z.
     ns69_fixed c /\ open S /\
     (!w:real^((3,1)finite_sum,2)finite_sum. w IN S ==> drop(sndcart(fstcart w)) < &1) /\
     smooth_map_on S (\w. W (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. Pw (fstcart w) (sndcart w)) /\
     &0 < ns_rr2 z /\ pastecart z (ns_yph (ns69_h c) (ns_mer z)) IN S
     ==> ns_phys (ns69_h c) (\z y. ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z) W Pw z y) z =
         ns_pf_wc_lopu c (ns_phys (ns69_h c) W) z - ns_laplacian (ns_phys (ns69_h c) W) z +
         ns_grad (ns_phys (ns69_h c) Pw) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `c:ns69ctx` NS_PF_SB_BASE_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `c:ns69ctx` NS_PF_SB_UB_SMOOTH) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on S (\w:real^((3,1)finite_sum,2)finite_sum. ns69_uB c (fstcart w)) /\
                smooth_map_on S (\w:real^((3,1)finite_sum,2)finite_sum. ns69_pB c (fstcart w))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_WC_SMOOTH_LIFT_FST THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on S (\w:real^((3,1)finite_sum,2)finite_sum. ns69_uB c (fstcart w) + W (fstcart w) (sndcart w)) /\
    smooth_map_on S (\w:real^((3,1)finite_sum,2)finite_sum. ns69_pB c (fstcart w) + Pw (fstcart w) (sndcart w))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  (* the bridges *)
  SUBGOAL_THEN `ns_phys (ns69_h c) (\z y. ns69_uB c z + (W:real^(3,1)finite_sum->real^2->real^3) z y) =
                  (\z. ns69_uB c z + ns_phys (ns69_h c) W z) /\
                ns_phys (ns69_h c) (\z y. ns69_pB c z + (Pw:real^(3,1)finite_sum->real^2->real^1) z y) =
                  (\z. ns69_pB c z + ns_phys (ns69_h c) Pw z) /\
                ns_phys (ns69_h c) (\z:real^(3,1)finite_sum. \y:real^2. ns69_uB c z) = ns69_uB c /\
                ns_phys (ns69_h c) (\z:real^(3,1)finite_sum. \y:real^2. ns69_pB c z) = ns69_pB c`
  ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_phys]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `\z:real^(3,1)finite_sum. \y:real^2. ns69_uB c z + W z y`;
                 `\z:real^(3,1)finite_sum. \y:real^2. ns69_pB c z + Pw z y`; `S:real^((3,1)finite_sum,2)finite_sum->bool`;
                 `z:real^(3,1)finite_sum`] NS_PF_GRAPH_BRIDGE_RESIDUAL_ON) THEN
  MP_TAC(ISPECL [`ns69_h c`; `\z:real^(3,1)finite_sum. \y:real^2. ns69_uB c z`;
                 `\z:real^(3,1)finite_sum. \y:real^2. ns69_pB c z`; `S:real^((3,1)finite_sum,2)finite_sum->bool`;
                 `z:real^(3,1)finite_sum`] NS_PF_GRAPH_BRIDGE_RESIDUAL_ON) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. partial_derivative j (ns_phys (ns69_h c) (W:real^(3,1)finite_sum->real^2->real^3)) z =
        ns_phys (ns69_h c) (ns_gpartial (ns69_h c) j W) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_phys (ns69_h c) (ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z) W Pw) z =
    ns_phys (ns69_h c) (ns_gresidual (ns69_h c) (\z y. ns69_uB c z + W z y) (\z y. ns69_pB c z + Pw z y)) z -
    ns_phys (ns69_h c) (ns_gresidual (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)) z -
    vsum(1..3) (\j. ns_phys (ns69_h c) W z$j % ns_phys (ns69_h c) (ns_gpartial (ns69_h c) j W) z)`
  SUBST1_TAC THENL [REWRITE_TAC[ns_phys; ns_glin]; ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th -> is_forall (concl th) &&
     can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_gpartial")) (concl th))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
     can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_gresidual")) (concl th) &&
     is_eq (concl th)))) THEN
  ABBREV_TAC `U0 = {x:real^(3,1)finite_sum | &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN S}` THEN
  SUBGOAL_THEN `open (U0:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN MATCH_MP_TAC NS_PF_GRAPH_OPEN_GRAPH_PRE THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN U0` ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(U0:real^(3,1)finite_sum->bool) SUBSET {x:real^(3,1)finite_sum | drop(sndcart x) < &1}`
  ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:real^(3,1)finite_sum` THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart x (ns_yph (ns69_h c) (ns_mer x)):real^((3,1)finite_sum,2)finite_sum` o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `drop`)) (concl th))) THEN
    REWRITE_TAC[FSTCART_PASTECART] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`U0:real^(3,1)finite_sum->bool`; `ns69_uB c`;
                 `ns_phys (ns69_h c) (W:real^(3,1)finite_sum->real^2->real^3)`;
                 `ns69_pB c`; `ns_phys (ns69_h c) (Pw:real^(3,1)finite_sum->real^2->real^1)`;
                 `z:real^(3,1)finite_sum`] NS_PF_WC_RES_LIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^(3,1)finite_sum | drop(sndcart x) < &1}` THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "U0" THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_SMOOTH_ON THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^(3,1)finite_sum | drop(sndcart x) < &1}` THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "U0" THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_SMOOTH_ON THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ns_pf_wc_lopu] THEN VECTOR_ARITH_TAC]);;

(* The viscous term: the Laplacian of the physical curl wave is minus the  *)
(* physical wave field of the third velocity amplitude at exponent A + 1.  *)
let NS_PF_WC_VISC_WAVE = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a0 a1 a2 (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) qb.
     ns69_setup c g us /\ FINITE Hs /\ ~(&0 IN Hs) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) a0 (\lab. (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) a1 (\lab. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) a2 (\lab. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i)) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) qb
     ==> ns_laplacian (ns_phys (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)))) z =
         --(ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c) + &1) (\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i p) lab m i p)) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ns69_setup c g us` THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ns69_setup] th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system];
      UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC];
    ALL_TAC] THEN
  (* the lifted identities on the lifted domain *)
  SUBGOAL_THEN
   `!w:real^((3,1)finite_sum,2)finite_sum. w IN {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}
        ==> ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)) (fstcart w) (sndcart w) = ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) (fstcart w) (sndcart w) /\
            ns_gcurl (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p)) (fstcart w) (sndcart w) = ns_wave_field c g us Hs (ns_aexp (ns69_h c) + &1 / &2) (\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i p) (fstcart w) (sndcart w) /\
            ns_gcurl (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c) + &1 / &2) (\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i p)) (fstcart w) (sndcart w) = ns_wave_field c g us Hs (ns_aexp (ns69_h c) + &1) (\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i p) lab m i p) (fstcart w) (sndcart w)`
  (LABEL_TAC "curls") THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `drop(sndcart(fstcart(w:real^((3,1)finite_sum,2)finite_sum))) < &1` ASSUME_TAC THENL
     [UNDISCH_TAC `fstcart(w:real^((3,1)finite_sum,2)finite_sum) IN ns_local_domain (ns69_h c) qb` THEN
      SIMP_TAC[ns_local_domain; IN_ELIM_THM];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ns_wave_pot] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_WC_WAVE_CURL_GEN) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`Hs:int->bool`; `ns_aexp (ns69_h c) - &1 / &2`; `(D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`;
                                  `fstcart(w:real^((3,1)finite_sum,2)finite_sum)`; `sndcart(w:real^((3,1)finite_sum,2)finite_sum)`]) THEN
      ASM_REWRITE_TAC[REAL_ARITH `(x - &1 / &2) + &1 / &2 = x`] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
      REPEAT STRIP_TAC THEN EXISTS_TAC `a0:real` THEN RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN ASM_SIMP_TAC[ETA_AX];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_WC_WAVE_CURL_GEN) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`Hs:int->bool`; `ns_aexp (ns69_h c)`; `(\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p)`;
                                  `fstcart(w:real^((3,1)finite_sum,2)finite_sum)`; `sndcart(w:real^((3,1)finite_sum,2)finite_sum)`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
      REPEAT STRIP_TAC THEN EXISTS_TAC `a1:real` THEN RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN ASM_SIMP_TAC[ETA_AX];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_WC_WAVE_CURL_GEN) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`Hs:int->bool`; `ns_aexp (ns69_h c) + &1 / &2`; `(\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i p)`;
                                  `fstcart(w:real^((3,1)finite_sum,2)finite_sum)`; `sndcart(w:real^((3,1)finite_sum,2)finite_sum)`]) THEN
      ASM_REWRITE_TAC[REAL_ARITH `(x + &1 / &2) + &1 / &2 = x + &1`] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
      REPEAT STRIP_TAC THEN EXISTS_TAC `a2:real` THEN RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  (* joint smoothness of the three wave fields on the lifted domain *)
  SUBGOAL_THEN
   `smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb} (\w:real^((3,1)finite_sum,2)finite_sum. ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (fstcart w) (sndcart w)) /\
    smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb} (\w:real^((3,1)finite_sum,2)finite_sum. ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) (fstcart w) (sndcart w)) /\
    smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb} (\w:real^((3,1)finite_sum,2)finite_sum. ns_wave_field c g us Hs (ns_aexp (ns69_h c) + &1 / &2) (\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i p) (fstcart w) (sndcart w))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_wave_pot] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`] THENL
     [EXISTS_TAC `a0:real`; EXISTS_TAC `a1:real`; EXISTS_TAC `a2:real`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `open ({w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb})` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_OPEN_LIFT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `U0 = {x:real^(3,1)finite_sum | &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}}` THEN
  SUBGOAL_THEN `open (U0:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN MATCH_MP_TAC NS_PF_GRAPH_OPEN_GRAPH_PRE THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN U0` ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^(3,1)finite_sum. x IN U0
                  ==> &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}`
  ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  (* smoothness of the physical fields on U0 *)
  SUBGOAL_THEN
   `smooth_map_on U0 (ns_phys (ns69_h c) (ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex))) /\
    smooth_map_on U0 (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p))) /\
    smooth_map_on U0 (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c) + &1 / &2) (\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i p)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_SMOOTH_ON THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the physical velocity is a curl and equals the physical wave field of AA on U0 *)
  SUBGOAL_THEN
   `!x. x IN U0
        ==> ns_phys (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex))) x =
            ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p)) x /\
            ns_phys (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex))) x =
            ns_curl (ns_phys (ns69_h c) (ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex))) x /\
            ns_curl (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p))) x = ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c) + &1 / &2) (\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i p)) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^(3,1)finite_sum` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `U0:real^(3,1)finite_sum->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "curls" (MP_TAC o SPEC `pastecart x (ns_yph (ns69_h c) (ns_mer x)):real^((3,1)finite_sum,2)finite_sum`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[ns_phys];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_GRAPH_BRIDGE_CURL_AT THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`ns69_h c`; `ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p)`; `x:real^(3,1)finite_sum`] NS_PF_GRAPH_BRIDGE_CURL_AT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ns_phys]]];
    ALL_TAC] THEN
  (* the Laplacian is minus the double curl *)
  MP_TAC(ISPECL [`U0:real^(3,1)finite_sum->bool`;
                 `ns_phys (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)))`;
                 `ns_phys (ns69_h c) (ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex))`; `z:real^(3,1)finite_sum`] NS_PF_WC_LAP_CURLCURL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p))` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `xx:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(xx:real^(3,1)finite_sum) IN U0`) o
        SPEC `xx:real^(3,1)finite_sum` o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_curl")) (concl th))) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]);
      X_GEN_TAC `xx:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(xx:real^(3,1)finite_sum) IN U0`) o
        SPEC `xx:real^(3,1)finite_sum` o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_curl")) (concl th))) THEN
      DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT1(CONJUNCT2 th)))];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS `ns_curl (ns_curl (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p)))) z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_CURL_LOCAL THEN EXISTS_TAC `U0:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y1:real^(3,1)finite_sum` THEN DISCH_TAC THEN MATCH_MP_TAC NS_CURL_LOCAL THEN
    EXISTS_TAC `U0:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y2:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(y2:real^(3,1)finite_sum) IN U0`) o
      SPEC `y2:real^(3,1)finite_sum` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_curl")) (concl th))) THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ns_curl (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c) + &1 / &2) (\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i p))) z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_CURL_LOCAL THEN EXISTS_TAC `U0:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y2:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(y2:real^(3,1)finite_sum) IN U0`) o
      SPEC `y2:real^(3,1)finite_sum` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_curl")) (concl th))) THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
    ALL_TAC] THEN
  USE_THEN "curls" (MP_TAC o SPEC `pastecart z (ns_yph (ns69_h c) (ns_mer z)):real^((3,1)finite_sum,2)finite_sum`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_wave_field c g us Hs (ns_aexp (ns69_h c) + &1 / &2) (\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i p)`; `z:real^(3,1)finite_sum`] NS_PF_GRAPH_BRIDGE_CURL_AT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ns_phys]]);;

(* Part P2: the physical linearized residual about the base flow of the      *)
(* curl wave gcurl(wave_pot D) with pressure wave_pr Pi is the physical wave *)
(* field of lu(vamp D) + lp(Pi) + eps vamp^3 D at exponent 2A + 1/2.        *)
let NS_PF_WC_GLIN_PHYS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a0 a1 a2 ap (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) qb.
     ns69_setup c g us /\ FINITE Hs /\ ~(&0 IN Hs) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) a0 (\lab. (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) a1 (\lab. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) a2 (\lab. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i)) /\
     (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) ap (\lab. (Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m)) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) qb
     ==> ns_phys (ns69_h c) (\z y. ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex))) (ns_wave_pr c g us Hs (Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)) z y) z =
         ns_phys (ns69_h c) (ns_wave_field c g us Hs (&2 * (ns_aexp (ns69_h c)) + &1 / &2) (\lab m i p. ns_pf_wc_lu c g us lab m (\i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) i p + ns_pf_wc_lp c g us lab m ((Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m) i p + Cx(ns_beps (ns69_h c) (ns_lband lab)) * ns_vamp c g us (\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i p) lab m i p)) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ns69_setup c g us` THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ns69_setup] th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system];
      UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL
   [UNDISCH_TAC `(z:real^(3,1)finite_sum) IN ns_local_domain (ns69_h c) qb` THEN
    SIMP_TAC[ns_local_domain; IN_ELIM_THM];
    ALL_TAC] THEN
  (* the velocity is the wave field of vamp D on the lifted domain *)
  SUBGOAL_THEN
   `!w:real^((3,1)finite_sum,2)finite_sum. w IN {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}
        ==> ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)) (fstcart w) (sndcart w) = ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) (fstcart w) (sndcart w)`
  (LABEL_TAC "vel") THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_wave_pot] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_WC_WAVE_CURL_GEN) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`Hs:int->bool`; `(ns_aexp (ns69_h c)) - &1 / &2`; `(D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`;
                                `fstcart(w:real^((3,1)finite_sum,2)finite_sum)`; `sndcart(w:real^((3,1)finite_sum,2)finite_sum)`]) THEN
    ASM_REWRITE_TAC[REAL_ARITH `(x - &1 / &2) + &1 / &2 = x`] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN EXISTS_TAC `a0:real` THEN ASM_SIMP_TAC[ETA_AX];
      UNDISCH_TAC `fstcart(w:real^((3,1)finite_sum,2)finite_sum) IN ns_local_domain (ns69_h c) qb` THEN
      SIMP_TAC[ns_local_domain; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb} (\w:real^((3,1)finite_sum,2)finite_sum. ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) (fstcart w) (sndcart w)) /\
                smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb} (\w:real^((3,1)finite_sum,2)finite_sum. ns_wave_pr c g us Hs (Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) (fstcart w) (sndcart w))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `a1:real`] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC NS_PF_SB_WAVE_PR_LIFT_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `ap:real`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `open ({w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb})` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_OPEN_LIFT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb} (\w:real^((3,1)finite_sum,2)finite_sum. ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)) (fstcart w) (sndcart w))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^((3,1)finite_sum,2)finite_sum. ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) (fstcart w) (sndcart w)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN USE_THEN "vel" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the residual identity *)
  MP_TAC(ISPECL [`c:ns69ctx`; `ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex))`; `ns_wave_pr c g us Hs (Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)`; `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}`; `z:real^(3,1)finite_sum`] NS_PF_WC_PHYS_GLIN_RES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN
    X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN STRIP_TAC THEN
    UNDISCH_TAC `fstcart(w:real^((3,1)finite_sum,2)finite_sum) IN ns_local_domain (ns69_h c) qb` THEN
    SIMP_TAC[ns_local_domain; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  (* the viscous part *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `a0:real`; `a1:real`; `a2:real`; `(D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`;
                 `z:real^(3,1)finite_sum`; `qb:real`] NS_PF_WC_VISC_WAVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  (* the first-order part: localize to the wave field of vamp D *)
  ABBREV_TAC `U0 = {x:real^(3,1)finite_sum | &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}}` THEN
  SUBGOAL_THEN `open (U0:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN MATCH_MP_TAC NS_PF_GRAPH_OPEN_GRAPH_PRE THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN U0` ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_wc_lopu c (ns_phys (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)))) z =
                ns_pf_wc_lopu c (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p))) z` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_LOPU_LOCAL THEN EXISTS_TAC `U0:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^(3,1)finite_sum` THEN EXPAND_TAC "U0" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[ns_phys] THEN
    USE_THEN "vel" (MP_TAC o SPEC `pastecart x (ns_yph (ns69_h c) (ns_mer x)):real^((3,1)finite_sum,2)finite_sum`) THEN
    ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `(\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p)`; `z:real^(3,1)finite_sum`; `qb:real`]
                NS_PF_WC_LOPU_WAVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `a1:real`;
                   `\lab:num#(int#int#int)#bool. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                   `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
    ASM_SIMP_TAC[ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `(Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)`; `z:real^(3,1)finite_sum`; `qb:real`]
                NS_PF_WC_GRAD_WAVE_PR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `ap:real`;
                   `\lab:num#(int#int#int)#bool. (Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                   `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
    ASM_SIMP_TAC[ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  (* the right-hand side *)
  REWRITE_TAC[ns_phys] THEN
  ASM_SIMP_TAC[NS_PF_WC_WAVE_FIELD_ADD] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `(ns_aexp (ns69_h c)) + &1`; `&2 * (ns_aexp (ns69_h c)) + &1 / &2`;
                 `(\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (\lab m i p. ns_vamp c g us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) lab m i p) lab m i p)`; `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`] NS_PF_WC_WAVE_FIELD_RESCALE) THEN
  SUBGOAL_THEN `!n. ns_bQ n rpow ((&2 * (ns_aexp (ns69_h c)) + &1 / &2) - ((ns_aexp (ns69_h c)) + &1)) = ns_beps (ns69_h c) n`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[ns_beps; ns_aexp] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_wave_field] THEN VECTOR_ARITH_TAC);;

print_string "NS_PF_WC_G14A_LOADED\n";;

(* ========================================================================= *)
(* Fragment g15: calculus of cut classes for the remainder of Prop 9.1.     *)
(* Vanishing off Omega_cut; guarded partial derivatives (the partial on the *)
(* lifted chart domain, zero off it) keep the class; label constants of     *)
(* size E^gamma; complex constants; multipliers (smooth on E+, periodic,    *)
(* descending, bounded on the window with weight 1, exponent mu) raise the  *)
(* exponent by mu.  Envelopes P are arbitrary nonnegative families.         *)
(* ========================================================================= *)

let NS_PF_WC_CUT_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p.
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\ ~(p IN ns_Omcut c g lab)
     ==> a lab p = vec 0`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP NS_PF_COV_CUT_ACCESS) THEN
  DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_SIMP_TAC[NS_PF_COV_OMCUT_SHIFT]);;

let NS_PF_WC_PD_ZERO_NEAR = prove
 (`!(f:real^M->real^N) V p j.
     open V /\ p IN V /\ (!q. q IN V ==> f q = vec 0) ==> partial_derivative j f p = vec 0`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `partial_derivative j (\q:real^M. vec 0:real^N) p` THEN CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `V:real^M->bool` THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]]);;

let NS_PF_WC_IP_ZERO_NEAR = prove
 (`!(f:real^M->real^N) V p l.
     open V /\ p IN V /\ (!q. q IN V ==> f q = vec 0) ==> iterated_partial l f p = vec 0`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `iterated_partial l (\q:real^M. vec 0:real^N) p` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `V:real^M->bool` THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST; COND_ID]]);;

(* Facts of a setup used throughout.                                         *)
let NS_PF_WC_SETUP_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ &0 < us /\
         &0 < ns69_h c /\ ns69_h c < &1 / &100 /\ open(ns_ldom(ns69_h c)) /\
         &0 < ns69g_r0 g /\ 1 <= ns69g_n0 g /\ ns_slow_partition (ns69g_sm g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC;
    UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system];
    UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC;
    UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]]);;

(* The per-label clauses of a cut class.                                     *)
let NS_PF_WC_CUT_LAB = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab.
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g
     ==> smooth_map_on (ns_ldom (ns69_h c)) (a lab) /\ smooth_map_on (ns_Edom c g lab) (a lab) /\
         ns_zper (a lab) /\ ns_cdesc c lab (a lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls_cut; ns_wcls] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let NS_PF_WC_CUT_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns_wcls_cut c g P alpha a
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))) alpha a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o MATCH_MP NS_PF_COV_WCLS_ACCESS o CONJUNCT1 o
              MATCH_MP NS_PF_COV_CUT_ACCESS));;

(* The window lies in the lifted chart domain.                               *)
let NS_PF_WC_WIN_LDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
          &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
     SUBSET ns_ldom (ns69_h c)`,
  REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_Ecl] THEN SIMP_TAC[]);;

print_string "NS_PF_WC_G15A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Guarded partial derivatives.                                              *)
(* ------------------------------------------------------------------------- *)

let ns_pf_wc_gpd = new_definition
 `ns_pf_wc_gpd (c:ns69ctx) j (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N)
               (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    if p IN ns_ldom (ns69_h c) then partial_derivative j (Fp lab) p else vec 0`;;

let NS_PF_WC_CUT_GPD = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) j.
     ns69_fixed c /\ ns_slot_system c g /\ 1 <= j /\ j <= 5 /\ ns_wcls_cut c g P alpha Fp
     ==> ns_wcls_cut c g P alpha (ns_pf_wc_gpd c j Fp)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom(ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_CUT_INTRO THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                   `lab:num#(int#int#int)#bool`] NS_PF_WC_CUT_LAB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `partial_derivative j ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab)` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ns_pf_wc_gpd];
      SUBGOAL_THEN `ns_zper (partial_derivative j ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab))`
      MP_TAC THENL [MATCH_MP_TAC NS_PF_CLASSES_ZPER_PARTIAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ns_zper; ns_pf_wc_gpd; NS_PF_CLASSES_TSHIFT_LDOM] THEN
      DISCH_TAC THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `ns_cdesc c lab (partial_derivative j ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab))`
      MP_TAC THENL [MATCH_MP_TAC NS_PF_WC_CDESC_PARTIAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ns_cdesc; ns_pf_wc_gpd; NS_PF_CLASSES_TSHIFT_LDOM] THEN
      DISCH_TAC THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[ns_pf_wc_gpd] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                     `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                     `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_COV_CUT_ZERO_NEAR) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC NS_PF_WC_PD_ZERO_NEAR THEN EXISTS_TAC `V:real^(3,2)finite_sum->bool` THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
    EXISTS_TAC `\lab:num#(int#int#int)#bool. ns_ldom(ns69_h c)` THEN
    EXISTS_TAC `\lab:num#(int#int#int)#bool.
                  partial_derivative j ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_REWRITE_TAC[NS_PF_WC_WIN_LDOM] THEN
      SIMP_TAC[ns_pf_wc_gpd];
      MATCH_MP_TAC NS_PF_CLASSES_WB_PARTIAL THEN
      REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2] THEN
      REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC; ASM_ARITH_TAC; MATCH_MP_TAC NS_PF_WC_CUT_WB THEN ASM_REWRITE_TAC[]]]]);;

print_string "NS_PF_WC_G15B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Constants, sums and differences.                                          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_CUT_RCMUL = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha gamma K (r:num#(int#int#int)#bool->real)
    (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\
     (!lab. lab IN ns_labels c g ==> abs(r lab) <= K * ns_beps (ns69_h c) (ns_lband lab) rpow gamma) /\
     ns_wcls_cut c g P alpha Fp
     ==> ns_wcls_cut c g P (alpha + gamma) (\lab p. r lab % Fp lab p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  MATCH_MP_TAC NS_PF_COV_CUT_INTRO THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                   `lab:num#(int#int#int)#bool`] NS_PF_WC_CUT_LAB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC NS_PF_CLASSES_ZPER_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
      UNDISCH_TAC `ns_cdesc c lab ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab)` THEN
      REWRITE_TAC[ns_cdesc] THEN SIMP_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                     `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                     `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_WC_CUT_ZERO) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[VECTOR_MUL_RZERO]];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`]
           NS_PF_WC_WDOM_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_CLASSES_WB_CMUL THEN
    MAP_EVERY EXISTS_TAC [`\lab:num#(int#int#int)#bool. {p | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}`;
                          `K:real`] THEN
    ASM_SIMP_TAC[NS_PF_WC_CUT_WB] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_COV_ULAB) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_COV_ULAB_SMOOTH THEN
      X_GEN_TAC `j:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                     `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                     `j:num#(int#int#int)#bool`] NS_PF_WC_CUT_LAB) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[]]]);;

let NS_PF_WC_CUT_CCONST = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha (z:complex)
    (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\ ns_wcls_cut c g P alpha Fp
     ==> ns_wcls_cut c g P alpha (\lab p. z * Fp lab p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  MATCH_MP_TAC NS_PF_COV_CUT_INTRO THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                   `lab:num#(int#int#int)#bool`] NS_PF_WC_CUT_LAB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_CMUL_SMOOTH THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; ETA_AX];
      MP_TAC(ISPECL [`( * ):complex->complex->complex`; `\p:real^(3,2)finite_sum. z:complex`;
                     `(Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`]
             NS_PF_CLASSES_ZPER_BILINEAR) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[ns_zper];
      UNDISCH_TAC `ns_cdesc c lab ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab)` THEN
      REWRITE_TAC[ns_cdesc] THEN SIMP_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                     `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                     `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_WC_CUT_ZERO) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`]
           NS_PF_WC_WDOM_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_COV_WB_CCONST THEN
    EXISTS_TAC `\lab:num#(int#int#int)#bool. {p | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}` THEN
    ASM_SIMP_TAC[NS_PF_WC_CUT_WB] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_COV_ULAB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_COV_ULAB_SMOOTH THEN
    X_GEN_TAC `j:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                   `j:num#(int#int#int)#bool`] NS_PF_WC_CUT_LAB) THEN
    ASM_SIMP_TAC[]]);;

let NS_PF_WC_CUT_ADD2 = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\
     ns_wcls_cut c g P alpha a /\ ns_wcls_cut c g P alpha b
     ==> ns_wcls_cut c g P alpha (\lab p. a lab p + b lab p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_CUT_ADD THEN ASM_REWRITE_TAC[]);;

let NS_PF_WC_CUT_MONO = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\ beta <= alpha /\ ns_wcls_cut c g P alpha a
     ==> ns_wcls_cut c g P beta a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_CUT_ALPHA THEN EXISTS_TAC `alpha:real` THEN ASM_REWRITE_TAC[]);;

(* Sum of two classes at the smaller exponent.                               *)
let NS_PF_WC_CUT_ADDM = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha beta gamma
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\ gamma <= alpha /\ gamma <= beta /\
     ns_wcls_cut c g P alpha a /\ ns_wcls_cut c g P beta b
     ==> ns_wcls_cut c g P gamma (\lab p. a lab p + b lab p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_CUT_ADD2 THEN EXISTS_TAC `us:real` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_WC_CUT_MONO THEN EXISTS_TAC `us:real` THENL
   [EXISTS_TAC `alpha:real`; EXISTS_TAC `beta:real`] THEN ASM_REWRITE_TAC[]);;

let NS_PF_WC_CUT_NEG = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\ ns_wcls_cut c g P alpha a
     ==> ns_wcls_cut c g P alpha (\lab p. --(a lab p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                 `alpha:real`; `&0`; `&1`; `\lab:num#(int#int#int)#bool. --(&1)`;
                 `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`] NS_PF_WC_CUT_RCMUL) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; RPOW_0; REAL_MUL_LID; VECTOR_NEG_MINUS1] THEN
  DISCH_THEN MATCH_MP_TAC THEN REAL_ARITH_TAC);;

let NS_PF_WC_CUT_SUBM = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha beta gamma
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\ gamma <= alpha /\ gamma <= beta /\
     ns_wcls_cut c g P alpha a /\ ns_wcls_cut c g P beta b
     ==> ns_wcls_cut c g P gamma (\lab p. a lab p - b lab p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VECTOR_SUB] THEN
  MATCH_MP_TAC NS_PF_WC_CUT_ADDM THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `alpha:real`; `beta:real`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_WC_CUT_NEG THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[]);;

(* The zero family is in every cut class.                                    *)
let NS_PF_WC_CUT_ZEROFN = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha.
     ns69_setup c g us /\ (!lab v. &0 <= P lab v)
     ==> ns_wcls_cut c g P alpha (\lab p:real^(3,2)finite_sum. vec 0:real^N)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  MATCH_MP_TAC NS_PF_COV_CUT_INTRO THEN CONJ_TAC THENL
   [REWRITE_TAC[SMOOTH_MAP_ON_CONST; ns_zper; ns_cdesc];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`]
           NS_PF_WC_WDOM_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_wbound; NS_PF_CLASSES_ITERATED_PARTIAL_CONST; COND_ID; NORM_0] THEN
    REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL]]);;

print_string "NS_PF_WC_G15C_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Multipliers: complex families smooth on E+, Z^2-periodic and descending,  *)
(* with weighted bounds (weight 1, exponent mu) on the window inside the    *)
(* enlarged slow box (where every cut amplitude lives).                     *)
(* ------------------------------------------------------------------------- *)

let ns_pf_wc_mult = new_definition
 `ns_pf_wc_mult (c:ns69ctx) (g:ns69geo) mu (M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) <=>
    (!lab. lab IN ns_labels c g
           ==> smooth_map_on (ns_Edom c g lab) (M lab) /\ ns_zper (M lab) /\ ns_cdesc c lab (M lab)) /\
    ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                          fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                          &0 <= ns_vcoord c g lab (sndcart p) /\
                          ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
              (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
              (\lab. ns_shelld c) (\lab p. &1) mu M`;;

(* The two windows and the domain facts on the smaller one.                  *)
let NS_PF_WC_WIN2_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) P lab p.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ (!lab v. &0 <= P lab v) /\
     p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
               &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
     ==> p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                   &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab} /\
         lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
         &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\
         &0 <= sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                          &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}`
  ASSUME_TAC THENL
   [UNDISCH_TAC `p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
               &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`] NS_PF_WC_WDOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] o
                                    CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                          &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Off the smaller window but in the window, a cut amplitude vanishes near   *)
(* the point.                                                                *)
let NS_PF_WC_CUT_NEAR_WIN = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p.
     ns69_fixed c /\ ns_slot_system c g /\ ns_slow_partition (ns69g_sm g) /\
     ns_wcls_cut c g P alpha a /\
     p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
               &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab} /\
     ~(p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                 fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                 &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
     ==> ?V. open V /\ p IN V /\ (!q. q IN V ==> a lab q = vec 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_COV_CUT_ZERO_NEAR THEN
  MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Ecl c g lab` THEN REWRITE_TAC[ns_Ecl; IN_ELIM_THM] THEN
    SIMP_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
           NS_PF_COV_OMCUT_DOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[]]);;

let NS_PF_WC_MULT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us P beta (M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab.
     ns69_setup c g us /\ lab IN ns_labels c g /\ smooth_map_on (ns_Edom c g lab) (M lab) /\
     ns_wcls_cut c g P beta Fp
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. M lab p * Fp lab p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `beta:real`;
                 `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `lab:num#(int#int#int)#bool`] NS_PF_WC_CUT_LAB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:real^(3,2)finite_sum) IN ns_Omcut c g lab` THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]
           NS_PF_COV_OMCUT_DOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ns_Edom c g lab`;
      `\p. (M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p *
           (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p`] THEN
    SUBGOAL_THEN `(x:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; NS_PF_CLASSES_EDOM_LDOM] THEN
    MATCH_MP_TAC NS_PF_SB_CMUL_SMOOTH THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; ETA_AX];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `beta:real`;
                   `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                   `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] NS_PF_COV_CUT_ZERO_NEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`V INTER ns_ldom(ns69_h c)`; `\q:real^(3,2)finite_sum. vec 0:complex`] THEN
    ASM_SIMP_TAC[OPEN_INTER; IN_INTER; INTER_SUBSET; SMOOTH_MAP_ON_CONST] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_VEC_0]) THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]);;

let NS_PF_WC_MULT_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us P mu beta (M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\
     ns_pf_wc_mult c g mu M /\ ns_wcls_cut c g P beta Fp
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))) (mu + beta)
                   (\lab p. M lab p * Fp lab p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_wc_mult] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "ml") (LABEL_TAC "mb")) ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`] NS_PF_WC_WDOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wd") (LABEL_TAC "ep")) THEN
  (* the bound on the smaller window *)
  SUBGOAL_THEN
   `ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                          fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                          &0 <= ns_vcoord c g lab (sndcart p) /\
                          ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
              (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
              (\lab. ns_shelld c)
              (\lab p. sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))) beta
              (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)`
  (LABEL_TAC "fb") THENL
   [MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
    EXISTS_TAC `\lab:num#(int#int#int)#bool.
                  {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                       &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
    ASM_SIMP_TAC[NS_PF_WC_CUT_WB] THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab:num#(int#int#int)#bool.
          open (if lab IN ns_labels c g then ns_Edom c g lab else {}) /\
          {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
               &0 <= ns_vcoord c g lab (sndcart p) /\
               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab} SUBSET
          (if lab IN ns_labels c g then ns_Edom c g lab else {}) /\
          smooth_map_on (if lab IN ns_labels c g then ns_Edom c g lab else {})
                        ((M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab) /\
          smooth_map_on (if lab IN ns_labels c g then ns_Edom c g lab else {})
                        ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab)`
  (LABEL_TAC "U") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab) ((M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab) /\
                    smooth_map_on (ns_Edom c g lab) ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "ml" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
          SIMP_TAC[];
          MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `beta:real`;
                         `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                         `lab:num#(int#int#int)#bool`] NS_PF_WC_CUT_LAB) THEN
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                     `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_WC_WIN2_FACTS) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_EXTEND_ZERO THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool.
                {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                     fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                     &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\lab:num#(int#int#int)#bool.
         {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
              fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
              &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}`;
      `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}`;
      `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
      `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
      `\lab:num#(int#int#int)#bool. ns_shelld c`;
      `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`;
      `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
          sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))`;
      `mu:real`; `beta:real`;
      `M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
      `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_CLASSES_WB_CMULT) THEN
    REWRITE_TAC[REAL_MUL_LID; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "U" (fun th -> REWRITE_TAC[th]);
      MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                     `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_WC_WIN2_FACTS) THEN
      ASM_SIMP_TAC[REAL_POS];
      USE_THEN "ep" (fun th -> SIMP_TAC[th]);
      USE_THEN "mb" ACCEPT_TAC;
      USE_THEN "fb" ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    X_GEN_TAC `l:num list` THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `beta:real`;
                   `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                   `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] NS_PF_WC_CUT_NEAR_WIN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC NS_PF_WC_IP_ZERO_NEAR THEN EXISTS_TAC `V:real^(3,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_VEC_0]) THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "wd" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    USE_THEN "ep" (fun th -> SIMP_TAC[th])]);;

let NS_PF_WC_CUT_MULT = prove
 (`!(c:ns69ctx) (g:ns69geo) us P mu beta (M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\
     ns_pf_wc_mult c g mu M /\ ns_wcls_cut c g P beta Fp
     ==> ns_wcls_cut c g P (mu + beta) (\lab p. M lab p * Fp lab p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  MATCH_MP_TAC NS_PF_COV_CUT_INTRO THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC NS_PF_WC_MULT_WB THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `beta:real`;
                 `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `lab:num#(int#int#int)#bool`] NS_PF_WC_CUT_LAB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_pf_wc_mult c g mu (M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)` THEN
  REWRITE_TAC[ns_pf_wc_mult] THEN
  DISCH_THEN(MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_MULT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`( * ):complex->complex->complex`;
                   `(M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`;
                   `(Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`]
           NS_PF_CLASSES_ZPER_BILINEAR) THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `ns_cdesc c lab ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab)` THEN
    UNDISCH_TAC `ns_cdesc c lab ((M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab)` THEN
    REWRITE_TAC[ns_cdesc] THEN SIMP_TAC[];
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `beta:real`;
                   `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_WC_CUT_ZERO) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]);;

print_string "NS_PF_WC_G15D_LOADED\n";;

(* ========================================================================= *)
(* Fragment g16: multipliers.  Constants of size E^gamma, products, sums,    *)
(* exponent monotonicity; functions of the slow point with uniform jets on  *)
(* a fixed base-jet region containing the shell (NS_PF_WC_CSHELL_WREG is    *)
(* copied, renamed, from NS_PF_BM_CSHELL_WREG of ns_pf_mean_update.ml).      *)
(* ========================================================================= *)

let NS_PF_WC_MULT_CONST = prove
 (`!(c:ns69ctx) (g:ns69geo) gamma K (z:num#(int#int#int)#bool->complex).
     ns69_fixed c /\
     (!lab. lab IN ns_labels c g ==> norm(z lab) <= K * ns_beps (ns69_h c) (ns_lband lab) rpow gamma)
     ==> ns_pf_wc_mult c g gamma (\lab p. z lab)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_wc_mult; SMOOTH_MAP_ON_CONST; ns_zper; ns_cdesc] THEN
  REWRITE_TAC[ns_wbound; NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`abs K`; `0`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[IN_ELIM_THM; real_pow; REAL_MUL_RID] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_beps (ns69_h c) (ns_lband lab) rpow gamma` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NORM_0] THENL
   [TRANS_TAC REAL_LE_TRANS `K * ns_beps (ns69_h c) (ns_lband lab) rpow gamma` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE]]);;

(* Shared domain facts on the smaller window.                                *)
let NS_PF_WC_WIN2_DOM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
               &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
     ==> lab IN ns_labels c g /\ p IN ns_Edom c g lab /\ p IN ns_cshell c /\
         &1 <= ns_bS (ns_lband lab) * ns_shelld c p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `\(lab:num#(int#int#int)#bool) (v:real). &1`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_WC_WIN2_FACTS) THEN
  ASM_REWRITE_TAC[REAL_POS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
               &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

let NS_PF_WC_MULT_UCOND = prove
 (`!(c:ns69ctx) (g:ns69geo) (M1:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (M2:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     (lab IN ns_labels c g
      ==> smooth_map_on (ns_Edom c g lab) (M1 lab) /\ smooth_map_on (ns_Edom c g lab) (M2 lab))
     ==> open (if lab IN ns_labels c g then ns_Edom c g lab else {}) /\
         {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
              fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
              &0 <= ns_vcoord c g lab (sndcart p) /\
              ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab} SUBSET
         (if lab IN ns_labels c g then ns_Edom c g lab else {}) /\
         smooth_map_on (if lab IN ns_labels c g then ns_Edom c g lab else {}) (M1 lab) /\
         smooth_map_on (if lab IN ns_labels c g then ns_Edom c g lab else {}) (M2 lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `lab IN ns_labels c g`)) THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`]
           NS_PF_WC_WIN2_DOM) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]]);;

let NS_PF_WC_MULT_MUL = prove
 (`!(c:ns69ctx) (g:ns69geo) mu1 mu2 (M1:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) M2.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     ns_pf_wc_mult c g mu1 M1 /\ ns_pf_wc_mult c g mu2 M2
     ==> ns_pf_wc_mult c g (mu1 + mu2) (\lab p. M1 lab p * M2 lab p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_wc_mult] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "l1") (LABEL_TAC "b1"))
                     (CONJUNCTS_THEN2 (LABEL_TAC "l2") (LABEL_TAC "b2")))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "l1" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    USE_THEN "l2" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_CMUL_SMOOTH THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; ETA_AX];
      MP_TAC(ISPECL [`( * ):complex->complex->complex`;
                     `(M1:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`;
                     `(M2:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`]
             NS_PF_CLASSES_ZPER_BILINEAR) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `ns_cdesc c lab ((M1:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab)` THEN
      UNDISCH_TAC `ns_cdesc c lab ((M2:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab)` THEN
      REWRITE_TAC[ns_cdesc] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\lab:num#(int#int#int)#bool.
       {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
            fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
            &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}`;
    `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}`;
    `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_shelld c`;
    `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`;
    `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`;
    `mu1:real`; `mu2:real`;
    `M1:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
    `M2:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_CLASSES_WB_CMULT) THEN
  REWRITE_TAC[REAL_MUL_LID; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN MATCH_MP_TAC NS_PF_WC_MULT_UCOND THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "l1" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    USE_THEN "l2" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`]
           NS_PF_WC_WIN2_DOM) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]]);;

let NS_PF_WC_MULT_ADD = prove
 (`!(c:ns69ctx) (g:ns69geo) mu (M1:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) M2.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     ns_pf_wc_mult c g mu M1 /\ ns_pf_wc_mult c g mu M2
     ==> ns_pf_wc_mult c g mu (\lab p. M1 lab p + M2 lab p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_wc_mult] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "l1") (LABEL_TAC "b1"))
                     (CONJUNCTS_THEN2 (LABEL_TAC "l2") (LABEL_TAC "b2")))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "l1" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    USE_THEN "l2" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; ETA_AX];
      MP_TAC(ISPECL [`(M1:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`;
                     `(M2:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`]
             NS_PF_CLASSES_ZPER_ADD) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `ns_cdesc c lab ((M1:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab)` THEN
      UNDISCH_TAC `ns_cdesc c lab ((M2:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab)` THEN
      REWRITE_TAC[ns_cdesc] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}` THEN
  ASM_REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_WC_MULT_UCOND THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "l1" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    USE_THEN "l2" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`]
           NS_PF_WC_WIN2_DOM) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]]);;

let NS_PF_WC_MULT_MONO = prove
 (`!(c:ns69ctx) (g:ns69geo) mu nu (M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ nu <= mu /\ ns_pf_wc_mult c g mu M
     ==> ns_pf_wc_mult c g nu M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_wc_mult] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ALPHA THEN EXISTS_TAC `mu:real` THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_BEPS; REAL_POS] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`]
         NS_PF_WC_WIN2_DOM) THEN
  ASM_SIMP_TAC[]);;

let NS_PF_WC_MULT_NEG = prove
 (`!(c:ns69ctx) (g:ns69geo) mu (M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ ns_pf_wc_mult c g mu M
     ==> ns_pf_wc_mult c g mu (\lab p. --(M lab p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\lab p. --((M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p)) =
                (\lab p. (\lab p. --Cx(&1)) lab p * M lab p)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [REAL_ARITH `mu = &0 + mu`] THEN
  MATCH_MP_TAC NS_PF_WC_MULT_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_WC_MULT_CONST THEN EXISTS_TAC `&1` THEN
  ASM_REWRITE_TAC[RPOW_0; REAL_MUL_LID; NORM_NEG; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL]);;

print_string "NS_PF_WC_G16A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Functions of the slow point.                                              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_CSHELL_WREG = prove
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

let NS_PF_WC_WREG0_SUB = prove
 (`!(c:ns69ctx).
     ns69_fixed c
     ==> open (ns_pf_phase_wreg (ns69_h c) (min (&1) (ns69_Xa c / &2) / &2) (&8 * ns69_Xb c + &1)
                                (&3) (&5) (&1 / &8) (&8)) /\
         ns_pf_phase_wreg (ns69_h c) (min (&1) (ns69_Xa c / &2) / &2) (&8 * ns69_Xb c + &1)
                          (&3) (&5) (&1 / &8) (&8) SUBSET {x:real^3 | &0 < x$1 /\ &0 < x$3} /\
         &0 < min (&1) (ns69_Xa c / &2) / &2 /\
         min (&1) (ns69_Xa c / &2) / &2 < &8 * ns69_Xb c + &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < min (&1) (ns69_Xa c / &2) / &2 /\
                min (&1) (ns69_Xa c / &2) / &2 < &8 * ns69_Xb c + &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_SB_WREG_OPEN] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `min (&1) (ns69_Xa c / &2) / &2`; `&8 * ns69_Xb c + &1`; `&3`; `&5`;
                 `&1 / &8`; `&8`; `x:real^3`] NS_PF_SB_WREG_POS) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* Jets of a partial derivative from jets of one more order.                 *)
let NS_PF_WC_JET_PD = prove
 (`!m s (f:real^M->real^N) A j.
     1 <= j /\ j <= dimindex(:M) /\ ns_jet_bound (m + 1) s f A
     ==> ns_jet_bound m s (partial_derivative j f) A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_jet_bound] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC);;

(* Smoothness and iterated partials of the complex reading of a function of *)
(* the slow point.                                                           *)
let NS_PF_WC_FST_CX = prove
 (`!s (phi:real^3->real).
     open s /\ smooth_map_on s (\x. lift(phi x))
     ==> smooth_map_on {p:real^(3,2)finite_sum | fstcart p IN s} (\p. Cx(phi(fstcart p))) /\
         smooth_map_on {p:real^(3,2)finite_sum | fstcart p IN s} (\p. lift(phi(fstcart p))) /\
         !l y. fstcart y IN s
               ==> iterated_partial l (\p:real^(3,2)finite_sum. Cx(phi(fstcart p))) y =
                   Cx(drop(iterated_partial l (\p. lift(phi(fstcart p))) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on {p:real^(3,2)finite_sum | fstcart p IN s} (\p. lift(phi(fstcart p)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(phi(fstcart p))) = (\x. lift(phi x)) o fstcart`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `s:real^3->bool` THEN
    ASM_SIMP_TAC[NS_PF_SB_OPEN_FST_PRE; NS_PF_SB_PH_SMOOTH_LINEAR; LINEAR_FSTCART] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\p:real^(3,2)finite_sum. Cx(phi(fstcart p))) =
                  (\v:real^1. Cx(drop v)) o (\p. lift(phi(fstcart p)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_FST_PRE] THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:num list`; `{p:real^(3,2)finite_sum | fstcart p IN s}`;
                   `\p:real^(3,2)finite_sum. lift(phi(fstcart p))`;
                   `\v:real^1. Cx(drop v)`] NS_PF_WC_ITER_LINEAR_IMAGE) THEN
    ASM_SIMP_TAC[NS_PF_SB_OPEN_FST_PRE] THEN ANTS_TAC THENL
     [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:real^(3,2)finite_sum`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; LIFT_DROP]]);;

let NS_PF_WC_MULT_FST = prove
 (`!(c:ns69ctx) (g:ns69geo) mu (phi:num->real^3->real).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     (!n. smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3} (\x. lift(phi n x))) /\
     (!m. ?A. &0 <= A /\
              !n. ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) (min (&1) (ns69_Xa c / &2) / &2)
                                   (&8 * ns69_Xb c + &1) (&3) (&5) (&1 / &8) (&8))
                    (\x. lift(phi n x)) (A * ns_beps (ns69_h c) n rpow mu))
     ==> ns_pf_wc_mult c g mu (\lab p. Cx(phi (ns_lband lab) (fstcart p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_WREG0_SUB) THEN
  ABBREV_TAC `W0 = ns_pf_phase_wreg (ns69_h c) (min (&1) (ns69_Xa c / &2) / &2)
                     (&8 * ns69_Xb c + &1) (&3) (&5) (&1 / &8) (&8)` THEN
  SUBGOAL_THEN `open {x:real^3 | &0 < x$1 /\ &0 < x$3}` ASSUME_TAC THENL
   [SUBGOAL_THEN `{x:real^3 | &0 < x$1 /\ &0 < x$3} = {x | x$1 > &0} INTER {x | x$3 > &0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_wc_mult] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{p:real^(3,2)finite_sum | fstcart p IN {x:real^3 | &0 < x$1 /\ &0 < x$3}}` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; ns_Edom; ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
        MP_TAC(ISPECL [`{x:real^3 | &0 < x$1 /\ &0 < x$3}`; `phi (ns_lband lab):real^3->real`]
               NS_PF_WC_FST_CX) THEN
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC NS_PF_CLASSES_ZPER_FST THEN SIMP_TAC[];
      MATCH_MP_TAC NS_PF_WC_CDESC_FST THEN SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC o SPEC `LENGTH(l:num list)`) THEN
  MP_TAC(SPEC `LENGTH(l:num list)` NS_PF_SB_JET_FSTCART) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jf"))) THEN
  MAP_EVERY EXISTS_TAC [`C0 * A:real`; `0`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
  SUBGOAL_THEN `fstcart(x:real^(3,2)finite_sum) IN W0` ASSUME_TAC THENL
   [EXPAND_TAC "W0" THEN MATCH_MP_TAC NS_PF_WC_CSHELL_WREG THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{x:real^3 | &0 < x$1 /\ &0 < x$3}`; `phi (ns_lband lab):real^3->real`]
         NS_PF_WC_FST_CX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fstcart(x:real^(3,2)finite_sum) IN {x:real^3 | &0 < x$1 /\ &0 < x$3}` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_CX] THEN REWRITE_TAC[GSYM NORM_LIFT; LIFT_DROP] THEN
  USE_THEN "jf" (MP_TAC o SPECL [`W0:real^3->bool`; `\x:real^3. lift(phi (ns_lband lab) x)`;
                                 `A * ns_beps (ns69_h c) (ns_lband lab) rpow mu`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound] THEN DISCH_THEN(MP_TAC o SPECL [`l:num list`; `x:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; LE_REFL] THEN REWRITE_TAC[REAL_MUL_ASSOC]);;

print_string "NS_PF_WC_G16B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Uniform jets of band-indexed functions of the slow point.                 *)
(* ------------------------------------------------------------------------- *)

let ns_pf_wc_fjets = new_definition
 `ns_pf_wc_fjets (c:ns69ctx) mu (phi:num->real^3->real) <=>
    (!n. smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3} (\x. lift(phi n x))) /\
    (!m. ?A. &0 <= A /\
             !n. ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) (min (&1) (ns69_Xa c / &2) / &2)
                                  (&8 * ns69_Xb c + &1) (&3) (&5) (&1 / &8) (&8))
                   (\x. lift(phi n x)) (A * ns_beps (ns69_h c) n rpow mu))`;;

let NS_PF_WC_FJETS_MULT = prove
 (`!(c:ns69ctx) (g:ns69geo) mu (phi:num->real^3->real).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ ns_pf_wc_fjets c mu phi
     ==> ns_pf_wc_mult c g mu (\lab p. Cx(phi (ns_lband lab) (fstcart p)))`,
  REWRITE_TAC[ns_pf_wc_fjets] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_MULT_FST THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_WC_OPEN_X13 = prove
 (`open {x:real^3 | &0 < x$1 /\ &0 < x$3}`,
  SUBGOAL_THEN `{x:real^3 | &0 < x$1 /\ &0 < x$3} = {x | x$1 > &0} INTER {x | x$3 > &0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT]);;

(* The partial derivative of a uniformly bounded family.                     *)
let NS_PF_WC_FJETS_PD = prove
 (`!(c:ns69ctx) mu (phi:num->real^3->real) j.
     1 <= j /\ j <= 3 /\ ns_pf_wc_fjets c mu phi
     ==> ns_pf_wc_fjets c mu (\n x. drop(partial_derivative j (\x. lift(phi n x)) x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_wc_fjets; LIFT_DROP; ETA_AX] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
    ASM_REWRITE_TAC[NS_PF_WC_OPEN_X13];
    X_GEN_TAC `m:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `m + 1`) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `A:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN MATCH_MP_TAC NS_PF_WC_JET_PD THEN ASM_REWRITE_TAC[DIMINDEX_3]]);;

let NS_PF_WC_WREG0_PARAMS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> &0 < min (&1) (ns69_Xa c / &2) / &2 /\
         min (&1) (ns69_Xa c / &2) / &2 < &8 * ns69_Xb c + &1 /\
         &0 < &1 / &8 /\ &1 / &8 < &8`,
  GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_WC_FJETS_BF = prove
 (`!(c:ns69ctx). ns69_fixed c ==> ns_pf_wc_fjets c (&0) (ns_bF c)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_WREG0_PARAMS) THEN
  REWRITE_TAC[ns_pf_wc_fjets; RPOW_0; REAL_MUL_RID] THEN ASM_SIMP_TAC[NS_PF_SB_BF_SMOOTH] THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `min (&1) (ns69_Xa c / &2) / &2`; `&8 * ns69_Xb c + &1`; `&3`; `&5`;
                 `&1 / &8`; `&8`; `m:num`] NS_PF_SB_FG_ALL_JETS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[o_DEF]);;

let NS_PF_WC_FJETS_BG = prove
 (`!(c:ns69ctx). ns69_fixed c ==> ns_pf_wc_fjets c (&0) (ns_bG c)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_WREG0_PARAMS) THEN
  REWRITE_TAC[ns_pf_wc_fjets; RPOW_0; REAL_MUL_RID] THEN ASM_SIMP_TAC[NS_PF_SB_BG_SMOOTH] THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `min (&1) (ns69_Xa c / &2) / &2`; `&8 * ns69_Xb c + &1`; `&3`; `&5`;
                 `&1 / &8`; `&8`; `m:num`] NS_PF_SB_FG_ALL_JETS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[o_DEF]);;

let NS_PF_WC_BB_SMOOTH = prove
 (`!(c:ns69ctx) n. ns69_fixed c
     ==> smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3} (\x. lift(ns_bb c n x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. lift(ns_bb c n x)) = (\v:real^3. lift(v$1)) o ns_bchart c n` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_bb]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN REWRITE_TAC[NS_PF_WC_OPEN_X13] THEN CONJ_TAC THENL
   [REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_WC_BCHART_SMOOTH] THEN SET_TAC[]]);;

let NS_PF_WC_FJETS_BB = prove
 (`!(c:ns69ctx). ns69_fixed c ==> ns_pf_wc_fjets c (&1) (ns_bb c)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_WREG0_PARAMS) THEN
  REWRITE_TAC[ns_pf_wc_fjets; RPOW_POW; REAL_POW_1] THEN ASM_SIMP_TAC[NS_PF_WC_BB_SMOOTH] THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `min (&1) (ns69_Xa c / &2) / &2`; `&8 * ns69_Xb c + &1`; `&3`; `&5`;
                 `&1 / &8`; `&8`; `m:num`] NS_PF_SB_BB_ALL_JETS_EPS) THEN
  ASM_REWRITE_TAC[]);;

(* Powers of the radial chart coordinate.                                    *)
let NS_PF_WC_FJETS_X1POW = prove
 (`!(c:ns69ctx) e. ns69_fixed c ==> ns_pf_wc_fjets c (&0) (\n x. x$1 rpow e)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_WREG0_PARAMS) THEN
  REWRITE_TAC[ns_pf_wc_fjets; RPOW_0; REAL_MUL_RID] THEN CONJ_TAC THENL
   [TRY GEN_TAC THEN
    MP_TAC(ISPECL [`{x:real^3 | &0 < x$1 /\ &0 < x$3}`; `\x:real^3. x$1`; `e:real`] NS_PF_SB_SM_RPOW) THEN
    REWRITE_TAC[NS_PF_WC_OPEN_X13; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[] THEN MATCH_MP_TAC NS_PF_SB_PH_SMOOTH_LINEAR THEN REWRITE_TAC[NS_PF_WC_OPEN_X13] THEN
    REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`e:real`; `min (&1) (ns69_Xa c / &2) / &2`; `&8 * ns69_Xb c + &1`; `m:num`]
           NS_PF_SB_X1_RPOW_JETS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `J:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN TRY GEN_TAC THEN MATCH_MP_TAC NS_PF_SB_JET_BOUND_SUBSET THEN
    EXISTS_TAC `{x:real^3 | min (&1) (ns69_Xa c / &2) / &2 < x$1 /\ x$1 < &8 * ns69_Xb c + &1}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; NS_PF_PHASE_WREG] THEN SIMP_TAC[]]);;

print_string "NS_PF_WC_G16C_LOADED\n";;

(* ========================================================================= *)
(* Fragment g17: phase multipliers (the phase normal from the normal         *)
(* context, the pulse coordinate, the radial-transport coefficient of       *)
(* cop_r), the size of the frequency, and the guarded chart operators       *)
(* tdir, cop_r, cop_z on cut classes.                                        *)
(* ========================================================================= *)

let NS_PF_WC_LAB_BAND = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. lab IN ns_labels c g ==> ns69g_n0 g <= ns_lband lab`,
  SIMP_TAC[ns_labels; IN_ELIM_THM]);;

(* Points of the smaller window are in E, the shell, and have shelld >= 1.   *)
let NS_PF_WC_WIN2_SHELLD = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab p.
     ns69_setup c g us /\
     p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
               &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
     ==> lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_Edom c g lab /\
         fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
         &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab /\
         &1 <= ns_shelld c p /\ &0 <= ns_bS (ns_lband lab) /\
         !b. ns_bS (ns_lband lab) pow b <= (ns_bS (ns_lband lab) * ns_shelld c p) pow b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
         NS_PF_COV_WDOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= ns_bS (ns_lband lab)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS; REAL_LE_POW_2]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_WC_MULT_LNORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 a.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_nctx c g us c0
     ==> ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_lnorm c g us lab p$a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN REWRITE_TAC[ns_pf_cov_nctx] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sm")
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jt")))) THEN
  SUBGOAL_THEN `linear (\v:real^3. Cx(v$a))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; CX_ADD; CX_MUL; COMPLEX_CMUL];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_wc_mult] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `8 <= ns_lband lab` ASSUME_TAC THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_WC_LAB_BAND) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `(\p. Cx(ns_lnorm c g us lab p$a)) = (\v:real^3. Cx(v$a)) o ns_lnorm c g us lab`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM];
      REWRITE_TAC[ns_zper] THEN SIMP_TAC[NS_PF_COV_LNORM_SHIFT];
      REWRITE_TAC[ns_cdesc] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_WC_LNORM_DECK]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "jt" (MP_TAC o SPEC `l:num list`) THEN ANTS_TAC THENL
   [UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l` THEN
    REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "jb"))) THEN
  MAP_EVERY EXISTS_TAC [`abs C1`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[RPOW_0; REAL_MUL_RID; REAL_MUL_LID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]
         NS_PF_WC_WIN2_SHELLD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `ns_Edom c g lab`; `ns_lnorm c g us lab`; `\v:real^3. Cx(v$a)`]
         NS_PF_WC_ITER_LINEAR_IMAGE) THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN DISCH_THEN(MP_TAC o SPEC `x:real^(3,2)finite_sum`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
  TRANS_TAC REAL_LE_TRANS `norm(iterated_partial l (ns_lnorm c g us lab) x)` THEN
  REWRITE_TAC[COMPONENT_LE_NORM] THEN
  TRANS_TAC REAL_LE_TRANS `C1 * ns_bS (ns_lband lab) pow b` THEN CONJ_TAC THENL
   [USE_THEN "jb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs C1 * ns_bS (ns_lband lab) pow b` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

print_string "NS_PF_WC_G17A_LOADED\n";;

(* The pulse coordinate v (weight S: v <= L_s <= 2 r0 Tg S).                *)
let NS_PF_WC_MULT_V = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us /\ 8 <= ns69g_n0 g
     ==> ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_vcoord c g lab (sndcart p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  REWRITE_TAC[ns_pf_wc_mult] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `8 <= ns_lband lab` ASSUME_TAC THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_WC_LAB_BAND) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
      CONJ_TAC THENL [REWRITE_TAC[SUBSET; ns_Edom; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(\p:real^(3,2)finite_sum. Cx(ns_vcoord c g lab (sndcart p))) =
                    (\w:real^1. Cx(drop w)) o (\p. lift(ns_vcoord c g lab (sndcart p)))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN
      ASM_SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; NS_PF_SB_PH_ORECT_OPEN; NS_PF_SB_PH_VCOORD_SMOOTH] THEN
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
      REWRITE_TAC[ns_zper; ns_tshift; SNDCART_PASTECART] THEN SIMP_TAC[NS_PF_WC_VCOORD_ZPER];
      REWRITE_TAC[ns_cdesc; ns_tshift; SNDCART_PASTECART] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[NS_PF_WC_VCOORD_DECK]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`&2 * ns69g_r0 g * ns_Tg * (&1 + &36 / ns69g_r0 g)`; `1`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[RPOW_0; REAL_MUL_RID; REAL_MUL_LID; REAL_POW_1] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]
         NS_PF_WC_WIN2_SHELLD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `8 <= ns_lband lab` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_WC_LAB_BAND) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_LS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Ls] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[NS_PF_CLASSES_CBAND_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `sndcart(x:real^(3,2)finite_sum) IN ns_orect c g (&2 * ns69g_r0 g) lab` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN SIMP_TAC[ns_Edom; IN_ELIM_THM]; ALL_TAC] THEN
  (* the v-jets are L_s times the jets of v / L_s *)
  MP_TAC(ISPECL [`l:num list`;
                 `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}`;
                 `\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)`;
                 `\w:real^1. Cx(ns_Ls c g lab * drop w)`] NS_PF_WC_ITER_LINEAR_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; NS_PF_SB_PH_ORECT_OPEN] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) =
                    (\p. inv(ns_Ls c g lab) % lift(ns_vcoord c g lab (sndcart p)))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL] THEN GEN_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
      ASM_SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; NS_PF_SB_PH_ORECT_OPEN; NS_PF_SB_PH_VCOORD_SMOOTH];
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL] THEN
      REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN
  SUBGOAL_THEN `(\x':real^(3,2)finite_sum. Cx(ns_Ls c g lab * ns_vcoord c g lab (sndcart x') / ns_Ls c g lab)) =
                (\p. Cx(ns_vcoord c g lab (sndcart p)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < ns_Ls c g lab` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  SUBGOAL_THEN `abs(drop(iterated_partial l
                  (\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) x))
                <= &1 + &36 / ns69g_r0 g` ASSUME_TAC THENL
   [ASM_CASES_TAC `l:num list = []` THENL
     [ASM_REWRITE_TAC[iterated_partial; LIFT_DROP] THEN
      SUBGOAL_THEN `&0 <= ns_vcoord c g lab (sndcart(x:real^(3,2)finite_sum)) / ns_Ls c g lab /\
                    ns_vcoord c g lab (sndcart x) / ns_Ls c g lab <= &1` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= &36 / ns69g_r0 g` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[GSYM NORM_LIFT; LIFT_DROP] THEN
      TRANS_TAC REAL_LE_TRANS
        `&6 pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) / ns69g_r0 g` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_WC_VLS_JETS THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l` THEN
        REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH];
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= &1 + y`) THEN
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
      TRANS_TAC REAL_LE_TRANS `&6 pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC NS_PF_WC_DLEV_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC];
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&2 * ns69g_r0 g * ns_Tg * ns_bS (ns_lband lab)) * (&1 + &36 / ns69g_r0 g)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 * ns69g_r0 g * ns_Tg * (&1 + &36 / ns69g_r0 g)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MP_TAC NS_PF_LABELS_TG THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `1` o check (is_forall o concl)) THEN REWRITE_TAC[REAL_POW_1] THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(&2 * ns69g_r0 g * ns_Tg * (&1 + &36 / ns69g_r0 g)) * ns_bS (ns_lband lab)` THEN
  CONJ_TAC THENL [REWRITE_TAC[REAL_MUL_AC; REAL_LE_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_WC_G17B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Sizes of the label constants.                                             *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_EPS_HALF = prove
 (`!h n. &0 < h
         ==> &1 <= ns_beps h n rpow (--(&1 / &2)) /\
             ns_beps h n * ns_beps h n rpow (--(&1 / &2)) = ns_beps h n rpow (&1 / &2) /\
             ns_beps h n * (ns_beps h n rpow (--(&1 / &2))) pow 2 = &1 /\
             &0 < ns_beps h n rpow (&1 / &2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `e = ns_beps h n` THEN
  SUBGOAL_THEN `&0 < e rpow (&1 / &2) /\ e rpow (&1 / &2) <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_1_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[RPOW_NEG] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `e = e rpow (&1 / &2) * e rpow (&1 / &2)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
     [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN REWRITE_TAC[REAL_ARITH `&1 / &2 + &1 / &2 = &1`; RPOW_POW; REAL_POW_1];
      UNDISCH_TAC `&0 < e rpow (&1 / &2)` THEN CONV_TAC REAL_FIELD];
    SUBGOAL_THEN `e = e rpow (&1 / &2) * e rpow (&1 / &2)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
     [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN REWRITE_TAC[REAL_ARITH `&1 / &2 + &1 / &2 = &1`; RPOW_POW; REAL_POW_1];
      UNDISCH_TAC `&0 < e rpow (&1 / &2)` THEN CONV_TAC REAL_FIELD]]);;

let NS_PF_WC_KFREQ_LE = prove
 (`!h n. &0 < h ==> ns_kfreq h n <= &2 * ns_beps h n rpow (--(&1 / &2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_WC_EPS_HALF) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_kfreq] THEN MP_TAC(SPEC `--(ns_beps h n rpow (--(&1 / &2)))` FLOOR) THEN
  ASM_REAL_ARITH_TAC);;

(* Real label constants as multipliers.                                      *)
let NS_PF_WC_MULT_RCONST = prove
 (`!(c:ns69ctx) (g:ns69geo) gamma K (r:num#(int#int#int)#bool->real).
     ns69_fixed c /\
     (!lab. lab IN ns_labels c g ==> abs(r lab) <= K * ns_beps (ns69_h c) (ns_lband lab) rpow gamma)
     ==> ns_pf_wc_mult c g gamma (\lab p. Cx(r lab))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_MULT_CONST THEN EXISTS_TAC `K:real` THEN
  ASM_SIMP_TAC[COMPLEX_NORM_CX]);;

let NS_PF_WC_MULT_KK = prove
 (`!(c:ns69ctx) (g:ns69geo) (m:int) r.
     ns69_fixed c /\
     (!lab. lab IN ns_labels c g ==> r lab = ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
     ==> ns_pf_wc_mult c g (--(&1 / &2)) (\lab p. Cx(r lab))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_MULT_RCONST THEN EXISTS_TAC `&2 * abs(real_of_int m)` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[REAL_ABS_MUL] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_WC_KFREQ_LE) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_KFREQ_POS) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `k = ns_kfreq (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `y = ns_beps (ns69_h c) (ns_lband lab) rpow --(&1 / &2)` THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  SUBGOAL_THEN `k * abs(real_of_int m) <= (&2 * y) * abs(real_of_int m)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; REAL_ARITH_TAC]);;

let NS_PF_WC_MULT_EPSKK = prove
 (`!(c:ns69ctx) (g:ns69geo) (m:int) r.
     ns69_fixed c /\
     (!lab. lab IN ns_labels c g
            ==> r lab = ns_beps (ns69_h c) (ns_lband lab) *
                        (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m))
     ==> ns_pf_wc_mult c g (&1 / &2) (\lab p. Cx(r lab))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_MULT_RCONST THEN EXISTS_TAC `&2 * abs(real_of_int m)` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[REAL_ABS_MUL] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_WC_KFREQ_LE) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_KFREQ_POS) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_WC_EPS_HALF) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = ns_beps (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `k = ns_kfreq (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `y = e rpow --(&1 / &2)` THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  SUBGOAL_THEN `e * k <= &2 * e rpow (&1 / &2)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `e * (&2 * y)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      SUBGOAL_THEN `e * (&2 * y) = &2 * (e * y)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ASM_REWRITE_TAC[REAL_LE_REFL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e * k) * abs(real_of_int m) <= (&2 * e rpow (&1 / &2)) * abs(real_of_int m)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; REAL_ARITH_TAC]);;

print_string "NS_PF_WC_G17C_LOADED\n";;

let NS_PF_WC_MULT_EPSKK2 = prove
 (`!(c:ns69ctx) (g:ns69geo) (m:int) r.
     ns69_fixed c /\
     (!lab. lab IN ns_labels c g
            ==> r lab = ns_beps (ns69_h c) (ns_lband lab) *
                        (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) pow 2)
     ==> ns_pf_wc_mult c g (&0) (\lab p. Cx(r lab))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_MULT_RCONST THEN EXISTS_TAC `&4 * real_of_int m pow 2` THEN
  ASM_REWRITE_TAC[RPOW_0; REAL_MUL_RID] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_WC_KFREQ_LE) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_KFREQ_POS) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_WC_EPS_HALF) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = ns_beps (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `k = ns_kfreq (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `y = e rpow --(&1 / &2)` THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_POW_MUL; REAL_ABS_MUL; REAL_ABS_POW] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_POW2_ABS] THEN
  SUBGOAL_THEN `k pow 2 <= (&2 * y) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `e * k pow 2 <= &4` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `e * (&2 * y) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      SUBGOAL_THEN `e * (&2 * y) pow 2 = &4 * (e * y pow 2)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e * k pow 2) * real_of_int m pow 2 <= &4 * real_of_int m pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; REAL_ARITH_TAC]);;

let NS_PF_WC_MULT_EPS = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c ==> ns_pf_wc_mult c g (&1) (\lab p. Cx(ns_beps (ns69_h c) (ns_lband lab)))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_MULT_RCONST THEN EXISTS_TAC `&1` THEN
  ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_MUL_LID] THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

let NS_PF_WC_MULT_CFAC = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c /\ 4 <= ns69g_n0 g
     ==> ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_cfac (ns69_h c) (ns_lband lab)))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_MULT_RCONST THEN EXISTS_TAC `&1 + ns_Tg pow (@i:num. F)` THEN
  ASM_REWRITE_TAC[RPOW_0; REAL_MUL_RID] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CFAC) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_WC_LAB_BAND) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* The real reading of a real^1 bound as a complex multiplier bound.          *)
let NS_PF_WC_WB_LIFT_CX = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w alpha (r:A->real^M->real).
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (\x. lift(r j x))) /\
     ns_wbound s E S lg w alpha (\j x. lift(r j x))
     ==> ns_wbound s E S lg w alpha (\j x. Cx(r j x))`,
  REWRITE_TAC[ns_wbound] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `b:num` THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `(U:A->real^M->bool) j`; `\x. lift((r:A->real^M->real) j x)`;
                 `\v:real^1. Cx(drop v)`] NS_PF_WC_ITER_LINEAR_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_CX; GSYM NORM_LIFT; LIFT_DROP] THEN ASM_SIMP_TAC[]);;

(* The radial-transport coefficient of cop_r as a multiplier (-kappa).       *)
let NS_PF_WC_MULT_DRC = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c /\ ns_geo_base c g /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g
     ==> ns_pf_wc_mult c g (--ns_kap)
           (\lab p. Cx(ns_Mfac (ns69_h c) (ns_lband lab) * ns_dr (ns69_h c) *
                       fstcart p$1 rpow (ns_dr (ns69_h c) - &1)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom(ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_COV_DR_COEFF_WDOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "wb")) THEN
  REWRITE_TAC[ns_pf_wc_mult] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom(ns69_h c)` THEN
      REWRITE_TAC[NS_PF_CLASSES_EDOM_LDOM] THEN
      SUBGOAL_THEN `(\p:real^(3,2)finite_sum. Cx(ns_Mfac (ns69_h c) (ns_lband lab) * ns_dr (ns69_h c) *
                                     fstcart p$1 rpow (ns_dr (ns69_h c) - &1))) =
                    (\v:real^1. Cx(drop v)) o
                    (\p. lift(ns_Mfac (ns69_h c) (ns_lband lab) * ns_dr (ns69_h c) *
                              fstcart p$1 rpow (ns_dr (ns69_h c) - &1)))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
        USE_THEN "sm" (ACCEPT_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`)];
      MATCH_MP_TAC NS_PF_CLASSES_ZPER_FST THEN SIMP_TAC[];
      MATCH_MP_TAC NS_PF_WC_CDESC_FST THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_WC_WB_LIFT_CX THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool. {p | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_COV_ULAB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_Ecl] THEN SIMP_TAC[];
      MATCH_MP_TAC NS_PF_COV_ULAB_SMOOTH THEN USE_THEN "sm" (fun th -> SIMP_TAC[th])];
    MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
    EXISTS_TAC `\lab:num#(int#int#int)#bool.
                  {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                       &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
    USE_THEN "wb" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]);;

print_string "NS_PF_WC_G17D_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Guarded chart operators on cut classes.                                   *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_CUT_RCONST = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha r (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\ ns_wcls_cut c g P alpha Fp
     ==> ns_wcls_cut c g P alpha (\lab p. r % Fp lab p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                 `alpha:real`; `&0`; `abs r`; `\lab:num#(int#int#int)#bool. r:real`;
                 `Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`] NS_PF_WC_CUT_RCMUL) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; RPOW_0; REAL_MUL_RID; REAL_LE_REFL]);;

let ns_pf_wc_gtd = new_definition
 `ns_pf_wc_gtd (c:ns69ctx) (v:real^2) (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N)
               (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    if p IN ns_ldom (ns69_h c) then ns_tdir v (Fp lab) p else vec 0`;;

let ns_pf_wc_gcz = new_definition
 `ns_pf_wc_gcz (c:ns69ctx) (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N)
               (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    if p IN ns_ldom (ns69_h c) then ns_cop_z (ns69_h c) (ns_lband lab) (Fp lab) p else vec 0`;;

let ns_pf_wc_gcr = new_definition
 `ns_pf_wc_gcr (c:ns69ctx) (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N)
               (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    if p IN ns_ldom (ns69_h c) then ns_cop_r (ns69_h c) (ns_lband lab) (Fp lab) p else vec 0`;;

let NS_PF_WC_GTD_EQ = prove
 (`!(c:ns69ctx) v (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns_pf_wc_gtd c v Fp =
     (\lab p. v$1 % ns_pf_wc_gpd c 4 Fp lab p + v$2 % ns_pf_wc_gpd c 5 Fp lab p)`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_gtd; ns_pf_wc_gpd; ns_tdir] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_LID]);;

let NS_PF_WC_GCZ_EQ = prove
 (`!(c:ns69ctx) (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns_pf_wc_gcz c Fp = (\lab p. ns_beps (ns69_h c) (ns_lband lab) % ns_pf_wc_gpd c 2 Fp lab p)`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_gcz; ns_pf_wc_gpd; ns_cop_z] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO]);;

let NS_PF_WC_GCR_EQ = prove
 (`!(c:ns69ctx) (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns_pf_wc_gcr c Fp =
     (\lab p. ns_pf_wc_gpd c 1 Fp lab p +
              Cx(ns_Mfac (ns69_h c) (ns_lband lab) * ns_dr (ns69_h c) *
                 fstcart p$1 rpow (ns_dr (ns69_h c) - &1)) * ns_pf_wc_gtd c ns_vr Fp lab p)`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_gcr; ns_pf_wc_gpd; ns_pf_wc_gtd; ns_cop_r; COMPLEX_CMUL] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]);;

let NS_PF_WC_CUT_GTD = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha v (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\ ns_wcls_cut c g P alpha Fp
     ==> ns_wcls_cut c g P alpha (ns_pf_wc_gtd c v Fp)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_WC_GTD_EQ] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  MATCH_MP_TAC NS_PF_WC_CUT_ADD2 THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_WC_CUT_RCONST THEN EXISTS_TAC `us:real` THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC NS_PF_WC_CUT_GPD THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let NS_PF_WC_CUT_GCZ = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\ ns_wcls_cut c g P alpha Fp
     ==> ns_wcls_cut c g P (alpha + &1) (ns_pf_wc_gcz c Fp)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_WC_GCZ_EQ] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  MATCH_MP_TAC NS_PF_WC_CUT_RCMUL THEN MAP_EVERY EXISTS_TAC [`us:real`; `&1`] THEN
  ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_MUL_LID] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_WC_CUT_GPD THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let NS_PF_WC_CUT_GCR = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\ ns_wcls_cut c g P alpha Fp
     ==> ns_wcls_cut c g P (alpha - ns_kap) (ns_pf_wc_gcr c Fp)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_WC_GCR_EQ] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  MATCH_MP_TAC NS_PF_WC_CUT_ADDM THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `alpha:real`; `--ns_kap + alpha`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_WC_CUT_GPD THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC NS_PF_WC_CUT_MULT THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_WC_MULT_DRC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_WC_CUT_GTD THEN EXISTS_TAC `us:real` THEN
      ASM_REWRITE_TAC[]]]);;

print_string "NS_PF_WC_G17E_LOADED\n";;

(* ========================================================================= *)
(* Fragment g18: cross and dot products with the phase normal keep the cut  *)
(* class; the velocity amplitude of a cut potential is a cut amplitude half *)
(* a class lower (Lemma 7.7's bookkeeping for (7.38)); |n|^2 is a          *)
(* multiplier.  Context: the normal context ns_pf_cov_nctx and bands >= 8. *)
(* ========================================================================= *)

let NS_PF_WC_CUT_NMUL = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 P beta a (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_nctx c g us c0 /\ (!lab v. &0 <= P lab v) /\
     ns_wcls_cut c g P beta Fp
     ==> ns_wcls_cut c g P beta (\lab p. Cx(ns_lnorm c g us lab p$a) * Fp lab p)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [REAL_ARITH `beta = &0 + beta`] THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULT THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_WC_MULT_LNORM THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[]);;

let NS_PF_WC_CUT_CCROSS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 P beta (D:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) i.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_nctx c g us c0 /\ (!lab v. &0 <= P lab v) /\
     (!j. 1 <= j /\ j <= 3 ==> ns_wcls_cut c g P beta (\lab. D lab j))
     ==> ns_wcls_cut c g P beta (\lab p. ns_ccross (ns_lnorm c g us lab p) (\j. D lab j p) i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a j. 1 <= j /\ j <= 3
                      ==> ns_wcls_cut c g P beta
                            (\lab p. Cx(ns_lnorm c g us lab p$a) *
                                     (D:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab j p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_CUT_NMUL THEN
    EXISTS_TAC `c0:real` THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ns_ccross] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC NS_PF_WC_CUT_SUBM THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `beta:real`; `beta:real`] THEN
    ASM_SIMP_TAC[REAL_LE_REFL; ARITH];
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_WC_CUT_SUBM THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `beta:real`; `beta:real`] THEN
  ASM_SIMP_TAC[REAL_LE_REFL; ARITH]);;

let NS_PF_WC_CUT_CDOT = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 P beta (D:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_nctx c g us c0 /\ (!lab v. &0 <= P lab v) /\
     (!j. 1 <= j /\ j <= 3 ==> ns_wcls_cut c g P beta (\lab. D lab j))
     ==> ns_wcls_cut c g P beta (\lab p. ns_cdot (ns_lnorm c g us lab p) (\j. D lab j p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= 3
                    ==> ns_wcls_cut c g P beta
                          (\lab p. Cx(ns_lnorm c g us lab p$j) *
                                   (D:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab j p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_CUT_NMUL THEN
    EXISTS_TAC `c0:real` THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cdot; VSUM_3] THEN
  REPEAT(MATCH_MP_TAC NS_PF_WC_CUT_ADD2 THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

(* The velocity amplitude of a cut potential family.                         *)
let NS_PF_WC_VAMP_CUT_GEN = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 beta
    (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (k:int) i.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_nctx c g us c0 /\
     (!j. 1 <= j /\ j <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) beta (\lab. D lab k j)) /\
     1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (beta - &1 / &2) (\lab. ns_vamp c g us D lab k i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  SUBGOAL_THEN `!lab v. &0 <= ns_lenv c g us lab v` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[ns_vamp; GSYM ns_lnorm] THEN
  MATCH_MP_TAC NS_PF_WC_CUT_ADDM THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `--(&1 / &2) + beta`; `beta - ns_kap`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_WC_CUT_CCONST THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_WC_CUT_MULT THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_WC_MULT_KK THEN EXISTS_TAC `k:int` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_WC_CUT_CCROSS THEN EXISTS_TAC `c0:real` THEN ASM_SIMP_TAC[ETA_AX]];
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_COV_REM_CUT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`)) (concl th))) THEN
    ASM_REWRITE_TAC[]]);;

print_string "NS_PF_WC_G18A_LOADED\n";;

(* ========================================================================= *)
(* Fragment g19: the phase transport defect.  Line derivatives of the phase *)
(* remainder crem along the chart time direction and along v_t (where       *)
(* cfac tdir_vt v = 1); the angular frequency aint = k m p; the defect       *)
(* ct + b k n_1 + F aint + G k n_3 in the reduced form (the paper's E of     *)
(* (9.2), gain 1/2): k [b n_1 + eps v (p d3F + pz d3G) - G eps v (p d2F +   *)
(* pz d2G)].                                                                 *)
(* ========================================================================= *)

(* The real derivative along a line of a differentiable map into R^1.       *)
let NS_PF_WC_LINE_FD = prove
 (`!(f:real^M->real^1) x v.
     f differentiable at x
     ==> ((\t. drop(f(x + t % v))) has_real_derivative drop(frechet_derivative f (at x) v)) (atreal (&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT] THEN
  SUBGOAL_THEN `lift o (\t. drop((f:real^M->real^1)(x + t % v))) o drop = f o (\t. x + drop t % v)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `(\d:real^1. drop(frechet_derivative (f:real^M->real^1) (at x) v) % d) =
                frechet_derivative f (at x) o (\d. drop d % v)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `d:real^1` THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_CMUL (MATCH_MP LINEAR_FRECHET_DERIVATIVE th)]) THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN REWRITE_TAC[HAS_DERIVATIVE_LINE_PARAM] THEN
  REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]);;

let NS_PF_WC_LINE_PD = prove
 (`!(phi:real^3->real) x i.
     (lift o phi) differentiable at x
     ==> ((\t. phi(x + t % basis i)) has_real_derivative ns_d1 i phi x) (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `basis i:real^3` o MATCH_MP NS_PF_WC_LINE_FD) THEN
  REWRITE_TAC[o_THM; LIFT_DROP; ns_d1; partial_derivative]);;

(* The phase remainder along the chart time direction e3.                    *)
let NS_PF_WC_CREM_LINE3 = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (p:real^(3,2)finite_sum).
     ns69_fixed c /\ &0 < (fstcart p)$1 /\ &0 < (fstcart p)$3
     ==> ((\t. ns_pf_sb_crem c g us lab m (p + t % basis 3)) has_real_derivative
          --((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
             ns_vcoord c g lab (sndcart p) *
             (ns_lp c g us lab * ns_d1 3 (ns_bF c (ns_lband lab)) (fstcart p) +
              ns_lpz c g us lab * ns_d1 3 (ns_bG c (ns_lband lab)) (fstcart p)))) (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC NS_PF_WC_BASIS32 THEN STRIP_TAC THEN
  ABBREV_TAC `x = fstcart(p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `v0 = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `kk = ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m` THEN
  SUBGOAL_THEN `(lift o ns_bF c (ns_lband lab)) differentiable at x /\
                (lift o ns_bG c (ns_lband lab)) differentiable at x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_WC_OPEN_X13; IN_ELIM_THM; o_DEF; NS_PF_SB_BF_SMOOTH; NS_PF_SB_BG_SMOOTH];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  EXISTS_TAC `\t. kk * (ns_lpz c g us lab / ns_beps (ns69_h c) (ns_lband lab) * (x:real^3)$2 +
                        ns_lx0 c g us lab * x$1) -
                  kk * v0 * (ns_lp c g us lab * ns_bF c (ns_lband lab) (x + t % basis 3) +
                             ns_lpz c g us lab * ns_bG c (ns_lband lab) (x + t % basis 3))` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_pf_sb_crem; FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL] THEN
    ASM_REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN EXPAND_TAC "kk" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `--(kk * v0 * (ns_lp c g us lab * ns_d1 3 (ns_bF c (ns_lband lab)) x +
                             ns_lpz c g us lab * ns_d1 3 (ns_bG c (ns_lband lab)) x)) =
                &0 - kk * v0 * (ns_lp c g us lab * ns_d1 3 (ns_bF c (ns_lband lab)) x +
                                ns_lpz c g us lab * ns_d1 3 (ns_bG c (ns_lband lab)) x)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN MATCH_MP_TAC NS_PF_WC_LINE_PD THEN
  ASM_REWRITE_TAC[]);;

print_string "NS_PF_WC_G19A_LOADED\n";;

let NS_PF_WC_AFFINE_DERIV = prove
 (`!b0 b1. ((\t. b0 + b1 * t) has_real_derivative b1) (atreal (&0))`,
  REPEAT GEN_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\t:real. t`; `&1`; `b1:real`; `&0`] HAS_REAL_DERIVATIVE_LMUL_ATREAL)) THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_RID] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\t:real. b0:real`; `&0`; `\t:real. b1 * t`; `b1:real`; `atreal(&0)`]
                          HAS_REAL_DERIVATIVE_ADD)) THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_ADD_LID]);;

(* The phase remainder along v_t (where the pulse coordinate moves at speed *)
(* 1 / cfac).                                                                *)
let NS_PF_WC_CREM_LINEVT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (p:real^(3,2)finite_sum).
     ns_slot_system c g /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab)
     ==> ((\t. ns_pf_sb_crem c g us lab m (p + t % pastecart (vec 0) ns_vt)) has_real_derivative
          --((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
             (ns_lp c g us lab * ns_bF c (ns_lband lab) (fstcart p) +
              ns_lpz c g us lab * ns_bG c (ns_lband lab) (fstcart p)) /
             ns_cfac (ns69_h c) (ns_lband lab))) (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `sndcart(p:real^(3,2)finite_sum)`]
         NS_PF_PHASE_VCOORD_VT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `x = fstcart(p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `v0 = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `kk = ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m` THEN
  ABBREV_TAC `cf = ns_cfac (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `A0 = ns_lp c g us lab * ns_bF c (ns_lband lab) x + ns_lpz c g us lab * ns_bG c (ns_lband lab) x` THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  EXISTS_TAC `\t. kk * (ns_lpz c g us lab / ns_beps (ns69_h c) (ns_lband lab) * (x:real^3)$2 +
                        ns_lx0 c g us lab * x$1) - kk * (v0 + t / cf) * A0` THEN
  EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_pf_sb_crem; FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
                FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_MUL_RZERO; VECTOR_ADD_RID] THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["kk"; "A0"] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\t. kk * (ns_lpz c g us lab / ns_beps (ns69_h c) (ns_lband lab) * (x:real^3)$2 +
                          ns_lx0 c g us lab * x$1) - kk * (v0 + t / cf) * A0) =
                (\t. (kk * (ns_lpz c g us lab / ns_beps (ns69_h c) (ns_lband lab) * (x:real^3)$2 +
                            ns_lx0 c g us lab * x$1) - kk * v0 * A0) + --(kk * A0 / cf) * t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_WC_AFFINE_DERIV]);;

(* The chart time derivative of the phase remainder (ct of the lifted wave). *)
let NS_PF_WC_CT_FORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_slot_system c g /\ &0 < (fstcart p)$1 /\ &0 < (fstcart p)$3 /\
     sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab)
     ==> ns_pf_wc_ct c g us lab m p =
         ns_beps (ns69_h c) (ns_lband lab) *
         ((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
          ns_vcoord c g lab (sndcart p) *
          (ns_lp c g us lab * ns_d1 3 (ns_bF c (ns_lband lab)) (fstcart p) +
           ns_lpz c g us lab * ns_d1 3 (ns_bG c (ns_lband lab)) (fstcart p))) -
         (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
         (ns_lp c g us lab * ns_bF c (ns_lband lab) (fstcart p) +
          ns_lpz c g us lab * ns_bG c (ns_lband lab) (fstcart p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p. lift(ns_pf_sb_crem c g us lab m p)) differentiable at (p:real^(3,2)finite_sum)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | (&0 < (fstcart p)$1 /\ &0 < (fstcart p)$3) /\
                                          sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
    ASM_SIMP_TAC[NS_PF_SB_OPEN_CREM_DOM; NS_PF_SB_CREM_SMOOTH; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_cfac (ns69_h c) (ns_lband lab) = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_cfac] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_LABELS_TG THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_wc_ct; ns_cop_t; DROP_ADD; DROP_CMUL; DROP_NEG] THEN
  ASM_SIMP_TAC[NS_PF_PHASE_TDIR_FD] THEN REWRITE_TAC[partial_derivative] THEN
  MP_TAC(ISPECL [`\p. lift(ns_pf_sb_crem c g us lab m p)`; `p:real^(3,2)finite_sum`;
                 `basis 3:real^(3,2)finite_sum`;
                 `--((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
                     ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) *
                     (ns_lp c g us lab * ns_d1 3 (ns_bF c (ns_lband lab)) (fstcart(p:real^(3,2)finite_sum)) +
                      ns_lpz c g us lab * ns_d1 3 (ns_bG c (ns_lband lab)) (fstcart(p:real^(3,2)finite_sum))))`]
         NS_PF_PHASE_FD_LINE) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_CREM_LINE3 THEN ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`\p. lift(ns_pf_sb_crem c g us lab m p)`; `p:real^(3,2)finite_sum`;
                 `pastecart (vec 0) ns_vt:real^(3,2)finite_sum`;
                 `--((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
                     (ns_lp c g us lab * ns_bF c (ns_lband lab) (fstcart(p:real^(3,2)finite_sum)) +
                      ns_lpz c g us lab * ns_bG c (ns_lband lab) (fstcart(p:real^(3,2)finite_sum))) /
                     ns_cfac (ns69_h c) (ns_lband lab))`]
         NS_PF_PHASE_FD_LINE) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_CREM_LINEVT THEN ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  UNDISCH_TAC `~(ns_cfac (ns69_h c) (ns_lband lab) = &0)` THEN CONV_TAC REAL_FIELD);;

let NS_PF_WC_AINT_KK = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int).
     ns_pf_sb_aint c g us lab m = (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ns_lp c g us lab`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_sb_aint; ns_lp] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_KFREQ_POS) THEN CONV_TAC REAL_FIELD);;

print_string "NS_PF_WC_G19B_LOADED\n";;

(* The reduced phase transport defect.                                       *)
let ns_pf_wc_edef = new_definition
 `ns_pf_wc_edef (c:ns69ctx) (g:ns69geo) us lab (m:int) (p:real^(3,2)finite_sum) =
    (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
    (ns_bb c (ns_lband lab) (fstcart p) * ns_lnorm c g us lab p$1 +
     ns_beps (ns69_h c) (ns_lband lab) * ns_vcoord c g lab (sndcart p) *
     (ns_lp c g us lab * ns_d1 3 (ns_bF c (ns_lband lab)) (fstcart p) +
      ns_lpz c g us lab * ns_d1 3 (ns_bG c (ns_lband lab)) (fstcart p)) -
     ns_bG c (ns_lband lab) (fstcart p) * ns_beps (ns69_h c) (ns_lband lab) *
     ns_vcoord c g lab (sndcart p) *
     (ns_lp c g us lab * ns_d1 2 (ns_bF c (ns_lband lab)) (fstcart p) +
      ns_lpz c g us lab * ns_d1 2 (ns_bG c (ns_lband lab)) (fstcart p)))`;;

let NS_PF_WC_E_FORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_slot_system c g /\ &0 < (fstcart p)$1 /\ &0 < (fstcart p)$3 /\
     sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab)
     ==> ns_pf_wc_ct c g us lab m p +
         ns_bb c (ns_lband lab) (fstcart p) *
         (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab p$1) +
         ns_bF c (ns_lband lab) (fstcart p) * ns_pf_sb_aint c g us lab m +
         ns_bG c (ns_lband lab) (fstcart p) *
         (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab p$3) =
         ns_pf_wc_edef c g us lab m p`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_WC_CT_FORM] THEN
  REWRITE_TAC[NS_PF_WC_AINT_KK; ns_pf_wc_edef] THEN
  REWRITE_TAC[ns_lnorm; ns_pnormal; VECTOR_3] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Atomic multipliers of the remainder.                                      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_MULT_BB = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g
     ==> ns_pf_wc_mult c g (&1) (\lab p. Cx(ns_bb c (ns_lband lab) (fstcart p)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_FJETS_MULT THEN ASM_SIMP_TAC[NS_PF_WC_FJETS_BB; ETA_AX]);;

let NS_PF_WC_MULT_BF = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g
     ==> ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_bF c (ns_lband lab) (fstcart p)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_FJETS_MULT THEN ASM_SIMP_TAC[NS_PF_WC_FJETS_BF; ETA_AX]);;

let NS_PF_WC_MULT_BG = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g
     ==> ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_bG c (ns_lband lab) (fstcart p)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_FJETS_MULT THEN ASM_SIMP_TAC[NS_PF_WC_FJETS_BG; ETA_AX]);;

(* Slow partials of a uniformly bounded family.                              *)
let NS_PF_WC_MULT_D1 = prove
 (`!(c:ns69ctx) (g:ns69geo) mu (phi:num->real^3->real) j.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ 1 <= j /\ j <= 3 /\
     ns_pf_wc_fjets c mu phi
     ==> ns_pf_wc_mult c g mu (\lab p. Cx(ns_d1 j (phi (ns_lband lab)) (fstcart p)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `mu:real`;
                 `\n x. drop(partial_derivative j (\x. lift((phi:num->real^3->real) n x)) x)`]
         NS_PF_WC_FJETS_MULT) THEN
  ASM_SIMP_TAC[NS_PF_WC_FJETS_PD] THEN REWRITE_TAC[ns_d1; o_DEF]);;

let NS_PF_WC_MULT_X1POW = prove
 (`!(c:ns69ctx) (g:ns69geo) e.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g
     ==> ns_pf_wc_mult c g (&0) (\lab p. Cx(fstcart p$1 rpow e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `&0`; `\(n:num) (x:real^3). x$1 rpow e`] NS_PF_WC_FJETS_MULT) THEN
  ASM_SIMP_TAC[NS_PF_WC_FJETS_X1POW]);;

let NS_PF_WC_MULT_LCONST = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_lp c g us lab)) /\
         ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_lpz c g us lab))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `Cl:real` STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_LCONST_ALL) THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_WC_MULT_RCONST THEN EXISTS_TAC `Cl:real` THEN
  ASM_REWRITE_TAC[RPOW_0; REAL_MUL_RID] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(REAL_ARITH `&0 <= abs(ns_lp c g us lab) /\ &0 <= abs(ns_lpz c g us lab) /\
                     &0 <= abs(ns_lx0 c g us lab)`) THEN REAL_ARITH_TAC);;

print_string "NS_PF_WC_G19C_LOADED\n";;

let NS_PF_WC_MULT_MULX = prove
 (`!(c:ns69ctx) (g:ns69geo) mu mu1 mu2 (M1:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) M2.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     ns_pf_wc_mult c g mu1 M1 /\ ns_pf_wc_mult c g mu2 M2 /\ mu1 + mu2 = mu
     ==> ns_pf_wc_mult c g mu (\lab p. M1 lab p * M2 lab p)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NS_PF_WC_MULT_MUL THEN ASM_REWRITE_TAC[]);;

let NS_PF_WC_MULT_SUB = prove
 (`!(c:ns69ctx) (g:ns69geo) mu (M1:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) M2.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     ns_pf_wc_mult c g mu M1 /\ ns_pf_wc_mult c g mu M2
     ==> ns_pf_wc_mult c g mu (\lab p. M1 lab p - M2 lab p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VECTOR_SUB] THEN MATCH_MP_TAC NS_PF_WC_MULT_ADD THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_WC_MULT_NEG THEN ASM_REWRITE_TAC[]);;

(* The reduced phase transport defect is a multiplier of exponent 1/2.       *)
let NS_PF_WC_MULT_EDEF = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 (m:int).
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_nctx c g us c0
     ==> ns_pf_wc_mult c g (&1 / &2) (\lab p. Cx(ns_pf_wc_edef c g us lab m p))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  SUBGOAL_THEN
   `ns_pf_wc_mult c g (&1) (\lab p. Cx(ns_bb c (ns_lband lab) (fstcart p))) /\
    ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_bG c (ns_lband lab) (fstcart p))) /\
    ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_lnorm c g us lab p$1)) /\
    ns_pf_wc_mult c g (&1) (\lab p. Cx(ns_beps (ns69_h c) (ns_lband lab))) /\
    ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_vcoord c g lab (sndcart p))) /\
    ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_lp c g us lab)) /\
    ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_lpz c g us lab)) /\
    (!j. 1 <= j /\ j <= 3
         ==> ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_d1 j (ns_bF c (ns_lband lab)) (fstcart p))) /\
             ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_d1 j (ns_bG c (ns_lband lab)) (fstcart p)))) /\
    ns_pf_wc_mult c g (--(&1 / &2))
      (\lab p. Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_WC_MULT_BB; NS_PF_WC_MULT_BG; NS_PF_WC_MULT_EPS] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_WC_MULT_LNORM THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_WC_MULT_V THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_WC_MULT_LCONST) THEN ASM_SIMP_TAC[];
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_WC_MULT_LCONST) THEN ASM_SIMP_TAC[];
      GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_WC_MULT_D1 THEN
      ASM_SIMP_TAC[NS_PF_WC_FJETS_BF; NS_PF_WC_FJETS_BG; ETA_AX];
      MATCH_MP_TAC NS_PF_WC_MULT_KK THEN EXISTS_TAC `m:int` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_wc_edef] THEN GEN_REWRITE_TAC (RAND_CONV o ABS_CONV o ABS_CONV) [CX_MUL] THEN
  MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN
  MAP_EVERY EXISTS_TAC [`--(&1 / &2)`; `&1`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  REWRITE_TAC[CX_MUL; CX_ADD; CX_SUB] THEN
  MATCH_MP_TAC NS_PF_WC_MULT_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_WC_MULT_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&0`; `&0`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_PF_WC_MULT_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&0`; `&0`] THEN
    ASM_SIMP_TAC[ARITH] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&0`; `&1`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&0`; `&0`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_PF_WC_MULT_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&0`; `&0`] THEN
    ASM_SIMP_TAC[ARITH] THEN REAL_ARITH_TAC]);;

print_string "NS_PF_WC_G19D_LOADED\n";;

(* ========================================================================= *)
(* Fragment g20: the hypotheses of Proposition 9.1 as a predicate, the     *)
(* families of the expansion (velocity amplitude a = vamp C, its remainder *)
(* part r = curlrem C, vamp a) at the harmonic m, and their cut classes.   *)
(* ========================================================================= *)

let ns_pf_wc_hyp = new_definition
 `ns_pf_wc_hyp (c:ns69ctx) (g:ns69geo) us alpha (m:int)
     (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
     (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
     (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) <=>
    ~(m = &0) /\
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

(* The analytic context: a setup, bands >= 8 and the normal context.         *)
let ns_pf_wc_ctx = new_definition
 `ns_pf_wc_ctx (c:ns69ctx) (g:ns69geo) us c0 <=>
    ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_nctx c g us c0`;;

let NS_PF_WC_LENV_NN = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v. &0 <= ns_lenv c g us lab v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_POS_LE]);;

let NS_PF_WC_CTX_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0.
     ns_pf_wc_ctx c g us c0
     ==> ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_nctx c g us c0 /\
         ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ &0 < us /\
         &0 < ns69_h c /\ ns69_h c < &1 / &100 /\ open(ns_ldom(ns69_h c)) /\
         &0 < ns69g_r0 g /\ 1 <= ns69g_n0 g /\ ns_slow_partition (ns69g_sm g) /\
         (!lab v. &0 <= ns_lenv c g us lab v) /\ ns_pf_wc_l77 c g us`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_wc_ctx] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_SETUP_FACTS) THEN
  ASM_REWRITE_TAC[NS_PF_WC_LENV_NN] THEN
  REWRITE_TAC[ns_pf_wc_l77] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`] NS_PF_COV_CURL_CLASS) THEN
  ASM_REWRITE_TAC[]);;

(* The families of the expansion at the harmonic m.                          *)
let ns_pf_wc_af = new_definition
 `ns_pf_wc_af (c:ns69ctx) (g:ns69geo) us (m:int)
              (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
              (lab:num#(int#int#int)#bool) j (p:real^(3,2)finite_sum) =
    ns_vamp c g us (ns_pf_wc_cut c g us m t) lab m j p`;;

let ns_pf_wc_rf = new_definition
 `ns_pf_wc_rf (c:ns69ctx) (g:ns69geo) us (m:int)
              (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
              (lab:num#(int#int#int)#bool) j (p:real^(3,2)finite_sum) =
    ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_wc_cut c g us m t lab m) j p`;;

let ns_pf_wc_vaf = new_definition
 `ns_pf_wc_vaf (c:ns69ctx) (g:ns69geo) us (m:int)
               (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
               (lab:num#(int#int#int)#bool) j (p:real^(3,2)finite_sum) =
    ns_vamp c g us (\lab k i p. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k i p) lab m j p`;;

(* The classes P1 of the stored potential and pressure, and of the vamp     *)
(* iterates, at both harmonics.                                              *)
let NS_PF_WC_CLASSES_P1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr
     ==> (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
                      (\lab. ns_pf_wc_cut c g us m t lab k i)) /\
         (!k. k IN {m, --m}
              ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. ns_pf_wc_cpr c g m pr lab k)) /\
         (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                ==> ns_wcls c g (ns_lenv c g us) alpha
                      (\lab. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MATCH_MP_TAC NS_PF_WC_P1 THEN EXISTS_TAC `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex` THEN
  UNDISCH_TAC `ns_pf_wc_hyp c g us alpha m f t pr` THEN REWRITE_TAC[ns_pf_wc_hyp] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_PF_WC_CLASSES_VAMP = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr
     ==> (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) alpha
                      (\lab. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k i)) /\
         (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (alpha - &1 / &2)
                      (\lab. ns_vamp c g us
                               (\lab k i p. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k i p) lab k i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_CLASSES_P1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
          ==> ns_wcls_cut c g (ns_lenv c g us) alpha
                (\lab. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha + &1 / &2`;
                   `ns_pf_wc_cut c g us m t`; `k:int`; `i:num`] NS_PF_WC_VAMP_CUT_GEN) THEN
    ASM_SIMP_TAC[REAL_ARITH `(a + &1 / &2) - &1 / &2 = a`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`;
                 `\lab k i p. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k i p`; `k:int`; `i:num`]
         NS_PF_WC_VAMP_CUT_GEN) THEN
  ASM_SIMP_TAC[ETA_AX]);;

print_string "NS_PF_WC_G20A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The remainder L_m(r,0) + L_rem(a,pi) of (9.1)-(9.2) and the tail          *)
(* f + L_m(t_cut, pi_cut) at the harmonic m.                                 *)
(* ------------------------------------------------------------------------- *)

(* Base derivatives and connections (gain 1).                                *)
let ns_pf_wc_bcx = new_definition
 `ns_pf_wc_bcx (c:ns69ctx) (g:ns69geo) us (m:int)
               (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
               (lab:num#(int#int#int)#bool) i (p:real^(3,2)finite_sum) =
    if i = 1
    then Cx(ns_d1 1 (ns_bb c (ns_lband lab)) (fstcart p)) * ns_pf_wc_af c g us m t lab 1 p +
         Cx(ns_beps (ns69_h c) (ns_lband lab) * ns_d1 2 (ns_bb c (ns_lband lab)) (fstcart p)) *
         ns_pf_wc_af c g us m t lab 3 p
    else if i = 2
    then Cx(ns_bb c (ns_lband lab) (fstcart p) * fstcart p$1 rpow --(&1)) * ns_pf_wc_af c g us m t lab 2 p +
         Cx(ns_beps (ns69_h c) (ns_lband lab) *
            (fstcart p$1 * ns_d1 2 (ns_bF c (ns_lband lab)) (fstcart p))) *
         ns_pf_wc_af c g us m t lab 3 p
    else Cx(ns_beps (ns69_h c) (ns_lband lab) * ns_d1 2 (ns_bG c (ns_lband lab)) (fstcart p)) *
         ns_pf_wc_af c g us m t lab 3 p`;;

(* The pressure-amplitude gradient (gain 1/2 - kappa).                       *)
let ns_pf_wc_ptx = new_definition
 `ns_pf_wc_ptx (c:ns69ctx) (g:ns69geo) (m:int) (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
               (lab:num#(int#int#int)#bool) i (p:real^(3,2)finite_sum) =
    if i = 1 then ns_pf_wc_gcr c (\lab. ns_pf_wc_cpr c g m pr lab m) lab p
    else if i = 2 then Cx(&0)
    else ns_pf_wc_gcz c (\lab. ns_pf_wc_cpr c g m pr lab m) lab p`;;

let ns_pf_wc_xrem = new_definition
 `ns_pf_wc_xrem (c:ns69ctx) (g:ns69geo) us (m:int)
     (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
     (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
     (lab:num#(int#int#int)#bool) i (p:real^(3,2)finite_sum) =
    Cx(ns_cfac (ns69_h c) (ns_lband lab)) * ns_pf_wc_gtd c ns_vt (\lab. ns_pf_wc_rf c g us m t lab i) lab p +
    ns_cmatv (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
             (\j. ns_pf_wc_rf c g us m t lab j p) i +
    Cx(real_of_int m pow 2 * ns_ldamp c g us lab p) * ns_pf_wc_rf c g us m t lab i p +
    ii * Cx(ns_pf_wc_edef c g us lab m p) * ns_pf_wc_af c g us m t lab i p +
    Cx(--(ns_beps (ns69_h c) (ns_lband lab))) * ns_pf_wc_gpd c 3 (\lab. ns_pf_wc_af c g us m t lab i) lab p +
    Cx(ns_bb c (ns_lband lab) (fstcart p)) * ns_pf_wc_gcr c (\lab. ns_pf_wc_af c g us m t lab i) lab p +
    Cx(ns_bG c (ns_lband lab) (fstcart p)) * ns_pf_wc_gcz c (\lab. ns_pf_wc_af c g us m t lab i) lab p +
    ns_pf_wc_bcx c g us m t lab i p +
    ns_pf_wc_ptx c g m pr lab i p +
    Cx(ns_beps (ns69_h c) (ns_lband lab)) *
      (ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
       ns_ccross (ns_lnorm c g us lab p)
                 (\j. ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_wc_af c g us m t lab) j p) i) +
    Cx(ns_beps (ns69_h c) (ns_lband lab)) *
      ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_wc_vaf c g us m t lab) i p +
    Cx(--(ns_beps (ns69_h c) (ns_lband lab) * (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) pow 2)) *
      (Cx(ns_lnorm c g us lab p$i) * ns_cdot (ns_lnorm c g us lab p) (\j. ns_pf_wc_rf c g us m t lab j p))`;;

let ns_pf_wc_tail0 = new_definition
 `ns_pf_wc_tail0 (c:ns69ctx) (g:ns69geo) us (m:int)
     (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
     (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
     (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
     (lab:num#(int#int#int)#bool) i (p:real^(3,2)finite_sum) =
    f lab i p +
    Cx(ns_cfac (ns69_h c) (ns_lband lab)) * ns_pf_wc_gtd c ns_vt (\lab. ns_pf_wc_tk c g m t lab m i) lab p +
    ns_cmatv (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
             (\j. ns_pf_wc_tk c g m t lab m j p) i +
    Cx(real_of_int m pow 2 * ns_ldamp c g us lab p) * ns_pf_wc_tk c g m t lab m i p +
    ii * (Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
          (Cx(ns_lnorm c g us lab p$i) * ns_pf_wc_cpr c g m pr lab m p))`;;

print_string "NS_PF_WC_G20B_LOADED\n";;

(* ========================================================================= *)
(* Fragment g21: classes of the families and of the remainder terms.        *)
(* ========================================================================= *)

let NS_PF_WC_MULT_X1 = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g
     ==> ns_pf_wc_mult c g (&0) (\lab p. Cx(fstcart p$1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `&1`] NS_PF_WC_MULT_X1POW) THEN
  ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1]);;

let NS_PF_WC_MULT_RNUM = prove
 (`!(c:ns69ctx) (g:ns69geo) r. ns69_fixed c ==> ns_pf_wc_mult c g (&0) (\lab p. Cx r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `&0`; `abs r`; `\lab:num#(int#int#int)#bool. r:real`]
         NS_PF_WC_MULT_RCONST) THEN
  ASM_REWRITE_TAC[RPOW_0; REAL_MUL_RID; REAL_LE_REFL]);;

let NS_PF_WC_MULT_NN = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0.
     ns_pf_wc_ctx c g us c0
     ==> ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  SUBGOAL_THEN `!a. ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_lnorm c g us lab p$a))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_WC_MULT_LNORM THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[DOT_3; CX_ADD; CX_MUL] THEN
  REPEAT(MATCH_MP_TAC NS_PF_WC_MULT_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&0`; `&0`] THEN
  ASM_REWRITE_TAC[REAL_ADD_LID]);;

let NS_PF_WC_MULT_KMAT = prove
 (`!(c:ns69ctx) (g:ns69geo) a b.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ 1 <= a /\ a <= 3 /\ 1 <= b /\ b <= 3
     ==> ns_pf_wc_mult c g (&0)
           (\lab p. Cx((ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))$a$b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_bF c (ns_lband lab) (fstcart p))) /\
                ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_d1 1 (ns_bF c (ns_lband lab)) (fstcart p))) /\
                ns_pf_wc_mult c g (&0) (\lab p. Cx(ns_d1 1 (ns_bG c (ns_lband lab)) (fstcart p))) /\
                ns_pf_wc_mult c g (&0) (\lab p. Cx(fstcart p$1)) /\
                (!r. ns_pf_wc_mult c g (&0) (\lab p. Cx r))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_WC_MULT_BF; NS_PF_WC_MULT_X1; NS_PF_WC_MULT_RNUM] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_WC_MULT_D1 THEN ASM_SIMP_TAC[NS_PF_WC_FJETS_BF; NS_PF_WC_FJETS_BG; ETA_AX; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a = 1 \/ a = 2 \/ a = 3) /\ (b = 1 \/ b = 2 \/ b = 3)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  REWRITE_TAC[ns_Kmat; VECTOR_3] THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[CX_NEG; CX_MUL] THEN MATCH_MP_TAC NS_PF_WC_MULT_NEG THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&0`; `&0`] THEN
    ASM_REWRITE_TAC[REAL_ADD_LID];
    REWRITE_TAC[CX_ADD; CX_MUL] THEN MATCH_MP_TAC NS_PF_WC_MULT_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&0`; `&0`] THEN
    ASM_REWRITE_TAC[REAL_ADD_LID]]);;

print_string "NS_PF_WC_G21A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Classes of the families.                                                  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_FAMILY_CLASSES = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr
     ==> (!j. 1 <= j /\ j <= 3
              ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
                    (\lab. ns_pf_wc_rf c g us m t lab j) /\
                  ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_pf_wc_af c g us m t lab j) /\
                  ns_wcls_cut c g (ns_lenv c g us) (alpha - &1 / &2) (\lab. ns_pf_wc_vaf c g us m t lab j) /\
                  ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_pf_wc_tk c g m t lab m j) /\
                  ns_wcls_cut c g (ns_lenv c g us) (alpha - ns_kap)
                    (\lab. ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_wc_af c g us m t lab) j) /\
                  ns_wcls_cut c g (ns_lenv c g us) (alpha - &1 / &2 - ns_kap)
                    (\lab. ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_wc_vaf c g us m t lab) j)) /\
         ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. ns_pf_wc_cpr c g m pr lab m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_CLASSES_P1) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_CLASSES_VAMP) THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "va") (LABEL_TAC "vva")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cu") (CONJUNCTS_THEN2 (LABEL_TAC "cp") (K ALL_TAC))) THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= 3
                    ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_pf_wc_af c g us m t lab j)`
  (LABEL_TAC "af") THENL
   [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [GSYM ETA_AX] THEN REWRITE_TAC[ns_pf_wc_af] THEN
    REWRITE_TAC[ETA_AX] THEN USE_THEN "va" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= 3
                    ==> ns_wcls_cut c g (ns_lenv c g us) (alpha - &1 / &2)
                          (\lab. ns_pf_wc_vaf c g us m t lab j)`
  (LABEL_TAC "vaf") THENL
   [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [GSYM ETA_AX] THEN REWRITE_TAC[ns_pf_wc_vaf] THEN
    REWRITE_TAC[ETA_AX] THEN USE_THEN "vva" (MATCH_MP_TAC o REWRITE_RULE[ETA_AX]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "cp" MATCH_MP_TAC THEN REWRITE_TAC[]] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [GSYM ETA_AX] THEN REWRITE_TAC[ns_pf_wc_rf] THEN
    REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN `alpha + &1 / &2 - ns_kap = (alpha + &1 / &2) - ns_kap` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_COV_REM_CUT THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "cu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "af" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "vaf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_WC_TK_CLASS THEN
    EXISTS_TAC `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex` THEN
    UNDISCH_TAC `ns_pf_wc_hyp c g us alpha m f t pr` THEN REWRITE_TAC[ns_pf_wc_hyp] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
    MATCH_MP_TAC NS_PF_COV_REM_CUT THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ETA_AX] THEN USE_THEN "af" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_COV_REM_CUT THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ETA_AX] THEN USE_THEN "vaf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_WC_G21B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Flexible product rule and the multipliers of the remainder.               *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_CUT_MULTX = prove
 (`!(c:ns69ctx) (g:ns69geo) us P mu beta gamma (M:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ (!lab v. &0 <= P lab v) /\
     ns_pf_wc_mult c g mu M /\ ns_wcls_cut c g P beta Fp /\ gamma <= mu + beta
     ==> ns_wcls_cut c g P gamma (\lab p. M lab p * Fp lab p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_CUT_MONO THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `mu + beta:real`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULT THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[]);;

let NS_PF_WC_MULT_LDAMP = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 (m:int).
     ns_pf_wc_ctx c g us c0
     ==> ns_pf_wc_mult c g (&0) (\lab p. Cx(real_of_int m pow 2 * ns_ldamp c g us lab p))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  SUBGOAL_THEN `(\lab p. Cx(real_of_int m pow 2 * ns_ldamp c g us lab p)) =
                (\lab p. Cx(ns_beps (ns69_h c) (ns_lband lab) *
                            (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) pow 2) *
                         Cx(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM CX_MUL; ns_ldamp] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&0`; `&0`] THEN
  ASM_REWRITE_TAC[REAL_ADD_LID] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_MULT_EPSKK2 THEN EXISTS_TAC `m:int` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_WC_MULT_NN THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[]]);;

let NS_PF_WC_MULT_NEPS = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g
     ==> ns_pf_wc_mult c g (&1) (\lab p. Cx(--(ns_beps (ns69_h c) (ns_lband lab))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CX_NEG] THEN MATCH_MP_TAC NS_PF_WC_MULT_NEG THEN
  ASM_SIMP_TAC[NS_PF_WC_MULT_EPS]);;

let NS_PF_WC_MULT_NEPSKK2 = prove
 (`!(c:ns69ctx) (g:ns69geo) (m:int).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g
     ==> ns_pf_wc_mult c g (&0)
           (\lab p. Cx(--(ns_beps (ns69_h c) (ns_lband lab) *
                          (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) pow 2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CX_NEG] THEN MATCH_MP_TAC NS_PF_WC_MULT_NEG THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_WC_MULT_EPSKK2 THEN EXISTS_TAC `m:int` THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_WC_KAP_FACTS = prove
 (`&0 < ns_kap /\ ns_kap < &1 / &100`,
  REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC);;

print_string "NS_PF_WC_G21C_LOADED\n";;

(* ========================================================================= *)
(* Fragment g22: classes of the remainder terms.  Every term is in W at the  *)
(* common exponent alpha + 1/2 - kappa.                                      *)
(* ========================================================================= *)

let NS_PF_WC_XT1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab p. Cx(ns_cfac (ns69_h c) (ns_lband lab)) *
              ns_pf_wc_gtd c ns_vt (\lab. ns_pf_wc_rf c g us m t lab i) lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  MP_TAC NS_PF_WC_KAP_FACTS THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `&0`; `alpha + &1 / &2 - ns_kap`] THEN
  ASM_SIMP_TAC[NS_PF_WC_MULT_CFAC; REAL_ADD_LID; REAL_LE_REFL; ARITH_RULE `8 <= n ==> 4 <= n`] THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_WC_CUT_GTD THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[]);;

let NS_PF_WC_XT2 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab p. ns_cmatv (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
                       (\j. ns_pf_wc_rf c g us m t lab j p) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  MP_TAC NS_PF_WC_KAP_FACTS THEN STRIP_TAC THEN
  REWRITE_TAC[ns_cmatv; VSUM_3] THEN
  REPEAT(MATCH_MP_TAC NS_PF_WC_CUT_ADD2 THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `&0`; `alpha + &1 / &2 - ns_kap`] THEN
  ASM_SIMP_TAC[NS_PF_WC_MULT_KMAT; REAL_ADD_LID; REAL_LE_REFL; ARITH] THEN
  USE_THEN "fam" (MP_TAC o SPEC `1`) THEN USE_THEN "fam" (MP_TAC o SPEC `2`) THEN
  USE_THEN "fam" (MP_TAC o SPEC `3`) THEN SIMP_TAC[ARITH; ETA_AX]);;

let NS_PF_WC_XT3 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab p. Cx(real_of_int m pow 2 * ns_ldamp c g us lab p) * ns_pf_wc_rf c g us m t lab i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  MP_TAC NS_PF_WC_KAP_FACTS THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `&0`; `alpha + &1 / &2 - ns_kap`] THEN
  ASM_REWRITE_TAC[REAL_ADD_LID; REAL_LE_REFL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_MULT_LDAMP THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ETA_AX] THEN USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[]]);;

let NS_PF_WC_XT4 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab p. ii * Cx(ns_pf_wc_edef c g us lab m p) * ns_pf_wc_af c g us m t lab i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  MP_TAC NS_PF_WC_KAP_FACTS THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CUT_CCONST THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `&1 / &2`; `alpha:real`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_MULT_EDEF THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ETA_AX] THEN USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[];
    ASM_REAL_ARITH_TAC]);;

let NS_PF_WC_XT5 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab p. Cx(--(ns_beps (ns69_h c) (ns_lband lab))) *
              ns_pf_wc_gpd c 3 (\lab. ns_pf_wc_af c g us m t lab i) lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  MP_TAC NS_PF_WC_KAP_FACTS THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `&1`; `alpha:real`] THEN
  ASM_SIMP_TAC[NS_PF_WC_MULT_NEPS] THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_WC_CUT_GPD THEN ASM_REWRITE_TAC[ARITH] THEN
  USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[ETA_AX]);;

let NS_PF_WC_XT6 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab p. Cx(ns_bb c (ns_lband lab) (fstcart p)) *
              ns_pf_wc_gcr c (\lab. ns_pf_wc_af c g us m t lab i) lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  MP_TAC NS_PF_WC_KAP_FACTS THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `&1`; `alpha - ns_kap`] THEN
  ASM_SIMP_TAC[NS_PF_WC_MULT_BB] THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_WC_CUT_GCR THEN EXISTS_TAC `us:real` THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[ETA_AX]);;

let NS_PF_WC_XT7 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab p. Cx(ns_bG c (ns_lband lab) (fstcart p)) *
              ns_pf_wc_gcz c (\lab. ns_pf_wc_af c g us m t lab i) lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  MP_TAC NS_PF_WC_KAP_FACTS THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `&0`; `alpha + &1`] THEN
  ASM_SIMP_TAC[NS_PF_WC_MULT_BG] THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_WC_CUT_GCZ THEN EXISTS_TAC `us:real` THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[ETA_AX]);;

let NS_PF_WC_XT8 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab p. ns_pf_wc_bcx c g us m t lab i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  MP_TAC NS_PF_WC_KAP_FACTS THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_pf_wc_mult c g (&1) (\lab p. Cx(ns_d1 1 (ns_bb c (ns_lband lab)) (fstcart p))) /\
    ns_pf_wc_mult c g (&1) (\lab p. Cx(ns_beps (ns69_h c) (ns_lband lab) *
                                       ns_d1 2 (ns_bb c (ns_lband lab)) (fstcart p))) /\
    ns_pf_wc_mult c g (&1) (\lab p. Cx(ns_bb c (ns_lband lab) (fstcart p) * fstcart p$1 rpow --(&1))) /\
    ns_pf_wc_mult c g (&1) (\lab p. Cx(ns_beps (ns69_h c) (ns_lband lab) *
                                       (fstcart p$1 * ns_d1 2 (ns_bF c (ns_lband lab)) (fstcart p)))) /\
    ns_pf_wc_mult c g (&1) (\lab p. Cx(ns_beps (ns69_h c) (ns_lband lab) *
                                       ns_d1 2 (ns_bG c (ns_lband lab)) (fstcart p)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_MUL] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_WC_MULT_D1 THEN ASM_SIMP_TAC[NS_PF_WC_FJETS_BB; ETA_AX; ARITH];
      MATCH_MP_TAC NS_PF_WC_MULT_MONO THEN EXISTS_TAC `&1 + &1` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_PF_WC_MULT_MUL THEN ASM_SIMP_TAC[NS_PF_WC_MULT_EPS] THEN
      MATCH_MP_TAC NS_PF_WC_MULT_D1 THEN ASM_SIMP_TAC[NS_PF_WC_FJETS_BB; ETA_AX; ARITH];
      MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN
      ASM_SIMP_TAC[NS_PF_WC_MULT_BB; NS_PF_WC_MULT_X1POW] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN
      ASM_SIMP_TAC[NS_PF_WC_MULT_EPS] THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&0`; `&0`] THEN
      ASM_SIMP_TAC[NS_PF_WC_MULT_X1; REAL_ADD_LID] THEN
      MATCH_MP_TAC NS_PF_WC_MULT_D1 THEN ASM_SIMP_TAC[NS_PF_WC_FJETS_BF; ETA_AX; ARITH];
      MATCH_MP_TAC NS_PF_WC_MULT_MULX THEN MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN
      ASM_SIMP_TAC[NS_PF_WC_MULT_EPS] THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC NS_PF_WC_MULT_D1 THEN ASM_SIMP_TAC[NS_PF_WC_FJETS_BG; ETA_AX; ARITH]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= 3
                    ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab p. ns_pf_wc_af c g us m t lab j p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN USE_THEN "fam" (MP_TAC o SPEC `j:num`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN REWRITE_TAC[ns_pf_wc_bcx; ARITH] THEN
  REPEAT(MATCH_MP_TAC NS_PF_WC_CUT_ADD2 THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN MAP_EVERY EXISTS_TAC [`us:real`; `&1`; `alpha:real`] THEN
  ASM_SIMP_TAC[ARITH] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_WC_XT9 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab p. ns_pf_wc_ptx c g m pr lab i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  MP_TAC NS_PF_WC_KAP_FACTS THEN STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN REWRITE_TAC[ns_pf_wc_ptx; ARITH] THEN
  REWRITE_TAC[ETA_AX] THENL
   [MATCH_MP_TAC NS_PF_WC_CUT_MONO THEN MAP_EVERY EXISTS_TAC [`us:real`; `(alpha + &1 / &2) - ns_kap`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_WC_CUT_GCR THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC NS_PF_WC_CUT_ZEROFN THEN
    EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_WC_CUT_MONO THEN MAP_EVERY EXISTS_TAC [`us:real`; `(alpha + &1 / &2) + &1`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_WC_CUT_GCZ THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[]]);;

let NS_PF_WC_XT10 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab p. Cx(ns_beps (ns69_h c) (ns_lband lab)) *
              (ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
               ns_ccross (ns_lnorm c g us lab p)
                         (\j. ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_wc_af c g us m t lab) j p) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  MP_TAC NS_PF_WC_KAP_FACTS THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `&1`; `--(&1 / &2) + (alpha - ns_kap)`] THEN
  ASM_SIMP_TAC[NS_PF_WC_MULT_EPS] THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NS_PF_WC_CUT_CCONST THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `--(&1 / &2)`; `alpha - ns_kap`] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_MULT_KK THEN EXISTS_TAC `m:int` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_WC_CUT_CCROSS THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN USE_THEN "fam" (MP_TAC o SPEC `j:num`) THEN
    ASM_SIMP_TAC[]]);;

let NS_PF_WC_XT11 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab p. Cx(ns_beps (ns69_h c) (ns_lband lab)) *
              ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_wc_vaf c g us m t lab) i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  MP_TAC NS_PF_WC_KAP_FACTS THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `&1`; `alpha - &1 / &2 - ns_kap`] THEN
  ASM_SIMP_TAC[NS_PF_WC_MULT_EPS] THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[]);;

let NS_PF_WC_XT12 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab p. Cx(--(ns_beps (ns69_h c) (ns_lband lab) *
                          (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) pow 2)) *
              (Cx(ns_lnorm c g us lab p$i) * ns_cdot (ns_lnorm c g us lab p) (\j. ns_pf_wc_rf c g us m t lab j p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  MP_TAC NS_PF_WC_KAP_FACTS THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `&0`; `alpha + &1 / &2 - ns_kap`] THEN
  ASM_SIMP_TAC[NS_PF_WC_MULT_NEPSKK2; REAL_ADD_LID; REAL_LE_REFL] THEN
  MATCH_MP_TAC NS_PF_WC_CUT_NMUL THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_WC_CUT_CDOT THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN USE_THEN "fam" (MP_TAC o SPEC `j:num`) THEN
  ASM_SIMP_TAC[]);;

print_string "NS_PF_WC_G22A_LOADED\n";;

(* The remainder of the expansion is in W_(alpha + 1/2 - kappa) cut.         *)
let NS_PF_WC_XREM_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab. ns_pf_wc_xrem c g us m t pr lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [GSYM ETA_AX] THEN REWRITE_TAC[ns_pf_wc_xrem] THEN
  REPEAT(MATCH_MP_TAC NS_PF_WC_CUT_ADD2 THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  FIRST (map (fun th -> MATCH_MP_TAC
                          (SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                                  `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                                  `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                                  `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`; `i:num`] th) THEN
                        ASM_REWRITE_TAC[])
             [NS_PF_WC_XT1; NS_PF_WC_XT2; NS_PF_WC_XT3; NS_PF_WC_XT4; NS_PF_WC_XT5; NS_PF_WC_XT6;
              NS_PF_WC_XT7; NS_PF_WC_XT8; NS_PF_WC_XT9; NS_PF_WC_XT10; NS_PF_WC_XT11; NS_PF_WC_XT12]));;

(* The tail f + L_m(t_cut, pi_cut) is in W_alpha cut.                        *)
let NS_PF_WC_TAIL0_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) i.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_pf_wc_tail0 c g us m f t pr lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= 3
                    ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab p. ns_pf_wc_tk c g m t lab m j p)`
  (LABEL_TAC "tk") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN USE_THEN "fam" (MP_TAC o SPEC `j:num`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [GSYM ETA_AX] THEN REWRITE_TAC[ns_pf_wc_tail0] THEN
  REPEAT(MATCH_MP_TAC NS_PF_WC_CUT_ADD2 THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THENL
   [REWRITE_TAC[ETA_AX] THEN UNDISCH_TAC `ns_pf_wc_hyp c g us alpha m f t pr` THEN
    REWRITE_TAC[ns_pf_wc_hyp] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN MAP_EVERY EXISTS_TAC [`us:real`; `&0`; `alpha:real`] THEN
    ASM_SIMP_TAC[NS_PF_WC_MULT_CFAC; REAL_ADD_LID; REAL_LE_REFL; ARITH_RULE `8 <= n ==> 4 <= n`] THEN
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_WC_CUT_GTD THEN EXISTS_TAC `us:real` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "tk" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[ETA_AX];
    REWRITE_TAC[ns_cmatv; VSUM_3] THEN
    REPEAT(MATCH_MP_TAC NS_PF_WC_CUT_ADD2 THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
    MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN MAP_EVERY EXISTS_TAC [`us:real`; `&0`; `alpha:real`] THEN
    ASM_SIMP_TAC[NS_PF_WC_MULT_KMAT; REAL_ADD_LID; REAL_LE_REFL; ARITH];
    MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN MAP_EVERY EXISTS_TAC [`us:real`; `&0`; `alpha:real`] THEN
    ASM_SIMP_TAC[REAL_ADD_LID; REAL_LE_REFL] THEN
    MATCH_MP_TAC NS_PF_WC_MULT_LDAMP THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_WC_CUT_CCONST THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_WC_CUT_MULTX THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `--(&1 / &2)`; `alpha + &1 / &2`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_WC_MULT_KK THEN EXISTS_TAC `m:int` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_WC_CUT_NMUL THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[ETA_AX];
      REAL_ARITH_TAC]]);;

print_string "NS_PF_WC_G22B_LOADED\n";;

(* ========================================================================= *)
(* Fragment g23: the expansion identities.  a = t_cut + r on the chart     *)
(* domain; tdir splits accordingly; the base-derivative coefficients; the  *)
(* double cross product with the phase normal.                              *)
(* ========================================================================= *)

let NS_PF_WC_AF_FUN = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) t lab j.
     ns_pf_wc_af c g us m t lab j = ns_vamp c g us (ns_pf_wc_cut c g us m t) lab m j`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_af]);;

let NS_PF_WC_RF_FUN = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) t lab j.
     ns_pf_wc_rf c g us m t lab j = ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_wc_cut c g us m t lab m) j`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_rf]);;

let NS_PF_WC_VAF_FUN = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) t lab j.
     ns_pf_wc_vaf c g us m t lab j =
     ns_vamp c g us (\lab k i p. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k i p) lab m j`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_vaf]);;

(* n . t_cut = 0 on the lifted chart domain.                                 *)
let NS_PF_WC_TK_CDOT_LDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr lab (q:real^(3,2)finite_sum).
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ lab IN ns_labels c g
     ==> ns_cdot (ns_lnorm c g us lab q) (\j. ns_pf_wc_tk c g m t lab m j q) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  UNDISCH_TAC `ns_pf_wc_hyp c g us alpha m f t pr` THEN REWRITE_TAC[ns_pf_wc_hyp] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(q:real^(3,2)finite_sum) IN ns_Edom c g lab` THENL
   [MATCH_MP_TAC NS_PF_WC_TK_CDOT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_PULSE_CDOT THEN REWRITE_TAC[ETA_AX] THEN
      MAP_EVERY EXISTS_TAC [`m:int`; `(pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`;
                            `(f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab`] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] o
        check (fun th -> is_forall(concl th) &&
                          can (find_term (fun t -> t = `ns69g_chig g`)) (concl th))) THEN
      ASM_SIMP_TAC[]];
    SUBGOAL_THEN `!j. ns_pf_wc_tk c g m t lab m j (q:real^(3,2)finite_sum) = Cx(&0)` ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[ns_pf_wc_tk] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] o
        check (fun th -> is_forall(concl th) &&
                          can (find_term (fun t -> t = `ns_Edom c g`)) (concl th) &&
                          not (can (find_term (fun t -> t = `ns69g_chig g`)) (concl th)))) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
      ASM_REWRITE_TAC[ns_cdot; VSUM_3; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]]]);;

(* The velocity amplitude splits into the cut transverse amplitude and the  *)
(* curl remainder on the chart domain.                                       *)
let NS_PF_WC_AF_SPLIT = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr lab j (q:real^(3,2)finite_sum).
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ lab IN ns_labels c g /\
     1 <= j /\ j <= 3 /\ q IN ns_ldom (ns69_h c)
     ==> ns_pf_wc_af c g us m t lab j q = ns_pf_wc_tk c g m t lab m j q + ns_pf_wc_rf c g us m t lab j q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_wc_hyp c g us alpha m f t pr` THEN SIMP_TAC[ns_pf_wc_hyp]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_wc_af; ns_pf_wc_rf] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `m:int`;
                 `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `lab:num#(int#int#int)#bool`; `m:int`; `j:num`; `q:real^(3,2)finite_sum`] NS_PF_WC_VAMP_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_INSERT] THEN MATCH_MP_TAC NS_PF_WC_TK_CDOT_LDOM THEN
    MAP_EVERY EXISTS_TAC [`c0:real`; `alpha:real`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                          `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `m:int`;
                 `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `lab:num#(int#int#int)#bool`; `m:int`] NS_PF_WC_CUT_TK_FUN) THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* tdir of the velocity amplitude splits on the chart domain.                *)
let NS_PF_WC_TDIR_SPLIT = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr lab i (p:real^(3,2)finite_sum) v.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ lab IN ns_labels c g /\
     1 <= i /\ i <= 3 /\ p IN ns_ldom (ns69_h c)
     ==> ns_tdir v (ns_pf_wc_af c g us m t lab i) p =
         ns_tdir v (ns_pf_wc_tk c g m t lab m i) p + ns_tdir v (ns_pf_wc_rf c g us m t lab i) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(ns_pf_wc_tk c g m t lab m i) differentiable at (p:real^(3,2)finite_sum) /\
                (ns_pf_wc_rf c g us m t lab i) differentiable at p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom(ns69_h c)` THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                     `\lab. ns_pf_wc_tk c g m t lab m i`; `lab:num#(int#int#int)#bool`] NS_PF_WC_CUT_LAB);
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha + &1 / &2 - ns_kap`;
                     `\lab. ns_pf_wc_rf c g us m t lab i`; `lab:num#(int#int#int)#bool`] NS_PF_WC_CUT_LAB)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. partial_derivative k (ns_pf_wc_af c g us m t lab i) p =
                    partial_derivative k (ns_pf_wc_tk c g m t lab m i) (p:real^(3,2)finite_sum) +
                    partial_derivative k (ns_pf_wc_rf c g us m t lab i) p`
  (fun th -> REWRITE_TAC[ns_tdir; th] THEN VECTOR_ARITH_TAC) THEN
  GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative k (\q. ns_pf_wc_tk c g m t lab m i q + ns_pf_wc_rf c g us m t lab i q)
                         (p:real^(3,2)finite_sum)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `ns_ldom(ns69_h c)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_WC_AF_SPLIT THEN
    MAP_EVERY EXISTS_TAC [`c0:real`; `alpha:real`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                          `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_ADD THEN ASM_REWRITE_TAC[ETA_AX]]);;

print_string "NS_PF_WC_G23A_LOADED\n";;

(* The slow partials of the base chart field in terms of b, F, G.            *)
let NS_PF_WC_DB_FORMS = prove
 (`!(c:ns69ctx) n (x:real^3).
     ns69_fixed c /\ &0 < x$1 /\ &0 < x$3
     ==> ns_pf_wc_db c n 1 1 x = ns_d1 1 (ns_bb c n) x /\
         ns_pf_wc_db c n 2 1 x = ns_d1 2 (ns_bb c n) x /\
         ns_pf_wc_db c n 1 3 x = ns_d1 1 (ns_bG c n) x /\
         ns_pf_wc_db c n 2 3 x = ns_d1 2 (ns_bG c n) x /\
         ns_pf_wc_db c n 1 2 x = ns_bF c n x + x$1 * ns_d1 1 (ns_bF c n) x /\
         ns_pf_wc_db c n 2 2 x = x$1 * ns_d1 2 (ns_bF c n) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_wc_db; ns_d1; o_DEF; ns_bb; ns_bG] THEN
  SUBGOAL_THEN
   `!j. partial_derivative j (\x. lift(ns_bchart c n x$2)) (x:real^3) =
        partial_derivative j (\x. drop(lift(x$1)) % lift(ns_bF c n x)) x`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}` THEN
    ASM_REWRITE_TAC[NS_PF_WC_OPEN_X13; IN_ELIM_THM] THEN X_GEN_TAC `y:real^3` THEN STRIP_TAC THEN
    REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL; LIFT_EQ; ns_bF] THEN
    UNDISCH_TAC `&0 < (y:real^3)$1` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^3. lift(x$1)) differentiable at x /\
                (\x. lift(ns_bF c n x)) differentiable at x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_WC_OPEN_X13; IN_ELIM_THM; NS_PF_SB_BF_SMOOTH] THEN
    MATCH_MP_TAC NS_PF_SB_PH_SMOOTH_LINEAR THEN REWRITE_TAC[NS_PF_WC_OPEN_X13] THEN
    REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_MUL] THEN
  SUBGOAL_THEN `!j. partial_derivative j (\x:real^3. lift(x$1)) x = lift((basis j:real^3)$1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`j:num`; `\x:real^3. lift(x$1)`; `x:real^3`] PARTIAL_DERIVATIVE_LINEAR) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH; LIFT_DROP; DROP_ADD; DROP_CMUL] THEN
  REAL_ARITH_TAC);;

(* The double cross product with the phase normal.                           *)
let NS_PF_WC_CCROSS2 = prove
 (`!(n:real^3) (a:num->complex) i.
     1 <= i /\ i <= 3
     ==> ns_ccross n (\j. ns_ccross n a j) i = Cx(n$i) * ns_cdot n a - Cx(n dot n) * a i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[ns_ccross; ns_cdot; VSUM_3; DOT_3; CX_ADD; CX_MUL; ARITH] THEN
  CONV_TAC COMPLEX_RING);;

let NS_PF_WC_CCROSS_ADD = prove
 (`!(n:real^3) (a:num->complex) b i.
     ns_ccross n (\j. a j + b j) i = ns_ccross n a i + ns_ccross n b i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ccross] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let NS_PF_WC_CCROSS_SMUL = prove
 (`!(n:real^3) (a:num->complex) z i.
     ns_ccross n (\j. z * a j) i = z * ns_ccross n a i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ccross] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

print_string "NS_PF_WC_G23B_LOADED\n";;

(* ========================================================================= *)
(* Fragment g24: the residual identity.  For the stored potential of the    *)
(* pulse, the GLIN_PHYS amplitude R = lu(a) + lp(pi_cut) + eps vamp^3 and   *)
(* the tail T0 = f + L_m(t_cut, pi_cut) satisfy R + f - T0 = L_m(r,0) +     *)
(* L_rem(a,pi) (ns_pf_wc_xrem) on E+.                                        *)
(* ========================================================================= *)

let NS_PF_WC_VAMP_UNF = prove
 (`!(c:ns69ctx) (g:ns69geo) us (X:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    lab (m:int) i (p:real^(3,2)finite_sum).
     ns_vamp c g us X lab m i p =
     ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
     ns_ccross (ns_lnorm c g us lab p) (\j. X lab m j p) i +
     ns_curlrem (ns69_h c) (ns_lband lab) (\j. X lab m j) i p`,
  REWRITE_TAC[ns_vamp; GSYM ns_lnorm]);;

let NS_PF_WC_VA_UNF = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) t lab j (p:real^(3,2)finite_sum).
     ns_pf_wc_vaf c g us m t lab j p =
     ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
     ns_ccross (ns_lnorm c g us lab p) (\k. ns_pf_wc_af c g us m t lab k p) j +
     ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_wc_af c g us m t lab) j p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_wc_vaf] THEN
  GEN_REWRITE_TAC LAND_CONV [NS_PF_WC_VAMP_UNF] THEN BETA_TAC THEN
  REWRITE_TAC[GSYM ns_pf_wc_af] THEN REWRITE_TAC[ETA_AX]);;

let NS_PF_WC_V3_UNF = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) t lab i (p:real^(3,2)finite_sum).
     ns_vamp c g us
       (\lab k i p. ns_vamp c g us
          (\lab k' i' p'. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k' i' p') lab k i p) lab m i p =
     ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
     ns_ccross (ns_lnorm c g us lab p) (\j. ns_pf_wc_vaf c g us m t lab j p) i +
     ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_wc_vaf c g us m t lab) i p`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [NS_PF_WC_VAMP_UNF] THEN BETA_TAC THEN
  REWRITE_TAC[GSYM ns_pf_wc_vaf] THEN REWRITE_TAC[ETA_AX]);;

let NS_PF_WC_ALG_V3 = prove
 (`!K X CC CR. ii * K * (ii * K * X + CC) + CR = --(K pow 2) * X + ii * K * CC + CR`,
  REPEAT GEN_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

(* vamp^3 of the stored potential at a point of the chart domain.            *)
let NS_PF_WC_V3_FORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr lab i (p:real^(3,2)finite_sum).
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ lab IN ns_labels c g /\
     1 <= i /\ i <= 3 /\ p IN ns_ldom (ns69_h c)
     ==> ns_vamp c g us
           (\lab k i p. ns_vamp c g us
              (\lab k' i' p'. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k' i' p') lab k i p) lab m i p =
         --(Cx((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) pow 2)) *
         (Cx(ns_lnorm c g us lab p$i) * ns_cdot (ns_lnorm c g us lab p) (\j. ns_pf_wc_rf c g us m t lab j p) -
          Cx(ns_lnorm c g us lab p dot ns_lnorm c g us lab p) * ns_pf_wc_af c g us m t lab i p) +
         ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
         ns_ccross (ns_lnorm c g us lab p)
                   (\j. ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_wc_af c g us m t lab) j p) i +
         ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_wc_vaf c g us m t lab) i p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_WC_V3_UNF; NS_PF_WC_VA_UNF] THEN
  REWRITE_TAC[NS_PF_WC_CCROSS_ADD; GSYM COMPLEX_MUL_ASSOC; NS_PF_WC_CCROSS_SMUL] THEN
  ASM_SIMP_TAC[NS_PF_WC_CCROSS2] THEN
  SUBGOAL_THEN `ns_cdot (ns_lnorm c g us lab p) (\k. ns_pf_wc_af c g us m t lab k p) =
                ns_cdot (ns_lnorm c g us lab p) (\j. ns_pf_wc_rf c g us m t lab j p)` SUBST1_TAC THENL
   [SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                      ==> ns_pf_wc_af c g us m t lab k (p:real^(3,2)finite_sum) =
                          ns_pf_wc_tk c g m t lab m k p + ns_pf_wc_rf c g us m t lab k p`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_AF_SPLIT THEN
      MAP_EVERY EXISTS_TAC [`c0:real`; `alpha:real`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                            `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                  `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                  `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                  `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                  `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_WC_TK_CDOT_LDOM) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ns_cdot; VSUM_3; ARITH] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[CX_POW] THEN MATCH_ACCEPT_TAC NS_PF_WC_ALG_V3);;

print_string "NS_PF_WC_G24A_LOADED\n";;

(* Domain facts at a point of E+ for a label.                                *)
let NS_PF_WC_EDOM_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 lab (p:real^(3,2)finite_sum).
     ns_pf_wc_ctx c g us c0 /\ lab IN ns_labels c g /\ p IN ns_Edom c g lab
     ==> p IN ns_ldom (ns69_h c) /\ &0 < (fstcart p)$1 /\ &0 < (fstcart p)$3 /\
         sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
         ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
         8 <= ns_lband lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  SUBGOAL_THEN `8 <= ns_lband lab` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_WC_LAB_BAND) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
  REWRITE_TAC[ns_Edom; ns_ldom; ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_PHASE_CLEV_LE THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC]);;

(* The first-order residual of the velocity amplitude of the stored         *)
(* potential (the operator lu at the harmonic m).                            *)
let NS_PF_WC_LU_FORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr lab i (p:real^(3,2)finite_sum).
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ lab IN ns_labels c g /\
     1 <= i /\ i <= 3 /\ p IN ns_Edom c g lab
     ==> ns_pf_wc_lu c g us lab m (\i p. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab m i p) i p =
         Cx(ns_cfac (ns69_h c) (ns_lband lab)) *
         (ns_tdir ns_vt (ns_pf_wc_tk c g m t lab m i) p + ns_tdir ns_vt (ns_pf_wc_rf c g us m t lab i) p) +
         Cx(--(ns_beps (ns69_h c) (ns_lband lab))) * partial_derivative 3 (ns_pf_wc_af c g us m t lab i) p +
         ii * Cx(ns_pf_wc_edef c g us lab m p) * ns_pf_wc_af c g us m t lab i p +
         Cx(ns_bb c (ns_lband lab) (fstcart p)) *
         ns_cop_r (ns69_h c) (ns_lband lab) (ns_pf_wc_af c g us m t lab i) p +
         Cx(ns_bG c (ns_lband lab) (fstcart p)) *
         ns_cop_z (ns69_h c) (ns_lband lab) (ns_pf_wc_af c g us m t lab i) p +
         ns_cmatv (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
                  (\j. ns_pf_wc_af c g us m t lab j p) i +
         ns_pf_wc_bcx c g us m t lab i p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `lab:num#(int#int#int)#bool`;
                `p:real^(3,2)finite_sum`] NS_PF_WC_EDOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\i p. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab m i p) = ns_pf_wc_af c g us m t lab`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_af]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                `lab:num#(int#int#int)#bool`; `i:num`; `p:real^(3,2)finite_sum`; `ns_vt`]
         NS_PF_WC_TDIR_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                `p:real^(3,2)finite_sum`] NS_PF_WC_E_FORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN
  REWRITE_TAC[CX_ADD; CX_MUL] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns_lband lab`; `fstcart(p:real^(3,2)finite_sum)`] NS_PF_WC_DB_FORMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_wc_lu; ns_pf_wc_dt; ns_pf_wc_d1; ns_pf_wc_d2; ns_cop_t; COMPLEX_CMUL] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[ns_cmatv; VSUM_3; ns_Kmat; VECTOR_3; ns_pf_wc_bcx; ARITH] THEN
  REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1; real_div] THEN
  REWRITE_TAC[CX_ADD; CX_MUL; CX_NEG; CX_SUB] THEN
  UNDISCH_TAC `Cx(ns_pf_wc_ct c g us lab m p) +
               Cx(ns_bb c (ns_lband lab) (fstcart p)) *
               Cx(ns_kfreq (ns69_h c) (ns_lband lab)) * Cx(real_of_int m) * Cx(ns_lnorm c g us lab p$1) +
               Cx(ns_bF c (ns_lband lab) (fstcart p)) * Cx(ns_pf_sb_aint c g us lab m) +
               Cx(ns_bG c (ns_lband lab) (fstcart p)) *
               Cx(ns_kfreq (ns69_h c) (ns_lband lab)) * Cx(real_of_int m) * Cx(ns_lnorm c g us lab p$3) =
               Cx(ns_pf_wc_edef c g us lab m p)` THEN
  CONV_TAC COMPLEX_RING);;

print_string "NS_PF_WC_G24B_LOADED\n";;

(* The pressure-gradient residual of a pressure amplitude.                   *)
let NS_PF_WC_LP_FORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) (Pi:real^(3,2)finite_sum->complex) lab i (p:real^(3,2)finite_sum).
     &0 < (fstcart p)$1 /\ 1 <= i /\ i <= 3
     ==> ns_pf_wc_lp c g us lab m Pi i p =
         ii * (Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
               (Cx(ns_lnorm c g us lab p$i) * Pi p)) +
         (if i = 1 then ns_cop_r (ns69_h c) (ns_lband lab) Pi p
          else if i = 2 then Cx(&0) else ns_cop_z (ns69_h c) (ns_lband lab) Pi p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((fstcart(p:real^(3,2)finite_sum))$1 = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[ns_pf_wc_lp; ns_pf_wc_d1; ns_pf_wc_d2; ARITH; NS_PF_WC_AINT_KK] THEN
  REWRITE_TAC[ns_lnorm; ns_pnormal; VECTOR_3] THEN
  REWRITE_TAC[real_div; CX_MUL; CX_INV; CX_ADD; CX_SUB; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

(* The expansion identity: R + f - T0 = L_m(r,0) + L_rem(a,pi) on E+.        *)
let NS_PF_WC_RESID = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr lab i (p:real^(3,2)finite_sum).
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ lab IN ns_labels c g /\
     1 <= i /\ i <= 3 /\ p IN ns_Edom c g lab
     ==> (ns_pf_wc_lu c g us lab m (\i p. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab m i p) i p +
          ns_pf_wc_lp c g us lab m (ns_pf_wc_cpr c g m pr lab m) i p +
          Cx(ns_beps (ns69_h c) (ns_lband lab)) *
          ns_vamp c g us
            (\lab k i p. ns_vamp c g us
               (\lab k' i' p'. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k' i' p') lab k i p) lab m i p) +
         f lab i p - ns_pf_wc_tail0 c g us m f t pr lab i p =
         ns_pf_wc_xrem c g us m t pr lab i p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `lab:num#(int#int#int)#bool`;
                `p:real^(3,2)finite_sum`] NS_PF_WC_EDOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                `lab:num#(int#int#int)#bool`; `i:num`; `p:real^(3,2)finite_sum`] NS_PF_WC_LU_FORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `m:int`;
                 `ns_pf_wc_cpr c g m pr lab m`; `lab:num#(int#int#int)#bool`; `i:num`;
                 `p:real^(3,2)finite_sum`] NS_PF_WC_LP_FORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                `lab:num#(int#int#int)#bool`; `i:num`; `p:real^(3,2)finite_sum`] NS_PF_WC_V3_FORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= 3
                    ==> ns_pf_wc_af c g us m t lab j (p:real^(3,2)finite_sum) =
                        ns_pf_wc_tk c g m t lab m j p + ns_pf_wc_rf c g us m t lab j p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_AF_SPLIT THEN
    MAP_EVERY EXISTS_TAC [`c0:real`; `alpha:real`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                          `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_wc_tail0; ns_pf_wc_xrem; ns_pf_wc_ptx; ns_pf_wc_gtd; ns_pf_wc_gpd; ns_pf_wc_gcr;
              ns_pf_wc_gcz] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[ns_cmatv; VSUM_3; ARITH] THEN ASM_SIMP_TAC[ARITH] THEN
  REWRITE_TAC[ns_ldamp; CX_MUL; CX_POW; CX_NEG; CX_ADD] THEN CONV_TAC COMPLEX_RING);;

print_string "NS_PF_WC_G24C_LOADED\n";;

(* ========================================================================= *)
(* Fragment g25: conjugation covariance.  At the harmonic -m the stored     *)
(* potential and pressure are the conjugates of those at m; the chart       *)
(* operators commute with conjugation on differentiable amplitudes; hence   *)
(* vamp, its iterates, lu and lp at -m are the conjugates of those at m, and *)
(* so is the GLIN_PHYS amplitude R.                                          *)
(* ========================================================================= *)

let NS_PF_WC_PD_CNJ = prove
 (`!(f:real^M->complex) x i.
     f differentiable at x
     ==> partial_derivative i (\q. cnj(f q)) x = cnj(partial_derivative i f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\q. cnj((f:real^M->complex) q)) = cnj o f` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; DIFFERENTIABLE_LINEAR; LINEAR_CNJ] THEN
  SUBGOAL_THEN `frechet_derivative cnj (at ((f:real^M->complex) x)) = cnj` SUBST1_TAC THENL
   [MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN SIMP_TAC[HAS_DERIVATIVE_LINEAR; LINEAR_CNJ];
    REFL_TAC]);;

let NS_PF_WC_OPS_CNJ = prove
 (`!h n (f:real^(3,2)finite_sum->complex) p v.
     f differentiable at p
     ==> ns_tdir v (\q. cnj(f q)) p = cnj(ns_tdir v f p) /\
         ns_cop_r h n (\q. cnj(f q)) p = cnj(ns_cop_r h n f p) /\
         ns_cop_z h n (\q. cnj(f q)) p = cnj(ns_cop_z h n f p) /\
         ns_cop_t h n (\q. cnj(f q)) p = cnj(ns_cop_t h n f p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ns_tdir; ns_cop_r; ns_cop_z; ns_cop_t; NS_PF_WC_PD_CNJ] THEN
  REWRITE_TAC[COMPLEX_CMUL; CNJ_ADD; CNJ_MUL; CNJ_CX]);;

(* The curl remainder of a conjugated family.                                *)
let NS_PF_WC_CURLREM_CNJ = prove
 (`!h n (C:num->real^(3,2)finite_sum->complex) i p.
     (p IN ns_ldom h ==> !j. 1 <= j /\ j <= 3 ==> (C j) differentiable at p)
     ==> ns_curlrem h n (\j q. cnj(C j q)) i p = cnj(ns_curlrem h n C i p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_curlrem] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX] THEN
  FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(p:real^(3,2)finite_sum) IN ns_ldom h`)) THEN DISCH_TAC THEN
  SUBGOAL_THEN `((C:num->real^(3,2)finite_sum->complex) 1) differentiable at (p:real^(3,2)finite_sum) /\
                (C 2) differentiable at p /\ (C 3) differentiable at p` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_WC_OPS_CNJ; ETA_AX] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CNJ_NEG; CNJ_SUB; CNJ_ADD; COMPLEX_CMUL; CNJ_MUL; CNJ_CX]);;

(* vamp at -m of a family conjugate to the one at m.                         *)
let NS_PF_WC_VAMP_CNJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    lab (m:int) i (p:real^(3,2)finite_sum).
     (!j q. D lab (--m) j q = cnj(D lab m j q)) /\
     (p IN ns_ldom (ns69_h c) ==> !j. 1 <= j /\ j <= 3 ==> (D lab m j) differentiable at p)
     ==> ns_vamp c g us D lab (--m) i p = cnj(ns_vamp c g us D lab m i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NS_PF_WC_VAMP_UNF] THEN
  SUBGOAL_THEN `(\j. (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (--m) j) =
                (\j q. cnj(D lab m j q))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`;
                 `\j. (D:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m j`;
                 `i:num`; `p:real^(3,2)finite_sum`] NS_PF_WC_CURLREM_CNJ) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_PF_WC_CCROSS_CNJ; CNJ_ADD; CNJ_MUL; CNJ_II; CNJ_CX; int_neg_th; REAL_MUL_RNEG; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

print_string "NS_PF_WC_G25A_LOADED\n";;

let NS_PF_WC_CT_NEG = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_slot_system c g /\ &0 < (fstcart p)$1 /\ &0 < (fstcart p)$3 /\
     sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab)
     ==> ns_pf_wc_ct c g us lab (--m) p = --(ns_pf_wc_ct c g us lab m p)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_WC_CT_FORM] THEN REWRITE_TAC[int_neg_th] THEN
  REAL_ARITH_TAC);;

let NS_PF_WC_AINT_NEG = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int).
     ns_pf_sb_aint c g us lab (--m) = --(ns_pf_sb_aint c g us lab m)`,
  REWRITE_TAC[ns_pf_sb_aint; int_neg_th] THEN REAL_ARITH_TAC);;

(* lu at -m of the conjugate amplitude family.                               *)
let NS_PF_WC_LU_CNJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (C:num->real^(3,2)finite_sum->complex) i (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_slot_system c g /\ &0 < (fstcart p)$1 /\ &0 < (fstcart p)$3 /\
     sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     (!j. 1 <= j /\ j <= 3 ==> (C j) differentiable at p) /\ 1 <= i /\ i <= 3
     ==> ns_pf_wc_lu c g us lab (--m) (\j q. cnj(C j q)) i p = cnj(ns_pf_wc_lu c g us lab m C i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `((C:num->real^(3,2)finite_sum->complex) 1) differentiable at (p:real^(3,2)finite_sum) /\
                (C 2) differentiable at p /\ (C 3) differentiable at p /\ (C i) differentiable at p`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_wc_lu; ns_pf_wc_dt; ns_pf_wc_d1; ns_pf_wc_d2] THEN
  ASM_SIMP_TAC[NS_PF_WC_OPS_CNJ; NS_PF_WC_CT_NEG; NS_PF_WC_AINT_NEG; ETA_AX] THEN
  REWRITE_TAC[int_neg_th] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_II; CNJ_CX; CX_NEG; REAL_MUL_LNEG; REAL_MUL_RNEG] THEN
  CONV_TAC COMPLEX_RING);;

let NS_PF_WC_LP_CNJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (Pi:real^(3,2)finite_sum->complex) i (p:real^(3,2)finite_sum).
     Pi differentiable at p
     ==> ns_pf_wc_lp c g us lab (--m) (\q. cnj(Pi q)) i p = cnj(ns_pf_wc_lp c g us lab m Pi i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_wc_lp; ns_pf_wc_d1; ns_pf_wc_d2] THEN
  ASM_SIMP_TAC[NS_PF_WC_OPS_CNJ; NS_PF_WC_AINT_NEG] THEN REWRITE_TAC[int_neg_th] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_II; CNJ_CX; CX_NEG; REAL_MUL_LNEG; REAL_MUL_RNEG;
              real_div; CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

print_string "NS_PF_WC_G25B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The GLIN_PHYS amplitude of the stored potential and pressure, at a        *)
(* harmonic k; the remainder f' and the tails at both harmonics.             *)
(* ------------------------------------------------------------------------- *)

let ns_pf_wc_ramp = new_definition
 `ns_pf_wc_ramp (c:ns69ctx) (g:ns69geo) us (m:int)
     (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
     (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
     (lab:num#(int#int#int)#bool) (k:int) i (p:real^(3,2)finite_sum) =
    ns_pf_wc_lu c g us lab k (\i p. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k i p) i p +
    ns_pf_wc_lp c g us lab k (ns_pf_wc_cpr c g m pr lab k) i p +
    Cx(ns_beps (ns69_h c) (ns_lband lab)) *
    ns_vamp c g us
      (\lab k i p. ns_vamp c g us
         (\lab k' i' p'. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k' i' p') lab k i p) lab k i p`;;

let ns_pf_wc_fprime = new_definition
 `ns_pf_wc_fprime (c:ns69ctx) (g:ns69geo) us (m:int)
     (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
     (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
     (lab:num#(int#int#int)#bool) (k:int) i (p:real^(3,2)finite_sum) =
    if k = m then ns_pf_wc_xrem c g us m t pr lab i p else cnj(ns_pf_wc_xrem c g us m t pr lab i p)`;;

let ns_pf_wc_tail = new_definition
 `ns_pf_wc_tail (c:ns69ctx) (g:ns69geo) us (m:int)
     (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
     (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
     (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
     (lab:num#(int#int#int)#bool) (k:int) i (p:real^(3,2)finite_sum) =
    if k = m then ns_pf_wc_tail0 c g us m f t pr lab i p else cnj(ns_pf_wc_tail0 c g us m f t pr lab i p)`;;

(* The stored potential and pressure at -m are the conjugates.               *)
let NS_PF_WC_CUTFAM_NEG = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) t pr lab j (q:real^(3,2)finite_sum).
     ~(m = &0)
     ==> ns_pf_wc_cut c g us m t lab (--m) j q = cnj(ns_pf_wc_cut c g us m t lab m j q) /\
         ns_pf_wc_cpr c g m pr lab (--m) q = cnj(ns_pf_wc_cpr c g m pr lab m q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(--m:int = m)` ASSUME_TAC THENL [UNDISCH_TAC `~(m:int = &0)` THEN INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_wc_cut; ns_pf_wc_cpr]);;

(* The GLIN_PHYS amplitude at -m is the conjugate of that at m on E+.        *)
let NS_PF_WC_RAMP_CNJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr lab i (p:real^(3,2)finite_sum).
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ lab IN ns_labels c g /\
     1 <= i /\ i <= 3 /\ p IN ns_Edom c g lab
     ==> ns_pf_wc_ramp c g us m t pr lab (--m) i p = cnj(ns_pf_wc_ramp c g us m t pr lab m i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_wc_hyp c g us alpha m f t pr` THEN SIMP_TAC[ns_pf_wc_hyp]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `lab:num#(int#int#int)#bool`;
                `p:real^(3,2)finite_sum`] NS_PF_WC_EDOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_CLASSES_P1) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_CLASSES_VAMP) THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "va") (LABEL_TAC "vva")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cu") (CONJUNCTS_THEN2 (LABEL_TAC "cp") (K ALL_TAC))) THEN
  (* differentiability on the chart domain of the families at m *)
  SUBGOAL_THEN
   `!j q. 1 <= j /\ j <= 3 /\ q IN ns_ldom (ns69_h c)
          ==> (ns_pf_wc_cut c g us m t lab m j) differentiable at q /\
              (ns_vamp c g us (ns_pf_wc_cut c g us m t) lab m j) differentiable at q /\
              (ns_vamp c g us (\lab k i p. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k i p) lab m j)
                differentiable at q /\
              (ns_pf_wc_cpr c g m pr lab m) differentiable at q`
  (LABEL_TAC "df") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom(ns69_h c)` THEN
    ASM_REWRITE_TAC[] THENL
     [USE_THEN "cu" (MP_TAC o SPECL [`m:int`; `j:num`]);
      USE_THEN "va" (MP_TAC o SPECL [`m:int`; `j:num`]);
      USE_THEN "vva" (MP_TAC o SPECL [`m:int`; `j:num`]);
      USE_THEN "cp" (MP_TAC o SPEC `m:int`)] THEN
    ANTS_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1 o CONJUNCT2 o
                REWRITE_RULE[ns_wcls_cut]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the conjugation of the families *)
  SUBGOAL_THEN
   `!j q. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab (--m) j q =
          cnj(ns_vamp c g us (ns_pf_wc_cut c g us m t) lab m j q)`
  (LABEL_TAC "c1") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_WC_VAMP_CNJ THEN
    ASM_SIMP_TAC[NS_PF_WC_CUTFAM_NEG] THEN REPEAT STRIP_TAC THEN
    USE_THEN "df" (MP_TAC o SPECL [`j':num`; `q:real^(3,2)finite_sum`]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_vamp c g us
      (\lab k i p. ns_vamp c g us
         (\lab k' i' p'. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k' i' p') lab k i p) lab (--m) i p =
    cnj(ns_vamp c g us
      (\lab k i p. ns_vamp c g us
         (\lab k' i' p'. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k' i' p') lab k i p) lab m i p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_VAMP_CNJ THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_WC_VAMP_CNJ THEN REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "df" (MP_TAC o SPECL [`j':num`; `q:real^(3,2)finite_sum`]) THEN ASM_SIMP_TAC[ETA_AX];
      REPEAT STRIP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV ETA_CONV) THEN
      USE_THEN "df" (MP_TAC o SPECL [`j:num`; `p:real^(3,2)finite_sum`]) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_wc_ramp] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\i p. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab (--m) i p) =
                (\j q. cnj((\i p. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab m i p) j q))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_wc_cpr c g m pr lab (--m) = (\q. cnj(ns_pf_wc_cpr c g m pr lab m q))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[NS_PF_WC_CUTFAM_NEG]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `\i p. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab m i p`; `i:num`;
                 `p:real^(3,2)finite_sum`] NS_PF_WC_LU_CNJ)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "df" (MP_TAC o SPECL [`j:num`; `p:real^(3,2)finite_sum`]) THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `ns_pf_wc_cpr c g m pr lab m`; `i:num`; `p:real^(3,2)finite_sum`] NS_PF_WC_LP_CNJ) THEN
  ANTS_TAC THENL
   [USE_THEN "df" (MP_TAC o SPECL [`i:num`; `p:real^(3,2)finite_sum`]) THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX]);;

print_string "NS_PF_WC_G25C_LOADED\n";;

(* The amplitude identity at both harmonics: R + f_k - f'_k = T_k on E+.     *)
let NS_PF_WC_FIELD_AMP = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr lab k i (p:real^(3,2)finite_sum).
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ lab IN ns_labels c g /\
     1 <= i /\ i <= 3 /\ p IN ns_Edom c g lab /\ k IN {m, --m}
     ==> ns_pf_wc_ramp c g us m t pr lab k i p + ns_pf_wc_fm m f lab k i p -
         ns_pf_wc_fprime c g us m t pr lab k i p =
         ns_pf_wc_tail c g us m f t pr lab k i p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_wc_hyp c g us alpha m f t pr` THEN SIMP_TAC[ns_pf_wc_hyp]; ALL_TAC] THEN
  SUBGOAL_THEN `~(--m:int = m)` ASSUME_TAC THENL [UNDISCH_TAC `~(m:int = &0)` THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                `lab:num#(int#int#int)#bool`; `i:num`; `p:real^(3,2)finite_sum`] NS_PF_WC_RESID) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ns_pf_wc_ramp] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `(k:int) IN {m, --m}` THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[ns_pf_wc_fm; ns_pf_wc_fprime; ns_pf_wc_tail] THENL
   [UNDISCH_TAC `ns_pf_wc_ramp c g us m t pr lab m i p + f lab i p - ns_pf_wc_tail0 c g us m f t pr lab i p =
                 ns_pf_wc_xrem c g us m t pr lab i p` THEN CONV_TAC COMPLEX_RING;
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                  `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                  `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                  `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                  `lab:num#(int#int#int)#bool`; `i:num`; `p:real^(3,2)finite_sum`] NS_PF_WC_RAMP_CNJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `cnj` o check (fun th -> can (find_term (fun t -> t = `ns_pf_wc_tail0`)) (concl th))) THEN
    REWRITE_TAC[CNJ_ADD; CNJ_SUB] THEN CONV_TAC COMPLEX_RING]);;

(* The remainder at both harmonics: classes and the conjugation symmetry.    *)
let NS_PF_WC_FPRIME_PROPS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr
     ==> (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - &3 * ns_kap)
                      (\lab. ns_pf_wc_fprime c g us m t pr lab k i)) /\
         (!lab i p. ns_pf_wc_fprime c g us m t pr lab (--m) i p =
                    cnj(ns_pf_wc_fprime c g us m t pr lab m i p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_wc_hyp c g us alpha m f t pr` THEN SIMP_TAC[ns_pf_wc_hyp]; ALL_TAC] THEN
  SUBGOAL_THEN `~(--m:int = m)` ASSUME_TAC THENL [UNDISCH_TAC `~(m:int = &0)` THEN INT_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[ns_pf_wc_fprime]] THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `i:num`] THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - &3 * ns_kap)
                  (\lab p. ns_pf_wc_xrem c g us m t pr lab i p)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_CUT_MONO THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `alpha + &1 / &2 - ns_kap`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_WC_XREM_CUT THEN
    MAP_EVERY EXISTS_TAC [`c0:real`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [GSYM ETA_AX] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[ns_pf_wc_fprime] THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_CUT_CNJ THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_WC_G25D_LOADED\n";;

(* ========================================================================= *)
(* Fragment g26: the tail vanishes where psi = 1.  At a point of the pulse  *)
(* window the pulse equation gives f + L_m(t, pi) = 0; near points with     *)
(* |v / L_s - 1/2| < 1/5 the cut transverse amplitude and pressure equal t  *)
(* and pi, so the tail vanishes there.  Hence the tail is a cut class for   *)
(* every envelope that dominates lenv on |v / L_s - 1/2| >= 1/5.            *)
(* ========================================================================= *)

(* The principal operator annihilates a solution of the pulse system.       *)
let NS_PF_WC_PULSE_TAIL_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (t:num->real^(3,2)finite_sum->complex) pi0
    (f:num->real^(3,2)finite_sum->complex) (p:real^(3,2)finite_sum) i.
     ~(m = &0) /\ p IN ns_ldom (ns69_h c) /\ 1 <= i /\ i <= 3 /\
     ns_pulse_eq c g us lab m t pi0 f p
     ==> f i p + Cx(ns_cfac (ns69_h c) (ns_lband lab)) * ns_tdir ns_vt (t i) p +
         ns_cmatv (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p)) (\j. t j p) i +
         Cx(real_of_int m pow 2 * ns_ldamp c g us lab p) * t i p +
         ii * (Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
               (Cx(ns_lnorm c g us lab p$i) * pi0 p)) =
         Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m = &0) /\
                ~(ns_lnorm c g us lab p dot ns_lnorm c g us lab p = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_WC_KK_NZ; NS_PF_WC_LNORM_NZ]; ALL_TAC] THEN
  UNDISCH_TAC `ns_pulse_eq c g us lab m t pi0 f p` THEN
  REWRITE_TAC[ns_pulse_eq] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (MP_TAC o SPEC `i:num`) ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `n = ns_lnorm c g us lab (p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `n' = ns_lnormd c g us lab (p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `K = ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart(p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `kk = ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m` THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  SIMP_TAC[ns_cmatv; ns_Amat; ns_cproj; ns_cdot; VSUM_3; LAMBDA_BETA; DIMINDEX_3; ARITH;
           MATRIX_VECTOR_MUL_COMPONENT; TRANSP_COMPONENT; DOT_3] THEN
  REWRITE_TAC[CX_ADD; CX_MUL; CX_SUB; CX_NEG; CX_DIV] THEN
  UNDISCH_TAC `~(kk = &0)` THEN UNDISCH_TAC `~((n:real^3) dot n = &0)` THEN REWRITE_TAC[DOT_3] THEN
  REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_MUL] THEN MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

print_string "NS_PF_WC_G26A_LOADED\n";;

(* The set of points of E+ well inside the pulse window is open.             *)
let NS_PF_WC_OPEN_MIDWIN = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns69_fixed c /\ ns_slot_system c g
     ==> open {q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\
                                        abs(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab - &1 / &2) < &1 / &5}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\
                              abs(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab - &1 / &2) < &1 / &5} =
    {q | q IN ns_Edom c g lab /\
         (\q. lift(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab)) q IN ball(lift(&1 / &2),&1 / &5)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_BALL; dist; GSYM LIFT_SUB; NORM_LIFT] THEN
    GEN_TAC THEN REWRITE_TAC[REAL_ABS_SUB];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; OPEN_BALL] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) =
                  (\p. inv(ns_Ls c g lab) % lift(ns_vcoord c g lab (sndcart p)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL] THEN GEN_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    ASM_SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; NS_PF_SB_PH_ORECT_OPEN; NS_PF_SB_PH_VCOORD_SMOOTH];
    REWRITE_TAC[SUBSET; ns_Edom; IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* The tail vanishes near points of E+ with |v / L_s - 1/2| < 1/5.            *)
let NS_PF_WC_TAIL0_ZERO_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr lab i (x:real^(3,2)finite_sum).
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ lab IN ns_labels c g /\
     1 <= i /\ i <= 3 /\ x IN ns_Edom c g lab /\
     abs(ns_vcoord c g lab (sndcart x) / ns_Ls c g lab - &1 / &2) < &1 / &5
     ==> ?V. open V /\ x IN V /\ (!q. q IN V ==> ns_pf_wc_tail0 c g us m f t pr lab i q = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  ABBREV_TAC `V = {q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\
                     abs(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab - &1 / &2) < &1 / &5}` THEN
  SUBGOAL_THEN `open(V:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN MATCH_MP_TAC NS_PF_WC_OPEN_MIDWIN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `V:real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXPAND_TAC "V" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
   [UNDISCH_TAC `(q:real^(3,2)finite_sum) IN V` THEN EXPAND_TAC "V" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `lab:num#(int#int#int)#bool`;
                `q:real^(3,2)finite_sum`] NS_PF_WC_EDOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FAMILY_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "pi")) THEN
  UNDISCH_TAC `ns_pf_wc_hyp c g us alpha m f t pr` THEN REWRITE_TAC[ns_pf_wc_hyp] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fcut")
    (CONJUNCTS_THEN2 (LABEL_TAC "pulse") STRIP_ASSUME_TAC))) THEN
  ASM_CASES_TAC `(q:real^(3,2)finite_sum) IN ns_Omcut c g lab` THENL
   [ALL_TAC;
    (* off Omega_cut every cut factor vanishes near q *)
    SUBGOAL_THEN `!j. 1 <= j /\ j <= 3
                      ==> ?W. open W /\ (q:real^(3,2)finite_sum) IN W /\
                              !q':real^(3,2)finite_sum. q' IN W ==> ns_pf_wc_tk c g m t lab m j q' = vec 0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                     `\lab. ns_pf_wc_tk c g m t lab m j`; `lab:num#(int#int#int)#bool`;
                     `q:real^(3,2)finite_sum`] NS_PF_COV_CUT_ZERO_NEAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "fam" (MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. 1 <= j /\ j <= 3 ==> ns_pf_wc_tk c g m t lab m j (q:real^(3,2)finite_sum) = Cx(&0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_pf_wc_gtd c ns_vt (\lab. ns_pf_wc_tk c g m t lab m i) lab (q:real^(3,2)finite_sum) = Cx(&0)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> t = `ns_tshift`)) (concl th) = false &&
        can (find_term is_exists) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `W:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[ns_pf_wc_gtd; ns_tdir; GSYM COMPLEX_VEC_0] THEN
      SUBGOAL_THEN `!k. partial_derivative k (ns_pf_wc_tk c g m t lab m i) (q:real^(3,2)finite_sum) = vec 0`
      (fun th -> REWRITE_TAC[th; VECTOR_MUL_RZERO; VECTOR_ADD_LID]) THEN
      GEN_TAC THEN MATCH_MP_TAC NS_PF_WC_PD_ZERO_NEAR THEN EXISTS_TAC `W:real^(3,2)finite_sum->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i (q:real^(3,2)finite_sum) = Cx(&0) /\
                  ns_pf_wc_cpr c g m pr lab m q = Cx(&0)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                       `\lab. (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i`;
                       `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_WC_CUT_ZERO) THEN
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha + &1 / &2`;
                       `\lab. ns_pf_wc_cpr c g m pr lab m`; `lab:num#(int#int#int)#bool`;
                       `q:real^(3,2)finite_sum`] NS_PF_WC_CUT_ZERO) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ns_pf_wc_tail0; ns_cmatv; VSUM_3] THEN ASM_SIMP_TAC[ARITH] THEN
    CONV_TAC COMPLEX_RING] THEN
  (* on Omega_cut: the pulse equation; psi = 1 on V *)
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`]
         NS_PF_COV_OMCUT_DOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q':real^(3,2)finite_sum. q' IN V ==> ns69g_psi g (ns_vcoord c g lab (sndcart q') / ns_Ls c g lab) = &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `q':real^(3,2)finite_sum` THEN EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_WC_GEO_PSI) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!j (q':real^(3,2)finite_sum). q' IN V ==> ns_pf_wc_tk c g m t lab m j q' = t lab j q'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_wc_tk] THEN ASM_SIMP_TAC[COMPLEX_MUL_LID]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_wc_tail0] THEN
  SUBGOAL_THEN `ns_pf_wc_cpr c g m pr lab m q = pr lab (q:real^(3,2)finite_sum)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_wc_cpr] THEN ASM_SIMP_TAC[COMPLEX_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_wc_gtd c ns_vt (\lab. ns_pf_wc_tk c g m t lab m i) lab q =
                ns_tdir ns_vt (t lab i) (q:real^(3,2)finite_sum)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_pf_wc_gtd; ns_tdir] THEN
    SUBGOAL_THEN `!k. partial_derivative k (ns_pf_wc_tk c g m t lab m i) (q:real^(3,2)finite_sum) =
                      partial_derivative k (t lab i) q` (fun th -> REWRITE_TAC[th]) THEN
    GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `V:real^(3,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(\j. ns_pf_wc_tk c g m t lab m j (q:real^(3,2)finite_sum)) = (\j. t lab j q)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_WC_PULSE_TAIL_ZERO THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ETA_AX] THEN USE_THEN "pulse" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_WC_G26B_LOADED\n";;

(* The tail is a cut class for every envelope Q >= 0 that dominates lenv on  *)
(* |v / L_s - 1/2| >= 1/5.                                                    *)
let NS_PF_WC_TAIL0_DECAY = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr i (Q:num#(int#int#int)#bool->real->real).
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\ 1 <= i /\ i <= 3 /\
     (!lab v. &0 <= Q lab v) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab /\
              &1 / &5 <= abs(v / ns_Ls c g lab - &1 / &2)
              ==> ns_lenv c g us lab v <= Q lab v)
     ==> ns_wcls_cut c g Q alpha (\lab. ns_pf_wc_tail0 c g us m f t pr lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`; `i:num`] NS_PF_WC_TAIL0_CUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_COV_CUT_INTRO THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                   `\lab. ns_pf_wc_tail0 c g us m f t pr lab i`; `lab:num#(int#int#int)#bool`]
           NS_PF_WC_CUT_LAB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                   `\lab. ns_pf_wc_tail0 c g us m f t pr lab i`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`] NS_PF_WC_CUT_ZERO) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `Q:num#(int#int#int)#bool->real->real`] NS_PF_WC_WDOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wq") (LABEL_TAC "ep")) THEN
  MATCH_MP_TAC NS_PF_COV_WB_EXTEND_ZERO THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool.
                {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                     &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab /\
                     &1 / &5 <= abs(ns_vcoord c g lab (sndcart p) / ns_Ls c g lab - &1 / &2)}` THEN
  REPEAT CONJ_TAC THENL
   [(* the bound on the outer part, with the lenv weight replaced by Q *)
    MATCH_MP_TAC NS_PF_CLASSES_WB_WEIGHT THEN
    EXISTS_TAC `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                  sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))` THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                    `p:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "ep" (fun th -> SIMP_TAC[th]);
      MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
      EXISTS_TAC `\lab:num#(int#int#int)#bool.
                    {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                         &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
      CONJ_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC NS_PF_WC_CUT_WB THEN REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[]];
    (* near the middle of the pulse window the tail vanishes *)
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN
    SUBGOAL_THEN `abs(ns_vcoord c g lab (sndcart(x:real^(3,2)finite_sum)) / ns_Ls c g lab - &1 / &2) < &1 / &5`
    ASSUME_TAC THENL [ASM_MESON_TAC[REAL_NOT_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                  `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                  `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                  `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                  `lab:num#(int#int#int)#bool`; `i:num`; `x:real^(3,2)finite_sum`] NS_PF_WC_TAIL0_ZERO_NEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC NS_PF_WC_IP_ZERO_NEAR THEN EXISTS_TAC `V:real^(3,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "wq" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    USE_THEN "ep" (fun th -> SIMP_TAC[th])]);;

print_string "NS_PF_WC_G26C_LOADED\n";;

(* ========================================================================= *)
(* Fragment g27: the residual of P9.1 as a wave field of the tails.          *)
(* Locality of the lifted residual (NS_PF_WC_GRES_LOCAL, NS_PF_WC_GLIN_LOCAL *)
(* are copied, renamed, from NS_PF_S1_GRES_LOCAL of ns_pf_s1_resupd.ml and  *)
(* NS_PF_S1_GLIN_LOCAL of ns_pf_s1_rnew.ml); linearity of                    *)
(* wave fields; off the axis GLIN_PHYS and the amplitude identity give the   *)
(* residual = phys(wave_field(T)); near the axis both vanish.                *)
(* ========================================================================= *)

let NS_PF_WC_GRES_LOCAL = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) U' (P:real^(3,1)finite_sum->real^2->real^1) P'
    (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
     open S /\ pastecart z y IN S /\
     (!w. w IN S ==> U (fstcart w) (sndcart w) = U' (fstcart w) (sndcart w)) /\
     (!w. w IN S ==> P (fstcart w) (sndcart w) = P' (fstcart w) (sndcart w))
     ==> ns_gresidual h U P z y = ns_gresidual h U' P' z y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i w. w IN S ==> ns_gpartial h i (U:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w) =
                                 ns_gpartial h i U' (fstcart w) (sndcart w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_GPARTIAL_LOCAL THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  REWRITE_TAC[ns_gresidual] THEN
  SUBGOAL_THEN `(U:real^(3,1)finite_sum->real^2->real^3) z y = U' z y` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (y:real^2)` o
      check (fun th -> can (find_term (fun t -> t = `U':real^(3,1)finite_sum->real^2->real^3`)) (concl th) &&
                       not (can (find_term (fun t -> t = `ns_gpartial`)) (concl th)))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. ns_gpartial h i (U:real^(3,1)finite_sum->real^2->real^3) z y = ns_gpartial h i U' z y /\
                    ns_gpartial h i (ns_gpartial h i U) z y = ns_gpartial h i (ns_gpartial h i U') z y /\
                    ns_gpartial h i (P:real^(3,1)finite_sum->real^2->real^1) z y = ns_gpartial h i P' z y`
  (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_WC_GPARTIAL_LOCAL THEN
  EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_SIMP_TAC[]);;

let NS_PF_WC_GLIN_LOCAL = prove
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
   [MATCH_MP_TAC NS_PF_WC_GRES_LOCAL THEN EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_WC_GRES_LOCAL THEN EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN BINOP_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (y:real^2)` o
        check (fun th -> can (find_term (fun t -> t = `W':real^(3,1)finite_sum->real^2->real^3`)) (concl th))) THEN
      ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
      MATCH_MP_TAC NS_PF_WC_GPARTIAL_LOCAL THEN
      EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]]]);;


let NS_PF_WC_WAVE_TERM_SUB = prove
 (`!Phi (a:num->complex) b (x:real^3).
     ns_wave_term Phi (\i. a i - b i) x = ns_wave_term Phi a x - ns_wave_term Phi b x`,
  REWRITE_TAC[ns_wave_term; ns_cyl2cart; VECTOR_3; COMPLEX_SUB_RDISTRIB; RE_SUB] THEN
  VECTOR_ARITH_TAC);;

let NS_PF_WC_WAVE_FIELD_SUB = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) e
    (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) f2 z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs
     ==> ns_wave_field c g us Hs e (\lab m i p. f1 lab m i p - f2 lab m i p) z y =
         ns_wave_field c g us Hs e f1 z y - ns_wave_field c g us Hs e f2 z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_field; NS_PF_WC_WAVE_TERM_SUB] THEN
  ASM_SIMP_TAC[NS_PF_WC_LABS_AT_FINITE; VSUM_SUB; VECTOR_SUB_LDISTRIB]);;

(* Wave fields depend only on the amplitudes at the lifted points of the     *)
(* labels present.                                                           *)
let NS_PF_WC_WAVE_FIELD_EQ_AT = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) e
    (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) f2 z y.
     (!lab k i. lab IN ns_labs_at c g z y /\ k IN Hs /\ 1 <= i /\ i <= 3
                ==> f1 lab k i (ns_lpt2 (ns69_h c) (ns_lband lab) z y) =
                    f2 lab k i (ns_lpt2 (ns69_h c) (ns_lband lab) z y))
     ==> ns_wave_field c g us Hs e f1 z y = ns_wave_field c g us Hs e f2 z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_field] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `k:int` THEN DISCH_TAC THEN REWRITE_TAC[ns_wave_term] THEN
  AP_TERM_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  ASM_SIMP_TAC[ARITH]);;

print_string "NS_PF_WC_G27A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Classes of the families at both harmonics.                                *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_FM_TAIL_CLASSES = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr
     ==> (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_pf_wc_fm m f lab k i) /\
                    ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_pf_wc_tail c g us m f t pr lab k i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_wc_hyp c g us alpha m f t pr` THEN SIMP_TAC[ns_pf_wc_hyp]; ALL_TAC] THEN
  SUBGOAL_THEN `~(--m:int = m)` ASSUME_TAC THENL [UNDISCH_TAC `~(m:int = &0)` THEN INT_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `i:num`] THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ns_wcls_cut c g (ns_lenv c g us) alpha
                  (\lab p. (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i p) /\
                ns_wcls_cut c g (ns_lenv c g us) alpha (\lab p. ns_pf_wc_tail0 c g us m f t pr lab i p)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ns_pf_wc_hyp c g us alpha m f t pr` THEN REWRITE_TAC[ns_pf_wc_hyp] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_WC_TAIL0_CUT THEN MAP_EVERY EXISTS_TAC [`c0:real`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV o ABS_CONV) [GSYM ETA_AX] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[ns_pf_wc_fm; ns_pf_wc_tail] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_CUT_CNJ THEN ASM_REWRITE_TAC[]);;

(* The GLIN_PHYS amplitude of the stored potential is the family ramp.       *)
let NS_PF_WC_RAMP_FAMILY = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) t pr.
     (\lab k i p. ns_pf_wc_lu c g us lab k (\i p. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k i p) i p +
                  ns_pf_wc_lp c g us lab k (ns_pf_wc_cpr c g m pr lab k) i p +
                  Cx(ns_beps (ns69_h c) (ns_lband lab)) *
                  ns_vamp c g us
                    (\lab k i p. ns_vamp c g us
                       (\lab k' i' p'. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k' i' p') lab k i p) lab k i p) =
     ns_pf_wc_ramp c g us m t pr`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_ramp]);;

print_string "NS_PF_WC_G27B_LOADED\n";;

(* Near the axis the lifted linearized residual of the stored waves vanishes. *)
let NS_PF_WC_GLIN_AXIS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr (z:real^(3,1)finite_sum) (y:real^2) qb.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\
     z IN ns_local_domain (ns69_h c) qb /\ ns_XX (ns69_h c) z < ns69_Xa c
     ==> ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
           (ns_gcurl (ns69_h c) (ns_wave_pot c g us {m, --m} (ns_pf_wc_cut c g us m t)))
           (ns_wave_pr c g us {m, --m} (ns_pf_wc_cpr c g m pr)) z y = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_CLASSES_P1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cu") (CONJUNCTS_THEN2 (LABEL_TAC "cp") (K ALL_TAC))) THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     fstcart w IN {z':real^(3,1)finite_sum | z' IN ns_local_domain (ns69_h c) qb /\
                                                            ns_XX (ns69_h c) z' < ns69_Xa c}}` THEN
  SUBGOAL_THEN `open(S:real^((3,1)finite_sum,2)finite_sum->bool) /\ pastecart z y IN S` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_OPEN_FST_PRE THEN MATCH_MP_TAC NS_PF_SB_OPEN_DOM_XLT THEN
      ASM_REAL_ARITH_TAC;
      EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN S ==> fstcart w IN ns_local_domain (ns69_h c) qb /\
                               ns_XX (ns69_h c) (fstcart (w:real^((3,1)finite_sum,2)finite_sum)) < ns69_Xa c`
  ASSUME_TAC THENL [EXPAND_TAC "S" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN S ==> ns_wave_pot c g us {m, --m} (ns_pf_wc_cut c g us m t)
                     (fstcart (w:real^((3,1)finite_sum,2)finite_sum)) (sndcart w) = vec 0`
  (LABEL_TAC "pot0") THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:real^((3,1)finite_sum,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[ns_wave_pot] THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_ZERO THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "cu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `\z:real^(3,1)finite_sum. \y:real^2. ns69_uB c z`;
                 `\z:real^(3,1)finite_sum. \y:real^2. ns69_uB c z`;
                 `\z:real^(3,1)finite_sum. \y:real^2. ns69_pB c z`;
                 `\z:real^(3,1)finite_sum. \y:real^2. ns69_pB c z`;
                 `ns_gcurl (ns69_h c) (ns_wave_pot c g us {m, --m} (ns_pf_wc_cut c g us m t))`;
                 `\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3`;
                 `ns_wave_pr c g us {m, --m} (ns_pf_wc_cpr c g m pr)`;
                 `\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^1`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_WC_GLIN_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THENL
     [MATCH_MP_TAC NS_PF_WC_GCURL_ZERO THEN EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN
      ASM_REWRITE_TAC[PASTECART_FST_SND] THEN USE_THEN "pot0" (fun th -> SIMP_TAC[th]);
      FIRST_X_ASSUM(MP_TAC o SPEC `w:real^((3,1)finite_sum,2)finite_sum` o
        check (fun th -> can (find_term (fun t -> t = `ns_XX (ns69_h c)`)) (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_PF_SB_WAVE_PR_ZERO THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2`] THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN USE_THEN "cp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ns_glin; VECTOR_ADD_RID; ETA_AX; VECTOR_SUB_REFL; VEC_COMPONENT; VECTOR_MUL_LZERO; VSUM_0]);;

print_string "NS_PF_WC_G27C_LOADED\n";;

(* At the field level: the P9.1 residual is the physical wave field of       *)
(* the tails on the local domain.                                            *)
let NS_PF_WC_RES_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr (z:real^(3,1)finite_sum) qb.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\
     z IN ns_local_domain (ns69_h c) qb
     ==> ns_phys (ns69_h c)
           (\z y. ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                    (ns_gcurl (ns69_h c) (ns_wave_pot c g us {m, --m} (ns_pf_wc_cut c g us m t)))
                    (ns_wave_pr c g us {m, --m} (ns_pf_wc_cpr c g m pr)) z y +
                  ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_wc_fm m f) z y -
                  ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2)
                    (ns_pf_wc_fprime c g us m t pr) z y) z =
         ns_phys (ns69_h c) (ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2)
                               (ns_pf_wc_tail c g us m f t pr)) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_wc_hyp c g us alpha m f t pr` THEN SIMP_TAC[ns_pf_wc_hyp]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {m:int, --m} /\ ~(&0 IN {m:int, --m})` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
    UNDISCH_TAC `~(m:int = &0)` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_CLASSES_P1) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_CLASSES_VAMP) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FPRIME_PROPS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FM_TAIL_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ft") THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fp") (K ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "va") (LABEL_TAC "vva")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cu") (CONJUNCTS_THEN2 (LABEL_TAC "cp") (K ALL_TAC))) THEN
  REWRITE_TAC[ns_phys] THEN
  ABBREV_TAC `y0 = ns_yph (ns69_h c) (ns_mer (z:real^(3,1)finite_sum))` THEN
  ASM_CASES_TAC `&0 < ns_rr2 (z:real^(3,1)finite_sum)` THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `{m:int, --m}`; `alpha + &1 / &2`; `alpha:real`;
                   `alpha - &1 / &2`; `alpha + &1 / &2`; `ns_pf_wc_cut c g us m t`; `ns_pf_wc_cpr c g m pr`;
                   `z:real^(3,1)finite_sum`; `qb:real`] NS_PF_WC_GLIN_PHYS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ns_phys; NS_PF_WC_RAMP_FAMILY] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM NS_PF_WC_WAVE_FIELD_SUB; GSYM NS_PF_WC_WAVE_FIELD_ADD] THEN
    MATCH_MP_TAC NS_PF_WC_WAVE_FIELD_EQ_AT THEN
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `k:int`; `i:num`] THEN
    REWRITE_TAC[ns_labs_at; IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_WC_FIELD_AMP THEN
    MAP_EVERY EXISTS_TAC [`c0:real`; `alpha:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* on the axis *)
  SUBGOAL_THEN `ns_XX (ns69_h c) z < ns69_Xa c` ASSUME_TAC THENL
   [MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_SB_RR2_POS) THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_rr2 (z:real^(3,1)finite_sum) = &0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_PF_SB_XX_AXIS] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL
   [UNDISCH_TAC `(z:real^(3,1)finite_sum) IN ns_local_domain (ns69_h c) qb` THEN
    SIMP_TAC[ns_local_domain; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                `z:real^(3,1)finite_sum`; `y0:real^2`; `qb:real`] NS_PF_WC_GLIN_AXIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!F1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
      (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
             ==> ?P a. ns_wcls_cut c g P a (\lab. F1 lab k i))
      ==> ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2) F1 z y0 = vec 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_field] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[ns_labs_at; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[VECTOR_MUL_EQ_0] THEN DISJ2_TAC THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `k:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_TERM_ZERO THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:int`; `i:num`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:num#(int#int#int)#bool->real->real` (X_CHOOSE_TAC `a:real`)) THEN
    MATCH_MP_TAC NS_PF_SB_CUT_ZERO_OFFSHELL THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `a:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_wc_fm m f) z y0 = vec 0 /\
    ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_wc_fprime c g us m t pr) z y0 = vec 0 /\
    ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_wc_tail c g us m f t pr) z y0 = vec 0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha:real`] THEN
      USE_THEN "ft" (MP_TAC o SPECL [`k:int`; `i:num`]) THEN ASM_SIMP_TAC[];
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2 - &3 * ns_kap`] THEN
      USE_THEN "fp" (MP_TAC o SPECL [`k:int`; `i:num`]) THEN ASM_SIMP_TAC[];
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha:real`] THEN
      USE_THEN "ft" (MP_TAC o SPECL [`k:int`; `i:num`]) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC);;

print_string "NS_PF_WC_G27D_LOADED\n";;

(* ========================================================================= *)
(* Fragment g28: smoothness and jets of the residual; the tails in every     *)
(* decayed envelope; first-band raises (NS_PF_WC_EVENTUALLY_AND/MONO,        *)
(* WITH_N0_TWICE and SETUP_MONO are copied, renamed, from NS_PF_CYCLE_ of   *)
(* ns_pf_cycle.ml).                                                          *)
(* ========================================================================= *)

let NS_PF_WC_RES_SMOOTH_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr qb.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr
     ==> smooth_map_on (ns_local_domain (ns69_h c) qb)
           (ns_phys (ns69_h c)
             (\z y. ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                      (ns_gcurl (ns69_h c) (ns_wave_pot c g us {m, --m} (ns_pf_wc_cut c g us m t)))
                      (ns_wave_pr c g us {m, --m} (ns_pf_wc_cpr c g m pr)) z y +
                    ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_wc_fm m f) z y -
                    ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2)
                      (ns_pf_wc_fprime c g us m t pr) z y)) /\
         (!l z. z IN ns_local_domain (ns69_h c) qb
                ==> iterated_partial l
                      (ns_phys (ns69_h c)
                        (\z y. ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                                 (ns_gcurl (ns69_h c) (ns_wave_pot c g us {m, --m} (ns_pf_wc_cut c g us m t)))
                                 (ns_wave_pr c g us {m, --m} (ns_pf_wc_cpr c g m pr)) z y +
                               ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2)
                                 (ns_pf_wc_fm m f) z y -
                               ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2)
                                 (ns_pf_wc_fprime c g us m t pr) z y)) z =
                    iterated_partial l
                      (ns_phys (ns69_h c) (ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2)
                                             (ns_pf_wc_tail c g us m f t pr))) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  SUBGOAL_THEN `open(ns_local_domain (ns69_h c) qb)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_LOC_DOMAIN_OPEN THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ns_local_domain (ns69_h c) qb
        ==> ns_phys (ns69_h c)
              (\z y. ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                       (ns_gcurl (ns69_h c) (ns_wave_pot c g us {m, --m} (ns_pf_wc_cut c g us m t)))
                       (ns_wave_pr c g us {m, --m} (ns_pf_wc_cpr c g m pr)) z y +
                     ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_wc_fm m f) z y -
                     ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2)
                       (ns_pf_wc_fprime c g us m t pr) z y) z =
            ns_phys (ns69_h c) (ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2)
                                  (ns_pf_wc_tail c g us m f t pr)) z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_RES_EQ THEN
    MAP_EVERY EXISTS_TAC [`c0:real`; `alpha:real`; `qb:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `ns_phys (ns69_h c) (ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2)
                                      (ns_pf_wc_tail c g us m f t pr))` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_PF_SB_WAVE_PHYS_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha:real`] THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                  `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                  `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                  `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FM_TAIL_CLASSES) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `ns_local_domain (ns69_h c) qb` THEN ASM_SIMP_TAC[]]);;

(* The tails at both harmonics in a decayed envelope.                        *)
let NS_PF_WC_TAIL_DECAY = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr (Q:num#(int#int#int)#bool->real->real).
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\
     (!lab v. &0 <= Q lab v) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab /\
              &1 / &5 <= abs(v / ns_Ls c g lab - &1 / &2)
              ==> ns_lenv c g us lab v <= Q lab v)
     ==> !k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
               ==> ns_wcls_cut c g Q alpha (\lab. ns_pf_wc_tail c g us m f t pr lab k i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_wc_hyp c g us alpha m f t pr` THEN SIMP_TAC[ns_pf_wc_hyp]; ALL_TAC] THEN
  SUBGOAL_THEN `~(--m:int = m)` ASSUME_TAC THENL [UNDISCH_TAC `~(m:int = &0)` THEN INT_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `i:num`] THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ns_wcls_cut c g Q alpha (\lab p. ns_pf_wc_tail0 c g us m f t pr lab i p)` ASSUME_TAC THENL
   [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_WC_TAIL0_DECAY THEN
    EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [GSYM ETA_AX] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[ns_pf_wc_tail] THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_CUT_CNJ THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* First-band raises.                                                        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_WITH_N0_TWICE = prove
 (`!(g:ns69geo) a b. ns69g_with_n0 (ns69g_with_n0 g a) b = ns69g_with_n0 g b`,
  REWRITE_TAC[FORALL_PAIR_THM; ns69g_with_n0]);;

let NS_PF_WC_EVENTUALLY_AND = prove
 (`!(g:ns69geo) P Q.
     ns_eventually_g g P /\ ns_eventually_g g Q ==> ns_eventually_g g (\g'. P g' /\ Q g')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `N1:num`) (X_CHOOSE_TAC `N2:num`)) THEN
  EXISTS_TAC `MAX N1 N2` THEN REWRITE_TAC[ARITH_RULE `MAX a b <= n <=> a <= n /\ b <= n`] THEN
  ASM_SIMP_TAC[]);;

let NS_PF_WC_EVENTUALLY_MONO = prove
 (`!(g:ns69geo) P Q. (!g'. P g' ==> Q g') /\ ns_eventually_g g P ==> ns_eventually_g g Q`,
  REWRITE_TAC[ns_eventually_g] THEN MESON_TAC[]);;

let NS_PF_WC_SETUP_MONO = prove
 (`!(c:ns69ctx) (g:ns69geo) us n1.
     ns69_setup c g us /\ ns69g_n0 g <= n1 ==> ns69_setup c (ns69g_with_n0 g n1) us`,
  REWRITE_TAC[ns69_setup] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[NS_PF_LABELS_GEO_BASE_MONO; NS_PF_LABELS_SLOT_MONO]);;

(* Eventually the setup holds with bands >= 8 and a normal context exists.   *)
let NS_PF_WC_CTX_EVENTUALLY = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us ==> ns_eventually_g g (\g'. ?c0. ns_pf_wc_ctx c g' us c0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_NCTX_EVENTUALLY) THEN
  REWRITE_TAC[ns_eventually_g] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `MAX N (MAX 8 (ns69g_n0 g))` THEN X_GEN_TAC `n1:num` THEN
  REWRITE_TAC[ARITH_RULE `MAX a b <= n <=> a <= n /\ b <= n`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n1:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c0:real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ns_pf_wc_ctx; NS_PF_LABELS_WITH_N0] THEN
  MATCH_MP_TAC NS_PF_WC_SETUP_MONO THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_WC_G28A_LOADED\n";;

(* ========================================================================= *)
(* Fragment g29: the assembly of Proposition 9.1.  At a fixed geometry with  *)
(* the context, nonnegative hyperbolic rates and the tail flatness of        *)
(* ns_pf_wavecurl_flat.ml, the conclusion holds with f' = ns_pf_wc_fprime;   *)
(* then the three eventual facts are combined and the lets of the statement  *)
(* unfolded.                                                                 *)
(* ========================================================================= *)

(* The decayed envelope is nonnegative and dominates lenv off the middle    *)
(* fifth of the pulse window.                                                *)
let NS_PF_WC_PTAIL_PROPS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     &0 < us /\ &0 < ns69g_r0 g /\ (!lab. lab IN ns_labels c g ==> &0 <= ns_llam0 c g lab)
     ==> (!lab v. &0 <= ns_pf_wcf_ptail c g us lab v) /\
         (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab /\
                  &1 / &5 <= abs(v / ns_Ls c g lab - &1 / &2)
                  ==> ns_lenv c g us lab v <= ns_pf_wcf_ptail c g us lab v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[ns_pf_wcf_ptail; REAL_LE_MIN; NS_PF_WC_LENV_NN; REAL_EXP_POS_LE];
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
     [REWRITE_TAC[ns_Ls] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[NS_PF_CLASSES_CBAND_POS];
      ALL_TAC] THEN
    REWRITE_TAC[ns_pf_wcf_ptail; REAL_LE_MIN; REAL_LE_REFL] THEN
    MATCH_MP_TAC NS_PF_WC_LENV_DECAY THEN ASM_SIMP_TAC[]]);;

let NS_PF_WC_EVENTUALLY_MONO_IMP = prove
 (`!(g:ns69geo) P Q. ns_eventually_g g P ==> (!g'. P g' ==> Q g') ==> ns_eventually_g g Q`,
  MESON_TAC[NS_PF_WC_EVENTUALLY_MONO]);;

print_string "NS_PF_WC_G29A_LOADED\n";;

(* At a fixed geometry: the conclusion of P9.1 in terms of the stored        *)
(* families, given the tail flatness at this geometry.                       *)
let NS_PF_WC_P91_CORE = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha (m:int) f t pr.
     ns_pf_wc_ctx c g us c0 /\ ns_pf_wc_hyp c g us alpha m f t pr /\
     (!lab. lab IN ns_labels c g ==> &0 <= ns_llam0 c g lab) /\
     (!(Hs:int->bool) a alpha (Tm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
        FINITE Hs /\
        (!k i. k IN Hs /\ 1 <= i /\ i <= 3
               ==> ns_wcls_cut c g (ns_pf_wcf_ptail c g us) alpha (\lab. Tm lab k i))
        ==> !l N. ALL (\i. 1 <= i /\ i <= 4) l
                  ==> ?C. !z. z IN ns69_dom c g
                              ==> norm(iterated_partial l
                                         (ns_phys (ns69_h c) (ns_wave_field c g us Hs a Tm)) z)
                                  <= C * ns_qq (ns69_h c) z pow N)
     ==> (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
                      (\lab. ns_pf_wc_cut c g us m t lab k i)) /\
         (!k. k IN {m, --m}
              ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. ns_pf_wc_cpr c g m pr lab k)) /\
         (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                ==> ns_wcls c g (ns_lenv c g us) alpha
                      (\lab. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k i)) /\
         (?f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
            (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                   ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - &3 * ns_kap) (\lab. f' lab k i)) /\
            (!lab i p. f' lab (--m) i p = cnj(f' lab m i p)) /\
            (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                   ==> ?C. !z. z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
                               ==> norm(iterated_partial l
                                          (ns_phys (ns69_h c)
                (\z y. ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                         (ns_gcurl (ns69_h c) (ns_wave_pot c g us {m, --m} (ns_pf_wc_cut c g us m t)))
                         (ns_wave_pr c g us {m, --m} (ns_pf_wc_cpr c g m pr)) z y +
                       ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_wc_fm m f) z y -
                       ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2) f' z y))
                                          z)
                                   <= C * ns_qq (ns69_h c) z pow N) /\
            smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2))
              (ns_phys (ns69_h c)
                (\z y. ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                         (ns_gcurl (ns69_h c) (ns_wave_pot c g us {m, --m} (ns_pf_wc_cut c g us m t)))
                         (ns_wave_pr c g us {m, --m} (ns_pf_wc_cpr c g m pr)) z y +
                       ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_wc_fm m f) z y -
                       ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2) f' z y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "flat")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_WC_CTX_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_CLASSES_P1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  EXISTS_TAC `ns_pf_wc_fprime c g us m t pr` THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_FPRIME_PROPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`; `ns_bQ (ns69g_n0 g) / &2`] NS_PF_WC_RES_SMOOTH_JETS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) (LABEL_TAC "jets")) THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `N:num`] THEN DISCH_TAC THEN
  USE_THEN "flat" (MP_TAC o SPECL [`{m, --m}:int->bool`; `&2 * ns_aexp (ns69_h c) + &1 / &2`; `alpha:real`;
                                   `ns_pf_wc_tail c g us m f t pr`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    MATCH_MP_TAC NS_PF_WC_TAIL_DECAY THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_WC_PTAIL_PROPS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `N:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (LABEL_TAC "cb")) THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  REMOVE_THEN "jets" (MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "cb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ns69_dom; ns69_qbig]);;

print_string "NS_PF_WC_G29B_LOADED\n";;

(* The let-bound families of the statement are the stored families.          *)
let NS_PF_WC_CUT_FOLD = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
     (\lab (k:int) i p. if k = m
                    then Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
                         ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) (ns_lnorm c g us lab p)
                                    (\k'. t lab k' p) i
                    else cnj(Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
                             ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) (ns_lnorm c g us lab p)
                                        (\k'. t lab k' p) i)) =
     ns_pf_wc_cut c g us m t`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_cut]);;

let NS_PF_WC_CPR_FOLD = prove
 (`!(c:ns69ctx) (g:ns69geo) (m:int) (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     (\lab (k:int) p. if k = m
                    then Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * pr lab p
                    else cnj(Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * pr lab p)) =
     ns_pf_wc_cpr c g m pr`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_cpr]);;

let NS_PF_WC_FM_FOLD = prove
 (`!(m:int) (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
     (\lab (k:int) i p. if k = m then f lab i p else cnj(f lab i p)) = ns_pf_wc_fm m f`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_fm]);;

let NS_PF_WC_WAVE_PR_FOLD = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     (\z y. lift(sum (ns_labs_at c g z y)
                  (\lab. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c))) *
                         sum {m, --m} (\k. Re(ns_pf_wc_cpr c g m pr lab k (ns_lpt2 (ns69_h c) (ns_lband lab) z y) *
                                        cexp(ii * Cx(ns_kmphase c g us lab k z y))))))) =
     ns_wave_pr c g us {m, --m} (ns_pf_wc_cpr c g m pr)`,
  REWRITE_TAC[FUN_EQ_THM; ns_wave_pr]);;

print_string "NS_PF_WC_G29C_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Proposition 9.1 (linear wave bounds).                                     *)
(* ------------------------------------------------------------------------- *)

let NS_PROP_9_1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
          (\g'. !alpha (m:int) (Hs:int->bool)
   (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
   (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
   (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
    ~(m = &0) /\ Hs = {m, --m} /\
    (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g' (ns_lenv c g' us) alpha (\lab. f lab i)) /\
    (!lab p. lab IN ns_labels c g' /\ p IN ns_Ecl c g' lab /\
             &0 <= ns_vcoord c g' lab (sndcart p) /\ ns_vcoord c g' lab (sndcart p) <= ns_Ls c g' lab
             ==> ns_pulse_eq c g' us lab m (t lab) (pr lab) (f lab) p) /\
    (!i. 1 <= i /\ i <= 3 ==> ns_wcls c g' (ns_lenv c g' us) alpha (\lab. t lab i)) /\
    ns_wcls c g' (ns_lenv c g' us) (alpha + &1 / &2) pr /\
    (!lab. (!i. ns_zper (t lab i)) /\ ns_zper (pr lab)) /\
    (!lab p. lab IN ns_labels c g' /\ p IN ns_Edom c g' lab /\
             ~(lift(FST(ns_rpair c g' lab (sndcart p))) IN
               closure (IMAGE lift {s:real | ~(ns69g_chig g' s = &0)}))
             ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
    (!lab p. lab IN ns_labels c g' /\ ~(p IN ns_Edom c g' lab)
             ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
    (!lab. lab IN ns_labels c g' ==> (!i. ns_cdesc c lab (t lab i)) /\ ns_cdesc c lab (pr lab))
    ==> let h = ns69_h c in
        let cut = \lab (k:int) i p. if k = m
                    then Cx(ns69g_psi g' (ns_vcoord c g' lab (sndcart p) / ns_Ls c g' lab)) *
                         ns_curlpot (ns_kfreq h (ns_lband lab) * real_of_int m) (ns_lnorm c g' us lab p)
                                    (\k'. t lab k' p) i
                    else cnj(Cx(ns69g_psi g' (ns_vcoord c g' lab (sndcart p) / ns_Ls c g' lab)) *
                             ns_curlpot (ns_kfreq h (ns_lband lab) * real_of_int m) (ns_lnorm c g' us lab p)
                                        (\k'. t lab k' p) i) in
        let cpr = \lab (k:int) p. if k = m
                    then Cx(ns69g_psi g' (ns_vcoord c g' lab (sndcart p) / ns_Ls c g' lab)) * pr lab p
                    else cnj(Cx(ns69g_psi g' (ns_vcoord c g' lab (sndcart p) / ns_Ls c g' lab)) * pr lab p) in
        let fm = \lab (k:int) i p. if k = m then f lab i p else cnj(f lab i p) in
        (!k i. k IN Hs /\ 1 <= i /\ i <= 3
               ==> ns_wcls_cut c g' (ns_lenv c g' us) (alpha + &1 / &2) (\lab. cut lab k i)) /\
        (!k. k IN Hs ==> ns_wcls_cut c g' (ns_lenv c g' us) (alpha + &1 / &2) (\lab. cpr lab k)) /\
        (!k i. k IN Hs /\ 1 <= i /\ i <= 3
               ==> ns_wcls c g' (ns_lenv c g' us) alpha (\lab. ns_vamp c g' us cut lab k i)) /\
        (?f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
           (!k i. k IN Hs /\ 1 <= i /\ i <= 3
                  ==> ns_wcls_cut c g' (ns_lenv c g' us) (alpha + &1 / &2 - &3 * ns_kap) (\lab. f' lab k i)) /\
           (!lab i p. f' lab (--m) i p = cnj(f' lab m i p)) /\
           (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                  ==> ?C. !z. z IN ns_local_domain h (ns_bQ (ns69g_n0 g') / &2)
                              ==> norm(iterated_partial l
                                     (ns_phys h
                                        (\z y. ns_glin h (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                                                 (ns_gcurl h (ns_wave_pot c g' us Hs cut))
                                                 (\z y. lift(sum (ns_labs_at c g' z y)
                                                          (\lab. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp h)) *
                                                                 sum Hs (\k. Re(cpr lab k (ns_lpt2 h (ns_lband lab) z y) *
                                                                                cexp(ii * Cx(ns_kmphase c g' us lab k z y))))))) z y +
                                               ns_wave_field c g' us Hs (&2 * ns_aexp h + &1 / &2) fm z y -
                                               ns_wave_field c g' us Hs (&2 * ns_aexp h + &1 / &2) f' z y))
                                     z)
                                  <= C * ns_qq h z pow N) /\
                       smooth_map_on (ns_local_domain h (ns_bQ (ns69g_n0 g') / &2))
                                     (ns_phys h
                                        (\z y. ns_glin h (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                                                 (ns_gcurl h (ns_wave_pot c g' us Hs cut))
                                                 (\z y. lift(sum (ns_labs_at c g' z y)
                                                          (\lab. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp h)) *
                                                                 sum Hs (\k. Re(cpr lab k (ns_lpt2 h (ns_lband lab) z y) *
                                                                                cexp(ii * Cx(ns_kmphase c g' us lab k z y))))))) z y +
                                               ns_wave_field c g' us Hs (&2 * ns_aexp h + &1 / &2) fm z y -
                                               ns_wave_field c g' us Hs (&2 * ns_aexp h + &1 / &2) f' z y))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  (* eventually: the hyperbolic rates are nonnegative (Lemma 7.1) *)
  SUBGOAL_THEN `ns_eventually_g g (\g'. !lab. lab IN ns_labels c g' ==> &0 <= ns_llam0 c g' lab)`
  (LABEL_TAC "e2") THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PHASE_LEMMA_7_1_STRONG) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_PF_WC_EVENTUALLY_MONO_IMP o
                  check (fun th -> can (find_term (fun t -> t = `ns_lBs`)) (concl th))) THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `g':ns69geo` THEN BETA_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`
      (X_CHOOSE_THEN `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`
        (X_CHOOSE_THEN `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`
          (LABEL_TAC "l71" o CONJUNCT1)))) THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    REMOVE_THEN "l71" (MP_TAC o C MP (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c g'`) o
                       SPEC `lab:num#(int#int#int)#bool`) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    UNDISCH_TAC `&0 < c1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* eventually: the context, and the tail flatness *)
  LABEL_TAC "e1" (MATCH_MP NS_PF_WC_CTX_EVENTUALLY (ASSUME `ns69_setup (c:ns69ctx) (g:ns69geo) us`)) THEN
  LABEL_TAC "e3" (MATCH_MP NS_PF_WCF_TAIL_FLAT (ASSUME `ns69_setup (c:ns69ctx) (g:ns69geo) us`)) THEN
  USE_THEN "e1" (fun e1 -> USE_THEN "e2" (fun e2 -> USE_THEN "e3" (fun e3 ->
    MP_TAC(MATCH_MP NS_PF_WC_EVENTUALLY_MONO_IMP
      (MATCH_MP NS_PF_WC_EVENTUALLY_AND (CONJ e1 (MATCH_MP NS_PF_WC_EVENTUALLY_AND (CONJ e2 e3)))))))) THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `g':ns69geo` THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c0:real`) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`alpha:real`; `m:int`; `Hs:int->bool`;
                       `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `ns_pf_wc_hyp c g' us alpha m f t pr` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_wc_hyp] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g':ns69geo`; `us:real`; `c0:real`; `alpha:real`; `m:int`;
                `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_WC_P91_CORE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  GEN_REWRITE_TAC (RAND_CONV o DEPTH_CONV) [NS_PF_WC_CUT_FOLD; NS_PF_WC_CPR_FOLD; NS_PF_WC_FM_FOLD] THEN
  GEN_REWRITE_TAC (RAND_CONV o DEPTH_CONV) [NS_PF_WC_WAVE_PR_FOLD] THEN
  DISCH_THEN ACCEPT_TAC);;

print_string "NS_PF_WC_G29D_LOADED\n";;

