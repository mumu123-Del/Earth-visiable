(* ========================================================================= *)
(* File ns_pf_prim_pulse.ml: the uncut primary pulse.  The theorem           *)
(* NS_PF_PRIM_PULSE says that, eventually in n0, for good primary data w0 =  *)
(* psi(v / Ls) t the uncut amplitude t and its pulse pressure satisfy the    *)
(* hypotheses of Proposition 9.1 at m = 1 with zero source.  It is the       *)
(* instance of a generic core NS_PF_PP_CORE in the slow scalar factor a      *)
(* (here a = sqrt of the Cramer weight; Step 2 of Proposition 9.6, in        *)
(* ns_pf_step2.ml, uses the signed increment).                               *)
(*                                                                           *)
(* Route.  t = G th with G = sqrt(eps)/2 eta a chig(xi) on the shell, so     *)
(* the slow factor G depends on the slow point and xi only, and the         *)
(* homogeneous pulse th (ns_pf_cov_hpulse) carries the pulse ODE.  The      *)
(* smoothness and the class bounds of G come from those of the CUT          *)
(* amplitude W = psi G th (a hypothesis, W in the class W_beta): on the set  *)
(* where psi = 1 and th_1 > 0, G = W_1 / th_1, and G is invariant along the *)
(* v-direction, so the jets of G at any point equal its jets at the point   *)
(* of the same slow point and xi with v = Ls/2.  No jet control of a itself  *)
(* is used (a is only controlled where eta is nonzero).  The pressure is    *)
(* the pulse formula with 1/|n|^2 replaced by a smooth cutoff of |n|^2,     *)
(* equal to it where |n|^2 >= c0 (ns_pf_cov_nctx).                          *)
(*                                                                           *)
(* Fragment f0: definitions.                                                 *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_cycle.ml";;
needs "src/ns_pf_cov_jets.ml";;

prioritize_real();;

type_invention_error := true;;

(* The generic cut amplitude of a slow scalar factor a (harmonic 1): the     *)
(* primary data ns_pf_cov_w0 with sqrt(cramer)_s replaced by a.             *)
let ns_pf_pp_camp = new_definition
 `ns_pf_pp_camp (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
                (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real)
                (lab:num#(int#int#int)#bool) (i:num) (p:real^(3,2)finite_sum) =
    if p IN ns_cshell c
    then Cx(sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2 *
            ns_lcut c g (ns_lband lab,ns_lbox lab,T) (fstcart p) * a lab p *
            ns_pf_cov_bhat c g th lab p$i)
    else Cx(&0)`;;

(* The slow factor G = sqrt(eps)/2 eta a chig(xi) on the shell.             *)
let ns_pf_pp_G = new_definition
 `ns_pf_pp_G (c:ns69ctx) (g:ns69geo) (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real)
             (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    if p IN ns_cshell c
    then sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2 *
         ns_lcut c g (ns_lband lab,ns_lbox lab,T) (fstcart p) * a lab p *
         ns69g_chig g (FST(ns_rpair c g lab (sndcart p)))
    else &0`;;

(* The uncut amplitude t = G th on the label domain E+ of a label.          *)
let ns_pf_pp_t = new_definition
 `ns_pf_pp_t (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
             (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real)
             (lab:num#(int#int#int)#bool) (i:num) (p:real^(3,2)finite_sum) =
    if lab IN ns_labels c g /\ p IN ns_Edom c g lab
    then Cx(ns_pf_pp_G c g a lab p * th lab p$i)
    else Cx(&0)`;;

(* Smooth cutoff of |n|^2: 0 below c0/4, 1 above c0/2.                      *)
let ns_pf_pp_sig = new_definition
 `ns_pf_pp_sig c0 s = smooth_step((s - c0 / &4) / (c0 / &4))`;;

(* The real pressure factor of the homogeneous pulse th (pulse formula with *)
(* the cutoff of |n|^2), and the pressure pr = i G rho.                     *)
let ns_pf_pp_rho = new_definition
 `ns_pf_pp_rho (c:ns69ctx) (g:ns69geo) us
               (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) c0
               (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    ns_pf_pp_sig c0 (ns_lnorm c g us lab p dot ns_lnorm c g us lab p) *
    (ns_lnorm c g us lab p dot
       (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** th lab p) -
     ns_lnormd c g us lab p dot th lab p) /
    (ns_kfreq (ns69_h c) (ns_lband lab) *
     (ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`;;

let ns_pf_pp_pr = new_definition
 `ns_pf_pp_pr (c:ns69ctx) (g:ns69geo) us
              (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
              (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) c0
              (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    if lab IN ns_labels c g /\ p IN ns_Edom c g lab
    then ii * Cx(ns_pf_pp_G c g a lab p * ns_pf_pp_rho c g us th c0 lab p)
    else Cx(&0)`;;

(* The common hypotheses at one geometry: setup, first band >= 8, the      *)
(* normal context (ns_pf_cov_nctx), the strong frame of Lemma 7.1          *)
(* (ns_pf_pulse_strong), a homogeneous pulse th, and a slow factor a that  *)
(* depends on the slow point only.                                          *)
let ns_pf_pp_ctx = new_definition
 `ns_pf_pp_ctx (c:ns69ctx) (g:ns69geo) us c0 Cs cs
     (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
     (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
     (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
     C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
     (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) <=>
   ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_nctx c g us c0 /\
   ns_pf_pulse_strong c g us Cs cs Bf Bl E /\ &0 < c1 /\ ns_pf_cov_hpulse c g us C c1 th /\
   (!lab p q. fstcart p = fstcart q ==> a lab p = a lab q)`;;

print_string "NS_PF_PP_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: deck shifts.  A torus shift d whose image under            *)
(* Jpow(ilev - clev) is an integer vector (integer shifts, and the descent *)
(* shifts of ns_cdesc for first band >= 8) preserves the label domain E+,  *)
(* the rectangle coordinates, the slow factor G, the homogeneous pulse,   *)
(* the phase normal and hence t and pr.  The pulse cutoff identity.        *)
(* ========================================================================= *)

let NS_PF_PP_ORECT_DECK = prove
 (`!(c:ns69ctx) (g:ns69geo) w lab (H:real^2) d.
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) d)
     ==> (H + d IN ns_orect c g w lab <=> H IN ns_orect c g w lab)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_orect; IN_ELIM_THM; NS_PF_COV_JPOW_ADD] THEN
  EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`xi:real`; `et:real`] THENL
   [EXISTS_TAC `k - ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                            (d:real^2)`;
    EXISTS_TAC `k + ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                            (d:real^2)`] THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN VECTOR_ARITH_TAC);;

let NS_PF_PP_SND_TSHIFT = prove
 (`!d (p:real^(3,2)finite_sum). sndcart(ns_tshift d p) = sndcart p + d`,
  REWRITE_TAC[ns_tshift; SNDCART_PASTECART]);;

let NS_PF_PP_EDOM_DECK = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (p:real^(3,2)finite_sum) d.
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) d)
     ==> (ns_tshift d p IN ns_Edom c g lab <=> p IN ns_Edom c g lab)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_Edom; IN_ELIM_THM; NS_PF_CLASSES_TSHIFT_LDOM; NS_PF_PP_SND_TSHIFT] THEN
  ASM_SIMP_TAC[NS_PF_PP_ORECT_DECK]);;

let NS_PF_PP_VCOORD_DECK = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) d.
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) d)
     ==> ns_vcoord c g lab (H + d) = ns_vcoord c g lab H`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_vcoord] THEN
  ASM_SIMP_TAC[NS_PF_COV_RPAIR_DECK]);;

let NS_PF_PP_CSHELL_FST = prove
 (`!(c:ns69ctx) (p:real^(3,2)finite_sum) q.
     fstcart p = fstcart q ==> (p IN ns_cshell c <=> q IN ns_cshell c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM]);;

let NS_PF_PP_G_DECK = prove
 (`!(c:ns69ctx) (g:ns69geo) (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab
    (p:real^(3,2)finite_sum) d.
     (!lab p q. fstcart p = fstcart q ==> a lab p = a lab q) /\
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) d)
     ==> ns_pf_pp_G c g a lab (ns_tshift d p) = ns_pf_pp_G c g a lab p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_pp_G] THEN
  SUBGOAL_THEN `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab (ns_tshift d p) = a lab p`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NS_PF_COV_FST_TSHIFT]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_tshift d (p:real^(3,2)finite_sum) IN ns_cshell c <=> p IN ns_cshell c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_PP_CSHELL_FST THEN REWRITE_TAC[NS_PF_COV_FST_TSHIFT]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_COV_FST_TSHIFT; NS_PF_PP_SND_TSHIFT; NS_PF_COV_RPAIR_DECK]);;

let NS_PF_PP_TH_DECK = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    lab (p:real^(3,2)finite_sum) d.
     ns_pf_cov_hpulse c g us C c1 th /\ lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) d)
     ==> th lab (ns_tshift d p) = th lab p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ns_tshift d (p:real^(3,2)finite_sum)`; `p:real^(3,2)finite_sum`] o
             CONJUNCT1 o CONJUNCT2) THEN
  ASM_SIMP_TAC[NS_PF_PP_EDOM_DECK; NS_PF_COV_FST_TSHIFT; NS_PF_PP_SND_TSHIFT; NS_PF_PP_VCOORD_DECK]);;

let NS_PF_PP_LNORM_DECK = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) d.
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) d)
     ==> ns_lnorm c g us lab (ns_tshift d p) = ns_lnorm c g us lab p /\
         ns_lnormd c g us lab (ns_tshift d p) = ns_lnormd c g us lab p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ns_lnorm; ns_lnormd; NS_PF_COV_FST_TSHIFT; NS_PF_PP_SND_TSHIFT; NS_PF_PP_VCOORD_DECK]);;

let NS_PF_PP_T_DECK = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) c0 lab i (p:real^(3,2)finite_sum) d.
     ns_pf_cov_hpulse c g us C c1 th /\
     (!lab p q. fstcart p = fstcart q ==> a lab p = a lab q) /\
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) d)
     ==> ns_pf_pp_t c g th a lab i (ns_tshift d p) = ns_pf_pp_t c g th a lab i p /\
         ns_pf_pp_pr c g us th a c0 lab (ns_tshift d p) = ns_pf_pp_pr c g us th a c0 lab p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_pp_t; ns_pf_pp_pr] THEN
  ASM_SIMP_TAC[NS_PF_PP_EDOM_DECK] THEN
  ASM_CASES_TAC `lab IN ns_labels c g /\ p IN ns_Edom c g lab` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab (ns_tshift d p) = th lab p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PP_TH_DECK THEN
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_pp_G c g a lab (ns_tshift d p) = ns_pf_pp_G c g a lab p` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_PP_G_DECK THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ns_pf_pp_rho; NS_PF_PP_LNORM_DECK; NS_PF_COV_FST_TSHIFT]);;

(* Points of E+ outside the closed rectangle: chig(xi) psi(v / Ls) = 0.     *)
let NS_PF_PP_RECT_OUT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2).
     ns_slot_system c g /\ ns_geo_base c g /\
     H IN ns_orect c g (&2 * ns69g_r0 g) lab /\ ~(H IN ns_rect c g (ns69g_r0 g) lab)
     ==> ns69g_chig g (FST(ns_rpair c g lab H)) *
         ns69g_psi g (ns_vcoord c g lab H / ns_Ls c g lab) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_RPAIR o REWRITE_RULE[ns_orect; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  ASM_CASES_TAC `abs(FST(ns_rpair c g lab H)) <= ns69g_r0 g /\
                 abs(SND(ns_rpair c g lab H)) <= ns69g_r0 g` THENL
   [UNDISCH_TAC `~((H:real^2) IN ns_rect c g (ns69g_r0 g) lab)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`FST(ns_rpair c g lab H)`; `SND(ns_rpair c g lab H)`; `k:real^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[DE_MORGAN_THM; REAL_NOT_LE]) THENL
   [SUBGOAL_THEN `ns69g_chig g (FST(ns_rpair c g lab H)) = &0`
     (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN
    UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN
    DISCH_THEN(MP_TAC o SPEC `FST(ns_rpair c g lab H)` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
               CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns69g_psi g (ns_vcoord c g lab H / ns_Ls c g lab) = &0`
   (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
  SUBGOAL_THEN `ns_vcoord c g lab H / ns_Ls c g lab - &1 / &2 =
                SND(ns_rpair c g lab H) / (&2 * ns69g_r0 g)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_vcoord; ns_Ls] THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN
    UNDISCH_TAC `&0 < ns69g_r0 g` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &3 <= abs(ns_vcoord c g lab H / ns_Ls c g lab - &1 / &2)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_DIV] THEN
    SUBGOAL_THEN `abs(&2 * ns69g_r0 g) = &2 * ns69g_r0 g` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < r ==> &0 < &2 * r`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN
  DISCH_THEN(MP_TAC o SPEC `ns_vcoord c g lab H / ns_Ls c g lab` o CONJUNCT1 o CONJUNCT2 o
             CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_PP_F1_LOADED\n";;

(* Facts unpacked from the common hypotheses and from ns_geo_base.          *)
let NS_PF_PP_CTX_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real).
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a
     ==> ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ &0 < us /\
         &0 < ns69_h c /\ ns69_h c < &1 / &100 /\ &0 < ns69g_r0 g /\ 8 <= ns69g_n0 g /\
         (!lab. lab IN ns_labels c g ==> 8 <= ns_lband lab) /\
         ns_pf_cov_nctx c g us c0 /\ ns_pf_pulse_strong c g us Cs cs Bf Bl E /\
         &0 < c1 /\ ns_pf_cov_hpulse c g us C c1 th /\
         (!lab p q. fstcart p = fstcart q ==> a lab p = a lab q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pp_ctx; ns69_setup] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN ASM_MESON_TAC[LE_TRANS]);;

let NS_PF_PP_GEO_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns_geo_base c g
     ==> smooth_map_on (:real^1) (lift o ns69g_chig g o drop) /\
         (!s. ~(ns69g_chig g s = &0) ==> abs s < ns69g_r0 g) /\
         smooth_map_on (:real^1) (lift o ns69g_psi g o drop) /\
         (!s. abs(s - &1 / &2) <= &1 / &5 ==> ns69g_psi g s = &1) /\
         (!s. ~(ns69g_psi g s = &0) ==> abs(s - &1 / &2) < &1 / &3) /\
         (?s. ~(ns69g_chig g s = &0)) /\
         (!s. &0 <= ns69g_chig g s /\ ns69g_chig g s <= &1) /\
         (!s. &0 <= ns69g_psi g s /\ ns69g_psi g s <= &1)`,
  SIMP_TAC[ns_geo_base]);;

print_string "NS_PF_PP_F1B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: translations along the pulse direction v_t, the mid point   *)
(* (same slow point and xi, v = Ls/2), the key identity Re W_1 = G psi th_1 *)
(* on E+, and the smoothness of the slow factor G on E+.                    *)
(* ========================================================================= *)

let NS_PF_PP_TGE_POS = prove
 (`!e. &0 < ns_Tg pow e`,
  GEN_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_PULSE_TG_GT4 THEN REAL_ARITH_TAC);;

(* Moving the torus point along v_t moves eta by s Tg^e and keeps xi.        *)
let NS_PF_PP_RPAIR_VT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) s.
     ns_slot_system c g /\ H IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     abs(SND(ns_rpair c g lab H) +
         s * ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)))
     < &2 * ns69g_r0 g
     ==> ns_rpair c g lab (H + s % ns_vt) =
         (FST(ns_rpair c g lab H),
          SND(ns_rpair c g lab H) +
          s * ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))) /\
         H + s % ns_vt IN ns_orect c g (&2 * ns69g_r0 g) lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_RPAIR o REWRITE_RULE[ns_orect; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) (H + s % ns_vt) =
    ns69g_cen g lab + FST(ns_rpair c g lab H) % ns_vr +
    (SND(ns_rpair c g lab H) +
     s * ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))) % ns_vt + k`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_COV_JPOW_ADD; NS_PF_COV_JPOW_CMUL; NS_PF_COV_JPOW_VT] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_RPAIR_EQ THEN EXISTS_TAC `k:real^2` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`FST(ns_rpair c g lab H)`;
      `SND(ns_rpair c g lab H) +
       s * ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))`;
      `k:real^2`] THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_PP_EDOM_VT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (q:real^(3,2)finite_sum) s.
     ns_slot_system c g /\ q IN ns_Edom c g lab /\
     abs(SND(ns_rpair c g lab (sndcart q)) +
         s * ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)))
     < &2 * ns69g_r0 g
     ==> ns_tshift (s % ns_vt) q IN ns_Edom c g lab /\
         fstcart(ns_tshift (s % ns_vt) q) = fstcart q /\
         ns_rpair c g lab (sndcart(ns_tshift (s % ns_vt) q)) =
         (FST(ns_rpair c g lab (sndcart q)),
          SND(ns_rpair c g lab (sndcart q)) +
          s * ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_CLASSES_TSHIFT_LDOM; NS_PF_COV_FST_TSHIFT; NS_PF_PP_SND_TSHIFT] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart (q:real^(3,2)finite_sum)`; `s:real`] NS_PF_PP_RPAIR_VT) THEN
  ASM_SIMP_TAC[]);;

let NS_PF_PP_G_VT = prove
 (`!(c:ns69ctx) (g:ns69geo) (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab
    (q:real^(3,2)finite_sum) s.
     (!lab p q. fstcart p = fstcart q ==> a lab p = a lab q) /\
     ns_slot_system c g /\ q IN ns_Edom c g lab /\
     abs(SND(ns_rpair c g lab (sndcart q)) +
         s * ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)))
     < &2 * ns69g_r0 g
     ==> ns_pf_pp_G c g a lab (ns_tshift (s % ns_vt) q) = ns_pf_pp_G c g a lab q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `q:real^(3,2)finite_sum`; `s:real`] NS_PF_PP_EDOM_VT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_pp_G] THEN
  SUBGOAL_THEN `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab (ns_tshift (s % ns_vt) q) =
                a lab q` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_tshift (s % ns_vt) (q:real^(3,2)finite_sum) IN ns_cshell c <=> q IN ns_cshell c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_PP_CSHELL_FST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The mid point of q: same slow point and xi, eta = 0 (v = Ls/2).          *)
let ns_pf_pp_mid = new_definition
 `ns_pf_pp_mid (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) (q:real^(3,2)finite_sum) =
    ns_tshift ((--(SND(ns_rpair c g lab (sndcart q))) /
                ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))) %
               ns_vt) q`;;

let NS_PF_PP_MID = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (q:real^(3,2)finite_sum).
     ns_slot_system c g /\ q IN ns_Edom c g lab
     ==> ns_pf_pp_mid c g lab q IN ns_Edom c g lab /\
         fstcart(ns_pf_pp_mid c g lab q) = fstcart q /\
         ns_rpair c g lab (sndcart(ns_pf_pp_mid c g lab q)) = (FST(ns_rpair c g lab (sndcart q)), &0) /\
         ns_vcoord c g lab (sndcart(ns_pf_pp_mid c g lab q)) = ns_Ls c g lab / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(ISPEC `ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)`
               NS_PF_PP_TGE_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `SND(ns_rpair c g lab (sndcart (q:real^(3,2)finite_sum))) +
    (--(SND(ns_rpair c g lab (sndcart q))) /
     ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))) *
    ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) = &0`
  ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`;
                 `--(SND(ns_rpair c g lab (sndcart (q:real^(3,2)finite_sum)))) /
                  ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))`]
                NS_PF_PP_EDOM_VT) THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM ns_pf_pp_mid] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_vcoord; ns_Ls] THEN ASM_REWRITE_TAC[SND] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN CONV_TAC REAL_FIELD);;

let NS_PF_PP_MID_ECL = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (q:real^(3,2)finite_sum).
     ns_slot_system c g /\ q IN ns_Edom c g lab /\
     abs(FST(ns_rpair c g lab (sndcart q))) <= ns69g_r0 g
     ==> ns_pf_pp_mid c g lab q IN ns_Ecl c g lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`]
                NS_PF_PP_MID) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  UNDISCH_TAC `ns_pf_pp_mid c g lab q IN ns_Edom c g lab` THEN
  REWRITE_TAC[ns_Edom; ns_Ecl; IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_RPAIR o REWRITE_RULE[ns_orect; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`FST(ns_rpair c g lab (sndcart (q:real^(3,2)finite_sum)))`; `&0`; `k:real^2`] THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PP_G_MID = prove
 (`!(c:ns69ctx) (g:ns69geo) (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab
    (q:real^(3,2)finite_sum).
     (!lab p q. fstcart p = fstcart q ==> a lab p = a lab q) /\
     ns_slot_system c g /\ q IN ns_Edom c g lab
     ==> ns_pf_pp_G c g a lab (ns_pf_pp_mid c g lab q) = ns_pf_pp_G c g a lab q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_pp_mid] THEN
  MATCH_MP_TAC NS_PF_PP_G_VT THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)`
               NS_PF_PP_TGE_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(ns_rpair c g lab (sndcart (q:real^(3,2)finite_sum))) +
    (--(SND(ns_rpair c g lab (sndcart q))) /
     ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))) *
    ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) = &0`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))` THEN
    CONV_TAC REAL_FIELD;
    ASM_REAL_ARITH_TAC]);;

(* The key identity on E+: Re W_1 = G psi(v / Ls) th_1.                    *)
let NS_PF_PP_KEY = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab (q:real^(3,2)finite_sum) i.
     ns_slot_system c g /\ ns_geo_base c g /\ q IN ns_Edom c g lab
     ==> ns_pf_pp_camp c g th a lab i q =
         Cx(ns_pf_pp_G c g a lab q * ns69g_psi g (ns_vcoord c g lab (sndcart q) / ns_Ls c g lab) *
            th lab q$i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_pp_camp; ns_pf_pp_G; ns_pf_cov_bhat] THEN
  ASM_CASES_TAC `(q:real^(3,2)finite_sum) IN ns_cshell c` THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
  ASM_CASES_TAC `sndcart (q:real^(3,2)finite_sum) IN ns_rect c g (ns69g_r0 g) lab` THEN
  ASM_REWRITE_TAC[VECTOR_MUL_COMPONENT; VEC_COMPONENT; CX_INJ] THENL
   [CONV_TAC REAL_RING; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart (q:real^(3,2)finite_sum)`] NS_PF_PP_RECT_OUT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(q:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN SIMP_TAC[ns_Edom; IN_ELIM_THM];
    ALL_TAC] THEN
  CONV_TAC REAL_RING);;

(* The homogeneous pulse at the mid point: th_1 >= c1 (lenv(Ls/2) = 1).     *)
let NS_PF_PP_LENV_MID = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab. ns_lenv c g us lab (ns_Ls c g lab / &2) = &1`,
  REWRITE_TAC[ns_lenv; REAL_LE_REFL; REAL_INTEGRAL_REFL; REAL_EXP_0]);;

let NS_PF_PP_TH1_MID = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    lab (q:real^(3,2)finite_sum).
     ns_pf_cov_hpulse c g us C c1 th /\ ns_slot_system c g /\ lab IN ns_labels c g /\
     q IN ns_Edom c g lab /\ fstcart q IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     abs(FST(ns_rpair c g lab (sndcart q))) <= ns69g_r0 g
     ==> c1 <= th lab (ns_pf_pp_mid c g lab q)$1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "hp") (LABEL_TAC "hj")) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`]
                NS_PF_PP_MID) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`]
                NS_PF_PP_MID_ECL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "hp" (MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ns_pf_pp_mid c g lab q` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[NS_PF_PP_LENV_MID; REAL_MUL_RID] THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_Ls c g lab` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Ls] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; NS_PF_CLASSES_CBAND_POS];
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

print_string "NS_PF_PP_F2A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the slow factor G is smooth on E+.  Locally G = 0 (off the  *)
(* doubled box, or where |xi| > r0), or G(q) = G(q + w) = Re W_1 / th_1 at   *)
(* q + w, where w is the v_t-translation taking the reference point to its  *)
(* mid point (there psi = 1 and th_1 >= c1).                                *)
(* ========================================================================= *)

let NS_PF_PP_OPEN_GT = prove
 (`!(s:real^M->bool) (f:real^M->real) r.
     open s /\ (\x. lift(f x)) continuous_on s ==> open {x | x IN s /\ r < f x}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^M. lift(f x)`; `s:real^M->bool`; `{z:real^1 | z$1 > r}`]
                CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM; LIFT_COMPONENT; real_gt]);;

let NS_PF_PP_OPEN_NEAR = prove
 (`!(s:real^M->bool) (f:real^M->real) y e.
     open s /\ (\x. lift(f x)) continuous_on s ==> open {x | x IN s /\ abs(f x - y) < e}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^M. lift(f x)`; `s:real^M->bool`; `ball(lift y, e)`]
                CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_REWRITE_TAC[OPEN_BALL; IN_BALL; DIST_LIFT] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  MESON_TAC[REAL_ABS_SUB]);;

let NS_PF_PP_LBAND_TRIPLE = prove
 (`!n (a:int#int#int) s. ns_lband (n,a,s) = n /\ ns_lbox (n,a,s) = a`,
  REWRITE_TAC[ns_lband; ns_lbox]);;

let NS_PF_PP_G_OFFBOX = prove
 (`!(c:ns69ctx) (g:ns69geo) (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab
    (q:real^(3,2)finite_sum).
     ns_slow_partition (ns69g_sm g) /\
     ~(fstcart q IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab))
     ==> ns_pf_pp_G c g a lab q = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_slow_partition] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69g_sm g (ns_lband lab) (ns_lbox lab) (fstcart (q:real^(3,2)finite_sum)) = &0`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_pp_G; ns_lcut; NS_PF_PP_LBAND_TRIPLE; REAL_MUL_LZERO; REAL_MUL_RZERO; COND_ID]);;

let NS_PF_PP_G_XI = prove
 (`!(c:ns69ctx) (g:ns69geo) (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab
    (q:real^(3,2)finite_sum).
     ns_geo_base c g /\ ns69g_r0 g <= abs(FST(ns_rpair c g lab (sndcart q)))
     ==> ns_pf_pp_G c g a lab q = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_GEO_FACTS) THEN
  SUBGOAL_THEN `ns69g_chig g (FST(ns_rpair c g lab (sndcart (q:real^(3,2)finite_sum)))) = &0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `FST(ns_rpair c g lab (sndcart (q:real^(3,2)finite_sum)))` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term (fun t -> t = `ns69g_r0 g`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_pp_G; REAL_MUL_RZERO; COND_ID]);;

(* v / Ls - 1/2 = eta / (2 r0).                                             *)
let NS_PF_PP_VLS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2).
     &0 < ns69g_r0 g
     ==> ns_vcoord c g lab H / ns_Ls c g lab - &1 / &2 = SND(ns_rpair c g lab H) / (&2 * ns69g_r0 g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_vcoord; ns_Ls] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN
  UNDISCH_TAC `&0 < ns69g_r0 g` THEN CONV_TAC REAL_FIELD);;

let NS_PF_PP_PSI_ONE = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2).
     ns_geo_base c g /\ &0 < ns69g_r0 g /\ abs(SND(ns_rpair c g lab H)) <= &2 * ns69g_r0 g / &5
     ==> ns69g_psi g (ns_vcoord c g lab H / ns_Ls c g lab) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_GEO_FACTS) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_PP_VLS; REAL_ABS_DIV] THEN
  SUBGOAL_THEN `abs(&2 * ns69g_r0 g) = &2 * ns69g_r0 g` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < r ==> &0 < &2 * r`] THEN ASM_REAL_ARITH_TAC);;

(* On the set where psi = 1 and th_1 > 0, G = Re W_1 / th_1.               *)
let NS_PF_PP_G_ON_V = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab (y:real^(3,2)finite_sum).
     ns_slot_system c g /\ ns_geo_base c g /\ y IN ns_Edom c g lab /\
     abs(SND(ns_rpair c g lab (sndcart y))) <= &2 * ns69g_r0 g / &5 /\ &0 < th lab y$1
     ==> ns_pf_pp_G c g a lab y = Re(ns_pf_pp_camp c g th a lab 1 y) / th lab y$1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_PP_KEY; NS_PF_PP_PSI_ONE; RE_CX; REAL_MUL_RID] THEN
  UNDISCH_TAC `&0 < (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab y$1` THEN
  CONV_TAC REAL_FIELD);;

(* Continuity facts on E+.                                                  *)
let NS_PF_PP_RPAIR_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_slot_system c g
     ==> (\q. lift(FST(ns_rpair c g lab (sndcart q)))) continuous_on ns_Edom c g lab /\
         (\q. lift(SND(ns_rpair c g lab (sndcart q)))) continuous_on ns_Edom c g lab`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o MATCH_MP NS_PF_COV_RPAIR_SMOOTH) THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON)) THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
  ASM_REWRITE_TAC[SUBSET; ns_Edom; IN_ELIM_THM] THEN SIMP_TAC[]);;

(* The three local representations of G near a point p of E+.            *)
let NS_PF_PP_G_LOCAL_A = prove
 (`!(c:ns69ctx) (g:ns69geo) (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab
    (p:real^(3,2)finite_sum).
     ns_slow_partition (ns69g_sm g) /\ open(ns_Edom c g lab) /\ p IN ns_Edom c g lab /\
     ~(fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab))
     ==> ?t (h:real^(3,2)finite_sum->real^1).
           open t /\ p IN t /\ t SUBSET ns_Edom c g lab /\ smooth_map_on t h /\
           (!y. y IN t ==> lift(ns_pf_pp_G c g a lab y) = h y)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\
                 fstcart q IN (:real^3) DIFF ns_sbox (&2) (ns_lband lab) (ns_lbox lab)}` THEN
  EXISTS_TAC `\q:real^(3,2)finite_sum. vec 0:real^1` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; OPEN_DIFF; OPEN_UNIV; NS_PF_COV_CLOSED_SBOX];
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[SMOOTH_MAP_ON_CONST];
    REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM LIFT_NUM] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_PF_PP_G_OFFBOX THEN ASM_REWRITE_TAC[]]);;

let NS_PF_PP_G_LOCAL_B = prove
 (`!(c:ns69ctx) (g:ns69geo) (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab
    (p:real^(3,2)finite_sum).
     ns_geo_base c g /\ open(ns_Edom c g lab) /\
     (\q. lift(FST(ns_rpair c g lab (sndcart q)))) continuous_on ns_Edom c g lab /\
     p IN ns_Edom c g lab /\ ns69g_r0 g < abs(FST(ns_rpair c g lab (sndcart p)))
     ==> ?t (h:real^(3,2)finite_sum->real^1).
           open t /\ p IN t /\ t SUBSET ns_Edom c g lab /\ smooth_map_on t h /\
           (!y. y IN t ==> lift(ns_pf_pp_G c g a lab y) = h y)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\
                 ns69g_r0 g < abs(FST(ns_rpair c g lab (sndcart q)))}` THEN
  EXISTS_TAC `\q:real^(3,2)finite_sum. vec 0:real^1` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ns_Edom c g lab`; `\q:real^(3,2)finite_sum. abs(FST(ns_rpair c g lab (sndcart q)))`;
                   `ns69g_r0 g`] NS_PF_PP_OPEN_GT) THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_LIFT_ABS];
    ASM_REWRITE_TAC[IN_ELIM_THM];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[SMOOTH_MAP_ON_CONST];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM LIFT_NUM] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_PF_PP_G_XI THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* The main case: x in the doubled box and |xi| <= r0; w is the v_t-         *)
(* translation from p to its mid point.                                     *)
let NS_PF_PP_G_LOCAL_C = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab (p:real^(3,2)finite_sum).
     ns_slot_system c g /\ ns_geo_base c g /\ ns_pf_cov_hpulse c g us C c1 th /\
     (!lab p q. fstcart p = fstcart q ==> a lab p = a lab q) /\ lab IN ns_labels c g /\
     open(ns_Edom c g lab) /\
     smooth_map_on (ns_Edom c g lab) (ns_pf_pp_camp c g th a lab 1) /\
     smooth_map_on (ns_Edom c g lab) (th lab) /\
     (\q. lift(SND(ns_rpair c g lab (sndcart q)))) continuous_on ns_Edom c g lab /\
     &0 < c1 /\ p IN ns_Edom c g lab /\
     fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     abs(FST(ns_rpair c g lab (sndcart p))) <= ns69g_r0 g
     ==> ?t (h:real^(3,2)finite_sum->real^1).
           open t /\ p IN t /\ t SUBSET ns_Edom c g lab /\ smooth_map_on t h /\
           (!y. y IN t ==> lift(ns_pf_pp_G c g a lab y) = h y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  ABBREV_TAC `s0 = --(SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))) /
                   ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))` THEN
  ABBREV_TAC `w = pastecart (vec 0:real^3) (s0 % ns_vt)` THEN
  SUBGOAL_THEN `!q:real^(3,2)finite_sum. ns_tshift (s0 % ns_vt) q = q + w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[NS_PF_CLASSES_TSHIFT_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_pp_mid c g lab p = p + w` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pf_pp_mid]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:real^(3,2)finite_sum.
      SND(ns_rpair c g lab (sndcart q)) +
      s0 * ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) =
      SND(ns_rpair c g lab (sndcart q)) - SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "s0" THEN
    MP_TAC(ISPEC `ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)`
                 NS_PF_PP_TGE_POS) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `V = {y:real^(3,2)finite_sum | y IN ns_Edom c g lab /\ &0 < (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab y$1}` THEN
  SUBGOAL_THEN `open(V:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN
    MP_TAC(ISPECL [`ns_Edom c g lab`; `\y:real^(3,2)finite_sum. (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab y$1`;
                   `&0`] NS_PF_PP_OPEN_GT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  ABBREV_TAC `t = {q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\
                     abs(SND(ns_rpair c g lab (sndcart q)) - SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))) <
                     &2 * ns69g_r0 g / &5} INTER {q | q + w IN V}` THEN
  SUBGOAL_THEN `open(t:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_Edom c g lab`; `\q:real^(3,2)finite_sum. SND(ns_rpair c g lab (sndcart q))`;
                     `SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))`; `&2 * ns69g_r0 g / &5`]
                    NS_PF_PP_OPEN_NEAR) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
      ASM_SIMP_TAC[CONTINUOUS_ADD; CONTINUOUS_CONST; CONTINUOUS_AT_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q:real^(3,2)finite_sum. q IN t
                  ==> q IN ns_Edom c g lab /\ q + w IN ns_Edom c g lab /\ &0 < (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab (q + w)$1 /\
                      abs(SND(ns_rpair c g lab (sndcart q)) - SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))) <
                      &2 * ns69g_r0 g / &5`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN EXPAND_TAC "V" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `t:real^(3,2)finite_sum->bool` THEN
  EXISTS_TAC `\q:real^(3,2)finite_sum.
                lift(Re(ns_pf_pp_camp c g th a lab 1 (q + w)) / th lab (q + w)$1)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* p IN t *)
    EXPAND_TAC "t" THEN EXPAND_TAC "V" THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; REAL_SUB_REFL; REAL_ABS_NUM] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o
      check (fun th -> concl th = `ns_pf_pp_mid c g lab p = p + (w:real^(3,2)finite_sum)`)) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
                  NS_PF_PP_MID) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_PP_TH1_MID) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    (* t SUBSET Edom *)
    ASM_SIMP_TAC[SUBSET];
    (* smoothness of the translated formula *)
    MP_TAC(ISPECL
     [`t:real^(3,2)finite_sum->bool`; `V:real^(3,2)finite_sum->bool`;
      `\y:real^(3,2)finite_sum. lift(Re(ns_pf_pp_camp c g th a lab 1 y) / th lab y$1)`;
      `w:real^(3,2)finite_sum`] SMOOTH_MAP_ON_TRANSLATE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "V" THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_COV_SM_DIV THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "V" THEN SIMP_TAC[IN_ELIM_THM; REAL_LT_IMP_NZ] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN
    (CONJ_TAC THENL [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[RE_DEF] THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  (* The local identity. *)
  X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:real^(3,2)finite_sum` o
    check (fun th -> is_forall(concl th) && can (find_term (fun u -> u = `t:real^(3,2)finite_sum->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `abs(SND(ns_rpair c g lab (sndcart (q:real^(3,2)finite_sum))) +
                    s0 * ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)))
                < &2 * ns69g_r0 g`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`;
                 `s0:real`] NS_PF_PP_EDOM_VT) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`;
                 `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`; `s0:real`] NS_PF_PP_G_VT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_PP_G_ON_V THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PP_G_LOCAL_FORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab (p:real^(3,2)finite_sum).
     ns_slot_system c g /\ ns_geo_base c g /\ ns_pf_cov_hpulse c g us C c1 th /\
     (!lab p q. fstcart p = fstcart q ==> a lab p = a lab q) /\ lab IN ns_labels c g /\
     open(ns_Edom c g lab) /\
     smooth_map_on (ns_Edom c g lab) (ns_pf_pp_camp c g th a lab 1) /\
     smooth_map_on (ns_Edom c g lab) (th lab) /\
     (\q. lift(SND(ns_rpair c g lab (sndcart q)))) continuous_on ns_Edom c g lab /\
     &0 < c1 /\ p IN ns_Edom c g lab /\
     fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     abs(FST(ns_rpair c g lab (sndcart p))) <= ns69g_r0 g
     ==> ?t. open t /\ p IN t /\ t SUBSET ns_Edom c g lab /\
             !y. y IN t
                 ==> y + pastecart (vec 0)
                       ((--(SND(ns_rpair c g lab (sndcart p))) /
                         ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))) %
                        ns_vt) IN ns_Edom c g lab /\
                     &0 < th lab (y + pastecart (vec 0)
                       ((--(SND(ns_rpair c g lab (sndcart p))) /
                         ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))) %
                        ns_vt))$1 /\
                     lift(ns_pf_pp_G c g a lab y) =
                     lift(Re(ns_pf_pp_camp c g th a lab 1
                               (y + pastecart (vec 0)
                                 ((--(SND(ns_rpair c g lab (sndcart p))) /
                                   ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) -
                                              ns_clev (ns69_h c) (ns_lband lab))) % ns_vt))) /
                          th lab (y + pastecart (vec 0)
                                 ((--(SND(ns_rpair c g lab (sndcart p))) /
                                   ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) -
                                              ns_clev (ns69_h c) (ns_lband lab))) % ns_vt))$1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  ABBREV_TAC `s0 = --(SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))) /
                   ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))` THEN
  ABBREV_TAC `w = pastecart (vec 0:real^3) (s0 % ns_vt)` THEN
  SUBGOAL_THEN `!q:real^(3,2)finite_sum. ns_tshift (s0 % ns_vt) q = q + w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[NS_PF_CLASSES_TSHIFT_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_pp_mid c g lab p = p + w` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pf_pp_mid]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:real^(3,2)finite_sum.
      SND(ns_rpair c g lab (sndcart q)) +
      s0 * ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) =
      SND(ns_rpair c g lab (sndcart q)) - SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "s0" THEN
    MP_TAC(ISPEC `ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)`
                 NS_PF_PP_TGE_POS) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `V = {y:real^(3,2)finite_sum | y IN ns_Edom c g lab /\ &0 < (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab y$1}` THEN
  SUBGOAL_THEN `open(V:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN
    MP_TAC(ISPECL [`ns_Edom c g lab`; `\y:real^(3,2)finite_sum. (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab y$1`;
                   `&0`] NS_PF_PP_OPEN_GT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  ABBREV_TAC `t = {q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\
                     abs(SND(ns_rpair c g lab (sndcart q)) - SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))) <
                     &2 * ns69g_r0 g / &5} INTER {q | q + w IN V}` THEN
  SUBGOAL_THEN `open(t:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_Edom c g lab`; `\q:real^(3,2)finite_sum. SND(ns_rpair c g lab (sndcart q))`;
                     `SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))`; `&2 * ns69g_r0 g / &5`]
                    NS_PF_PP_OPEN_NEAR) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
      ASM_SIMP_TAC[CONTINUOUS_ADD; CONTINUOUS_CONST; CONTINUOUS_AT_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q:real^(3,2)finite_sum. q IN t
                  ==> q IN ns_Edom c g lab /\ q + w IN ns_Edom c g lab /\ &0 < (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab (q + w)$1 /\
                      abs(SND(ns_rpair c g lab (sndcart q)) - SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))) <
                      &2 * ns69g_r0 g / &5`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN EXPAND_TAC "V" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `t:real^(3,2)finite_sum->bool` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* p IN t *)
    EXPAND_TAC "t" THEN EXPAND_TAC "V" THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; REAL_SUB_REFL; REAL_ABS_NUM] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o
      check (fun th -> concl th = `ns_pf_pp_mid c g lab p = p + (w:real^(3,2)finite_sum)`)) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
                  NS_PF_PP_MID) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_PP_TH1_MID) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    (* t SUBSET Edom *)
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  (* The local identity. *)
  X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:real^(3,2)finite_sum` o
    check (fun th -> is_forall(concl th) && can (find_term (fun u -> u = `t:real^(3,2)finite_sum->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `abs(SND(ns_rpair c g lab (sndcart (q:real^(3,2)finite_sum))) +
                    s0 * ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)))
                < &2 * ns69g_r0 g`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`;
                 `s0:real`] NS_PF_PP_EDOM_VT) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`;
                 `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`; `s0:real`] NS_PF_PP_G_VT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_PP_G_ON_V THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PP_G_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) beta lab.
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a /\
     ns_wcls c g (ns_lenv c g us) beta (\lab. ns_pf_pp_camp c g th a lab 1) /\
     lab IN ns_labels c g
     ==> smooth_map_on (ns_Edom c g lab) (\q. lift(ns_pf_pp_G c g a lab q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS)
    (CONJUNCTS_THEN2 (LABEL_TAC "wc") ASSUME_TAC)) THEN
  SUBGOAL_THEN `open(ns_Edom c g lab)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab) (ns_pf_pp_camp c g th a lab 1)` ASSUME_TAC THENL
   [REMOVE_THEN "wc" (MP_TAC o CONJUNCT1 o REWRITE_RULE[ns_wcls]) THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab)
                  ((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PP_RPAIR_CONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `fstcart (p:real^(3,2)finite_sum) IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)` THENL
   [ALL_TAC;
    MATCH_MP_TAC NS_PF_PP_G_LOCAL_A THEN ASM_MESON_TAC[ns_geo_base]] THEN
  ASM_CASES_TAC `ns69g_r0 g < abs(FST(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum))))` THENL
   [MATCH_MP_TAC NS_PF_PP_G_LOCAL_B THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_PP_G_LOCAL_C THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`;
                          `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_PP_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: the pulse equation at m = 1 with zero source.  G is         *)
(* constant along v_t, so tdir(G th_i) = G tdir th_i, and the homogeneous   *)
(* pulse ODE of th (ns_pf_cov_hpulse) gives the system on the doubled box;  *)
(* off the doubled box t vanishes near the point.                           *)
(* ========================================================================= *)

(* A map constant along a line through p has zero derivative along it.     *)
let NS_PF_PP_DIRDERIV_ZERO = prove
 (`!(Fm:real^M->real^N) p d e.
     Fm differentiable (at p) /\ &0 < e /\ (!s. abs s < e ==> Fm(p + s % d) = Fm p)
     ==> frechet_derivative Fm (at p) d = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((Fm:real^M->real^N) has_derivative frechet_derivative Fm (at p)) (at p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]; ALL_TAC] THEN
  SUBGOAL_THEN `((\s:real^1. p + drop s % (d:real^M)) has_derivative (\s. drop s % d)) (at (vec 0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s:real^1. p:real^M`; `\h:real^1. vec 0:real^M`; `\s:real^1. drop s % (d:real^M)`;
                   `\s:real^1. drop s % (d:real^M)`; `at (vec 0:real^1)`] HAS_DERIVATIVE_ADD) THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN
    CONJ_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s:real^1. p + drop s % (d:real^M)`; `Fm:real^M->real^N`;
                 `\s:real^1. drop s % (d:real^M)`; `frechet_derivative (Fm:real^M->real^N) (at p)`;
                 `vec 0:real^1`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(((Fm:real^M->real^N) o (\s:real^1. p + drop s % d)) has_derivative (\s. vec 0))
                (at (vec 0))` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_AT THEN
    EXISTS_TAC `\s:real^1. (Fm:real^M->real^N) p` THEN EXISTS_TAC `e:real` THEN
    ASM_REWRITE_TAC[HAS_DERIVATIVE_CONST; o_THM; DIST_0; NORM_1] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(Fm:real^M->real^N) o (\s:real^1. p + drop s % d)`;
                 `frechet_derivative (Fm:real^M->real^N) (at p) o (\s:real^1. drop s % d)`;
                 `\s:real^1. vec 0:real^N`; `vec 0:real^1`] FRECHET_DERIVATIVE_UNIQUE_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `lift(&1)`) THEN
  REWRITE_TAC[o_THM; LIFT_DROP; VECTOR_MUL_LID]);;

let NS_PF_PP_PD_LINEAR = prove
 (`!k (L:real^N->real^P) (Fm:real^M->real^N) p.
     linear L /\ Fm differentiable (at p)
     ==> partial_derivative k (\q. L(Fm q)) p = L(partial_derivative k Fm p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\q. (L:real^N->real^P)((Fm:real^M->real^N) q)) = L o Fm` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; DIFFERENTIABLE_LINEAR] THEN
  SUBGOAL_THEN `frechet_derivative (L:real^N->real^P) (at ((Fm:real^M->real^N) p)) = L`
   (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
  ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR]);;

let NS_PF_PP_TDIR_LINEAR = prove
 (`!v (L:real^N->real^P) (Fm:real^(3,2)finite_sum->real^N) p.
     linear L /\ Fm differentiable (at p)
     ==> ns_tdir v (\q. L(Fm q)) p = L(ns_tdir v Fm p)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_tdir; NS_PF_PP_PD_LINEAR] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_ADD th; MATCH_MP LINEAR_CMUL th]));;

let NS_PF_PP_LINEAR_CX = prove
 (`linear (\v:real^1. Cx(drop v))`,
  REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL]);;

(* G is constant along v_t on E+, so its v_t-derivative vanishes.          *)
let NS_PF_PP_G_TDIR = prove
 (`!(c:ns69ctx) (g:ns69geo) (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab
    (p:real^(3,2)finite_sum).
     (!lab p q. fstcart p = fstcart q ==> a lab p = a lab q) /\
     ns_slot_system c g /\ p IN ns_Edom c g lab /\
     (\q. lift(ns_pf_pp_G c g a lab q)) differentiable (at p)
     ==> ns_tdir ns_vt (\q. lift(ns_pf_pp_G c g a lab q)) p = vec 0`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_PULSE_TDIR_FRECHET] THEN
  MATCH_MP_TAC NS_PF_PP_DIRDERIV_ZERO THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs(SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))) < &2 * ns69g_r0 g`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
    REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_RPAIR o REWRITE_RULE[ns_orect; IN_ELIM_THM]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)`
               NS_PF_PP_TGE_POS) THEN
  ABBREV_TAC `Tq = ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))` THEN
  DISCH_TAC THEN
  EXISTS_TAC `(&2 * ns69g_r0 g - abs(SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum))))) / Tq` THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_SUB_LT] THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM PASTECART_CMUL; VECTOR_MUL_RZERO; GSYM NS_PF_CLASSES_TSHIFT_ADD] THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC NS_PF_PP_G_VT THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs(s * Tq) < &2 * ns69g_r0 g - abs(SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum))))`
  MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs Tq = Tq` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ];
    REAL_ARITH_TAC]);;

(* Complex vectors of the form Cx(r x_k).                                   *)
let NS_PF_PP_CDOT_CX = prove
 (`!(n:real^3) r (x:real^3). ns_cdot n (\k. Cx(r * x$k)) = Cx(r * (n dot x))`,
  REWRITE_TAC[ns_cdot; GSYM CX_MUL; VSUM_CX; SUM_3; DOT_3; CX_INJ] THEN REAL_ARITH_TAC);;

let NS_PF_PP_CMATV_CX = prove
 (`!(M:real^3^3) r (x:real^3) i.
     1 <= i /\ i <= 3 ==> ns_cmatv M (\k. Cx(r * x$k)) i = Cx(r * (M ** x)$i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ns_cmatv; GSYM CX_MUL; VSUM_CX; SUM_3; MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_3;
               DOT_3; CX_INJ] THEN REAL_ARITH_TAC);;

let NS_PF_PP_CDOT_ZERO = prove
 (`!(n:real^3). ns_cdot n (\k. Cx(&0)) = Cx(&0)`,
  REWRITE_TAC[ns_cdot; GSYM CX_MUL; VSUM_CX; REAL_MUL_RZERO; SUM_0]);;

let NS_PF_PP_CPROJ_ZERO = prove
 (`!(n:real^3) i. ns_cproj n (\k. Cx(&0)) i = Cx(&0)`,
  REWRITE_TAC[ns_cproj; NS_PF_PP_CDOT_ZERO; COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL]);;

let NS_PF_PP_CMATV_ZERO = prove
 (`!(M:real^3^3) i. ns_cmatv M (\k. Cx(&0)) i = Cx(&0)`,
  REWRITE_TAC[ns_cmatv; GSYM CX_MUL; VSUM_CX; REAL_MUL_RZERO; SUM_0]);;

print_string "NS_PF_PP_F4A_LOADED\n";;

let NS_PF_PP_CDOT_CMATV = prove
 (`!(n:real^3) (M:real^3^3) r (x:real^3).
     ns_cdot n (ns_cmatv M (\k. Cx(r * x$k))) = Cx(r * (n dot (M ** x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cdot; VSUM_3] THEN
  SIMP_TAC[NS_PF_PP_CMATV_CX; ARITH] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; CX_INJ; DOT_3] THEN REAL_ARITH_TAC);;

let NS_PF_PP_SIG_ONE = prove
 (`!c0 s. &0 < c0 /\ c0 / &2 <= s ==> ns_pf_pp_sig c0 s = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_pp_sig] THEN MATCH_MP_TAC SMOOTH_STEP_1 THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < c0 ==> &0 < c0 / &4`] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PP_TDIR_MUL = prove
 (`!v (A:real^(3,2)finite_sum->real^1) (B:real^(3,2)finite_sum->real^N) p.
     A differentiable (at p) /\ B differentiable (at p)
     ==> ns_tdir v (\q. drop(A q) % B q) p =
         drop(A p) % ns_tdir v B p + drop(ns_tdir v A p) % B p`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_tdir; PARTIAL_DERIVATIVE_MUL] THEN
  REWRITE_TAC[DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC);;

(* The v_t-derivative of the uncut amplitude: G times that of th_i.         *)
let NS_PF_PP_T_TDIR = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) beta lab (p:real^(3,2)finite_sum) i.
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a /\
     ns_wcls c g (ns_lenv c g us) beta (\lab. ns_pf_pp_camp c g th a lab 1) /\
     lab IN ns_labels c g /\ p IN ns_Edom c g lab
     ==> ns_tdir ns_vt (ns_pf_pp_t c g th a lab i) p =
         Cx(ns_pf_pp_G c g a lab p * ns_tdir ns_vt (th lab) p$i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_PP_G_SMOOTH) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS) THEN
  SUBGOAL_THEN `open(ns_Edom c g lab)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab)
                  ((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\q. lift(ns_pf_pp_G c g a lab q)) differentiable (at p) /\
                (\q. lift((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q$i))
                  differentiable (at p) /\
                (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab differentiable (at p)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_Edom c g lab` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_tdir ns_vt (ns_pf_pp_t c g th a lab i) p =
                ns_tdir ns_vt (\q. drop(lift(ns_pf_pp_G c g a lab q)) %
                                   (\v:real^1. Cx(drop v)) (lift(th lab q$i))) p`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_tdir] THEN BINOP_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `ns_Edom c g lab` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[ns_pf_pp_t; LIFT_DROP; COMPLEX_CMUL; CX_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_vt`; `\q:real^(3,2)finite_sum. lift(ns_pf_pp_G c g a lab q)`;
                 `\q:real^(3,2)finite_sum. (\v:real^1. Cx(drop v))
                      (lift((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q$i))`;
                 `p:real^(3,2)finite_sum`] NS_PF_PP_TDIR_MUL) THEN
  MP_TAC(ISPECL [`ns_vt`; `\v:real^1. Cx(drop v)`;
                 `\q:real^(3,2)finite_sum. lift((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q$i)`;
                 `p:real^(3,2)finite_sum`] NS_PF_PP_TDIR_LINEAR) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_PP_G_TDIR) THEN
  ASM_REWRITE_TAC[NS_PF_PP_LINEAR_CX] THEN DISCH_TAC THEN DISCH_TAC THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\q:real^(3,2)finite_sum. Cx(drop(lift(th lab q$i)))) =
                  (\v:real^1. Cx(drop v)) o
                  (\q. lift((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q$i))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; NS_PF_PP_LINEAR_CX];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MATCH_MP NS_PF_PULSE_TDIR_COMPONENT
    (ASSUME `(th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab differentiable at p`)] THEN
  REWRITE_TAC[LIFT_DROP; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID; COMPLEX_CMUL; CX_MUL;
              COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]);;

(* The pulse equation at m = 1 with zero source.                            *)
let NS_PF_PP_PULSE = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) beta.
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a /\
     ns_wcls c g (ns_lenv c g us) beta (\lab. ns_pf_pp_camp c g th a lab 1)
     ==> !lab p. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                 &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
                 ==> ns_pulse_eq c g us lab (&1) (ns_pf_pp_t c g th a lab)
                                 (ns_pf_pp_pr c g us th a c0 lab) (\i q. Cx(&0)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS) THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_CLASSES_ECL_EDOM; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. ns_tdir ns_vt (ns_pf_pp_t c g th a lab i) p =
                    Cx(ns_pf_pp_G c g a lab p *
                       ns_tdir ns_vt ((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab) p$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_PP_T_TDIR THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `c0:real`; `Cs:real`; `cs:real`;
                          `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                          `C:real`; `c1:real`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. ns_pf_pp_t c g th a lab k p =
                    Cx(ns_pf_pp_G c g a lab p *
                       (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p$k)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[ns_pf_pp_t]; ALL_TAC] THEN
  REWRITE_TAC[ns_pulse_eq] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[ns_pf_pp_pr; ns_pf_pp_rho; NS_PF_PP_CDOT_CX; NS_PF_PP_CDOT_CMATV;
                  NS_PF_PP_CPROJ_ZERO; NS_PF_PP_CDOT_ZERO; int_of_num_th; REAL_POW_ONE;
                  REAL_MUL_LID; REAL_MUL_RID; COMPLEX_ADD_RID; COMPLEX_SUB_RZERO] THEN
  SIMP_TAC[NS_PF_PP_CMATV_CX] THEN
  ASM_CASES_TAC `fstcart (p:real^(3,2)finite_sum) IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `ns_pf_pp_G c g a lab p = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_PP_G_OFFBOX THEN ASM_MESON_TAC[ns_geo_base]; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_CMUL; COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL; CX_MUL;
                COMPLEX_MUL_LZERO; complex_div] THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]] THEN
  UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
  DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `c0 <= ns_lnorm c g us lab p dot ns_lnorm c g us lab p` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN REWRITE_TAC[ns_pf_cov_nctx] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c0` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN SIMP_TAC[ns_pf_cov_nctx]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_pp_sig c0 (ns_lnorm c g us lab p dot ns_lnorm c g us lab p) = &1`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_PP_SIG_ONE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_LID] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\v:real^3. v$i` o
      check (fun th -> can (term_match [] `(x:real) % ns_tdir ns_vt (f:real^(3,2)finite_sum->real^3) p = y`) (concl th))) THEN
    REWRITE_TAC[VECTOR_MUL_COMPONENT; VECTOR_SUB_COMPONENT] THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_CMUL; GSYM CX_MUL; GSYM CX_SUB; CX_INJ] THEN
    UNDISCH_TAC `ns_cfac (ns69_h c) (ns_lband lab) * ns_tdir ns_vt (th lab) p$i =
                 (ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
                          (ns_lnorm c g us lab p) (ns_lnormd c g us lab p) ** th lab p)$i -
                 ns_ldamp c g us lab p * th lab p$i` THEN
    CONV_TAC REAL_RING;
    REWRITE_TAC[GSYM CX_SUB; GSYM CX_DIV; GSYM CX_MUL] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CX_INJ; real_div] THEN CONV_TAC REAL_RING]);;

print_string "NS_PF_PP_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: generic tools for the class bounds.  NS_PF_PP_WB_EQ,         *)
(* WB_LINEAR and WB_MATVEC1 are renamed copies of NS_PF_PULSE_WB_EQ /        *)
(* WB_LINEAR / WB_MATVEC1 of ns_pf_pulse.ml.  The doubled-box closed label   *)
(* domain dset (same body as ns_pf_pulse_dset of ns_pf_pulse.ml) and its     *)
(* facts; the translation rule for iterated partials.                        *)
(* ========================================================================= *)

let NS_PF_PP_ITERATED_TRANSLATE = prove
 (`!l (f:real^M->real^N) w x.
     iterated_partial l (\q. f(q + w)) x = iterated_partial l f (x + w)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `iterated_partial t (\q. (f:real^M->real^N)(q + w)) = (\x. iterated_partial t f (x + w))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_CLASSES_TRANSLATE_PARTIAL]);;

let NS_PF_PP_JETS_VANISH_AT = prove
 (`!(V:real^M->bool) (f:real^M->real^N) x l.
     open V /\ x IN V /\ (!q. q IN V ==> f q = vec 0)
     ==> iterated_partial l f x = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `V:real^M->bool`; `f:real^M->real^N`; `\q:real^M. vec 0:real^N`;
                 `x:real^M`] NS_JET_ITERATED_PARTIAL_LOCAL_AT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

(* Copied from NS_PF_PULSE_WB_EQ (ns_pf_pulse.ml), renamed.                 *)
let NS_PF_PP_WB_EQ = prove
 (`!(s:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N).
     ns_wbound s E S lg w alpha f
     ==> !w' alpha' f'.
           (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x /\ w j x <= w' j x) /\
           (!j. &0 < E j) /\ alpha = alpha' /\ (!j x. f' j x = f j x)
           ==> ns_wbound s E S lg w' alpha' f'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f':A->real^M->real^N) = f` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_WEIGHT THEN EXISTS_TAC `w:A->real^M->real` THEN
  ASM_SIMP_TAC[]);;

(* Copied from NS_PF_PULSE_WB_LINEAR (ns_pf_pulse.ml), renamed.             *)
let NS_PF_PP_WB_LINEAR = prove
 (`!(s:A->real^M->bool) U E S lg w alpha (f:A->real^M->real^N) (L:real^N->real^P).
    (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j)) /\ linear L /\
    ns_wbound s E S lg w alpha f
    ==> ns_wbound s E S lg w alpha (\j x. L(f j x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC o MATCH_MP LINEAR_BOUNDED_POS) THEN
  UNDISCH_TAC `ns_wbound s E S lg w alpha (f:A->real^M->real^N)` THEN
  REWRITE_TAC[ns_wbound] THEN DISCH_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "fb"))) THEN
  MAP_EVERY EXISTS_TAC [`B * C:real`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:real^M) IN (U:A->real^M->bool) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `(U:A->real^M->bool) j`; `(f:A->real^M->real^N) j`;
                 `L:real^N->real^P`; `x:real^M`] NS_FL_ITERATED_PARTIAL_LINEAR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC REAL_LE_TRANS `B * norm(iterated_partial l ((f:A->real^M->real^N) j) x)` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* Copied from NS_PF_PULSE_WB_MATVEC1 (ns_pf_pulse.ml), renamed.            *)
let NS_PF_PP_WB_MATVEC1 = prove
 (`!(s:A->real^M->bool) U E S lg w alpha (Am:A->real^M->real^N^P) (z:A->real^M->real^N).
     (!j. open (U j) /\ s j SUBSET U j /\ (!i k. smooth_map_on (U j) (\x. lift(Am j x$i$k))) /\
          smooth_map_on (U j) (z j)) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
     (!m. ?C b. !l j x i k. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m /\ x IN s j
                            ==> norm(iterated_partial l (\x. lift(Am j x$i$k)) x) <=
                                C * (S j * lg j x) pow b) /\
     ns_wbound s E S lg w alpha z
     ==> ns_wbound s E S lg w alpha (\j x. Am j x ** z j x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_WB_OF_UNIFORM THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w:A->real^M->real`; `alpha:real`; `z:A->real^M->real^N`] NS_PF_CLASSES_WB_UNIFORM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cz:real` (X_CHOOSE_THEN `bz:num` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> t = `Am:A->real^M->real^N^P`)) (concl th) &&
    not(can (find_term (fun t -> try fst(dest_const t) = "smooth_map_on" with Failure _ -> false)) (concl th)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `Ca:real` (X_CHOOSE_THEN `ba:num` (LABEL_TAC "ab"))) THEN
  MAP_EVERY EXISTS_TAC
   [`&(dimindex(:N)) * &2 pow m * &1 * Cz * &(dimindex(:P)) * abs Ca`; `bz + ba:num`] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `j:A`; `x:real^M`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= S (j:A) * lg j (x:real^M) /\ &0 <= w j x` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:real^M) IN (U:A->real^M->bool) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `t = S (j:A) * lg j (x:real^M)` THEN
  SUBGOAL_THEN `&0 <= (E:A->real) j rpow alpha` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `(U:A->real^M->bool) j`; `x:real^M`; `(Am:A->real^M->real^N^P) j`;
                 `(z:A->real^M->real^N) j`; `abs Ca * t pow ba`;
                 `Cz * (E:A->real) j rpow alpha * t pow bz * (w:A->real^M->real) j x`]
         NS_PF_PULSE_MATVEC_JET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_POW_LE THEN
      ASM_REAL_ARITH_TAC;
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS `Ca * t pow ba` THEN CONJ_TAC THENL
       [EXPAND_TAC "t" THEN USE_THEN "ab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ARITH `x <= abs x`] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
      REPEAT STRIP_TAC THEN EXPAND_TAC "t" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC);;

(* The closed doubled-box label domain (the body of ns_pf_pulse_dset).       *)
let ns_pf_pp_dset = new_definition
 `ns_pf_pp_dset (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) =
    {p:real^(3,2)finite_sum |
       lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
       fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
       &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}`;;

let NS_PF_PP_DSET_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab p.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ p IN ns_pf_pp_dset c g lab
     ==> lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_Edom c g lab /\
         p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
         &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab /\
         &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\ &1 <= ns_shelld c p /\
         &0 < ns_shellw c p /\ ns_shellw c p <= &1 /\
         &0 < ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) /\
         &0 <= sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) /\
         &0 < ns_beps (ns69_h c) (ns_lband lab) /\ &1 <= ns_bS (ns_lband lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pp_dset; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_BEPS] THEN
  SUBGOAL_THEN `4 <= ns_lband lab` MP_TAC THENL
   [UNDISCH_TAC `lab IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN
    UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_bS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &(ns_lband lab)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]);;

let NS_PF_PP_DSET_SUBSET = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g
     ==> ns_pf_pp_dset c g lab SUBSET ns_Edom c g lab`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `&1`; `lab:num#(int#int#int)#bool`;
                 `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
  ASM_SIMP_TAC[]);;

print_string "NS_PF_PP_F5_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Jets of the slow coefficient matrix K on dset: copied, renamed, from      *)
(* ns_pf_pulse.ml (NS_PF_PULSE_LIST_SNOC_CASES ... KMAT_JETS); the           *)
(* hypotheses of KMAT_JETS are the strong frame, fixed data, base geometry   *)
(* and slots instead of ns_pf_pulse_gctx.                                    *)
(* ------------------------------------------------------------------------- *)

let NS_PF_PP_LIST_SNOC_CASES = prove
 (`!l:num list. ~(l = []) ==> ?l' i. l = APPEND l' [i]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  ASM_CASES_TAC `t:num list = []` THENL
   [MAP_EVERY EXISTS_TAC [`[]:num list`; `h:num`] THEN ASM_REWRITE_TAC[APPEND];
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l':num list` (X_CHOOSE_THEN `i:num` SUBST1_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`CONS (h:num) l'`; `i:num`] THEN REWRITE_TAC[APPEND]]);;

let NS_PF_PP_COORD1_JETS = prove
 (`!l (x:real^3). norm(iterated_partial l (\y:real^3. lift(y$1)) x) <= abs(x$1) + &1`,
  GEN_TAC THEN GEN_TAC THEN ASM_CASES_TAC `l:num list = []` THENL
   [ASM_REWRITE_TAC[iterated_partial; NORM_LIFT] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `l':num list` (X_CHOOSE_THEN `i:num` SUBST1_TAC) o
    MATCH_MP NS_PF_PP_LIST_SNOC_CASES) THEN
  SIMP_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_LINEAR; LINEAR_LIFT_COMPONENT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NORM_0; NORM_LIFT] THENL
   [MP_TAC(ISPECL [`i:num`; `1`] (INST_TYPE [`:3`,`:N`] BASIS_COMPONENT)) THEN
    REWRITE_TAC[DIMINDEX_3; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPEC `1 = i` (MESON[REAL_ABS_NUM; REAL_LE_REFL; REAL_POS]
      `!b. abs(if b then &1 else &0) <= &1`)) THEN
    MP_TAC(SPEC `(x:real^3)$1` REAL_ABS_POS) THEN REAL_ARITH_TAC;
    MP_TAC(SPEC `(x:real^3)$1` REAL_ABS_POS) THEN REAL_ARITH_TAC]);;

let NS_PF_PP_KX_SUM = prove
 (`!m (s:real^3->bool) (F0:real^3->real) x C0 R l.
     open s /\ x IN s /\ smooth_map_on s (lift o F0) /\ &0 <= C0 /\ abs(x$1) <= R /\ &0 <= R /\
     (!l. ALL (\k. 1 <= k /\ k <= 3) l /\ LENGTH l <= m
          ==> norm(iterated_partial l (partial_derivative 1 (lift o F0)) x) <= C0 /\
              norm(iterated_partial l (lift o F0) x) <= C0) /\
     ALL (\k. 1 <= k /\ k <= 3) l /\ LENGTH l <= m
     ==> norm(iterated_partial l (\y. lift(&2 * F0 y + y$1 * ns_d1 1 F0 y)) x) <=
         (&2 + &2 pow m * (R + &1)) * C0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\y:real^3. lift(&2 * F0 y + y$1 * ns_d1 1 F0 y)) =
    (\y. &2 % (lift o F0) y + drop(lift(y$1)) % partial_derivative 1 (lift o F0) y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_d1; LIFT_ADD; LIFT_CMUL; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (partial_derivative 1 (lift o (F0:real^3->real))) /\
                smooth_map_on s (\y:real^3. lift(y$1))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
    MP_TAC(ISPECL [`s:real^3->bool`; `\y:real^3. y`; `1`] SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^3->bool`; `\y:real^3. &2 % (lift o (F0:real^3->real)) y`;
                 `\y:real^3. drop(lift(y$1)) % partial_derivative 1 (lift o (F0:real^3->real)) y`;
                 `x:real^3`] NS_FL_ITERATED_PARTIAL_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[ETA_AX]];
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^3->bool`; `&2`; `lift o (F0:real^3->real)`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[ETA_AX] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`m:num`; `\(u:real^1) (v:real^1). drop u % v`; `&1`; `s:real^3->bool`; `x:real^3`]
         NS_PF_CLASSES_LEIBNIZ_AT) THEN
  REWRITE_TAC[BILINEAR_DROP_MUL; REAL_POS; NORM_MUL; GSYM NORM_1; REAL_MUL_LID; REAL_LE_REFL; DIMINDEX_3] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`\y:real^3. lift(y$1)`; `partial_derivative 1 (lift o (F0:real^3->real))`;
                             `R + &1`; `C0:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `abs((x:real^3)$1) + &1` THEN
      REWRITE_TAC[NS_PF_PP_COORD1_JETS] THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `l':num list` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `C0:real`)) (concl th))) THEN ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `C0:real`)) (concl th) && not(can (find_term ((=) `R:real`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&2 * C0 + &2 pow m * (R + &1) * C0` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH `norm(a:real^1) <= A /\ norm(b:real^1) <= B
                             ==> norm(&2 % a + b) <= &2 * A + B`) THEN ASM_REWRITE_TAC[];
    REAL_ARITH_TAC]);;

let NS_PF_PP_KX_JETS = prove
 (`!m (s:real^3->bool) (F0:real^3->real) G0 x C0 R.
     open s /\ x IN s /\ smooth_map_on s (lift o F0) /\ smooth_map_on s (lift o G0) /\
     &0 <= C0 /\ abs(x$1) <= R /\
     (!l. ALL (\k. 1 <= k /\ k <= 3) l /\ LENGTH l <= m + 1
          ==> norm(iterated_partial l (lift o F0) x) <= C0 /\
              norm(iterated_partial l (lift o G0) x) <= C0)
     ==> !l i j. ALL (\k. 1 <= k /\ k <= 3) l /\ LENGTH l <= m
                 ==> norm(iterated_partial l (\y. lift(ns_Kmat F0 G0 y$i$j)) x) <=
                     (&2 + &2 pow m * (R + &1)) * C0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= R` ASSUME_TAC THENL
   [MP_TAC(SPEC `(x:real^3)$1` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 pow m * (R + &1) * C0 /\ &0 <= &2 + &2 pow m * (R + &1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &2 + x`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. ALL (\k. 1 <= k /\ k <= 3) l /\ LENGTH l <= m
        ==> norm(iterated_partial l (partial_derivative 1 (lift o (F0:real^3->real))) x) <= C0 /\
            norm(iterated_partial l (partial_derivative 1 (lift o (G0:real^3->real))) x) <= C0 /\
            norm(iterated_partial l (lift o F0) x) <= C0`
  (LABEL_TAC "d1") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!f:real^3->real^1. iterated_partial l (partial_derivative 1 f) =
                                     iterated_partial (APPEND l [1]) f` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[ITERATED_PARTIAL_APPEND; iterated_partial]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `APPEND l [1]` th) THEN MP_TAC(SPEC `l:num list` th)) THEN
    ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN
  MP_TAC(ISPECL [`\f:real^3->real^1. ALL (\k. 1 <= k /\ k <= 3) l /\ LENGTH l <= m
                     ==> norm(iterated_partial l f x) <= (&2 + &2 pow m * (R + &1)) * C0`;
                 `\y:real^3. ns_Kmat F0 G0 y`] NS_PF_PULSE_ENTRIES_ALL_P) THEN
  REWRITE_TAC[DIMINDEX_3] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN BETA_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2 \/ i = 3) /\ (j = 1 \/ j = 2 \/ j = 3)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)
                             (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[ns_Kmat; VECTOR_3; LIFT_NUM; NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN
  FIRST
   [COND_CASES_TAC THEN REWRITE_TAC[NORM_0] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC THEN NO_TAC;
    SUBGOAL_THEN `(\y:real^3. lift(--(&2 * F0 y))) = (\y. --(&2) % (lift o F0) y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_NEG; LIFT_CMUL] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:num list`; `s:real^3->bool`; `--(&2)`; `lift o (F0:real^3->real)`]
           NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_MUL; REAL_ABS_NEG; REAL_ABS_NUM] THEN
    REMOVE_THEN "d1" (MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REAL_ARITH_TAC THEN NO_TAC;
    MATCH_MP_TAC NS_PF_PP_KX_SUM THEN EXISTS_TAC `s:real^3->bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REMOVE_THEN "d1" (MP_TAC o SPEC `l':num list`) THEN ASM_SIMP_TAC[] THEN NO_TAC;
    REWRITE_TAC[ns_d1; LIFT_DROP; ETA_AX] THEN
    REMOVE_THEN "d1" (MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `C0:real` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_PP_ABS_LE_SQ = prove
 (`!x. abs x <= &1 + x pow 2`,
  GEN_TAC THEN MP_TAC(SPEC `x:real` REAL_LE_SQUARE) THEN
  ASM_CASES_TAC `abs x <= &1` THENL
   [REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `abs x * &1 <= abs x * abs x` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_ABS_MUL; REAL_POW_2] THEN REAL_ARITH_TAC]]);;

let NS_PF_PP_KMAT_SMOOTH_X = prove
 (`!h (F0:real^3->real) (G0:real^3->real).
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on (ns_cdom h) (lift o F0) /\ smooth_map_on (ns_cdom h) (lift o G0)
     ==> !i j. smooth_map_on (ns_cdom h) (\x:real^3. lift(ns_Kmat F0 G0 x$i$j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_cdom h)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_cdom h) (\x:real^3. lift(F0 x)) /\
                smooth_map_on (ns_cdom h) (\x:real^3. lift(G0 x))` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `smooth_map_on (ns_cdom h) (lift o (F0:real^3->real))` THEN
    UNDISCH_TAC `smooth_map_on (ns_cdom h) (lift o (G0:real^3->real))` THEN
    REWRITE_TAC[o_DEF] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_SMOOTH_ENTRIES_ALL THEN REWRITE_TAC[DIMINDEX_3] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2 \/ i = 3) /\ (j = 1 \/ j = 2 \/ j = 3)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)
                             (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[ns_Kmat; VECTOR_3; LIFT_NUM; SMOOTH_MAP_ON_CONST; ns_d1; LIFT_DROP;
              LIFT_NEG; LIFT_ADD; LIFT_CMUL; ETA_AX] THEN
  FIRST
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN NO_TAC;
    MATCH_MP_TAC SMOOTH_MAP_ON_NEG_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CMUL_OPEN] THEN NO_TAC;
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CMUL_OPEN] THEN
    SUBGOAL_THEN
     `(\x:real^3. x$1 % partial_derivative 1 (lift o F0) x) =
      (\x. drop(lift(x$1)) % partial_derivative 1 (lift o F0) x)`
    SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    MP_TAC(ISPECL [`ns_cdom h`; `\x:real^3. x`; `1`] SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; ETA_AX] THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]]);;

let NS_PF_PP_FSTCART_ENTRY = prove
 (`!i k. abs((fstcart(basis i:real^(3,2)finite_sum):real^3)$k) <= &1`,
  REPEAT GEN_TAC THEN
  TRANS_TAC REAL_LE_TRANS `onorm(fstcart:real^(3,2)finite_sum->real^3)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_LINEAR_ENTRY THEN REWRITE_TAC[LINEAR_FSTCART];
    MP_TAC(ISPEC `fstcart:real^(3,2)finite_sum->real^3` ONORM) THEN REWRITE_TAC[LINEAR_FSTCART] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN REWRITE_TAC[REAL_MUL_LID; NORM_FSTCART]]);;


let NS_PF_PP_KMAT_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2).
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g
     ==> !m. ?CK b. !l lab p i j.
               ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ LENGTH l <= m /\
               p IN ns_pf_pp_dset c g lab
               ==> norm(iterated_partial l
                          (\q. lift(ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab))
                                            (fstcart q)$i$j)) p) <=
                   CK * (ns_bS (ns_lband lab) * ns_shelld c p) pow b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL
   [`\l (ix:num#(int#int#int)#bool) (x:real^3) (v:real).
       max (norm(iterated_partial l (lift o ns_bF c (ns_lband ix)) x))
           (norm(iterated_partial l (lift o ns_bG c (ns_lband ix)) x))`;
    `\(ix:num#(int#int#int)#bool) (x:real^3). &1`;
    `\(ix:num#(int#int#int)#bool) (x:real^3) (v:real). &1`;
    `\(ix:num#(int#int#int)#bool) (x:real^3) (v:real).
       ix IN ns_labels c g /\ x IN ns_cdom (ns69_h c) /\
       x IN ns_sbox (&2) (ns_lband ix) (ns_lbox ix)`;
    `3`] NS_PF_PULSE_UNIF) THEN
  REWRITE_TAC[REAL_LE_REFL; REAL_POS; REAL_POW_ONE; REAL_MUL_RID] THEN ANTS_TAC THENL
   [X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    UNDISCH_TAC `ns_pf_pulse_strong c g us C c1 Bf Bl E` THEN
    REWRITE_TAC[ns_pf_pulse_strong] THEN
    DISCH_THEN(MP_TAC o SPEC `l:num list` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Cc:real` (LABEL_TAC "kb")) THEN
    EXISTS_TAC `Cc:real` THEN
    REPEAT STRIP_TAC THEN
    REMOVE_THEN "kb" (MP_TAC o SPECL [`ix:num#(int#int#int)#bool`; `x:real^3`]) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m + 1`) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fg"))) THEN
  ABBREV_TAC `R = &1 + &8 * ns69_Xb c` THEN
  MAP_EVERY EXISTS_TAC [`(&3 * &1) pow m * (&2 + &2 pow m * (R + &1)) * C0`; `0`] THEN
  REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`;
                       `i:num`; `j:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
         NS_PF_PP_DSET_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THEN
    REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(fstcart(p:real^(3,2)finite_sum)$1) <= R` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THEN
    REWRITE_TAC[ns_cshell; ns_shell; ns_cdom; IN_ELIM_THM; ns_Xc] THEN STRIP_TAC THEN
    ABBREV_TAC `q0 = ns_qs (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` THEN
    ABBREV_TAC `x1 = fstcart(p:real^(3,2)finite_sum)$1` THEN
    SUBGOAL_THEN `x1 pow 2 <= &8 * ns69_Xb c` MP_TAC THENL
     [SUBGOAL_THEN `x1 pow 2 = (x1 pow 2 / (&2 * q0)) * (&2 * q0)` SUBST1_TAC THENL
       [UNDISCH_TAC `inv(&4) < q0` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= x1 pow 2 / (&2 * q0)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `ns69_Xb c * (&2 * &4)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MP_TAC(SPEC `x1:real` NS_PF_PP_ABS_LE_SQ) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `ns_cdom (ns69_h c)`; `ns_bF c (ns_lband lab)`; `ns_bG c (ns_lband lab)`;
                 `fstcart(p:real^(3,2)finite_sum)`; `C0:real`; `R:real`] NS_PF_PP_KX_JETS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "fg" (MP_TAC o SPECL [`l':num list`; `lab:num#(int#int#int)#bool`;
                                      `fstcart(p:real^(3,2)finite_sum)`]) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(INST_TYPE [`:1`,`:P`]
    (ISPECL [`m:num`; `ns_Edom c g lab`; `ns_cdom (ns69_h c)`;
             `fstcart:real^(3,2)finite_sum->real^3`; `fstcart:real^(3,2)finite_sum->real^3`;
             `p:real^(3,2)finite_sum`; `fstcart(p:real^(3,2)finite_sum)`; `&1`] NS_PF_PULSE_JET_AFFINE_AT)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM; NS_PF_CLASSES_OPEN_EDOM; LINEAR_FSTCART; REAL_POS;
                 NS_PF_PP_FSTCART_ENTRY] THEN
    REWRITE_TAC[FSTCART_SUB] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `(y:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
    REWRITE_TAC[ns_Edom; ns_ldom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`\x:real^3. lift(ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) x$i$j)`;
                             `(&2 + &2 pow m * (R + &1)) * C0`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns69_h c`; `ns_bF c (ns_lband lab)`; `ns_bG c (ns_lband lab)`]
             NS_PF_PP_KMAT_SMOOTH_X) THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN `&0 <= R` ASSUME_TAC THENL
       [MP_TAC(SPEC `fstcart(p:real^(3,2)finite_sum)$1` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &2 + x`) THEN MATCH_MP_TAC REAL_LE_MUL THEN
      SIMP_TAC[REAL_POW_LE; REAL_POS] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[DIMINDEX_3] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `C0:real`)) (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[o_DEF; DIMINDEX_3; REAL_MUL_RID] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 <= R` ASSUME_TAC THENL
     [MP_TAC(SPEC `fstcart(p:real^(3,2)finite_sum)$1` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &2 + x`) THEN MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[REAL_POW_LE; REAL_POS] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The factors of t and pr as classes on dset (S^b bounds absorbed into      *)
(* (S shelld)^b, eps^0 = 1), over the open domains udom.                     *)
(* ------------------------------------------------------------------------- *)

let ns_pf_pp_udom = new_definition
 `ns_pf_pp_udom (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) =
    if lab IN ns_labels c g then ns_Edom c g lab else {}`;;

let NS_PF_PP_UDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g
     ==> open(ns_pf_pp_udom c g lab) /\ ns_pf_pp_dset c g lab SUBSET ns_pf_pp_udom c g lab /\
         ns_pf_pp_udom c g lab SUBSET ns_Edom c g lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_pp_udom] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; OPEN_EMPTY; NS_PF_PP_DSET_SUBSET; SUBSET_REFL; EMPTY_SUBSET] THEN
  REWRITE_TAC[SUBSET; NOT_IN_EMPTY; ns_pf_pp_dset; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]);;

let NS_PF_PP_UDOM_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (f:real^(3,2)finite_sum->real^N).
     (lab IN ns_labels c g ==> smooth_map_on (ns_Edom c g lab) f)
     ==> smooth_map_on (ns_pf_pp_udom c g lab) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pp_udom] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_SMOOTH_EMPTY]);;

let NS_PF_PP_JET_ARITH = prove
 (`!Cc X Y L N. N <= Cc * X * L /\ &0 <= X /\ X <= Y /\ &0 <= L ==> N <= abs Cc * &1 * Y * L`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `Cc * X * L` THEN ASM_REWRITE_TAC[REAL_MUL_LID] THEN
  TRANS_TAC REAL_LE_TRANS `abs Cc * X * L` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_LE];
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]);;

let NS_PF_PP_JET_ARITH1 = prove
 (`!Cc X Y N. N <= Cc * X /\ &0 <= X /\ X <= Y ==> N <= abs Cc * &1 * Y * &1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PP_JET_ARITH THEN EXISTS_TAC `X:real` THEN
  ASM_REWRITE_TAC[REAL_MUL_RID; REAL_POS]);;

let NS_PF_PP_S_LE = prove
 (`!S d b. &1 <= S /\ &1 <= d ==> &0 <= S pow b /\ S pow b <= (S * d) pow b`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC]);;

(* The homogeneous pulse th: weight lenv(v), exponent 0.                     *)
let NS_PF_PP_TH_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ ns_pf_cov_hpulse c g us C c1 th
     ==> ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
                   (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
                   (\lab p. ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (&0) th`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_wbound; NS_PF_CLASSES_DIM5] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cj:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "jb"))) THEN
  MAP_EVERY EXISTS_TAC [`abs Cj`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[RPOW_0] THEN MATCH_MP_TAC NS_PF_PP_JET_ARITH THEN
  EXISTS_TAC `ns_bS (ns_lband lab) pow b` THEN REPEAT CONJ_TAC THENL
   [USE_THEN "jb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[NS_PF_PP_S_LE];
    ASM_MESON_TAC[NS_PF_PP_S_LE];
    ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* The phase normal and its v-derivative: weight 1, exponent 0.              *)
let NS_PF_PP_LNORM_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2).
     ns_pf_pulse_strong c g us Cs cs Bf Bl E /\ ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g
     ==> ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
                   (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. &1) (&0)
                   (ns_lnorm c g us) /\
         ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
                   (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. &1) (&0)
                   (ns_lnormd c g us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_wbound; NS_PF_CLASSES_DIM5] THEN
  CONJ_TAC THEN (X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_pf_pulse_strong c g us Cs cs Bf Bl E` THEN REWRITE_TAC[ns_pf_pulse_strong] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cj:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "jb"))) THEN
  MAP_EVERY EXISTS_TAC [`abs Cj`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[RPOW_0] THEN MATCH_MP_TAC NS_PF_PP_JET_ARITH1 THEN
  EXISTS_TAC `ns_bS (ns_lband lab) pow b` THEN REPEAT CONJ_TAC THENL
   [REMOVE_THEN "jb" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`; `1`; `1`]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ASM_MESON_TAC[NS_PF_PP_S_LE];
    ASM_MESON_TAC[NS_PF_PP_S_LE]]));;

(* Smoothness of the entries of K on E+ (base fields smooth on cdom).       *)
let NS_PF_PP_KMAT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab.
     ns_pf_pulse_strong c g us Cs cs Bf Bl E /\ ns69_fixed c /\ lab IN ns_labels c g
     ==> !i j. smooth_map_on (ns_Edom c g lab)
                 (\q. lift(ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q)$i$j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cs:real`; `cs:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_bF c (ns_lband lab)`; `ns_bG c (ns_lband lab)`]
                NS_PF_PP_KMAT_SMOOTH_X) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`]) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\q:real^(3,2)finite_sum. lift(ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q)$i$j)) =
    (\x:real^3. lift(ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) x$i$j)) o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_cdom (ns69_h c)` THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; NS_PF_CLASSES_OPEN_CDOM; REAL_ARITH `h < &1 / &100 ==> h < &1 / &2`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_Edom; ns_ldom; IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; LINEAR_FSTCART]]);;

(* Side conditions of the class closure rules on dset.                      *)
let NS_PF_PP_DSET_SIDE = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g
     ==> (!lab. &0 < ns_beps (ns69_h c) (ns_lband lab)) /\
         (!lab p. p IN ns_pf_pp_dset c g lab
                  ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\
                      &0 <= ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) /\
                      &0 <= sqrt(ns_shellw c p) /\
                      &0 <= sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) /\
                      &0 <= &1 /\ &0 < &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_BEPS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; SQRT_POS_LE; REAL_POS; REAL_LT_01]);;

(* 1 / |n|^2: weight 1, exponent 0, smooth on the set where |n|^2 > c0/2.  *)
let NS_PF_PP_NINV_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2).
     ns_pf_cov_nctx c g us c0 /\ ns_pf_pulse_strong c g us Cs cs Bf Bl E /\
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g
     ==> ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
                   (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. &1) (&0)
                   (\lab p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cs:real`; `cs:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] NS_PF_PP_LNORM_WB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PP_DSET_SIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < c0` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN SIMP_TAC[ns_pf_cov_nctx]; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c g ==> smooth_map_on (ns_Edom c g lab) (ns_lnorm c g us lab)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN SIMP_TAC[ns_pf_cov_nctx]; ALL_TAC] THEN
  SUBGOAL_THEN `!lab (p:real^(3,2)finite_sum). p IN ns_pf_pp_dset c g lab
                  ==> c0 <= ns_lnorm c g us lab p dot ns_lnorm c g us lab p`
  (LABEL_TAC "low") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pp_dset; IN_ELIM_THM] THEN STRIP_TAC THEN
    UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN REWRITE_TAC[ns_pf_cov_nctx] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Un = \lab:num#(int#int#int)#bool.
                     {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
                                               c0 / &2 < ns_lnorm c g us lab p dot ns_lnorm c g us lab p}` THEN
  SUBGOAL_THEN `!lab. open((Un:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "Un" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_COV_UN_OPEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab. ns_pf_pp_dset c g lab SUBSET
                      (Un:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "Un" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                   `y:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "low" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `y:real^(3,2)finite_sum`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab y. y IN (Un:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
                        ==> c0 / &2 < ns_lnorm c g us lab y dot ns_lnorm c g us lab y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "Un" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. smooth_map_on ((Un:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab)
                        (ns_lnorm c g us lab)` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "Un" THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `lab IN ns_labels c g` THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN
    ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab. smooth_map_on ((Un:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab)
                        (\p. lift(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
              (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. &1) (&0)
              (\lab p. lift(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pp_dset c g`; `Un:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `&0`; `&0`;
                   `\(u:real^3) (v:real^3). lift(u dot v)`; `ns_lnorm c g us`; `ns_lnorm c g us`]
                  NS_PF_CLASSES_WB_BILINEAR) THEN
    ASM_SIMP_TAC[BILINEAR_DOT; REAL_POS] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PP_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_ADD_LID; REAL_LE_REFL; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_pp_dset c g`; `Un:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`;
                 `\lab p. lift(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)`; `c0:real`; `0`]
                NS_PF_COV_WB_INV) THEN
  ASM_SIMP_TAC[LIFT_DROP; real_pow; REAL_MUL_LID; REAL_MUL_RID] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`j:num#(int#int#int)#bool`; `y:real^(3,2)finite_sum`] o
        check (fun th -> can (find_term (fun t -> t = `c0 / &2`)) (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN REMOVE_THEN "low" (MP_TAC o SPECL [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PP_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_INV_1; REAL_LE_REFL; REAL_POS]]);;

print_string "NS_PF_PP_F6_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: the class of the slow factor G on dset.  At a point p the   *)
(* jets of G equal those of Re W_1 / th_1 at the mid point of p (same slow  *)
(* point and xi, v = Ls/2), where th_1 >= c1, lenv = 1 and the W_beta bound *)
(* of W_1 applies; the reciprocal by NS_PF_COV_RPOW_JETS_AT, the product by *)
(* NS_PF_CLASSES_LEIBNIZ_AT.                                                *)
(* ========================================================================= *)

let NS_PF_PP_RECT_RPAIR = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2).
     ns_slot_system c g /\ H IN ns_rect c g (ns69g_r0 g) lab
     ==> abs(FST(ns_rpair c g lab H)) <= ns69g_r0 g /\ abs(SND(ns_rpair c g lab H)) <= ns69g_r0 g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_rpair c g lab H = (xi,et)` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_RPAIR_EQ THEN EXISTS_TAC `k:real^2` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[FST; SND]]);;

(* Jets of 1 / th_1 at a point where th_1 >= c1.                            *)
let NS_PF_PP_INVTH_JETS_AT = prove
 (`!m. ?K. &0 <= K /\
       !(U:real^(3,2)finite_sum->bool) (th0:real^(3,2)finite_sum->real^3) x c1 Tb.
         open U /\ smooth_map_on U th0 /\ (!y. y IN U ==> &0 < th0 y$1) /\ x IN U /\
         &0 < c1 /\ c1 <= th0 x$1 /\ &0 <= Tb /\
         (!l. ALL (\i. 1 <= i /\ i <= 5) l /\ ~(l = []) /\ LENGTH l <= m
              ==> norm(iterated_partial l th0 x) <= Tb)
         ==> !l. ALL (\i. 1 <= i /\ i <= 5) l /\ LENGTH l <= m
                 ==> norm(iterated_partial l (\y. lift(th0 y$1 rpow --(&1))) x) <=
                     K * (&1 + Tb / c1) pow m * inv c1`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`m:num`; `--(&1)`]
    (INST_TYPE [`:(3,2)finite_sum`,`:M`] NS_PF_COV_RPOW_JETS_AT)) THEN
  REWRITE_TAC[REAL_ARITH `--(&1) <= &0`] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN EXISTS_TAC `K:real` THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`U:real^(3,2)finite_sum->bool`; `\y:real^(3,2)finite_sum. lift((th0:real^(3,2)finite_sum->real^3) y$1)`;
     `x:real^(3,2)finite_sum`; `c1:real`; `Tb / c1`]) THEN
  REWRITE_TAC[LIFT_DROP; NS_PF_CLASSES_DIM5] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT; REAL_LE_DIV; REAL_LT_IMP_LE] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ] THEN
    MP_TAC(ISPECL [`l:num list`; `U:real^(3,2)finite_sum->bool`; `th0:real^(3,2)finite_sum->real^3`;
                   `1`; `x:real^(3,2)finite_sum`] NS_PF_COV_ITERATED_PARTIAL_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
    TRANS_TAC REAL_LE_TRANS `norm(iterated_partial l (th0:real^(3,2)finite_sum->real^3) x)` THEN
    REWRITE_TAC[COMPONENT_LE_NORM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1]);;

print_string "NS_PF_PP_F7A_LOADED\n";;

let NS_PF_PP_G_ARITH = prove
 (`!m K Ct c1 Cw Ee Y sg w.
     &0 <= K /\ &0 <= Ct /\ &0 < c1 /\ &0 <= Cw /\ &0 <= Ee /\ &1 <= sg /\ &0 <= Y /\ &0 <= w
     ==> &2 pow m * (K * (&1 + (Ct * sg) / c1) pow m * inv c1) * Cw * Ee * Y * w <=
         (&2 pow m * K * (&1 + Ct / c1) pow m * inv c1 * Cw) * Ee * (Y * sg pow m) * w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&1 + (Ct * sg) / c1) pow m <= (&1 + Ct / c1) pow m * sg pow m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    SUBGOAL_THEN `&0 <= Ct / c1` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(Ct * sg) / c1 = (Ct / c1) * sg` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < c1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&1 <= sg /\ &0 <= x * (sg - &1) ==> &1 + x * sg <= (&1 + x) * sg`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 pow m * K * inv c1 * Cw * Ee * Y * w` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POS; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 pow m * (K * (&1 + (Ct * sg) / c1) pow m * inv c1) * Cw * Ee * Y * w =
    (&2 pow m * K * inv c1 * Cw * Ee * Y * w) * (&1 + (Ct * sg) / c1) pow m /\
    (&2 pow m * K * (&1 + Ct / c1) pow m * inv c1 * Cw) * Ee * (Y * sg pow m) * w =
    (&2 pow m * K * inv c1 * Cw * Ee * Y * w) * ((&1 + Ct / c1) pow m * sg pow m)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [CONJ_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

(* The class of the slow factor on dset: weight sqrt(zeta), exponent beta.  *)
let NS_PF_PP_G_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) beta.
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a /\
     ns_wcls c g (ns_lenv c g us) beta (\lab. ns_pf_pp_camp c g th a lab 1)
     ==> ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
                   (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p)) beta (\lab q. lift(ns_pf_pp_G c g a lab q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PP_DSET_SIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_OF_UNIFORM THEN X_GEN_TAC `m:num` THEN
  (* Uniform bounds of the cut amplitude W_1 on the W-class domain. *)
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[ns_wcls] o
    check (fun th -> can (find_term (fun t -> try fst(dest_const t) = "ns_wcls" with Failure _ -> false)) (concl th))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] NS_PF_CLASSES_WB_UNIFORM)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                   `x:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cw:real` (X_CHOOSE_THEN `bw:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wb")))) THEN
  (* Uniform bounds of th on dset. *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] NS_PF_PP_TH_WB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] NS_PF_CLASSES_WB_UNIFORM)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `Ct:real` (X_CHOOSE_THEN `bt:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tb")))) THEN
  MP_TAC(SPEC `m:num` NS_PF_PP_INVTH_JETS_AT) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ib"))) THEN
  MAP_EVERY EXISTS_TAC [`&2 pow m * K * (&1 + Ct / c1) pow m * inv c1 * Cw`; `(bw:num) + bt * (m:num)`] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[NS_PF_CLASSES_DIM5] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(FST(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))) <= ns69g_r0 g`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `sndcart (p:real^(3,2)finite_sum)`] NS_PF_PP_RECT_RPAIR) THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Ecl c g lab` THEN
    REWRITE_TAC[ns_Ecl; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab) (ns_pf_pp_camp c g th a lab 1)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_wcls c g (ns_lenv c g us) beta (\lab. ns_pf_pp_camp c g th a lab 1)` THEN
    REWRITE_TAC[ns_wcls] THEN DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab)
                  ((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_Edom c g lab)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PP_RPAIR_CONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The local formula at p and the mid point. *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                 `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_PP_G_LOCAL_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = pastecart (vec 0:real^3)
                    ((--(SND(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))) /
                      ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))) %
                     ns_vt)` THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ns_pf_pp_mid c g lab p = p + w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[ns_pf_pp_mid; NS_PF_CLASSES_TSHIFT_ADD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
                NS_PF_PP_MID) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
                NS_PF_PP_MID_ECL) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_PP_TH1_MID) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `m0:real^(3,2)finite_sum = p + w` THEN
  SUBGOAL_THEN `m0 IN ns_pf_pp_dset c g lab /\ m0 IN ns_cshell c` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `m0 IN ns_cshell c` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `m0:real^(3,2)finite_sum`; `p:real^(3,2)finite_sum`]
                    NS_PF_PP_CSHELL_FST) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ns_pf_pp_dset; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[ARITH_RULE `8 <= n ==> 6 <= n`]];
      STRIP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_shelld c m0 = ns_shelld c p /\ ns_shellw c m0 = ns_shellw c p`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[ns_shelld; ns_shellw]; ALL_TAC] THEN
  (* Jets of G at p are jets of Re W_1 / th_1 at m0. *)
  SUBGOAL_THEN
   `iterated_partial l (\q. lift(ns_pf_pp_G c g a lab q)) p =
    iterated_partial l (\y. drop(lift((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab y$1 rpow --(&1))) %
                            lift(Re(ns_pf_pp_camp c g th a lab 1 y))) m0`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `iterated_partial l
        (\y. lift(Re(ns_pf_pp_camp c g th a lab 1 (y + w)) /
                  (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab (y + w)$1)) p` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `t:real^(3,2)finite_sum->bool` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:num list`;
                   `\z:real^(3,2)finite_sum. lift(Re(ns_pf_pp_camp c g th a lab 1 z) /
                                               (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab z$1)`;
                   `w:real^(3,2)finite_sum`; `p:real^(3,2)finite_sum`] NS_PF_PP_ITERATED_TRANSLATE) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `{y:real^(3,2)finite_sum | y IN ns_Edom c g lab /\
                   &0 < (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab y$1}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_Edom c g lab`; `\y:real^(3,2)finite_sum. (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab y$1`;
                     `&0`] NS_PF_PP_OPEN_GT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[REAL_LTE_TRANS]; ALL_TAC] THEN
    X_GEN_TAC `y:real^(3,2)finite_sum` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LIFT_DROP; RPOW_NEG; RPOW_POW; REAL_POW_1; GSYM LIFT_CMUL; real_div] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* The set where th_1 > 0, containing m0. *)
  ABBREV_TAC `V = {y:real^(3,2)finite_sum | y IN ns_Edom c g lab /\
                   &0 < (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab y$1}` THEN
  SUBGOAL_THEN `open(V:real^(3,2)finite_sum->bool) /\ m0 IN V /\ V SUBSET ns_Edom c g lab /\
                (!y. y IN V ==> &0 < (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab y$1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN SIMP_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_Edom c g lab`; `\y:real^(3,2)finite_sum. (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab y$1`;
                     `&0`] NS_PF_PP_OPEN_GT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
      ASM_MESON_TAC[REAL_LTE_TRANS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V ((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab) /\
                smooth_map_on V (ns_pf_pp_camp c g th a lab 1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_lenv c g us lab (ns_vcoord c g lab (sndcart (m0:real^(3,2)finite_sum))) = &1`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[NS_PF_PP_LENV_MID]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_bS (ns_lband lab) * ns_shelld c p` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* Jets of the reciprocal of th_1 at m0. *)
  REMOVE_THEN "ib" (MP_TAC o SPECL
    [`V:real^(3,2)finite_sum->bool`; `(th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab`;
     `m0:real^(3,2)finite_sum`; `c1:real`; `Ct * (ns_bS (ns_lband lab) * ns_shelld c p) pow bt`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    REMOVE_THEN "tb" (MP_TAC o SPECL [`l':num list`; `lab:num#(int#int#int)#bool`; `m0:real^(3,2)finite_sum`]) THEN
    ASM_REWRITE_TAC[NS_PF_CLASSES_DIM5; RPOW_0; REAL_MUL_LID; REAL_MUL_RID];
    DISCH_THEN(LABEL_TAC "rb")] THEN
  (* Jets of Re W_1 at m0. *)
  SUBGOAL_THEN
   `!l'. ALL (\i. 1 <= i /\ i <= 5) l' /\ LENGTH l' <= m
         ==> norm(iterated_partial l' (\y. lift(Re(ns_pf_pp_camp c g th a lab 1 y))) m0) <=
             Cw * ns_beps (ns69_h c) (ns_lband lab) rpow beta *
             (ns_bS (ns_lband lab) * ns_shelld c p) pow bw * sqrt(ns_shellw c p)`
  (LABEL_TAC "wb0") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RE_DEF] THEN
    MP_TAC(ISPECL [`l':num list`; `V:real^(3,2)finite_sum->bool`; `ns_pf_pp_camp c g th a lab 1`;
                   `1`; `m0:real^(3,2)finite_sum`] NS_PF_COV_ITERATED_PARTIAL_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
    TRANS_TAC REAL_LE_TRANS `norm(iterated_partial l' (ns_pf_pp_camp c g th a lab 1) m0)` THEN
    REWRITE_TAC[COMPONENT_LE_NORM] THEN
    REMOVE_THEN "wb" (MP_TAC o SPECL [`l':num list`; `lab:num#(int#int#int)#bool`; `m0:real^(3,2)finite_sum`]) THEN
    ASM_REWRITE_TAC[NS_PF_CLASSES_DIM5; IN_ELIM_THM; REAL_MUL_RID] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(m0:real^(3,2)finite_sum) IN ns_pf_pp_dset c g lab` THEN
    ASM_REWRITE_TAC[ns_pf_pp_dset; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* Leibniz at m0. *)
  MP_TAC(ISPECL [`m:num`; `\(u:real^1) (v:real^1). drop u % v`; `&1`; `V:real^(3,2)finite_sum->bool`;
                 `m0:real^(3,2)finite_sum`] NS_PF_CLASSES_LEIBNIZ_AT) THEN
  REWRITE_TAC[BILINEAR_DROP_MUL; REAL_POS; NORM_MUL; GSYM NORM_1; REAL_MUL_LID; REAL_LE_REFL;
              NS_PF_CLASSES_DIM5] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`\y:real^(3,2)finite_sum. lift((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab y$1 rpow --(&1))`;
     `\y:real^(3,2)finite_sum. lift(Re(ns_pf_pp_camp c g th a lab 1 y))`;
     `K * (&1 + (Ct * (ns_bS (ns_lband lab) * ns_shelld c p) pow bt) / c1) pow m * inv c1`;
     `Cw * ns_beps (ns69_h c) (ns_lband lab) rpow beta *
      (ns_bS (ns_lband lab) * ns_shelld c p) pow bw * sqrt(ns_shellw c p)`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`V:real^(3,2)finite_sum->bool`;
                     `\y:real^(3,2)finite_sum. lift((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab y$1)`;
                     `--(&1)`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
      REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[RE_DEF] THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
      REPEAT STRIP_TAC THEN USE_THEN "rb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "wb0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  REWRITE_TAC[REAL_POW_ADD; GSYM REAL_POW_POW] THEN
  MATCH_MP_TAC NS_PF_PP_G_ARITH THEN
  ASM_SIMP_TAC[REAL_POW_LE; SQRT_POS_LE; REAL_LT_IMP_LE; RPOW_POS_LE; REAL_POW_LE_1] THEN
  UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_PP_F7B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The class of the uncut amplitude t.                                       *)
(* ------------------------------------------------------------------------- *)

let NS_PF_PP_LCUT_TRIPLE = prove
 (`!(c:ns69ctx) (g:ns69geo) lab s (x:real^3).
     ns_lcut c g (ns_lband lab,ns_lbox lab,s) x = ns_lcut c g lab x`,
  REWRITE_TAC[ns_lcut; NS_PF_PP_LBAND_TRIPLE]);;

let NS_PF_PP_G_OM = prove
 (`!(c:ns69ctx) (g:ns69geo) (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab
    (p:real^(3,2)finite_sum).
     p IN ns_Ecl c g lab /\ ~(p IN ns_Om c g lab) ==> ns_pf_pp_G c g a lab p = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_Om; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_pp_G] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns69_Xa c <= ns_Xc (ns69_h c) (fstcart (p:real^(3,2)finite_sum)) /\
                ns_Xc (ns69_h c) (fstcart p) <= ns69_Xb c` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THEN
    REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `ns_lcut c g lab (fstcart (p:real^(3,2)finite_sum)) = &0` ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      UNDISCH_TAC `~(fstcart (p:real^(3,2)finite_sum) IN ns_Kstar c g lab)` THEN
      REWRITE_TAC[ns_Kstar] THEN MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ASM_REWRITE_TAC[NS_PF_PP_LCUT_TRIPLE; REAL_MUL_LZERO; REAL_MUL_RZERO]];
    SUBGOAL_THEN `ns69g_chig g (FST(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))) = &0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      UNDISCH_TAC `~(lift(FST(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))) IN
                     closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}))` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[REAL_MUL_RZERO]]]);;

(* t lab i is the product G % Cx(th_i) on E+ and smooth there.              *)
let NS_PF_PP_T_FORM = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab i (q:real^(3,2)finite_sum).
     lab IN ns_labels c g /\ q IN ns_Edom c g lab
     ==> ns_pf_pp_t c g th a lab i q = drop(lift(ns_pf_pp_G c g a lab q)) % Cx(th lab q$i)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_pp_t; LIFT_DROP; COMPLEX_CMUL; CX_MUL]);;

let NS_PF_PP_T_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) beta lab i.
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a /\
     ns_wcls c g (ns_lenv c g us) beta (\lab. ns_pf_pp_camp c g th a lab 1) /\
     lab IN ns_labels c g
     ==> smooth_map_on (ns_Edom c g lab) (ns_pf_pp_t c g th a lab i) /\
         smooth_map_on (ns_Edom c g lab) (\q. drop(lift(ns_pf_pp_G c g a lab q)) % Cx(th lab q$i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS) THEN
  MP_TAC(SPEC_ALL NS_PF_PP_G_SMOOTH) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `open(ns_Edom c g lab)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab)
                  ((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_Edom c g lab)
      (\q. drop(lift(ns_pf_pp_G c g a lab q)) %
           Cx((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q$i))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\q:real^(3,2)finite_sum. Cx((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q$i)) =
      (\v:real^1. Cx(drop v)) o (\q. lift(th lab q$i))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[NS_PF_PP_LINEAR_CX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\q. drop(lift(ns_pf_pp_G c g a lab q)) %
                    Cx((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q$i)` THEN
  ASM_SIMP_TAC[NS_PF_PP_T_FORM]);;

(* Off the doubled box t and pr vanish near the point: all jets are zero. *)
let NS_PF_PP_OFFBOX_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) c0 lab (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_slow_partition (ns69g_sm g) /\ p IN ns_Edom c g lab /\
     ~(fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab))
     ==> (!i l. iterated_partial l (ns_pf_pp_t c g th a lab i) p = vec 0) /\
         (!l. iterated_partial l (ns_pf_pp_pr c g us th a c0 lab) p = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `O1 = {q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\
                      fstcart q IN (:real^3) DIFF ns_sbox (&2) (ns_lband lab) (ns_lbox lab)}` THEN
  SUBGOAL_THEN `open(O1:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "O1" THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; OPEN_DIFF; OPEN_UNIV; NS_PF_COV_CLOSED_SBOX;
                 NS_PF_CLASSES_OPEN_EDOM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN O1 /\
                (!q. q IN O1 ==> ns_pf_pp_G c g a lab q = &0)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "O1" THEN REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PP_G_OFFBOX THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_PP_JETS_VANISH_AT THEN
  EXISTS_TAC `O1:real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ns_pf_pp_t; ns_pf_pp_pr; REAL_MUL_LZERO; COND_ID; COMPLEX_MUL_RZERO;
               COMPLEX_VEC_0]);;

(* th_i as a complex class on dset.                                        *)
let NS_PF_PP_TH_CX_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) i.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ ns_pf_cov_hpulse c g us C c1 th
     ==> ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
                   (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
                   (\lab p. ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (&0)
                   (\lab q. Cx(th lab q$i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!lab. smooth_map_on (ns_pf_pp_udom c g lab)
                        ((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_PP_UDOM_SMOOTH THEN
    UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] NS_PF_PP_TH_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ns_pf_pp_dset c g`; `ns_pf_pp_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`;
                 `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `&0`;
                 `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `i:num`]
                NS_PF_COV_WB_COMPONENT) THEN
  ASM_SIMP_TAC[NS_PF_PP_UDOM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ns_pf_pp_dset c g`; `ns_pf_pp_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`;
                 `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `&0`;
                 `\lab (q:real^(3,2)finite_sum).
                    lift((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q$i)`;
                 `\v:real^1. Cx(drop v)`] NS_PF_PP_WB_LINEAR) THEN
  ASM_SIMP_TAC[NS_PF_PP_UDOM; NS_PF_PP_LINEAR_CX; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_SIMP_TAC[NS_PF_PP_UDOM; ETA_AX]);;

print_string "NS_PF_PP_F7C_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The pressure: the open sets Vn (|n|^2 > c0/2), where the cutoff of 1/|n|^2 *)
(* is 1, and the smoothness of all factors there.                            *)
(* ------------------------------------------------------------------------- *)

let ns_pf_pp_vn = new_definition
 `ns_pf_pp_vn (c:ns69ctx) (g:ns69geo) us c0 (lab:num#(int#int#int)#bool) =
    {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
                              c0 / &2 < ns_lnorm c g us lab p dot ns_lnorm c g us lab p}`;;

let NS_PF_PP_VN = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab.
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a
     ==> open(ns_pf_pp_vn c g us c0 lab) /\
         ns_pf_pp_dset c g lab SUBSET ns_pf_pp_vn c g us c0 lab /\
         ns_pf_pp_vn c g us c0 lab SUBSET ns_Edom c g lab /\
         (!y. y IN ns_pf_pp_vn c g us c0 lab
              ==> lab IN ns_labels c g /\ y IN ns_Edom c g lab /\
                  c0 / &2 < ns_lnorm c g us lab y dot ns_lnorm c g us lab y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS) THEN
  SUBGOAL_THEN `&0 < c0` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN SIMP_TAC[ns_pf_cov_nctx]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_pp_vn; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_UN_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                 `y:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN REWRITE_TAC[ns_pf_cov_nctx] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `y:real^(3,2)finite_sum`] o
    check (fun th -> can (find_term ((=) `c0:real`)) (concl th) && is_forall(concl th))) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PP_VN_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) beta lab.
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a /\
     ns_wcls c g (ns_lenv c g us) beta (\lab. ns_pf_pp_camp c g th a lab 1)
     ==> smooth_map_on (ns_pf_pp_vn c g us c0 lab) (\q. lift(ns_pf_pp_G c g a lab q)) /\
         smooth_map_on (ns_pf_pp_vn c g us c0 lab) (th lab) /\
         smooth_map_on (ns_pf_pp_vn c g us c0 lab) (ns_lnorm c g us lab) /\
         smooth_map_on (ns_pf_pp_vn c g us c0 lab) (ns_lnormd c g us lab) /\
         (!i j. smooth_map_on (ns_pf_pp_vn c g us c0 lab)
                  (\q. lift(ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q)$i$j))) /\
         smooth_map_on (ns_pf_pp_vn c g us c0 lab)
           (\q. lift(inv(ns_lnorm c g us lab q dot ns_lnorm c g us lab q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS) THEN
  MP_TAC(SPEC_ALL NS_PF_PP_VN) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `lab IN ns_labels c g` THENL
   [ALL_TAC;
    SUBGOAL_THEN `ns_pf_pp_vn c g us c0 lab = {}` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[ns_pf_pp_vn; EMPTY_GSPEC]; REWRITE_TAC[NS_PF_CLASSES_SMOOTH_EMPTY]]] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cs:real`; `cs:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PP_G_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `c0:real`; `Cs:real`; `cs:real`;
                          `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                          `C:real`; `c1:real`;
                          `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cs:real`; `cs:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`] NS_PF_PP_KMAT_SMOOTH) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`ns_pf_pp_vn c g us c0 lab`;
                   `\q. lift(ns_lnorm c g us lab q dot ns_lnorm c g us lab q)`] SMOOTH_MAP_ON_LIFT_INV) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:real^(3,2)finite_sum` o
        check (fun th -> can (find_term (fun t -> t = `c0 / &2`)) (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < c0` MP_TAC THENL
       [UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN SIMP_TAC[ns_pf_cov_nctx]; ALL_TAC] THEN
      REAL_ARITH_TAC]]);;

print_string "NS_PF_PP_F7D_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The class of the pressure: rho is smooth on E+ (the cutoff of |n|^2 kills  *)
(* it where |n|^2 < c0/4); on Vn the pressure equals i/kk (n.K(G th) -       *)
(* n'.(G th)) / |n|^2, a product of classes (NS_PF_PP_R_WB).                 *)
(* ------------------------------------------------------------------------- *)

let NS_PF_PP_LINEAR_IICX = prove
 (`linear (\v:real^1. ii * Cx(drop v))`,
  REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let NS_PF_PP_RHO_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab.
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a /\ lab IN ns_labels c g
     ==> smooth_map_on (ns_Edom c g lab) (\q. lift(ns_pf_pp_rho c g us th c0 lab q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS) THEN
  SUBGOAL_THEN `&0 < c0` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN SIMP_TAC[ns_pf_cov_nctx]; ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_Edom c g lab)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cs:real`; `cs:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cs:real`; `cs:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PP_KMAT_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab)
                  ((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab)
                  (\q. lift(ns_lnorm c g us lab q dot ns_lnorm c g us lab q))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_Edom c g lab)
      (\q. lift(ns_lnorm c g us lab q dot
                (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q) -
                ns_lnormd c g us lab q dot th lab q))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_SUB] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `c0 / &8 < ns_lnorm c g us lab p dot ns_lnorm c g us lab p` THENL
   [EXISTS_TAC `{q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\
                   c0 / &8 < ns_lnorm c g us lab q dot ns_lnorm c g us lab q}` THEN
    EXISTS_TAC `\q:real^(3,2)finite_sum. lift(ns_pf_pp_rho c g us th c0 lab q)` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `open {q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\
                          c0 / &8 < ns_lnorm c g us lab q dot ns_lnorm c g us lab q}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ns_Edom c g lab`;
                     `\q:real^(3,2)finite_sum. ns_lnorm c g us lab q dot ns_lnorm c g us lab q`;
                     `c0 / &8`] NS_PF_PP_OPEN_GT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    REWRITE_TAC[ns_pf_pp_rho; ns_pf_pp_sig] THEN
    MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`{q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\
                         c0 / &8 < ns_lnorm c g us lab q dot ns_lnorm c g us lab q}`;
                     `\q:real^(3,2)finite_sum.
                        lift((ns_lnorm c g us lab q dot ns_lnorm c g us lab q - c0 / &4) / (c0 / &4))`]
                    SMOOTH_MAP_ON_SMOOTH_STEP_COMPOSE) THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC NS_PF_COV_SM_DIV THEN ASM_REWRITE_TAC[NS_PF_COV_SM_CONST] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_COV_SM_SUB THEN ASM_REWRITE_TAC[NS_PF_COV_SM_CONST] THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN
        ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC NS_PF_COV_SM_DIV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN
        ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
        MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_COV_SM_CONST] THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN
        ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
        X_GEN_TAC `y:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`] NS_PF_COV_KFREQ_GE) THEN
          ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC]]];
    ALL_TAC] THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\
                 ns_lnorm c g us lab q dot ns_lnorm c g us lab q < c0 / &4}` THEN
  EXISTS_TAC `\q:real^(3,2)finite_sum. vec 0:real^1` THEN
  SUBGOAL_THEN `open {q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\
                        ns_lnorm c g us lab q dot ns_lnorm c g us lab q < c0 / &4}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_Edom c g lab`;
                   `\q:real^(3,2)finite_sum. c0 / &4 - ns_lnorm c g us lab q dot ns_lnorm c g us lab q`;
                   `&0`] NS_PF_PP_OPEN_GT) THEN
    REWRITE_TAC[REAL_SUB_LT] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[LIFT_SUB] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUB THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SMOOTH_MAP_ON_CONST; SUBSET] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `y:real^(3,2)finite_sum` THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_pp_rho; ns_pf_pp_sig; GSYM LIFT_NUM] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `smooth_step((ns_lnorm c g us lab y dot ns_lnorm c g us lab y - c0 / &4) / (c0 / &4)) = &0`
  (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN
  MATCH_MP_TAC SMOOTH_STEP_0 THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < c0 ==> &0 < c0 / &4`] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PP_PR_FORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) c0 lab (q:real^(3,2)finite_sum).
     lab IN ns_labels c g /\ q IN ns_Edom c g lab
     ==> ns_pf_pp_pr c g us th a c0 lab q =
         (\v:real^1. ii * Cx(drop v)) (lift(ns_pf_pp_G c g a lab q * ns_pf_pp_rho c g us th c0 lab q))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_pp_pr; LIFT_DROP]);;

(* On Vn the cutoff is 1 and G rho is the class expression R.              *)
let NS_PF_PP_PR_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab (q:real^(3,2)finite_sum).
     &0 < c0 /\ q IN ns_pf_pp_vn c g us c0 lab
     ==> ns_pf_pp_pr c g us th a c0 lab q =
         ii * Cx(inv(ns_kfreq (ns69_h c) (ns_lband lab)) *
                 ((ns_lnorm c g us lab q dot
                    (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                     (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q)) -
                   ns_lnormd c g us lab q dot (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q)) *
                  inv(ns_lnorm c g us lab q dot ns_lnorm c g us lab q)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pp_vn; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_pf_pp_pr; ns_pf_pp_rho; LIFT_DROP; MATRIX_VECTOR_MUL_RMUL; DOT_RMUL] THEN
  SUBGOAL_THEN `ns_pf_pp_sig c0 (ns_lnorm c g us lab q dot ns_lnorm c g us lab q) = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_PP_SIG_ONE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

let NS_PF_PP_R_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) beta.
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a /\
     ns_wcls c g (ns_lenv c g us) beta (\lab. ns_pf_pp_camp c g th a lab 1)
     ==> ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
                   (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
                   (beta + &1 / &2)
                   (\lab q. ii * Cx(inv(ns_kfreq (ns69_h c) (ns_lband lab)) *
                              ((ns_lnorm c g us lab q dot
                                 (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                                  (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q)) -
                                ns_lnormd c g us lab q dot (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q)) *
                               inv(ns_lnorm c g us lab q dot ns_lnorm c g us lab q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PP_DSET_SIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!lab. open(ns_pf_pp_vn c g us c0 lab) /\
                      ns_pf_pp_dset c g lab SUBSET ns_pf_pp_vn c g us c0 lab`
  ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `Cs:real`; `cs:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `C:real`; `c1:real`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                     `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`;
                     `lab:num#(int#int#int)#bool`] NS_PF_PP_VN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. smooth_map_on (ns_pf_pp_vn c g us c0 lab) (\q. lift(ns_pf_pp_G c g a lab q)) /\
          smooth_map_on (ns_pf_pp_vn c g us c0 lab)
            ((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab) /\
          smooth_map_on (ns_pf_pp_vn c g us c0 lab) (ns_lnorm c g us lab) /\
          smooth_map_on (ns_pf_pp_vn c g us c0 lab) (ns_lnormd c g us lab) /\
          (!i j. smooth_map_on (ns_pf_pp_vn c g us c0 lab)
                   (\q. lift(ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q)$i$j))) /\
          smooth_map_on (ns_pf_pp_vn c g us c0 lab)
            (\q. lift(inv(ns_lnorm c g us lab q dot ns_lnorm c g us lab q)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_PP_VN_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`Cs:real`; `cs:real`;
                          `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                          `C:real`; `c1:real`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. smooth_map_on (ns_pf_pp_vn c g us c0 lab)
            (\q. drop(lift(ns_pf_pp_G c g a lab q)) % (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q) /\
          smooth_map_on (ns_pf_pp_vn c g us c0 lab)
            (\q. ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                 (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `smooth_map_on (ns_pf_pp_vn c g us c0 lab)
            (\q. drop(lift(ns_pf_pp_G c g a lab q)) % (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  (* W1: G th *)
  SUBGOAL_THEN
   `ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
              (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
              (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta
              (\lab q. drop(lift(ns_pf_pp_G c g a lab q)) %
                       (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pp_dset c g`; `ns_pf_pp_vn c g us c0`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`;
                   `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p)`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                      ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `beta:real`; `&0`;
                   `\lab q. lift(ns_pf_pp_G c g a lab q)`;
                   `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`]
                  NS_PF_CLASSES_WB_DROPMUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [GEN_TAC THEN ASM_SIMP_TAC[ETA_AX];
        REPEAT GEN_TAC THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                       `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
        ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE];
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_PF_PP_G_WB THEN
        MAP_EVERY EXISTS_TAC [`us:real`; `c0:real`; `Cs:real`; `cs:real`;
                              `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                              `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                              `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                              `C:real`; `c1:real`;
                              `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_PF_PP_TH_WB THEN
        MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`] THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PP_WB_EQ) THEN
      ASM_SIMP_TAC[REAL_ADD_RID; REAL_LE_REFL] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                     `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* W2: K (G th) *)
  SUBGOAL_THEN
   `ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
              (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
              (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta
              (\lab q. ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                       (drop(lift(ns_pf_pp_G c g a lab q)) %
                        (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pp_dset c g`; `ns_pf_pp_vn c g us c0`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`;
                   `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                      sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `beta:real`;
                   `\lab (q:real^(3,2)finite_sum).
                      ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q)`;
                   `\lab q. drop(lift(ns_pf_pp_G c g a lab q)) %
                            (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q`]
                  NS_PF_PP_WB_MATVEC1) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[ETA_AX];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                     `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cs:real`; `cs:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] NS_PF_PP_KMAT_JETS) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* W3, W4: n . K(G th) and n' . (G th) *)
  SUBGOAL_THEN
   `ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
              (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
              (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta
              (\lab q. lift(ns_lnorm c g us lab q dot
                            (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                             (drop(lift(ns_pf_pp_G c g a lab q)) %
                              (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q)))) /\
    ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
              (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
              (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta
              (\lab q. lift(ns_lnormd c g us lab q dot
                            (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cs:real`; `cs:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] NS_PF_PP_LNORM_WB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_pf_pp_dset c g`; `ns_pf_pp_vn c g us c0`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`;
                     `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                     `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`;
                     `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                        sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                     `&0`; `beta:real`;
                     `\(u:real^3) (v:real^3). lift(u dot v)`; `ns_lnorm c g us`;
                     `\lab (q:real^(3,2)finite_sum).
                        ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                        (drop(lift(ns_pf_pp_G c g a lab q)) %
                         (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q)`]
                    NS_PF_CLASSES_WB_BILINEAR) THEN
      REWRITE_TAC[BILINEAR_DOT] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [GEN_TAC THEN ASM_SIMP_TAC[ETA_AX];
          REPEAT GEN_TAC THEN DISCH_TAC THEN
          MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                         `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
          ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE; REAL_POS];
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]];
        DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PP_WB_EQ) THEN
        REWRITE_TAC[REAL_MUL_LID; REAL_ADD_LID; REAL_LE_REFL] THEN ASM_REWRITE_TAC[] THEN
        REPEAT GEN_TAC THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                       `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN ASM_SIMP_TAC[]];
      MP_TAC(ISPECL [`ns_pf_pp_dset c g`; `ns_pf_pp_vn c g us c0`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`;
                     `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                     `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`;
                     `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                        sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                     `&0`; `beta:real`;
                     `\(u:real^3) (v:real^3). lift(u dot v)`; `ns_lnormd c g us`;
                     `\lab (q:real^(3,2)finite_sum). drop(lift(ns_pf_pp_G c g a lab q)) %
                        (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q`]
                    NS_PF_CLASSES_WB_BILINEAR) THEN
      REWRITE_TAC[BILINEAR_DOT] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [GEN_TAC THEN ASM_SIMP_TAC[ETA_AX];
          REPEAT GEN_TAC THEN DISCH_TAC THEN
          MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                         `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
          ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE; REAL_POS];
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]];
        DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PP_WB_EQ) THEN
        REWRITE_TAC[REAL_MUL_LID; REAL_ADD_LID; REAL_LE_REFL] THEN ASM_REWRITE_TAC[] THEN
        REPEAT GEN_TAC THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                       `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  (* W5: the difference; W6: times 1/|n|^2; W7: times 1/kk; W8: i Cx. *)
  SUBGOAL_THEN
   `!lab. smooth_map_on (ns_pf_pp_vn c g us c0 lab)
            (\q. lift(ns_lnorm c g us lab q dot
                      (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                       (drop(lift(ns_pf_pp_G c g a lab q)) %
                        (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q)))) /\
          smooth_map_on (ns_pf_pp_vn c g us c0 lab)
            (\q. lift(ns_lnormd c g us lab q dot (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
              (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
              (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta
              (\lab q. lift(ns_lnorm c g us lab q dot
                            (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                             (drop(lift(ns_pf_pp_G c g a lab q)) %
                              (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q))) -
                       lift(ns_lnormd c g us lab q dot (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pp_dset c g`; `ns_pf_pp_vn c g us c0`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`;
                   `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                      sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `beta:real`;
                   `\lab (q:real^(3,2)finite_sum). lift(ns_lnorm c g us lab q dot
                      (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                       (drop(lift(ns_pf_pp_G c g a lab q)) %
                        (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q)))`;
                   `\lab (q:real^(3,2)finite_sum). lift(ns_lnormd c g us lab q dot
                      (drop(lift(ns_pf_pp_G c g a lab q)) %
                       (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q))`]
                  NS_PF_COV_WB_SUB) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[ETA_AX];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                     `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
              (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
              (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta
              (\lab q. lift(drop(lift(ns_lnorm c g us lab q dot
                            (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                             (drop(lift(ns_pf_pp_G c g a lab q)) %
                              (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q))) -
                       lift(ns_lnormd c g us lab q dot (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q))) *
                       drop(lift(inv(ns_lnorm c g us lab q dot ns_lnorm c g us lab q)))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pp_dset c g`; `ns_pf_pp_vn c g us c0`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`;
                   `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                      sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`;
                   `beta:real`; `&0`;
                   `\(u:real^1) (v:real^1). lift(drop u * drop v)`;
                   `\lab (q:real^(3,2)finite_sum). lift(ns_lnorm c g us lab q dot
                      (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                       (drop(lift(ns_pf_pp_G c g a lab q)) %
                        (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q))) -
                      lift(ns_lnormd c g us lab q dot
                      (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q))`;
                   `\lab (q:real^(3,2)finite_sum). lift(inv(ns_lnorm c g us lab q dot ns_lnorm c g us lab q))`]
                  NS_PF_CLASSES_WB_BILINEAR) THEN
    REWRITE_TAC[BILINEAR_LIFT_MUL] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [GEN_TAC THEN ASM_SIMP_TAC[ETA_AX] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
        ASM_SIMP_TAC[ETA_AX];
        REPEAT GEN_TAC THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                       `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
        ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE; REAL_POS];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_PF_PP_NINV_WB THEN
        MAP_EVERY EXISTS_TAC [`c0:real`; `Cs:real`; `cs:real`;
                              `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                              `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                              `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PP_WB_EQ) THEN
      REWRITE_TAC[REAL_MUL_RID; REAL_ADD_RID; REAL_LE_REFL] THEN ASM_REWRITE_TAC[] THEN
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                     `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. smooth_map_on (ns_pf_pp_vn c g us c0 lab)
            (\q. lift(drop(lift(ns_lnorm c g us lab q dot
                            (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                             (drop(lift(ns_pf_pp_G c g a lab q)) %
                              (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q))) -
                       lift(ns_lnormd c g us lab q dot (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q))) *
                       drop(lift(inv(ns_lnorm c g us lab q dot ns_lnorm c g us lab q)))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_MUL THEN ASM_SIMP_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_pp_dset c g`; `ns_pf_pp_vn c g us c0`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`;
                 `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                 `beta:real`; `&1 / &2`;
                 `\lab:num#(int#int#int)#bool. inv(ns_kfreq (ns69_h c) (ns_lband lab))`; `&1`;
                 `\lab (q:real^(3,2)finite_sum). lift(drop(lift(ns_lnorm c g us lab q dot
                    (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                     (drop(lift(ns_pf_pp_G c g a lab q)) %
                      (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q))) -
                    lift(ns_lnormd c g us lab q dot (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q))) *
                    drop(lift(inv(ns_lnorm c g us lab q dot ns_lnorm c g us lab q))))`]
                NS_PF_CLASSES_WB_CMUL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[ETA_AX];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                     `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ns69_h c`; `ns_lband j`; `&1:int`] NS_PF_COV_INV_KK) THEN
      ASM_REWRITE_TAC[int_of_num_th; REAL_MUL_RID; INT_OF_NUM_EQ; ARITH_EQ];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  MP_TAC(ISPECL [`ns_pf_pp_dset c g`; `ns_pf_pp_vn c g us c0`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`;
                 `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                 `beta + &1 / &2`;
                 `\lab (q:real^(3,2)finite_sum). inv(ns_kfreq (ns69_h c) (ns_lband lab)) %
                    lift(drop(lift(ns_lnorm c g us lab q dot
                    (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                     (drop(lift(ns_pf_pp_G c g a lab q)) %
                      (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q))) -
                    lift(ns_lnormd c g us lab q dot (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q))) *
                    drop(lift(inv(ns_lnorm c g us lab q dot ns_lnorm c g us lab q))))`;
                 `\v:real^1. ii * Cx(drop v)`] NS_PF_PP_WB_LINEAR) THEN
  ASM_REWRITE_TAC[NS_PF_PP_LINEAR_IICX] THEN ANTS_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PP_WB_EQ) THEN
  REWRITE_TAC[REAL_LE_REFL; DROP_CMUL; DROP_SUB; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                 `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN ASM_SIMP_TAC[]);;

print_string "NS_PF_PP_F7E_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: the component lemmas of the core, one per       *)
(* clause of the Proposition 9.1 hypothesis list.                          *)
(* ========================================================================= *)

(* The zero source is a cut wave coefficient of every class.                *)
let NS_PF_PP_ZERO_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) (P:num#(int#int#int)#bool->real->real) beta.
     ns_wcls_cut c g P beta (\(lab:num#(int#int#int)#bool) (q:real^(3,2)finite_sum). Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_wcls_cut; ns_wcls; ns_wbound; ns_zper; ns_cdesc; SMOOTH_MAP_ON_CONST;
              NS_PF_CLASSES_ITERATED_PARTIAL_CONST; COND_ID; GSYM COMPLEX_VEC_0; NORM_0] THEN
  REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL]);;

(* The uncut amplitude is in the class W_beta.                              *)
let NS_PF_PP_T_WCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) beta.
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a /\
     ns_wcls c g (ns_lenv c g us) beta (\lab. ns_pf_pp_camp c g th a lab 1)
     ==> !i. 1 <= i /\ i <= 3
             ==> ns_wcls c g (ns_lenv c g us) beta (\lab. ns_pf_pp_t c g th a lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PP_DSET_SIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[ns_wcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `Cs:real`; `cs:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `C:real`; `c1:real`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                     `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`; `beta:real`;
                     `lab:num#(int#int#int)#bool`; `i:num`] NS_PF_PP_T_SMOOTH) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
       [ASM_MESON_TAC[NS_PF_CLASSES_ECL_EDOM; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[NS_PF_PP_T_FORM; NS_PF_PP_G_OM; LIFT_NUM; DROP_VEC; VECTOR_MUL_LZERO]];
    ALL_TAC] THEN
  (* The bound on dset, then the zero extension to the W-class domain. *)
  SUBGOAL_THEN `!lab. smooth_map_on (ns_pf_pp_udom c g lab) (\q. lift(ns_pf_pp_G c g a lab q)) /\
                      smooth_map_on (ns_pf_pp_udom c g lab)
                        (\q. Cx((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q$i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_PP_UDOM_SMOOTH THEN DISCH_TAC THENL
     [MATCH_MP_TAC NS_PF_PP_G_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`us:real`; `c0:real`; `Cs:real`; `cs:real`;
                            `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                            `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                            `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                            `C:real`; `c1:real`;
                            `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `beta:real`] THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `(\q:real^(3,2)finite_sum. Cx((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q$i)) =
        (\v:real^1. Cx(drop v)) o (\q. lift(th lab q$i))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN
      ASM_SIMP_TAC[NS_PF_PP_LINEAR_CX; NS_PF_CLASSES_OPEN_EDOM] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN
      UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
      DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (ns_pf_pp_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
              (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
              (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta
              (\lab q. drop(lift(ns_pf_pp_G c g a lab q)) %
                       Cx((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q$i))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pp_dset c g`; `ns_pf_pp_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`;
                   `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p)`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                      ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `beta:real`; `&0`;
                   `\lab q. lift(ns_pf_pp_G c g a lab q)`;
                   `\lab q. Cx((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q$i)`]
                  NS_PF_CLASSES_WB_DROPMUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [GEN_TAC THEN ASM_SIMP_TAC[NS_PF_PP_UDOM; ETA_AX];
        REPEAT GEN_TAC THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                       `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
        ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE];
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_PF_PP_G_WB THEN
        MAP_EVERY EXISTS_TAC [`us:real`; `c0:real`; `Cs:real`; `cs:real`;
                              `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                              `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                              `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                              `C:real`; `c1:real`;
                              `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_PF_PP_TH_CX_WB THEN
        MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`] THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PP_WB_EQ) THEN
      ASM_SIMP_TAC[REAL_ADD_RID; REAL_LE_REFL] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                     `x:real^(3,2)finite_sum`] NS_PF_PP_DSET_FACTS) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_EXTEND_ZERO THEN EXISTS_TAC `ns_pf_pp_dset c g` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
    EXISTS_TAC `ns_pf_pp_udom c g` THEN
    EXISTS_TAC `\lab q. drop(lift(ns_pf_pp_G c g a lab q)) %
                        Cx((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q$i)` THEN
    ASM_SIMP_TAC[NS_PF_PP_UDOM] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[ns_pf_pp_udom] THEN
    COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_PP_T_FORM THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM; ns_pf_pp_dset] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                   `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                   `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`; `c0:real`;
                   `j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] NS_PF_PP_OFFBOX_JETS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[ns_geo_base]; ASM_MESON_TAC[NS_PF_CLASSES_ECL_EDOM; SUBSET]];
      SIMP_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                   `x:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* The pressure is in the class W_(beta + 1/2).                             *)
let NS_PF_PP_PR_WCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) beta.
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a /\
     ns_wcls c g (ns_lenv c g us) beta (\lab. ns_pf_pp_camp c g th a lab 1)
     ==> ns_wcls c g (ns_lenv c g us) (beta + &1 / &2) (ns_pf_pp_pr c g us th a c0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PP_DSET_SIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < c0` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN SIMP_TAC[ns_pf_cov_nctx]; ALL_TAC] THEN
  REWRITE_TAC[ns_wcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `(\v:real^1. ii * Cx(drop v)) o
                  (\q. lift(ns_pf_pp_G c g a lab q * ns_pf_pp_rho c g us th c0 lab q))` THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN CONJ_TAC THENL
       [X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[ns_pf_pp_pr; o_THM; LIFT_DROP];
        MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN
        ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; NS_PF_PP_LINEAR_IICX] THEN
        MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_PF_PP_G_SMOOTH THEN
          MAP_EVERY EXISTS_TAC [`us:real`; `c0:real`; `Cs:real`; `cs:real`;
                                `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                                `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                                `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                                `C:real`; `c1:real`;
                                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `beta:real`] THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC NS_PF_PP_RHO_SMOOTH THEN
          MAP_EVERY EXISTS_TAC [`Cs:real`; `cs:real`;
                                `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                                `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                                `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                                `C:real`; `c1:real`;
                                `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`] THEN
          ASM_REWRITE_TAC[]]];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
        ASM_SIMP_TAC[SUBSET];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ns_pf_pp_pr; NS_PF_PP_G_OM; REAL_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_VEC_0]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_EXTEND_ZERO THEN EXISTS_TAC `ns_pf_pp_dset c g` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN EXISTS_TAC `ns_pf_pp_vn c g us c0` THEN
    EXISTS_TAC
     `\lab q. ii * Cx(inv(ns_kfreq (ns69_h c) (ns_lband lab)) *
                ((ns_lnorm c g us lab q dot
                   (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q) **
                    (drop(lift(ns_pf_pp_G c g a lab q)) %
                     (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab q)) -
                  ns_lnormd c g us lab q dot (drop(lift(ns_pf_pp_G c g a lab q)) % th lab q)) *
                 inv(ns_lnorm c g us lab q dot ns_lnorm c g us lab q)))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `Cs:real`; `cs:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `C:real`; `c1:real`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                     `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`;
                     `lab:num#(int#int#int)#bool`] NS_PF_PP_VN) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_PP_PR_LOCAL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_PP_R_WB THEN
      MAP_EVERY EXISTS_TAC [`c0:real`; `Cs:real`; `cs:real`;
                            `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                            `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                            `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                            `C:real`; `c1:real`] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[IN_ELIM_THM; ns_pf_pp_dset] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                   `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                   `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`; `c0:real`;
                   `j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] NS_PF_PP_OFFBOX_JETS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base];
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `j:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
        ASM_SIMP_TAC[SUBSET];
        FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_REWRITE_TAC[]];
      SIMP_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                   `x:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* Z^2-periodicity in the torus slot, for every label.                      *)
let NS_PF_PP_ZPER = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real).
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a
     ==> !lab. (!i. ns_zper (ns_pf_pp_t c g th a lab i)) /\
               ns_zper (ns_pf_pp_pr c g us th a c0 lab)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS) THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
  SUBGOAL_THEN
   `!(p:real^(3,2)finite_sum) w i. ns_zvec w
      ==> ns_pf_pp_t c g th a lab i (ns_tshift w p) = ns_pf_pp_t c g th a lab i p /\
          ns_pf_pp_pr c g us th a c0 lab (ns_tshift w p) = ns_pf_pp_pr c g us th a c0 lab p`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                                   (w:real^2))` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_ZVEC_JPOW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                  `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                  `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`; `c0:real`;
                  `lab:num#(int#int#int)#bool`; `i:num`; `p:real^(3,2)finite_sum`; `w:real^2`]
                 NS_PF_PP_T_DECK) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_zper]);;

(* Vanishing off the transverse support and off the label domain.          *)
let NS_PF_PP_CHIG_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p.
     ~(lift(FST(ns_rpair c g lab (sndcart p))) IN
       closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}))
     ==> (!i. ns_pf_pp_t c g th a lab i p = Cx(&0)) /\ ns_pf_pp_pr c g us th a c0 lab p = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns69g_chig g (FST(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))) = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~(lift(FST(ns_rpair c g lab (sndcart (p:real^(3,2)finite_sum)))) IN
                   closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_pp_t; ns_pf_pp_pr; ns_pf_pp_G; REAL_MUL_RZERO; REAL_MUL_LZERO; COND_ID;
                  COMPLEX_MUL_RZERO]);;

let NS_PF_PP_OFF_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p.
     ~(p IN ns_Edom c g lab)
     ==> (!i. ns_pf_pp_t c g th a lab i p = Cx(&0)) /\ ns_pf_pp_pr c g us th a c0 lab p = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[ns_pf_pp_t; ns_pf_pp_pr]);;

(* Chart-local descent.                                                     *)
let NS_PF_PP_CDESC = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real).
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a
     ==> !lab. lab IN ns_labels c g
               ==> (!i. ns_cdesc c lab (ns_pf_pp_t c g th a lab i)) /\
                   ns_cdesc c lab (ns_pf_pp_pr c g us th a c0 lab)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS) THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `8 <= ns_lband lab` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(p:real^(3,2)finite_sum) n k i.
      ns_lband lab <= n + 2 /\ n <= ns_lband lab + 2 /\ ns_zvec k
      ==> ns_pf_pp_t c g th a lab i
            (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k) p) =
          ns_pf_pp_t c g th a lab i p /\
          ns_pf_pp_pr c g us th a c0 lab
            (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k) p) =
          ns_pf_pp_pr c g us th a c0 lab p`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                       (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_DECK_ZVEC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                  `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                  `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`; `c0:real`;
                  `lab:num#(int#int#int)#bool`; `i:num`; `p:real^(3,2)finite_sum`;
                  `ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k`]
                 NS_PF_PP_T_DECK) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_cdesc]);;

(* The pulse cutoff recovers the cut amplitude.                             *)
let NS_PF_PP_PSI = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real).
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a
     ==> !lab i p. lab IN ns_labels c g
                   ==> Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
                       ns_pf_pp_t c g th a lab i p = ns_pf_pp_camp c g th a lab i p`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PP_CTX_FACTS) THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `i:num`; `p:real^(3,2)finite_sum`] THEN
  DISCH_TAC THEN
  REWRITE_TAC[ns_pf_pp_t; ns_pf_pp_camp; ns_pf_pp_G; ns_pf_cov_bhat] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; COND_ID; COMPLEX_MUL_RZERO] THEN
  ASM_CASES_TAC `sndcart (p:real^(3,2)finite_sum) IN ns_rect c g (ns69g_r0 g) lab` THENL
   [SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
     [REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[NS_PF_CLASSES_CSHELL_LDOM; SUBSET];
        ASM_MESON_TAC[NS_PF_CLASSES_RECT_ORECT; SUBSET]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[VECTOR_MUL_COMPONENT; GSYM CX_MUL; CX_INJ] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VEC_COMPONENT; REAL_MUL_RZERO] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart (p:real^(3,2)finite_sum)`] NS_PF_PP_RECT_OUT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN SIMP_TAC[ns_Edom; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN CONV_TAC REAL_RING);;

print_string "NS_PF_PP_F8_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: the core at one geometry, the eventual generic core          *)
(* NS_PF_PP_CORE (also usable with other slow factors), and the theorem      *)
(* NS_PF_PRIM_PULSE as the instance a = sqrt(cramer)_s, beta = 1/2.          *)
(* ========================================================================= *)

let NS_PF_PP_CORE_FIX = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) beta.
     ns_pf_pp_ctx c g us c0 Cs cs Bf Bl E C c1 th a /\
     ns_wcls c g (ns_lenv c g us) beta (\lab. ns_pf_pp_camp c g th a lab 1)
     ==> (!i. 1 <= i /\ i <= 3
              ==> ns_wcls_cut c g (ns_lenv c g us) beta (\lab q. Cx(&0))) /\
         (!lab p. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                  &0 <= ns_vcoord c g lab (sndcart p) /\
                  ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
                  ==> ns_pulse_eq c g us lab (&1) (ns_pf_pp_t c g th a lab)
                                  (ns_pf_pp_pr c g us th a c0 lab) (\i q. Cx(&0)) p) /\
         (!i. 1 <= i /\ i <= 3
              ==> ns_wcls c g (ns_lenv c g us) beta (\lab. ns_pf_pp_t c g th a lab i)) /\
         ns_wcls c g (ns_lenv c g us) (beta + &1 / &2) (ns_pf_pp_pr c g us th a c0) /\
         (!lab. (!i. ns_zper (ns_pf_pp_t c g th a lab i)) /\
                ns_zper (ns_pf_pp_pr c g us th a c0 lab)) /\
         (!lab p. lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
                  ~(lift(FST(ns_rpair c g lab (sndcart p))) IN
                    closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}))
                  ==> (!i. ns_pf_pp_t c g th a lab i p = Cx(&0)) /\
                      ns_pf_pp_pr c g us th a c0 lab p = Cx(&0)) /\
         (!lab p. lab IN ns_labels c g /\ ~(p IN ns_Edom c g lab)
                  ==> (!i. ns_pf_pp_t c g th a lab i p = Cx(&0)) /\
                      ns_pf_pp_pr c g us th a c0 lab p = Cx(&0)) /\
         (!lab. lab IN ns_labels c g
                ==> (!i. ns_cdesc c lab (ns_pf_pp_t c g th a lab i)) /\
                    ns_cdesc c lab (ns_pf_pp_pr c g us th a c0 lab)) /\
         (!lab i p. lab IN ns_labels c g
                    ==> Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
                        ns_pf_pp_t c g th a lab i p = ns_pf_pp_camp c g th a lab i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NS_PF_PP_ZERO_CUT];
    MP_TAC(SPEC_ALL NS_PF_PP_PULSE) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL NS_PF_PP_T_WCLS) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL NS_PF_PP_PR_WCLS) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL NS_PF_PP_ZPER) THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_PP_CHIG_ZERO THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_PP_OFF_EDOM THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL NS_PF_PP_CDESC) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL NS_PF_PP_PSI) THEN ASM_REWRITE_TAC[]]);;

(* The generic core: eventually in n0, every homogeneous pulse th and every *)
(* slow factor a (a function of the slow point) whose cut amplitude         *)
(* ns_pf_pp_camp has its first component in W_beta give an uncut pulse t    *)
(* and pressure pr satisfying the Proposition 9.1 hypothesis list at m = 1   *)
(* with zero source (the body of ns_pf_s1_p91hyp c g' us beta (&1) f t pr   *)
(* for f = zero, after REWRITE_TAC), and psi t = the cut amplitude.          *)
let NS_PF_PP_CORE = prove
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
                        (!i. 1 <= i /\ i <= 3
                             ==> ns_wcls_cut c g' (ns_lenv c g' us) beta (\lab q. Cx(&0))) /\
                        (!lab p. lab IN ns_labels c g' /\ p IN ns_Ecl c g' lab /\
                                 &0 <= ns_vcoord c g' lab (sndcart p) /\
                                 ns_vcoord c g' lab (sndcart p) <= ns_Ls c g' lab
                                 ==> ns_pulse_eq c g' us lab (&1) (t lab) (pr lab) (\i q. Cx(&0)) p) /\
                        (!i. 1 <= i /\ i <= 3
                             ==> ns_wcls c g' (ns_lenv c g' us) beta (\lab. t lab i)) /\
                        ns_wcls c g' (ns_lenv c g' us) (beta + &1 / &2) pr /\
                        (!lab. (!i. ns_zper (t lab i)) /\ ns_zper (pr lab)) /\
                        (!lab p. lab IN ns_labels c g' /\ p IN ns_Edom c g' lab /\
                                 ~(lift(FST(ns_rpair c g' lab (sndcart p))) IN
                                   closure (IMAGE lift {s:real | ~(ns69g_chig g' s = &0)}))
                                 ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
                        (!lab p. lab IN ns_labels c g' /\ ~(p IN ns_Edom c g' lab)
                                 ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
                        (!lab. lab IN ns_labels c g'
                               ==> (!i. ns_cdesc c lab (t lab i)) /\ ns_cdesc c lab (pr lab)) /\
                        (!lab i p. lab IN ns_labels c g'
                                   ==> Cx(ns69g_psi g' (ns_vcoord c g' lab (sndcart p) / ns_Ls c g' lab)) *
                                       t lab i p = ns_pf_pp_camp c g' th a lab i p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_COV_NCTX_EVENTUALLY) THEN
  ASM_REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "nc")) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PULSE_STRONG) THEN
  ASM_REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `cs:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `N2:num` (LABEL_TAC "st"))))) THEN
  EXISTS_TAC `MAX (ns69g_n0 g) (MAX 8 (MAX N1 N2))` THEN
  REWRITE_TAC[NS_PF_CYCLE_MAX_LE] THEN X_GEN_TAC `n1:num` THEN STRIP_TAC THEN
  REMOVE_THEN "nc" (MP_TAC o SPEC `n1:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c0:real`) THEN
  REMOVE_THEN "st" (MP_TAC o SPEC `n1:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`
    (X_CHOOSE_THEN `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`
      (X_CHOOSE_TAC `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`))) THEN
  MAP_EVERY X_GEN_TAC [`beta:real`; `C:real`; `c1:real`;
                       `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                       `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ns_pf_pp_t c (ns69g_with_n0 g n1) th a`;
                        `ns_pf_pp_pr c (ns69g_with_n0 g n1) us th a c0`] THEN
  MATCH_MP_TAC NS_PF_PP_CORE_FIX THEN
  MAP_EVERY EXISTS_TAC [`Cs:real`; `cs:real`;
                        `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                        `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                        `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                        `C:real`; `c1:real`] THEN
  ASM_REWRITE_TAC[ns_pf_pp_ctx; NS_PF_LABELS_WITH_N0] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SETUP_MONO THEN ASM_REWRITE_TAC[]);;

(* The primary data are the cut amplitude of a = sqrt(cramer)_s.            *)
let NS_PF_PP_W0_CAMP = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab i.
     ns_pf_cov_w0 c g th lab (&1) i =
     ns_pf_pp_camp c g th
       (\lab p. sqrt(ns_cramer (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p)
                               (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2)))
       lab i`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_cov_w0; ns_pf_pp_camp]);;

let NS_PF_PP_SQRTCR_FST = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p q.
     fstcart p = fstcart q
     ==> (\lab p. sqrt(ns_cramer (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p)
                                 (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2))) lab p =
         (\lab p. sqrt(ns_cramer (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p)
                                 (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2))) lab q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_pf_cov_H] THEN ASM_REWRITE_TAC[]);;

let NS_PF_PRIM_PULSE = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
    ==> ns_eventually_g g
          (\g'. !w0. ns_pf_cycle_good c g' us w0
                     ==> ?(t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
                          (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
                           (!lab p. lab IN ns_labels c g' /\ p IN ns_Ecl c g' lab /\
                                    &0 <= ns_vcoord c g' lab (sndcart p) /\
                                    ns_vcoord c g' lab (sndcart p) <= ns_Ls c g' lab
                                    ==> ns_pulse_eq c g' us lab (&1) (t lab) (pr lab)
                                                    (\i q. Cx(&0)) p) /\
                           (!i. 1 <= i /\ i <= 3
                                ==> ns_wcls c g' (ns_lenv c g' us) (&1 / &2) (\lab. t lab i)) /\
                           ns_wcls c g' (ns_lenv c g' us) (&1 / &2 + &1 / &2) pr /\
                           (!lab. (!i. ns_zper (t lab i)) /\ ns_zper (pr lab)) /\
                           (!lab p. lab IN ns_labels c g' /\ p IN ns_Edom c g' lab /\
                                    ~(lift(FST(ns_rpair c g' lab (sndcart p))) IN
                                      closure (IMAGE lift {s:real | ~(ns69g_chig g' s = &0)}))
                                    ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
                           (!lab p. lab IN ns_labels c g' /\ ~(p IN ns_Edom c g' lab)
                                    ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
                           (!lab. lab IN ns_labels c g'
                                  ==> (!i. ns_cdesc c lab (t lab i)) /\ ns_cdesc c lab (pr lab)) /\
                           (!lab i p. lab IN ns_labels c g'
                                      ==> Cx(ns69g_psi g' (ns_vcoord c g' lab (sndcart p) / ns_Ls c g' lab)) *
                                          t lab i p = w0 lab (&1) i p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PP_CORE) THEN
  ASM_REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "core")) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  X_GEN_TAC `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN
  REWRITE_TAC[ns_pf_cycle_good; ns69_cyclable; ns_primary] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "cut") ASSUME_TAC)))))))
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `c1:real`
        (X_CHOOSE_THEN `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`
          STRIP_ASSUME_TAC))))) THEN
  REMOVE_THEN "core" (MP_TAC o SPEC `n1:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`&1 / &2`; `C:real`; `c1:real`;
     `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
     `\lab p. sqrt(ns_cramer (ns_pf_cov_H c (ns69g_with_n0 g n1) th (ns_lband lab) (ns_lbox lab) p)
                             (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2))`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_PP_SQRTCR_FST] THEN
    USE_THEN "cut" (MP_TAC o SPEC `1`) THEN REWRITE_TAC[ARITH] THEN
    ASM_REWRITE_TAC[NS_PF_PP_W0_CAMP] THEN SIMP_TAC[ns_wcls_cut];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`
    (X_CHOOSE_THEN `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                        `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] THEN
  ASM_REWRITE_TAC[NS_PF_PP_W0_CAMP]);;

print_string "NS_PF_PP_F9_LOADED\n";;

