(* ========================================================================= *)
(* Unit ns_pf_cov_bhat: the pulse amplitudes                                 *)
(* bhat = chig(xi) psi(v/L_s) th on the closed rectangles, zero elsewhere    *)
(* (ns_pf_cov_bhat, ns_pf_cov_defs.ml): the product form on E+, smoothness   *)
(* on the lifted chart domain, vanishing of all jets off the rectangle,     *)
(* torus-shift invariance, and the jet bounds C S^b P(v) from the strong    *)
(* homogeneous pulse predicate ns_pf_cov_hpulse.  Used by ns_pf_cov_camp.ml, *)
(* ns_pf_cov_explicit.ml and ns_pf_s2_covexact.ml.                           *)
(*                                                                           *)
(* Fragment b0: support, product form, smoothness, shifts.                   *)
(* ========================================================================= *)

needs "src/ns_pf_cov.ml";;

prioritize_real();;

type_invention_error := true;;

(* The cutoff factor of bhat on the doubled rectangle.                      *)
let ns_pf_ce_cut = new_definition
 `ns_pf_ce_cut (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) (H:real^2) =
    ns69g_chig g (FST(ns_rpair c g lab H)) * ns69g_psi g (ns_vcoord c g lab H / ns_Ls c g lab)`;;

(* Copy of NS_PF_MEANFIX_ITERATED_LOCAL (ns_pf_meanfix.ml), renamed.          *)
let NS_PF_CE_ITERATED_LOCAL = prove
 (`!l (f:real^M->real^N) g s x.
     open s /\ x IN s /\ (!y. y IN s ==> f y = g y)
     ==> iterated_partial l f x = iterated_partial l g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN s ==> iterated_partial l (f:real^M->real^N) y = iterated_partial l g y`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  SPEC_TAC(`l:num list`,`l:num list`) THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[iterated_partial] THEN X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_REWRITE_TAC[]);;

(* Copy of NS_BP_SMOOTH_LOCAL (ns_t46_asm.ml), renamed.                      *)
let NS_PF_CE_SMOOTH_LOCAL = prove
 (`!s (f:real^M->real^N).
     open s /\ (!x. x IN s ==> ?t. open t /\ x IN t /\ t SUBSET s /\ smooth_map_on t f)
     ==> smooth_map_on s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[smooth_map_on]);;

(* The cutoff vanishes on the doubled rectangle outside the closed one.     *)
let NS_PF_CE_CUT_OFF_RECT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2).
     ns_geo_base c g /\ ns_slot_system c g /\
     H IN ns_orect c g (&2 * ns69g_r0 g) lab /\ ~(H IN ns_rect c g (ns69g_r0 g) lab)
     ==> ns_pf_ce_cut c g lab H = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `H IN ns_orect c g (&2 * ns69g_r0 g) lab` THEN REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`;
                `xi:real`; `et:real`; `k:real^2`] NS_PF_COV_RPAIR_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `ns69g_r0 g < abs xi \/ ns69g_r0 g < abs et` MP_TAC THENL
   [UNDISCH_TAC `~(H IN ns_rect c g (ns69g_r0 g) lab)` THEN REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_THEN(MP_TAC o SPECL [`xi:real`; `et:real`; `k:real^2`]) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_ce_cut; REAL_ENTIRE] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[FST] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs xi < ns69g_r0 g` MP_TAC THENL [ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC];
    DISJ2_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`;
                  `xi:real`; `et:real`] NS_PF_COV_VCOORD_RPAIR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs((&1 / &2 + et / (&2 * ns69g_r0 g)) - &1 / &2) < &1 / &3` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_SUB] THEN
    SUBGOAL_THEN `&0 < &2 * ns69g_r0 g` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LT_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC]);;

(* The product form of bhat on the doubled rectangle.                       *)
let NS_PF_CE_BHAT_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab
    (p:real^(3,2)finite_sum).
     ns_geo_base c g /\ ns_slot_system c g /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab
     ==> ns_pf_cov_bhat c g th lab p = ns_pf_ce_cut c g lab (sndcart p) % th lab p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cov_bhat; GSYM ns_pf_ce_cut] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                `sndcart(p:real^(3,2)finite_sum)`] NS_PF_CE_CUT_OFF_RECT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_MUL_LZERO]);;

(* Off the closed rectangle all jets of bhat vanish.                        *)
let NS_PF_CE_BHAT_OFF = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab l
    (p:real^(3,2)finite_sum).
     ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab)
     ==> iterated_partial l (ns_pf_cov_bhat c g th lab) p = vec 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_ITERATED_ZERO_NEAR THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum | sndcart q IN (:real^2) DIFF ns_rect c g (ns69g_r0 g) lab}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_OPEN_SNDCART THEN REWRITE_TAC[GSYM closed; NS_PF_CLASSES_CLOSED_RECT];
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV];
    SIMP_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV; ns_pf_cov_bhat]]);;

(* The support of bhat.                                                      *)
let NS_PF_CE_BHAT_SUPPORT = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab
    (p:real^(3,2)finite_sum).
     ~(ns_pf_cov_bhat c g th lab p = vec 0)
     ==> sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
         ~(ns69g_chig g (FST(ns_rpair c g lab (sndcart p))) = &0) /\
         ~(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab) = &0) /\
         ~(th lab p = vec 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cov_bhat] THEN
  COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_EQ_0; REAL_ENTIRE; DE_MORGAN_THM] THEN
  SIMP_TAC[]);;

(* The cutoff is smooth on the doubled rectangle.                           *)
let NS_PF_CE_CUT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_geo_base c g /\ ns_slot_system c g
     ==> smooth_map_on {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
                       (\p. lift(ns_pf_ce_cut c g lab (sndcart p)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_geo_base] o CONJUNCT1) THEN
  SUBGOAL_THEN `open {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_OPEN_SNDCART THEN REWRITE_TAC[NS_PF_COV_ORECT_OPEN]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_COV_RPAIR_SMOOTH) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_COV_VCOORD_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_pf_ce_cut] THEN
  SUBGOAL_THEN
   `(\p:real^(3,2)finite_sum. lift(ns69g_chig g (FST(ns_rpair c g lab (sndcart p))) *
                                   ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab))) =
    (\p. lift(drop((\p. lift(ns69g_chig g (drop(lift(FST(ns_rpair c g lab (sndcart p))))))) p) *
              drop((\p. lift(ns69g_psi g (drop((\p. lift(inv(ns_Ls c g lab) *
                                                          drop(lift(ns_vcoord c g lab (sndcart p))))) p))))
                   p)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; real_div] THEN REWRITE_TAC[REAL_MUL_SYM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPOSE_1D THEN EXISTS_TAC `(:real^1)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_CMUL THEN ASM_REWRITE_TAC[]);;

(* bhat is smooth on the lifted chart domain.                                *)
let NS_PF_CE_BHAT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     smooth_map_on (ns_Edom c g lab) (th lab)
     ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_pf_cov_bhat c g th lab)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CE_SMOOTH_LOCAL THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `sndcart(x:real^(3,2)finite_sum) IN ns_rect c g (ns69g_r0 g) lab` THENL
   [EXISTS_TAC `ns_Edom c g lab` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; NS_PF_CLASSES_EDOM_LDOM] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\p:real^(3,2)finite_sum. drop(lift(ns_pf_ce_cut c g lab (sndcart p))) %
                                         (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p` THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN CONJ_TAC THENL
     [X_GEN_TAC `p:real^(3,2)finite_sum` THEN REWRITE_TAC[ns_Edom; IN_ELIM_THM; LIFT_DROP] THEN
      STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_CE_BHAT_EDOM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
    ASM_SIMP_TAC[NS_PF_CE_CUT_SMOOTH] THEN REWRITE_TAC[SUBSET; ns_Edom; IN_ELIM_THM] THEN SIMP_TAC[];
    EXISTS_TAC `ns_ldom (ns69_h c) INTER
                {q:real^(3,2)finite_sum | sndcart q IN (:real^2) DIFF ns_rect c g (ns69g_r0 g) lab}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_COV_OPEN_SNDCART THEN
      REWRITE_TAC[GSYM closed; NS_PF_CLASSES_CLOSED_RECT];
      ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_DIFF; IN_UNIV];
      REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\q:real^(3,2)finite_sum. vec 0:real^3` THEN
      REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_COV_OPEN_SNDCART THEN
        REWRITE_TAC[GSYM closed; NS_PF_CLASSES_CLOSED_RECT];
        SIMP_TAC[IN_INTER; IN_ELIM_THM; IN_DIFF; IN_UNIV; ns_pf_cov_bhat]]]]);;

print_string "NS_PF_COV_BHAT_B0A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Deck shifts: H -> H + d with J^(i - i_c) d integral.                      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CE_RPAIR_DSHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) d.
     ns_zvec(ns_Jpow (ns_pf_cov_dl c lab) d)
     ==> ns_rpair c g lab (H + d) = ns_rpair c g lab H`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cov_dl] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_rpair; NS_PF_COV_JPOW_ADD] THEN AP_TERM_TAC THEN ABS_TAC THEN
  ABBREV_TAC `e = ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) d` THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `k - e:real^2`; EXISTS_TAC `k + e:real^2`] THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC VECTOR_ARITH);;

let NS_PF_CE_RECT_DSHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) w lab (H:real^2) d.
     ns_zvec(ns_Jpow (ns_pf_cov_dl c lab) d)
     ==> (H + d IN ns_rect c g w lab <=> H IN ns_rect c g w lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cov_dl] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_rect; IN_ELIM_THM; NS_PF_COV_JPOW_ADD] THEN
  ABBREV_TAC `e = ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) d` THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`xi:real`; `et:real`] THENL
   [EXISTS_TAC `k - e:real^2`; EXISTS_TAC `k + e:real^2`] THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC VECTOR_ARITH);;

let NS_PF_CE_VCOORD_DSHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) d.
     ns_zvec(ns_Jpow (ns_pf_cov_dl c lab) d)
     ==> ns_vcoord c g lab (H + d) = ns_vcoord c g lab H`,
  SIMP_TAC[ns_vcoord; NS_PF_CE_RPAIR_DSHIFT]);;

let NS_PF_CE_CUT_DSHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) d.
     ns_zvec(ns_Jpow (ns_pf_cov_dl c lab) d)
     ==> ns_pf_ce_cut c g lab (H + d) = ns_pf_ce_cut c g lab H`,
  SIMP_TAC[ns_pf_ce_cut; NS_PF_CE_RPAIR_DSHIFT; NS_PF_CE_VCOORD_DSHIFT]);;

(* bhat is invariant under the deck shifts of its label.                     *)
let NS_PF_CE_BHAT_TSHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    lab (p:real^(3,2)finite_sum) d.
     ns_slot_system c g /\ ns_pf_cov_hpulse c g us C c1 th /\ lab IN ns_labels c g /\
     p IN ns_ldom (ns69_h c) /\ ns_zvec(ns_Jpow (ns_pf_cov_dl c lab) d)
     ==> ns_pf_cov_bhat c g th lab (ns_tshift d p) = ns_pf_cov_bhat c g th lab p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_cov_bhat; GSYM ns_pf_ce_cut] THEN
  REWRITE_TAC[ns_tshift; SNDCART_PASTECART] THEN
  ASM_SIMP_TAC[NS_PF_CE_RECT_DSHIFT; NS_PF_CE_CUT_DSHIFT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
  DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; PASTECART_FST_SND] THEN
  ASM_SIMP_TAC[NS_PF_CE_VCOORD_DSHIFT] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
  REWRITE_TAC[ns_Edom; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[NS_PF_CE_RECT_DSHIFT]);;

print_string "NS_PF_COV_BHAT_B0_LOADED\n";;

(* ========================================================================= *)
(* Fragment b1: uniform jets of the cutoff chig(xi) psi(v/L_s) (locally an  *)
(* affine function of the torus variable, with slopes at most 2 6^d,        *)
(* d = i - i_c <= 2), and the jet bound of bhat from ns_pf_cov_hpulse.       *)
(* ========================================================================= *)

(* Jets of a compactly supported smooth function of one variable.          *)
let NS_PF_CE_1D_JET = prove
 (`!(phi:real->real) R l.
     smooth_map_on (:real^1) (lift o phi o drop) /\ (!s. ~(phi s = &0) ==> abs s <= R)
     ==> ?B. !x. norm(iterated_partial l (lift o phi o drop) x) <= B`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(iterated_partial l (lift o phi o drop)) continuous_on cball(vec 0:real^1,abs R + &1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN
    ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`iterated_partial l (lift o phi o drop):real^1->real^1`;
                 `cball(vec 0:real^1,abs R + &1)`] COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[COMPACT_CBALL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN EXISTS_TAC `abs B` THEN X_GEN_TAC `x:real^1` THEN
  ASM_CASES_TAC `(x:real^1) IN cball(vec 0,abs R + &1)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:real^1`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `iterated_partial l (lift o phi o drop) (x:real^1) = vec 0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_ITERATED_ZERO_NEAR THEN
    EXISTS_TAC `(:real^1) DIFF cball(vec 0,abs R)` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_DIFF THEN REWRITE_TAC[OPEN_UNIV; CLOSED_CBALL];
      UNDISCH_TAC `~((x:real^1) IN cball(vec 0,abs R + &1))` THEN
      REWRITE_TAC[IN_DIFF; IN_UNIV; IN_CBALL_0] THEN REAL_ARITH_TAC;
      X_GEN_TAC `y:real^1` THEN REWRITE_TAC[IN_DIFF; IN_UNIV; IN_CBALL_0; o_THM; NORM_1] THEN
      DISCH_TAC THEN REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      SUBGOAL_THEN `abs(drop y) <= R` MP_TAC THENL [ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC]];
    REWRITE_TAC[NORM_0; REAL_ABS_POS]]);;

let NS_PF_CE_1D_JETS = prove
 (`!(phi:real->real) R m.
     smooth_map_on (:real^1) (lift o phi o drop) /\ (!s. ~(phi s = &0) ==> abs s <= R)
     ==> ?B. &0 <= B /\
             !l x. ALL (\i. 1 <= i /\ i <= dimindex(:1)) l /\ LENGTH l <= m
                   ==> norm(iterated_partial l (lift o phi o drop) x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\(l:num list) (C:real) (b:num). !x:real^1.
                    norm(iterated_partial l (lift o phi o drop) x) <= C`;
                 `{l:num list | ALL (\i. 1 <= i /\ i <= dimindex(:1)) l /\ LENGTH l <= m}`]
    NS_PF_CLASSES_FINITE_MERGE) THEN
  REWRITE_TAC[NS_PF_CLASSES_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_MESON_TAC[REAL_LE_TRANS];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CE_1D_JET THEN EXISTS_TAC `R:real` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `C:real` THEN ASM_SIMP_TAC[]]);;

(* Slopes of J^d on the torus coordinates of a basis vector.                 *)
let NS_PF_CE_JPOW_SND_BASIS = prove
 (`!d i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)
     ==> abs((ns_Jpow d (sndcart(basis i:real^(3,2)finite_sum)))$1) <= &6 pow d * &1 /\
         abs((ns_Jpow d (sndcart(basis i:real^(3,2)finite_sum)))$2) <= &6 pow d * &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_COV_JPOW_BOUND THEN
  SUBGOAL_THEN `norm(sndcart(basis i:real^(3,2)finite_sum)) <= &1` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `norm(basis i:real^(3,2)finite_sum)` THEN REWRITE_TAC[NORM_SNDCART] THEN
    ASM_SIMP_TAC[NORM_BASIS; REAL_LE_REFL];
    MESON_TAC[COMPONENT_LE_NORM; REAL_LE_TRANS]]);;

(* The linear parts of the rectangle coordinates.                            *)
let NS_PF_CE_CA_LINEAR = prove
 (`!d. linear (\q:real^(3,2)finite_sum. lift(ns_pf_cov_ca(ns_Jpow d (sndcart q)))) /\
       linear (\q:real^(3,2)finite_sum. lift(ns_pf_cov_cb(ns_Jpow d (sndcart q))))`,
  GEN_TAC THEN REWRITE_TAC[linear; SNDCART_ADD; SNDCART_CMUL; NS_PF_COV_JPOW_ADD; NS_PF_COV_JPOW_CMUL;
                           NS_PF_COV_CACB_LINEAR; LIFT_ADD; LIFT_CMUL]);;

let NS_PF_CE_CA_SLOPE = prove
 (`!d i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)
     ==> norm(lift(ns_pf_cov_ca(ns_Jpow d (sndcart(basis i:real^(3,2)finite_sum))))) <= &2 * &6 pow d /\
         norm(lift(ns_pf_cov_cb(ns_Jpow d (sndcart(basis i:real^(3,2)finite_sum))))) <= &2 * &6 pow d`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CE_JPOW_SND_BASIS) THEN
  DISCH_THEN(MP_TAC o SPEC `d:num`) THEN
  MP_TAC(SPEC `ns_Jpow d (sndcart(basis i:real^(3,2)finite_sum))` NS_PF_COV_CACB_BOUND) THEN
  REAL_ARITH_TAC);;

(* Jets of the rectangle coordinates: locally affine with bounded slopes.   *)
let NS_PF_CE_XI_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab l (p:real^(3,2)finite_sum).
     ns_slot_system c g /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ ~(l = [])
     ==> norm(iterated_partial l (\q. lift(FST(ns_rpair c g lab (sndcart q)))) p)
           <= &2 * &6 pow (ns_pf_cov_dl c lab)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                `sndcart(p:real^(3,2)finite_sum)`] NS_PF_COV_RPAIR_LOCAL) THEN
  ASM_REWRITE_TAC[GSYM ns_pf_cov_dl] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `d = ns_pf_cov_dl c lab` THEN
  ABBREV_TAC `H0 = sndcart(p:real^(3,2)finite_sum)` THEN
  SUBGOAL_THEN
   `iterated_partial l (\q. lift(FST(ns_rpair c g lab (sndcart q)))) (p:real^(3,2)finite_sum) =
    iterated_partial l (\q. (\q:real^(3,2)finite_sum. lift(ns_pf_cov_ca(ns_Jpow d (sndcart q)))) q +
                            lift(FST(ns_rpair c g lab H0) - ns_pf_cov_ca(ns_Jpow d H0))) p`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_CE_ITERATED_LOCAL THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | sndcart q IN ball(H0,e)}` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_OPEN_SNDCART THEN REWRITE_TAC[OPEN_BALL];
      ASM_REWRITE_TAC[IN_ELIM_THM; CENTRE_IN_BALL];
      X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM; IN_BALL; dist] THEN
      ONCE_REWRITE_TAC[NORM_SUB] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[GSYM LIFT_ADD; LIFT_EQ] THEN
      MP_TAC(ISPECL [`ns_Jpow d`; `sndcart(q:real^(3,2)finite_sum)`; `H0:real^2`] LINEAR_SUB) THEN
      REWRITE_TAC[NS_PF_COV_JPOW_LINEAR] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ns_pf_cov_ca; VECTOR_SUB_COMPONENT] THEN
      SUBGOAL_THEN `~(&1 + ns_bg pow 2 = &0)` MP_TAC THENL
       [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_AFFINE_JETS THEN ASM_REWRITE_TAC[NS_PF_CE_CA_LINEAR] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_PF_CE_CA_SLOPE];
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_POW_LE THEN
    REAL_ARITH_TAC]);;

let NS_PF_CE_V_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab l (p:real^(3,2)finite_sum).
     ns_slot_system c g /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ ~(l = [])
     ==> norm(iterated_partial l (\q. lift(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab)) p)
           <= &6 pow (ns_pf_cov_dl c lab) / ns69g_r0 g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                `sndcart(p:real^(3,2)finite_sum)`] NS_PF_COV_ORECT_LOCAL) THEN
  ASM_REWRITE_TAC[GSYM ns_pf_cov_dl] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `d = ns_pf_cov_dl c lab` THEN
  ABBREV_TAC `H0 = sndcart(p:real^(3,2)finite_sum)` THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (\q. lift(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab)) (p:real^(3,2)finite_sum) =
    iterated_partial l (\q. (\q:real^(3,2)finite_sum.
                               inv(&2 * ns69g_r0 g) % lift(ns_pf_cov_cb(ns_Jpow d (sndcart q)))) q +
                            lift(ns_vcoord c g lab H0 / ns_Ls c g lab -
                                 inv(&2 * ns69g_r0 g) * ns_pf_cov_cb(ns_Jpow d H0))) p`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_CE_ITERATED_LOCAL THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | sndcart q IN ball(H0,e)}` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_OPEN_SNDCART THEN REWRITE_TAC[OPEN_BALL];
      ASM_REWRITE_TAC[IN_ELIM_THM; CENTRE_IN_BALL];
      X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM; IN_BALL; dist] THEN
      ONCE_REWRITE_TAC[NORM_SUB] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD; LIFT_EQ] THEN
      MP_TAC(ISPECL [`ns_Jpow d`; `sndcart(q:real^(3,2)finite_sum)`; `H0:real^2`] LINEAR_SUB) THEN
      REWRITE_TAC[NS_PF_COV_JPOW_LINEAR] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ns_pf_cov_cb; VECTOR_SUB_COMPONENT; ns_Ls] THEN
      SUBGOAL_THEN `~(&1 + ns_bg pow 2 = &0)` MP_TAC THENL
       [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&0 < ns69g_r0 g` THEN
      UNDISCH_TAC `&0 < ns_cband (ns69_h c) (ns_lband lab)` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_AFFINE_JETS THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LINEAR_COMPOSE_CMUL THEN REWRITE_TAC[NS_PF_CE_CA_LINEAR];
    REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL] THEN
    SUBGOAL_THEN `abs(inv(&2 * ns69g_r0 g)) = inv(&2 * ns69g_r0 g)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_INV] THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`d:num`; `i:num`] NS_PF_CE_CA_SLOPE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&6 pow d / ns69g_r0 g = inv(&2 * ns69g_r0 g) * (&2 * &6 pow d)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < ns69g_r0 g` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE; REAL_POS]]);;

print_string "NS_PF_COV_BHAT_B1A_LOADED\n";;

(* The two factors of the cutoff are smooth on the doubled rectangle.       *)
let NS_PF_CE_CUT_FACTORS_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_geo_base c g /\ ns_slot_system c g
     ==> smooth_map_on {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
                       (\q. lift(ns69g_chig g (FST(ns_rpair c g lab (sndcart q))))) /\
         smooth_map_on {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
                       (\q. lift(ns69g_psi g (ns_vcoord c g lab (sndcart q) / ns_Ls c g lab)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_geo_base] o CONJUNCT1) THEN
  SUBGOAL_THEN `open {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_OPEN_SNDCART THEN REWRITE_TAC[NS_PF_COV_ORECT_OPEN]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_COV_RPAIR_SMOOTH) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_COV_VCOORD_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `(\q:real^(3,2)finite_sum. lift(ns69g_chig g (FST(ns_rpair c g lab (sndcart q))))) =
                  (\q. lift(ns69g_chig g (drop((\q. lift(FST(ns_rpair c g lab (sndcart q)))) q))))`
    SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC];
    SUBGOAL_THEN `(\q:real^(3,2)finite_sum. lift(ns69g_psi g (ns_vcoord c g lab (sndcart q) / ns_Ls c g lab))) =
                  (\q. lift(ns69g_psi g (drop((\q. lift(inv(ns_Ls c g lab) *
                                                       drop(lift(ns_vcoord c g lab (sndcart q))))) q))))`
    SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP; real_div; REAL_MUL_SYM]; ALL_TAC]] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPOSE_1D THEN EXISTS_TAC `(:real^1)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_CMUL THEN ASM_REWRITE_TAC[]);;

(* Uniform jets of the transverse factor chig(xi).                           *)
let NS_PF_CE_CHIG_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) m.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g
     ==> ?K. &0 <= K /\
             !lab l (p:real^(3,2)finite_sum).
                       6 <= ns_lband lab /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
                       ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ LENGTH l <= m
                       ==> norm(iterated_partial l
                                  (\q. lift(ns69g_chig g (FST(ns_rpair c g lab (sndcart q))))) p) <= K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_geo_base c g`) THEN REWRITE_TAC[ns_geo_base] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s. ~(ns69g_chig g s = &0) ==> abs s <= ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN MESON_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69g_chig g`; `ns69g_r0 g`; `m:num`] NS_PF_CE_1D_JETS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `m:num` (INST_TYPE [`:(3,2)finite_sum`,`:M`; `:1`,`:K`; `:1`,`:N`]
                         NS_PF_COV_JET_COMPOSE_AT)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jc"))) THEN
  EXISTS_TAC `C * A1 * (&1 + &72) pow m` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 * &6 pow ns_pf_cov_dl c lab <= &72` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`] NS_PF_COV_DL_LE2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&6 pow ns_pf_cov_dl c lab <= &6 pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `O = {q:real^(3,2)finite_sum | sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
  SUBGOAL_THEN `open (O:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN MATCH_MP_TAC NS_PF_COV_OPEN_SNDCART THEN REWRITE_TAC[NS_PF_COV_ORECT_OPEN];
    ALL_TAC] THEN
  USE_THEN "jc" (MP_TAC o ISPECL
    [`O:real^(3,2)finite_sum->bool`; `(:real^1)`;
     `\q:real^(3,2)finite_sum. lift(FST(ns_rpair c g lab (sndcart q)))`;
     `lift o ns69g_chig g o drop`; `\x:real^(3,2)finite_sum. A1:real`; `&72`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "O" THEN MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`]
        NS_PF_COV_RPAIR_SMOOTH) THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`l':num list`; `x:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS `&2 * &6 pow ns_pf_cov_dl c lab` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_CE_XI_JETS THEN UNDISCH_TAC `(x:real^(3,2)finite_sum) IN O` THEN
      EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `p:real^(3,2)finite_sum`]) THEN
  ANTS_TAC THENL [EXPAND_TAC "O" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  BETA_TAC THEN MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= x ==> b <= x`) THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]);;

(* Uniform jets of the pulse factor psi(v / L_s).                            *)
let NS_PF_CE_PSI_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) m.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g
     ==> ?K. &0 <= K /\
             !lab l (p:real^(3,2)finite_sum).
                       6 <= ns_lband lab /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
                       ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ LENGTH l <= m
                       ==> norm(iterated_partial l
                                  (\q. lift(ns69g_psi g (ns_vcoord c g lab (sndcart q) / ns_Ls c g lab))) p)
                           <= K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_geo_base c g`) THEN REWRITE_TAC[ns_geo_base] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `!s. ~(ns69g_psi g s = &0) ==> abs s <= &1` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN STRIP_TAC THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs(t - &1 / &2) < &1 / &3` MP_TAC THENL [ASM_MESON_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69g_psi g`; `&1`; `m:num`] NS_PF_CE_1D_JETS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A2:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `m:num` (INST_TYPE [`:(3,2)finite_sum`,`:M`; `:1`,`:K`; `:1`,`:N`]
                         NS_PF_COV_JET_COMPOSE_AT)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jc"))) THEN
  EXISTS_TAC `C * A2 * (&1 + &36 / ns69g_r0 g) pow m` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&6 pow ns_pf_cov_dl c lab / ns69g_r0 g <= &36 / ns69g_r0 g` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`] NS_PF_COV_DL_LE2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
    SUBGOAL_THEN `&6 pow ns_pf_cov_dl c lab <= &6 pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `O = {q:real^(3,2)finite_sum | sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
  SUBGOAL_THEN `open (O:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN MATCH_MP_TAC NS_PF_COV_OPEN_SNDCART THEN REWRITE_TAC[NS_PF_COV_ORECT_OPEN];
    ALL_TAC] THEN
  USE_THEN "jc" (MP_TAC o ISPECL
    [`O:real^(3,2)finite_sum->bool`; `(:real^1)`;
     `\q:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab)`;
     `lift o ns69g_psi g o drop`; `\x:real^(3,2)finite_sum. A2:real`; `&36 / ns69g_r0 g`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "O" THEN
      SUBGOAL_THEN `(\q:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab)) =
                    (\q. lift(inv(ns_Ls c g lab) * drop(lift(ns_vcoord c g lab (sndcart q)))))`
      SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP; real_div; REAL_MUL_SYM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_CMUL THEN
      ASM_SIMP_TAC[NS_PF_COV_VCOORD_SMOOTH; NS_PF_COV_OPEN_SNDCART; NS_PF_COV_ORECT_OPEN];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`l':num list`; `x:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS `&6 pow ns_pf_cov_dl c lab / ns69g_r0 g` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_CE_V_JETS THEN UNDISCH_TAC `(x:real^(3,2)finite_sum) IN O` THEN
      EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `p:real^(3,2)finite_sum`]) THEN
  ANTS_TAC THENL [EXPAND_TAC "O" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  BETA_TAC THEN MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= x ==> b <= x`) THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]);;

(* Uniform jets of the cutoff chig(xi) psi(v / L_s).                          *)
let NS_PF_CE_CUT_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) m.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g
     ==> ?K. &0 <= K /\
             !lab l (p:real^(3,2)finite_sum).
                6 <= ns_lband lab /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
                ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ LENGTH l <= m
                ==> norm(iterated_partial l (\q. lift(ns_pf_ce_cut c g lab (sndcart q))) p) <= K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `m:num`] NS_PF_CE_CHIG_JETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "k1"))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `m:num`] NS_PF_CE_PSI_JETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "k2"))) THEN
  EXISTS_TAC `&2 pow m * &1 * K1 * K2` THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {q:real^(3,2)finite_sum | sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab} /\
                (p:real^(3,2)finite_sum) IN
                {q:real^(3,2)finite_sum | sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_OPEN_SNDCART THEN REWRITE_TAC[NS_PF_COV_ORECT_OPEN];
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `\u:real^1 v:real^1. drop u % v`; `&1`;
                 `{q:real^(3,2)finite_sum | sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab}`;
                 `p:real^(3,2)finite_sum`] NS_PF_CLASSES_LEIBNIZ_AT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BILINEAR_DROP_MUL; REAL_POS; NORM_MUL; GSYM NORM_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPECL
    [`\q:real^(3,2)finite_sum. lift(ns69g_chig g (FST(ns_rpair c g lab (sndcart q))))`;
     `\q:real^(3,2)finite_sum. lift(ns69g_psi g (ns_vcoord c g lab (sndcart q) / ns_Ls c g lab))`;
     `K1:real`; `K2:real`]) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`]
      NS_PF_CE_CUT_FACTORS_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    X_GEN_TAC `l':num list` THEN STRIP_TAC THENL
     [USE_THEN "k1" MATCH_MP_TAC; USE_THEN "k2" MATCH_MP_TAC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= x ==> b <= x`) THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; ns_pf_ce_cut; LIFT_CMUL]);;

print_string "NS_PF_COV_BHAT_B1B_LOADED\n";;

let NS_PF_CE_WB_ARITH = prove
 (`!C a b P. &0 <= a /\ a <= b /\ &0 <= P ==> C * a * P <= abs C * b * P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[] THEN TRANS_TAC REAL_LE_TRANS `abs C * a` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

(* The jets of the strong homogeneous pulses in the weighted form.           *)
let NS_PF_CE_TH_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us C c1 th
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (&0) th`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_wbound; NS_PF_CLASSES_DIM5; IN_ELIM_THM] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C':real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "hb"))) THEN
  MAP_EVERY EXISTS_TAC [`abs C'`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) /\
                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_VCOORD THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Ecl c g lab` THEN SIMP_TAC[ns_Ecl; IN_ELIM_THM];
    ALL_TAC] THEN
  REMOVE_THEN "hb" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[RPOW_0; REAL_MUL_LID] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_bS (ns_lband lab)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS; REAL_LE_POW_2]; ALL_TAC] THEN
  DISCH_TAC THEN TRANS_TAC REAL_LE_TRANS
   `C' * ns_bS (ns_lband lab) pow b *
    ns_lenv c g us lab (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CE_WB_ARITH THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE; NS_PF_COV_LENV_POS] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[]);;

(* The jets of bhat: C S^b P(v) on the doubled slow box.                     *)
let NS_PF_CE_BHAT_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3).
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_pf_cov_hpulse c g us C c1 th
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (&0)
                   (ns_pf_cov_bhat c g th)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  ABBREV_TAC `s = \lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                          p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)}` THEN
  SUBGOAL_THEN `!lab (p:real^(3,2)finite_sum). p IN s lab
                ==> lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                    6 <= ns_lband lab /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab`
  (LABEL_TAC "mem") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `lab IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN
      UNDISCH_TAC `6 <= ns69g_n0 g` THEN ARITH_TAC;
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Ecl c g lab` THEN SIMP_TAC[ns_Ecl; IN_ELIM_THM]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
  MAP_EVERY EXISTS_TAC
   [`\lab:num#(int#int#int)#bool. ns_Edom c g lab`;
    `\lab (p:real^(3,2)finite_sum). drop(lift(ns_pf_ce_cut c g lab (sndcart p))) %
                                     (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "mem" (fun th -> STRIP_ASSUME_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] th)
          (ASSUME `(p:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN REWRITE_TAC[ns_Edom; IN_ELIM_THM; LIFT_DROP] THEN
      STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_CE_BHAT_EDOM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
    `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}`;
    `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_shelld c`;
    `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`;
    `\lab (p:real^(3,2)finite_sum). ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
    `&0`; `&0`;
    `\lab (p:real^(3,2)finite_sum). lift(ns_pf_ce_cut c g lab (sndcart p))`;
    `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] NS_PF_CLASSES_WB_DROPMUL) THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_ADD_LID; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN COND_CASES_TAC THEN
    REWRITE_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THENL
     [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        USE_THEN "mem" (fun th -> STRIP_ASSUME_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] th)
          (ASSUME `(p:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
        EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
        ASM_SIMP_TAC[NS_PF_CE_CUT_SMOOTH] THEN REWRITE_TAC[SUBSET; ns_Edom; IN_ELIM_THM] THEN SIMP_TAC[];
        UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
        DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[SUBSET; NOT_IN_EMPTY] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "mem" (fun th -> STRIP_ASSUME_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] th)
          (ASSUME `(p:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN
      ASM_MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "mem" (fun th -> STRIP_ASSUME_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] th)
          (ASSUME `(p:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN
    ASM_SIMP_TAC[REAL_POS; NS_PF_COV_LENV_POS; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC NS_PF_CLASSES_GROWTH THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `6 <= ns_lband lab` THEN ARITH_TAC;
    GEN_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    MATCH_MP_TAC NS_PF_CLASSES_WB_OF_UNIFORM THEN X_GEN_TAC `m:num` THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `m:num`] NS_PF_CE_CUT_JETS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `K:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kk"))) THEN
    MAP_EVERY EXISTS_TAC [`K:real`; `0`] THEN
    MAP_EVERY X_GEN_TAC [`l:num list`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
    STRIP_TAC THEN REWRITE_TAC[real_pow; RPOW_0; REAL_MUL_RID] THEN
    USE_THEN "mem" (fun th -> STRIP_ASSUME_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] th)
          (ASSUME `(p:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN
    USE_THEN "kk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "s" THEN MATCH_MP_TAC NS_PF_CE_TH_WB THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`] THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_COV_BHAT_B1_LOADED\n";;

