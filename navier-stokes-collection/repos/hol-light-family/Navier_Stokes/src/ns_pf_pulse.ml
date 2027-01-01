(* ========================================================================= *)
(* File ns_pf_pulse.ml: Proposition 7.2 of the paper (eventual solvability   *)
(* of the forced pulse problem).  Builds on ns_pf_pulse_l74.ml (Lemma 7.4,   *)
(* Corollary 7.3, the projected tangent ODE and all generic layers).  Helper *)
(* names NS_PF_PULSE_, constants ns_pf_pulse_.                               *)
(* ========================================================================= *)

needs "src/ns_pf_pulse_l74.ml";;

prioritize_real();;

type_invention_error := true;;

(* f16: envelope decay and the forced pulse problem. *)
(* ------------------------------------------------------------------------- *)
(* The envelope decays away from the midpoint of the pulse window.           *)
(* NS_PF_PULSE_LRATE_EQ and NS_PF_PULSE_LSLOPE_SQ are copied, renamed, from *)
(* NS_PF_CORE_LRATE_EQ and NS_PF_CORE_LSLOPE_SQ of ns_pf_cycle_core.ml.     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_PULSE_LRATE_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < ns69_h c /\ &0 < ns_llam0 c g lab
     ==> ns_lrate c g us lab v =
         ns_llam0 c g lab *
         (inv(sqrt(&1 + ns_lslope c g us lab v pow 2)) -
          (&1 + ns_lslope c g us lab v pow 2) /
          ((&1 + us pow 2) * sqrt(&1 + us pow 2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_lrate; ns_lBs] THEN
  ABBREV_TAC `ep = ns_beps (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `kk = ns_kfreq (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `L = ns_llam0 c g lab` THEN
  SUBGOAL_THEN `&0 < ep` ASSUME_TAC THENL
   [EXPAND_TAC "ep" THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < kk` ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN REWRITE_TAC[ns_kfreq] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `--(ep rpow --(&1 / &2))` FLOOR) THEN
    SUBGOAL_THEN `&0 < ep rpow --(&1 / &2)` MP_TAC THENL
     [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + us pow 2) rpow (&3 / &2) = (&1 + us pow 2) * sqrt(&1 + us pow 2)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&3 / &2 = &1 + &1 / &2`] THEN
    ASM_SIMP_TAC[RPOW_ADD; RPOW_SQRT; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[REAL_ARITH `&1 = &(1:num)`; RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&1 + us pow 2) * sqrt(&1 + us pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN
    SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(L / (ep * kk pow 2 * (&1 + us pow 2) * sqrt(&1 + us pow 2))) pow 2 =
                L / (ep * kk pow 2 * (&1 + us pow 2) * sqrt(&1 + us pow 2))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE] THEN
    UNDISCH_TAC `&0 < (&1 + us pow 2) * sqrt(&1 + us pow 2)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&1 + ns_lslope c g us lab v pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC(SPEC `ns_lslope c g us lab v` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&1 + us pow 2) /\ &0 < &1 + us pow 2` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_POS_LT];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN
  MAP_EVERY UNDISCH_TAC [`&0 < ep`; `&0 < kk`; `&0 < sqrt(&1 + ns_lslope c g us lab v pow 2)`;
                         `&0 < sqrt(&1 + us pow 2)`; `&0 < &1 + us pow 2`] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_PULSE_LSLOPE_SQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     ns_lslope c g us lab v pow 2 = (us / &2 + us * v / ns_Ls c g lab) pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_lslope; ns_lsign] THEN COND_CASES_TAC THEN REAL_ARITH_TAC);;
(* ========================================================================= *)
(* The forced pulse problem: a real source field Fs, its normal projection    *)
(* Q = proj_n Fs, the frame system z' = M2(mm) z - Bl Q with zero base data,  *)
(* and the forced pulse tf = Bf (z o psi) on the label domain.               *)
(* ========================================================================= *)

let ns_pf_pulse_qproj = new_definition
 `ns_pf_pulse_qproj (c:ns69ctx) (g:ns69geo) us lab (Fs:real^(3,2)finite_sum->real^3) p =
    Fs p - ((ns_lnorm c g us lab p dot Fs p) / (ns_lnorm c g us lab p dot ns_lnorm c g us lab p)) %
          ns_lnorm c g us lab p`;;

let NS_PF_PULSE_QPROJ_NORMAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab Fs p.
     ~(ns_lnorm c g us lab p dot ns_lnorm c g us lab p = &0)
     ==> ns_lnorm c g us lab p dot ns_pf_pulse_qproj c g us lab Fs p = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_pulse_qproj; DOT_RSUB; DOT_RMUL] THEN
  UNDISCH_TAC `~(ns_lnorm c g us lab p dot ns_lnorm c g us lab p = &0)` THEN CONV_TAC REAL_FIELD);;

let NS_PF_PULSE_QPROJ_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (Fs:real^(3,2)finite_sum->real^3) s.
     open s /\ smooth_map_on s Fs /\ smooth_map_on s (ns_lnorm c g us lab) /\
     (!p. p IN s ==> ~(ns_lnorm c g us lab p dot ns_lnorm c g us lab p = &0))
     ==> smooth_map_on s (ns_pf_pulse_qproj c g us lab Fs)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_pf_pulse_qproj c g us lab Fs =
    (\p. Fs p - drop(lift((ns_lnorm c g us lab p dot Fs p) /
                         (ns_lnorm c g us lab p dot ns_lnorm c g us lab p))) % ns_lnorm c g us lab p)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_pulse_qproj; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MP_TAC(ISPECL [`s:real^(3,2)finite_sum->bool`;
                 `\p. lift(ns_lnorm c g us lab p dot (Fs:real^(3,2)finite_sum->real^3) p)`;
                 `\p. lift(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)`] SMOOTH_MAP_ON_LIFT_DIV) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[ETA_AX]);;

let ns_pf_pulse_zsolf = new_definition
 `ns_pf_pulse_zsolf (c:ns69ctx) (g:ns69geo) us
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab mm
    (Q:real^(3,2)finite_sum->real^3) (z:real^((3,2)finite_sum,1)finite_sum->real^2) <=>
    smooth_map_on (ns_pf_pulse_W c g lab) z /\
    (!y. y IN ns_pf_pulse_W c g lab
         ==> partial_derivative (dimindex(:(3,2)finite_sum) + 1) z y =
             ns_pf_pulse_M2 c g us E lab mm y ** z y -
             Bl lab (ns_pf_pulse_phi c lab y) ** Q (ns_pf_pulse_phi c lab y)) /\
    (!y. y IN ns_pf_pulse_W c g lab /\ drop(sndcart y) = &0 ==> z y = vec 0)`;;

let NS_PF_PULSE_ZSOLF_EXISTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab mm (Q:real^(3,2)finite_sum->real^3).
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ open(ns_Edom c g lab) /\
     smooth_map_on (ns_Edom c g lab) Q
     ==> ?z. ns_pf_pulse_zsolf c g us Bl E lab mm Q z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_pulse_M2 c g us E lab mm`;
                 `\y. --((Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2) lab
                           (ns_pf_pulse_phi c lab y) ** (Q:real^(3,2)finite_sum->real^3) (ns_pf_pulse_phi c lab y))`;
                 `(\y. vec 0):real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `ns_pf_pulse_W c g lab`; `&0`] NS_PF_PULSE_PARAM_ODE_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_PULSE_W_STAR; SMOOTH_MAP_ON_CONST; PARTIAL_DERIVATIVE_CONST] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_M2_SMOOTH THEN ASM_REWRITE_TAC[NS_PF_PULSE_PHI_IN_EDOM];
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_NEG_OPEN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                     `ns_pf_pulse_W c g lab`;
                     `\p. lift((Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2) lab p$i$j)`]
             NS_PF_PULSE_COMPOSE_PHI_SMOOTH) THEN
      ASM_SIMP_TAC[NS_PF_PULSE_PHI_IN_EDOM];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                     `ns_pf_pulse_W c g lab`; `Q:real^(3,2)finite_sum->real^3`]
             NS_PF_PULSE_COMPOSE_PHI_SMOOTH) THEN
      ASM_SIMP_TAC[NS_PF_PULSE_PHI_IN_EDOM]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_pulse_zsolf; VECTOR_ARITH `x + --y:real^N = x - y`] THEN MESON_TAC[]);;
let NS_PF_PULSE_TH_SMOOTH_W = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     smooth_map_on (ns_pf_pulse_W c g lab) (zf lab)
     ==> smooth_map_on (ns_Edom c g lab) (ns_pf_pulse_th c g Bf zf lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_pulse_th c g Bf zf lab =
    (\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab
           (ns_pf_pulse_phi c lab y) **
         (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y) o
    ns_pf_pulse_psi c g lab`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pf_pulse_th; NS_PF_PULSE_PHI_PSI]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_pf_pulse_W c g lab` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_PULSE_PSI_IN_W THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
    ASM_SIMP_TAC[NS_PF_PULSE_PSI_SMOOTH] THEN
    REWRITE_TAC[SUBSET; ns_Edom; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC NS_PF_PULSE_THETA_SMOOTH THEN ASM_SIMP_TAC[ETA_AX]]);;

let ns_pf_pulse_tf = new_definition
 `ns_pf_pulse_tf (c:ns69ctx) (g:ns69geo)
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2)
    (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    if p IN ns_Edom c g lab then Bf lab p ** zf lab (ns_pf_pulse_psi c g lab p) else vec 0`;;

let NS_PF_PULSE_TF_EQ_TH = prove
 (`!(c:ns69ctx) (g:ns69geo) Bf zf lab p.
     p IN ns_Edom c g lab ==> ns_pf_pulse_tf c g Bf zf lab p = ns_pf_pulse_th c g Bf zf lab p`,
  SIMP_TAC[ns_pf_pulse_tf; ns_pf_pulse_th]);;

let NS_PF_PULSE_TF_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf mm (Q:real^(3,2)finite_sum->real^3).
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm Q (zf lab)
     ==> smooth_map_on (ns_Edom c g lab) (ns_pf_pulse_tf c g Bf zf lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_zsolf] THEN STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `ns_pf_pulse_th c g Bf zf lab` THEN
  ASM_SIMP_TAC[NS_PF_PULSE_TF_EQ_TH] THEN
  MATCH_MP_TAC NS_PF_PULSE_TH_SMOOTH_W THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`;
                        `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                        `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_PULSE_TDIR_LOCAL = prove
 (`!(v:real^2) (G:real^(3,2)finite_sum->real^N) G' s p.
     open s /\ p IN s /\ (!q. q IN s ==> G q = G' q) ==> ns_tdir v G p = ns_tdir v G' p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_tdir] THEN BINOP_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_PULSE_TF_ODE = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf mm (Q:real^(3,2)finite_sum->real^3) p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm Q (zf lab) /\
     (!p. p IN ns_Edom c g lab ==> ns_lnorm c g us lab p dot Q p = &0) /\
     p IN ns_Edom c g lab
     ==> ns_cfac (ns69_h c) (ns_lband lab) % ns_tdir ns_vt (ns_pf_pulse_tf c g Bf zf lab) p =
         ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
                 (ns_lnorm c g us lab p) (ns_lnormd c g us lab p) ** ns_pf_pulse_tf c g Bf zf lab p -
         (mm * ns_ldamp c g us lab p) % ns_pf_pulse_tf c g Bf zf lab p - Q p /\
         ns_lnorm c g us lab p dot ns_pf_pulse_tf c g Bf zf lab p = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pf_pulse_zsolf c g us Bl E lab mm Q (zf lab)`) THEN
  REWRITE_TAC[ns_pf_pulse_zsolf] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_PULSE_TF_EQ_TH] THEN
  SUBGOAL_THEN `ns_tdir ns_vt (ns_pf_pulse_tf c g Bf zf lab) p =
                ns_tdir ns_vt (ns_pf_pulse_th c g Bf zf lab) p` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_TDIR_LOCAL THEN EXISTS_TAC `ns_Edom c g lab` THEN
    ASM_SIMP_TAC[NS_PF_PULSE_TF_EQ_TH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_pulse_psi c g lab p IN ns_pf_pulse_W c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_PSI_IN_W THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `sndcart(p:real^(3,2)finite_sum) IN ns_orect c g (&2 * ns69g_r0 g) lab`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
    REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab (ns_pf_pulse_phi c lab y) **
         (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y)
    differentiable (at (ns_pf_pulse_psi c g lab p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_pf_pulse_W c g lab` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PULSE_THETA_SMOOTH THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_tdir ns_vt (ns_pf_pulse_th c g Bf zf lab) p =
    inv(ns_cfac (ns69_h c) (ns_lband lab)) %
    partial_derivative (dimindex(:(3,2)finite_sum) + 1)
      (\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab (ns_pf_pulse_phi c lab y) **
           (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y)
      (ns_pf_pulse_psi c g lab p)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [NS_PF_PULSE_TH_THETA] THEN
    MATCH_MP_TAC NS_PF_PULSE_PSI_TDIR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC] THEN ASM_SIMP_TAC[REAL_MUL_RINV; VECTOR_MUL_LID] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`; `mm:real`;
                 `(zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab`;
                 `(Q:real^(3,2)finite_sum->real^3) p`; `ns_pf_pulse_psi c g lab p`] NS_PF_PULSE_THETA_ODE) THEN
  ASM_REWRITE_TAC[NS_PF_PULSE_PHI_PSI] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[NS_PF_PULSE_PHI_PSI] THEN NO_TAC) THEN
    REWRITE_TAC[ns_pf_pulse_psi; SNDCART_PASTECART; LIFT_DROP];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_pulse_th; ns_pf_pulse_A] THEN SIMP_TAC[]);;
(* Forced line coefficient: the line coefficient with damping factor mm.   *)
let ns_pf_pulse_lcoefm = new_definition
 `ns_pf_pulse_lcoefm (c:ns69ctx) (g:ns69geo) us lab mm (p:real^(3,2)finite_sum) (s:real^1) =
    ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
            (ns_lnorm c g us lab (ns_pf_pulse_ell c g lab p s))
            (ns_lnormd c g us lab (ns_pf_pulse_ell c g lab p s)) -
    (mm * ns_ldamp c g us lab (ns_pf_pulse_ell c g lab p s)) %% mat 1`;;

let NS_PF_PULSE_LCOEFM_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab mm p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ p IN ns_Edom c g lab
     ==> !i j. (\s. lift(ns_pf_pulse_lcoefm c g us lab mm p s$i$j)) continuous_on
               ns_pf_pulse_ival c g lab p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_pulse_lcoefm] THEN
  MP_TAC(ISPECL
    [`\s:real^1. ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart(p:real^(3,2)finite_sum))`;
     `\s. ns_lnorm c g us lab (ns_pf_pulse_ell c g lab p s)`;
     `\s. ns_lnormd c g us lab (ns_pf_pulse_ell c g lab p s)`;
     `\s. mm * ns_ldamp c g us lab (ns_pf_pulse_ell c g lab p s)`;
     `ns_pf_pulse_ival c g lab p`] NS_PF_PULSE_AMAT_CONT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN
    MATCH_MP_TAC NS_PF_PULSE_ELL_CONT THEN ASM_REWRITE_TAC[ETA_AX];
    GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN
    MATCH_MP_TAC NS_PF_PULSE_ELL_CONT THEN ASM_REWRITE_TAC[ETA_AX];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`; `\p. lift(mm * ns_ldamp c g us lab p)`] NS_PF_PULSE_ELL_CONT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    ASM_SIMP_TAC[NS_PF_PULSE_LDAMP_SMOOTH];
    X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_IN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`; `ns_pf_pulse_ell c g lab p s`]
           NS_PF_PULSE_FRAME_NONDEG) THEN
    ASM_SIMP_TAC[]]);;

let NS_PF_PULSE_LCOEFM_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab mm p p' s.
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     p IN ns_Edom c g lab /\ p' IN ns_Edom c g lab /\ fstcart p = fstcart p' /\
     ns_vcoord c g lab (sndcart p) = ns_vcoord c g lab (sndcart p') /\
     s IN ns_pf_pulse_ival c g lab p
     ==> ns_pf_pulse_lcoefm c g us lab mm p' s = ns_pf_pulse_lcoefm c g us lab mm p s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s IN ns_pf_pulse_ival c g lab p'` ASSUME_TAC THENL
   [UNDISCH_TAC `s IN ns_pf_pulse_ival c g lab p` THEN REWRITE_TAC[ns_pf_pulse_ival] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_IN) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p':real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_IN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                 `ns_pf_pulse_ell c g lab p s`; `ns_pf_pulse_ell c g lab p' s`] NS_PF_PULSE_XV_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_pulse_lcoefm]);;
let NS_PF_PULSE_LINE_ODE_F = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf mm (Q:real^(3,2)finite_sum->real^3) p s.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm Q (zf lab) /\
     (!q. q IN ns_Edom c g lab ==> ns_lnorm c g us lab q dot Q q = &0) /\
     p IN ns_Edom c g lab /\ s IN ns_pf_pulse_ival c g lab p
     ==> (ns_pf_pulse_lth c g Bf zf lab p has_vector_derivative
          ns_pf_pulse_lcoefm c g us lab mm p s ** ns_pf_pulse_lth c g Bf zf lab p s -
          Q(ns_pf_pulse_ell c g lab p s))
         (at s within ns_pf_pulse_ival c g lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pf_pulse_zsolf c g us Bl E lab mm Q (zf lab)`) THEN
  REWRITE_TAC[ns_pf_pulse_zsolf] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `q = fstcart(ns_pf_pulse_psi c g lab p)` THEN
  SUBGOAL_THEN
   `(\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab (ns_pf_pulse_phi c lab y) **
         (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y)
    differentiable (at (pastecart q s))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_pf_pulse_W c g lab` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PULSE_THETA_SMOOTH THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_pulse_lth c g Bf zf lab p =
    (\s. (\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab
                (ns_pf_pulse_phi c lab y) **
              (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y)
         (pastecart q s))`
  (fun th -> GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_pulse_lth; ns_pf_pulse_ell] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
  SUBGOAL_THEN
   `ns_pf_pulse_lcoefm c g us lab mm p s ** ns_pf_pulse_lth c g Bf zf lab p s -
    (Q:real^(3,2)finite_sum->real^3)(ns_pf_pulse_ell c g lab p s) =
    partial_derivative (dimindex(:(3,2)finite_sum) + 1)
      (\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab (ns_pf_pulse_phi c lab y) **
           (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y)
      (pastecart q s)`
  SUBST1_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL
      [`\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab (ns_pf_pulse_phi c lab y) **
            (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y`;
       `q:real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_VDERIV) THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`; `mm:real`;
                 `(zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab`;
                 `(Q:real^(3,2)finite_sum->real^3)(ns_pf_pulse_ell c g lab p s)`;
                 `pastecart (q:real^(3,2)finite_sum) (s:real^1)`] NS_PF_PULSE_THETA_ODE) THEN
  SUBGOAL_THEN `ns_pf_pulse_phi c lab (pastecart q s) = ns_pf_pulse_ell c g lab p s` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_ell] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[SNDCART_PASTECART] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (q:real^(3,2)finite_sum) (s:real^1)` o
        check (fun th -> is_forall(concl th) &&
                         can (find_term ((=) `ns_pf_pulse_M2`)) (concl th) &&
                         can (find_term (fun t -> try fst(dest_const t) = "partial_derivative"
                                                  with Failure _ -> false)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ns_pf_pulse_ell] THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_pf_pulse_lcoefm; ns_pf_pulse_lth; ns_pf_pulse_A] THEN
  ASM_REWRITE_TAC[MATRIX_VECTOR_MUL_SUB_RDISTRIB; MATRIX_VECTOR_LMUL; MATRIX_VECTOR_MUL_LID]);;
(* Uniqueness along the pulse lines: the forced solutions agree at two      *)
(* points with the same base slow point and pulse coordinate if their       *)
(* sources agree along the two lines.                                       *)
let NS_PF_PULSE_TF_XI = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf zf' mm
    (Q:real^(3,2)finite_sum->real^3) Q' p p'.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm Q (zf lab) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm Q' (zf' lab) /\
     (!q. q IN ns_Edom c g lab ==> ns_lnorm c g us lab q dot Q q = &0) /\
     (!q. q IN ns_Edom c g lab ==> ns_lnorm c g us lab q dot Q' q = &0) /\
     p IN ns_Edom c g lab /\ p' IN ns_Edom c g lab /\ fstcart p = fstcart p' /\
     ns_vcoord c g lab (sndcart p) = ns_vcoord c g lab (sndcart p') /\
     (!s. s IN ns_pf_pulse_ival c g lab p
          ==> Q'(ns_pf_pulse_ell c g lab p' s) = Q(ns_pf_pulse_ell c g lab p s))
     ==> ns_pf_pulse_th c g Bf zf' lab p' = ns_pf_pulse_th c g Bf zf lab p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_pulse_ival c g lab p' = ns_pf_pulse_ival c g lab p` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_ival] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `vec 0 IN ns_pf_pulse_ival c g lab p` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_ival; IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_pulse_lcoefm c g us lab mm p`;
                 `\s. --((Q:real^(3,2)finite_sum->real^3)(ns_pf_pulse_ell c g lab p s))`;
                 `lift(min (&0) (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))))`;
                 `lift(max (&0) (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))))`;
                 `vec 0:real^1`;
                 `ns_pf_pulse_lth c g Bf zf lab p`; `ns_pf_pulse_lth c g Bf zf' lab p'`]
         NS_PF_PULSE_LINODE_UNIQUE2) THEN
  REWRITE_TAC[GSYM ns_pf_pulse_ival; GSYM VECTOR_SUB] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `lab:num#(int#int#int)#bool`; `mm:real`; `p:real^(3,2)finite_sum`]
             NS_PF_PULSE_LCOEFM_CONT) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                       `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                       `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                       `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                       `lab:num#(int#int#int)#bool`;
                       `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                       `mm:real`; `Q:real^(3,2)finite_sum->real^3`;
                       `p:real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_ODE_F) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                       `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                       `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                       `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                       `lab:num#(int#int#int)#bool`;
                       `zf':num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                       `mm:real`; `Q':real^(3,2)finite_sum->real^3`;
                       `p':real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_ODE_F) THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `mm:real`;
                       `p:real^(3,2)finite_sum`; `p':real^(3,2)finite_sum`; `s:real^1`]
               NS_PF_PULSE_LCOEFM_EQ) THEN
        ASM_SIMP_TAC[]];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                     `p:real^(3,2)finite_sum`; `vec 0:real^1`] NS_PF_PULSE_LINE_IN) THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                     `p':real^(3,2)finite_sum`; `vec 0:real^1`] NS_PF_PULSE_LINE_IN) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[ns_pf_pulse_lth] THEN
      MP_TAC(ASSUME `ns_pf_pulse_zsolf c g us Bl E lab mm Q (zf lab)`) THEN
      MP_TAC(ASSUME `ns_pf_pulse_zsolf c g us Bl E lab mm Q' (zf' lab)`) THEN
      REWRITE_TAC[ns_pf_pulse_zsolf] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[SNDCART_PASTECART; DROP_VEC; MATRIX_VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `lift(ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_ival; IN_INTERVAL_1; LIFT_DROP] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_PULSE_LTH_END] THEN
  SUBGOAL_THEN `lift(ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))) =
                lift(ns_vcoord c g lab (sndcart(p':real^(3,2)finite_sum)))` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_PULSE_LTH_END] THEN MESON_TAC[]);;
(* Level monotonicity and shift invariance of the label domains: copied from *)
(* ns_pf_s1_rnew.ml (NS_PF_S1_XN_MONO1 .. NS_PF_S1_CDESC_SHIFT), with the    *)
(* band-level facts taken from the NS_PF_PULSE_PH_ copies in                 *)
(* ns_pf_pulse_l74.ml.                                                       *)
let NS_PF_PULSE_XN_MONO1 = prove
 (`!h k. &0 <= h /\ h <= &1 /\ 4 <= k
         ==> ns_bQ k rpow (--(&1 + h)) / ns_bS k <=
             ns_bQ (k + 1) rpow (--(&1 + h)) / ns_bS (k + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_PULSE_PH_BQ_RPOW; ns_bS; REAL_POW_ADD; GSYM REAL_OF_NUM_ADD; REAL_POW_1] THEN
  MP_TAC(SPEC `h:real` NS_PF_PULSE_PH_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`&2 rpow (&1 + h)`, `ga:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&4 <= &k` MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SPEC_TAC(`&k`, `x:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ga pow k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_PH_DIV_LE THEN REPEAT CONJ_TAC THENL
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

let NS_PF_PULSE_XN_MONO = prove
 (`!h k d. &0 <= h /\ h <= &1 /\ 4 <= k
           ==> ns_bQ k rpow (--(&1 + h)) / ns_bS k <=
               ns_bQ (k + d) rpow (--(&1 + h)) / ns_bS (k + d)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; REAL_LE_REFL] THEN
  DISCH_TAC THEN TRANS_TAC REAL_LE_TRANS `ns_bQ (k + d) rpow (--(&1 + h)) / ns_bS (k + d)` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ADD1] THEN MATCH_MP_TAC NS_PF_PULSE_XN_MONO1 THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let NS_PF_PULSE_ILEV_MONO = prove
 (`!h m1 m2. &0 <= h /\ h <= &1 /\ 4 <= m1 /\ m1 <= m2 ==> ns_ilev h m1 <= ns_ilev h m2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `m1:num`] NS_PF_PULSE_PH_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `m2:num`] NS_PF_PULSE_PH_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `m1:num`; `m2 - m1:num`] NS_PF_PULSE_XN_MONO) THEN
  SUBGOAL_THEN `m1 + (m2 - m1) = m2 /\ 4 <= m2` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LT_SUC_LE] THEN
  SUBGOAL_THEN `ns_Tg pow (ns_ilev h m1) < ns_Tg pow (SUC(ns_ilev h m2))` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LT; REAL_NOT_LT] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN
  ASM_REWRITE_TAC[] THEN MP_TAC NS_PF_PULSE_PH_TG THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_ORECT_SHIFT = prove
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

let NS_PF_PULSE_EDOM_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab s (p:real^(3,2)finite_sum).
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) s)
     ==> (ns_tshift s p IN ns_Edom c g lab <=> p IN ns_Edom c g lab)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Edom; IN_ELIM_THM; NS_PF_CLASSES_TSHIFT_LDOM] THEN
  REWRITE_TAC[ns_tshift; SNDCART_PASTECART] THEN ASM_SIMP_TAC[NS_PF_PULSE_ORECT_SHIFT]);;

let NS_PF_PULSE_CDESC_SHIFT = prove
 (`!(c:ns69ctx) lab n k.
     &0 <= ns69_h c /\ ns69_h c <= &1 /\ 8 <= ns_lband lab /\
     ns_lband lab <= n + 2 /\ n <= ns_lband lab + 2 /\ ns_zvec k
     ==> ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                          (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `l = ns_lband lab` THEN
  SUBGOAL_THEN `ns_clev (ns69_h c) l <= ns_ilev (ns69_h c) l /\
                ns_clev (ns69_h c) n <= ns_ilev (ns69_h c) l` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_clev] THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_PULSE_ILEV_MONO THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = ns_clev (ns69_h c) n - ns_clev (ns69_h c) l` THEN
  ABBREV_TAC `e = ns_ilev (ns69_h c) l - ns_clev (ns69_h c) l` THEN
  SUBGOAL_THEN `((e:num) - d) + d = e` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e"; "d"] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [SYM(ASSUME `((e:num) - d) + d = e`)] THEN
  REWRITE_TAC[NS_PF_CLASSES_JPOW_ADD; NS_PF_CLASSES_JPOW_JIPOW] THEN
  MATCH_MP_TAC NS_PF_CLASSES_ZVEC_JPOW THEN ASM_REWRITE_TAC[]);;

(* Integer shifts at the label level fix the rectangle coordinates.        *)
let NS_PF_PULSE_RPAIR_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) s.
     ns_slot_system c g /\ H IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) s)
     ==> ns_rpair c g lab (H + s) = ns_rpair c g lab H /\
         ns_vcoord c g lab (H + s) = ns_vcoord c g lab H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`] NS_PF_CLASSES_RPAIR) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `H IN ns_orect c g (&2 * ns69g_r0 g) lab` THEN
    REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ns_rpair c g lab (H + s) = ns_rpair c g lab H`
    (fun th -> REWRITE_TAC[th; ns_vcoord]) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN
  MATCH_MP_TAC NS_PF_PULSE_PH_RPAIR_EQ THEN
  EXISTS_TAC `k + ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) (s:real^2)` THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
  REWRITE_TAC[MATCH_MP LINEAR_ADD (SPEC `ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)`
                                   NS_PF_CLASSES_JPOW_LINEAR)] THEN
  ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC);;

let NS_PF_PULSE_ELL_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (p:real^(3,2)finite_sum) s t.
     ns_slot_system c g /\ p IN ns_Edom c g lab /\
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) s)
     ==> ns_vcoord c g lab (sndcart(ns_tshift s p)) = ns_vcoord c g lab (sndcart p) /\
         ns_pf_pulse_ell c g lab (ns_tshift s p) t = ns_tshift s (ns_pf_pulse_ell c g lab p t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_vcoord c g lab (sndcart(ns_tshift s p)) = ns_vcoord c g lab (sndcart p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_tshift; SNDCART_PASTECART] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `sndcart(p:real^(3,2)finite_sum)`; `s:real^2`] NS_PF_PULSE_RPAIR_SHIFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
      REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN SIMP_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pf_pulse_ell; ns_pf_pulse_phi; ns_pf_pulse_psi; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART; PASTECART_INJ] THEN
  VECTOR_ARITH_TAC);;
let NS_PF_PULSE_ZSOLF_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us Bl E lab mm.
     ns_pf_pulse_zsolf c g us Bl E lab mm (\q. vec 0)
       (\y:real^((3,2)finite_sum,1)finite_sum. vec 0:real^2)`,
  REWRITE_TAC[ns_pf_pulse_zsolf; SMOOTH_MAP_ON_CONST; PARTIAL_DERIVATIVE_CONST;
              MATRIX_VECTOR_MUL_RZERO; VECTOR_SUB_REFL]);;

(* The forced solution is invariant under the label-level integer shifts   *)
(* that fix its source.                                                     *)
let NS_PF_PULSE_TF_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf mm (Q:real^(3,2)finite_sum->real^3) s p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm Q (zf lab) /\
     (!q. q IN ns_Edom c g lab ==> ns_lnorm c g us lab q dot Q q = &0) /\
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) s) /\
     (!q. q IN ns_Edom c g lab /\ fstcart q = fstcart p ==> Q(ns_tshift s q) = Q q)
     ==> ns_pf_pulse_tf c g Bf zf lab (ns_tshift s p) = ns_pf_pulse_tf c g Bf zf lab p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THENL
   [ALL_TAC; ASM_SIMP_TAC[ns_pf_pulse_tf; NS_PF_PULSE_EDOM_SHIFT]] THEN
  SUBGOAL_THEN `ns_tshift s (p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_PULSE_EDOM_SHIFT]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_PULSE_TF_EQ_TH] THEN
  MATCH_MP_TAC NS_PF_PULSE_TF_XI THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`;
                        `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                        `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                        `mm:real`; `Q:real^(3,2)finite_sum->real^3`; `Q:real^(3,2)finite_sum->real^3`] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`; `s:real^2`] NS_PF_PULSE_ELL_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART] THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM ns_tshift] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`; `t:real^1`] NS_PF_PULSE_LINE_IN) THEN
  ASM_SIMP_TAC[]);;

(* A source vanishing along the line gives a vanishing forced solution.    *)
let NS_PF_PULSE_TF_ZERO_LINE = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf mm (Q:real^(3,2)finite_sum->real^3) p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm Q (zf lab) /\
     (!q. q IN ns_Edom c g lab ==> ns_lnorm c g us lab q dot Q q = &0) /\
     p IN ns_Edom c g lab /\
     (!s. s IN ns_pf_pulse_ival c g lab p ==> Q(ns_pf_pulse_ell c g lab p s) = vec 0)
     ==> ns_pf_pulse_tf c g Bf zf lab p = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_PULSE_TF_EQ_TH] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`;
                 `(\lab y. vec 0):num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `mm:real`; `(\q. vec 0):real^(3,2)finite_sum->real^3`; `Q:real^(3,2)finite_sum->real^3`;
                 `p:real^(3,2)finite_sum`; `p:real^(3,2)finite_sum`] NS_PF_PULSE_TF_XI) THEN
  ASM_SIMP_TAC[NS_PF_PULSE_ZSOLF_ZERO; DOT_RZERO] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ns_pf_pulse_th; MATRIX_VECTOR_MUL_RZERO]);;
(* Complex amplitudes assembled from two real vector fields.               *)
let NS_PF_PULSE_PARTIAL_COMPLEX = prove
 (`!k (a:real^M->real^N) (b:real^M->real^N) x i.
     a differentiable (at x) /\ b differentiable (at x)
     ==> partial_derivative k (\y. complex(a y$i, b y$i)) x =
         complex(partial_derivative k a x$i, partial_derivative k b x$i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\y. complex((a:real^M->real^N) y$i, (b:real^M->real^N) y$i)) has_derivative
     (\h. complex(frechet_derivative a (at x) h$i, frechet_derivative b (at x) h$i))) (at x)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `(\y. complex((a:real^M->real^N) y$i, (b:real^M->real^N) y$i)) =
      (\u:real^(N,N)finite_sum. complex(fstcart u$i, sndcart u$i)) o (\y. pastecart (a y) (b y))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\h. complex(frechet_derivative (a:real^M->real^N) (at x) h$i,
                   frechet_derivative (b:real^M->real^N) (at x) h$i)) =
      (\u:real^(N,N)finite_sum. complex(fstcart u$i, sndcart u$i)) o
      (\h. pastecart (frechet_derivative a (at x) h) (frechet_derivative b (at x) h))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN REWRITE_TAC[ETA_AX] THEN
      ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
      MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CMUL; IM_CMUL; RE; IM]];
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE th]) THEN
    REWRITE_TAC[partial_derivative]]);;

let NS_PF_PULSE_TDIR_COMPLEX = prove
 (`!(v:real^2) (a:real^(3,2)finite_sum->real^N) (b:real^(3,2)finite_sum->real^N) p i.
     a differentiable (at p) /\ b differentiable (at p)
     ==> ns_tdir v (\q. complex(a q$i, b q$i)) p = complex(ns_tdir v a p$i, ns_tdir v b p$i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_tdir] THEN
  ASM_SIMP_TAC[NS_PF_PULSE_PARTIAL_COMPLEX] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CMUL; IM_CMUL; RE; IM;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT]);;

(* The complex pulse operations act on real and imaginary parts.           *)
let NS_PF_PULSE_CVEC = prove
 (`!(t:num->complex) (a:real^3) (b:real^3) (n:real^3) (M:real^3^3).
     (!k. 1 <= k /\ k <= 3 ==> t k = complex(a$k, b$k))
     ==> ns_cdot n t = complex(n dot a, n dot b) /\
         (!i. 1 <= i /\ i <= 3 ==> ns_cmatv M t i = complex((M ** a)$i, (M ** b)$i)) /\
         (!i. 1 <= i /\ i <= 3
              ==> ns_cproj n t i =
                  complex((a - ((n dot a) / (n dot n)) % n)$i, (b - ((n dot b) / (n dot n)) % n)$i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:num->complex) 1 = complex((a:real^3)$1,(b:real^3)$1) /\
                t 2 = complex(a$2,b$2) /\ t 3 = complex(a$3,b$3)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_cdot n (t:num->complex) = complex(n dot a, n dot b)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_cdot; VSUM_3; DOT_3] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE; IM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 3 <=> i = 1 \/ i = 2 \/ i = 3`] THEN
  CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_cmatv; ns_cproj; VSUM_3] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_3; ARITH; SUM_3;
           VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_MUL_CX; IM_MUL_CX; RE; IM] THEN
  REAL_ARITH_TAC);;
(* The source family: smoothness, periodicity and descent of its parts.    *)
let NS_PF_PULSE_SRC_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab.
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P alpha (\lab. f lab i)) /\ lab IN ns_labels c g /\
     open(ns_Edom c g lab)
     ==> (!i. 1 <= i /\ i <= 3
              ==> smooth_map_on (ns_Edom c g lab) (f lab i) /\ ns_zper (f lab i) /\
                  ns_cdesc c lab (f lab i)) /\
         smooth_map_on (ns_Edom c g lab) (ns_revec (f lab)) /\
         smooth_map_on (ns_Edom c g lab) (ns_imvec (f lab))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> smooth_map_on (ns_Edom c g lab) ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i) /\
            ns_zper (f lab i) /\ ns_cdesc c lab (f lab i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[ns_wcls_cut; ns_wcls] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ns_Edom c g lab`;
                   `ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab)`]
           SMOOTH_MAP_ON_COMPONENTWISE);
    MP_TAC(ISPECL [`ns_Edom c g lab`;
                   `ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab)`]
           SMOOTH_MAP_ON_COMPONENTWISE)] THEN
  ASM_REWRITE_TAC[DIMINDEX_3] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_revec; ns_imvec] THEN
  (SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL
    [ASM_ARITH_TAC; STRIP_TAC]) THEN
  ASM_REWRITE_TAC[VECTOR_3; RE_DEF; IM_DEF] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_SIMP_TAC[ARITH; ETA_AX]);;

let NS_PF_PULSE_REIM_EXPAND = prove
 (`!(a:num->real^(3,2)finite_sum->complex) p k.
     1 <= k /\ k <= 3 ==> a k p = complex(ns_revec a p$k, ns_imvec a p$k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `1 <= k /\ k <= 3 <=> k = 1 \/ k = 2 \/ k = 3`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_revec; ns_imvec; VECTOR_3; COMPLEX_EQ; RE; IM]);;

let NS_PF_PULSE_SMOOTH_COMPLEX = prove
 (`!s (a:real^M->real^N) (b:real^M->real^N) i.
     open s /\ smooth_map_on s a /\ smooth_map_on s b
     ==> smooth_map_on s (\p. complex(a p$i, b p$i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\p. complex((a:real^M->real^N) p$i, (b:real^M->real^N) p$i)) =
    (\u:real^(N,N)finite_sum. complex(fstcart u$i, sndcart u$i)) o (\p. pastecart (a p) (b p))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PASTECART_OPEN] THEN
  REWRITE_TAC[linear; FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CMUL; IM_CMUL; RE; IM]);;

(* Invariance of the projected source under the label-level shifts.        *)
let NS_PF_PULSE_QPROJ_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (Fs:real^(3,2)finite_sum->real^3) s q.
     ns_slot_system c g /\ q IN ns_Edom c g lab /\
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) s) /\
     Fs(ns_tshift s q) = Fs q
     ==> ns_pf_pulse_qproj c g us lab Fs (ns_tshift s q) = ns_pf_pulse_qproj c g us lab Fs q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                 `q:real^(3,2)finite_sum`; `ns_tshift s (q:real^(3,2)finite_sum)`] NS_PF_PULSE_XV_LOCAL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `sndcart(q:real^(3,2)finite_sum)`; `s:real^2`] NS_PF_PULSE_RPAIR_SHIFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(q:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
      REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN SIMP_TAC[];
      SIMP_TAC[]];
    STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_pulse_qproj]]);;

let NS_PF_PULSE_QPROJ_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (Fs:real^(3,2)finite_sum->real^3) q.
     Fs q = vec 0 ==> ns_pf_pulse_qproj c g us lab Fs q = vec 0`,
  SIMP_TAC[ns_pf_pulse_qproj; DOT_RZERO; real_div; REAL_MUL_LZERO; VECTOR_MUL_LZERO; VECTOR_SUB_REFL]);;
(* The construction of Proposition 7.2 at one label: complex amplitudes from *)
(* the forced solutions for the real and imaginary parts of the source, and  *)
(* the pressure amplitude of (7.13), extended by zero off the label domain. *)
let ns_pf_pulse_tc = new_definition
 `ns_pf_pulse_tc (c:ns69ctx) (g:ns69geo)
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2)
    (zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2)
    (lab:num#(int#int#int)#bool) (i:num) (p:real^(3,2)finite_sum) =
    complex(ns_pf_pulse_tf c g Bf zr lab p$i, ns_pf_pulse_tf c g Bf zi lab p$i)`;;

let ns_pf_pulse_pc = new_definition
 `ns_pf_pulse_pc (c:ns69ctx) (g:ns69geo) us (m:int)
    (t:num->real^(3,2)finite_sum->complex) (f:num->real^(3,2)finite_sum->complex)
    (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    if p IN ns_Edom c g lab
    then ii * (ns_cdot (ns_lnorm c g us lab p)
                 (ns_cmatv (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
                           (\k. t k p)) -
               ns_cdot (ns_lnormd c g us lab p) (\k. t k p) +
               ns_cdot (ns_lnorm c g us lab p) (\k. f k p)) /
         Cx((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
            (ns_lnorm c g us lab p dot ns_lnorm c g us lab p))
    else Cx(&0)`;;

let NS_PF_PULSE_QPROJ_NORMAL_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab (Fs:real^(3,2)finite_sum->real^3).
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1
     ==> !q. q IN ns_Edom c g lab
             ==> ns_lnorm c g us lab q dot ns_pf_pulse_qproj c g us lab Fs q = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_QPROJ_NORMAL THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_PULSE_FRAME_NONDEG) THEN
  ASM_SIMP_TAC[]);;

let NS_PF_PULSE_TC_PULSE_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zr zi (m:int)
    (f:num->real^(3,2)finite_sum->complex) p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     ns_pf_pulse_zsolf c g us Bl E lab (real_of_int m pow 2)
       (ns_pf_pulse_qproj c g us lab (ns_revec f)) (zr lab) /\
     ns_pf_pulse_zsolf c g us Bl E lab (real_of_int m pow 2)
       (ns_pf_pulse_qproj c g us lab (ns_imvec f)) (zi lab) /\
     p IN ns_Edom c g lab
     ==> ns_pulse_eq c g us lab m (ns_pf_pulse_tc c g Bf zr zi lab)
           (ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) f lab) f p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_QPROJ_NORMAL_EDOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`;
                 `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `real_of_int m pow 2`; `ns_pf_pulse_qproj c g us lab (ns_revec f)`;
                 `p:real^(3,2)finite_sum`] NS_PF_PULSE_TF_ODE) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`;
                 `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `real_of_int m pow 2`; `ns_pf_pulse_qproj c g us lab (ns_imvec f)`;
                 `p:real^(3,2)finite_sum`] NS_PF_PULSE_TF_ODE) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "odei") (LABEL_TAC "nori")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "oder") (LABEL_TAC "norr")) THEN
  MP_TAC(ISPECL [`\k. ns_pf_pulse_tc c g Bf zr zi lab k p`;
                 `ns_pf_pulse_tf c g Bf zr lab p`; `ns_pf_pulse_tf c g Bf zi lab p`]
         NS_PF_PULSE_CVEC) THEN
  REWRITE_TAC[ns_pf_pulse_tc] THEN DISCH_THEN(LABEL_TAC "cvt") THEN
  MP_TAC(ISPECL [`\k. (f:num->real^(3,2)finite_sum->complex) k p`;
                 `ns_revec (f:num->real^(3,2)finite_sum->complex) p`; `ns_imvec (f:num->real^(3,2)finite_sum->complex) p`;
                 `ns_lnorm c g us lab p`; `mat 1:real^3^3`]
         NS_PF_PULSE_CVEC) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_REIM_EXPAND THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "cvf")] THEN
  REWRITE_TAC[ns_pulse_eq] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_tc] THEN
    USE_THEN "cvt" (fun th -> REWRITE_TAC[CONJUNCT1(SPECL [`ns_lnorm c g us lab p`; `mat 1:real^3^3`] th)]) THEN
    ASM_REWRITE_TAC[CX_DEF];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ns_pf_pulse_tc c g Bf zr zi lab i =
      (\q. complex(ns_pf_pulse_tf c g Bf zr lab q$i, ns_pf_pulse_tf c g Bf zi lab q$i))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_pulse_tc]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ns_vt`; `ns_pf_pulse_tf c g Bf zr lab`; `ns_pf_pulse_tf c g Bf zi lab`;
                   `p:real^(3,2)finite_sum`; `i:num`] NS_PF_PULSE_TDIR_COMPLEX) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_Edom c g lab` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_PULSE_TF_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`;
                            `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                            `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                            `real_of_int m pow 2`] THEN
      ASM_REWRITE_TAC[] THENL
       [EXISTS_TAC `ns_pf_pulse_qproj c g us lab (ns_revec (f:num->real^(3,2)finite_sum->complex))`;
        EXISTS_TAC `ns_pf_pulse_qproj c g us lab (ns_imvec (f:num->real^(3,2)finite_sum->complex))`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "cvt" (MP_TAC o SPECL [`ns_lnorm c g us lab p`;
       `ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
                (ns_lnorm c g us lab p) (ns_lnormd c g us lab p)`]) THEN
    USE_THEN "cvf" MP_TAC THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "oder" (MP_TAC o AP_TERM `\v:real^3. v$i`) THEN
    USE_THEN "odei" (MP_TAC o AP_TERM `\v:real^3. v$i`) THEN
    REWRITE_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; ns_pf_pulse_qproj] THEN
    REPEAT DISCH_TAC THEN REWRITE_TAC[ns_pf_pulse_tc] THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_SUB; IM_SUB; RE_CMUL; IM_CMUL; RE_MUL_CX; IM_MUL_CX; RE; IM] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[ns_pf_pulse_pc]]);;
(* Smoothness of the slow coefficient matrix K of (7.6) on the chart.      *)
let NS_PF_PULSE_KMAT_SMOOTH = prove
 (`!h (F0:real^3->real) (G0:real^3->real).
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on (ns_cdom h) (lift o F0) /\ smooth_map_on (ns_cdom h) (lift o G0)
     ==> !i j. smooth_map_on (ns_ldom h)
                 (\p:real^(3,2)finite_sum. lift(ns_Kmat F0 G0 (fstcart p)$i$j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_cdom h) /\ open(ns_ldom h)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM; NS_PF_CLASSES_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_cdom h) (\x:real^3. lift(F0 x)) /\
                smooth_map_on (ns_cdom h) (\x:real^3. lift(G0 x))` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM o_DEF] THEN ASM_REWRITE_TAC[o_DEF] THEN
    UNDISCH_TAC `smooth_map_on (ns_cdom h) (lift o (F0:real^3->real))` THEN
    UNDISCH_TAC `smooth_map_on (ns_cdom h) (lift o (G0:real^3->real))` THEN
    REWRITE_TAC[o_DEF] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. (i = 1 \/ i = 2 \/ i = 3) /\ (j = 1 \/ j = 2 \/ j = 3)
          ==> smooth_map_on (ns_cdom h) (\x:real^3. lift(ns_Kmat F0 G0 x$i$j))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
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
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_SMOOTH_ENTRIES_ALL THEN REWRITE_TAC[DIMINDEX_3] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2 \/ i = 3) /\ (j = 1 \/ j = 2 \/ j = 3)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p:real^(3,2)finite_sum. lift(ns_Kmat F0 G0 (fstcart p)$i$j)) =
    (\x. lift(ns_Kmat F0 G0 x$i$j)) o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_cdom h` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_ldom; IN_ELIM_THM] THEN MESON_TAC[];
    SUBGOAL_THEN `fstcart = fstcart o (\x:real^(3,2)finite_sum. x)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_FSTCART_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID]]);;
(* The pressure amplitude in real form on the label domain.                *)
let NS_PF_PULSE_PC_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) (t:num->real^(3,2)finite_sum->complex)
    (f:num->real^(3,2)finite_sum->complex) lab (a:real^(3,2)finite_sum->real^3) b p.
     p IN ns_Edom c g lab /\ (!k. 1 <= k /\ k <= 3 ==> t k p = complex(a p$k, b p$k))
     ==> ns_pf_pulse_pc c g us m t f lab p =
         complex(--(ns_lnorm c g us lab p dot
                    (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** b p) -
                    ns_lnormd c g us lab p dot b p + ns_lnorm c g us lab p dot ns_imvec f p) /
                 ((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
                  (ns_lnorm c g us lab p dot ns_lnorm c g us lab p)),
                 (ns_lnorm c g us lab p dot
                    (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** a p) -
                  ns_lnormd c g us lab p dot a p + ns_lnorm c g us lab p dot ns_revec f p) /
                 ((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
                  (ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_pulse_pc] THEN
  ABBREV_TAC `K = ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart(p:real^(3,2)finite_sum))` THEN
  MP_TAC(ISPECL [`\k. (t:num->real^(3,2)finite_sum->complex) k p`;
                 `(a:real^(3,2)finite_sum->real^3) p`; `(b:real^(3,2)finite_sum->real^3) p`]
         NS_PF_PULSE_CVEC) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "cvt") THEN
  MP_TAC(ISPECL [`ns_cmatv (K:real^3^3) (\k. (t:num->real^(3,2)finite_sum->complex) k p)`;
                 `(K:real^3^3) ** (a:real^(3,2)finite_sum->real^3) p`;
                 `(K:real^3^3) ** (b:real^(3,2)finite_sum->real^3) p`;
                 `ns_lnorm c g us lab p`; `mat 1:real^3^3`] NS_PF_PULSE_CVEC) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "cvt" (MP_TAC o SPECL [`ns_lnorm c g us lab p`; `K:real^3^3`]) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\k. (f:num->real^(3,2)finite_sum->complex) k p`;
                 `ns_revec (f:num->real^(3,2)finite_sum->complex) p`;
                 `ns_imvec (f:num->real^(3,2)finite_sum->complex) p`;
                 `ns_lnorm c g us lab p`; `mat 1:real^3^3`]
         NS_PF_PULSE_CVEC) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_REIM_EXPAND THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC] THEN
  USE_THEN "cvt" (MP_TAC o CONJUNCT1 o SPECL [`ns_lnormd c g us lab p`; `K:real^3^3`]) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_DIV_CX; IM_DIV_CX; RE_MUL_II; IM_MUL_II; RE_ADD; IM_ADD;
              RE_SUB; IM_SUB; RE; IM] THEN
  REWRITE_TAC[real_div; REAL_MUL_LNEG]);;

let NS_PF_PULSE_TC_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zr zi mm (Qr:real^(3,2)finite_sum->real^3) Qi i.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm Qr (zr lab) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm Qi (zi lab)
     ==> smooth_map_on (ns_Edom c g lab) (ns_pf_pulse_tc c g Bf zr zi lab i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_pf_pulse_tc c g Bf zr zi lab i =
    (\q. complex(ns_pf_pulse_tf c g Bf zr lab q$i, ns_pf_pulse_tf c g Bf zi lab q$i))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_pulse_tc]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_SMOOTH_COMPLEX THEN ASM_REWRITE_TAC[ETA_AX] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_PULSE_TF_SMOOTH THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`;
                        `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                        `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`; `mm:real`] THEN
  ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `Qr:real^(3,2)finite_sum->real^3`; EXISTS_TAC `Qi:real^(3,2)finite_sum->real^3`] THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_PULSE_TC_BASE = prove
 (`!(c:ns69ctx) (g:ns69geo) us Bf Bl E lab zr zi mm (Qr:real^(3,2)finite_sum->real^3) Qi i p.
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm Qr (zr lab) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm Qi (zi lab) /\
     p IN ns_Edom c g lab /\ ns_vcoord c g lab (sndcart p) = &0
     ==> ns_pf_pulse_tc c g Bf zr zi lab i p = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_zsolf] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_pulse_psi c g lab p IN ns_pf_pulse_W c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_PSI_IN_W THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `drop(sndcart(ns_pf_pulse_psi c g lab p)) = &0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pf_pulse_psi; SNDCART_PASTECART; LIFT_DROP]; ALL_TAC] THEN
  ASM_SIMP_TAC[ns_pf_pulse_tc; ns_pf_pulse_tf; MATRIX_VECTOR_MUL_RZERO; VEC_COMPONENT; CX_DEF]);;
(* From ns_pf_cov_l77.ml (NS_PF_COV_KFREQ_GE), verbatim proof.              *)
let NS_PF_PULSE_KFREQ_GE = prove
 (`!h n. &0 < h ==> ns_beps h n rpow --(&1 / &2) <= ns_kfreq h n /\ &0 < ns_kfreq h n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_kfreq] THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_beps h n rpow --(&1 / &2)` MP_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `--(ns_beps h n rpow --(&1 / &2))` FLOOR) THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_SMOOTH_COMPLEX_SCALAR = prove
 (`!s (u:real^M->real) v.
     open s /\ smooth_map_on s (\p. lift(u p)) /\ smooth_map_on s (\p. lift(v p))
     ==> smooth_map_on s (\p. complex(u p, v p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\p. lift((u:real^M->real) p)`; `\p. lift((v:real^M->real) p)`; `1`]
         NS_PF_PULSE_SMOOTH_COMPLEX) THEN
  ASM_REWRITE_TAC[GSYM drop; LIFT_DROP]);;

let NS_PF_PULSE_PC_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zr zi mm (Qr:real^(3,2)finite_sum->real^3) Qi
    (m:int) (f:num->real^(3,2)finite_sum->complex).
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ &0 < ns69_h c /\ ns69_h c < &1 / &2 /\
     ns_pf_pulse_zsolf c g us Bl E lab mm Qr (zr lab) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm Qi (zi lab) /\ ~(m = &0) /\
     smooth_map_on (ns_Edom c g lab) (ns_revec f) /\ smooth_map_on (ns_Edom c g lab) (ns_imvec f)
     ==> smooth_map_on (ns_Edom c g lab)
           (ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) f lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab) (ns_pf_pulse_tf c g Bf zr lab) /\
                smooth_map_on (ns_Edom c g lab) (ns_pf_pulse_tf c g Bf zi lab)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_PULSE_TF_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`; `mm:real`] THEN
    ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `Qr:real^(3,2)finite_sum->real^3`; EXISTS_TAC `Qi:real^(3,2)finite_sum->real^3`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. smooth_map_on (ns_Edom c g lab)
            (\p:real^(3,2)finite_sum. lift(ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab))
                                                   (fstcart p)$i$j))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `ns_ldom (ns69_h c)` THEN REWRITE_TAC[NS_PF_CLASSES_EDOM_LDOM] THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_bF c (ns_lband lab)`; `ns_bG c (ns_lband lab)`] NS_PF_PULSE_KMAT_SMOOTH) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_KFREQ_GE) THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
      UNDISCH_TAC `~(m = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th]];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC
   `\p. complex(--(ns_lnorm c g us lab p dot
                   (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) **
                    ns_pf_pulse_tf c g Bf zi lab p) -
                   ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p +
                   ns_lnorm c g us lab p dot ns_imvec f p) /
                ((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
                 (ns_lnorm c g us lab p dot ns_lnorm c g us lab p)),
                (ns_lnorm c g us lab p dot
                   (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) **
                    ns_pf_pulse_tf c g Bf zr lab p) -
                 ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p +
                 ns_lnorm c g us lab p dot ns_revec f p) /
                ((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
                 (ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_PF_PULSE_PC_EQ THEN ASM_REWRITE_TAC[ns_pf_pulse_tc];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ns_Edom c g lab
        ==> ~((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
              (ns_lnorm c g us lab x dot ns_lnorm c g us lab x) = &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[REAL_ENTIRE] THEN REWRITE_TAC[DE_MORGAN_THM] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] NS_PF_PULSE_FRAME_NONDEG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:real^(3,2)finite_sum->real^3) (b:real^(3,2)finite_sum->real^3).
      smooth_map_on (ns_Edom c g lab) a /\ smooth_map_on (ns_Edom c g lab) b
      ==> smooth_map_on (ns_Edom c g lab)
            (\p. lift(ns_lnorm c g us lab p dot
                        (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** a p) -
                      ns_lnormd c g us lab p dot a p + ns_lnorm c g us lab p dot b p))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_PULSE_PH_SM_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_PH_SM_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_SMOOTH_COMPLEX_SCALAR THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_PULSE_PH_SM_DIV THEN ASM_SIMP_TAC[] THEN
  (CONJ_TAC THENL
    [TRY(MATCH_MP_TAC NS_PF_PULSE_PH_SM_NEG THEN ASM_REWRITE_TAC[]) THEN
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
     MATCH_MP_TAC NS_PF_PULSE_PH_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_PULSE_PH_SM_CONST] THEN
     MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[ETA_AX]]));;
(* The transverse rectangle coordinate is constant along the pulse lines.  *)
let NS_PF_PULSE_SEG_XI = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p t.
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ p IN ns_Edom c g lab /\ &0 <= t /\ t <= &1
     ==> FST(ns_rpair c g lab
               (sndcart p + (ns_cfac (ns69_h c) (ns_lband lab) *
                             ((t - &1) * ns_vcoord c g lab (sndcart p))) % ns_vt)) =
         FST(ns_rpair c g lab (sndcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `v = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
  REWRITE_TAC[ns_Edom; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart(p:real^(3,2)finite_sum)`; `(t - &1) * v`] NS_PF_PULSE_VCOORD_PATH) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart(p:real^(3,2)finite_sum)`] NS_PF_PULSE_ORECT_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_cband (ns69_h c) (ns_lband lab) * v =
    SND(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum))) + ns69g_r0 g`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[ns_vcoord] THEN
    UNDISCH_TAC `&0 < ns_cband (ns69_h c) (ns_lband lab)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum))) +
    ns_cband (ns69_h c) (ns_lband lab) * (t - &1) * v =
    t * (SND(ns_rpair c g lab (sndcart p)) + ns69g_r0 g) - ns69g_r0 g`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ns_cband (ns69_h c) (ns_lband lab) * v =
                 SND(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum))) + ns69g_r0 g` THEN
    CONV_TAC REAL_RING;
    MATCH_MP_TAC NS_PF_PULSE_ARITH_SEG THEN ASM_REWRITE_TAC[]]);;

let NS_PF_PULSE_ELL_XI = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p s.
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ p IN ns_Edom c g lab /\
     s IN ns_pf_pulse_ival c g lab p
     ==> FST(ns_rpair c g lab (sndcart(ns_pf_pulse_ell c g lab p s))) =
         FST(ns_rpair c g lab (sndcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `v = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  SUBGOAL_THEN `?t. &0 <= t /\ t <= &1 /\ drop s = t * v` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_SEG_ARITH THEN
    UNDISCH_TAC `s IN ns_pf_pulse_ival c g lab p` THEN
    ASM_REWRITE_TAC[ns_pf_pulse_ival; IN_INTERVAL_1; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_pulse_ell c g lab p s =
    pastecart (fstcart p)
      (sndcart p + (ns_cfac (ns69_h c) (ns_lband lab) * ((t - &1) * v)) % ns_vt)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_pf_pulse_ell; ns_pf_pulse_phi; ns_pf_pulse_psi; FSTCART_PASTECART;
                    SNDCART_PASTECART] THEN
    AP_TERM_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SNDCART_PASTECART] THEN EXPAND_TAC "v" THEN
  MATCH_MP_TAC NS_PF_PULSE_SEG_XI THEN ASM_REWRITE_TAC[]);;

(* A cut source vanishes along the pulse lines through the points where the *)
(* support clause of Proposition 7.2 applies.                              *)
let NS_PF_PULSE_SRC_ZERO_LINE = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p s.
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
     (~(fstcart p IN ns_Kstar c g lab) \/
      ~(lift(FST(ns_rpair c g lab (sndcart p))) IN
        closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)})) \/
      ns_Xc (ns69_h c) (fstcart p) < ns69_Xa c \/ ns69_Xb c < ns_Xc (ns69_h c) (fstcart p)) /\
     s IN ns_pf_pulse_ival c g lab p
     ==> a lab (ns_pf_pulse_ell c g lab p s) = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cond") ASSUME_TAC) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_ELL_XI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REFUTE_THEN ASSUME_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`; `lab:num#(int#int#int)#bool`;
                 `ns_pf_pulse_ell c g lab p s`] NS_PF_CLASSES_CUT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "cond" MP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_tshift k (ns_pf_pulse_ell c g lab p s) IN ns_Om c g lab` THEN
  REWRITE_TAC[ns_Om; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST(ns_rpair c g lab (sndcart(ns_tshift k (ns_pf_pulse_ell c g lab p s)))) =
    FST(ns_rpair c g lab (sndcart p))`
  (fun th -> ASM_MESON_TAC[th]) THEN
  REWRITE_TAC[ns_tshift; SNDCART_PASTECART] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart(ns_pf_pulse_ell c g lab p s)`; `k:real^2`] NS_PF_PULSE_RPAIR_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_JPOW] THEN
    UNDISCH_TAC `ns_pf_pulse_ell c g lab p s IN ns_Edom c g lab` THEN
    REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN SIMP_TAC[];
    SIMP_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]]);;
let NS_PF_PULSE_REVEC_SHIFT = prove
 (`!(f:num->real^(3,2)finite_sum->complex) q q'.
     (!k. 1 <= k /\ k <= 3 ==> f k q' = f k q)
     ==> ns_revec f q' = ns_revec f q /\ ns_imvec f q' = ns_imvec f q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_revec; ns_imvec] THEN
  FIRST_ASSUM(MP_TAC o SPEC `1`) THEN FIRST_ASSUM(MP_TAC o SPEC `2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `3`) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[]);;

(* Shift invariance of the constructed amplitudes.                         *)
let NS_PF_PULSE_TC_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zr zi mm
    (f:num->real^(3,2)finite_sum->complex) s p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm (ns_pf_pulse_qproj c g us lab (ns_revec f)) (zr lab) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm (ns_pf_pulse_qproj c g us lab (ns_imvec f)) (zi lab) /\
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) s) /\
     (!q k. q IN ns_Edom c g lab /\ fstcart q = fstcart p /\ 1 <= k /\ k <= 3
            ==> f k (ns_tshift s q) = f k q)
     ==> ns_pf_pulse_tf c g Bf zr lab (ns_tshift s p) = ns_pf_pulse_tf c g Bf zr lab p /\
         ns_pf_pulse_tf c g Bf zi lab (ns_tshift s p) = ns_pf_pulse_tf c g Bf zi lab p /\
         (!i. ns_pf_pulse_tc c g Bf zr zi lab i (ns_tshift s p) = ns_pf_pulse_tc c g Bf zr zi lab i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_QPROJ_NORMAL_EDOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!q. q IN ns_Edom c g lab /\ fstcart q = fstcart(p:real^(3,2)finite_sum)
        ==> ns_revec (f:num->real^(3,2)finite_sum->complex) (ns_tshift (s:real^2) q) = ns_revec f q /\
            ns_imvec f (ns_tshift s q) = ns_imvec f q`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_REVEC_SHIFT THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ ((a /\ b) ==> c) ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_PULSE_TF_SHIFT THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`; `mm:real`] THENL
     [EXISTS_TAC `ns_pf_pulse_qproj c g us lab (ns_revec (f:num->real^(3,2)finite_sum->complex))`;
      EXISTS_TAC `ns_pf_pulse_qproj c g us lab (ns_imvec (f:num->real^(3,2)finite_sum->complex))`] THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_QPROJ_SHIFT THEN
    ASM_SIMP_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_pulse_tc]]);;
let NS_PF_PULSE_PC_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zr zi mm (m:int)
    (f:num->real^(3,2)finite_sum->complex) s p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm (ns_pf_pulse_qproj c g us lab (ns_revec f)) (zr lab) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm (ns_pf_pulse_qproj c g us lab (ns_imvec f)) (zi lab) /\
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) s) /\
     (!q k. q IN ns_Edom c g lab /\ fstcart q = fstcart p /\ 1 <= k /\ k <= 3
            ==> f k (ns_tshift s q) = f k q)
     ==> ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) f lab (ns_tshift s p) =
         ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) f lab p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THENL
   [ALL_TAC; ASM_SIMP_TAC[ns_pf_pulse_pc; NS_PF_PULSE_EDOM_SHIFT]] THEN
  SUBGOAL_THEN `ns_tshift s (p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_PULSE_EDOM_SHIFT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`;
                 `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `mm:real`; `f:num->real^(3,2)finite_sum->complex`; `s:real^2`; `p:real^(3,2)finite_sum`]
         NS_PF_PULSE_TC_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:num->real^(3,2)finite_sum->complex`; `p:real^(3,2)finite_sum`;
                 `ns_tshift s (p:real^(3,2)finite_sum)`] NS_PF_PULSE_REVEC_SHIFT) THEN
  ANTS_TAC THENL [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`; `s:real^2`; `vec 0:real^1`] NS_PF_PULSE_ELL_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`; `ns_tshift s (p:real^(3,2)finite_sum)`] NS_PF_PULSE_XV_LOCAL) THEN
  ASM_REWRITE_TAC[ns_tshift; FSTCART_PASTECART] THEN REWRITE_TAC[GSYM ns_tshift] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `m:int`;
                 `ns_pf_pulse_tc c g Bf zr zi lab`; `f:num->real^(3,2)finite_sum->complex`;
                 `lab:num#(int#int#int)#bool`; `ns_pf_pulse_tf c g Bf zr lab`;
                 `ns_pf_pulse_tf c g Bf zi lab`] NS_PF_PULSE_PC_EQ) THEN
  REWRITE_TAC[ns_pf_pulse_tc] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(p:real^(3,2)finite_sum) IN ns_Edom c g lab`)]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `ns_tshift s (p:real^(3,2)finite_sum) IN ns_Edom c g lab`)]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_tshift; FSTCART_PASTECART]);;
let NS_PF_PULSE_ELL_END = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p.
     ns_pf_pulse_ell c g lab p (lift(ns_vcoord c g lab (sndcart p))) = p /\
     lift(ns_vcoord c g lab (sndcart p)) IN ns_pf_pulse_ival c g lab p`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_ell] THEN
    SUBGOAL_THEN
     `pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift(ns_vcoord c g lab (sndcart p))) =
      ns_pf_pulse_psi c g lab p`
    (fun th -> REWRITE_TAC[th; NS_PF_PULSE_PHI_PSI]) THEN
    REWRITE_TAC[ns_pf_pulse_psi; FSTCART_PASTECART];
    REWRITE_TAC[ns_pf_pulse_ival; IN_INTERVAL_1; LIFT_DROP] THEN REAL_ARITH_TAC]);;

(* Support of the constructed amplitudes (support propagation along v).     *)
let NS_PF_PULSE_TC_SUPPORT = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zr zi mm (m:int)
    (Fa:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) P alpha p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm (ns_pf_pulse_qproj c g us lab (ns_revec (Fa lab))) (zr lab) /\
     ns_pf_pulse_zsolf c g us Bl E lab mm (ns_pf_pulse_qproj c g us lab (ns_imvec (Fa lab))) (zi lab) /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P alpha (\lab. Fa lab k)) /\
     p IN ns_Edom c g lab /\
     (~(fstcart p IN ns_Kstar c g lab) \/
      ~(lift(FST(ns_rpair c g lab (sndcart p))) IN
        closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)})) \/
      ns_Xc (ns69_h c) (fstcart p) < ns69_Xa c \/ ns69_Xb c < ns_Xc (ns69_h c) (fstcart p))
     ==> ns_pf_pulse_tf c g Bf zr lab p = vec 0 /\ ns_pf_pulse_tf c g Bf zi lab p = vec 0 /\
         (!i. ns_pf_pulse_tc c g Bf zr zi lab i p = Cx(&0)) /\
         ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) (Fa lab) lab p = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `!s k. s IN ns_pf_pulse_ival c g lab p /\ 1 <= k /\ k <= 3
          ==> (Fa:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k
                (ns_pf_pulse_ell c g lab p s) = vec 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `\lab. (Fa:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`; `s:real^1`]
           NS_PF_PULSE_SRC_ZERO_LINE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN ns_pf_pulse_ival c g lab p
        ==> ns_revec ((Fa:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab)
              (ns_pf_pulse_ell c g lab p s) = vec 0 /\
            ns_imvec (Fa lab) (ns_pf_pulse_ell c g lab p s) = vec 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_revec; ns_imvec] THEN
    ASM_SIMP_TAC[ARITH; RE_DEF; IM_DEF; VEC_COMPONENT] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_QPROJ_NORMAL_EDOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ ((a /\ b) ==> c /\ d) ==> a /\ b /\ c /\ d`) THEN CONJ_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_PULSE_TF_ZERO_LINE THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`; `mm:real`] THENL
     [EXISTS_TAC `ns_pf_pulse_qproj c g us lab
                    (ns_revec ((Fa:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`;
      EXISTS_TAC `ns_pf_pulse_qproj c g us lab
                    (ns_imvec ((Fa:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`] THEN
    ASM_SIMP_TAC[NS_PF_PULSE_QPROJ_ZERO];
    STRIP_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[ns_pf_pulse_tc; VEC_COMPONENT; CX_DEF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
         NS_PF_PULSE_ELL_END) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_revec ((Fa:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p = vec 0 /\
    ns_imvec (Fa lab) p = vec 0`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `lift(ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))` o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_imvec`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `m:int`;
                 `ns_pf_pulse_tc c g Bf zr zi lab`;
                 `(Fa:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab`;
                 `lab:num#(int#int#int)#bool`; `ns_pf_pulse_tf c g Bf zr lab`;
                 `ns_pf_pulse_tf c g Bf zi lab`; `p:real^(3,2)finite_sum`] NS_PF_PULSE_PC_EQ) THEN
  ASM_REWRITE_TAC[ns_pf_pulse_tc] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MATRIX_VECTOR_MUL_RZERO; DOT_RZERO; REAL_SUB_REFL; REAL_ADD_RID; real_div;
              REAL_MUL_LZERO; REAL_NEG_0; CX_DEF]);;
(* ------------------------------------------------------------------------- *)
(* Class-bound infrastructure: linear images, reciprocals and matrix-vector  *)
(* products inside the weighted bounds ns_wbound.                            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_PULSE_WB_LINEAR = prove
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

(* Pointwise jets of a reciprocal, by the Leibniz remainder for h * (1/h).  *)
let NS_PF_PULSE_RECIP_JET_AT = prove
 (`!m (U:real^M->bool) (h:real^M->real^1) x c0 A.
     open U /\ x IN U /\ smooth_map_on U h /\ (!y. y IN U ==> ~(drop(h y) = &0)) /\
     &0 < c0 /\ c0 <= abs(drop(h x)) /\ &0 <= A /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= m
          ==> norm(iterated_partial l h x) <= A)
     ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m
             ==> norm(iterated_partial l (\y. lift(inv(drop(h y)))) x) <=
                 (&1 + &2 pow m * A / c0) pow m / c0`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN
    REWRITE_TAC[LE; LENGTH_EQ_NIL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[iterated_partial] THEN
    REWRITE_TAC[real_pow; NORM_LIFT; REAL_ABS_INV; real_div; REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= A / c0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow m * A / c0 <= &2 pow SUC m * A / c0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 pow m * A / c0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
  ABBREV_TAC `a = &2 pow SUC m * A / c0` THEN
  ABBREV_TAC `b = &2 pow m * A / c0` THEN
  SUBGOAL_THEN `&0 <= a` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`U:real^M->bool`; `h:real^M->real^1`; `x:real^M`; `c0:real`; `A:real`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  ABBREV_TAC `R = (&1 + b) pow m / c0` THEN
  SUBGOAL_THEN `&0 <= R /\ R <= (&1 + a) pow m / c0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_POW_LE THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + a) pow m / c0 <= (&1 + a) pow SUC m / c0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN MATCH_MP_TAC REAL_POW_MONO THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  ASM_CASES_TAC `LENGTH(l:num list) <= m` THENL
   [TRANS_TAC REAL_LE_TRANS `R:real` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(l:num list) = SUC m /\ ~(l = [])` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; DISCH_TAC THEN UNDISCH_TAC `~(LENGTH(l:num list) <= m)` THEN
    ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`SUC m`; `\(u:real^1) (v:real^1). drop u % v`; `&1`; `U:real^M->bool`; `x:real^M`]
         NS_PF_PULSE_LEIBNIZ_REM) THEN
  REWRITE_TAC[BILINEAR_DROP_MUL; REAL_POS; NORM_MUL; GSYM NORM_1; REAL_MUL_LID; REAL_LE_REFL] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`h:real^M->real^1`; `\y. lift(inv(drop((h:real^M->real^1) y)))`;
                             `A:real`; `R:real`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_INV THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `R:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `iterated_partial l (\y. drop((h:real^M->real^1) y) % lift(inv(drop(h y)))) x = vec 0`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `U:real^M->bool`;
                   `\y. drop((h:real^M->real^1) y) % lift(inv(drop(h y)))`;
                   `\y:real^M. lift(&1)`] NS_JET_ITERATED_PARTIAL_LOCAL_OPEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_CMUL] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC REAL_MUL_RINV THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST]];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_SUB_LZERO; NORM_NEG; NORM_MUL] THEN DISCH_TAC THEN
  ABBREV_TAC `N = norm(iterated_partial l (\y. lift(inv(drop((h:real^M->real^1) y)))) x)` THEN
  SUBGOAL_THEN `&0 <= N` ASSUME_TAC THENL [EXPAND_TAC "N" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `c0 * N <= &2 pow SUC m * A * R` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs(drop((h:real^M->real^1) x)) * N` THEN
    ASM_SIMP_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `N <= a * R` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    SUBGOAL_THEN `(&2 pow SUC m * A / c0) * R = (&2 pow SUC m * A * R) / c0` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < c0` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `a * R <= (a * (&1 + a) pow m) / c0` ASSUME_TAC THENL
   [SUBGOAL_THEN `(a * (&1 + a) pow m) / c0 = a * ((&1 + a) pow m / c0)` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a * (&1 + a) pow m) / c0 <= (&1 + a) pow SUC m / c0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN REWRITE_TAC[real_pow] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;
let NS_PF_PULSE_RECIP_ARITH = prove
 (`!m b C c0 t. &0 < c0 /\ &0 <= C /\ &1 <= t
     ==> (&1 + &2 pow m * (C * t pow b) / c0) pow m / c0 <=
         ((&1 + &2 pow m * C / c0) pow m / c0) * t pow (b * m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= t pow b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 pow m * C / c0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS; REAL_LE_DIV; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow m * (C * t pow b) / c0 = (&2 pow m * C / c0) * t pow b` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < c0` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `t pow (b * m) = (t pow b) pow m` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_POW]; ALL_TAC] THEN
  ABBREV_TAC `tb = t pow b` THEN ABBREV_TAC `kk0 = &2 pow m * C / c0` THEN
  SUBGOAL_THEN `((&1 + kk0) pow m / c0) * tb pow m = ((&1 + kk0) * tb) pow m / c0` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `&1 <= t /\ &0 <= k ==> &1 + k * t <= (&1 + k) * t`) THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_PULSE_WB_RECIP = prove
 (`!(s:A->real^M->bool) U E S lg (h:A->real^M->real^1) c0.
     &0 < c0 /\
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (h j) /\
          (!y. y IN U j ==> ~(drop(h j y) = &0))) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ c0 <= abs(drop(h j x))) /\ (!j. &0 < E j) /\
     ns_wbound s E S lg (\j x. &1) (&0) h
     ==> ns_wbound s E S lg (\j x. &1) (&0) (\j x. lift(inv(drop(h j x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_WB_OF_UNIFORM THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `\(j:A) (x:real^M). &1`; `&0`; `h:A->real^M->real^1`] NS_PF_CLASSES_WB_UNIFORM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_POS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN REWRITE_TAC[RPOW_0; REAL_MUL_LID; REAL_MUL_RID] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`(&1 + &2 pow m * C / c0) pow m / c0`; `b * m:num`] THEN
  REWRITE_TAC[RPOW_0; REAL_MUL_LID; REAL_MUL_RID] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `j:A`; `x:real^M`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= S (j:A) * lg j (x:real^M) /\ c0 <= abs(drop((h:A->real^M->real^1) j x))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `t = S (j:A) * lg j (x:real^M)` THEN
  SUBGOAL_THEN `&1 <= t pow b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:real^M) IN (U:A->real^M->bool) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `(U:A->real^M->bool) j`; `(h:A->real^M->real^1) j`; `x:real^M`; `c0:real`;
                 `C * t pow b`] NS_PF_PULSE_RECIP_JET_AT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN EXPAND_TAC "t" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  MATCH_MP_TAC NS_PF_PULSE_RECIP_ARITH THEN ASM_REWRITE_TAC[]);;

(* Matrix-vector products with weight-one matrices of uniform jets.        *)
let NS_PF_PULSE_WB_MATVEC1 = prove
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
(* Uniform jets of all five strong Lemma 7.1 fields (normal, its v-derivative, *)
(* both frames and the frame error) on the closed label domains.            *)
let NS_PF_PULSE_STRONG_JETS_UNIF2 = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\
     (!lab. lab IN ns_labels c g ==> &1 <= ns_bS (ns_lband lab))
     ==> !m. ?Cs bs. &0 <= Cs /\
             !l lab p i j.
               ALL (\k. 1 <= k /\ k <= 5) l /\ LENGTH l <= m /\
               lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
               &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
               ==> norm(iterated_partial l (ns_lnorm c g us lab) p) <=
                   Cs * ns_bS (ns_lband lab) pow bs /\
                   norm(iterated_partial l (ns_lnormd c g us lab) p) <=
                   Cs * ns_bS (ns_lband lab) pow bs /\
                   norm(iterated_partial l (\q. lift(Bf lab q$i$j)) p) <=
                   Cs * ns_bS (ns_lband lab) pow bs /\
                   norm(iterated_partial l (\q. lift(Bl lab q$i$j)) p) <=
                   Cs * ns_bS (ns_lband lab) pow bs /\
                   norm(iterated_partial l (\q. lift(E lab q$i$j)) p) <=
                   Cs * ns_bS (ns_lband lab) pow bs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\l (ix:(num#(int#int#int)#bool)#num#num) (x:real^(3,2)finite_sum) (v:real).
       max (norm(iterated_partial l (ns_lnorm c g us (FST ix)) x))
       (max (norm(iterated_partial l (ns_lnormd c g us (FST ix)) x))
       (max (norm(iterated_partial l
                   (\q. lift((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) (FST ix) q$
                              (FST(SND ix))$(SND(SND ix)))) x))
       (max (norm(iterated_partial l
                   (\q. lift((Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2) (FST ix) q$
                              (FST(SND ix))$(SND(SND ix)))) x))
            (norm(iterated_partial l
                   (\q. lift((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) (FST ix) q$
                              (FST(SND ix))$(SND(SND ix)))) x)))))`;
    `\(ix:(num#(int#int#int)#bool)#num#num) (x:real^(3,2)finite_sum). ns_bS (ns_lband (FST ix))`;
    `\(ix:(num#(int#int#int)#bool)#num#num) (x:real^(3,2)finite_sum) (v:real). &1`;
    `\(ix:(num#(int#int#int)#bool)#num#num) (x:real^(3,2)finite_sum) (v:real).
       FST ix IN ns_labels c g /\ x IN ns_Ecl c g (FST ix) /\
       fstcart x IN ns_sbox (&2) (ns_lband (FST ix)) (ns_lbox (FST ix)) /\
       &0 <= ns_vcoord c g (FST ix) (sndcart x) /\
       ns_vcoord c g (FST ix) (sndcart x) <= ns_Ls c g (FST ix)`;
    `5`] NS_PF_PULSE_UNIF) THEN
  REWRITE_TAC[REAL_MUL_RID] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[REAL_POS]; ALL_TAC] THEN
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    UNDISCH_TAC `ns_pf_pulse_strong c g us C c1 Bf Bl E` THEN
    REWRITE_TAC[ns_pf_pulse_strong] THEN
    DISCH_THEN(MP_TAC o SPEC `l:num list` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Cc:real` (X_CHOOSE_THEN `bb:num` (LABEL_TAC "jb"))) THEN
    MAP_EVERY EXISTS_TAC [`Cc:real`; `bb:num`] THEN
    MAP_EVERY X_GEN_TAC [`ix:(num#(int#int#int)#bool)#num#num`; `x:real^(3,2)finite_sum`] THEN
    STRIP_TAC THEN
    USE_THEN "jb" (MP_TAC o SPECL [`FST(ix:(num#(int#int#int)#bool)#num#num)`; `x:real^(3,2)finite_sum`;
                                   `FST(SND(ix:(num#(int#int#int)#bool)#num#num))`;
                                   `SND(SND(ix:(num#(int#int#int)#bool)#num#num))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `bs:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`Cs:real`; `bs:num`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `(lab:num#(int#int#int)#bool,i:num,j:num)`;
                                `p:real^(3,2)finite_sum`]) THEN
  REWRITE_TAC[FST; SND] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REAL_ARITH_TAC);;

(* The domain of the class bounds below: closed label domain, shell, slow box. *)
let ns_pf_pulse_dset = new_definition
 `ns_pf_pulse_dset (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) =
    {p:real^(3,2)finite_sum |
       lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
       fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
       &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}`;;

let NS_PF_PULSE_DSET_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p.
     ns69_fixed c /\ &0 < ns69g_r0 g /\ p IN ns_pf_pulse_dset c g lab
     ==> lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_Edom c g lab /\
         p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
         &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab /\
         &1 <= ns_shelld c p /\ &0 < ns_shellw c p /\ ns_shellw c p <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_dset; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
    ASM_SIMP_TAC[SUBSET];
    MP_TAC(ISPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
    ASM_SIMP_TAC[]]);;

(* The strong fields as weight-one classes on the domain dset.             *)
let NS_PF_PULSE_STRONG_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ ns69_fixed c /\ &0 < ns69g_r0 g /\
     (!lab. lab IN ns_labels c g ==> &1 <= ns_bS (ns_lband lab))
     ==> ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
                   (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. &1) (&0)
                   (ns_lnorm c g us) /\
         ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
                   (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. &1) (&0)
                   (ns_lnormd c g us) /\
         (!m. ?Cb b. !l lab p i j.
                ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ LENGTH l <= m /\
                p IN ns_pf_pulse_dset c g lab
                ==> norm(iterated_partial l (\q. lift(Bl lab q$i$j)) p) <=
                    Cb * (ns_bS (ns_lband lab) * ns_shelld c p) pow b) /\
         (!m. ?Cb b. !l lab p i j.
                ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ LENGTH l <= m /\
                p IN ns_pf_pulse_dset c g lab
                ==> norm(iterated_partial l (\q. lift(Bf lab q$i$j)) p) <=
                    Cb * (ns_bS (ns_lband lab) * ns_shelld c p) pow b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] NS_PF_PULSE_STRONG_JETS_UNIF2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m. ?Cs bs. &0 <= Cs /\
          !l lab p i j. ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ LENGTH l <= m /\
                        p IN ns_pf_pulse_dset c g lab
                        ==> norm(iterated_partial l (ns_lnorm c g us lab) p) <=
                            Cs * (ns_bS (ns_lband lab) * ns_shelld c p) pow bs /\
                            norm(iterated_partial l (ns_lnormd c g us lab) p) <=
                            Cs * (ns_bS (ns_lband lab) * ns_shelld c p) pow bs /\
                            norm(iterated_partial l (\q. lift((Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2) lab q$i$j)) p) <=
                            Cs * (ns_bS (ns_lband lab) * ns_shelld c p) pow bs /\
                            norm(iterated_partial l (\q. lift((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab q$i$j)) p) <=
                            Cs * (ns_bS (ns_lband lab) * ns_shelld c p) pow bs`
  (LABEL_TAC "uj") THENL
   [X_GEN_TAC `m:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `bs:num` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`Cs:real`; `bs:num`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
           NS_PF_PULSE_DSET_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `Cs * ns_bS (ns_lband lab) pow bs <=
                  Cs * (ns_bS (ns_lband lab) * ns_shelld c p) pow bs` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      SUBGOAL_THEN `&1 <= ns_bS (ns_lband lab)` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`;
                                  `i:num`; `j:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l` THEN
      REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_WB_OF_UNIFORM THEN X_GEN_TAC `m:num` THEN
    USE_THEN "uj" (MP_TAC o SPEC `m:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `bs:num` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`Cs:real`; `bs:num`] THEN
    REWRITE_TAC[RPOW_0; REAL_MUL_LID; REAL_MUL_RID] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`;
                                  `1`; `1`]) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_CLASSES_WB_OF_UNIFORM THEN X_GEN_TAC `m:num` THEN
    USE_THEN "uj" (MP_TAC o SPEC `m:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `bs:num` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`Cs:real`; `bs:num`] THEN
    REWRITE_TAC[RPOW_0; REAL_MUL_LID; REAL_MUL_RID] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`;
                                  `1`; `1`]) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `m:num` THEN USE_THEN "uj" (MP_TAC o SPEC `m:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `bs:num` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`Cs:real`; `bs:num`] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `m:num` THEN USE_THEN "uj" (MP_TAC o SPEC `m:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `bs:num` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`Cs:real`; `bs:num`] THEN ASM_SIMP_TAC[]]);;

(* Lower bound for |n|^2 on the closed label domains (threshold 8 C/S <= c1). *)
let NS_PF_PULSE_NNORM_LOWER = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     p IN ns_Ecl c g lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab /\
     &0 < ns_bS (ns_lband lab) /\ &8 * (C / ns_bS (ns_lband lab)) <= c1
     ==> c1 pow 2 / &4 <= ns_lnorm c g us lab p dot ns_lnorm c g us lab p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_PULSE_STRONG_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_LK_UNIT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`ns_lnorm c g us lab p`; `ns_lBs c g us lab`;
                 `ns_lslope c g us lab (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))`;
                 `ns_lK c g lab$1`; `ns_lK c g lab$2`] NS_PF_PULSE_TAU_NEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ABBREV_TAC `n = ns_lnorm c g us lab p` THEN
  SUBGOAL_THEN `C / ns_bS (ns_lband lab) <= c1 / &8` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c1 / &2 <= sqrt((n:real^3)$2 pow 2 + n$3 pow 2)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `ns_lnormd c g us lab p` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(c1 / &2) pow 2 <= (n:real^3)$2 pow 2 + n$3 pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `(n:real^3)$2 pow 2 + n$3 pow 2 = sqrt(n$2 pow 2 + n$3 pow 2) pow 2` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SQRT_POW_2 THEN
      MP_TAC(SPEC `(n:real^3)$2` REAL_LE_POW_2) THEN MP_TAC(SPEC `(n:real^3)$3` REAL_LE_POW_2) THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[DOT_3] THEN MP_TAC(SPEC `(n:real^3)$1` REAL_LE_POW_2) THEN
  UNDISCH_TAC `(c1 / &2) pow 2 <= (n:real^3)$2 pow 2 + n$3 pow 2` THEN
  REWRITE_TAC[REAL_POW_2; REAL_POW_DIV] THEN REAL_ARITH_TAC);;
let ns_pf_pulse_udom = new_definition
 `ns_pf_pulse_udom (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) =
    if lab IN ns_labels c g then ns_Edom c g lab else {}`;;

(* Standing side conditions of the class bounds on dset.                  *)
let NS_PF_PULSE_DSET_SIDE = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_fixed c /\ &0 < ns69g_r0 g /\ (!lab. lab IN ns_labels c g ==> &1 <= ns_bS (ns_lband lab))
     ==> (!lab. open(ns_pf_pulse_udom c g lab) /\
                ns_pf_pulse_dset c g lab SUBSET ns_pf_pulse_udom c g lab) /\
         (!lab p. p IN ns_pf_pulse_dset c g lab
                  ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\
                      &0 <= sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) /\
                      &0 <= &1) /\
         (!lab. &0 < ns_beps (ns69_h c) (ns_lband lab))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_BEPS; REAL_POS] THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_udom] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; OPEN_EMPTY] THEN
    REWRITE_TAC[SUBSET; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]
             NS_PF_PULSE_DSET_FACTS) THEN ASM_SIMP_TAC[];
      UNDISCH_TAC `x IN ns_pf_pulse_dset c g lab` THEN
      ASM_REWRITE_TAC[ns_pf_pulse_dset; IN_ELIM_THM]];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
           NS_PF_PULSE_DSET_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_POS];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE; NS_PF_PULSE_LENV_POS]]]);;

(* Real and imaginary parts of three complex class families as real^3.     *)
let NS_PF_PULSE_WB_REIM3 = prove
 (`!(s:A->real^M->bool) U E S lg w alpha (a:A->num->real^M->complex).
     (!j. open (U j) /\ s j SUBSET U j) /\ (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\
     (!j. &0 < E j) /\
     (!k. 1 <= k /\ k <= 3
          ==> (!j. smooth_map_on (U j) (a j k)) /\ ns_wbound s E S lg w alpha (\j. a j k))
     ==> ns_wbound s E S lg w alpha (\j x. vector[Re(a j 1 x); Re(a j 2 x); Re(a j 3 x)]:real^3) /\
         ns_wbound s E S lg w alpha (\j x. vector[Im(a j 1 x); Im(a j 2 x); Im(a j 3 x)]:real^3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k (P:complex->real). 1 <= k /\ k <= 3 /\ linear(\z:complex. lift(P z))
        ==> (!j. smooth_map_on (U j) (\x. P((a:A->num->real^M->complex) j k x) % basis k:real^3)) /\
            ns_wbound (s:A->real^M->bool) E S lg w alpha (\j x. P(a j k x) % basis k:real^3)`
  (LABEL_TAC "pc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `linear(\z:complex. P z % basis k:real^3)` ASSUME_TAC THENL
     [UNDISCH_TAC `linear(\z:complex. lift((P:complex->real) z))` THEN
      REWRITE_TAC[linear; GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
      SIMP_TAC[VECTOR_ADD_RDISTRIB; VECTOR_MUL_ASSOC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(\x. (P:complex->real)((a:A->num->real^M->complex) j k x) % basis k:real^3) =
                    (\z:complex. P z % basis k) o (a j k)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                     `lg:A->real^M->real`; `w:A->real^M->real`; `alpha:real`;
                     `\j. (a:A->num->real^M->complex) j k`;
                     `\z:complex. (P:complex->real) z % basis k:real^3`] NS_PF_PULSE_WB_LINEAR) THEN
      ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN `linear(\z:complex. lift(Re z)) /\ linear(\z:complex. lift(Im z))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[linear; RE_ADD; IM_ADD; RE_CMUL; IM_CMUL; LIFT_ADD; LIFT_CMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(P:complex->real). linear(\z:complex. lift(P z))
        ==> ns_wbound (s:A->real^M->bool) E S lg w alpha
              (\j x. vector[P((a:A->num->real^M->complex) j 1 x); P(a j 2 x); P(a j 3 x)]:real^3)`
  (fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\j x. vector[(P:complex->real)((a:A->num->real^M->complex) j 1 x); P(a j 2 x); P(a j 3 x)]:real^3) =
    (\j x. P(a j 1 x) % basis 1 + (\j x. P(a j 2 x) % basis 2 + P(a j 3 x) % basis 3) j x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "pc" (fun th -> MP_TAC(SPECL [`1`; `P:complex->real`] th) THEN
                              MP_TAC(SPECL [`2`; `P:complex->real`] th) THEN
                              MP_TAC(SPECL [`3`; `P:complex->real`] th)) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN EXISTS_TAC `U:A->real^M->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[ETA_AX] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN EXISTS_TAC `U:A->real^M->bool` THEN
  ASM_SIMP_TAC[ETA_AX]);;
(* The real and imaginary source parts are in the class on dset.          *)
let NS_PF_PULSE_SRC_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ &0 < ns69g_r0 g /\ (!lab. lab IN ns_labels c g ==> &1 <= ns_bS (ns_lband lab)) /\
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab i))
     ==> (!lab. smooth_map_on (ns_pf_pulse_udom c g lab) (ns_revec (f lab)) /\
                smooth_map_on (ns_pf_pulse_udom c g lab) (ns_imvec (f lab))) /\
         ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
                   (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
                   alpha (\lab. ns_revec (f lab)) /\
         ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
                   (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
                   alpha (\lab. ns_imvec (f lab))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PULSE_DSET_SIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[ns_pf_pulse_udom] THEN
    COND_CASES_TAC THEN REWRITE_TAC[NS_PF_CLASSES_SMOOTH_EMPTY] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                   `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                   `lab:num#(int#int#int)#bool`] NS_PF_PULSE_SRC_FACTS) THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                 `alpha:real`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`]
         NS_PF_PULSE_WB_REIM3) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ns_wcls_cut" with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[ns_wcls_cut; ns_wcls] THEN STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[ns_pf_pulse_udom] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_SMOOTH_EMPTY];
      MATCH_MP_TAC NS_PF_PULSE_WBOUND_MONO THEN
      EXISTS_TAC `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                          p IN ns_cshell c /\ &0 <= ns_vcoord c g lab (sndcart p) /\
                          ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
      ASM_REWRITE_TAC[ETA_AX] THEN
      REWRITE_TAC[SUBSET; ns_pf_pulse_dset; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\j x. vector[Re((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) j 1 x);
                  Re(f j 2 x); Re(f j 3 x)]:real^3) = (\lab. ns_revec (f lab)) /\
    (\j x. vector[Im(f j 1 x); Im(f j 2 x); Im(f j 3 x)]:real^3) = (\lab. ns_imvec (f lab))`
  (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; ns_revec; ns_imvec]);;
(* Smoothness of the normal on the restricted domains.                    *)
let NS_PF_PULSE_UDOM_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ &0 < c1
     ==> smooth_map_on (ns_pf_pulse_udom c g lab) (ns_lnorm c g us lab) /\
         smooth_map_on (ns_pf_pulse_udom c g lab) (ns_lnormd c g us lab) /\
         (!i j. smooth_map_on (ns_pf_pulse_udom c g lab) (\p. lift(Bl lab p$i$j)) /\
                smooth_map_on (ns_pf_pulse_udom c g lab) (\p. lift(Bf lab p$i$j))) /\
         (!p. p IN ns_pf_pulse_udom c g lab
              ==> ~(ns_lnorm c g us lab p dot ns_lnorm c g us lab p = &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_pulse_udom] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NS_PF_CLASSES_SMOOTH_EMPTY; NOT_IN_EMPTY] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_PULSE_FRAME_NONDEG) THEN
  ASM_SIMP_TAC[]);;

(* The reciprocal 1/|n|^2 is a weight-one class on dset.                    *)
let NS_PF_PULSE_RN_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ &0 < c1 /\ ns69_fixed c /\ &0 < ns69g_r0 g /\
     (!lab. lab IN ns_labels c g
            ==> &1 <= ns_bS (ns_lband lab) /\ &8 * (C / ns_bS (ns_lband lab)) <= c1)
     ==> ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
                   (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. &1) (&0)
                   (\lab p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PULSE_DSET_SIDE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] NS_PF_PULSE_STRONG_WB) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(GEN `lab:num#(int#int#int)#bool`
    (ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
             `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
             `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
             `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
             `lab:num#(int#int#int)#bool`] NS_PF_PULSE_UDOM_SMOOTH)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
              (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. &1) (&0)
              (\lab p. lift(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_WB_WEIGHT THEN
    EXISTS_TAC `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1 * &1` THEN
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_LE_REFL; REAL_POS] THEN
    MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`;
                   `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `&0`; `&0`;
                   `\(u:real^3) (v:real^3). lift(u dot v)`;
                   `ns_lnorm c g us`; `ns_lnorm c g us`] NS_PF_CLASSES_WB_BILINEAR) THEN
    ASM_SIMP_TAC[BILINEAR_DOT; REAL_ADD_LID; REAL_POS] THEN
    REWRITE_TAC[REAL_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\lab p. lift(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)`;
                 `c1 pow 2 / &4`] NS_PF_PULSE_WB_RECIP) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
           NS_PF_PULSE_DSET_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_PULSE_NNORM_LOWER) THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    MP_TAC(ISPEC `ns_lnorm c g us lab p` DOT_POS_LE) THEN REAL_ARITH_TAC]);;
(* Normalization of weight, exponent and function inside ns_wbound.        *)
let NS_PF_PULSE_WB_EQ = prove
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

(* The source of the frame ODE, -Bl Q with Q the normal projection of a     *)
(* class field, is in the class on dset.                                    *)
let NS_PF_PULSE_QG_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E
    (Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) alpha.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ &0 < c1 /\ ns69_fixed c /\ &0 < ns69g_r0 g /\
     (!lab. lab IN ns_labels c g
            ==> &1 <= ns_bS (ns_lband lab) /\ &8 * (C / ns_bS (ns_lband lab)) <= c1) /\
     (!lab. smooth_map_on (ns_pf_pulse_udom c g lab) (Fs lab)) /\
     ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha Fs
     ==> (!lab. smooth_map_on (ns_pf_pulse_udom c g lab)
                  (\p. --(Bl lab p ** ns_pf_pulse_qproj c g us lab (Fs lab) p))) /\
         ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha (\lab p. --(Bl lab p ** ns_pf_pulse_qproj c g us lab (Fs lab) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PULSE_DSET_SIDE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] NS_PF_PULSE_STRONG_WB) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] NS_PF_PULSE_RN_WB) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(GEN `lab:num#(int#int#int)#bool`
    (ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
             `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
             `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
             `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
             `lab:num#(int#int#int)#bool`] NS_PF_PULSE_UDOM_SMOOTH)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `wf = \(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                     sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))` THEN
  SUBGOAL_THEN `!lab p. p IN ns_pf_pulse_dset c g lab
                        ==> &0 <= (wf:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p`
  ASSUME_TAC THENL [EXPAND_TAC "wf" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* smoothness of the pieces *)
  SUBGOAL_THEN
   `!lab. smooth_map_on (ns_pf_pulse_udom c g lab)
            (\p. lift(ns_lnorm c g us lab p dot (Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p)) /\
          smooth_map_on (ns_pf_pulse_udom c g lab)
            (\p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))) /\
          smooth_map_on (ns_pf_pulse_udom c g lab)
            (\p. lift((ns_lnorm c g us lab p dot Fs lab p) *
                      inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))) /\
          smooth_map_on (ns_pf_pulse_udom c g lab)
            (\p. ((ns_lnorm c g us lab p dot Fs lab p) *
                  inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)) % ns_lnorm c g us lab p) /\
          smooth_map_on (ns_pf_pulse_udom c g lab) (ns_pf_pulse_qproj c g us lab (Fs lab))`
  (LABEL_TAC "sm") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `smooth_map_on (ns_pf_pulse_udom c g lab)
                    (\p. lift(ns_lnorm c g us lab p dot (Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p)) /\
                  smooth_map_on (ns_pf_pulse_udom c g lab)
                    (\p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX];
        MP_TAC(ISPECL [`ns_pf_pulse_udom c g lab`;
                       `\p. lift(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)`]
               SMOOTH_MAP_ON_LIFT_INV) THEN
        REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX]];
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on (ns_pf_pulse_udom c g lab)
                    (\p. lift((ns_lnorm c g us lab p dot (Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p) *
                              inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ns_pf_pulse_udom c g lab`;
                     `\p. lift(ns_lnorm c g us lab p dot (Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p)`;
                     `\p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`]
             SMOOTH_MAP_ON_LIFT_MUL) THEN
      ASM_REWRITE_TAC[LIFT_DROP];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_pf_pulse_udom c g lab`;
                     `\p. lift((ns_lnorm c g us lab p dot (Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p) *
                               inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`;
                     `ns_lnorm c g us lab`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
      ASM_REWRITE_TAC[LIFT_DROP];
      MATCH_MP_TAC NS_PF_PULSE_QPROJ_SMOOTH THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `linear(\v:real^3. --v) /\ linear(\v:real^2. --v)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[linear] THEN CONJ_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  (* n . F *)
  SUBGOAL_THEN
   `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
      (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) wf alpha
      (\lab p. lift(ns_lnorm c g us lab p dot (Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`;
                   `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`;
                   `wf:num#(int#int#int)#bool->real^(3,2)finite_sum->real`; `&0`; `alpha:real`;
                   `\(u:real^3) (v:real^3). lift(u dot v)`;
                   `ns_lnorm c g us`; `Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`]
           NS_PF_CLASSES_WB_BILINEAR) THEN
    ASM_SIMP_TAC[BILINEAR_DOT; REAL_POS] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_ADD_LID; REAL_LE_REFL];
    ALL_TAC] THEN
  (* (n . F) / |n|^2 *)
  SUBGOAL_THEN
   `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
      (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) wf alpha
      (\lab p. lift((ns_lnorm c g us lab p dot (Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p) *
                    inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`;
                   `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `wf:num#(int#int#int)#bool->real^(3,2)finite_sum->real`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `alpha:real`; `&0`;
                   `\(u:real^1) (v:real^1). lift(drop u * drop v)`;
                   `\lab p. lift(ns_lnorm c g us lab p dot (Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p)`;
                   `\lab p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`]
           NS_PF_CLASSES_WB_BILINEAR) THEN
    ASM_SIMP_TAC[BILINEAR_LIFT_MUL; REAL_POS; ETA_AX] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_RID; REAL_ADD_RID; REAL_LE_REFL; LIFT_DROP];
    ALL_TAC] THEN
  (* ((n . F) / |n|^2) n *)
  SUBGOAL_THEN
   `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
      (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) wf alpha
      (\lab p. ((ns_lnorm c g us lab p dot (Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p) *
                inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)) % ns_lnorm c g us lab p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`;
                   `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `wf:num#(int#int#int)#bool->real^(3,2)finite_sum->real`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `alpha:real`; `&0`;
                   `\lab p. lift((ns_lnorm c g us lab p dot (Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p) *
                                 inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`;
                   `ns_lnorm c g us`] NS_PF_CLASSES_WB_DROPMUL) THEN
    ASM_SIMP_TAC[REAL_POS; ETA_AX] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_RID; REAL_ADD_RID; REAL_LE_REFL; LIFT_DROP];
    ALL_TAC] THEN
  (* the projection Q = F - ((n . F) / |n|^2) n *)
  SUBGOAL_THEN
   `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
      (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) wf alpha
      (\lab p. ns_pf_pulse_qproj c g us lab ((Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab) p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`;
                   `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `wf:num#(int#int#int)#bool->real^(3,2)finite_sum->real`; `alpha:real`;
                   `\lab p. ((ns_lnorm c g us lab p dot (Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p) *
                             inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)) % ns_lnorm c g us lab p`;
                   `\v:real^3. --v`] NS_PF_PULSE_WB_LINEAR) THEN
    ASM_SIMP_TAC[ETA_AX] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`;
                   `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `wf:num#(int#int#int)#bool->real^(3,2)finite_sum->real`; `alpha:real`;
                   `Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                   `\lab p. --(((ns_lnorm c g us lab p dot (Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p) *
                               inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)) % ns_lnorm c g us lab p)`]
           NS_PF_CLASSES_WB_ADD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_NEG_OPEN THEN ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_LE_REFL] THEN REWRITE_TAC[ns_pf_pulse_qproj; real_div] THEN
    REPEAT GEN_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_NEG_OPEN THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `wf:num#(int#int#int)#bool->real^(3,2)finite_sum->real`; `alpha:real`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `\lab p. ns_pf_pulse_qproj c g us lab ((Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab) p`]
         NS_PF_PULSE_WB_MATVEC1) THEN
  ASM_SIMP_TAC[ETA_AX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `wf:num#(int#int#int)#bool->real^(3,2)finite_sum->real`; `alpha:real`;
                 `\lab p. (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2) lab p **
                          ns_pf_pulse_qproj c g us lab ((Fs:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab) p`;
                 `\v:real^2. --v`] NS_PF_PULSE_WB_LINEAR) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[ETA_AX]);;
(* The frame matrix with damping factor mm >= 1: log-norm, jets, zero data. *)
let NS_PF_PULSE_LDAMP_POS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab p. &0 <= ns_ldamp c g us lab p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ldamp] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_beps] THEN MATCH_MP_TAC RPOW_POS_LE THEN
    REWRITE_TAC[ns_bQ] THEN SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS];
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2; DOT_POS_LE]]);;

let NS_PF_PULSE_M2MM_SPLIT = prove
 (`!(c:ns69ctx) (g:ns69geo) us (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab mm y (v:real^2).
     ns_pf_pulse_M2 c g us E lab mm y ** v =
     ns_pf_pulse_M2 c g us E lab (&1) y ** v +
     ((&1 - mm) * ns_ldamp c g us lab (ns_pf_pulse_phi c lab y)) % v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_pf_pulse_M2; MATRIX_VECTOR_MUL_ADD_RDISTRIB; MATRIX_VECTOR_MUL_SUB_RDISTRIB;
              MATRIX_VECTOR_LMUL; MATRIX_VECTOR_MUL_LID] THEN
  VECTOR_ARITH_TAC);;

let NS_PF_PULSE_M2MM_LOGNORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab q w (y:real^2) mm.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     q IN ns_pf_pulse_X c g lab /\ &0 <= w /\ w <= ns_Ls c g lab /\ &1 <= mm
     ==> y dot (ns_pf_pulse_M2 c g us E lab mm (pastecart q (lift w)) ** y) <=
         (ns_lrate c g us lab w + (&2 * C) / ns_bS (ns_lband lab)) * (y dot y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[NS_PF_PULSE_M2MM_SPLIT] THEN
  REWRITE_TAC[DOT_RADD; DOT_RMUL] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`; `w:real`; `y:real^2`]
         NS_PF_PULSE_M2_LOGNORM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                 `ns_pf_pulse_phi c lab (pastecart q (lift w))`] NS_PF_PULSE_LDAMP_POS) THEN
  MP_TAC(ISPEC `y:real^2` DOT_POS_LE) THEN
  ABBREV_TAC `d = ns_ldamp c g us lab (ns_pf_pulse_phi c lab (pastecart q (lift w)))` THEN
  ABBREV_TAC `yy = (y:real^2) dot y` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= ((mm - &1) * d) * yy` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_PF_PULSE_INITF_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us Bl E lab mm (Q:real^(3,2)finite_sum->real^3) zf
    (x:real^(3,2)finite_sum) l.
     &0 < ns69g_r0 g /\ open(ns_Edom c g lab) /\ ns_pf_pulse_zsolf c g us Bl E lab mm Q (zf lab) /\
     x IN ns_pf_pulse_X c g lab /\ &0 <= ns_Ls c g lab /\ ALL (\i. 1 <= i /\ i <= 5) l
     ==> iterated_partial l (zf lab) (pastecart x (lift(&0))) = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pf_pulse_zsolf c g us Bl E lab mm Q (zf lab)`) THEN
  REWRITE_TAC[ns_pf_pulse_zsolf] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `pastecart x (lift(&0)) IN ns_pf_pulse_W c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_X_IN_W THEN ASM_REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `ns_pf_pulse_W c g lab`;
                 `(zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab`; `&0`]
         NS_PF_PULSE_SLICE_PARTIAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `{q:real^(3,2)finite_sum | pastecart q (lift(&0)) IN ns_pf_pulse_W c g lab}`;
                 `\q. (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab
                        (pastecart q (lift(&0)))`;
                 `\q:real^(3,2)finite_sum. vec 0:real^2`;
                 `x:real^(3,2)finite_sum`] NS_JET_ITERATED_PARTIAL_LOCAL_AT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
      MATCH_MP_TAC CONTINUOUS_PASTECART THEN REWRITE_TAC[CONTINUOUS_CONST; CONTINUOUS_AT_ID];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN COND_CASES_TAC THEN REWRITE_TAC[]);;
let NS_PF_PULSE_NORM_ADD_CMUL_LE = prove
 (`!(a:real^N) b k A B. norm a <= A /\ abs k * norm b <= B ==> norm(a + k % b) <= A + B`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPECL [`a:real^N`; `k % b:real^N`] NORM_TRIANGLE) THEN
  REWRITE_TAC[NORM_MUL] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PULSE_M2MM_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E mm.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ &0 < c1 /\ &0 < us /\ &0 < ns69g_r0 g /\
     &0 <= ns69_h c /\ ns69_h c <= &1 /\ (!lab. open(ns_Edom c g lab)) /\
     (!lab. lab IN ns_labels c g ==> 6 <= ns_lband lab)
     ==> !l. ALL (\i. 1 <= i /\ i <= 6) l
             ==> ?Cm bm. !lab x v i j.
                   lab IN ns_labels c g /\ x IN ns_pf_pulse_X c g lab /\ &0 <= v /\
                   v <= ns_Ls c g lab
                   ==> norm(iterated_partial l
                              (\y. lift(ns_pf_pulse_M2 c g us E lab mm y$i$j))
                              (pastecart x (lift v))) <=
                       Cm * ns_bS (ns_lband lab) pow bm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  ABBREV_TAC `m = LENGTH(l:num list)` THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] NS_PF_PULSE_M2_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cm:real` (X_CHOOSE_THEN `bm:num` (LABEL_TAC "m1"))) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`]
         NS_PF_PULSE_STRONG_JETS_UNIF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `bs:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "u0")))) THEN
  ABBREV_TAC `Kp = &5 * (&1 + norm ns_vt)` THEN
  SUBGOAL_THEN `&0 <= Kp` ASSUME_TAC THENL
   [EXPAND_TAC "Kp" THEN MP_TAC(ISPEC `ns_vt` NORM_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`abs Cm + abs(&1 - mm) * Kp pow m * (C / c1 pow 2 * (&2 pow m * &1 * Cs * Cs))`;
    `bm + 2 * bs`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`; `v:real`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\f:real^((3,2)finite_sum,1)finite_sum->real^1.
                    norm(iterated_partial l f (pastecart x (lift v))) <=
                    (abs Cm + abs(&1 - mm) * Kp pow m * (C / c1 pow 2 * (&2 pow m * &1 * Cs * Cs))) *
                    ns_bS (ns_lband lab) pow (bm + 2 * bs)`;
                 `ns_pf_pulse_M2 c g us E lab mm`] NS_PF_PULSE_ENTRIES_ALL_P) THEN
  REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `pastecart x (lift v) IN ns_pf_pulse_W c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_X_IN_W THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`;
                 `v:real`] NS_PF_PULSE_X_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `p0 = ns_pf_pulse_phi c lab (pastecart x (lift v))` THEN
  SUBGOAL_THEN `(p0:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_ECL_EDOM) THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_CFAC_LE1) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `T0 = ns_bS (ns_lband lab) pow bs` THEN
  SUBGOAL_THEN `&1 <= T0` ASSUME_TAC THENL
   [EXPAND_TAC "T0" THEN MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l'. ALL (\k. 1 <= k /\ k <= 5) l' /\ LENGTH l' <= m
         ==> norm(iterated_partial l' (\q. lift(ns_ldamp c g us lab q)) p0) <=
             C / c1 pow 2 * (&2 pow m * &1 * (Cs * T0) * (Cs * T0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_LDAMP_JETS THEN
    MAP_EVERY EXISTS_TAC [`Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN EXPAND_TAC "T0" THEN
    USE_THEN "u0" (MP_TAC o SPECL [`l':num list`; `lab:num#(int#int#int)#bool`; `p0:real^(3,2)finite_sum`;
                                   `1`; `1`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C / c1 pow 2 * (&2 pow m * &1 * (Cs * T0) * (Cs * T0))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      SIMP_TAC[REAL_POW_LE; REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(iterated_partial l
           (\y. lift(ns_ldamp c g us lab (ns_pf_pulse_phi c lab y)))
           (pastecart (x:real^(3,2)finite_sum) (lift v))) <=
    Kp pow m * (C / c1 pow 2 * (&2 pow m * &1 * (Cs * T0) * (Cs * T0)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `\q. lift(ns_ldamp c g us lab q)`;
                   `m:num`; `C / c1 pow 2 * (&2 pow m * &1 * (Cs * T0) * (Cs * T0))`;
                   `pastecart (x:real^(3,2)finite_sum) (lift v)`]
           NS_PF_PULSE_PHI_JETS) THEN
    ASM_SIMP_TAC[NS_PF_PULSE_LDAMP_SMOOTH; REAL_LT_IMP_LE] THEN
    DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. lift(ns_pf_pulse_M2 c g us E lab mm y$i$j)) =
    (\y. lift(ns_pf_pulse_M2 c g us E lab (&1) y$i$j) +
         ((&1 - mm) * (if i = j then &1 else &0)) % lift(ns_ldamp c g us lab (ns_pf_pulse_phi c lab y)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_pulse_M2; MATRIX_SUB_COMPONENT; MATRIX_ADD_COMPONENT;
                MATRIX_CMUL_COMPONENT] THEN
    ASM_SIMP_TAC[MAT_COMPONENT; DIMINDEX_2] THEN
    REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD; LIFT_EQ] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_pf_pulse_W c g lab) (\y. lift(ns_pf_pulse_M2 c g us E lab (&1) y$i$j)) /\
    smooth_map_on (ns_pf_pulse_W c g lab) (\y. lift(ns_ldamp c g us lab (ns_pf_pulse_phi c lab y)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `lab:num#(int#int#int)#bool`; `&1`; `ns_pf_pulse_W c g lab`] NS_PF_PULSE_M2_SMOOTH) THEN
      ASM_SIMP_TAC[NS_PF_PULSE_PHI_IN_EDOM];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                     `ns_pf_pulse_W c g lab`; `\p. lift(ns_ldamp c g us lab p)`]
             NS_PF_PULSE_COMPOSE_PHI_SMOOTH) THEN
      ASM_SIMP_TAC[NS_PF_PULSE_LDAMP_SMOOTH; NS_PF_PULSE_PHI_IN_EDOM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `ns_pf_pulse_W c g lab`;
                 `\y. lift(ns_pf_pulse_M2 c g us E lab (&1) y$i$j)`;
                 `\y. ((&1 - mm) * (if (i:num) = j then &1 else &0)) %
                      lift(ns_ldamp c g us lab (ns_pf_pulse_phi c lab y))`;
                 `pastecart (x:real^(3,2)finite_sum) (lift v)`] NS_FL_ITERATED_PARTIAL_ADD) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CMUL_OPEN] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `ns_pf_pulse_W c g lab`; `(&1 - mm) * (if (i:num) = j then &1 else &0)`;
                 `\y. lift(ns_ldamp c g us lab (ns_pf_pulse_phi c lab y))`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `pastecart (x:real^(3,2)finite_sum) (lift v)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "m1" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`; `v:real`;
                                    `i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs((&1 - mm) * (if (i:num) = j then &1 else &0)) <= abs(&1 - mm)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_ABS_NUM] THEN
    REWRITE_TAC[REAL_ABS_POS; REAL_MUL_RID; REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `Sb = ns_bS (ns_lband lab)` THEN
  SUBGOAL_THEN `Sb pow bm <= Sb pow (bm + 2 * bs) /\ T0 * T0 <= Sb pow (bm + 2 * bs)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `Sb pow bm` THEN REWRITE_TAC[REAL_LE_REFL] THEN MATCH_MP_TAC REAL_POW_MONO THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      EXISTS_TAC `Sb pow (2 * bs)` THEN CONJ_TAC THENL
       [EXPAND_TAC "T0" THEN REWRITE_TAC[GSYM REAL_POW_ADD; MULT_2; REAL_LE_REFL];
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC NS_PF_PULSE_NORM_ADD_CMUL_LE THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `Cm * Sb pow bm` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `abs Cm * Sb pow bm` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ARITH `x <= abs x`] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs(&1 - mm) * Kp pow m * (C / c1 pow 2 * (&2 pow m * &1 * (Cs * T0) * (Cs * T0)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(&1 - mm) * Kp pow m * (C / c1 pow 2 * (&2 pow m * &1 * (Cs * T0) * (Cs * T0))) =
    (abs(&1 - mm) * Kp pow m * (C / c1 pow 2 * (&2 pow m * &1 * Cs * Cs))) * (T0 * T0)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[REAL_POW_LE; REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]]);;
(* Base points of the shell: the frame-ODE domain for the class bounds.    *)
let ns_pf_pulse_Xf = new_definition
 `ns_pf_pulse_Xf (c:ns69ctx) (g:ns69geo) lab =
    {q:real^(3,2)finite_sum | q IN ns_pf_pulse_X c g lab /\ q IN ns_cshell c}`;;

let NS_PF_PULSE_XF_DSET = prove
 (`!(c:ns69ctx) (g:ns69geo) lab q w.
     lab IN ns_labels c g /\ q IN ns_pf_pulse_Xf c g lab /\ &0 <= w /\ w <= ns_Ls c g lab
     ==> ns_pf_pulse_phi c lab (pastecart q (lift w)) IN ns_pf_pulse_dset c g lab /\
         fstcart(ns_pf_pulse_phi c lab (pastecart q (lift w))) = fstcart q /\
         ns_vcoord c g lab (sndcart(ns_pf_pulse_phi c lab (pastecart q (lift w)))) = w /\
         ns_shelld c (ns_pf_pulse_phi c lab (pastecart q (lift w))) = ns_shelld c q /\
         ns_shellw c (ns_pf_pulse_phi c lab (pastecart q (lift w))) = ns_shellw c q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_Xf; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`;
                 `w:real`] NS_PF_PULSE_X_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fstcart(ns_pf_pulse_phi c lab (pastecart q (lift w))) = fstcart q` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_phi; FSTCART_PASTECART]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_shelld; ns_shellw] THEN
  REWRITE_TAC[ns_pf_pulse_dset; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `q IN ns_cshell c` THEN
  REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

(* Jets of a class field read through the pulse coordinates phi.          *)
let NS_PF_PULSE_GPHI_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (G:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) alpha.
     ns69_fixed c /\ &0 < ns69g_r0 g /\
     (!lab. lab IN ns_labels c g ==> 6 <= ns_lband lab /\ &1 <= ns_bS (ns_lband lab)) /\
     (!lab. smooth_map_on (ns_pf_pulse_udom c g lab) (G lab)) /\
     ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha G
     ==> !l. ALL (\i. 1 <= i /\ i <= 6) l
             ==> ?Cg bg. !lab x v.
                   lab IN ns_labels c g /\ x IN ns_pf_pulse_Xf c g lab /\ &0 <= v /\
                   v <= ns_Ls c g lab
                   ==> norm(iterated_partial l (\y. G lab (ns_pf_pulse_phi c lab y))
                              (pastecart x (lift v))) <=
                       Cg * (ns_bS (ns_lband lab) * ns_shelld c x) pow bg *
                       (ns_beps (ns69_h c) (ns_lband lab) rpow alpha * sqrt(ns_shellw c x)) *
                       exp(real_integral(real_interval[&0,v]) (ns_lrate c g us lab) -
                           real_integral(real_interval[&0,ns_Ls c g lab / &2]) (ns_lrate c g us lab))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  ABBREV_TAC `m = LENGTH(l:num list)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PULSE_DSET_SIDE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`;
                 `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                 `alpha:real`; `G:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`]
         NS_PF_CLASSES_WB_UNIFORM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `b0:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gu")))) THEN
  ABBREV_TAC `Kp = &5 * (&1 + norm ns_vt)` THEN
  SUBGOAL_THEN `&0 <= Kp` ASSUME_TAC THENL
   [EXPAND_TAC "Kp" THEN MP_TAC(ISPEC `ns_vt` NORM_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`Kp pow m * C0`; `b0:num`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`; `v:real`] THEN
  STRIP_TAC THEN
  ABBREV_TAC `p0 = ns_pf_pulse_phi c lab (pastecart x (lift v))` THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`;
                 `v:real`] NS_PF_PULSE_XF_DSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_CFAC_LE1) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_pf_pulse_udom c g lab = ns_Edom c g lab` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pf_pulse_udom]; ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_Edom c g lab)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `pastecart x (lift v) IN ns_pf_pulse_W c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_X_IN_W THEN
    UNDISCH_TAC `x IN ns_pf_pulse_Xf c g lab` THEN REWRITE_TAC[ns_pf_pulse_Xf; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `A0 = C0 * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                   (ns_bS (ns_lband lab) * ns_shelld c x) pow b0 *
                   (sqrt(ns_shellw c x) * ns_lenv c g us lab v)` THEN
  SUBGOAL_THEN `&1 <= ns_shelld c x /\ &0 < ns_shellw c x /\ &1 <= ns_bS (ns_lband lab)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p0:real^(3,2)finite_sum`]
           NS_PF_PULSE_DSET_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= A0` ASSUME_TAC THENL
   [EXPAND_TAC "A0" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE; NS_PF_PULSE_LENV_POS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `(G:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab`;
                 `m:num`; `A0:real`; `pastecart (x:real^(3,2)finite_sum) (lift v)`]
         NS_PF_PULSE_PHI_JETS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `G:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN
      REMOVE_THEN "gu" (MP_TAC o SPECL [`l':num list`; `lab:num#(int#int#int)#bool`; `p0:real^(3,2)finite_sum`]) THEN
      ASM_REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `v:real`]
         NS_PF_PULSE_LENV_EXP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  EXPAND_TAC "A0" THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC);;
(* Weighted jets of the forced frame solution (ODE_JETS_SET with the class  *)
(* weights S shelld and eps^alpha sqrt(shellw)).                            *)
let NS_PF_PULSE_ZF_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zf mm
    (Q:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) alpha.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ &0 < c1 /\ &0 < us /\ ns69_fixed c /\
     ns_slot_system c g /\
     (!lab. lab IN ns_labels c g ==> 6 <= ns_lband lab /\ &1 <= ns_bS (ns_lband lab)) /\ &1 <= mm /\
     (!lab. lab IN ns_labels c g ==> ns_pf_pulse_zsolf c g us Bl E lab mm (Q lab) (zf lab)) /\
     (!lab. smooth_map_on (ns_pf_pulse_udom c g lab) (\p. --(Bl lab p ** Q lab p))) /\
     ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha (\lab p. --(Bl lab p ** Q lab p))
     ==> !l. ALL (\i. 1 <= i /\ i <= 6) l
             ==> ?Cz bz. !lab x v.
                   lab IN ns_labels c g /\ x IN ns_pf_pulse_Xf c g lab /\ &0 <= v /\
                   v <= ns_Ls c g lab
                   ==> norm(iterated_partial l (zf lab) (pastecart x (lift v))) <=
                       Cz * (ns_bS (ns_lband lab) * ns_shelld c x) pow bz *
                       (ns_beps (ns69_h c) (ns_lband lab) rpow alpha * sqrt(ns_shellw c x)) *
                       ns_lenv c g us lab v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. open(ns_Edom c g lab)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns69_h c /\ ns69_h c <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                 `\lab p. --((Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2) lab p **
                            (Q:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p)`;
                 `alpha:real`] NS_PF_PULSE_GPHI_JETS) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "gj") THEN
  MP_TAC(ISPECL
   [`ns_labels c g`; `\ix:num#(int#int#int)#bool. ns_pf_pulse_W c g ix`;
    `\ix:num#(int#int#int)#bool. ns_pf_pulse_M2 c g us E ix mm`;
    `\(ix:num#(int#int#int)#bool) (y:real^((3,2)finite_sum,1)finite_sum).
       --((Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2) ix (ns_pf_pulse_phi c ix y) **
          (Q:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) ix (ns_pf_pulse_phi c ix y))`;
    `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
    `\ix:num#(int#int#int)#bool. ns_pf_pulse_Xf c g ix`; `\ix:num#(int#int#int)#bool. ns_Ls c g ix`;
    `\ix:num#(int#int#int)#bool. ns_bS (ns_lband ix)`;
    `\(ix:num#(int#int#int)#bool) (x:real^(3,2)finite_sum). ns_bS (ns_lband ix) * ns_shelld c x`;
    `\(ix:num#(int#int#int)#bool) (x:real^(3,2)finite_sum).
       ns_beps (ns69_h c) (ns_lband ix) rpow alpha * sqrt(ns_shellw c x)`;
    `\(ix:num#(int#int#int)#bool) w. real_integral(real_interval[&0,w]) (ns_lrate c g us ix) -
            real_integral(real_interval[&0,ns_Ls c g ix / &2]) (ns_lrate c g us ix)`;
    `\ix:num#(int#int#int)#bool. ns_lrate c g us ix`; `&2 * abs C`; `&2 * ns69g_r0 g * ns_Tg`]
   NS_PF_PULSE_ODE_JETS_SET) THEN
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; DIMINDEX_1; ARITH] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `ix:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `ix:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ns_pf_pulse_zsolf c g us Bl E ix mm
                      ((Q:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) ix)
                      ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) ix)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ns_pf_pulse_zsolf; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `open(ns_pf_pulse_W c g ix)` ASSUME_TAC THENL
       [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_PULSE_M2_SMOOTH THEN ASM_SIMP_TAC[NS_PF_PULSE_PHI_IN_EDOM];
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ix:num#(int#int#int)#bool`;
                       `ns_pf_pulse_W c g ix`;
                       `\p. --((Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2) ix p **
                               (Q:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) ix p)`]
               NS_PF_PULSE_COMPOSE_PHI_SMOOTH) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[NS_PF_PULSE_PHI_IN_EDOM] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `ix:num#(int#int#int)#bool` o check (fun th ->
          is_forall(concl th) && can (find_term (fun t -> try fst(dest_const t) = "ns_pf_pulse_udom"
                                                         with Failure _ -> false)) (concl th) &&
          can (find_term ((=) `Q:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`)) (concl th))) THEN
        ASM_REWRITE_TAC[ns_pf_pulse_udom];
        X_GEN_TAC `y:real^((3,2)finite_sum,1)finite_sum` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        VECTOR_ARITH_TAC];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_X_IN_W THEN
      UNDISCH_TAC `x IN ns_pf_pulse_Xf c g ix` THEN REWRITE_TAC[ns_pf_pulse_Xf; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `ix:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ix:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC]];
      REAL_ARITH_TAC;
      MP_TAC NS_PF_PULSE_PH_TG THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`ix:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      UNDISCH_TAC `x IN ns_pf_pulse_Xf c g ix` THEN REWRITE_TAC[ns_pf_pulse_Xf; IN_ELIM_THM] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `x:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN `&1 <= ns_bS (ns_lband ix)` MP_TAC THENL [ASM_SIMP_TAC[]; REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE]];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_LAM_DERIV THEN
      ASM_REWRITE_TAC[IN_REAL_INTERVAL; REAL_LE_REFL] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ix:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
      ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN
      UNDISCH_TAC `x IN ns_pf_pulse_Xf c g ix` THEN REWRITE_TAC[ns_pf_pulse_Xf; IN_ELIM_THM] THEN
      STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `(ns_lrate c g us ix v + (&2 * C) / ns_bS (ns_lband ix)) * ((y:real^2) dot y)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_PULSE_M2MM_LOGNORM THEN
        MAP_EVERY EXISTS_TAC [`c1:real`; `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                              `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[DOT_POS_LE; REAL_LE_LADD] THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ix:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
        ASM_SIMP_TAC[] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN REAL_ARITH_TAC];
      X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`; `mm:real`]
             NS_PF_PULSE_M2MM_JETS) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `Cm:real` (X_CHOOSE_THEN `bm:num` (LABEL_TAC "mj"))) THEN
      MAP_EVERY EXISTS_TAC [`abs Cm`; `bm:num`] THEN REPEAT STRIP_TAC THEN
      UNDISCH_TAC `x IN ns_pf_pulse_Xf c g ix` THEN REWRITE_TAC[ns_pf_pulse_Xf; IN_ELIM_THM] THEN
      STRIP_TAC THEN
      REMOVE_THEN "mj" (MP_TAC o SPECL [`ix:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`; `v:real`;
                                        `i:num`; `j:num`]) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `x:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&1 <= ns_bS (ns_lband ix)` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `abs Cm * ns_bS (ns_lband ix) pow bm` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ARITH `x <= abs x`] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REAL_ARITH_TAC];
      X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
      REMOVE_THEN "gj" (MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `Cg:real` (X_CHOOSE_THEN `bg:num` (LABEL_TAC "gb"))) THEN
      MAP_EVERY EXISTS_TAC [`Cg:real`; `bg:num`] THEN REPEAT STRIP_TAC THEN
      REMOVE_THEN "gb" (MP_TAC o SPECL [`ix:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`; `v:real`]) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `l:num list` THEN DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
      REPEAT STRIP_TAC THEN
      UNDISCH_TAC `x IN ns_pf_pulse_Xf c g ix` THEN REWRITE_TAC[ns_pf_pulse_Xf; IN_ELIM_THM] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `ix:num#(int#int#int)#bool`; `mm:real`;
                     `(Q:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) ix`;
                     `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                     `x:real^(3,2)finite_sum`; `l:num list`] NS_PF_PULSE_INITF_JETS) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ix:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
        ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_0; REAL_MUL_LZERO; REAL_LE_REFL]]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cz:real` (X_CHOOSE_THEN `bz:num` (LABEL_TAC "zj"))) THEN
  MAP_EVERY EXISTS_TAC [`Cz:real`; `bz:num`] THEN REPEAT STRIP_TAC THEN
  REMOVE_THEN "zj" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`; `v:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `v:real`]
         NS_PF_PULSE_LENV_EXP) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[]);;
(* Weighted jets of the forced pulse amplitude th on dset.                 *)
let NS_PF_PULSE_TF_JETS_D = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zf mm
    (Q:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) alpha.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ &0 < c1 /\ &0 < us /\ ns69_fixed c /\
     ns_slot_system c g /\
     (!lab. lab IN ns_labels c g ==> 6 <= ns_lband lab /\ &1 <= ns_bS (ns_lband lab)) /\ &1 <= mm /\
     (!lab. lab IN ns_labels c g ==> ns_pf_pulse_zsolf c g us Bl E lab mm (Q lab) (zf lab)) /\
     (!lab. smooth_map_on (ns_pf_pulse_udom c g lab) (\p. --(Bl lab p ** Q lab p))) /\
     ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha (\lab p. --(Bl lab p ** Q lab p))
     ==> !l. ALL (\i. 1 <= i /\ i <= 5) l
             ==> ?C' b. !lab p. p IN ns_pf_pulse_dset c g lab
                                ==> norm(iterated_partial l (ns_pf_pulse_th c g Bf zf lab) p) <=
                                    C' * (ns_bS (ns_lband lab) * ns_shelld c p) pow b *
                                    (ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                                     sqrt(ns_shellw c p)) *
                                    ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  ABBREV_TAC `m = LENGTH(l:num list)` THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 <= ns69_h c /\ ns69_h c <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. open(ns_Edom c g lab)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM]; ALL_TAC] THEN
  (* uniform z jets *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`; `mm:real`;
                 `Q:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `alpha:real`]
         NS_PF_PULSE_ZF_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\l (ix:num#(int#int#int)#bool) (x:real^(3,2)finite_sum) (v:real).
       norm(iterated_partial l
              ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) ix)
              (pastecart x (lift v)))`;
    `\(ix:num#(int#int#int)#bool) (x:real^(3,2)finite_sum). ns_bS (ns_lband ix) * ns_shelld c x`;
    `\(ix:num#(int#int#int)#bool) (x:real^(3,2)finite_sum) (v:real).
       (ns_beps (ns69_h c) (ns_lband ix) rpow alpha * sqrt(ns_shellw c x)) * ns_lenv c g us ix v`;
    `\(ix:num#(int#int#int)#bool) (x:real^(3,2)finite_sum) (v:real).
       ix IN ns_labels c g /\ x IN ns_pf_pulse_Xf c g ix /\ &0 <= v /\ v <= ns_Ls c g ix`;
    `6`] NS_PF_PULSE_UNIF) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`ix:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`; `v:real`] THEN
      REWRITE_TAC[ns_pf_pulse_Xf; IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `x:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_SIMP_TAC[REAL_POS];
        MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[NS_PF_PULSE_LENV_POS; REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE] THEN MATCH_MP_TAC RPOW_POS_LE THEN
        ASM_SIMP_TAC[NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE]];
      X_GEN_TAC `l':num list` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `l':num list`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_MUL_ASSOC]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cz:real` (X_CHOOSE_THEN `bz:num` STRIP_ASSUME_TAC)) THEN
  (* uniform strong jets *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`]
         NS_PF_PULSE_STRONG_JETS_UNIF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `bs:num` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `cpsi = &2 + &72 * (&1 + norm ns_vt) * ns_Tg` THEN
  SUBGOAL_THEN `&1 <= cpsi` ASSUME_TAC THENL
   [EXPAND_TAC "cpsi" THEN MP_TAC NS_PF_PULSE_PH_TG THEN MP_TAC(ISPEC `ns_vt` NORM_POS_LE) THEN
    STRIP_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 <= &2 + x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`&2 * &2 pow m * &1 * ((&6 * cpsi) pow m * Cz) * &3 * Cs`; `(m:num) + bz + bs`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
         NS_PF_PULSE_DSET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_CFAC_LE1) THEN ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_pulse_zsolf c g us Bl E lab mm
                  ((Q:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab)
                  ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab)`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_pulse_zsolf] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fstcart(ns_pf_pulse_psi c g lab p) IN ns_pf_pulse_X c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_GOOD_BASE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `fstcart(ns_pf_pulse_psi c g lab p) IN ns_pf_pulse_Xf c g lab /\
                ns_shelld c (fstcart(ns_pf_pulse_psi c g lab p)) = ns_shelld c p /\
                ns_shellw c (fstcart(ns_pf_pulse_psi c g lab p)) = ns_shellw c p`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `fstcart(fstcart(ns_pf_pulse_psi c g lab p)) = fstcart(p:real^(3,2)finite_sum)`
    ASSUME_TAC THENL [REWRITE_TAC[ns_pf_pulse_psi; FSTCART_PASTECART]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ns_pf_pulse_Xf; IN_ELIM_THM; ns_shelld; ns_shellw] THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THEN
    REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_pulse_psi c g lab p =
    pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift(ns_vcoord c g lab (sndcart p)))`
  ASSUME_TAC THENL [REWRITE_TAC[ns_pf_pulse_psi; FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bS (ns_lband lab)` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Sd = ns_bS (ns_lband lab) * ns_shelld c (p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `Wt = (ns_beps (ns69_h c) (ns_lband lab) rpow alpha * sqrt(ns_shellw c p)) *
                   ns_lenv c g us lab (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))` THEN
  SUBGOAL_THEN `&1 <= Sd /\ ns_bS (ns_lband lab) <= Sd /\ &0 <= Wt` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Sd"; "Wt"] THEN REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_POS];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[NS_PF_PULSE_LENV_POS; REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  ABBREV_TAC `Az = Cz * Sd pow bz * Wt` THEN
  SUBGOAL_THEN `&0 <= Az` ASSUME_TAC THENL
   [EXPAND_TAC "Az" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l'. ALL (\k. 1 <= k /\ k <= 6) l' /\ LENGTH l' <= m
         ==> norm(iterated_partial l'
                    ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab)
                    (ns_pf_pulse_psi c g lab p)) <= Az`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o
      check (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ns_pf_pulse_psi"
         with Failure _ -> false))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l':num list`; `lab:num#(int#int#int)#bool`;
                                  `fstcart(ns_pf_pulse_psi c g lab p)`;
                                  `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))`] o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `Cz:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["Az"; "Sd"; "Wt"] THEN REWRITE_TAC[REAL_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
         NS_PF_PULSE_PSI_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `U:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Bp = cpsi * ns_bS (ns_lband lab)` THEN
  SUBGOAL_THEN `&1 <= &6 * Bp` ASSUME_TAC THENL
   [EXPAND_TAC "Bp" THEN
    SUBGOAL_THEN `&1 <= cpsi * ns_bS (ns_lband lab)` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:2`,`:P`]
    (ISPECL [`m:num`; `U:real^(3,2)finite_sum->bool`; `ns_pf_pulse_W c g lab`;
             `ns_pf_pulse_psi c g lab`; `ns_pf_pulse_Lpsi c lab`; `p:real^(3,2)finite_sum`;
             `ns_pf_pulse_psi c g lab p`; `Bp:real`] NS_PF_PULSE_JET_AFFINE_AT)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_PULSE_LPSI_LINEAR] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `p':real^(3,2)finite_sum` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC NS_PF_PULSE_PSI_IN_W THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      REPEAT GEN_TAC THEN EXPAND_TAC "Bp" THEN EXPAND_TAC "cpsi" THEN
      MATCH_MP_TAC NS_PF_PULSE_LPSI_ENTRY THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`(zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab`; `Az:real`]) THEN
  ASM_REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; DIMINDEX_1; ARITH] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!l'. ALL (\k. 1 <= k /\ k <= 5) l' /\ LENGTH l' <= m
         ==> norm(iterated_partial l'
                    ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab o
                     ns_pf_pulse_psi c g lab) p) <= (&6 * Bp) pow m * Az`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `(&6 * Bp) pow LENGTH(l':num list) * Az` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_MONO THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_Edom c g lab)
      ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab o
       ns_pf_pulse_psi c g lab)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_pf_pulse_W c g lab` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_PULSE_PSI_IN_W THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
      ASM_SIMP_TAC[NS_PF_PULSE_PSI_SMOOTH] THEN
      REWRITE_TAC[SUBSET; ns_Edom; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_pulse_th c g Bf zf lab =
    (\x. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab x **
         ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab o
          ns_pf_pulse_psi c g lab) x)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_pulse_th; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `ns_Edom c g lab`; `p:real^(3,2)finite_sum`;
                 `(Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab`;
                 `(zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab o
                  ns_pf_pulse_psi c g lab`;
                 `Cs * ns_bS (ns_lband lab) pow bs`; `(&6 * Bp) pow m * Az`] NS_PF_PULSE_MATVEC_JET) THEN
  SUBGOAL_THEN `&0 <= Cs * ns_bS (ns_lband lab) pow bs /\ &0 <= (&6 * Bp) pow m * Az`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l i j. ALL (\k. 1 <= k /\ k <= 5) l /\ LENGTH l <= m
            ==> norm(iterated_partial l
                       (\x. lift((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab x$i$j)) p) <=
                Cs * ns_bS (ns_lband lab) pow bs`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l':num list`; `lab:num#(int#int#int)#bool`;
                                  `p:real^(3,2)finite_sum`; `i:num`; `j:num`] o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `Cs:real`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH; LE_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  REWRITE_TAC[DIMINDEX_2; DIMINDEX_3] THEN EXPAND_TAC "Az" THEN EXPAND_TAC "Bp" THEN
  SUBGOAL_THEN `ns_bS (ns_lband lab) pow m * ns_bS (ns_lband lab) pow bs <= Sd pow m * Sd pow bs`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&2 * &2 pow m * &1 * ((&6 * cpsi) pow m * Cz) * &3 * Cs) * Sd pow bz * Wt`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= &6 * cpsi /\ &0 <= Sd /\ &0 <= Cz /\ &0 <= Cs` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(MATCH_MP REAL_LE_LMUL (CONJ
    (ASSUME `&0 <= (&2 * &2 pow m * &1 * ((&6 * cpsi) pow m * Cz) * &3 * Cs) * Sd pow bz * Wt`)
    (ASSUME `ns_bS (ns_lband lab) pow m * ns_bS (ns_lband lab) pow bs <= Sd pow m * Sd pow bs`))) THEN
  MATCH_MP_TAC(REAL_ARITH `x = a /\ y = b ==> a <= b ==> x <= y`) THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_MUL] THEN CONJ_TAC THEN REAL_ARITH_TAC);;
(* From ns_pf_labels.ml (NS_PF_LABELS_SBOX_CLOSED,                           *)
(* NS_PF_LABELS_KSTAR_SUBSET).                                               *)
let NS_PF_PULSE_SBOX_CLOSED = prove
 (`!K n a. closed (ns_sbox K n a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_sbox] THEN
  MATCH_MP_TAC CLOSED_FORALL THEN X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `1 <= j /\ j <= 3` THEN
  ASM_REWRITE_TAC[SET_RULE `{x:real^3 | T} = UNIV`; CLOSED_UNIV] THEN
  REWRITE_TAC[REAL_ARITH `abs(x - c) <= r <=> x <= c + r /\ x >= c - r`] THEN
  REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q x}`] THEN
  MATCH_MP_TAC CLOSED_INTER THEN
  REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]);;

let NS_PF_PULSE_KSTAR_SBOX = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_slow_partition (ns69g_sm g)
     ==> ns_Kstar c g lab SUBSET ns_sbox (&2) (ns_lband lab) (ns_lbox lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_slow_partition] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_Kstar] THEN MATCH_MP_TAC CLOSURE_MINIMAL THEN
  REWRITE_TAC[NS_PF_PULSE_SBOX_CLOSED; SUBSET; IN_ELIM_THM; ns_lcut; REAL_ENTIRE;
              DE_MORGAN_THM] THEN
  ASM_MESON_TAC[]);;

let NS_PF_PULSE_OFFK_OPEN = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     open(ns_Edom c g lab)
     ==> open {q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\ ~(fstcart q IN ns_Kstar c g lab)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\ ~(fstcart q IN ns_Kstar c g lab)} =
    ns_Edom c g lab INTER {q | fstcart q IN (:real^3) DIFF ns_Kstar c g lab}`
  SUBST1_TAC THENL [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_DIFF; IN_UNIV]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[GSYM closed; ns_Kstar; CLOSED_CLOSURE] THEN
  GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[LINEAR_FSTCART]);;

(* Extension of a class bound from D to s when the jets vanish on s minus D. *)
let NS_PF_PULSE_WB_EXTEND_VANISH = prove
 (`!(s:A->real^M->bool) D E S lg w alpha (f:A->real^M->real^N).
     (!j. D j SUBSET s j) /\ (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\
     (!j. &0 < E j) /\
     (!j x l. x IN s j /\ ~(x IN D j) ==> iterated_partial l (f j) x = vec 0) /\
     ns_wbound D E S lg w alpha f
     ==> ns_wbound s E S lg w alpha f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_WB_OF_UNIFORM THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`D:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w:A->real^M->real`; `alpha:real`; `f:A->real^M->real^N`] NS_PF_CLASSES_WB_UNIFORM) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `b0:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`C0:real`; `b0:num`] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `j:A`; `x:real^M`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(x:real^M) IN (D:A->real^M->bool) j` THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[NORM_0] THEN
  SUBGOAL_THEN `&1 <= S (j:A) * lg j (x:real^M) /\ &0 <= w j x` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
  ASM_REAL_ARITH_TAC);;
(* The standing context of conjunct 1 at one geometry, and the chosen pair  *)
(* of forced frame solutions for the real and imaginary source parts.       *)
let ns_pf_pulse_gctx = new_definition
 `ns_pf_pulse_gctx (c:ns69ctx) (g:ns69geo) us C c1
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) <=>
    ns_pf_pulse_strong c g us C c1 Bf Bl E /\ &0 < c1 /\ ns69_setup c g us /\
    (!lab. lab IN ns_labels c g
           ==> 8 <= ns_lband lab /\ &8 * (C / ns_bS (ns_lband lab)) <= c1)`;;

let ns_pf_pulse_zpair = new_definition
 `ns_pf_pulse_zpair (c:ns69ctx) (g:ns69geo) us
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) mm
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) zi <=>
    !lab. lab IN ns_labels c g
          ==> ns_pf_pulse_zsolf c g us Bl E lab mm
                (ns_pf_pulse_qproj c g us lab (ns_revec (f lab))) (zr lab) /\
              ns_pf_pulse_zsolf c g us Bl E lab mm
                (ns_pf_pulse_qproj c g us lab (ns_imvec (f lab))) (zi lab)`;;

let NS_PF_PULSE_GCTX_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E
     ==> ns_pf_pulse_strong c g us C c1 Bf Bl E /\ &0 < c1 /\ &0 < us /\ ns69_fixed c /\
         ns_slot_system c g /\ &0 < ns69g_r0 g /\ &0 < ns69_h c /\ ns69_h c < &1 / &2 /\
         &0 <= ns69_h c /\ ns69_h c <= &1 /\ ns_slow_partition (ns69g_sm g) /\
         (!lab. open(ns_Edom c g lab)) /\
         (!lab. lab IN ns_labels c g
                ==> 6 <= ns_lband lab /\ 8 <= ns_lband lab /\ &1 <= ns_bS (ns_lband lab) /\
                    &8 * (C / ns_bS (ns_lband lab)) <= c1 /\
                    ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
                    &0 < ns_cband (ns69_h c) (ns_lband lab) /\
                    &0 < ns_cfac (ns69_h c) (ns_lband lab) /\
                    ~(ns_cfac (ns69_h c) (ns_lband lab) = &0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_gctx; ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base];
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `8 <= ns_lband lab /\ &8 * (C / ns_bS (ns_lband lab)) <= c1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN ASM_ARITH_TAC;
                    STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN ASM_REAL_ARITH_TAC]);;
let NS_PF_PULSE_TH_WB_D = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zf mm
    (Q:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) alpha.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ &0 < c1 /\ &0 < us /\ ns69_fixed c /\
     ns_slot_system c g /\
     (!lab. lab IN ns_labels c g ==> 6 <= ns_lband lab /\ &1 <= ns_bS (ns_lband lab)) /\ &1 <= mm /\
     (!lab. lab IN ns_labels c g ==> ns_pf_pulse_zsolf c g us Bl E lab mm (Q lab) (zf lab)) /\
     (!lab. smooth_map_on (ns_pf_pulse_udom c g lab) (\p. --(Bl lab p ** Q lab p))) /\
     ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha (\lab p. --(Bl lab p ** Q lab p))
     ==> ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha (\lab. ns_pf_pulse_th c g Bf zf lab)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PULSE_TF_JETS_D) THEN DISCH_TAC THEN
  REWRITE_TAC[ns_wbound; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C':real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "tj"))) THEN
  MAP_EVERY EXISTS_TAC [`C':real`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  REMOVE_THEN "tj" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> a <= x ==> a <= y`) THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_SMOOTH_LINEAR_O = prove
 (`!s (f:real^M->real^N) (g:real^N->real^P).
      open s /\ linear g /\ smooth_map_on s f
      ==> smooth_map_on s (\x. g(f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (g:real^N->real^P)((f:real^M->real^N) x)) = g o f` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[]);;

(* The class bound of the constructed amplitudes on dset.                  *)
let NS_PF_PULSE_TC_WB_D = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zr zi mm
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) alpha i.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\ &1 <= mm /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab k)) /\
     ns_pf_pulse_zpair c g us Bl E mm f zr zi
     ==> ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha (\lab. ns_pf_pulse_tc c g Bf zr zi lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PULSE_DSET_SIDE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                 `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`] NS_PF_PULSE_SRC_WB) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `\lab. ns_revec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab)`;
                 `alpha:real`] NS_PF_PULSE_QG_WB) THEN
  ASM_SIMP_TAC[ETA_AX] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `\lab. ns_imvec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab)`;
                 `alpha:real`] NS_PF_PULSE_QG_WB) THEN
  ASM_SIMP_TAC[ETA_AX] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_pf_pulse_zpair c g us Bl E mm f zr zi` THEN
  REWRITE_TAC[ns_pf_pulse_zpair] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`; `mm:real`;
                 `\lab. ns_pf_pulse_qproj c g us lab
                          (ns_revec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`;
                 `alpha:real`] NS_PF_PULSE_TH_WB_D) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`; `mm:real`;
                 `\lab. ns_pf_pulse_qproj c g us lab
                          (ns_imvec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`;
                 `alpha:real`] NS_PF_PULSE_TH_WB_D) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!lab. smooth_map_on (ns_pf_pulse_udom c g lab) (ns_pf_pulse_tf c g Bf zr lab) /\
          smooth_map_on (ns_pf_pulse_udom c g lab) (ns_pf_pulse_tf c g Bf zi lab)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_udom] THEN COND_CASES_TAC THEN
    REWRITE_TAC[NS_PF_CLASSES_SMOOTH_EMPTY] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_PF_PULSE_TF_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`; `mm:real`] THENL
     [EXISTS_TAC `ns_pf_pulse_qproj c g us lab
                    (ns_revec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`;
      EXISTS_TAC `ns_pf_pulse_qproj c g us lab
                    (ns_imvec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2).
      ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha (\lab. ns_pf_pulse_th c g Bf zf lab)
      ==> ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha (\lab. ns_pf_pulse_tf c g Bf zf lab)`
  (LABEL_TAC "loc") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
    EXISTS_TAC `ns_pf_pulse_udom c g` THEN
    EXISTS_TAC `\lab. ns_pf_pulse_th c g Bf
                        (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_pf_pulse_udom] THEN COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN
    SIMP_TAC[NS_PF_PULSE_TF_EQ_TH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `linear(\a:real^3. complex(a$i, &0)) /\ linear(\b:real^3. complex(&0, b$i))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; COMPLEX_EQ; RE_ADD; IM_ADD;
                RE_CMUL; IM_CMUL; RE; IM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                 `alpha:real`; `\lab. ns_pf_pulse_tf c g Bf zr lab`;
                 `\a:real^3. complex(a$i, &0)`] NS_PF_PULSE_WB_LINEAR) THEN
  ASM_SIMP_TAC[ETA_AX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                 `alpha:real`; `\lab. ns_pf_pulse_tf c g Bf zi lab`;
                 `\b:real^3. complex(&0, b$i)`] NS_PF_PULSE_WB_LINEAR) THEN
  ASM_SIMP_TAC[ETA_AX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                 `alpha:real`;
                 `\lab p. complex(ns_pf_pulse_tf c g Bf zr lab p$i, &0)`;
                 `\lab p. complex(&0, ns_pf_pulse_tf c g Bf zi lab p$i)`] NS_PF_CLASSES_WB_ADD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_pf_pulse_udom c g lab`; `ns_pf_pulse_tf c g Bf zr lab`;
                     `\a:real^3. complex(a$i, &0)`] NS_PF_PULSE_SMOOTH_LINEAR_O);
      MP_TAC(ISPECL [`ns_pf_pulse_udom c g lab`; `ns_pf_pulse_tf c g Bf zi lab`;
                     `\b:real^3. complex(&0, b$i)`] NS_PF_PULSE_SMOOTH_LINEAR_O)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN
  REWRITE_TAC[ns_pf_pulse_tc; COMPLEX_EQ; RE_ADD; IM_ADD; RE; IM] THEN REAL_ARITH_TAC);;
(* Vanishing of all jets of a field on an open set where it is zero.       *)
let NS_PF_PULSE_JETS_VANISH_AT = prove
 (`!(V:real^M->bool) (f:real^M->real^N) x l.
     open V /\ x IN V /\ (!q. q IN V ==> f q = vec 0)
     ==> iterated_partial l f x = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `V:real^M->bool`; `f:real^M->real^N`; `\q:real^M. vec 0:real^N`;
                 `x:real^M`] NS_JET_ITERATED_PARTIAL_LOCAL_AT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

(* Jets of the constructed fields vanish at shell points off the slow box. *)
let NS_PF_PULSE_TC_OFFBOX = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zr zi mm (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) alpha lab p.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab k)) /\
     ns_pf_pulse_zpair c g us Bl E mm f zr zi /\ lab IN ns_labels c g /\
     p IN ns_Edom c g lab /\ ~(fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab))
     ==> (!i l. iterated_partial l (ns_pf_pulse_tc c g Bf zr zi lab i) p = vec 0) /\
         (!l. iterated_partial l
                (ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) (f lab) lab) p = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
  SUBGOAL_THEN `~(fstcart(p:real^(3,2)finite_sum) IN ns_Kstar c g lab)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_KSTAR_SBOX) THEN
    ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `V = {q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\ ~(fstcart q IN ns_Kstar c g lab)}` THEN
  SUBGOAL_THEN `open(V:real^(3,2)finite_sum->bool) /\ (p:real^(3,2)finite_sum) IN V` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN ASM_SIMP_TAC[NS_PF_PULSE_OFFK_OPEN; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN V
        ==> (!i. ns_pf_pulse_tc c g Bf zr zi lab i q = Cx(&0)) /\
            ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) (f lab) lab q = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:real^(3,2)finite_sum` THEN EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `ns_pf_pulse_zpair c g us Bl E mm f zr zi` THEN
    REWRITE_TAC[ns_pf_pulse_zpair] THEN DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`;
                   `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                   `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                   `mm:real`; `m:int`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                   `ns_lenv c g us`; `alpha:real`; `q:real^(3,2)finite_sum`] NS_PF_PULSE_TC_SUPPORT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_PULSE_JETS_VANISH_AT THEN
  EXISTS_TAC `V:real^(3,2)finite_sum->bool` THEN ASM_SIMP_TAC[GSYM COMPLEX_VEC_0]);;
(* Extension of dset bounds to the class domain of ns_wcls.                *)
let NS_PF_PULSE_DSET_TO_WCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\
     (!lab p l. lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
                ~(fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab))
                ==> iterated_partial l (a lab) p = vec 0) /\
     ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha a
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
               (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
  MATCH_MP_TAC NS_PF_PULSE_WB_EXTEND_VANISH THEN EXISTS_TAC `ns_pf_pulse_dset c g` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; ns_pf_pulse_dset; IN_ELIM_THM] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= ns_bS (ns_lband lab)` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_POS];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE; NS_PF_PULSE_LENV_POS]];
    ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`; `l:num list`] THEN
    REWRITE_TAC[IN_ELIM_THM; ns_pf_pulse_dset] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
      ASM_SIMP_TAC[SUBSET];
      ASM_MESON_TAC[]]]);;

let NS_PF_PULSE_TC_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zr zi mm
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) alpha i.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\ &1 <= mm /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab k)) /\
     ns_pf_pulse_zpair c g us Bl E mm f zr zi
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
               (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha (\lab. ns_pf_pulse_tc c g Bf zr zi lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_DSET_TO_WCLS THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`;
                        `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                        `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                        `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                   `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                   `mm:real`; `&1:int`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                   `alpha:real`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
           NS_PF_PULSE_TC_OFFBOX) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_PULSE_TC_WB_D THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`; `mm:real`;
                          `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`] THEN
    ASM_REWRITE_TAC[]]);;
(* Jets of the slow coefficient matrix K = Kmat(F, G).                     *)
let NS_PF_PULSE_LIST_SNOC_CASES = prove
 (`!l:num list. ~(l = []) ==> ?l' i. l = APPEND l' [i]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  ASM_CASES_TAC `t:num list = []` THENL
   [MAP_EVERY EXISTS_TAC [`[]:num list`; `h:num`] THEN ASM_REWRITE_TAC[APPEND];
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l':num list` (X_CHOOSE_THEN `i:num` SUBST1_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`CONS (h:num) l'`; `i:num`] THEN REWRITE_TAC[APPEND]]);;

let NS_PF_PULSE_COORD1_JETS = prove
 (`!l (x:real^3). norm(iterated_partial l (\y:real^3. lift(y$1)) x) <= abs(x$1) + &1`,
  GEN_TAC THEN GEN_TAC THEN ASM_CASES_TAC `l:num list = []` THENL
   [ASM_REWRITE_TAC[iterated_partial; NORM_LIFT] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `l':num list` (X_CHOOSE_THEN `i:num` SUBST1_TAC) o
    MATCH_MP NS_PF_PULSE_LIST_SNOC_CASES) THEN
  SIMP_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_LINEAR; LINEAR_LIFT_COMPONENT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NORM_0; NORM_LIFT] THENL
   [MP_TAC(ISPECL [`i:num`; `1`] (INST_TYPE [`:3`,`:N`] BASIS_COMPONENT)) THEN
    REWRITE_TAC[DIMINDEX_3; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPEC `1 = i` (MESON[REAL_ABS_NUM; REAL_LE_REFL; REAL_POS]
      `!b. abs(if b then &1 else &0) <= &1`)) THEN
    MP_TAC(SPEC `(x:real^3)$1` REAL_ABS_POS) THEN REAL_ARITH_TAC;
    MP_TAC(SPEC `(x:real^3)$1` REAL_ABS_POS) THEN REAL_ARITH_TAC]);;

let NS_PF_PULSE_KX_SUM = prove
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
      REWRITE_TAC[NS_PF_PULSE_COORD1_JETS] THEN ASM_REAL_ARITH_TAC;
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

let NS_PF_PULSE_KX_JETS = prove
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
    MATCH_MP_TAC NS_PF_PULSE_KX_SUM THEN EXISTS_TAC `s:real^3->bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REMOVE_THEN "d1" (MP_TAC o SPEC `l':num list`) THEN ASM_SIMP_TAC[] THEN NO_TAC;
    REWRITE_TAC[ns_d1; LIFT_DROP; ETA_AX] THEN
    REMOVE_THEN "d1" (MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `C0:real` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN ASM_REAL_ARITH_TAC]);;
let NS_PF_PULSE_ABS_LE_SQ = prove
 (`!x. abs x <= &1 + x pow 2`,
  GEN_TAC THEN MP_TAC(SPEC `x:real` REAL_LE_SQUARE) THEN
  ASM_CASES_TAC `abs x <= &1` THENL
   [REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `abs x * &1 <= abs x * abs x` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_ABS_MUL; REAL_POW_2] THEN REAL_ARITH_TAC]]);;

let NS_PF_PULSE_KMAT_SMOOTH_X = prove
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

let NS_PF_PULSE_FSTCART_ENTRY = prove
 (`!i k. abs((fstcart(basis i:real^(3,2)finite_sum):real^3)$k) <= &1`,
  REPEAT GEN_TAC THEN
  TRANS_TAC REAL_LE_TRANS `onorm(fstcart:real^(3,2)finite_sum->real^3)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_LINEAR_ENTRY THEN REWRITE_TAC[LINEAR_FSTCART];
    MP_TAC(ISPEC `fstcart:real^(3,2)finite_sum->real^3` ONORM) THEN REWRITE_TAC[LINEAR_FSTCART] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN REWRITE_TAC[REAL_MUL_LID; NORM_FSTCART]]);;

(* Uniform jets of the slow coefficient matrix on dset.                    *)
let NS_PF_PULSE_KMAT_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E
     ==> !m. ?CK b. !l lab p i j.
               ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ LENGTH l <= m /\
               p IN ns_pf_pulse_dset c g lab
               ==> norm(iterated_partial l
                          (\q. lift(ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab))
                                            (fstcart q)$i$j)) p) <=
                   CK * (ns_bS (ns_lband lab) * ns_shelld c p) pow b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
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
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
         NS_PF_PULSE_DSET_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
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
      MP_TAC(SPEC `x1:real` NS_PF_PULSE_ABS_LE_SQ) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `ns_cdom (ns69_h c)`; `ns_bF c (ns_lband lab)`; `ns_bG c (ns_lband lab)`;
                 `fstcart(p:real^(3,2)finite_sum)`; `C0:real`; `R:real`] NS_PF_PULSE_KX_JETS) THEN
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
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM; LINEAR_FSTCART; REAL_POS; NS_PF_PULSE_FSTCART_ENTRY] THEN
    REWRITE_TAC[FSTCART_SUB] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `(y:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
    REWRITE_TAC[ns_Edom; ns_ldom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`\x:real^3. lift(ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) x$i$j)`;
                             `(&2 + &2 pow m * (R + &1)) * C0`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns69_h c`; `ns_bF c (ns_lband lab)`; `ns_bG c (ns_lband lab)`]
             NS_PF_PULSE_KMAT_SMOOTH_X) THEN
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
(* From ns_pf_cov_l77.ml (NS_PF_COV_INV_KK), with the copy                   *)
(* NS_PF_PULSE_KFREQ_GE of NS_PF_COV_KFREQ_GE.                               *)
let NS_PF_PULSE_INV_KK = prove
 (`!h n (m:int). &0 < h /\ ~(m = &0)
       ==> abs(inv(ns_kfreq h n * real_of_int m)) <= &1 * ns_beps h n rpow (&1 / &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[REAL_MUL_LID] THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PULSE_KFREQ_GE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= abs(real_of_int m)` ASSUME_TAC THENL
   [MP_TAC(INT_ARITH `~(m = &0) ==> &1 <= abs(m:int)`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[int_le; int_abs_th; int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_beps h n rpow --(&1 / &2) = inv(ns_beps h n rpow (&1 / &2))` ASSUME_TAC THENL
   [REWRITE_TAC[RPOW_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_beps h n rpow (&1 / &2)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_INV; REAL_ABS_MUL] THEN
  SUBGOAL_THEN `inv(ns_beps h n rpow (&1 / &2)) <= abs(ns_kfreq h n) * abs(real_of_int m)` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `ns_kfreq h n` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < inv(ns_beps h n rpow (&1 / &2))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  MP_TAC(SPECL [`inv(ns_beps h n rpow (&1 / &2))`; `abs(ns_kfreq h n) * abs(real_of_int m)`]
         REAL_LE_INV2) THEN
  ASM_REWRITE_TAC[REAL_INV_INV]);;

let NS_PF_PULSE_TF_WB_D = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zr zi mm
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) alpha.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\ &1 <= mm /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab k)) /\
     ns_pf_pulse_zpair c g us Bl E mm f zr zi
     ==> (!lab. smooth_map_on (ns_pf_pulse_udom c g lab) (ns_pf_pulse_tf c g Bf zr lab) /\
                smooth_map_on (ns_pf_pulse_udom c g lab) (ns_pf_pulse_tf c g Bf zi lab)) /\
         ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha (\lab. ns_pf_pulse_tf c g Bf zr lab) /\
         ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha (\lab. ns_pf_pulse_tf c g Bf zi lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PULSE_DSET_SIDE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                 `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`] NS_PF_PULSE_SRC_WB) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `\lab. ns_revec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab)`;
                 `alpha:real`] NS_PF_PULSE_QG_WB) THEN
  ASM_SIMP_TAC[ETA_AX] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `\lab. ns_imvec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab)`;
                 `alpha:real`] NS_PF_PULSE_QG_WB) THEN
  ASM_SIMP_TAC[ETA_AX] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_pf_pulse_zpair c g us Bl E mm f zr zi` THEN
  REWRITE_TAC[ns_pf_pulse_zpair] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`; `mm:real`;
                 `\lab. ns_pf_pulse_qproj c g us lab
                          (ns_revec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`;
                 `alpha:real`] NS_PF_PULSE_TH_WB_D) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`; `mm:real`;
                 `\lab. ns_pf_pulse_qproj c g us lab
                          (ns_imvec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`;
                 `alpha:real`] NS_PF_PULSE_TH_WB_D) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!lab. smooth_map_on (ns_pf_pulse_udom c g lab) (ns_pf_pulse_tf c g Bf zr lab) /\
          smooth_map_on (ns_pf_pulse_udom c g lab) (ns_pf_pulse_tf c g Bf zi lab)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_udom] THEN COND_CASES_TAC THEN
    REWRITE_TAC[NS_PF_CLASSES_SMOOTH_EMPTY] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_PF_PULSE_TF_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`; `mm:real`] THENL
     [EXISTS_TAC `ns_pf_pulse_qproj c g us lab
                    (ns_revec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`;
      EXISTS_TAC `ns_pf_pulse_qproj c g us lab
                    (ns_imvec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2).
      ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha (\lab. ns_pf_pulse_th c g Bf zf lab)
      ==> ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               alpha (\lab. ns_pf_pulse_tf c g Bf zf lab)`
  (LABEL_TAC "loc") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
    EXISTS_TAC `ns_pf_pulse_udom c g` THEN
    EXISTS_TAC `\lab. ns_pf_pulse_th c g Bf
                        (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_pf_pulse_udom] THEN COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN
    SIMP_TAC[NS_PF_PULSE_TF_EQ_TH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN USE_THEN "loc" (MATCH_MP_TAC o REWRITE_RULE[ETA_AX]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN ASM_REWRITE_TAC[ETA_AX]);;
let NS_PF_PULSE_PC_WB_D = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zr zi mm (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) alpha.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\ &1 <= mm /\ ~(m = &0) /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab k)) /\
     ns_pf_pulse_zpair c g us Bl E mm f zr zi
     ==> ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               (alpha + &1 / &2)
               (\lab. ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) (f lab) lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PULSE_DSET_SIDE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] NS_PF_PULSE_STRONG_WB) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(GEN `lab:num#(int#int#int)#bool`
    (ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
             `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
             `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
             `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
             `lab:num#(int#int#int)#bool`] NS_PF_PULSE_UDOM_SMOOTH)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                 `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`] NS_PF_PULSE_SRC_WB) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`; `mm:real`;
                 `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`; `alpha:real`]
         NS_PF_PULSE_TF_WB_D) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] NS_PF_PULSE_RN_WB) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] NS_PF_PULSE_KMAT_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!lab i j. smooth_map_on (ns_pf_pulse_udom c g lab)
                (\p:real^(3,2)finite_sum. lift(ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab))
                                                       (fstcart p)$i$j))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_udom] THEN COND_CASES_TAC THEN
    REWRITE_TAC[NS_PF_CLASSES_SMOOTH_EMPTY] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `ns_ldom (ns69_h c)` THEN REWRITE_TAC[NS_PF_CLASSES_EDOM_LDOM] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_bF c (ns_lband lab)`; `ns_bG c (ns_lband lab)`] NS_PF_PULSE_KMAT_SMOOTH) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. smooth_map_on (ns_pf_pulse_udom c g lab)
            (\p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ns_pf_pulse_udom c g lab`;
                   `\p. lift(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)`] SMOOTH_MAP_ON_LIFT_INV) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. smooth_map_on (ns_pf_pulse_udom c g lab)
            (\p. ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) **
                 ns_pf_pulse_tf c g Bf zr lab p) /\
          smooth_map_on (ns_pf_pulse_udom c g lab)
            (\p. ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) **
                 ns_pf_pulse_tf c g Bf zi lab p)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `alpha:real`;
                   `\lab (p:real^(3,2)finite_sum). ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p)`; `\lab. ns_pf_pulse_tf c g Bf zr lab`] NS_PF_PULSE_WB_MATVEC1) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `&0`; `alpha:real`;
                   `\(u:real^3) (v:real^3). lift(u dot v)`; `ns_lnorm c g us`; `\lab p. ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p`] NS_PF_CLASSES_WB_BILINEAR) THEN
    ASM_SIMP_TAC[BILINEAR_DOT; BILINEAR_LIFT_MUL; REAL_POS; ETA_AX] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_MUL_RID; REAL_ADD_LID; REAL_ADD_RID; REAL_LE_REFL; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift(ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `&0`; `alpha:real`;
                   `\(u:real^3) (v:real^3). lift(u dot v)`; `ns_lnormd c g us`; `\lab. ns_pf_pulse_tf c g Bf zr lab`] NS_PF_CLASSES_WB_BILINEAR) THEN
    ASM_SIMP_TAC[BILINEAR_DOT; BILINEAR_LIFT_MUL; REAL_POS; ETA_AX] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_MUL_RID; REAL_ADD_LID; REAL_ADD_RID; REAL_LE_REFL; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift(ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `&0`; `alpha:real`;
                   `\(u:real^3) (v:real^3). lift(u dot v)`; `ns_lnorm c g us`; `\lab. ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab)`] NS_PF_CLASSES_WB_BILINEAR) THEN
    ASM_SIMP_TAC[BILINEAR_DOT; BILINEAR_LIFT_MUL; REAL_POS; ETA_AX] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_MUL_RID; REAL_ADD_LID; REAL_ADD_RID; REAL_LE_REFL; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `alpha:real`;
                   `\lab (p:real^(3,2)finite_sum). ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p)`; `\lab. ns_pf_pulse_tf c g Bf zi lab`] NS_PF_PULSE_WB_MATVEC1) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `&0`; `alpha:real`;
                   `\(u:real^3) (v:real^3). lift(u dot v)`; `ns_lnorm c g us`; `\lab p. ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p`] NS_PF_CLASSES_WB_BILINEAR) THEN
    ASM_SIMP_TAC[BILINEAR_DOT; BILINEAR_LIFT_MUL; REAL_POS; ETA_AX] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_MUL_RID; REAL_ADD_LID; REAL_ADD_RID; REAL_LE_REFL; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift(ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `&0`; `alpha:real`;
                   `\(u:real^3) (v:real^3). lift(u dot v)`; `ns_lnormd c g us`; `\lab. ns_pf_pulse_tf c g Bf zi lab`] NS_PF_CLASSES_WB_BILINEAR) THEN
    ASM_SIMP_TAC[BILINEAR_DOT; BILINEAR_LIFT_MUL; REAL_POS; ETA_AX] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_MUL_RID; REAL_ADD_LID; REAL_ADD_RID; REAL_LE_REFL; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift(ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `&0`; `alpha:real`;
                   `\(u:real^3) (v:real^3). lift(u dot v)`; `ns_lnorm c g us`; `\lab. ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab)`] NS_PF_CLASSES_WB_BILINEAR) THEN
    ASM_SIMP_TAC[BILINEAR_DOT; BILINEAR_LIFT_MUL; REAL_POS; ETA_AX] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_MUL_RID; REAL_ADD_LID; REAL_ADD_RID; REAL_LE_REFL; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift(--(ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `alpha:real`;
                   `\lab p. lift(ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p)`; `\v:real^1. --v`] NS_PF_PULSE_WB_LINEAR) THEN
    ASM_SIMP_TAC[ETA_AX] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX];
                      REWRITE_TAC[linear] THEN VECTOR_ARITH_TAC];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
      ASM_SIMP_TAC[REAL_LE_REFL; LIFT_NEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `alpha:real`;
                   `\lab p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p))`; `\lab p. lift(--(ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p))`] NS_PF_CLASSES_WB_ADD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN GEN_TAC THEN REWRITE_TAC[LIFT_NEG] THEN CONJ_TAC THEN
      TRY(MATCH_MP_TAC SMOOTH_MAP_ON_NEG_OPEN) THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_SIMP_TAC[ETA_AX];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
      ASM_SIMP_TAC[REAL_LE_REFL; LIFT_NEG; LIFT_ADD; LIFT_SUB] THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `alpha:real`;
                   `\lab p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p)`; `\lab p. lift(ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p)`] NS_PF_CLASSES_WB_ADD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN GEN_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[LIFT_SUB] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX] THEN
        MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_SIMP_TAC[ETA_AX];
        MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX]];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
      ASM_SIMP_TAC[REAL_LE_REFL; LIFT_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab. smooth_map_on (ns_pf_pulse_udom c g lab) (\p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p)) /\
                      smooth_map_on (ns_pf_pulse_udom c g lab) (\p. lift((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))` ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `smooth_map_on (ns_pf_pulse_udom c g lab) (\p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p))` ASSUME_TAC THENL
     [REWRITE_TAC[LIFT_ADD; LIFT_SUB] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX];
        MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ns_pf_pulse_udom c g lab`; `\p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p)`; `\p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`] SMOOTH_MAP_ON_LIFT_MUL) THEN
    ASM_SIMP_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `alpha:real`; `&0`;
                   `\(u:real^1) (v:real^1). lift(drop u * drop v)`; `\lab p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p)`; `\lab p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`] NS_PF_CLASSES_WB_BILINEAR) THEN
    ASM_SIMP_TAC[BILINEAR_DOT; BILINEAR_LIFT_MUL; REAL_POS; ETA_AX] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_MUL_RID; REAL_ADD_LID; REAL_ADD_RID; REAL_LE_REFL; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (alpha + &1 / &2) (\lab p. lift(inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `alpha:real`; `&1 / &2`;
                   `\lab:num#(int#int#int)#bool. inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)`; `&1`;
                   `\lab p. lift((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`] NS_PF_CLASSES_WB_CMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NS_PF_PULSE_INV_KK] THEN GEN_TAC THEN
      MP_TAC(ISPECL [`ns_pf_pulse_udom c g lab`; `\p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p)`; `\p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`] SMOOTH_MAP_ON_LIFT_MUL) THEN
      REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[LIFT_ADD; LIFT_SUB] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX] THEN
        MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_SIMP_TAC[ETA_AX];
        MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX]];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
      ASM_SIMP_TAC[REAL_LE_REFL; LIFT_CMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift(--(ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `alpha:real`;
                   `\lab p. lift(ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p)`; `\v:real^1. --v`] NS_PF_PULSE_WB_LINEAR) THEN
    ASM_SIMP_TAC[ETA_AX] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX];
                      REWRITE_TAC[linear] THEN VECTOR_ARITH_TAC];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
      ASM_SIMP_TAC[REAL_LE_REFL; LIFT_NEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `alpha:real`;
                   `\lab p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p))`; `\lab p. lift(--(ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p))`] NS_PF_CLASSES_WB_ADD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN GEN_TAC THEN REWRITE_TAC[LIFT_NEG] THEN CONJ_TAC THEN
      TRY(MATCH_MP_TAC SMOOTH_MAP_ON_NEG_OPEN) THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_SIMP_TAC[ETA_AX];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
      ASM_SIMP_TAC[REAL_LE_REFL; LIFT_NEG; LIFT_ADD; LIFT_SUB] THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `alpha:real`;
                   `\lab p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p)`; `\lab p. lift(ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p)`] NS_PF_CLASSES_WB_ADD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN GEN_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[LIFT_SUB] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX] THEN
        MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_SIMP_TAC[ETA_AX];
        MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX]];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
      ASM_SIMP_TAC[REAL_LE_REFL; LIFT_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab. smooth_map_on (ns_pf_pulse_udom c g lab) (\p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p)) /\
                      smooth_map_on (ns_pf_pulse_udom c g lab) (\p. lift((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))` ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `smooth_map_on (ns_pf_pulse_udom c g lab) (\p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p))` ASSUME_TAC THENL
     [REWRITE_TAC[LIFT_ADD; LIFT_SUB] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX];
        MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ns_pf_pulse_udom c g lab`; `\p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p)`; `\p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`] SMOOTH_MAP_ON_LIFT_MUL) THEN
    ASM_SIMP_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha (\lab p. lift((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `alpha:real`; `&0`;
                   `\(u:real^1) (v:real^1). lift(drop u * drop v)`; `\lab p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p)`; `\lab p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`] NS_PF_CLASSES_WB_BILINEAR) THEN
    ASM_SIMP_TAC[BILINEAR_DOT; BILINEAR_LIFT_MUL; REAL_POS; ETA_AX] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_MUL_RID; REAL_ADD_LID; REAL_ADD_RID; REAL_LE_REFL; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (alpha + &1 / &2) (\lab p. lift(inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `alpha:real`; `&1 / &2`;
                   `\lab:num#(int#int#int)#bool. inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)`; `&1`;
                   `\lab p. lift((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`] NS_PF_CLASSES_WB_CMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NS_PF_PULSE_INV_KK] THEN GEN_TAC THEN
      MP_TAC(ISPECL [`ns_pf_pulse_udom c g lab`; `\p. lift(ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p)`; `\p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`] SMOOTH_MAP_ON_LIFT_MUL) THEN
      REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[LIFT_ADD; LIFT_SUB] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX] THEN
        MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_SIMP_TAC[ETA_AX];
        MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[ETA_AX]];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN
      ASM_SIMP_TAC[REAL_LE_REFL; LIFT_CMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab. smooth_map_on (ns_pf_pulse_udom c g lab) (\p. lift(inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))) /\
                      smooth_map_on (ns_pf_pulse_udom c g lab) (\p. lift(inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))))` ASSUME_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[LIFT_CMUL] THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab. smooth_map_on (ns_pf_pulse_udom c g lab) (\p. complex(--(inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))), &0)) /\
                      smooth_map_on (ns_pf_pulse_udom c g lab) (\p. complex(&0, inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))))` ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_PULSE_SMOOTH_COMPLEX_SCALAR THEN
    ASM_SIMP_TAC[LIFT_NUM; SMOOTH_MAP_ON_CONST; LIFT_NEG] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_NEG_OPEN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (alpha + &1 / &2) (\lab p. complex(--(inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))), &0))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `alpha + &1 / &2`;
                   `\lab p. lift(inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))`; `\t:real^1. complex(--(drop t), &0)`] NS_PF_PULSE_WB_LINEAR) THEN
    ASM_SIMP_TAC[ETA_AX] THEN ANTS_TAC THENL [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; COMPLEX_EQ; RE_ADD; IM_ADD; RE_CMUL; IM_CMUL; RE; IM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN ASM_SIMP_TAC[REAL_LE_REFL; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (ns_pf_pulse_dset c g) (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (alpha + &1 / &2) (\lab p. complex(&0, inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `alpha + &1 / &2`;
                   `\lab p. lift(inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))`; `\t:real^1. complex(&0, drop t)`] NS_PF_PULSE_WB_LINEAR) THEN
    ASM_SIMP_TAC[ETA_AX] THEN ANTS_TAC THENL [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; COMPLEX_EQ; RE_ADD; IM_ADD; RE_CMUL; IM_CMUL; RE; IM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_PF_PULSE_WB_EQ) THEN ASM_SIMP_TAC[REAL_LE_REFL; LIFT_DROP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_pulse_dset c g`; `ns_pf_pulse_udom c g`; `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`; `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`; `alpha + &1 / &2`;
                 `\lab p. complex(--(inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))), &0)`; `\lab p. complex(&0, inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))`] NS_PF_CLASSES_WB_ADD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ASSUME_TAC o BETA_RULE)] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
  EXISTS_TAC `ns_pf_pulse_udom c g` THEN
  EXISTS_TAC `\lab p. complex(--(inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zi lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zi lab p + ns_lnorm c g us lab p dot ns_imvec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))), &0) + complex(&0, inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ((ns_lnorm c g us lab p dot (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p) ** ns_pf_pulse_tf c g Bf zr lab p) - ns_lnormd c g us lab p dot ns_pf_pulse_tf c g Bf zr lab p + ns_lnorm c g us lab p dot ns_revec ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) p) * inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN REWRITE_TAC[ns_pf_pulse_udom] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `m:int`;
                 `ns_pf_pulse_tc c g Bf zr zi lab`; `(f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab`; `lab:num#(int#int#int)#bool`;
                 `ns_pf_pulse_tf c g Bf zr lab`; `ns_pf_pulse_tf c g Bf zi lab`; `p:real^(3,2)finite_sum`]
         NS_PF_PULSE_PC_EQ) THEN
  ASM_REWRITE_TAC[ns_pf_pulse_tc] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE; IM; real_div; REAL_INV_MUL] THEN
  CONJ_TAC THEN REAL_ARITH_TAC);;
let NS_PF_PULSE_PC_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zr zi mm (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) alpha.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\ &1 <= mm /\ ~(m = &0) /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab k)) /\
     ns_pf_pulse_zpair c g us Bl E mm f zr zi
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
               (\lab. ns_beps (ns69_h c) (ns_lband lab))
               (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
               (alpha + &1 / &2)
               (\lab. ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) (f lab) lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_DSET_TO_WCLS THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`;
                        `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                        `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                        `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                   `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                   `mm:real`; `m:int`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                   `alpha:real`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
           NS_PF_PULSE_TC_OFFBOX) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_PULSE_PC_WB_D THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`; `mm:real`] THEN
    ASM_REWRITE_TAC[]]);;

(* Raising the first band keeps the setup (after NS_PF_LABELS_GEO_BASE_MONO  *)
(* of ns_pf_labels.ml).                                                      *)
let NS_PF_PULSE_SETUP_RAISE = prove
 (`!(c:ns69ctx) (g:ns69geo) us n1.
     ns69_setup c g us /\ ns69g_n0 g <= n1 ==> ns69_setup c (ns69g_with_n0 g n1) us`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base; NS_PF_PULSE_WITHN0_ACCESS] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC NS_PF_PULSE_LABELS_RAISE THEN EXISTS_TAC `n1:num` THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    MATCH_MP_TAC NS_PF_PULSE_SLOT_RAISE THEN ASM_REWRITE_TAC[]]);;
(* Choice of the forced frame solutions for the real and imaginary parts.  *)
let NS_PF_PULSE_ZPAIR_EXISTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E mm
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) alpha.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab i))
     ==> ?zr zi. ns_pf_pulse_zpair c g us Bl E mm f zr zi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
  REWRITE_TAC[ns_pf_pulse_zpair] THEN
  SUBGOAL_THEN
   `!lab. ?zr zi. lab IN ns_labels c g
                  ==> ns_pf_pulse_zsolf c g us Bl E lab mm
                        (ns_pf_pulse_qproj c g us lab (ns_revec (f lab))) zr /\
                      ns_pf_pulse_zsolf c g us Bl E lab mm
                        (ns_pf_pulse_qproj c g us lab (ns_imvec (f lab))) zi`
  MP_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    ASM_CASES_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                   `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                   `lab:num#(int#int#int)#bool`] NS_PF_PULSE_SRC_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!q. q IN ns_Edom c g lab ==> ~(ns_lnorm c g us lab q dot ns_lnorm c g us lab q = &0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_PULSE_FRAME_NONDEG) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`; `mm:real`;
                   `ns_pf_pulse_qproj c g us lab
                      (ns_revec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`]
           NS_PF_PULSE_ZSOLF_EXISTS) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`; `mm:real`;
                   `ns_pf_pulse_qproj c g us lab
                      (ns_imvec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`]
           NS_PF_PULSE_ZSOLF_EXISTS) THEN
    ASM_SIMP_TAC[NS_PF_PULSE_QPROJ_SMOOTH] THEN MESON_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN MESON_TAC[]]);;

let NS_PF_PULSE_MM_GE1 = prove
 (`!m:int. ~(m = &0) ==> &1 <= real_of_int m pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= abs(real_of_int m)` ASSUME_TAC THENL
   [MP_TAC(INT_ARITH `~(m = &0) ==> &1 <= abs(m:int)`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[int_le; int_abs_th; int_of_num_th];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM(REAL_RAT_REDUCE_CONV `&1 pow 2`)] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC);;
(* Per-conjunct pieces of the solvability at one geometry.                 *)
let NS_PF_PULSE_SOL_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zr zi (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\
     ns_pf_pulse_zpair c g us Bl E (real_of_int m pow 2) f zr zi
     ==> !lab p. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                 &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
                 ==> ns_pulse_eq c g us lab m (ns_pf_pulse_tc c g Bf zr zi lab)
                       (ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) (f lab) lab) (f lab) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_pf_pulse_zpair c g us Bl E (real_of_int m pow 2) f zr zi` THEN
  REWRITE_TAC[ns_pf_pulse_zpair] THEN DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_ECL_EDOM) THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_TC_PULSE_EQ THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`;
                        `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                        `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] THEN
  ASM_SIMP_TAC[]);;

let NS_PF_PULSE_SOL_BASE = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zr zi mm
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\
     ns_pf_pulse_zpair c g us Bl E mm f zr zi
     ==> !lab p i. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ ns_vcoord c g lab (sndcart p) = &0
                   ==> ns_pf_pulse_tc c g Bf zr zi lab i p = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`; `i:num`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `ns_pf_pulse_zpair c g us Bl E mm f zr zi` THEN
  REWRITE_TAC[ns_pf_pulse_zpair] THEN DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_ECL_EDOM) THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_TC_BASE THEN
  MAP_EVERY EXISTS_TAC [`us:real`;
                        `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                        `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`; `mm:real`;
                        `ns_pf_pulse_qproj c g us lab
                           (ns_revec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`;
                        `ns_pf_pulse_qproj c g us lab
                           (ns_imvec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`] THEN
  ASM_SIMP_TAC[]);;

let NS_PF_PULSE_SOL_SUPP = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zr zi mm (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) alpha.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab i)) /\
     ns_pf_pulse_zpair c g us Bl E mm f zr zi
     ==> !lab p. lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
                 (~(fstcart p IN ns_Kstar c g lab) \/
                  ~(lift(FST(ns_rpair c g lab (sndcart p))) IN
                    closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)})) \/
                  ns_Xc (ns69_h c) (fstcart p) < ns69_Xa c \/ ns69_Xb c < ns_Xc (ns69_h c) (fstcart p))
                 ==> (!i. ns_pf_pulse_tc c g Bf zr zi lab i p = Cx(&0)) /\
                     ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) (f lab) lab p = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  UNDISCH_TAC `ns_pf_pulse_zpair c g us Bl E mm f zr zi` THEN
  REWRITE_TAC[ns_pf_pulse_zpair] THEN DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`;
                 `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `mm:real`; `m:int`;
                 `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `ns_lenv c g us`; `alpha:real`; `p:real^(3,2)finite_sum`] NS_PF_PULSE_TC_SUPPORT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]);;
let NS_PF_PULSE_NOT_OM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p.
     p IN ns_Ecl c g lab /\ ~(p IN ns_Om c g lab)
     ==> ~(fstcart p IN ns_Kstar c g lab) \/
         ~(lift(FST(ns_rpair c g lab (sndcart p))) IN
           closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)})) \/
         ns_Xc (ns69_h c) (fstcart p) < ns69_Xa c \/ ns69_Xb c < ns_Xc (ns69_h c) (fstcart p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_Om; IN_ELIM_THM] THEN
  REWRITE_TAC[DE_MORGAN_THM; REAL_NOT_LE] THEN MESON_TAC[]);;

let NS_PF_PULSE_SOL_WT = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zr zi (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) alpha.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\ ~(m = &0) /\
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab i)) /\
     ns_pf_pulse_zpair c g us Bl E (real_of_int m pow 2) f zr zi
     ==> !i. 1 <= i /\ i <= 3
             ==> ns_wcls c g (ns_lenv c g us) alpha (\lab. ns_pf_pulse_tc c g Bf zr zi lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[ns_wcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ns_pf_pulse_zsolf c g us Bl E lab (real_of_int m pow 2)
        (ns_pf_pulse_qproj c g us lab (ns_revec (f lab))) (zr lab) /\
      ns_pf_pulse_zsolf c g us Bl E lab (real_of_int m pow 2)
        (ns_pf_pulse_qproj c g us lab (ns_imvec (f lab))) (zi lab)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ns_pf_pulse_zpair c g us Bl E (real_of_int m pow 2) f zr zi` THEN
      REWRITE_TAC[ns_pf_pulse_zpair] THEN DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_TC_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`;
                            `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                            `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                            `real_of_int m pow 2`;
                            `ns_pf_pulse_qproj c g us lab
                               (ns_revec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`;
                            `ns_pf_pulse_qproj c g us lab
                               (ns_imvec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_ECL_EDOM) THEN
        ASM_SIMP_TAC[SUBSET];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
             NS_PF_PULSE_NOT_OM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                     `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                     `real_of_int m pow 2`; `m:int`;
                     `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                     `alpha:real`] NS_PF_PULSE_SOL_SUPP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[COMPLEX_VEC_0]];
    MATCH_MP_TAC NS_PF_PULSE_TC_WB THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                          `real_of_int m pow 2`;
                          `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`] THEN
    ASM_SIMP_TAC[NS_PF_PULSE_MM_GE1]]);;

let NS_PF_PULSE_SOL_WP = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zr zi (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) alpha.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\ ~(m = &0) /\
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab i)) /\
     ns_pf_pulse_zpair c g us Bl E (real_of_int m pow 2) f zr zi
     ==> ns_wcls c g (ns_lenv c g us) (alpha + &1 / &2)
           (\lab. ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) (f lab) lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
  REWRITE_TAC[ns_wcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ns_pf_pulse_zsolf c g us Bl E lab (real_of_int m pow 2)
        (ns_pf_pulse_qproj c g us lab (ns_revec (f lab))) (zr lab) /\
      ns_pf_pulse_zsolf c g us Bl E lab (real_of_int m pow 2)
        (ns_pf_pulse_qproj c g us lab (ns_imvec (f lab))) (zi lab)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ns_pf_pulse_zpair c g us Bl E (real_of_int m pow 2) f zr zi` THEN
      REWRITE_TAC[ns_pf_pulse_zpair] THEN DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                   `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                   `lab:num#(int#int#int)#bool`] NS_PF_PULSE_SRC_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_PC_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`;
                            `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                            `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                            `real_of_int m pow 2`;
                            `ns_pf_pulse_qproj c g us lab
                               (ns_revec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`;
                            `ns_pf_pulse_qproj c g us lab
                               (ns_imvec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_ECL_EDOM) THEN
        ASM_SIMP_TAC[SUBSET];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
             NS_PF_PULSE_NOT_OM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                     `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                     `real_of_int m pow 2`; `m:int`;
                     `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                     `alpha:real`] NS_PF_PULSE_SOL_SUPP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[COMPLEX_VEC_0]];
    MATCH_MP_TAC NS_PF_PULSE_PC_WB THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                          `real_of_int m pow 2`] THEN
    ASM_SIMP_TAC[NS_PF_PULSE_MM_GE1]]);;
let NS_PF_PULSE_SOL_PER = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zr zi (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) alpha.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\ ~(m = &0) /\
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab i)) /\
     ns_pf_pulse_zpair c g us Bl E (real_of_int m pow 2) f zr zi
     ==> !lab. lab IN ns_labels c g
               ==> (!i. ns_zper (ns_pf_pulse_tc c g Bf zr zi lab i)) /\
                   ns_zper (ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) (f lab) lab) /\
                   (!i. smooth_map_on (ns_Edom c g lab) (ns_pf_pulse_tc c g Bf zr zi lab i)) /\
                   smooth_map_on (ns_Edom c g lab)
                     (ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) (f lab) lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ns_pf_pulse_zsolf c g us Bl E lab (real_of_int m pow 2)
      (ns_pf_pulse_qproj c g us lab (ns_revec (f lab))) (zr lab) /\
    ns_pf_pulse_zsolf c g us Bl E lab (real_of_int m pow 2)
      (ns_pf_pulse_qproj c g us lab (ns_imvec (f lab))) (zi lab)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_pulse_zpair c g us Bl E (real_of_int m pow 2) f zr zi` THEN
    REWRITE_TAC[ns_pf_pulse_zpair] THEN DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                 `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_SRC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k q (a:real^2). 1 <= k /\ k <= 3 /\ ns_zvec a
         ==> (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k (ns_tshift a q) =
             f lab k q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ns_zper ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_zper] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[ns_zper] THEN
    MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`;
                   `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                   `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                   `real_of_int m pow 2`;
                   `(f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab`;
                   `a:real^2`; `p:real^(3,2)finite_sum`] NS_PF_PULSE_TC_SHIFT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_JPOW];
      SIMP_TAC[]];
    REWRITE_TAC[ns_zper] THEN
    MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_PULSE_PC_SHIFT THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                          `real_of_int m pow 2`] THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_JPOW];
    X_GEN_TAC `i:num` THEN MATCH_MP_TAC NS_PF_PULSE_TC_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                          `real_of_int m pow 2`;
                          `ns_pf_pulse_qproj c g us lab
                             (ns_revec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`;
                          `ns_pf_pulse_qproj c g us lab
                             (ns_imvec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_PULSE_PC_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                          `real_of_int m pow 2`;
                          `ns_pf_pulse_qproj c g us lab
                             (ns_revec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`;
                          `ns_pf_pulse_qproj c g us lab
                             (ns_imvec((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab))`] THEN
    ASM_SIMP_TAC[]]);;

let NS_PF_PULSE_SOL_CD = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zr zi (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) alpha.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E /\ ~(m = &0) /\
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab i)) /\
     ns_pf_pulse_zpair c g us Bl E (real_of_int m pow 2) f zr zi
     ==> !lab. lab IN ns_labels c g
               ==> (!i. ns_cdesc c lab (ns_pf_pulse_tc c g Bf zr zi lab i)) /\
                   ns_cdesc c lab (ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab) (f lab) lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PULSE_GCTX_FACTS) THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ns_pf_pulse_zsolf c g us Bl E lab (real_of_int m pow 2)
      (ns_pf_pulse_qproj c g us lab (ns_revec (f lab))) (zr lab) /\
    ns_pf_pulse_zsolf c g us Bl E lab (real_of_int m pow 2)
      (ns_pf_pulse_qproj c g us lab (ns_imvec (f lab))) (zi lab)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_pulse_zpair c g us Bl E (real_of_int m pow 2) f zr zi` THEN
    REWRITE_TAC[ns_pf_pulse_zpair] THEN DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                 `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_SRC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k n q (b:real^2). 1 <= k /\ k <= 3 /\ ns_lband lab <= n + 2 /\ n <= ns_lband lab + 2 /\
                       ns_zvec b /\
                       ns_chart (ns69_h c) n (ns_unchart (ns69_h c) (ns_lband lab) (fstcart q)) IN
                       ns_cdom (ns69_h c)
         ==> (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k
               (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) b) q) =
             f lab k q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ns_cdesc c lab ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_cdesc] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `8 <= ns_lband lab` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_cdesc] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`; `b:real^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`;
                   `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                   `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                   `real_of_int m pow 2`;
                   `(f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab`;
                   `ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) b`;
                   `p:real^(3,2)finite_sum`] NS_PF_PULSE_TC_SHIFT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NS_PF_PULSE_CDESC_SHIFT] THEN
      MAP_EVERY X_GEN_TAC [`q:real^(3,2)finite_sum`; `k:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ns_Jipow" with Failure _ -> false)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`; `b:real^2`] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_PULSE_PC_SHIFT THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                          `real_of_int m pow 2`] THEN
    ASM_SIMP_TAC[NS_PF_PULSE_CDESC_SHIFT] THEN
    MAP_EVERY X_GEN_TAC [`q:real^(3,2)finite_sum`; `k:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ns_Jipow" with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[]]);;
(* Proposition 7.2 (first conjunct) at one geometry satisfying the context. *)
let NS_PF_PULSE_SOLVABLE_AT = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E.
     ns_pf_pulse_gctx c g us C c1 Bf Bl E ==> ns_pulse_solvable c g us`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_pulse_solvable] THEN
  MAP_EVERY X_GEN_TAC [`alpha:real`; `m:int`;
                       `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `real_of_int m pow 2`;
                 `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `alpha:real`] NS_PF_PULSE_ZPAIR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`
    (X_CHOOSE_TAC `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`)) THEN
  EXISTS_TAC `ns_pf_pulse_tc c g Bf zr zi` THEN
  EXISTS_TAC `\lab. ns_pf_pulse_pc c g us m (ns_pf_pulse_tc c g Bf zr zi lab)
                      ((f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab) lab` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `m:int`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`]
         NS_PF_PULSE_SOL_EQ) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `real_of_int m pow 2`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`]
         NS_PF_PULSE_SOL_BASE) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `real_of_int m pow 2`; `m:int`;
                 `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`; `alpha:real`]
         NS_PF_PULSE_SOL_SUPP) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `m:int`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`; `alpha:real`]
         NS_PF_PULSE_SOL_WT) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `m:int`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`; `alpha:real`]
         NS_PF_PULSE_SOL_WP) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `m:int`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`; `alpha:real`]
         NS_PF_PULSE_SOL_PER) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zr:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `zi:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `m:int`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`; `alpha:real`]
         NS_PF_PULSE_SOL_CD) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;
(* Proposition 7.2, first conjunct (eventual solvability of the forced pulse *)
(* problem): the strong Lemma 7.1 data at the raised geometry give the      *)
(* context ns_pf_pulse_gctx, hence solvability at every raised geometry.    *)
let NS_PF_PULSE_P72_CONJ1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us ==> ns_eventually_g g (\g'. ns_pulse_solvable c g' us)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PULSE_STRONG) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `c10:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`C0:real`; `c10:real`] NS_PF_PULSE_THRESHOLD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `ns_eventually_g g (\g'. ?Bf Bl E. ns_pf_pulse_strong c g' us C0 c10 Bf Bl E)` THEN
  REWRITE_TAC[ns_eventually_g] THEN DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  EXISTS_TAC `MAX N0 (MAX N1 (MAX 8 (ns69g_n0 g)))` THEN X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n1:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`
    (X_CHOOSE_THEN `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`
      (X_CHOOSE_TAC `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`))) THEN
  MATCH_MP_TAC NS_PF_PULSE_SOLVABLE_AT THEN
  MAP_EVERY EXISTS_TAC [`C0:real`; `c10:real`;
                        `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                        `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                        `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] THEN
  REWRITE_TAC[ns_pf_pulse_gctx] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_SETUP_RAISE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[NS_PF_PULSE_WITHN0_LABELS] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

(* Proposition 7.2, both conjuncts: eventual solvability of the forced pulse *)
(* problem, and existence and uniqueness for the projected tangent ODE.      *)
let NS_PROP_7_2 = prove
 (`(!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us ==> ns_eventually_g g (\g'. ns_pulse_solvable c g' us)) /\
 (!a b (nn:real^1->real^3) nn' (K:real^1->real^3^3) (dd:real^1->real) (f:real^1->real^3) x0.
    drop a <= drop b /\
    (!v. v IN interval[a,b] ==> (nn has_vector_derivative nn' v) (at v within interval[a,b])) /\
    (!v. v IN interval[a,b] ==> ~(nn v = vec 0)) /\
    nn' continuous_on interval[a,b] /\ f continuous_on interval[a,b] /\
    (!i j. (\v. lift(K v$i$j)) continuous_on interval[a,b]) /\
    (lift o dd) continuous_on interval[a,b] /\ nn a dot x0 = &0
    ==> ?u. u a = x0 /\
            (!v. v IN interval[a,b]
                 ==> (u has_vector_derivative
                       (ns_Amat (K v) (nn v) (nn' v) ** u v - dd v % u v -
                        (f v - ((nn v dot f v) / (nn v dot nn v)) % nn v))) (at v within interval[a,b]) /\
                     nn v dot u v = &0) /\
            (!w. w a = x0 /\
                 (!v. v IN interval[a,b]
                      ==> (w has_vector_derivative
                            (ns_Amat (K v) (nn v) (nn' v) ** w v - dd v % w v -
                             (f v - ((nn v dot f v) / (nn v dot nn v)) % nn v))) (at v within interval[a,b]))
                 ==> !v. v IN interval[a,b] ==> w v = u v))`,
  REWRITE_TAC[NS_PF_PULSE_P72_CONJ1; NS_PF_PULSE_P72_CONJ2]);;

