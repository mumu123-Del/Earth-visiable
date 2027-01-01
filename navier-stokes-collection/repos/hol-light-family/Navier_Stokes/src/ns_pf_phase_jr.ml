(* ========================================================================= *)
(* ns_pf_phase_jr.ml: the radial base jets, the second of the four files of  *)
(* the Lemma 7.1 development (ns_pf_phase_l71, ns_pf_phase_jr,               *)
(* ns_pf_phase_lcb, ns_pf_phase); ns_pf_phase.ml needs this file.            *)
(*                                                                           *)
(* Contents (fragment f18): the radial base component b_n = ns_bb. The       *)
(* rescaled radial function ns_pf_phase_er, its jets O(eps) from the radial  *)
(* clause of (5.42), the decomposition b_n(x) = qs(x)^(-A) e_r(wpt(x)), and  *)
(* the results NS_PF_PHASE_BASE_JETS_R_EPS and NS_PF_PHASE_BASE_JETS_R.      *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_phase_l71.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f18: the radial base component b_n = ns_bb.  The rescaled radial *)
(* function e_r(w) = w1^(1/2+h) uB(sim w)$1 (ns_pf_phase_er), its jets O(eps) *)
(* from the radial clause of (5.42), the decomposition                       *)
(*   b_n(x) = qs(x)^(-A) e_r(Q qs(x), Xc(x), ceta(x)),                        *)
(* and the exports NS_PF_PHASE_BASE_JETS_R_EPS (all chart jets of b_n on W   *)
(* are O(eps), eventually in the band) and NS_PF_PHASE_BASE_JETS_R.          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The radial base component b = ns_bb: all chart jets are O(eps) on W.      *)
(* ------------------------------------------------------------------------- *)

(* The rescaled radial function e_r(w) = w1^(1/2+h) uB(sim w)$1.              *)
let ns_pf_phase_er = new_definition
 `ns_pf_phase_er (c:ns69ctx) (w:real^3) =
    w$1 rpow (&1 / &2 + ns69_h c) * (ns69_uB c (ns_sim_point (ns69_h c) w))$1`;;

let NS_PF_PHASE_ER_SMOOTH = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}
                       (\w. lift(ns_pf_phase_er c w))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_pf_phase_er] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `1`] NS_PF_PHASE_UBSIM_SMOOTH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(!k. smooth_map_on {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1} (\w. lift(w$k))) /\
                (!w. w IN {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1} ==> &0 < w$1) /\
                open {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; NS_PF_PHASE_OPEN_S0; IN_ELIM_THM]; ALL_TAC] THEN
  NS_PF_PHASE_SMOOTH_ASM_TAC);;

(* The radial clause of (5.42).                                              *)
let NS_PF_PHASE_542R = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> !Xlo Xhi l. &0 < Xlo /\ Xlo < ns69_Xa c /\ ns69_Xb c < Xhi /\ ALL (\i. 1 <= i /\ i <= 3) l
         ==> ?C q1. &0 < q1 /\
               !w. &0 < w$1 /\ w$1 <= q1 /\ Xlo <= w$2 /\ w$2 <= Xhi /\ abs(w$3) < &1
                   ==> norm(iterated_partial l (\w. lift(ns_pf_phase_er c w)) w)
                         <= C * w$1 rpow (ns69_h c - &(ns_qcount l))`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`] o
    check (fun th -> try (let v,_ = dest_forall(concl th) in fst(dest_var v) = "Xlo") with _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q1:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^3` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:real^3`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pf_phase_er; ns69_uB; NORM_1] THEN SIMP_TAC[]);;

(* The rescaled radial function has all jets O(eps) on a fixed box.          *)
let NS_PF_PHASE_ER_JETS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> !c1 c2 Xlo Xhi l.
           &0 < c1 /\ c1 < c2 /\ &0 < Xlo /\ Xlo < ns69_Xa c /\ ns69_Xb c < Xhi /\
           ALL (\i. 1 <= i /\ i <= 3) l
           ==> ?C N. !n y. N <= n /\ c1 < y$1 /\ y$1 < c2 /\ Xlo < y$2 /\ y$2 < Xhi /\ abs(y$3) < &1
                       ==> norm(iterated_partial l ((\w. lift(ns_pf_phase_er c w)) o
                                                    ns_pf_phase_lq (ns_bQ n)) y)
                             <= C * ns_beps (ns69_h c) n`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`] o MATCH_MP NS_PF_PHASE_542R) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `q1:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `q1 / c2` NS_PF_PHASE_BQ_SMALL) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  ABBREV_TAC `k = ns_qcount l` THEN
  EXISTS_TAC `abs C0 * c2 rpow (ns69_h c) * c1 rpow (--(&k))` THEN
  EXISTS_TAC `N:num` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Q = ns_bQ n` THEN
  SUBGOAL_THEN `&0 < Q /\ Q * c2 <= q1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[NS_PF_PHASE_BQ] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < c2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_phase_lq Q (y:real^3) IN {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; ns_pf_phase_lq; VECTOR_3] THEN
    REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LT_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_PHASE_ER_SMOOTH) THEN
  MP_TAC(ISPECL [`Q:real`; `\w:real^3. lift(ns_pf_phase_er c w)`;
                 `{w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}`; `l:num list`]
         NS_PF_PHASE_SCALE_PARTIALS) THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_OPEN_S0] THEN
  DISCH_THEN(MP_TAC o SPEC `y:real^3`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ns_pf_phase_lq Q (y:real^3)`) THEN
  REWRITE_TAC[ns_pf_phase_lq; VECTOR_3] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LT_MUL) THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Q * c2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ns_pf_phase_lq] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Q pow k * C0 * (Q * (y:real^3)$1) rpow (ns69_h c - &k) <=
                (abs C0 * c2 rpow (ns69_h c) * c1 rpow (--(&k))) * ns_beps (ns69_h c) n`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_beps (ns69_h c) n = Q rpow (ns69_h c)` SUBST1_TAC THENL
     [EXPAND_TAC "Q" THEN REWRITE_TAC[ns_beps]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_PHASE_RPOW_SCALE_BOUND THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_POW] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < Q ==> abs Q = Q`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `Q pow k * C0 * (Q * (y:real^3)$1) rpow (ns69_h c - &k)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]);;

let NS_PF_PHASE_ERLQ_SMOOTH = prove
 (`!c:ns69ctx Q c1 c2 Xlo Xhi.
     ns69_fixed c /\ &0 < Q /\ &0 < c1 /\ &0 < Xlo
     ==> smooth_map_on {y:real^3 | c1 < y$1 /\ y$1 < c2 /\ Xlo < y$2 /\ y$2 < Xhi /\ abs(y$3) < &1}
                       ((\w. lift(ns_pf_phase_er c w)) o ns_pf_phase_lq Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_PHASE_ER_SMOOTH) THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}` THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_OPEN_BOX3; NS_PF_PHASE_OPEN_S0] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; ns_pf_phase_lq; VECTOR_3] THEN
    REPEAT STRIP_TAC THEN TRY(MATCH_MP_TAC REAL_LT_MUL) THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN
    REWRITE_TAC[NS_PF_PHASE_OPEN_BOX3; NS_PF_PHASE_LQ_LINEAR]]);;

(* Jets of the composed radial error on the regions W, O(eps).            *)
let NS_PF_PHASE_ER_COMP_JETS = prove
 (`!c:ns69ctx r1 r2 ze t1 c1 c2.
     ns69_fixed c /\ &0 < r1 /\ &0 < c1 /\ c1 < c2
     ==> !m. ?A N. !n. N <= n
             ==> ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
                   (((\w. lift(ns_pf_phase_er c w)) o ns_pf_phase_lq (ns_bQ n)) o
                    (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c)))
                   (A * ns_beps (ns69_h c) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  ABBREV_TAC `h = ns69_h c` THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Xlo = min (ns69_Xa c / &2) (r1 pow 2 / (&4 * c2))` THEN
  ABBREV_TAC `Xhi = max (&2 * ns69_Xb c) (r2 pow 2 / c1 + &1)` THEN
  SUBGOAL_THEN `&0 < Xlo /\ Xlo < ns69_Xa c /\ ns69_Xb c < Xhi /\
                Xlo < r1 pow 2 / (&2 * c2) /\ r2 pow 2 / (&2 * c1) < Xhi`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Xlo"; "Xhi"] THEN
    SUBGOAL_THEN `&0 < r1 pow 2 / (&4 * c2) /\ r1 pow 2 / (&4 * c2) < r1 pow 2 / (&2 * c2) /\
                  r2 pow 2 / (&2 * c1) < r2 pow 2 / c1 + &1`
    MP_TAC THENL
     [SUBGOAL_THEN `&0 < r1 pow 2 /\ &0 < c2` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_PF_PHASE_DIV_LT THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
        MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `a <= b ==> a < b + &1`) THEN
        MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `s = ns_pf_phase_wreg h r1 r2 ze t1 c1 c2` THEN
  ABBREV_TAC `t = {y:real^3 | c1 < y$1 /\ y$1 < c2 /\ Xlo < y$2 /\ y$2 < Xhi /\ abs(y$3) < &1}` THEN
  SUBGOAL_THEN `open (s:real^3->bool) /\ open (t:real^3->bool)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN ASM_SIMP_TAC[NS_PF_PHASE_WREG_OPEN; NS_PF_PHASE_OPEN_BOX3];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN s ==> (ns_pf_phase_phiQ h o ns_pf_phase_gam h) x IN t` ASSUME_TAC THENL
   [X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                   `x:real^3`] NS_PF_PHASE_XC_WREG) THEN
    UNDISCH_TAC `x IN (s:real^3->bool)` THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[NS_PF_PHASE_WREG] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[NS_PF_PHASE_PHI_GAM; IN_ELIM_THM; VECTOR_3] THEN
    ASM_SIMP_TAC[NS_PF_PHASE_CETA_LT1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (ns_pf_phase_phiQ h o ns_pf_phase_gam h)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC NS_PF_PHASE_WREG_SMOOTH THEN
    ASM_REWRITE_TAC[NS_PF_PHASE_PHI_SMOOTH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                 `ns_pf_phase_phiQ h`] NS_PF_PHASE_WREG_JETS) THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_PHI_SMOOTH] THEN DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_PF_PHASE_JET_ABS) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\(l:num list) C N.
       !n y. N <= n /\ c1 < y$1 /\ y$1 < c2 /\ Xlo < y$2 /\ y$2 < Xhi /\ abs(y$3) < &1
             ==> norm(iterated_partial l ((\w. lift(ns_pf_phase_er c w)) o ns_pf_phase_lq (ns_bQ n)) y)
                   <= C * ns_beps h n`;
    `{l:num list | ALL (\i. 1 <= i /\ i <= 3) l /\ LENGTH l <= m}`] NS_PF_PHASE_FINITE_UNIFORM2) THEN
  REWRITE_TAC[NS_PF_PHASE_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `y:real^3`]) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `C * ns_beps h n <= C' * ns_beps h n` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PHASE_BEPS) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        REAL_ARITH_TAC];
      X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_ER_JETS) THEN
      DISCH_THEN(MP_TAC o SPECL [`c1:real`; `c2:real`; `Xlo:real`; `Xhi:real`; `l:num list`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A0:real` (X_CHOOSE_TAC `N:num`)) THEN
  MP_TAC(SPEC `m:num` (INST_TYPE [`:3`,`:M`; `:3`,`:K`; `:1`,`:N`] NS_PF_PHASE_JET_COMPOSE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comp"))) THEN
  EXISTS_TAC `C0 * abs A0 * (&1 + B) pow m` THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!l x. ALL (\i. 1 <= i /\ i <= dimindex(:3)) l /\ ~(l = []) /\ LENGTH l <= m /\ x IN s
                      ==> norm(iterated_partial l (ns_pf_phase_phiQ h o ns_pf_phase_gam h) x) <= B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN UNDISCH_TAC
     `ns_jet_bound m s (ns_pf_phase_phiQ h o ns_pf_phase_gam h) B` THEN
    REWRITE_TAC[ns_jet_bound] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns_bQ n`; `c1:real`; `c2:real`; `Xlo:real`; `Xhi:real`]
         NS_PF_PHASE_ERLQ_SMOOTH) THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_BQ] THEN EXPAND_TAC "t" THEN DISCH_TAC THEN
  SUBGOAL_THEN `(C0 * abs A0 * (&1 + B) pow m) * ns_beps h n =
                C0 * (abs A0 * ns_beps h n) * (&1 + B) pow m` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_beps h n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PHASE_BEPS) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  (USE_THEN "comp" MATCH_MP_TAC THEN EXISTS_TAC `t:real^3->bool` THEN
   ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN ASM_REWRITE_TAC[] THEN
   CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]] THEN
   MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^3`] THEN REWRITE_TAC[DIMINDEX_3] THEN STRIP_TAC THEN
   SUBGOAL_THEN `(ns_pf_phase_phiQ h o ns_pf_phase_gam h) x IN t` MP_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC] THEN
   EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o
     check (fun th -> try (let v,_ = dest_forall(concl th) in fst(dest_var v) = "a") with _ -> false)) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(MP_TAC o SPECL [`n:num`; `(ns_pf_phase_phiQ h o ns_pf_phase_gam h) x`]) THEN
   ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `A0 * ns_beps h n <= abs A0 * ns_beps h n` MP_TAC THENL
    [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
     REAL_ARITH_TAC]));;


(* The radial chart component through the similarity point.                *)
let NS_PF_PHASE_UB_WPT1 = prove
 (`!(c:ns69ctx) n x.
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ &0 < x$1 /\ &0 < x$3
     ==> ns_bQ n rpow ns_aexp (ns69_h c) * (ns69_uB c (ns_pf_phase_ppt (ns69_h c) n x))$1 =
         ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c)) *
         ns_pf_phase_er c (ns_pf_phase_wpt (ns69_h c) n x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_PHASE_PPT_SIM; GSYM ns_pf_phase_wpt] THEN
  REWRITE_TAC[ns_pf_phase_er] THEN
  REWRITE_TAC[ns_pf_phase_wpt; VECTOR_3] THEN
  REWRITE_TAC[GSYM ns_pf_phase_wpt] THEN
  ABBREV_TAC `u = ns69_uB c (ns_sim_point (ns69_h c) (ns_pf_phase_wpt (ns69_h c) n x))` THEN
  MP_TAC(SPEC `n:num` NS_PF_PHASE_BQ) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qs (ns69_h c) x` ASSUME_TAC THENL
   [REWRITE_TAC[ns_qs] THEN ASM_SIMP_TAC[NS_Q_ROOT]; ALL_TAC] THEN
  REWRITE_TAC[ns_aexp] THEN
  ASM_SIMP_TAC[RPOW_MUL; RPOW_NEG; REAL_MUL_ASSOC] THEN
  SUBGOAL_THEN `~(ns_qs (ns69_h c) x rpow (&1 / &2 + ns69_h c) = &0)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_PHASE_BB_DECOMP = prove
 (`!(c:ns69ctx) n x.
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ &0 < x$1 /\ &0 < x$3
     ==> ns_bb c n x =
         ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c)) *
         ns_pf_phase_er c (ns_pf_phase_wpt (ns69_h c) n x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_bb; NS_PF_PHASE_BCHART_EQ; VECTOR_MUL_COMPONENT] THEN
  ASM_SIMP_TAC[NS_PF_PHASE_UB_WPT1]);;

let NS_PF_PHASE_ER_COMPOSITE_AT = prove
 (`!c:ns69ctx n x.
     (((\w. lift(ns_pf_phase_er c w)) o ns_pf_phase_lq (ns_bQ n)) o
      (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c))) x =
     lift(ns_pf_phase_er c (ns_pf_phase_wpt (ns69_h c) n x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[o_THM; ns_pf_phase_phiQ; ns_pf_phase_gam; FSTCART_PASTECART;
              SNDCART_PASTECART; LIFT_DROP; ns_pf_phase_lq; ns_pf_phase_wpt; VECTOR_3;
              ns_Xc; ns_ceta]);;

let NS_PF_PHASE_ER_COMPOSITE_SMOOTH = prove
 (`!c:ns69ctx r1 r2 ze t1 c1 c2 n.
     ns69_fixed c /\ &0 < r1 /\ &0 < c1 /\ c1 < c2
     ==> smooth_map_on (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
           (((\w. lift(ns_pf_phase_er c w)) o ns_pf_phase_lq (ns_bQ n)) o
            (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  ABBREV_TAC `h = ns69_h c` THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `s = ns_pf_phase_wreg h r1 r2 ze t1 c1 c2` THEN
  SUBGOAL_THEN `open(s:real^3->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[NS_PF_PHASE_WREG_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (ns_pf_phase_phiQ h o ns_pf_phase_gam h)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC NS_PF_PHASE_WREG_SMOOTH THEN
    ASM_REWRITE_TAC[NS_PF_PHASE_PHI_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN s
        ==> &0 < r1 pow 2 / (&2 * c2) /\ r1 pow 2 / (&2 * c2) < ns_Xc h x /\
            ns_Xc h x < r2 pow 2 / (&2 * c1) + &1 /\ abs(ns_ceta h x) < &1 /\
            c1 < ns_qs h x /\ ns_qs h x < c2`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^3` THEN EXPAND_TAC "s" THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                   `x:real^3`] NS_PF_PHASE_XC_WREG) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `x IN ns_pf_phase_wreg h r1 r2 ze t1 c1 c2` THEN
    REWRITE_TAC[NS_PF_PHASE_WREG] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[NS_PF_PHASE_CETA_LT1] THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns_bQ n`; `c1:real`; `c2:real`; `r1 pow 2 / (&2 * c2)`;
                 `r2 pow 2 / (&2 * c1) + &1`] NS_PF_PHASE_ERLQ_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_PHASE_BQ] THEN MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    DISCH_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{y:real^3 | c1 < y$1 /\ y$1 < c2 /\ r1 pow 2 / (&2 * c2) < y$2 /\
                          y$2 < r2 pow 2 / (&2 * c1) + &1 /\ abs(y$3) < &1}` THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_OPEN_BOX3] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; NS_PF_PHASE_PHI_GAM; IN_ELIM_THM; VECTOR_3] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3` o
    check (fun th -> try (let v,_ = dest_forall(concl th) in fst(dest_var v) = "x") with _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_BB_IDS = prove
 (`!c:ns69ctx r1 r2 ze t1 c1 c2 n x.
     ns69_fixed c /\ &0 < r1 /\ x IN ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2
     ==> lift(ns_bb c n x) =
         drop((ns_pf_phase_phiG (ns69_h c) o ns_pf_phase_gam (ns69_h c)) x) %
         (((\w. lift(ns_pf_phase_er c w)) o ns_pf_phase_lq (ns_bQ n)) o
          (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c))) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_PHASE_WREG] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < (x:real^3)$1 /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_PHASE_ER_COMPOSITE_AT] THEN REWRITE_TAC[NS_PF_PHASE_PHI_GAM; LIFT_DROP] THEN
  ASM_SIMP_TAC[NS_PF_PHASE_BB_DECOMP] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ]);;

(* All chart jets of the radial base component b_n are O(eps) on W.      *)
let NS_PF_PHASE_BASE_JETS_R_EPS = prove
 (`!c:ns69ctx r1 r2 ze t1 c1 c2.
     ns69_fixed c /\ &0 < r1 /\ &0 < c1 /\ c1 < c2
     ==> !m. ?A N. !n. N <= n
             ==> ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
                   (\x. lift(ns_bb c n x)) (A * ns_beps (ns69_h c) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `ns69_h c` NS_PF_PHASE_PHI_SMOOTH) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                 `ns_pf_phase_phiG (ns69_h c)`; `m:num`] NS_PF_PHASE_WREG_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `A3:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`]
         NS_PF_PHASE_ER_COMP_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `A5:real` (X_CHOOSE_TAC `N:num`)) THEN
  EXISTS_TAC `&2 pow m * A3 * abs A5` THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                 `n:num`] NS_PF_PHASE_ER_COMPOSITE_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `open(ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_PHASE_WREG_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_PHASE_BEPS) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                 `n:num`] NS_PF_PHASE_BB_IDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `s = ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2` THEN
  ABBREV_TAC `e = ns_beps (ns69_h c) n` THEN
  ABBREV_TAC `G1 = ns_pf_phase_phiG (ns69_h c) o ns_pf_phase_gam (ns69_h c)` THEN
  ABBREV_TAC `ER = ((\w. lift(ns_pf_phase_er c w)) o ns_pf_phase_lq (ns_bQ n)) o
                   (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c))` THEN
  MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
  EXISTS_TAC `\x. drop((G1:real^3->real^1) x) % (ER:real^3->real^1) x` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(&2 pow m * A3 * abs A5) * e = &2 pow m * A3 * (abs A5 * e)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `A5 * e` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* All chart jets of b_n are bounded on W, uniformly in large bands.       *)
let NS_PF_PHASE_BASE_JETS_R = prove
 (`!c:ns69ctx r1 r2 ze t1 c1 c2.
     ns69_fixed c /\ &0 < r1 /\ &0 < c1 /\ c1 < c2
     ==> !m. ?A N. !n. N <= n
             ==> ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
                   (\x. lift(ns_bb c n x)) A`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`]
         NS_PF_PHASE_BASE_JETS_R_EPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` (X_CHOOSE_TAC `N:num`)) THEN
  EXISTS_TAC `abs A` THEN EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `A * ns_beps (ns69_h c) n` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS o CONJUNCT1) THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_PHASE_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs A * ns_beps (ns69_h c) n` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_PHASE_F18_LOADED\n";;

