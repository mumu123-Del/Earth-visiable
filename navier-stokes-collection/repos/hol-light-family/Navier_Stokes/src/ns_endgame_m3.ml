(* ========================================================================= *)
(* Theorem 3.1 ==> Clay alternative (D): localize the local field (Prop     *)
(* 10.1), extend its force past t = 1 (Lemmas 10.2-10.3), rescale to every  *)
(* positive viscosity (Section 10.4), then apply                             *)
(* NS_PERIODIC_BREAKDOWN_FROM_CANDIDATES (ns_endgame_d.ml).                  *)
(* ========================================================================= *)

needs "src/ns_localize.ml";;
needs "src/ns_time_ext.ml";;
needs "src/ns_endgame_d.ml";;
needs "src/ns_force_limits.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_LOC_TAU0_LT_1 = prove
 (`!qstar. &0 < ns_loc_tau0 qstar ==> &0 < &1 - ns_loc_tau0 qstar`,
  REWRITE_TAC[ns_loc_tau0] THEN REAL_ARITH_TAC);;

let NS_LOC_TAU0_POS = prove
 (`!qstar. &0 < qstar ==> &0 < ns_loc_tau0 qstar`,
  REWRITE_TAC[ns_loc_tau0] THEN REAL_ARITH_TAC);;

let NS_CANDIDATE_FROM_LOCAL_FIELD = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
     ==> ?(u:real^(3,1)finite_sum->real^3) (pr:real^(3,1)finite_sum->real^1)
          (f:real^(3,1)finite_sum->real^3) (K:real^3->bool).
           ns_blowup_candidate (&1) u pr f K`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &2 /\ &0 < qstar` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p` THEN
    REWRITE_TAC[ns_local_field] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_loc_force h qstar A Bth p`; `ns_loc_support h qstar`]
         NS_SMOOTH_EXTENSION_PAST_ONE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_LOC_SUPPORT_COMPACT] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[NS_LOC_FIELDS_SMOOTH];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPEC_ALL NS_LOC_FORCE_VANISH) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC_ALL NS_LOC_FORCE_LIMITS) THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `g:real^(3,1)finite_sum->real^3` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC
   [`ns_loc_velocity h qstar (A:real^(3,1)finite_sum->real^3) Bth`;
    `ns_loc_pressure h qstar (p:real^(3,1)finite_sum->real^1)`;
    `g:real^(3,1)finite_sum->real^3`; `ns_loc_support h qstar`] THEN
  REWRITE_TAC[ns_blowup_candidate; NS_LOC_SUPPORT_COMPACT] THEN
  MP_TAC(SPEC_ALL NS_LOC_FIELDS_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < ns_loc_tau0 qstar /\ ns_loc_tau0 qstar < &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_loc_tau0] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `&1 - ns_loc_tau0 qstar` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC_ALL NS_LOC_VANISH) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THENL
     [SUBGOAL_THEN `(g:real^(3,1)finite_sum->real^3) z = ns_loc_force h qstar A Bth p z`
      SUBST1_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC_ALL NS_LOC_FORCE_VANISH) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_loc_force];
      MP_TAC(SPEC_ALL NS_LOC_DIV_FREE) THEN ASM_SIMP_TAC[]];
    MP_TAC(SPEC_ALL NS_LOC_UNBOUNDED) THEN ASM_REWRITE_TAC[]]);;

let NS_CANDIDATE_EXISTENCE_FROM_THEOREM_3_1 = prove
 (`NS_THEOREM_3_1_STATEMENT ==> NS_CANDIDATE_EXISTENCE_STATEMENT`,
  REWRITE_TAC[NS_THEOREM_3_1_LOCAL_FIELD; NS_CANDIDATE_EXISTENCE_STATEMENT] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_CANDIDATE_FROM_LOCAL_FIELD) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real^(3,1)finite_sum->real^3`; `pr:real^(3,1)finite_sum->real^1`;
                       `f:real^(3,1)finite_sum->real^3`; `K:real^3->bool`] THEN
  DISCH_TAC THEN X_GEN_TAC `nu:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&1`; `u:real^(3,1)finite_sum->real^3`; `pr:real^(3,1)finite_sum->real^1`;
                 `f:real^(3,1)finite_sum->real^3`; `K:real^3->bool`;
                 `inv(sqrt nu)`; `&1`] NS_CANDIDATE_AFFINE) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_INV_EQ; SQRT_POS_LT] THEN
  SUBGOAL_THEN `&1 * &1 / inv(sqrt nu) pow 2 = nu` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_INV; REAL_INV_INV] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN REWRITE_TAC[real_div; REAL_INV_INV; REAL_MUL_LID];
    MESON_TAC[]]);;

let NS_PERIODIC_BREAKDOWN_FROM_THEOREM_3_1 = prove
 (`NS_THEOREM_3_1_STATEMENT ==> NS_BREAKDOWN_PERIODIC_STATEMENT`,
  DISCH_THEN(MP_TAC o MATCH_MP NS_CANDIDATE_EXISTENCE_FROM_THEOREM_3_1) THEN
  REWRITE_TAC[NS_CANDIDATE_EXISTENCE_STATEMENT] THEN
  REWRITE_TAC[NS_PERIODIC_BREAKDOWN_FROM_CANDIDATES]);;

