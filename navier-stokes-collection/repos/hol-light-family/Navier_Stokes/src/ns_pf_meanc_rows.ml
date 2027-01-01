(* ========================================================================= *)
(* Unit ns_pf_meanc_rows (used by the cycle steps 1, 3, 4): the mean        *)
(* velocity correction of a regular state, read in the band charts, is      *)
(* exactly the three rows of its mean potential and azimuthal field,        *)
(*   meanc = (-D_z Psi, v, (D_r + 1/R) Psi)                                  *)
(* (NS_PF_MEANC_ROWS), and its azimuthal row is in M_(9/10) for the states  *)
(* of the cycle (NS_PF_MEANC2_CLASS, _CSTATE).  Route: the change of meanc  *)
(* under a mean update (NS_PF_STATE_MEANC_CHANGE) from the zero means, and  *)
(* meanc = 0 for zero means: the chart reading of the base velocity is the  *)
(* base chart field (u_B is equivariant under rotations about the axis) and *)
(* the angular mean of a wave field with nonzero harmonics vanishes         *)
(* (NS_PF_WAVE_CURL and the integer phases of Lemma 7.1 (a)).               *)
(*                                                                           *)
(* Fragment f0: rotations, the equivariance of u_B, chart points.           *)
(* ========================================================================= *)

needs "src/ns_pf_cycle_core.ml";;
needs "src/ns_pf_wavecurl_f0.ml";;
needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_state_p81.ml";;
needs "src/ns_pf_state_covid.ml";;
needs "src/ns_pf_state_res.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Rotations about the axis and the chain rule.  Copied (renamed) from       *)
(* NS_P55_ROT_COORDS, NS_P55_ROT3_LINEAR, NS_P55_ROT_LINEAR, NS_P55_ROT_T1,  *)
(* NS_P55_BASIS_SPLIT, NS_P55_BASIS4_SPLIT, NS_P55_ROT_BASIS, NS_P55_ROT_PD,  *)
(* NS_P55_PD_LINEAR_COMPOSE, NS_P55_SOLVE2, NS_P55_ROT_EQUIV_PD1,            *)
(* NS_P55_ROT3_COMPONENTS and NS_P55_ROT_CURL of the unit ns_p55_asm.        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_MR_ROT_COORDS = prove
 (`!c s (z:real^(3,1)finite_sum).
     fstcart(ns_rot c s z)$1 = c * fstcart z$1 - s * fstcart z$2 /\
     fstcart(ns_rot c s z)$2 = s * fstcart z$1 + c * fstcart z$2 /\
     fstcart(ns_rot c s z)$3 = fstcart z$3 /\
     sndcart(ns_rot c s z) = sndcart z`,
  REWRITE_TAC[ns_rot; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3]);;

let NS_PF_MR_ROT3_LINEAR = prove
 (`!c s. linear(ns_rot3 c s)`,
  REWRITE_TAC[linear; ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_MR_ROT_LINEAR = prove
 (`!c s. linear(ns_rot c s)`,
  REWRITE_TAC[linear; ns_rot] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL] THEN
  REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_MR_ROT_T1 = prove
 (`!c s (z:real^(3,1)finite_sum).
     drop(sndcart(ns_rot c s z)) = drop(sndcart z)`,
  REWRITE_TAC[NS_PF_MR_ROT_COORDS]);;

let NS_PF_MR_BASIS_SPLIT = prove
 (`!i. 1 <= i /\ i <= 3
       ==> fstcart(basis i:real^(3,1)finite_sum) = basis i:real^3 /\
           sndcart(basis i:real^(3,1)finite_sum) = vec 0:real^1`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `i:num` (INST_TYPE [`:3`,`:M`; `:1`,`:N`] TEXT_BASIS_LOW)) THEN
  ASM_REWRITE_TAC[DIMINDEX_3]);;

let NS_PF_MR_BASIS4_SPLIT = prove
 (`fstcart(basis 4:real^(3,1)finite_sum) = vec 0:real^3 /\
   sndcart(basis 4:real^(3,1)finite_sum) = basis 1:real^1`,
  MP_TAC(ISPEC `1` (INST_TYPE [`:3`,`:M`; `:1`,`:N`] TEXT_BASIS_HIGH)) THEN
  REWRITE_TAC[DIMINDEX_3; DIMINDEX_1; ARITH]);;

let NS_PF_MR_ROT_BASIS = prove
 (`!c s. ns_rot c s (basis 1) = c % basis 1 + s % basis 2 /\
         ns_rot c s (basis 2) = --s % basis 1 + c % basis 2 /\
         ns_rot c s (basis 3) = basis 3:real^(3,1)finite_sum /\
         ns_rot c s (basis 4) = basis 4:real^(3,1)finite_sum`,
  REPEAT GEN_TAC THEN
  REPEAT CONJ_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
  REWRITE_TAC[ns_rot; PASTECART_INJ; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL] THEN
  SIMP_TAC[NS_PF_MR_BASIS_SPLIT; NS_PF_MR_BASIS4_SPLIT; ARITH] THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID; VEC_COMPONENT] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; VEC_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

let NS_PF_MR_ROT_PD = prove
 (`!c s (Fd:real^(3,1)finite_sum->real^N) z.
     Fd differentiable at (ns_rot c s z)
     ==> partial_derivative 1 (\y. Fd(ns_rot c s y)) z =
         c % partial_derivative 1 Fd (ns_rot c s z) + s % partial_derivative 2 Fd (ns_rot c s z) /\
         partial_derivative 2 (\y. Fd(ns_rot c s y)) z =
         --s % partial_derivative 1 Fd (ns_rot c s z) + c % partial_derivative 2 Fd (ns_rot c s z) /\
         partial_derivative 3 (\y. Fd(ns_rot c s y)) z = partial_derivative 3 Fd (ns_rot c s z) /\
         partial_derivative 4 (\y. Fd(ns_rot c s y)) z = partial_derivative 4 Fd (ns_rot c s z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\y. (Fd:real^(3,1)finite_sum->real^N)(ns_rot c s y)) = Fd o ns_rot c s`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. partial_derivative i ((Fd:real^(3,1)finite_sum->real^N) o ns_rot c s) z =
                    frechet_derivative Fd (at (ns_rot c s z)) (ns_rot c s (basis i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; NS_PF_MR_ROT_LINEAR; PARTIAL_DERIVATIVE_LINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `linear(frechet_derivative (Fd:real^(3,1)finite_sum->real^N) (at (ns_rot c s z)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[NS_PF_MR_ROT_BASIS; partial_derivative] THEN
  ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL]);;

let NS_PF_MR_PD_LINEAR_COMPOSE = prove
 (`!i (L:real^N->real^P) (G:real^M->real^N) z.
     linear L /\ G differentiable at z
     ==> partial_derivative i (\y. L(G y)) z = L(partial_derivative i G z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. (L:real^N->real^P)((G:real^M->real^N) y)) = L o G` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `frechet_derivative (L:real^N->real^P) (at ((G:real^M->real^N) z)) = L`
    (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
  ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR]);;

let NS_PF_MR_SOLVE2 = prove
 (`!c s (a1:real^N) a2 b1 b2.
     c pow 2 + s pow 2 = &1 /\ c % a1 + s % a2 = b1 /\ --s % a1 + c % a2 = b2
     ==> a1 = c % b1 - s % b2 /\ a2 = s % b1 + c % b2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_SUB_COMPONENT] THEN
  CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\v:real^N. v$i`) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\v:real^N. v$i`) THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  UNDISCH_TAC `c pow 2 + s pow 2 = &1` THEN CONV_TAC REAL_RING);;

let NS_PF_MR_ROT_EQUIV_PD1 = prove
 (`!c s (L:real^N->real^N) (Fd:real^(3,1)finite_sum->real^N) z.
     c pow 2 + s pow 2 = &1 /\ linear L /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Fd /\
     (!y. drop(sndcart y) < &1 ==> Fd(ns_rot c s y) = L(Fd y)) /\ drop(sndcart z) < &1
     ==> partial_derivative 1 Fd (ns_rot c s z) =
         c % L(partial_derivative 1 Fd z) - s % L(partial_derivative 2 Fd z) /\
         partial_derivative 2 Fd (ns_rot c s z) =
         s % L(partial_derivative 1 Fd z) + c % L(partial_derivative 2 Fd z) /\
         partial_derivative 3 Fd (ns_rot c s z) = L(partial_derivative 3 Fd z) /\
         partial_derivative 4 Fd (ns_rot c s z) = L(partial_derivative 4 Fd z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. drop(sndcart y) < &1 ==> (Fd:real^(3,1)finite_sum->real^N) differentiable at y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[NS_QSCALE_OPEN_TIME; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. partial_derivative i (\y. (Fd:real^(3,1)finite_sum->real^N)(ns_rot c s y)) z =
                    (L:real^N->real^N)(partial_derivative i Fd z)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS `partial_derivative i (\y. (L:real^N->real^N)((Fd:real^(3,1)finite_sum->real^N) y)) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; IN_ELIM_THM];
      MATCH_MP_TAC NS_PF_MR_PD_LINEAR_COMPOSE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `Fd:real^(3,1)finite_sum->real^N`; `z:real^(3,1)finite_sum`]
         NS_PF_MR_ROT_PD) THEN
  ANTS_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[NS_PF_MR_ROT_T1]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_MR_SOLVE2 THEN ASM_REWRITE_TAC[]);;

let NS_PF_MR_ROT3_COMPONENTS = prove
 (`!c s (v:real^3). ns_rot3 c s v$1 = c * v$1 - s * v$2 /\
                    ns_rot3 c s v$2 = s * v$1 + c * v$2 /\
                    ns_rot3 c s v$3 = v$3`,
  REWRITE_TAC[ns_rot3; VECTOR_3]);;

let NS_PF_MR_ROT_CURL = prove
 (`!c s (a:real^(3,1)finite_sum->real^3) z.
     c pow 2 + s pow 2 = &1 /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} a /\
     (!y. drop(sndcart y) < &1 ==> a(ns_rot c s y) = ns_rot3 c s (a y)) /\
     drop(sndcart z) < &1
     ==> ns_curl a (ns_rot c s z) = ns_rot3 c s (ns_curl a z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `ns_rot3 c s`; `a:real^(3,1)finite_sum->real^3`;
                 `z:real^(3,1)finite_sum`] NS_PF_MR_ROT_EQUIV_PD1) THEN
  ASM_REWRITE_TAC[NS_PF_MR_ROT3_LINEAR] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_curl] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; NS_PF_MR_ROT3_COMPONENTS;
              VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  UNDISCH_TAC `c pow 2 + s pow 2 = &1` THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The base velocity is equivariant; its cylindrical components at the       *)
(* chart points of a band do not depend on the angle.                        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_MR_BASE_EQUIV = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> !cc ss (z:real^(3,1)finite_sum).
           cc pow 2 + ss pow 2 = &1 /\ drop(sndcart z) < &1
           ==> ns69_AB c (ns_rot cc ss z) = ns_rot3 cc ss (ns69_AB c z) /\
               ns69_BB c (ns_rot cc ss z) = ns_rot3 cc ss (ns69_BB c z)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let NS_PF_MR_UB_EQUIV = prove
 (`!c:ns69ctx cc ss (z:real^(3,1)finite_sum).
     ns69_fixed c /\ cc pow 2 + ss pow 2 = &1 /\ drop(sndcart z) < &1
     ==> ns69_uB c (ns_rot cc ss z) = ns_rot3 cc ss (ns69_uB c z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns69_uB] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_BASE_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_MR_BASE_EQUIV) THEN
  MP_TAC(ISPECL [`cc:real`; `ss:real`; `ns69_AB c`; `z:real^(3,1)finite_sum`] NS_PF_MR_ROT_CURL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  SIMP_TAC[MATCH_MP LINEAR_ADD (SPECL [`cc:real`; `ss:real`] NS_PF_MR_ROT3_LINEAR)]);;

(* The chart points of a band at angle th are rotations of the one at 0.     *)
let NS_PF_MR_CPOINT_ROT = prove
 (`!h n (p:real^(3,2)finite_sum) th.
     ns_cpoint h n p th = ns_rot (cos th) (sin th) (ns_cpoint h n p (&0))`,
  REWRITE_TAC[ns_cpoint; ns_rot; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; COS_0; SIN_0] THEN
  REWRITE_TAC[PASTECART_INJ; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC);;

let NS_PF_MR_CPOINT_FACTS = prove
 (`!h n (p:real^(3,2)finite_sum) th.
     p IN ns_ldom h
     ==> &0 < ns_rr2 (ns_cpoint h n p th) /\ drop(sndcart (ns_cpoint h n p th)) < &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_cpoint; ns_rr2; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP; ns_unchart] THEN
  SUBGOAL_THEN `&0 < ns_bQ n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bQ; REAL_LT_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `((sqrt (ns_bQ n) * fstcart (p:real^(3,2)finite_sum)$1) * cos th) pow 2 +
                  ((sqrt (ns_bQ n) * fstcart p$1) * sin th) pow 2 =
                  (sqrt (ns_bQ n) * fstcart p$1) pow 2` SUBST1_TAC THENL
     [MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[SQRT_POS_LT];
    SUBGOAL_THEN `&0 < ns_bQ n * (fstcart (p:real^(3,2)finite_sum))$3` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]]);;

print_string "NS_PF_MR_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: the base and wave parts of the chart reading of the        *)
(* velocity, meanc = 0 for zero mean fields, NS_PF_MEANC_ROWS,              *)
(* NS_PF_MEANC2_CLASS and NS_PF_MEANC2_CLASS_CSTATE.                        *)
(* ========================================================================= *)

let NS_PF_MR_ER_POLAR = prove
 (`!r th zz. &0 < r
     ==> ns_er (vector[r * cos th; r * sin th; zz]:real^3) = vector[cos th; sin th; &0] /\
         ns_eth (vector[r * cos th; r * sin th; zz]:real^3) = vector[--sin th; cos th; &0]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_er; ns_eth; VECTOR_3] THEN
  SUBGOAL_THEN `sqrt((r * cos th) pow 2 + (r * sin th) pow 2) = r` SUBST1_TAC THENL
   [SUBGOAL_THEN `(r * cos th) pow 2 + (r * sin th) pow 2 = r pow 2` SUBST1_TAC THENL
     [MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    MATCH_MP_TAC POW_2_SQRT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT] THEN
  UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD);;

let NS_PF_MR_BASE_CCYL = prove
 (`!(c:ns69ctx) n a (p:real^(3,2)finite_sum) th.
     ns69_fixed c /\ p IN ns_ldom (ns69_h c)
     ==> ns_ccyl (ns69_h c) n a (\z y. ns69_uB c z) p th =
         ns_bQ n rpow a % ns69_uB c (ns_cpoint (ns69_h c) n p (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_ccyl] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`; `p:real^(3,2)finite_sum`; `&0`] NS_PF_MR_CPOINT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [NS_PF_MR_CPOINT_ROT] THEN
  SUBGOAL_THEN `cos th pow 2 + sin th pow 2 = &1` ASSUME_TAC THENL
   [MESON_TAC[SIN_CIRCLE; REAL_ADD_SYM]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_MR_UB_EQUIV] THEN
  SUBGOAL_THEN `&0 < sqrt(ns_bQ n) * (fstcart (p:real^(3,2)finite_sum))$1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN REWRITE_TAC[ns_bQ; REAL_LT_INV_EQ] THEN
      MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
      UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
      SIMP_TAC[ns_ldom; ns_cdom; IN_ELIM_THM]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cpoint; ns_rot; FSTCART_PASTECART; VECTOR_3; COS_0; SIN_0] THEN
  REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_ADD_RID; REAL_MUL_LZERO; REAL_ADD_LID] THEN
  REWRITE_TAC[ns_unchart; VECTOR_3] THEN
  SUBGOAL_THEN `!r. cos th * r = r * cos th /\ sin th * r = r * sin th` (fun th -> REWRITE_TAC[th]) THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_MR_ER_POLAR] THEN
  ABBREV_TAC `u = ns69_uB c (pastecart (vector [sqrt (ns_bQ n) * fstcart (p:real^(3,2)finite_sum)$1; &0;
                                               ns_bQ n rpow ns_dexp (ns69_h c) * fstcart p$2])
                                      (lift (&1 - ns_bQ n * fstcart p$3)))` THEN
  REWRITE_TAC[DOT_3; VECTOR_3; NS_PF_MR_ROT3_COMPONENTS] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  UNDISCH_TAC `cos th pow 2 + sin th pow 2 = &1` THEN CONV_TAC REAL_RING);;

(* The angular integral of a wave field with nonzero harmonics vanishes:    *)
(* the has_integral core of NS_PF_CORE_AMEAN_WAVE_AT (ns_pf_cycle_core.ml), *)
(* copied.                                                                   *)
let NS_PF_MR_WAVE_HAS0 = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) (y:real^2).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     FINITE Hs /\ ~(&0 IN Hs)
     ==> ((\s:real^1. ns_cylc (fstcart (ns_rot (cos(drop s)) (sin(drop s)) z))
                              (ns_wave_field c g us Hs a f (ns_rot (cos(drop s)) (sin(drop s)) z) y))
          has_integral vec 0) (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `ns_rr2 (z:real^(3,1)finite_sum) = &0` THENL
   [MATCH_MP_TAC HAS_INTEGRAL_EQ THEN EXISTS_TAC `(\s:real^1. vec 0:real^3)` THEN
    REWRITE_TAC[HAS_INTEGRAL_0] THEN X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_wave_field] THEN
    SUBGOAL_THEN `ns_labs_at c g (ns_rot (cos(drop s)) (sin(drop s)) z) y = {}` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_CORE_LABS_AT_AXIS THEN
      SUBGOAL_THEN `cos(drop s) pow 2 + sin(drop s) pow 2 = &1` ASSUME_TAC THENL
       [MESON_TAC[SIN_CIRCLE; REAL_ADD_SYM]; ALL_TAC] THEN
      ASM_SIMP_TAC[NS_PF_CORE_RR2_ROT];
      REWRITE_TAC[VSUM_CLAUSES; NS_PF_CORE_CYLC_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_rr2 (z:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_SB_RR2_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_labs_at c g z y`; `Hs:int->bool`;
                 `\lab:num#(int#int#int)#bool. ns_bQ (ns_lband lab) rpow (--a)`;
                 `\(lab:num#(int#int#int)#bool) (m:int) (i:num).
                     f lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y) * cexp(ii * Cx(ns_kmphase c g us lab m z y))`;
                 `\(lab:num#(int#int#int)#bool) (m:int).
                     ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lp c g us lab`]
                NS_PF_CORE_MODES_HAS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CORE_LABS_AT_FINITE] THEN
    MAP_EVERY X_GEN_TAC [`l:num#(int#int#int)#bool`; `m:int`] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_CORE_MODE_INTEGER THEN
    SUBGOAL_THEN `(l:num#(int#int#int)#bool) IN ns_labels c g` (fun th -> ASM_SIMP_TAC[th]) THENL
     [UNDISCH_TAC `(l:num#(int#int#int)#bool) IN ns_labs_at c g z y` THEN SIMP_TAC[ns_labs_at; IN_ELIM_THM];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] HAS_INTEGRAL_EQ)) THEN
  X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `cos(drop s) pow 2 + sin(drop s) pow 2 = &1` ASSUME_TAC THENL
   [MESON_TAC[SIN_CIRCLE; REAL_ADD_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < fstcart (ns_rot (cos(drop s)) (sin(drop s)) z)$1 pow 2 +
                    fstcart (ns_rot (cos(drop s)) (sin(drop s)) z)$2 pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ns_rr2] THEN ASM_SIMP_TAC[NS_PF_CORE_RR2_ROT]; ALL_TAC] THEN
  REWRITE_TAC[ns_wave_field] THEN ASM_SIMP_TAC[NS_PF_CORE_LABS_AT_ROT; NS_PF_CORE_LPT2_ROT] THEN
  ASM_SIMP_TAC[LINEAR_VSUM; LINEAR_CMUL; NS_PF_CORE_CYLC_LINEAR; NS_PF_CORE_LABS_AT_FINITE; o_DEF;
               NS_PF_CORE_WAVE_TERM_CYLC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(lab:num#(int#int#int)#bool) IN ns_labels c g` (fun th -> ASM_SIMP_TAC[th]) THEN
    UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labs_at c g z y` THEN SIMP_TAC[ns_labs_at; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CORE_KMPHASE_ROT; COMPLEX_MUL_ASSOC]);;

(* Graph curls: additivity and fields constant in the torus variable.       *)
let NS_PF_MR_GCURL_ADD = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) V z y.
     (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
     (\w. V (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> ns_gcurl h (\z y. U z y + V z y) z y = ns_gcurl h U z y + ns_gcurl h V z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_gcurl] THEN
  ASM_SIMP_TAC[NS_PF_CORE_GP_ADD] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_MR_GCURL_ZFIELD = prove
 (`!h (F0:real^(3,1)finite_sum->real^3) z y.
     ns_gcurl h (\z y. F0 z) z y = ns_curl F0 z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_gcurl; ns_gpartial; ns_curl; ETA_AX; FRECHET_DERIVATIVE_CONST_AT] THEN
  REWRITE_TAC[VECTOR_ADD_RID]);;

(* The lifted wave field of cut amplitudes is jointly differentiable off the axis. *)
let NS_PF_MR_WAVE_DIFF = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a P alpha
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ FINITE Hs /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P alpha (\lab. f lab m i)) /\
     &0 < ns_rr2 z /\ drop(sndcart z) < &1
     ==> (\w. ns_wave_field c g us Hs a f (fstcart w) (sndcart w)) differentiable (at (pastecart z y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum |
                 &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_qq (ns69_h c) z + &1)}` THEN
  ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; ns_local_domain] THEN ASM_REAL_ARITH_TAC]);;

(* The velocity of a state with zero mean fields, off the axis.             *)
let NS_PF_MR_VEL00 = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) alpha
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ FINITE Hs /\ ~(&0 IN Hs) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. wpot lab m i)) /\
     &0 < ns_rr2 z /\ drop(sndcart z) < &1
     ==> ns_st_vel c g us Hs wpot (\q. vec 0) (\q. vec 0) z y =
         ns69_uB c z + ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us wpot lab m i p) z y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_BASE_FACTS) THEN
  REWRITE_TAC[ns_st_vel; ns_st_pot; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  MP_TAC(ISPECL [`ns69_h c`; `\z:real^(3,1)finite_sum. \y:real^2. ns69_AB c z`;
                 `ns_wave_pot c g us Hs wpot`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_MR_GCURL_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. ns69_AB c (fstcart w)) = ns69_AB c o fstcart`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
      SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_FSTCART; FSTCART_PASTECART] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_REWRITE_TAC[NS_PF_SB_OPEN_T1; IN_ELIM_THM];
      REWRITE_TAC[ns_wave_pot] THEN MATCH_MP_TAC NS_PF_MR_WAVE_DIFF THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha:real`] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NS_PF_MR_GCURL_ZFIELD; ETA_AX] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_WAVE_CURL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`Hs:int->bool`;
    `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
    `z:real^(3,1)finite_sum`; `y:real^2`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `alpha:real` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ns69_uB; ETA_AX] THEN VECTOR_ARITH_TAC);;

(* The chart reading of a sum of lifted fields.                              *)
let NS_PF_MR_CCYL_ADD = prove
 (`!h n a (U:real^(3,1)finite_sum->real^2->real^3) V p th.
     ns_ccyl h n a (\z y. U z y + V z y) p th = ns_ccyl h n a U p th + ns_ccyl h n a V p th`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ccyl] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[GSYM VECTOR_ADD_LDISTRIB] THEN AP_TERM_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; DOT_LADD]);;

let NS_PF_MR_PPT_CPOINT = prove
 (`!h n (p:real^(3,2)finite_sum). ns_pf_sb_ppt h n (fstcart p) = ns_cpoint h n p (&0)`,
  REWRITE_TAC[ns_pf_sb_ppt; ns_cpoint; COS_0; SIN_0; REAL_MUL_RID; REAL_MUL_RZERO]);;

(* The chart reading of the velocity with zero mean fields, at angle th.   *)
let NS_PF_MR_CCYL00 = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) alpha
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n (p:real^(3,2)finite_sum) th.
     ns69_setup c g us /\ FINITE Hs /\ ~(&0 IN Hs) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. wpot lab m i)) /\
     p IN ns_ldom (ns69_h c)
     ==> ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot (\q. vec 0) (\q. vec 0)) p th =
         ns_bQ n rpow ns_aexp (ns69_h c) % ns69_uB c (ns_cpoint (ns69_h c) n p (&0)) +
         ns_bQ n rpow ns_aexp (ns69_h c) %
         ns_cylc (fstcart (ns_rot (cos th) (sin th) (ns_cpoint (ns69_h c) n p (&0))))
                 (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us wpot lab m i p)
                    (ns_rot (cos th) (sin th) (ns_cpoint (ns69_h c) n p (&0)))
                    (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`; `p:real^(3,2)finite_sum`; `th:real`] NS_PF_MR_CPOINT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c))
      (\z y. ns69_uB c z +
             ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us wpot lab m i p) z y) p th` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_ccyl] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `alpha:real`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `ns_cpoint (ns69_h c) n p th`;
                   `ns_Jipow (ns_clev (ns69_h c) n) (sndcart (p:real^(3,2)finite_sum))`] NS_PF_MR_VEL00) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_MR_CCYL_ADD] THEN BINOP_TAC THENL
   [MATCH_MP_TAC NS_PF_MR_BASE_CCYL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_ccyl] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[GSYM NS_PF_MR_CPOINT_ROT; ns_cylc]]);;

(* With zero mean fields the mean velocity correction vanishes.            *)
let NS_PF_MR_MEANC00 = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) alpha
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n (p:real^(3,2)finite_sum).
     ns69_setup c g us /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     FINITE Hs /\ ~(&0 IN Hs) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. wpot lab m i)) /\
     p IN ns_ldom (ns69_h c)
     ==> ns_st_meanc c g us Hs wpot (\q. vec 0) (\q. vec 0) n p = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot (\q. vec 0) (\q. vec 0)) p (drop s))
     has_integral (content(interval[lift(&0),lift(&2 * pi)]) %
                   (ns_bQ n rpow ns_aexp (ns69_h c) % ns69_uB c (ns_cpoint (ns69_h c) n p (&0))) +
                   ns_bQ n rpow ns_aexp (ns69_h c) % vec 0))
    (interval[lift(&0),lift(&2 * pi)])`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `alpha:real`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `n:num`;
                   `p:real^(3,2)finite_sum`] NS_PF_MR_CCYL00) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC HAS_INTEGRAL_ADD THEN
    REWRITE_TAC[HAS_INTEGRAL_CONST] THEN MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
    MATCH_MP_TAC NS_PF_MR_WAVE_HAS0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_st_meanc; ns_cmean; ns_thmean] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN `content(interval[lift(&0),lift(&2 * pi)]) = &2 * pi` SUBST1_TAC THENL
   [SIMP_TAC[CONTENT_1; LIFT_DROP; PI_POS; REAL_LT_IMP_LE; REAL_LE_MUL; REAL_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID; VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN `inv(&2 * pi) * (&2 * pi) * ns_bQ n rpow ns_aexp (ns69_h c) = ns_bQ n rpow ns_aexp (ns69_h c)`
  SUBST1_TAC THENL
   [MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_SB_BCHART_EQ; NS_PF_MR_PPT_CPOINT; VECTOR_SUB_REFL]);;

let NS_PF_MEANC_ROWS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
    (pm:real^(3,2)finite_sum->real^1) n (p:real^(3,2)finite_sum).
     ns69_setup c g us /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_meanc c g us Hs wpot Psi vth n p =
         vector[--drop(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) Psi) p);
                drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) vth p);
                drop(ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) Psi) p) +
                drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) Psi p) / (fstcart p)$1]:real^3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_st_regular c g us Hs wpot wpr (\q:real^(3,2)finite_sum. vec 0:real^1) (\q. vec 0) pm`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
    REWRITE_TAC[ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `\q:real^(3,2)finite_sum. vec 0:real^1`; `\q:real^(3,2)finite_sum. vec 0:real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `Psi:real^(3,2)finite_sum->real^1`;
                 `vth:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`]
                NS_PF_STATE_MEANC_CHANGE) THEN
  REWRITE_TAC[VECTOR_ADD_LID; ETA_AX] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ns_st_meanc c g us Hs wpot (\q:real^(3,2)finite_sum. vec 0:real^1) (\q. vec 0) n p = vec 0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_MR_MEANC00 THEN EXISTS_TAC `&0` THEN
    UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
    REWRITE_TAC[ns_st_regular] THEN SIMP_TAC[] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[VECTOR_ADD_LID]]);;

(* The mean classes only see the chart domain.                              *)
let NS_PF_MR_MCLS_LOCAL = prove
 (`!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N) f'.
     ns69_fixed c /\ ns_mcls c n0 alpha f /\
     (!n p. n0 <= n /\ p IN ns_ldom (ns69_h c) ==> f' n p = f n p)
     ==> ns_mcls c n0 alpha f'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`) o
      check (is_forall o concl)) THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `(f:num->real^(3,2)finite_sum->real^N) n` THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ns_tshift a (p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[NS_PF_CLASSES_TSHIFT_LDOM]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
    EXISTS_TAC `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}:real^(3,2)finite_sum->bool` THEN
    EXISTS_TAC `f:num->real^(3,2)finite_sum->real^N` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `(n0:num) <= n` THEN
    ASM_SIMP_TAC[OPEN_EMPTY; NOT_IN_EMPTY; SUBSET_REFL; NS_PF_CLASSES_CSHELL_LDOM]]);;

let NS_PF_MEANC2_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 bw cE cEa cD (Hs:int->bool) wpot wpr Psi vth pm.
     ns69_setup c g us /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm
     ==> ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_st_regular c g us Hs wpot wpr Psi vth pm` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_GSTATE_REGULAR THEN
    MAP_EVERY EXISTS_TAC [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                          `bw:real`; `cE:real`; `cEa:real`; `cD:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10) (vth:real^(3,2)finite_sum->real^1)` MP_TAC THENL
   [UNDISCH_TAC `ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm` THEN
    REWRITE_TAC[ns_pf_core_gstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_Mcls] THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_MR_MCLS_LOCAL THEN
  EXISTS_TAC `\n. ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (vth:real^(3,2)finite_sum->real^1)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_MEANC_ROWS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_3; LIFT_DROP]);;

let NS_PF_MEANC2_CLASS_CSTATE = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j (Hs:int->bool) wpot wpr Psi vth pm.
     ns69_setup c g us /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
     ==> ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_st_regular c g us Hs wpot wpr Psi vth pm` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_CSTATE_REGULAR THEN
    MAP_EVERY EXISTS_TAC [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10) (vth:real^(3,2)finite_sum->real^1)` MP_TAC THENL
   [UNDISCH_TAC `ns_cstate c g us w0 j Hs wpot wpr Psi vth pm` THEN
    REWRITE_TAC[ns_cstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_Mcls] THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_MR_MCLS_LOCAL THEN
  EXISTS_TAC `\n. ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (vth:real^(3,2)finite_sum->real^1)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_MEANC_ROWS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_3; LIFT_DROP]);;

print_string "NS_PF_MR_F1_LOADED\n";;

