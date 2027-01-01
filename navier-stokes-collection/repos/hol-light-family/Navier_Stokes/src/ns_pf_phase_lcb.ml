(* ========================================================================= *)
(* ns_pf_phase_lcb.ml: the mirror symmetry and the uniform label constants,  *)
(* the third of the four files of the Lemma 7.1 development                  *)
(* (ns_pf_phase_l71, ns_pf_phase_jr, ns_pf_phase_lcb, ns_pf_phase);          *)
(* ns_pf_phase.ml needs this file.                                           *)
(*                                                                           *)
(* Contents (fragment f19): the mirror symmetry R -> -R of the chart and the *)
(* uniform label constants. Rotations about the axis and the equivariance of *)
(* u_B (copied, renamed, from ns_pf_meanc_rows.ml), F_n and G_n even in R,   *)
(* b_n odd, the R-derivatives of F_n, G_n odd (NS_PF_PHASE_SHEAR_MIRROR),    *)
(* the bounds at every active representative (NS_PF_PHASE_REP_BOUNDS_ALL),   *)
(* the label constants for every label, R < 0 representatives included       *)
(* (NS_PF_PHASE_LABEL_LAM_ALL, NS_PF_PHASE_LABEL_BS_ALL), and the export     *)
(* NS_PF_PHASE_LABEL_CONST_BOUNDS. No constant is defined in this file.      *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_phase_l71.ml";;
needs "src/ns_pf_phase_jr.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f19: the mirror symmetry and the uniform label constants.       *)
(* Rotations about the axis and the equivariance of u_B (copied, renamed),  *)
(* the mirror R -> -R of the chart (F_n, G_n even, b_n odd, the R-          *)
(* derivatives of F_n, G_n odd), the representative bounds for every active *)
(* point (NS_PF_PHASE_REP_BOUNDS_ALL), the label constants for every label  *)
(* (NS_PF_PHASE_LABEL_LAM_ALL, NS_PF_PHASE_LABEL_BS_ALL), and the export    *)
(* NS_PF_PHASE_LABEL_CONST_BOUNDS.                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Rotations about the axis and the chain rule. Copied (renamed) from        *)
(* ns_pf_meanc_rows.ml (names NS_PF_MR_), which has them from ns_p55_asm.ml  *)
(* (names NS_P55_); neither file is loaded here. The smoothness of A_B is    *)
(* read off ns69_fixed.                                                      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_PHASE_AB_SMOOTH = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns69_AB c)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ETA_AX]);;

let NS_PF_PHASE_MR_ROT_COORDS = prove
 (`!c s (z:real^(3,1)finite_sum).
     fstcart(ns_rot c s z)$1 = c * fstcart z$1 - s * fstcart z$2 /\
     fstcart(ns_rot c s z)$2 = s * fstcart z$1 + c * fstcart z$2 /\
     fstcart(ns_rot c s z)$3 = fstcart z$3 /\
     sndcart(ns_rot c s z) = sndcart z`,
  REWRITE_TAC[ns_rot; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3]);;

let NS_PF_PHASE_MR_ROT3_LINEAR = prove
 (`!c s. linear(ns_rot3 c s)`,
  REWRITE_TAC[linear; ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_PHASE_MR_ROT_LINEAR = prove
 (`!c s. linear(ns_rot c s)`,
  REWRITE_TAC[linear; ns_rot] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL] THEN
  REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_MR_ROT_T1 = prove
 (`!c s (z:real^(3,1)finite_sum).
     drop(sndcart(ns_rot c s z)) = drop(sndcart z)`,
  REWRITE_TAC[NS_PF_PHASE_MR_ROT_COORDS]);;

let NS_PF_PHASE_MR_BASIS_SPLIT = prove
 (`!i. 1 <= i /\ i <= 3
       ==> fstcart(basis i:real^(3,1)finite_sum) = basis i:real^3 /\
           sndcart(basis i:real^(3,1)finite_sum) = vec 0:real^1`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `i:num` (INST_TYPE [`:3`,`:M`; `:1`,`:N`] TEXT_BASIS_LOW)) THEN
  ASM_REWRITE_TAC[DIMINDEX_3]);;

let NS_PF_PHASE_MR_BASIS4_SPLIT = prove
 (`fstcart(basis 4:real^(3,1)finite_sum) = vec 0:real^3 /\
   sndcart(basis 4:real^(3,1)finite_sum) = basis 1:real^1`,
  MP_TAC(ISPEC `1` (INST_TYPE [`:3`,`:M`; `:1`,`:N`] TEXT_BASIS_HIGH)) THEN
  REWRITE_TAC[DIMINDEX_3; DIMINDEX_1; ARITH]);;

let NS_PF_PHASE_MR_ROT_BASIS = prove
 (`!c s. ns_rot c s (basis 1) = c % basis 1 + s % basis 2 /\
         ns_rot c s (basis 2) = --s % basis 1 + c % basis 2 /\
         ns_rot c s (basis 3) = basis 3:real^(3,1)finite_sum /\
         ns_rot c s (basis 4) = basis 4:real^(3,1)finite_sum`,
  REPEAT GEN_TAC THEN
  REPEAT CONJ_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
  REWRITE_TAC[ns_rot; PASTECART_INJ; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL] THEN
  SIMP_TAC[NS_PF_PHASE_MR_BASIS_SPLIT; NS_PF_PHASE_MR_BASIS4_SPLIT; ARITH] THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID; VEC_COMPONENT] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; VEC_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_MR_ROT_PD = prove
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
    ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; NS_PF_PHASE_MR_ROT_LINEAR; PARTIAL_DERIVATIVE_LINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `linear(frechet_derivative (Fd:real^(3,1)finite_sum->real^N) (at (ns_rot c s z)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_MR_ROT_BASIS; partial_derivative] THEN
  ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL]);;

let NS_PF_PHASE_MR_PD_LINEAR_COMPOSE = prove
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

let NS_PF_PHASE_MR_SOLVE2 = prove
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

let NS_PF_PHASE_MR_ROT_EQUIV_PD1 = prove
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
      MATCH_MP_TAC NS_PF_PHASE_MR_PD_LINEAR_COMPOSE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `Fd:real^(3,1)finite_sum->real^N`; `z:real^(3,1)finite_sum`]
         NS_PF_PHASE_MR_ROT_PD) THEN
  ANTS_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[NS_PF_PHASE_MR_ROT_T1]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_PHASE_MR_SOLVE2 THEN ASM_REWRITE_TAC[]);;

let NS_PF_PHASE_MR_ROT3_COMPONENTS = prove
 (`!c s (v:real^3). ns_rot3 c s v$1 = c * v$1 - s * v$2 /\
                    ns_rot3 c s v$2 = s * v$1 + c * v$2 /\
                    ns_rot3 c s v$3 = v$3`,
  REWRITE_TAC[ns_rot3; VECTOR_3]);;

let NS_PF_PHASE_MR_ROT_CURL = prove
 (`!c s (a:real^(3,1)finite_sum->real^3) z.
     c pow 2 + s pow 2 = &1 /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} a /\
     (!y. drop(sndcart y) < &1 ==> a(ns_rot c s y) = ns_rot3 c s (a y)) /\
     drop(sndcart z) < &1
     ==> ns_curl a (ns_rot c s z) = ns_rot3 c s (ns_curl a z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `ns_rot3 c s`; `a:real^(3,1)finite_sum->real^3`;
                 `z:real^(3,1)finite_sum`] NS_PF_PHASE_MR_ROT_EQUIV_PD1) THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_MR_ROT3_LINEAR] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_curl] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; NS_PF_PHASE_MR_ROT3_COMPONENTS;
              VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  UNDISCH_TAC `c pow 2 + s pow 2 = &1` THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The base velocity is equivariant; its cylindrical components at the       *)
(* chart points of a band do not depend on the angle.                        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_PHASE_MR_BASE_EQUIV = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> !cc ss (z:real^(3,1)finite_sum).
           cc pow 2 + ss pow 2 = &1 /\ drop(sndcart z) < &1
           ==> ns69_AB c (ns_rot cc ss z) = ns_rot3 cc ss (ns69_AB c z) /\
               ns69_BB c (ns_rot cc ss z) = ns_rot3 cc ss (ns69_BB c z)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let NS_PF_PHASE_MR_UB_EQUIV = prove
 (`!c:ns69ctx cc ss (z:real^(3,1)finite_sum).
     ns69_fixed c /\ cc pow 2 + ss pow 2 = &1 /\ drop(sndcart z) < &1
     ==> ns69_uB c (ns_rot cc ss z) = ns_rot3 cc ss (ns69_uB c z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns69_uB] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_PHASE_AB_SMOOTH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_PHASE_MR_BASE_EQUIV) THEN
  MP_TAC(ISPECL [`cc:real`; `ss:real`; `ns69_AB c`; `z:real^(3,1)finite_sum`] NS_PF_PHASE_MR_ROT_CURL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  SIMP_TAC[MATCH_MP LINEAR_ADD (SPECL [`cc:real`; `ss:real`] NS_PF_PHASE_MR_ROT3_LINEAR)]);;


(* ------------------------------------------------------------------------- *)
(* The mirror R -> -R of the chart (rotation by pi about the axis): F_n and  *)
(* G_n are even in R, b_n is odd, and the R-derivatives of F_n, G_n are odd. *)
(* ------------------------------------------------------------------------- *)

let NS_PF_PHASE_BCYL_MIRROR = prove
 (`!c:ns69ctx m:real^3. ns69_fixed c /\ m$3 < &1
     ==> ns_bcyl c (vector[--(m$1); m$2; m$3]) =
         vector[--(ns_bcyl c m$1); --(ns_bcyl c m$2); ns_bcyl c m$3]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bcyl; VECTOR_3] THEN
  SUBGOAL_THEN `pastecart (vector[--((m:real^3)$1); &0; m$2]:real^3) (lift(m$3)) =
                ns_rot (--(&1)) (&0) (pastecart (vector[m$1; &0; m$2]:real^3) (lift(m$3)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_rot; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; PASTECART_INJ] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `--(&1)`; `&0`;
                 `pastecart (vector[(m:real^3)$1; &0; m$2]:real^3) (lift(m$3))`]
         NS_PF_PHASE_MR_UB_EQUIV) THEN
  ASM_REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP] THEN
  ANTS_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_BCHART_MIRROR = prove
 (`!c:ns69ctx n x:real^3. ns69_fixed c /\ &0 < x$3
     ==> ns_bchart c n (vector[--(x$1); x$2; x$3]) =
         vector[--(ns_bchart c n x$1); --(ns_bchart c n x$2); ns_bchart c n x$3]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bchart] THEN
  SUBGOAL_THEN `ns_unchart (ns69_h c) n (vector[--((x:real^3)$1); x$2; x$3]) =
                vector[--(ns_unchart (ns69_h c) n x$1); ns_unchart (ns69_h c) n x$2;
                       ns_unchart (ns69_h c) n x$3]`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_unchart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns_unchart (ns69_h c) n x`] NS_PF_PHASE_BCYL_MIRROR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ns_unchart; VECTOR_3] THEN
    MP_TAC(SPEC `n:num` NS_PF_PHASE_BQ) THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < a ==> &1 - a < &1`) THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_BFG_MIRROR = prove
 (`!c:ns69ctx n x:real^3. ns69_fixed c /\ &0 < x$3
     ==> ns_bF c n (vector[--(x$1); x$2; x$3]) = ns_bF c n x /\
         ns_bG c n (vector[--(x$1); x$2; x$3]) = ns_bG c n x /\
         ns_bb c n (vector[--(x$1); x$2; x$3]) = --(ns_bb c n x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_bF; ns_bG; ns_bb; NS_PF_PHASE_BCHART_MIRROR; VECTOR_3] THEN
  REWRITE_TAC[real_div; REAL_INV_NEG; REAL_NEG_MUL2]);;

let NS_PF_PHASE_LQ_MIRROR = prove
 (`!y:real^3. ns_pf_phase_lq (--(&1)) y = vector[--(y$1); y$2; y$3]`,
  REWRITE_TAC[ns_pf_phase_lq; REAL_MUL_LNEG; REAL_MUL_LID]);;

let NS_PF_PHASE_OPEN_HALF13 = prove
 (`open {x:real^3 | &0 < x$1 /\ &0 < x$3} /\ open {x:real^3 | x$1 < &0 /\ &0 < x$3}`,
  CONJ_TAC THENL
   [SUBGOAL_THEN `{x:real^3 | &0 < x$1 /\ &0 < x$3} = {x | x$1 > &0} INTER {x | x$3 > &0}`
    SUBST1_TAC;
    SUBGOAL_THEN `{x:real^3 | x$1 < &0 /\ &0 < x$3} = {x | x$1 < &0} INTER {x | x$3 > &0}`
    SUBST1_TAC] THEN
  TRY(REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN NO_TAC) THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]);;

(* d/dR of an even function at R < 0 is minus d/dR at the mirror point.     *)
let NS_PF_PHASE_D1_MIRROR = prove
 (`!(f:real^3->real) s t y.
     open s /\ smooth_map_on s (lift o f) /\ open t /\
     (!z. z IN t ==> ns_pf_phase_lq (--(&1)) z IN s /\ f(ns_pf_phase_lq (--(&1)) z) = f z) /\
     y IN t
     ==> ns_d1 1 f y = --(ns_d1 1 f (ns_pf_phase_lq (--(&1)) y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_d1] THEN
  SUBGOAL_THEN `partial_derivative 1 (lift o f) (y:real^3) =
                partial_derivative 1 ((lift o f) o ns_pf_phase_lq (--(&1))) y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `t:real^3->bool` THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`--(&1)`; `lift o (f:real^3->real)`; `s:real^3->bool`; `[1]`]
         NS_PF_PHASE_SCALE_PARTIALS) THEN
  ASM_REWRITE_TAC[ALL; ARITH] THEN DISCH_THEN(MP_TAC o SPEC `y:real^3`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_qcount [1] = 1` SUBST1_TAC THENL
   [SIMP_TAC[ns_qcount; FILTER; LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[iterated_partial; REAL_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DROP_CMUL] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_SHEAR_MIRROR = prove
 (`!c:ns69ctx n x:real^3. ns69_fixed c /\ x$1 < &0 /\ &0 < x$3
     ==> ns_bF c n x = ns_bF c n (ns_pf_phase_lq (--(&1)) x) /\
         (ns_shear c n x)$1 = (ns_shear c n (ns_pf_phase_lq (--(&1)) x))$1 /\
         (ns_shear c n x)$2 = --((ns_shear c n (ns_pf_phase_lq (--(&1)) x))$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_d1 1 (ns_bF c n) x = --(ns_d1 1 (ns_bF c n) (ns_pf_phase_lq (--(&1)) x)) /\
                ns_d1 1 (ns_bG c n) x = --(ns_d1 1 (ns_bG c n) (ns_pf_phase_lq (--(&1)) x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_PHASE_D1_MIRROR THENL
     [EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}`;
      EXISTS_TAC `{x:real^3 | &0 < x$3}`] THEN
    EXISTS_TAC `{x:real^3 | x$1 < &0 /\ &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_OPEN_HALF13; NS_PF_PHASE_OPEN_TPOS; NS_PF_PHASE_BF_SMOOTH;
                 NS_PF_PHASE_BG_SMOOTH] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:real^3` THEN STRIP_TAC THEN REWRITE_TAC[NS_PF_PHASE_LQ_MIRROR] THEN
    ASM_SIMP_TAC[NS_PF_PHASE_BFG_MIRROR; VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_shear; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NS_PF_PHASE_LQ_MIRROR] THEN
  ASM_SIMP_TAC[NS_PF_PHASE_BFG_MIRROR; VECTOR_3] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_ACTIVE_MIRROR = prove
 (`!c:ns69ctx x:real^3. x IN ns_active c ==> ns_pf_phase_lq (--(&1)) x IN ns_active c`,
  REWRITE_TAC[ns_active; IN_ELIM_THM; ns_Xc; ns_qs; NS_PF_PHASE_LQ_MIRROR; VECTOR_3] THEN
  REWRITE_TAC[REAL_RING `(--x:real) pow 2 = x pow 2`]);;

(* The bounds at the representative for every active point (R > 0 or R < 0). *)
let NS_PF_PHASE_REP_BOUNDS_ALL = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?m M N. &0 < m /\ m <= M /\
           !n x. N <= n /\ x IN ns_active c
                 ==> m <= ns_bF c n x /\ ns_bF c n x <= M /\
                     abs((ns_shear c n x)$1) <= M /\ abs((ns_shear c n x)$2) <= M /\
                     m <= --(ns_bF c n x * (ns_shear c n x)$1) /\
                     m <= (ns_shear c n x)$1 pow 2 + (ns_shear c n x)$2 pow 2 +
                          &2 * ns_bF c n x * (ns_shear c n x)$1 /\
                     m <= (ns_shear c n x)$1 pow 2 + (ns_shear c n x)$2 pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_REP_BOUNDS) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:real^3`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0 < (x:real^3)$1` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:real^3`]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:real^3)$1 < &0 /\ &0 < x$3` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_PHASE_ACTIVE_RNEG) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_PHASE_ACTIVE_FACTS) THEN
    MP_TAC(SPEC `ns69_Xa c` SQRT_POS_LT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `ns_pf_phase_lq (--(&1)) x`]) THEN
  ASM_SIMP_TAC[NS_PF_PHASE_ACTIVE_MIRROR] THEN
  ANTS_TAC THENL [REWRITE_TAC[NS_PF_PHASE_LQ_MIRROR; VECTOR_3] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `x:real^3`] NS_PF_PHASE_SHEAR_MIRROR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[REAL_ABS_NEG] THEN
  REWRITE_TAC[REAL_RING `(--x:real) pow 2 = x pow 2`] THEN ASM_REWRITE_TAC[]);;

(* The label constants of Lemma 7.1 for every label (representatives with  *)
(* R < 0 included, through the mirror symmetry).                           *)
let NS_PF_PHASE_LABEL_LAM_ALL = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?L1 L2 N. &0 < L1 /\ L1 <= L2 /\
           !(g:ns69geo) lab.
             N <= ns_lband lab /\ ns69g_x0 g lab IN ns_active c
             ==> &0 < norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) /\
                 L1 <= norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) /\
                 norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) <= L2 /\
                 L1 <= ns_lF0 c g lab /\ ns_lF0 c g lab <= L2 /\
                 abs((ns_shear c (ns_lband lab) (ns69g_x0 g lab))$1) <= L2 /\
                 abs((ns_shear c (ns_lband lab) (ns69g_x0 g lab))$2) <= L2 /\
                 ~(ns_lF0 c g lab * ns_lN c g lab$1 = &0) /\
                 L1 <= ns_llam0 c g lab /\ ns_llam0 c g lab <= L2 /\
                 L1 <= abs(ns_lc0 c g lab) /\ abs(ns_lc0 c g lab) <= L2 /\
                 ns_llam0 c g lab pow 2 =
                 --(&2 * ns_lF0 c g lab * ns_lN c g lab$1) *
                 (&2 * ns_lF0 c g lab * ns_lN c g lab$1 +
                  norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m0:real` (X_CHOOSE_THEN `M0:real` (X_CHOOSE_THEN `N:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "R"))))) o
    MATCH_MP NS_PF_PHASE_REP_BOUNDS_ALL) THEN
  ABBREV_TAC `m = min m0 (&1)` THEN ABBREV_TAC `M = max M0 (&1)` THEN
  SUBGOAL_THEN `&0 < m /\ m <= &1 /\ m <= m0 /\ &1 <= M /\ M0 <= M` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "M"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `L1 = sqrt(m pow 2 / (&2 * M pow 2))` THEN
  ABBREV_TAC `L2 = sqrt((&4 * M pow 4) / m)` THEN
  SUBGOAL_THEN `&0 < M pow 2 /\ &1 <= M pow 2 /\ M pow 2 <= M pow 4` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < L1 /\ L1 <= m /\ M <= L2` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L1"; "L2"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN MATCH_MP_TAC REAL_LT_DIV THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT; ALL_TAC] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LSQRT THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < x ==> &0 < &2 * x`] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      SUBGOAL_THEN `M pow 2 * m <= M pow 2 * &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`L1:real`; `L2:real`; `N:num`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:ns69geo`; `lab:num#(int#int#int)#bool`] THEN STRIP_TAC THEN
  REMOVE_THEN "R" (MP_TAC o SPECL [`ns_lband lab`; `ns69g_x0 g lab`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_llam0; ns_lc0; NS_PF_PHASE_LN_COMPONENTS; ns_lF0] THEN
  ABBREV_TAC `F0 = ns_bF c (ns_lband lab) (ns69g_x0 g lab)` THEN
  ABBREV_TAC `g1 = (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$1` THEN
  ABBREV_TAC `g2 = (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$2` THEN
  MP_TAC(SPECL [`m:real`; `M:real`; `F0:real`; `g1:real`; `g2:real`;
                `sqrt(g1 pow 2 + g2 pow 2)`;
                `sqrt(--(&2 * F0 * (g1 / sqrt(g1 pow 2 + g2 pow 2))) *
                      (&2 * F0 * (g1 / sqrt(g1 pow 2 + g2 pow 2)) + sqrt(g1 pow 2 + g2 pow 2)))`]
         NS_PF_PHASE_LAM_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPLICATE_TAC 2 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_LABEL_BS_ALL = prove
 (`!c:ns69ctx us. ns69_fixed c /\ &0 < us
     ==> ?B1 B2 N. &0 < B1 /\ B1 <= B2 /\
           !(g:ns69geo) lab.
             N <= ns_lband lab /\ ns69g_x0 g lab IN ns_active c
             ==> B1 <= ns_lBs c g us lab /\ ns_lBs c g us lab <= B2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `L1:real` (X_CHOOSE_THEN `L2:real` (X_CHOOSE_THEN `N:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "L"))))) o
    MATCH_MP NS_PF_PHASE_LABEL_LAM_ALL) THEN
  ABBREV_TAC `E = (&1 + us pow 2) rpow (&3 / &2)` THEN
  SUBGOAL_THEN `&1 <= E` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC RPOW_LE_1 THEN
    MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`sqrt(L1 / (&4 * E))`; `sqrt L2`; `N:num`] THEN
  SUBGOAL_THEN `&0 < L1 / (&4 * E) /\ L1 / (&4 * E) <= L2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= E ==> &0 < &4 * E`] THEN
      SUBGOAL_THEN `L2 * &1 <= L2 * (&4 * E)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:ns69geo`; `lab:num#(int#int#int)#bool`] THEN STRIP_TAC THEN
  REMOVE_THEN "L" (MP_TAC o SPECL [`g:ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PHASE_EPS_K2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_lBs] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `D = ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2` THEN
  SUBGOAL_THEN `ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 * E = D * E`
  SUBST1_TAC THENL [EXPAND_TAC "D" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= D * E /\ D * E <= &4 * E` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1` THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC SQRT_MONO_LE THENL
   [MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `L2 * &1` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]]);;

(* Arithmetic core of the uniform label-constant bounds.                     *)
let NS_PF_PHASE_CONST_ARITH = prove
 (`!lp lpz lx0 lBs x1 p1 p2 K1 K2 e ik Xr P B2 us.
     abs(lp - x1 * p1) <= ik /\ ik <= &1 /\
     abs(p1 - lBs * K1) <= abs lBs * e /\ abs(p2 - lBs * K2) <= abs lBs * e /\
     abs K1 <= &1 /\ abs K2 <= &1 /\ abs lBs <= B2 /\ &0 <= e /\ B2 + B2 * e <= P /\
     abs x1 <= Xr /\ lpz = p2 /\ abs lx0 <= B2 * us / &2
     ==> abs lp + abs lpz + abs lx0 + abs lBs <= Xr * P + &1 + P + B2 * us / &2 + B2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(lBs * K1) <= B2 /\ abs(lBs * K2) <= B2 /\ abs lBs * e <= B2 * e`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs p1 <= P /\ abs p2 <= P` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(x1 * p1) <= Xr * P` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* Uniform bounds of the label constants p, pz, x0 and B_s over all labels  *)
(* (used by ns_pf_stagebounds_wave.ml).                                      *)
let NS_PF_PHASE_LABEL_CONST_BOUNDS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ns_eventually_g g
           (\g'. ?C. !lab. lab IN ns_labels c g'
                    ==> abs(ns_lp c g' us lab) + abs(ns_lpz c g' us lab) +
                        abs(ns_lx0 c g' us lab) + abs(ns_lBs c g' us lab) <= C)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `L1:real` (X_CHOOSE_THEN `L2:real` (X_CHOOSE_THEN `NL:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "L"))))) o
    MATCH_MP NS_PF_PHASE_LABEL_LAM_ALL) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`] NS_PF_PHASE_LABEL_BS_ALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` (X_CHOOSE_THEN `B2:real` (X_CHOOSE_THEN `NB:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "B")))))) THEN
  ABBREV_TAC `P = B2 + B2 * us / (&2 * ns69g_r0 g * L1)` THEN
  REWRITE_TAC[ns_eventually_g] THEN EXISTS_TAC `NL + NB + ns69g_n0 g` THEN
  X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  EXISTS_TAC `(&2 * sqrt(ns69_Xb c)) * P + &1 + P + B2 * us / &2 + B2` THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n1:num`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_LABELS_WITH_N0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lab IN ns_labels c g` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns69g_x0 g lab IN ns_active c` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o
               CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[IN_INTER];
    ALL_TAC] THEN
  ABBREV_TAC `g' = ns69g_with_n0 g n1` THEN
  SUBGOAL_THEN `ns69g_x0 g' = ns69g_x0 g /\ ns69g_r0 g' = ns69g_r0 g` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN REWRITE_TAC[NS_PF_PHASE_WITH_N0]; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= ns_lband lab /\ NL <= ns_lband lab /\ NB <= ns_lband lab`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "L" (MP_TAC o SPECL [`g':ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "B" (MP_TAC o SPECL [`g':ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g':ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_LS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bS (ns_lband lab)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `nn = norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab))` THEN
  SUBGOAL_THEN `&2 * ns69g_r0 g <= ns_Ls c g' lab` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&2 * ns69g_r0 g * ns_bS (ns_lband lab)` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * ns69g_r0 g * L1 <= ns_Ls c g' lab * nn /\ &0 < ns_Ls c g' lab`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g':ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_PTIL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g':ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_LP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PHASE_KFREQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `inv(ns_kfreq (ns69_h c) (ns_lband lab)) <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_lBs c g' us lab) <= B2` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= us / (ns_Ls c g' lab * nn)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `B2 + B2 * us / (ns_Ls c g' lab * nn) <= P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC(REAL_ARITH `a <= b ==> B + a <= B + b`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((ns69g_x0 g lab)$1) <= &2 * sqrt(ns69_Xb c)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `ns69g_x0 g lab`] NS_PF_PHASE_ACTIVE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= sqrt(ns69_Xb c) /\ sqrt(ns69_Xb c) pow 2 = ns69_Xb c`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LE; MATCH_MP_TAC SQRT_POW_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs(&2 * sqrt(ns69_Xb c))` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_SQUARE_ABS; REAL_POW_MUL] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_lx0 c g' us lab) <= B2 * us / &2` ASSUME_TAC THENL
   [REWRITE_TAC[ns_lx0; REAL_ABS_MUL; NS_PF_PHASE_LSIGN; REAL_MUL_LID] THEN
    SUBGOAL_THEN `abs(us / &2) = us / &2` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PHASE_CONST_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`(ns69g_x0 g lab)$1`; `ns_lptil c g' us lab$1`; `ns_lptil c g' us lab$2`;
    `ns_lK c g' lab$1`; `ns_lK c g' lab$2`; `us / (ns_Ls c g' lab * nn)`;
    `inv(ns_kfreq (ns69_h c) (ns_lband lab))`] THEN
  ASM_REWRITE_TAC[ns_lpz]);;

print_string "NS_PF_PHASE_F19_LOADED\n";;

