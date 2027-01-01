(* ========================================================================= *)
(* File ns_pf_rot_equiv.ml: rotations about the axis, the chain rule, and    *)
(* the equivariance of the base velocity (NS_PF_MR_UB_EQUIV).  The same code *)
(* as fragment f0 of ns_pf_meanc_rows.ml (theorem names kept, so loading     *)
(* both files only rebinds equal theorems), so that units on top of the base *)
(* can use these results without the cycle-core chain.  The rotation lemmas  *)
(* are copies of the NS_P55_ROT_* lemmas of the unit ns_p55_asm.             *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_stagebounds_l97.ml";;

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

print_string "NS_PF_ROT_EQUIV_LOADED\n";;
