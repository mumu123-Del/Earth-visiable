(* ========================================================================= *)
(* File ns_pf_cov_jets.ml: the jet layer of unit ns_pf_cov, fragments        *)
(* f11-f16 of that unit:                                                     *)
(*   f11: NS_PF_COV_JET_COMPOSE_AT (pointwise Faa di Bruno bound);           *)
(*   f12: the q-scale class (copy of the q-scale class of ns_pf_phase_l71,  *)
(*        renamed NS_PF_COV_PH_ ...);                                        *)
(*   f13: NS_PF_COV_XSH_ lemmas, T0PROF_JETS, T0STAR_XJETS, T0STAR_PJETS,     *)
(*        FST_JETS;                                                          *)
(*   f14: NS_PF_COV_T0STAR_LOWER, T0STAR_WB, T0NORM_WB;                       *)
(*   f15: the free covariance matrices (NS_PF_COV_HFREE_OK), T0_SHELL_FACTS; *)
(*   f16: NS_PF_COV_FE, SHELL_FLAT, SHELL_FE (smooth zero extension of flat  *)
(*        maps across the shell edges).                                      *)
(* The file ns_pf_cov.ml starts with a needs of this file.                   *)
(* ========================================================================= *)

needs "src/ns_pf_cov_l77.ml";;

prioritize_real();;

type_invention_error := true;;


(* ========================================================================= *)
(* Fragment f11: a pointwise multivariate Faa di Bruno bound: jets of f o g *)
(* at a point from POINTWISE bounds A(x) of the jets of f at g(x) and a      *)
(* uniform bound B of the nonempty jets of g (adapted from the uniform       *)
(* NS_PF_PHASE_JET_COMPOSE of ns_pf_phase_l71.ml, by the same induction      *)
(* with the Leibniz estimate at a point of ns_pf_classes).                  *)
(* ========================================================================= *)

(* Copied from NS_PF_PHASE_PD_CHAIN_SUM (ns_pf_phase_l71.ml), renamed.       *)
let NS_PF_COV_PD_CHAIN_SUM = prove
 (`!i (g:real^M->real^K) (f:real^K->real^N) x.
     g differentiable at x /\ f differentiable at (g x)
     ==> partial_derivative i (f o g) x =
         vsum (1..dimindex(:K))
              (\k. drop(partial_derivative i (\y. lift(g y$k)) x) % partial_derivative k f (g x))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
  SUBGOAL_THEN `linear(frechet_derivative (f:real^K->real^N) (at (g(x:real^M))))` ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LINEAR_VSUM_MUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT; LIFT_DROP; partial_derivative]);;

let NS_PF_COV_FAA_ARITH = prove
 (`!m C0 D A B P. &1 <= C0 /\ &0 <= D /\ &0 <= A /\ &0 <= B /\ &0 <= P
                ==> D * &2 pow m * &1 * B * (C0 * A * P) <=
                    (C0 + D * &2 pow m * C0) * A * ((&1 + B) * P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= &2 pow m` ASSUME_TAC THENL [SIMP_TAC[REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= D * &2 pow m * C0 * A * P` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C0 * A * ((&1 + B) * P)` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `D * &2 pow m * &1 * B * (C0 * A * P) <= (D * &2 pow m * C0 * A * P) * (&1 + B)`
  MP_TAC THENL
   [SUBGOAL_THEN `D * &2 pow m * &1 * B * (C0 * A * P) = (D * &2 pow m * C0 * A * P) * B`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `&0 <= C0 * A * ((&1 + B) * P)` THEN REAL_ARITH_TAC);;

let NS_PF_COV_JET_COMPOSE_AT = prove
 (`!m. ?C. &1 <= C /\
     !(s:real^M->bool) (t:real^K->bool) (g:real^M->real^K) (f:real^K->real^N) (A:real^M->real) B.
       open s /\ open t /\ (!x. x IN s ==> g x IN t) /\ smooth_map_on s g /\ smooth_map_on t f /\
       (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:K)) l /\ LENGTH l <= m /\ x IN s
              ==> norm(iterated_partial l f (g x)) <= A x) /\
       (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= m /\ x IN s
              ==> norm(iterated_partial l g x) <= B) /\
       &0 <= B
       ==> !l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m /\ x IN s
                 ==> norm(iterated_partial l (f o g) x) <= C * A x * (&1 + B) pow m`,
  INDUCT_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LE_REFL] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "fA") STRIP_ASSUME_TAC)))))) THEN
    REWRITE_TAC[LE; LENGTH_EQ_NIL] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[iterated_partial; o_THM; real_pow; REAL_MUL_LID; REAL_MUL_RID] THEN
    USE_THEN "fA" (MP_TAC o SPECL [`[]:num list`; `x:real^M`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL; LENGTH; LE_0]; REWRITE_TAC[iterated_partial]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
  EXISTS_TAC `C0 + &(dimindex(:K)) * &2 pow m * C0` THEN
  SUBGOAL_THEN `&0 <= &(dimindex(:K)) * &2 pow m * C0` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_POS] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:real^M->bool`; `t:real^K->bool`; `g:real^M->real^K`;
                       `f:real^K->real^N`; `A:real^M->real`; `B:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "fA") (CONJUNCTS_THEN2 (LABEL_TAC "gB") ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `&1 <= (&1 + B) pow (SUC m) /\ &0 <= (&1 + B) pow m /\
                (&1 + B) pow (SUC m) = (&1 + B) * (&1 + B) pow m`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_pow]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `norm((f:real^K->real^N) ((g:real^M->real^K) x)) <= (A:real^M->real) x` ASSUME_TAC THENL
   [USE_THEN "fA" (MP_TAC o SPECL [`[]:num list`; `x:real^M`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL; LENGTH; LE_0]; REWRITE_TAC[iterated_partial]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (A:real^M->real) x` ASSUME_TAC THENL
   [MP_TAC(ISPEC `(f:real^K->real^N) ((g:real^M->real^K) x)` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISJ_CASES_THEN MP_TAC (SPEC `l:num list` NS_JET_LIST_CASES_SNOC) THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[iterated_partial; o_THM] THEN
    TRANS_TAC REAL_LE_TRANS `(A:real^M->real) x` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(C0 + &(dimindex(:K)) * &2 pow m * C0) * (A:real^M->real) x * &1` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_RID] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l':num list` (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC)) THEN
  UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:M)) (APPEND l' [i])` THEN
  UNDISCH_TAC `LENGTH(APPEND (l':num list) [i]) <= SUC m` THEN
  REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(l':num list) <= m /\ 1 <= i /\ i <= dimindex(:M) /\
                ALL (\i. 1 <= i /\ i <= dimindex(:M)) l'` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_JET_ITERATED_PARTIAL_SNOC] THEN
  SUBGOAL_THEN
   `iterated_partial l' (partial_derivative i ((f:real^K->real^N) o (g:real^M->real^K))) x =
    iterated_partial l'
      (\x. vsum(1..dimindex(:K))
             (\k. drop(partial_derivative i (\y. lift(g y$k)) x) % partial_derivative k f (g x))) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_COV_PD_CHAIN_SUM THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THENL
     [EXISTS_TAC `s:real^M->bool`; EXISTS_TAC `t:real^K->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. smooth_map_on s (partial_derivative i (\y. lift((g:real^M->real^K) y$k))) /\
        smooth_map_on s (\y. partial_derivative k (f:real^K->real^N) (g y))`
  (LABEL_TAC "smk") THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT];
      REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
      EXISTS_TAC `t:real^K->bool` THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l':num list`; `s:real^M->bool`;
                 `\k (x:real^M). drop(partial_derivative i (\y. lift((g:real^M->real^K) y$k)) x) %
                                 partial_derivative k (f:real^K->real^N) (g x)`;
                 `1..dimindex(:K)`] NS_PF_CLASSES_ITERATED_PARTIAL_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..dimindex(:K)) (\k. &2 pow m * &1 * B * (C0 * (A:real^M->real) x * (&1 + B) pow m))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUM_CONST_NUMSEG; ARITH_RULE `(n + 1) - 1 = n`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_COV_FAA_ARITH THEN ASM_REWRITE_TAC[REAL_POS]] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `\(u:real^1) (v:real^N). drop u % v`; `&1`; `s:real^M->bool`; `x:real^M`]
         NS_PF_CLASSES_LEIBNIZ_AT) THEN
  ASM_REWRITE_TAC[BILINEAR_DROP_MUL; REAL_POS] THEN ANTS_TAC THENL
   [REWRITE_TAC[NORM_MUL; GSYM NORM_1; REAL_MUL_LID; REAL_LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`partial_derivative i (\y. lift((g:real^M->real^K) y$k))`;
    `\y. partial_derivative k (f:real^K->real^N) ((g:real^M->real^K) y)`;
    `B:real`; `C0 * (A:real^M->real) x * (&1 + B) pow m`]) THEN
  ANTS_TAC THENL
   [USE_THEN "smk" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN
      MP_TAC(ISPECL [`APPEND (l'':num list) [i]`; `s:real^M->bool`; `g:real^M->real^K`; `k:num`;
                     `x:real^M`] NS_PF_COV_ITERATED_PARTIAL_COMPONENT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
      TRANS_TAC REAL_LE_TRANS `norm(iterated_partial (APPEND (l'':num list) [i]) (g:real^M->real^K) x)` THEN
      CONJ_TAC THENL [REWRITE_TAC[COMPONENT_LE_NORM]; ALL_TAC] THEN
      USE_THEN "gB" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH; APPEND_EQ_NIL; NOT_CONS_NIL] THEN
      ASM_ARITH_TAC;
      X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN
      USE_THEN "ih" (MP_TAC o SPECL [`s:real^M->bool`; `t:real^K->bool`; `g:real^M->real^K`;
                                     `partial_derivative k (f:real^K->real^N)`; `A:real^M->real`;
                                     `B:real`]) THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN ANTS_TAC THENL
       [CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`l3:num list`; `y:real^M`] THEN STRIP_TAC THENL
         [REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN USE_THEN "fA" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC;
          USE_THEN "gB" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
        DISCH_THEN(MP_TAC o SPECL [`l'':num list`; `x:real^M`]) THEN
        ASM_REWRITE_TAC[o_DEF]]];
    DISCH_THEN(MP_TAC o SPEC `l':num list`) THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment f12: the q-scale class of chart functions.  Copied from the      *)
(* q-scale class of ns_pf_phase_l71.ml, with NS_PF_PHASE_ -> NS_PF_COV_PH_   *)
(* and ns_pf_phase_gam/U/qd -> ns_pf_cov_gam/U/qd.                           *)
(* ========================================================================= *)

let NS_PF_COV_SMOOTH_ASM_TAC = W(fun (asl,w) -> NS_PF_COV_SMOOTH_TAC (map snd asl));;

(* Implicit derivatives of the scale q(z, tau): with w = (z, tau), tau > 0,   *)
(*   (1 - 2h z^2 q^(2h-1)) dq/dz = 2 z q^(2h),  (1 - 2h z^2 q^(2h-1)) dq/dtau = 1. *)
let NS_PF_COV_PH_Q_DERIV = prove
 (`!h (w:real^2).
     &0 < h /\ h < &1 / &2 /\ &0 < w$2
     ==> (&1 - &2 * h * w$1 pow 2 * ns_q h (w$1) (w$2) rpow (&2 * h - &1)) *
         drop(frechet_derivative (\w:real^2. lift(ns_q h (w$1) (w$2))) (at w) (basis 1)) =
         &2 * w$1 * ns_q h (w$1) (w$2) rpow (&2 * h) /\
         (&1 - &2 * h * w$1 pow 2 * ns_q h (w$1) (w$2) rpow (&2 * h - &1)) *
         drop(frechet_derivative (\w:real^2. lift(ns_q h (w$1) (w$2))) (at w) (basis 2)) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Q = \w:real^2. lift(ns_q h (w$1) (w$2))` THEN
  SUBGOAL_THEN `(Q:real^2->real^1) differentiable at w` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
    EXPAND_TAC "Q" THEN ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `Q' = frechet_derivative (Q:real^2->real^1) (at w)` THEN
  SUBGOAL_THEN `((Q:real^2->real^1) has_derivative Q') (at w) /\ linear(Q':real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q'" THEN ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS; LINEAR_FRECHET_DERIVATIVE];
    ALL_TAC] THEN
  ABBREV_TAC `psi = \v:real^2. vector[v$1; drop((Q:real^2->real^1) v)]:real^2` THEN
  SUBGOAL_THEN `(psi has_derivative (\k:real^2. vector[k$1; drop((Q':real^2->real^1) k)]:real^2)) (at w)`
  ASSUME_TAC THENL
   [EXPAND_TAC "psi" THEN ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2; LIFT_DROP; ETA_AX] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_LIFT_COMPONENT];
    ALL_TAC] THEN
  ABBREV_TAC `q = ns_q h ((w:real^2)$1) ((w:real^2)$2)` THEN
  SUBGOAL_THEN `&0 < q /\ q - (w:real^2)$1 pow 2 * q rpow (&2 * h) = w$2 /\
                (w:real^2)$1 pow 2 * q rpow (&2 * h - &1) < &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[NS_Q_ROOT; NS_Q_LOWER]; ALL_TAC] THEN
  SUBGOAL_THEN `(psi:real^2->real^2) w = vector[(w:real^2)$1; q]` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["psi"; "Q"; "q"] THEN REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `(psi:real^2->real^2) w`] NS_QSCALE_PHI_DERIV) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((ns_qscale_phi h o psi) has_derivative
     ((\k:real^2. k - ((&2 * (w:real^2)$1 * q rpow (&2 * h)) * k$1 +
                        ((w:real^2)$1 pow 2 * (&2 * h) * q rpow (&2 * h - &1)) * k$2) % basis 2) o
      (\k:real^2. vector[k$1; drop((Q':real^2->real^1) k)]:real^2))) (at w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `((ns_qscale_phi h o psi) has_derivative (\k:real^2. k)) (at w)` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC `\v:real^2. v` THEN EXISTS_TAC `{v:real^2 | &0 < v$2}` THEN
    ASM_REWRITE_TAC[NS_QSCALE_OPEN_S; IN_ELIM_THM; HAS_DERIVATIVE_ID] THEN
    X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["psi"; "Q"] THEN
    REWRITE_TAC[o_THM; ns_qscale_phi; LIFT_DROP] THEN
    MP_TAC(SPECL [`h:real`; `(v:real^2)$1`; `(v:real^2)$2`] NS_Q_ROOT) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT;
             VECTOR_2; BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_qscale_phi h o (psi:real^2->real^2)`;
                 `(\k:real^2. k - ((&2 * (w:real^2)$1 * q rpow (&2 * h)) * k$1 +
                        ((w:real^2)$1 pow 2 * (&2 * h) * q rpow (&2 * h - &1)) * k$2) % basis 2) o
                  (\k:real^2. vector[k$1; drop((Q':real^2->real^1) k)]:real^2)`;
                 `\k:real^2. k`; `w:real^2`] FRECHET_DERIVATIVE_UNIQUE_AT) THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; o_THM] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `\v:real^2. v$2` o SPEC `basis 1:real^2`);
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\v:real^2. v$2` o SPEC `basis 2:real^2`)] THEN
  SIMP_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_2; BASIS_COMPONENT;
           DIMINDEX_2; ARITH] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The q-scale class: functions x |-> Phi(x, qs(x)) with Phi smooth on the  *)
(* open set U_h = {(x, q) | 0 < q, 0 < (1 - 2h) q + 2h x3} of R^4 are closed *)
(* under chart partial derivatives (implicit differentiation of q), so their *)
(* jets are bounded on any set where (x, qs x) stays in a compact subset.   *)
(* ------------------------------------------------------------------------- *)

let ns_pf_cov_gam = new_definition
 `ns_pf_cov_gam h (x:real^3) = pastecart x (lift(ns_qs h x)):real^(3,1)finite_sum`;;

let ns_pf_cov_U = new_definition
 `ns_pf_cov_U h =
    {w:real^(3,1)finite_sum | &0 < drop(sndcart w) /\
                              &0 < (&1 - &2 * h) * drop(sndcart w) + &2 * h * (fstcart w)$3}`;;

(* d qs / d x_i as a function of (x, q).                                      *)
let ns_pf_cov_qd = new_definition
 `ns_pf_cov_qd h i (w:real^(3,1)finite_sum) =
    lift(if i = 2
         then &2 * (fstcart w)$2 * drop(sndcart w) rpow (&2 * h) * drop(sndcart w) /
              ((&1 - &2 * h) * drop(sndcart w) + &2 * h * (fstcart w)$3)
         else if i = 3
         then drop(sndcart w) / ((&1 - &2 * h) * drop(sndcart w) + &2 * h * (fstcart w)$3)
         else &0)`;;

let NS_PF_COV_PH_LINEAR_LIFT_TAC =
  REWRITE_TAC[linear] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP; SNDCART_ADD; SNDCART_CMUL;
              FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC;;

let NS_PF_COV_PH_OPEN_U = prove
 (`!h. open(ns_pf_cov_U h)`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_cov_U] THEN
  SUBGOAL_THEN
   `{w:real^(3,1)finite_sum | &0 < drop(sndcart w) /\
                              &0 < (&1 - &2 * h) * drop(sndcart w) + &2 * h * (fstcart w)$3} =
    {w | (\w. lift(drop(sndcart w))) w IN {y:real^1 | y$1 > &0}} INTER
    {w | (\w. lift((&1 - &2 * h) * drop(sndcart w) + &2 * h * (fstcart w)$3)) w IN
         {y:real^1 | y$1 > &0}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN GEN_TAC THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN NS_PF_COV_PH_LINEAR_LIFT_TAC);;

let NS_PF_COV_PH_GAM_IN_U = prove
 (`!h x:real^3. &0 < h /\ h < &1 / &2 /\ &0 < x$3 ==> ns_pf_cov_gam h x IN ns_pf_cov_U h`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_pf_cov_gam; ns_pf_cov_U; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART;
              LIFT_DROP] THEN
  MP_TAC(SPECL [`h:real`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[ns_qs] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LT_ADD THEN CONJ_TAC THEN
  REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC);;

let NS_PF_COV_PH_U_LEAVES = prove
 (`!h. (!k. smooth_map_on (ns_pf_cov_U h) (\w:real^(3,1)finite_sum. lift((fstcart w)$k))) /\
       smooth_map_on (ns_pf_cov_U h) (\w:real^(3,1)finite_sum. lift(drop(sndcart w))) /\
       (!w. w IN ns_pf_cov_U h ==> &0 < drop(sndcart w)) /\
       (!w. w IN ns_pf_cov_U h
            ==> ~((&1 - &2 * h) * drop(sndcart w) + &2 * h * (fstcart w)$3 = &0))`,
  GEN_TAC THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_COV_SMOOTH_LINEAR THEN
    REWRITE_TAC[NS_PF_COV_PH_OPEN_U] THEN NS_PF_COV_PH_LINEAR_LIFT_TAC;
    MATCH_MP_TAC NS_PF_COV_SMOOTH_LINEAR THEN
    REWRITE_TAC[NS_PF_COV_PH_OPEN_U] THEN NS_PF_COV_PH_LINEAR_LIFT_TAC;
    SIMP_TAC[ns_pf_cov_U; IN_ELIM_THM];
    SIMP_TAC[ns_pf_cov_U; IN_ELIM_THM; REAL_LT_IMP_NZ]]);;

let NS_PF_COV_PH_QD_SMOOTH = prove
 (`!h i. smooth_map_on (ns_pf_cov_U h) (ns_pf_cov_qd h i)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_pf_cov_qd h i = (\w. ns_pf_cov_qd h i w)` SUBST1_TAC THENL
   [REWRITE_TAC[ETA_AX]; REWRITE_TAC[ns_pf_cov_qd]] THEN
  MP_TAC(SPEC `h:real` NS_PF_COV_PH_U_LEAVES) THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_PF_COV_PH_OPEN_U) THEN DISCH_TAC THEN
  ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THENL
   [NS_PF_COV_SMOOTH_ASM_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `i = 3` THEN ASM_REWRITE_TAC[NS_PF_COV_SM_CONST] THEN
  NS_PF_COV_SMOOTH_ASM_TAC);;

let NS_PF_COV_PH_QS_PD = prove
 (`!h (x:real^3) i.
     &0 < h /\ h < &1 / &2 /\ &0 < x$3 /\ 1 <= i /\ i <= 3
     ==> partial_derivative i (\x:real^3. lift(ns_qs h x)) x =
         ns_pf_cov_qd h i (ns_pf_cov_gam h x)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Q = \w:real^2. lift(ns_q h (w$1) (w$2))` THEN
  ABBREV_TAC `L = \x:real^3. vector[x$2; x$3]:real^2` THEN
  SUBGOAL_THEN `(\x:real^3. lift(ns_qs h x)) = (Q:real^2->real^1) o (L:real^3->real^2)`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Q"; "L"] THEN REWRITE_TAC[FUN_EQ_THM; o_THM; ns_qs; VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `linear(L:real^3->real^2)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                                    VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ((L:real^3->real^2) x)$2` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN ASM_REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
  SUBGOAL_THEN `(Q:real^2->real^1) differentiable at ((L:real^3->real^2) x)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
    EXPAND_TAC "Q" THEN ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; DIFFERENTIABLE_LINEAR; PARTIAL_DERIVATIVE_LINEAR] THEN
  MP_TAC(ISPECL [`h:real`; `(L:real^3->real^2) x`] NS_PF_COV_PH_Q_DERIV) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "Q" THEN
  SUBGOAL_THEN `((L:real^3->real^2) x)$1 = x$2 /\ ((L:real^3->real^2) x)$2 = x$3` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM ns_qs] THEN
  SUBGOAL_THEN `ns_qs h (x:real^3) = ns_q h (x$2) (x$3)` (fun th -> REWRITE_TAC[GSYM th]) THENL
   [REWRITE_TAC[ns_qs]; ALL_TAC] THEN
  ABBREV_TAC `q = ns_qs h (x:real^3)` THEN
  SUBGOAL_THEN `&0 < q /\ q - (x:real^3)$2 pow 2 * q rpow (&2 * h) = x$3` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[ns_qs] THEN ASM_SIMP_TAC[NS_Q_ROOT]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 - &2 * h * (x:real^3)$2 pow 2 * q rpow (&2 * h - &1) =
                ((&1 - &2 * h) * q + &2 * h * x$3) / q`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1] THEN
    UNDISCH_TAC `q - (x:real^3)$2 pow 2 * q rpow (&2 * h) = x$3` THEN
    UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&1 - &2 * h) * q + &2 * h * (x:real^3)$3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_ADD THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_cov_qd; ns_pf_cov_gam; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THENL
   [SUBGOAL_THEN `(L:real^3->real^2) (basis 1) = vec 0` SUBST1_TAC THENL
     [EXPAND_TAC "L" THEN SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VEC_COMPONENT;
                                   BASIS_COMPONENT; DIMINDEX_3; ARITH];
      REWRITE_TAC[LIFT_NUM] THEN
      MP_TAC(ISPEC `frechet_derivative (Q:real^2->real^1) (at ((L:real^3->real^2) x))` LINEAR_0) THEN
      ANTS_TAC THENL [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    SUBGOAL_THEN `(L:real^3->real^2) (basis 2) = basis 1` SUBST1_TAC THENL
     [EXPAND_TAC "L" THEN SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                                   BASIS_COMPONENT; DIMINDEX_3; ARITH];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM DROP_EQ] THEN REWRITE_TAC[LIFT_DROP] THEN
    UNDISCH_TAC `((&1 - &2 * h) * q + &2 * h * (x:real^3)$3) / q *
                 drop(frechet_derivative (Q:real^2->real^1) (at ((L:real^3->real^2) x))
                      (basis 1)) = &2 * x$2 * q rpow (&2 * h)` THEN
    UNDISCH_TAC `&0 < q` THEN UNDISCH_TAC `&0 < (&1 - &2 * h) * q + &2 * h * (x:real^3)$3` THEN
    CONV_TAC REAL_FIELD;
    SUBGOAL_THEN `(L:real^3->real^2) (basis 3) = basis 2` SUBST1_TAC THENL
     [EXPAND_TAC "L" THEN SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                                   BASIS_COMPONENT; DIMINDEX_3; ARITH];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM DROP_EQ] THEN REWRITE_TAC[LIFT_DROP] THEN
    UNDISCH_TAC `((&1 - &2 * h) * q + &2 * h * (x:real^3)$3) / q *
                 drop(frechet_derivative (Q:real^2->real^1) (at ((L:real^3->real^2) x))
                      (basis 2)) = &1` THEN
    UNDISCH_TAC `&0 < q` THEN UNDISCH_TAC `&0 < (&1 - &2 * h) * q + &2 * h * (x:real^3)$3` THEN
    CONV_TAC REAL_FIELD]);;

let NS_PF_COV_PH_QS_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on {x:real^3 | &0 < x$3} (\x. lift(ns_qs h x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^3. lift(ns_qs h x)) =
    (\w:real^2. lift(ns_q h (w$1) (w$2))) o (\x:real^3. vector[x$2; x$3]:real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_qs; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
  ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`&0`; `3`] (INST_TYPE [`:3`,`:N`] OPEN_HALFSPACE_COMPONENT_GT)) THEN
    REWRITE_TAC[real_gt];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2];
    MATCH_MP_TAC NS_PF_COV_SMOOTH_LINEAR THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`&0`; `3`] (INST_TYPE [`:3`,`:N`] OPEN_HALFSPACE_COMPONENT_GT)) THEN
      REWRITE_TAC[real_gt];
      REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT]]]);;

let NS_PF_COV_PH_OPEN_TPOS = prove
 (`open {x:real^3 | &0 < x$3}`,
  MP_TAC(ISPECL [`&0`; `3`] (INST_TYPE [`:3`,`:N`] OPEN_HALFSPACE_COMPONENT_GT)) THEN
  REWRITE_TAC[real_gt]);;

let NS_PF_COV_PH_GAM_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> smooth_map_on {x:real^3 | &0 < x$3} (ns_pf_cov_gam h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_cov_gam h = (\x:real^3. pastecart x (lift(ns_qs h x)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_cov_gam]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
  ASM_SIMP_TAC[NS_PF_COV_PH_QS_SMOOTH; NS_PF_COV_PH_OPEN_TPOS; SMOOTH_MAP_ON_ID]);;

let NS_PF_COV_PH_GAM_PD = prove
 (`!h (x:real^3) i.
     &0 < h /\ h < &1 / &2 /\ &0 < x$3 /\ 1 <= i /\ i <= 3
     ==> partial_derivative i (ns_pf_cov_gam h) x =
         pastecart (basis i) (ns_pf_cov_qd h i (ns_pf_cov_gam h x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^3. lift(ns_qs h x)) differentiable at x` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_COV_PH_QS_SMOOTH; NS_PF_COV_PH_OPEN_TPOS; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ns_pf_cov_gam h has_derivative
     (\k. pastecart k (frechet_derivative (\x:real^3. lift(ns_qs h x)) (at x) k))) (at x)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_pf_cov_gam h = (\x:real^3. pastecart x (lift(ns_qs h x)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_pf_cov_gam]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN REWRITE_TAC[HAS_DERIVATIVE_ID] THEN
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[partial_derivative] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM partial_derivative] THEN
  ASM_SIMP_TAC[NS_PF_COV_PH_QS_PD]);;

let NS_PF_COV_PH_PASTECART_DECOMP = prove
 (`!i (th:real^1). 1 <= i /\ i <= 3
     ==> pastecart (basis i:real^3) th =
         (basis i:real^(3,1)finite_sum) + drop th % (basis 4:real^(3,1)finite_sum)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1;
               VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT] THEN
  SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3 \/ k = 4` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ARITH; drop] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; DIMINDEX_1; ARITH] THEN REAL_ARITH_TAC);;

let NS_PF_COV_PH_OPEN_GAM_PREIMAGE = prove
 (`!h V. &0 < h /\ h < &1 / &2 /\ open V
         ==> open {x:real^3 | &0 < x$3 /\ ns_pf_cov_gam h x IN V}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x:real^3 | &0 < x$3 /\ ns_pf_cov_gam h x IN V} =
                {x | x IN {x:real^3 | &0 < x$3} /\ ns_pf_cov_gam h x IN V}`
  SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  ASM_REWRITE_TAC[NS_PF_COV_PH_OPEN_TPOS] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  ASM_SIMP_TAC[NS_PF_COV_PH_GAM_SMOOTH; NS_PF_COV_PH_OPEN_TPOS; ETA_AX]);;

let NS_PF_COV_PH_QCLASS_V = prove
 (`!h V l (Phi:real^(3,1)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ open V /\ V SUBSET ns_pf_cov_U h /\
     ALL (\i. 1 <= i /\ i <= 3) l /\ smooth_map_on V Phi
     ==> ?Phi'. smooth_map_on V Phi' /\
                !x. &0 < x$3 /\ ns_pf_cov_gam h x IN V
                    ==> iterated_partial l (Phi o ns_pf_cov_gam h) x = Phi'(ns_pf_cov_gam h x)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[iterated_partial; o_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Phi:real^(3,1)finite_sum->real^N`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Phi1:real^(3,1)finite_sum->real^N` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\w. partial_derivative h' (Phi1:real^(3,1)finite_sum->real^N) w +
                  drop(ns_pf_cov_qd h h' w) % partial_derivative 4 Phi1 w` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_pf_cov_U h` THEN
    ASM_REWRITE_TAC[NS_PF_COV_PH_QD_SMOOTH];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^3` THEN STRIP_TAC THEN REWRITE_TAC[iterated_partial] THEN
  SUBGOAL_THEN
   `partial_derivative h' (iterated_partial t ((Phi:real^(3,1)finite_sum->real^N) o ns_pf_cov_gam h)) x =
    partial_derivative h' (Phi1 o ns_pf_cov_gam h) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{x:real^3 | &0 < x$3 /\ ns_pf_cov_gam h x IN V}` THEN
    ASM_SIMP_TAC[NS_PF_COV_PH_OPEN_GAM_PREIMAGE; IN_ELIM_THM; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_cov_gam h differentiable at (x:real^3) /\
                (Phi1:real^(3,1)finite_sum->real^N) differentiable at (ns_pf_cov_gam h x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THENL
     [EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
      ASM_SIMP_TAC[NS_PF_COV_PH_GAM_SMOOTH; NS_PF_COV_PH_OPEN_TPOS; IN_ELIM_THM];
      EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; NS_PF_COV_PH_GAM_PD; NS_PF_COV_PH_PASTECART_DECOMP] THEN
  SUBGOAL_THEN `linear(frechet_derivative (Phi1:real^(3,1)finite_sum->real^N)
                                          (at (ns_pf_cov_gam h x)))`
  ASSUME_TAC THENL [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL] THEN REWRITE_TAC[partial_derivative]);;

let NS_PF_COV_PH_QCLASS_BOUND_V = prove
 (`!h V (Phi:real^(3,1)finite_sum->real^N) K l.
     &0 < h /\ h < &1 / &2 /\ open V /\ V SUBSET ns_pf_cov_U h /\ smooth_map_on V Phi /\
     compact K /\ K SUBSET V /\ ALL (\i. 1 <= i /\ i <= 3) l
     ==> ?C. !x. &0 < x$3 /\ ns_pf_cov_gam h x IN K
                 ==> norm(iterated_partial l (Phi o ns_pf_cov_gam h) x) <= C`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `V:real^(3,1)finite_sum->bool`; `l:num list`;
                 `Phi:real^(3,1)finite_sum->real^N`] NS_PF_COV_PH_QCLASS_V) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Phi':real^(3,1)finite_sum->real^N` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `bounded(IMAGE (Phi':real^(3,1)finite_sum->real^N) K)` MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:real` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_cov_gam h x IN (V:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;



(* ========================================================================= *)
(* Fragment f13: weighted chart jets of the order-zero target T0star on the *)
(* open shell, |D^l T0star| <= C zeta delta^-M (the leading stress bounds    *)
(* (4.27) in the chart), from the pointwise Faa di Bruno bound (f11) and the *)
(* q-scale class (f12); then read on the lifted space.                       *)
(* ========================================================================= *)

(* The open shell in chart variables.                                        *)
let ns_pf_cov_xsh = new_definition
 `ns_pf_cov_xsh (c:ns69ctx) =
    {x:real^3 | x IN ns_cdom (ns69_h c) /\ ns69_Xa c < ns_Xc (ns69_h c) x /\
                ns_Xc (ns69_h c) x < ns69_Xb c}`;;

let NS_PF_COV_XSH_OPEN = prove
 (`!c:ns69ctx. ns69_fixed c ==> open(ns_pf_cov_xsh c)`,
  GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  STRIP_TAC THEN REWRITE_TAC[ns_pf_cov_xsh] THEN
  SUBGOAL_THEN
   `{x:real^3 | x IN ns_cdom (ns69_h c) /\ ns69_Xa c < ns_Xc (ns69_h c) x /\
                ns_Xc (ns69_h c) x < ns69_Xb c} =
    {x | x IN ns_cdom (ns69_h c) /\
         (\x. lift(ns_Xc (ns69_h c) x)) x IN interval(lift(ns69_Xa c),lift(ns69_Xb c))}`
  SUBST1_TAC THENL [REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN REWRITE_TAC[OPEN_INTERVAL] THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_XC_SMOOTH]);;

let NS_PF_COV_XSH_FACTS = prove
 (`!(c:ns69ctx) x.
     ns69_fixed c /\ x IN ns_pf_cov_xsh c
     ==> &0 < x$1 /\ &0 < x$3 /\ x$3 < &4 /\
         inv(&4) < ns_qs (ns69_h c) x /\ ns_qs (ns69_h c) x < &4 /\
         x$1 pow 2 < &8 * ns69_Xb c /\ abs(x$2) < &4 /\
         ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c /\
         abs(ns_ceta (ns69_h c) x) < &1 /\ x IN ns_cdom (ns69_h c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  UNDISCH_TAC `(x:real^3) IN ns_pf_cov_xsh c` THEN REWRITE_TAC[ns_pf_cov_xsh; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `abs(ns_ceta (ns69_h c) x) < &1` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_CETA_LT1 THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_Xc (ns69_h c) x < ns69_Xb c` THEN UNDISCH_TAC `ns69_Xa c < ns_Xc (ns69_h c) x` THEN
  UNDISCH_TAC `ns_qs (ns69_h c) x < &4` THEN UNDISCH_TAC `inv(&4) < ns_qs (ns69_h c) x` THEN
  REWRITE_TAC[ns_Xc; ns_qs] THEN
  MP_TAC(SPECL [`ns69_h c`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_ROOT) THEN
  MP_TAC(SPECL [`ns69_h c`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_LOWER) THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = ns_q (ns69_h c) ((x:real^3)$2) (x$3)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&1 / &4 <= q rpow (&2 * ns69_h c)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&1 / &4) rpow (&2 * ns69_h c)` THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `(&1 / &4) rpow &1` THEN CONJ_TAC THENL
       [REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_LE_REFL];
        MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `(x:real^3)$1 pow 2 = &2 * q * ((x:real^3)$1 pow 2 / (&2 * q))` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `q * ((x:real^3)$1 pow 2 / (&2 * q)) < &4 * ns69_Xb c` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `(x:real^3)$2 pow 2 * (&1 / &4) <= (x:real^3)$2 pow 2 * q rpow (&2 * ns69_h c)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(x:real^3)$2 pow 2 < &4 pow 2` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_LT_SQUARE_ABS] THEN REAL_ARITH_TAC]);;

(* The chart shell lifts by gam into a compact box inside U_h.              *)
let NS_PF_COV_XSH_GAM_K = prove
 (`!(c:ns69ctx) x.
     ns69_fixed c /\ x IN ns_pf_cov_xsh c
     ==> ns_pf_cov_gam (ns69_h c) x IN
         interval[pastecart (vector[--(&8 * ns69_Xb c + &1); --(&4); &0]:real^3) (lift(&1 / &4)),
                  pastecart (vector[&8 * ns69_Xb c + &1; &4; &4]:real^3) (lift(&4))]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_XSH_FACTS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS o CONJUNCT1) THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_cov_gam; GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS] THEN
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3; IN_INTERVAL_1; LIFT_DROP] THEN
  MP_TAC(SPEC `(x:real^3)$1 - &1` REAL_LE_SQUARE) THEN
  UNDISCH_TAC `abs((x:real^3)$2) < &4` THEN UNDISCH_TAC `inv(&4) < ns_qs (ns69_h c) x` THEN
  UNDISCH_TAC `(x:real^3)$1 pow 2 < &8 * ns69_Xb c` THEN
  REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_COV_K_U = prove
 (`!h R. &0 < h /\ h < &1 / &2
     ==> compact (interval[pastecart (vector[--R; --(&4); &0]:real^3) (lift(&1 / &4)),
                           pastecart (vector[R; &4; &4]:real^3) (lift(&4))]) /\
         interval[pastecart (vector[--R; --(&4); &0]:real^3) (lift(&1 / &4)),
                  pastecart (vector[R; &4; &4]:real^3) (lift(&4))] SUBSET ns_pf_cov_U h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[COMPACT_INTERVAL] THEN
  REWRITE_TAC[SUBSET; FORALL_PASTECART; GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS] THEN
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3; IN_INTERVAL_1; LIFT_DROP] THEN
  REWRITE_TAC[ns_pf_cov_U; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  REPEAT STRIP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < a /\ &0 <= b ==> &0 < a + b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC]);;

(* Bounded jets of the chart coordinates (X, eta) and of qs^(-a) on the     *)
(* chart shell (q-scale class on the compact box).                          *)
let NS_PF_COV_XSH_QJETS = prove
 (`!(c:ns69ctx) a m.
     ns69_fixed c
     ==> ?B. &0 <= B /\
             !l x. ALL (\i. 1 <= i /\ i <= 3) l /\ LENGTH l <= m /\ x IN ns_pf_cov_xsh c
                   ==> norm(iterated_partial l
                              (\x. vector[ns_Xc (ns69_h c) x; ns_ceta (ns69_h c) x]:real^2) x) <= B /\
                       norm(iterated_partial l (\x. lift(inv(ns_qs (ns69_h c) x) rpow a)) x) <= B`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ns_pf_cov_xsh c
        ==> &0 < (x:real^3)$3 /\
            ns_pf_cov_gam (ns69_h c) x IN
            interval[pastecart (vector[--(&8 * ns69_Xb c + &1); --(&4); &0]:real^3) (lift(&1 / &4)),
                     pastecart (vector[&8 * ns69_Xb c + &1; &4; &4]:real^3) (lift(&4))]`
  MP_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_COV_XSH_FACTS) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_COV_XSH_GAM_K THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `&8 * ns69_Xb c + &1`] NS_PF_COV_K_U) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `h = ns69_h c` THEN
  ABBREV_TAC `K = interval[pastecart (vector[--(&8 * ns69_Xb c + &1); --(&4); &0]:real^3) (lift(&1 / &4)),
                           pastecart (vector[&8 * ns69_Xb c + &1; &4; &4]:real^3) (lift(&4))]` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `h:real` NS_PF_COV_PH_U_LEAVES) THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_PF_COV_PH_OPEN_U) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(!w. w IN ns_pf_cov_U h ==> ~(&2 * drop(sndcart(w:real^(3,1)finite_sum)) = &0)) /\
                (!w. w IN ns_pf_cov_U h ==> ~(drop(sndcart(w:real^(3,1)finite_sum)) = &0)) /\
                (!w. w IN ns_pf_cov_U h ==> &0 < inv(drop(sndcart(w:real^(3,1)finite_sum)))) /\
                (!w. w IN ns_pf_cov_U h
                     ==> ~(drop(sndcart(w:real^(3,1)finite_sum)) rpow ns_dexp h = &0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `w:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `&0 < drop(sndcart(w:real^(3,1)finite_sum))` MP_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    SIMP_TAC[REAL_LT_INV_EQ; RPOW_POS_LT; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. ALL (\i. 1 <= i /\ i <= 3) l
        ==> ?C. !x. x IN ns_pf_cov_xsh c
                    ==> norm(iterated_partial l (\x. vector[ns_Xc h x; ns_ceta h x]:real^2) x) <= C /\
                        norm(iterated_partial l (\x. lift(inv(ns_qs h x) rpow a)) x) <= C`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\x. vector[ns_Xc h x; ns_ceta h x]:real^2) =
      (\w:real^(3,1)finite_sum. vector[(fstcart w)$1 pow 2 / (&2 * drop(sndcart w));
                                       (fstcart w)$2 / drop(sndcart w) rpow ns_dexp h]:real^2) o
      ns_pf_cov_gam h /\
      (\x. lift(inv(ns_qs h x) rpow a)) =
      (\w:real^(3,1)finite_sum. lift(inv(drop(sndcart w)) rpow a)) o ns_pf_cov_gam h`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pf_cov_gam; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP;
                  ns_Xc; ns_ceta];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `ns_pf_cov_U h`;
                   `\w:real^(3,1)finite_sum. vector[(fstcart w)$1 pow 2 / (&2 * drop(sndcart w));
                                       (fstcart w)$2 / drop(sndcart w) rpow ns_dexp h]:real^2`;
                   `K:real^(3,1)finite_sum->bool`; `l:num list`] NS_PF_COV_PH_QCLASS_BOUND_V) THEN
    MP_TAC(ISPECL [`h:real`; `ns_pf_cov_U h`;
                   `\w:real^(3,1)finite_sum. lift(inv(drop(sndcart w)) rpow a)`;
                   `K:real^(3,1)finite_sum->bool`; `l:num list`] NS_PF_COV_PH_QCLASS_BOUND_V) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    ANTS_TAC THENL [W(fun (asl,w) -> NS_PF_COV_SMOOTH_TAC2 (map snd asl)); ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `C1:real` (LABEL_TAC "c1")) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      W(fun (asl,w) -> NS_PF_COV_SMOOTH_TAC2 (map snd asl));
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `C2:real` (LABEL_TAC "c2")) THEN
    EXISTS_TAC `abs C1 + abs C2` THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:real^3) IN ns_pf_cov_xsh c`)) THEN STRIP_TAC THEN
    USE_THEN "c1" (MP_TAC o SPEC `x:real^3`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "c2" (MP_TAC o SPEC `x:real^3`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(l:num list) (C:real) (b:num).
       !x. x IN ns_pf_cov_xsh c
           ==> norm(iterated_partial l (\x. vector[ns_Xc h x; ns_ceta h x]:real^2) x) <= C /\
               norm(iterated_partial l (\x. lift(inv(ns_qs h x) rpow a)) x) <= C`;
    `{l:num list | ALL (\i. 1 <= i /\ i <= 3) l /\ LENGTH l <= m}`] NS_PF_CLASSES_FINITE_MERGE) THEN
  REWRITE_TAC[NS_PF_CLASSES_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `ALL (\i. 1 <= i /\ i <= 3) l`)) THEN
      DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN EXISTS_TAC `C:real` THEN TRY(EXISTS_TAC `0`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` MP_TAC) THEN
  TRY(DISCH_THEN(X_CHOOSE_THEN `b:num` MP_TAC)) THEN STRIP_TAC THEN
  EXISTS_TAC `C:real` THEN ASM_SIMP_TAC[]);;

(* The chart maps (X, eta) and qs^(-a) are smooth on the chart shell.        *)
let NS_PF_COV_XSH_G_SMOOTH = prove
 (`!(c:ns69ctx) a.
     ns69_fixed c
     ==> smooth_map_on (ns_pf_cov_xsh c)
           (\x. vector[ns_Xc (ns69_h c) x; ns_ceta (ns69_h c) x]:real^2) /\
         smooth_map_on (ns_pf_cov_xsh c) (\x. lift(inv(ns_qs (ns69_h c) x) rpow a))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_XSH_OPEN) THEN
  ABBREV_TAC `h = ns69_h c` THEN
  MP_TAC(SPEC `h:real` NS_PF_COV_PH_U_LEAVES) THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_PF_COV_PH_OPEN_U) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(!w. w IN ns_pf_cov_U h ==> ~(&2 * drop(sndcart(w:real^(3,1)finite_sum)) = &0)) /\
                (!w. w IN ns_pf_cov_U h ==> ~(drop(sndcart(w:real^(3,1)finite_sum)) = &0)) /\
                (!w. w IN ns_pf_cov_U h ==> &0 < inv(drop(sndcart(w:real^(3,1)finite_sum)))) /\
                (!w. w IN ns_pf_cov_U h
                     ==> ~(drop(sndcart(w:real^(3,1)finite_sum)) rpow ns_dexp h = &0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `w:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `&0 < drop(sndcart(w:real^(3,1)finite_sum))` MP_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    SIMP_TAC[REAL_LT_INV_EQ; RPOW_POS_LT; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. vector[ns_Xc h x; ns_ceta h x]:real^2) =
    (\w:real^(3,1)finite_sum. vector[(fstcart w)$1 pow 2 / (&2 * drop(sndcart w));
                                     (fstcart w)$2 / drop(sndcart w) rpow ns_dexp h]:real^2) o
    ns_pf_cov_gam h /\
    (\x. lift(inv(ns_qs h x) rpow a)) =
    (\w:real^(3,1)finite_sum. lift(inv(drop(sndcart w)) rpow a)) o ns_pf_cov_gam h`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pf_cov_gam; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP;
                ns_Xc; ns_ceta];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pf_cov_xsh c) (ns_pf_cov_gam h) /\
                IMAGE (ns_pf_cov_gam h) (ns_pf_cov_xsh c) SUBSET ns_pf_cov_U h`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
      ASM_SIMP_TAC[NS_PF_COV_PH_GAM_SMOOTH; SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_COV_XSH_FACTS) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_PF_COV_PH_GAM_IN_U THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_COV_XSH_FACTS) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_pf_cov_U h` THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC NS_PF_COV_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    W(fun (asl,w) -> NS_PF_COV_SMOOTH_TAC2 (map snd asl));
    W(fun (asl,w) -> NS_PF_COV_SMOOTH_TAC2 (map snd asl))]);;

(* The T0 profile: jets up to order m bounded by C zeta(X) delta(X)^-M.     *)
let NS_PF_COV_T0PROF_JETS = prove
 (`!(c:ns69ctx) m.
     ns69_fixed c
     ==> ?C M. &0 <= C /\
           !l X eta. ALL (\i. 1 <= i /\ i <= 2) l /\ LENGTH l <= m /\
                     ns69_Xa c < X /\ X < ns69_Xb c /\ abs eta < &1
                     ==> norm(iterated_partial l
                                (\w:real^2. vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (w$1) (w$2);
                                                   ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c)
                                                              (w$1) (w$2)]:real^2)
                                (vector[X; eta]))
                         <= C * ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) X *
                            inv(ns_delta (ns69_Xa c) (ns69_Xb c) X) pow M`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
              GEN_REWRITE_RULE I [ns69_fixed]) THEN
  DISCH_THEN(LABEL_TAC "jets") THEN
  MP_TAC(ISPECL
   [`\(l:num list) (C:real) (M:num).
       &0 <= C /\
       !X eta. ns69_Xa c < X /\ X < ns69_Xb c /\ abs eta < &1
               ==> norm(iterated_partial l
                          (\w:real^2. vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (w$1) (w$2);
                                             ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c)
                                                        (w$1) (w$2)]:real^2)
                          (vector[X; eta]))
                   <= C * ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) X *
                      inv(ns_delta (ns69_Xa c) (ns69_Xb c) X) pow M`;
    `{l:num list | ALL (\i. 1 <= i /\ i <= 2) l /\ LENGTH l <= m}`] NS_PF_CLASSES_FINITE_MERGE) THEN
  REWRITE_TAC[NS_PF_CLASSES_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:num list`; `C:real`; `C':real`; `b:num`; `b':num`] THEN
      STRIP_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
      MP_TAC(SPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`; `X:real`]
             NS_PF_CLASSES_FLATW_BOUNDS) THEN
      MP_TAC(SPECL [`ns69_Xa c`; `ns69_Xb c`; `X:real`] NS_PF_CLASSES_DELTA_BOUNDS) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `&1 <= inv(ns_delta (ns69_Xa c) (ns69_Xb c) X)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
      USE_THEN "jets" (MP_TAC o SPEC `l:num list`) THEN ANTS_TAC THENL
       [UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= 2) l` THEN MATCH_MP_TAC MONO_ALL THEN ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `M:num`)) THEN
      MAP_EVERY EXISTS_TAC [`abs C`; `M:num`] THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_ARITH `C <= abs C`] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`; `X:real`]
               NS_PF_CLASSES_FLATW_BOUNDS) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_INV THEN
        MP_TAC(SPECL [`ns69_Xa c`; `ns69_Xb c`; `X:real`] NS_PF_CLASSES_DELTA_BOUNDS) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `M:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `M:num`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`X:real`; `eta:real`] o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

(* Chart jets of T0star: C zeta(X) delta(X)^-M on the chart shell.          *)
let NS_PF_COV_T0STAR_XJETS = prove
 (`!(c:ns69ctx) m.
     ns69_fixed c
     ==> ?C M. &0 <= C /\
           !l x. ALL (\i. 1 <= i /\ i <= 3) l /\ LENGTH l <= m /\ x IN ns_pf_cov_xsh c
                 ==> norm(iterated_partial l (ns_T0star c) x) <=
                     C * ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) x) *
                     inv(ns_delta (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) x)) pow M`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_XSH_OPEN) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `m:num`] NS_PF_COV_T0PROF_JETS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `M:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prof")))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns_aexp (ns69_h c) + &1 / &2`; `m:num`] NS_PF_COV_XSH_QJETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qj"))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns_aexp (ns69_h c) + &1 / &2`] NS_PF_COV_XSH_G_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:3`,`:M`; `:2`,`:K`; `:2`,`:N`] (SPEC `m:num` NS_PF_COV_JET_COMPOSE_AT)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fdb"))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_T0_SMOOTH o CONJUNCT1 o GEN_REWRITE_RULE I [ns69_fixed]) THEN
  DISCH_TAC THEN
  ABBREV_TAC `T0v = \w:real^2. vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (w$1) (w$2);
                                      ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c)
                                                 (w$1) (w$2)]:real^2` THEN
  ABBREV_TAC `gx = \x. vector[ns_Xc (ns69_h c) x; ns_ceta (ns69_h c) x]:real^2` THEN
  ABBREV_TAC `Ax = \x. C1 * ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) x) *
                       inv(ns_delta (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) x)) pow M` THEN
  SUBGOAL_THEN
   `(!x. x IN ns_pf_cov_xsh c ==> (gx:real^3->real^2) x IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}) /\
    smooth_map_on (ns_pf_cov_xsh c) (gx:real^3->real^2) /\
    smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1} (T0v:real^2->real^2) /\
    (!l x. ALL (\i. 1 <= i /\ i <= 2) l /\ LENGTH l <= m /\ x IN ns_pf_cov_xsh c
           ==> norm(iterated_partial l (T0v:real^2->real^2) ((gx:real^3->real^2) x)) <=
               (Ax:real^3->real) x) /\
    (!l x. ALL (\i. 1 <= i /\ i <= 3) l /\ ~(l = []) /\ LENGTH l <= m /\ x IN ns_pf_cov_xsh c
           ==> norm(iterated_partial l (gx:real^3->real^2) x) <= B)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN EXPAND_TAC "gx" THEN
      REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN
      MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_COV_XSH_FACTS) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "gx" THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "T0v" THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^3`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_COV_XSH_FACTS) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["gx"; "Ax"] THEN
      USE_THEN "prof" (MP_TAC o SPECL [`l:num list`; `ns_Xc (ns69_h c) x`; `ns_ceta (ns69_h c) x`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^3`] THEN STRIP_TAC THEN
      USE_THEN "qj" (MP_TAC o SPECL [`l:num list`; `x:real^3`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; EXPAND_TAC "gx" THEN SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l x. ALL (\i. 1 <= i /\ i <= 3) l /\ LENGTH l <= m /\ x IN ns_pf_cov_xsh c
          ==> norm(iterated_partial l ((T0v:real^2->real^2) o (gx:real^3->real^2)) x) <=
              C0 * (Ax:real^3->real) x * (&1 + B) pow m`
  (LABEL_TAC "comp") THENL
   [USE_THEN "fdb" (MP_TAC o SPECL
      [`ns_pf_cov_xsh c`; `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`; `gx:real^3->real^2`;
       `T0v:real^2->real^2`; `Ax:real^3->real`; `B:real`]) THEN
    REWRITE_TAC[DIMINDEX_2; DIMINDEX_3] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[NS_PF_COV_OPEN_POS_STRIP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_T0star c =
    (\x. drop((\x. lift(inv(ns_qs (ns69_h c) x) rpow (ns_aexp (ns69_h c) + &1 / &2))) x) %
         ((T0v:real^2->real^2) o (gx:real^3->real^2)) x)`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["T0v"; "gx"] THEN
    REWRITE_TAC[FUN_EQ_THM; ns_T0star; o_THM; LIFT_DROP; VECTOR_2];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`&2 pow m * B * C0 * C1 * (&1 + B) pow m`; `M:num`] THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POS] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^3`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `\(u:real^1) (v:real^2). drop u % v`; `&1`; `ns_pf_cov_xsh c`; `x:real^3`]
         NS_PF_CLASSES_LEIBNIZ_AT) THEN
  ASM_REWRITE_TAC[BILINEAR_DROP_MUL; REAL_POS] THEN ANTS_TAC THENL
   [REWRITE_TAC[NORM_MUL; GSYM NORM_1; REAL_MUL_LID; REAL_LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\x. lift(inv(ns_qs (ns69_h c) x) rpow (ns_aexp (ns69_h c) + &1 / &2))`;
    `(T0v:real^2->real^2) o (gx:real^3->real^2)`; `B:real`;
    `C0 * (Ax:real^3->real) x * (&1 + B) pow m`]) THEN
  REWRITE_TAC[DIMINDEX_3] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
      EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}` THEN
      ASM_SIMP_TAC[NS_PF_COV_OPEN_POS_STRIP; SUBSET; FORALL_IN_IMAGE];
      X_GEN_TAC `l':num list` THEN STRIP_TAC THEN
      USE_THEN "qj" (MP_TAC o SPECL [`l':num list`; `x:real^3`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      X_GEN_TAC `l':num list` THEN STRIP_TAC THEN
      USE_THEN "comp" (MP_TAC o SPECL [`l':num list`; `x:real^3`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "Ax" THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN REAL_ARITH_TAC);;

(* Jets of functions of fstcart p on the lifted space.                       *)
let NS_PF_COV_FSTCART_BASIS5 = prove
 (`!i. (1 <= i /\ i <= 3 ==> fstcart(basis i:real^(3,2)finite_sum) = basis i) /\
       (4 <= i /\ i <= 5 ==> fstcart(basis i:real^(3,2)finite_sum) = vec 0)`,
  GEN_TAC THEN CONJ_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  (SUBGOAL_THEN `fstcart(basis i:real^(3,2)finite_sum)$k = (basis i:real^(3,2)finite_sum)$k`
   SUBST1_TAC THENL [ASM_SIMP_TAC[fstcart; LAMBDA_BETA; DIMINDEX_3]; ALL_TAC]) THEN
  (SUBGOAL_THEN `k <= dimindex(:(3,2)finite_sum)` ASSUME_TAC THENL
    [REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2] THEN ASM_ARITH_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; VEC_COMPONENT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let NS_PF_COV_FST_JETS = prove
 (`!(Ff:real^3->real^N) s.
     open s /\ smooth_map_on s Ff
     ==> !l p. ALL (\i. 1 <= i /\ i <= 5) l /\ fstcart p IN s
               ==> iterated_partial l (\p:real^(3,2)finite_sum. Ff(fstcart p)) p =
                   if ALL (\i. i <= 3) l then iterated_partial l Ff (fstcart p) else vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {p:real^(3,2)finite_sum | fstcart p IN s}` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; ALL] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `partial_derivative h (iterated_partial t (\p:real^(3,2)finite_sum. (Ff:real^3->real^N)(fstcart p))) p =
    partial_derivative h (\p. if ALL (\i. i <= 3) t then iterated_partial t Ff (fstcart p) else vec 0) p`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | fstcart p IN s}` THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_CASES_TAC `ALL (\i. i <= 3) t` THEN ASM_REWRITE_TAC[PARTIAL_DERIVATIVE_CONST] THEN
  SUBGOAL_THEN `iterated_partial t (Ff:real^3->real^N) differentiable at (fstcart(p:real^(3,2)finite_sum))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^3->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`iterated_partial t (Ff:real^3->real^N)`; `p:real^(3,2)finite_sum`; `h:num`]
         TEXT_PARTIAL_DERIVATIVE_FSTCART_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `h <= 3` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[NS_PF_COV_FSTCART_BASIS5; partial_derivative];
    SUBGOAL_THEN `fstcart(basis h:real^(3,2)finite_sum) = vec 0` SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT2(SPEC `h:num` NS_PF_COV_FSTCART_BASIS5)) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC `frechet_derivative (iterated_partial t (Ff:real^3->real^N))
                                     (at (fstcart(p:real^(3,2)finite_sum)))` LINEAR_0) THEN
    ANTS_TAC THENL [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* Weighted jets of T0star on the lifted shell: C zeta shelld^M.             *)
let NS_PF_COV_T0STAR_PJETS = prove
 (`!(c:ns69ctx) m.
     ns69_fixed c
     ==> ?C M. &0 <= C /\
           !l p. ALL (\i. 1 <= i /\ i <= 5) l /\ LENGTH l <= m /\ p IN ns_cshell c
                 ==> norm(iterated_partial l (\p. ns_T0star c (fstcart p)) p) <=
                     C * ns_shellw c p * ns_shelld c p pow M`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `m:num`] NS_PF_COV_T0STAR_XJETS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `M:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xj")))) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `M:num`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_pf_cov_xsh c` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THEN
    REWRITE_TAC[ns_cshell; ns_shell; ns_pf_cov_xsh; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_T0star c`; `ns_pf_cov_xsh c`] NS_PF_COV_FST_JETS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_COV_XSH_OPEN] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `ns_cdom (ns69_h c)` THEN
    ASM_SIMP_TAC[REWRITE_RULE[ETA_AX] NS_PF_COV_T0STAR_CDOM_SMOOTH] THEN
    REWRITE_TAC[SUBSET; ns_pf_cov_xsh; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `p:real^(3,2)finite_sum`]) THEN ASM_REWRITE_TAC[ETA_AX] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&0 <= C * ns_shellw c p * ns_shelld c p pow M` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[NORM_0] THEN
  USE_THEN "xj" (MP_TAC o SPECL [`l:num list`; `fstcart(p:real^(3,2)finite_sum)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= 5) l` THEN
    UNDISCH_TAC `ALL (\i. i <= 3) l` THEN REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    REWRITE_TAC[ns_shellw; ns_shelld]]);;

(* ========================================================================= *)
(* Fragment f14: classes of T0star on the shell -- the lower bound           *)
(* |T0star| >= c zeta, the weighted bounds of T0star, |T0star|^2,            *)
(* |T0star|^(-1) and |T0star|, for families of shell sets.                   *)
(* ========================================================================= *)

let NS_PF_COV_T0STAR_LOWER = prove
 (`!c:ns69ctx.
     ns69_fixed c
     ==> ?c'. &0 < c' /\
              !p. p IN ns_cshell c ==> c' * ns_shellw c p <= norm(ns_T0star c (fstcart p))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
              GEN_REWRITE_RULE I [ns69_fixed]) THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low"))) THEN
  EXISTS_TAC `(&1 / &4) rpow (ns_aexp (ns69_h c) + &1 / &2) * c0` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LT THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_pf_cov_xsh c` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THEN
    REWRITE_TAC[ns_cshell; ns_shell; ns_pf_cov_xsh; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `fstcart(p:real^(3,2)finite_sum)`] NS_PF_COV_XSH_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_T0star; NORM_MUL; ns_shellw] THEN
  SUBGOAL_THEN `&0 <= ns_aexp (ns69_h c) + &1 / &2` ASSUME_TAC THENL
   [REWRITE_TAC[ns_aexp] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 / &4) rpow (ns_aexp (ns69_h c) + &1 / &2) <=
                abs(inv(ns_qs (ns69_h c) (fstcart(p:real^(3,2)finite_sum))) rpow (ns_aexp (ns69_h c) + &1 / &2))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < inv(ns_qs (ns69_h c) (fstcart(p:real^(3,2)finite_sum)))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; RPOW_POS_LT] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `c0 * ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))) <=
    norm(vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c)
                            (ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum)))
                            (ns_ceta (ns69_h c) (fstcart p));
                ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c)
                           (ns_Xc (ns69_h c) (fstcart p)) (ns_ceta (ns69_h c) (fstcart p))]:real^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[vector_norm; DOT_2; VECTOR_2; GSYM REAL_POW_2] THEN
    USE_THEN "low" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= c0 * ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c)
                                    (ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(SPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`;
                  `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))`] NS_PF_CLASSES_FLATW_BOUNDS) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC);;

(* T0star read on the lifted shell: weight zeta, exponent 0.                *)
let NS_PF_COV_T0STAR_WB = prove
 (`!(c:ns69ctx) (s:A->real^(3,2)finite_sum->bool) E S.
     ns69_fixed c /\ (!j x. x IN s j ==> x IN ns_cshell c /\ &1 <= S j) /\ (!j. &0 < E j)
     ==> ns_wbound s E S (\j. ns_shelld c) (\j. ns_shellw c) (&0) (\j p. ns_T0star c (fstcart p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hs") ASSUME_TAC)) THEN
  REWRITE_TAC[ns_wbound] THEN
  X_GEN_TAC `l:num list` THEN REWRITE_TAC[NS_PF_CLASSES_DIM5] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `LENGTH(l:num list)`] NS_PF_COV_T0STAR_PJETS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `M:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pj")))) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `M:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  USE_THEN "hs" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
    (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[RPOW_0; REAL_MUL_LID] THEN
  TRANS_TAC REAL_LE_TRANS `C * ns_shellw c x * ns_shelld c x pow M` THEN CONJ_TAC THENL
   [USE_THEN "pj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_COV_RPOW_MHALF_SQ = prove
 (`!z. &0 < z ==> (z * z) rpow --(&1 / &2) = inv z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN
  SUBGOAL_THEN `&0 <= z * z` ASSUME_TAC THENL [REWRITE_TAC[REAL_LE_SQUARE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_SQRT; GSYM REAL_POW_2; POW_2_SQRT_ABS] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < z ==> abs z = z`]);;

let NS_PF_COV_RPOW_MHALF_DOT = prove
 (`!w:real^N. (w dot w) rpow --(&1 / &2) = inv(norm w)`,
  GEN_TAC THEN REWRITE_TAC[RPOW_NEG; vector_norm] THEN
  SIMP_TAC[RPOW_SQRT; DOT_POS_LE]);;

let NS_PF_COV_MEMSH_TAC =
  USE_THEN "sub" MATCH_MP_TAC THEN EXISTS_TAC `j:A` THEN ASM_REWRITE_TAC[];;

(* |T0star|^(-1) (weight 1/zeta) and |T0star| (weight zeta) on shell sets.  *)
let NS_PF_COV_T0NORM_WB = prove
 (`!(c:ns69ctx) (s:A->real^(3,2)finite_sum->bool) E S.
     ns69_fixed c /\ (!j x. x IN s j ==> x IN ns_cshell c /\ &1 <= S j) /\ (!j. &0 < E j)
     ==> ns_wbound s E S (\j. ns_shelld c) (\j p. inv(ns_shellw c p)) (&0)
           (\j p. lift(inv(norm(ns_T0star c (fstcart p))))) /\
         ns_wbound s E S (\j. ns_shelld c) (\j. ns_shellw c) (&0)
           (\j p. lift(norm(ns_T0star c (fstcart p))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hs") ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j x. (x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j ==> x IN ns_cshell c`
  (LABEL_TAC "sub") THENL
   [MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "hs" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. (s:A->real^(3,2)finite_sum->bool) j SUBSET ns_cshell c` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    NS_PF_COV_MEMSH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_T0STAR_LOWER) THEN
  DISCH_THEN(X_CHOOSE_THEN `c':real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_OPEN_CSHELL) THEN
  SUBGOAL_THEN `smooth_map_on (ns_cshell c) (\p. ns_T0star c (fstcart p))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_COV_T0STAR_SMOOTH; NS_PF_CLASSES_CSHELL_LDOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ns_cshell c
        ==> &0 < ns_shellw c p /\ &1 <= ns_shelld c p /\
            &0 < norm(ns_T0star c (fstcart p)) /\
            (c' * ns_shellw c p) * (c' * ns_shellw c p) <=
            ns_T0star c (fstcart p) dot ns_T0star c (fstcart p)`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "low" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME `(p:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
    SUBGOAL_THEN `&0 < c' * ns_shellw c p` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM NORM_POW_2; REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j x. (x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j
          ==> x IN ns_cshell c /\ &1 <= S j * ns_shelld c x /\ &0 < ns_shellw c x /\
              &0 < norm(ns_T0star c (fstcart x)) /\
              (c' * ns_shellw c x) * (c' * ns_shellw c x) <=
              ns_T0star c (fstcart x) dot ns_T0star c (fstcart x)`
  (LABEL_TAC "sx") THENL
   [MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:real^(3,2)finite_sum) IN ns_cshell c` ASSUME_TAC THENL
     [NS_PF_COV_MEMSH_TAC; ALL_TAC] THEN
    USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hs" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `s:A->real^(3,2)finite_sum->bool`; `E:A->real`; `S:A->real`]
         NS_PF_COV_T0STAR_WB) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ns_wbound (s:A->real^(3,2)finite_sum->bool) E S (\j. ns_shelld c)
      (\j p. ns_shellw c p * ns_shellw c p) (&0)
      (\j p. lift(ns_T0star c (fstcart p) dot ns_T0star c (fstcart p)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:A->real^(3,2)finite_sum->bool`; `\j:A. ns_cshell c`; `E:A->real`; `S:A->real`;
                   `\j:A. ns_shelld c`; `\j:A. ns_shellw c`; `\j:A. ns_shellw c`; `&0`; `&0`;
                   `\(x:real^2) (y:real^2). lift(x dot y)`;
                   `\j:A p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`;
                   `\j:A p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`]
           NS_PF_CLASSES_WB_BILINEAR) THEN
    REWRITE_TAC[BILINEAR_DOT; REAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
    SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (s:A->real^(3,2)finite_sum->bool) E S (\j. ns_shelld c)
      (\j p. inv(ns_shellw c p)) (&0) (\j p. lift(inv(norm(ns_T0star c (fstcart p)))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:A->real^(3,2)finite_sum->bool`; `\j:A. ns_cshell c`; `E:A->real`; `S:A->real`;
                   `\j:A. ns_shelld c`; `\j:A p:real^(3,2)finite_sum. ns_shellw c p * ns_shellw c p`;
                   `--(&1 / &2)`;
                   `\j:A p:real^(3,2)finite_sum. lift(ns_T0star c (fstcart p) dot ns_T0star c (fstcart p))`;
                   `c' * c'`; `0`] NS_PF_COV_WB_RPOW) THEN
    REWRITE_TAC[LIFT_DROP; real_pow; REAL_MUL_LID] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REAL_ARITH_TAC; REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(y:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
        STRIP_TAC THEN REWRITE_TAC[GSYM NORM_POW_2] THEN MATCH_MP_TAC REAL_POW_LT THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
        USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
          (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
        STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_MUL];
        MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
        USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
          (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
        STRIP_TAC THEN
        UNDISCH_TAC `(c' * ns_shellw c x) * (c' * ns_shellw c x) <=
                     ns_T0star c (fstcart x) dot ns_T0star c (fstcart x)` THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_COV_WB_WEIGHT_EQ THEN
    EXISTS_TAC `\j:A p:real^(3,2)finite_sum. (ns_shellw c p * ns_shellw c p) rpow --(&1 / &2)` THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_COV_RPOW_MHALF_SQ THEN
      USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
    MAP_EVERY EXISTS_TAC
     [`\j:A. ns_cshell c`;
      `\j:A p:real^(3,2)finite_sum. lift((ns_T0star c (fstcart p) dot ns_T0star c (fstcart p)) rpow --(&1 / &2))`] THEN
    ASM_REWRITE_TAC[NS_PF_COV_RPOW_MHALF_DOT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_COV_WB_WEIGHT_EQ THEN
  EXISTS_TAC `\j:A p:real^(3,2)finite_sum. (ns_shellw c p * ns_shellw c p) * inv(ns_shellw c p)` THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
    STRIP_TAC THEN UNDISCH_TAC `&0 < ns_shellw c x` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
  MAP_EVERY EXISTS_TAC
   [`\j:A. ns_cshell c`;
    `\j:A p:real^(3,2)finite_sum. drop(lift(ns_T0star c (fstcart p) dot ns_T0star c (fstcart p))) %
                                  lift(inv(norm(ns_T0star c (fstcart p))))`] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(y:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
    STRIP_TAC THEN
    REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL; LIFT_EQ; GSYM NORM_POW_2] THEN
    UNDISCH_TAC `&0 < norm(ns_T0star c (fstcart(y:real^(3,2)finite_sum)))` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:A->real^(3,2)finite_sum->bool`; `\j:A. ns_cshell c`; `E:A->real`; `S:A->real`;
                 `\j:A. ns_shelld c`; `\j:A p:real^(3,2)finite_sum. ns_shellw c p * ns_shellw c p`;
                 `\j:A p:real^(3,2)finite_sum. inv(ns_shellw c p)`; `&0`; `&0`;
                 `\j:A p:real^(3,2)finite_sum. lift(ns_T0star c (fstcart p) dot ns_T0star c (fstcart p))`;
                 `\j:A p:real^(3,2)finite_sum. lift(inv(norm(ns_T0star c (fstcart p))))`]
         NS_PF_CLASSES_WB_DROPMUL) THEN
  REWRITE_TAC[REAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_COV_SM_INV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[vector_norm] THEN MATCH_MP_TAC NS_PF_COV_SM_SQRT THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`ns_cshell c`; `\p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`;
                         `\p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`] SMOOTH_MAP_ON_DOT_OPEN) THEN
          ASM_REWRITE_TAC[];
          X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
          USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(y:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
          STRIP_TAC THEN REWRITE_TAC[GSYM NORM_POW_2] THEN MATCH_MP_TAC REAL_POW_LT THEN
          ASM_REWRITE_TAC[]];
        X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(y:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
        REAL_ARITH_TAC]];
    MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_LE_INV]]);;

(* ========================================================================= *)
(* Fragment f15: Proposition 7.5, first part: a free choice of the           *)
(* covariance matrices,                                                       *)
(*   H = [u + J u | u - J u] / sqrt(2 S),   u = T0star / |T0star|,           *)
(* with det H = -1/S and Cramer weights y = sqrt(S/2) |T0star| (1, 1), and   *)
(* the verification of ns_covmat_ok.                                         *)
(* ========================================================================= *)

let ns_pf_cov_hm = new_definition
 `ns_pf_cov_hm (w:real^2) s =
    vector[vector[(w$1 - w$2) / (s * norm w); (w$1 + w$2) / (s * norm w)];
           vector[(w$1 + w$2) / (s * norm w); (w$2 - w$1) / (s * norm w)]]:real^2^2`;;

let ns_pf_cov_Hfree = new_definition
 `ns_pf_cov_Hfree (c:ns69ctx) n (a:int#int#int) (p:real^(3,2)finite_sum) =
    ns_pf_cov_hm (ns_T0star c (fstcart p)) (sqrt(&2 * ns_bS n))`;;

let NS_PF_COV_HM_ALG = prove
 (`!(w:real^2) s.
     ~(w = vec 0) /\ &0 < s
     ==> ns_det2 (ns_pf_cov_hm w s) = --(&2 / s pow 2) /\
         ns_cramer (ns_pf_cov_hm w s) w = vector[s * norm w / &2; s * norm w / &2]:real^2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < norm(w:real^2) /\ norm w pow 2 = w$1 pow 2 + w$2 pow 2` MP_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LT; NORM_POW_2; DOT_2; REAL_POW_2]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_cov_hm; ns_det2; ns_cramer; VECTOR_2; CART_EQ; DIMINDEX_2; FORALL_2] THEN
  SPEC_TAC(`norm(w:real^2)`, `r:real`) THEN SPEC_TAC(`(w:real^2)$1`, `w1:real`) THEN
  SPEC_TAC(`(w:real^2)$2`, `w2:real`) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(r = &0) /\ ~(s = &0)` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN UNDISCH_TAC `r pow 2 = w1 pow 2 + w2 pow 2` THEN
  UNDISCH_TAC `~(r = &0)` THEN UNDISCH_TAC `~(s = &0)` THEN CONV_TAC REAL_FIELD);;

(* Scaling a class by constants |c_j| <= S_j costs one power of S lg.         *)
let NS_PF_COV_WB_SCALE_S = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w alpha (cc:A->real) (f:A->real^M->real^N).
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j)) /\
     (!j x. x IN s j ==> &1 <= lg j x /\ &0 <= w j x /\ &1 <= S j /\ abs(cc j) <= S j) /\
     (!j. &0 < E j) /\ ns_wbound s E S lg w alpha f
     ==> ns_wbound s E S lg w alpha (\j x. cc j % f j x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sm") (CONJUNCTS_THEN2 (LABEL_TAC "pt")
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[ns_wbound] THEN DISCH_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "bd"))) THEN
  MAP_EVERY EXISTS_TAC [`abs C`; `SUC b`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  USE_THEN "pt" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:real^M) IN s (j:A)`))) THEN
  USE_THEN "sm" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN
  SUBGOAL_THEN `(x:real^M) IN U (j:A)` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `(U:A->real^M->bool) j`; `(cc:A->real) j`; `(f:A->real^M->real^N) j`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_MUL] THEN
  USE_THEN "bd" (fun th -> ASSUME_TAC(MATCH_MP (SPECL [`j:A`; `x:real^M`] th)
                                       (ASSUME `(x:real^M) IN s (j:A)`))) THEN
  SUBGOAL_THEN `&0 <= E (j:A) rpow alpha * (S j * lg j (x:real^M)) pow b * w j x` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_POW_LE THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((cc:A->real) j) <= S j * lg j (x:real^M)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(S:A->real) j` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[real_pow] THEN
  TRANS_TAC REAL_LE_TRANS
   `(S (j:A) * lg j (x:real^M)) * (abs C * E j rpow alpha * (S j * lg j x) pow b * w j x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
    TRANS_TAC REAL_LE_TRANS `C * E (j:A) rpow alpha * (S j * lg j (x:real^M)) pow b * w j x` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* Vectors of four class components.                                          *)
let NS_PF_COV_WB_VECTOR4 = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w a (f1:A->real^M->real^1) f2 f3 f4.
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f1 j) /\ smooth_map_on (U j) (f2 j) /\
          smooth_map_on (U j) (f3 j) /\ smooth_map_on (U j) (f4 j)) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
     ns_wbound s E S lg w a f1 /\ ns_wbound s E S lg w a f2 /\
     ns_wbound s E S lg w a f3 /\ ns_wbound s E S lg w a f4
     ==> ns_wbound s E S lg w a
           (\j x. vector[drop(f1 j x); drop(f2 j x); drop(f3 j x); drop(f4 j x)]:real^4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k (f:A->real^M->real^1).
       (!j. smooth_map_on (U j) (f j)) /\ ns_wbound s E S lg w a f
       ==> ns_wbound s E S lg w a (\j x. drop(f j x) % basis k:real^4) /\
           (!j. smooth_map_on (U j) (\x. drop(f j x) % basis k:real^4))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                     `lg:A->real^M->real`; `w:A->real^M->real`; `\j:A x:real^M. &1`; `a:real`; `&0`;
                     `f:A->real^M->real^1`; `\j:A x:real^M. basis k:real^4`] NS_PF_CLASSES_WB_DROPMUL) THEN
      REWRITE_TAC[REAL_MUL_RID; REAL_ADD_RID; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[REAL_POS; SMOOTH_MAP_ON_CONST] THEN
      MATCH_MP_TAC NS_PF_COV_WB_CONST THEN ASM_SIMP_TAC[];
      GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST; ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\j x. vector[drop((f1:A->real^M->real^1) j x); drop(f2 j x); drop(f3 j x); drop(f4 j x)]:real^4) =
    (\j x. (\j x. (\j x. drop(f1 j x) % basis 1 + drop(f2 j x) % basis 2) j x +
                  drop(f3 j x) % basis 3) j x + drop(f4 j x) % basis 4)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. smooth_map_on (U j) (\x. drop((f1:A->real^M->real^1) j x) % basis 1 + drop(f2 j x) % basis 2:real^4) /\
        smooth_map_on (U j) (\x. (drop((f1:A->real^M->real^1) j x) % basis 1 + drop(f2 j x) % basis 2) +
                                 drop(f3 j x) % basis 3:real^4)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN;
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN; ALL_TAC]] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN EXISTS_TAC `U:A->real^M->bool` THEN
  ASM_SIMP_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN EXISTS_TAC `U:A->real^M->bool` THEN
  ASM_SIMP_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN EXISTS_TAC `U:A->real^M->bool` THEN
  ASM_SIMP_TAC[ETA_AX]);;

(* Smoothness facts of T0star on the open shell.                              *)
let NS_PF_COV_T0_SHELL_FACTS = prove
 (`!c:ns69ctx.
     ns69_fixed c
     ==> open(ns_cshell c) /\ smooth_map_on (ns_cshell c) (\p. ns_T0star c (fstcart p)) /\
         (!k. smooth_map_on (ns_cshell c) (\p. lift(ns_T0star c (fstcart p)$k))) /\
         (!p. p IN ns_cshell c ==> &0 < norm(ns_T0star c (fstcart p))) /\
         smooth_map_on (ns_cshell c) (\p. lift(norm(ns_T0star c (fstcart p)))) /\
         smooth_map_on (ns_cshell c) (\p. lift(inv(norm(ns_T0star c (fstcart p)))))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_OPEN_CSHELL) THEN
  SUBGOAL_THEN `smooth_map_on (ns_cshell c) (\p. ns_T0star c (fstcart p))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_COV_T0STAR_SMOOTH; NS_PF_CLASSES_CSHELL_LDOM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN ns_cshell c ==> &0 < norm(ns_T0star c (fstcart p))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_T0STAR_LOWER) THEN
    DISCH_THEN(X_CHOOSE_THEN `c':real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low"))) THEN
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "low" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(p:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < c' * ns_shellw c p` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_cshell c) (\p. lift(norm(ns_T0star c (fstcart p))))` ASSUME_TAC THENL
   [REWRITE_TAC[vector_norm] THEN MATCH_MP_TAC NS_PF_COV_SM_SQRT THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_cshell c`; `\p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`;
                     `\p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`] SMOOTH_MAP_ON_DOT_OPEN) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[GSYM NORM_POW_2] THEN
      MATCH_MP_TAC REAL_POW_LT THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_COV_SM_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ]]);;

(* The shell-family of bands >= n0 and its open supersets.                    *)
let NS_PF_COV_SH_SMOOTH = prove
 (`!(c:ns69ctx) n0 (f:real^(3,2)finite_sum->real^N) (na:num#(int#int#int)).
     smooth_map_on (ns_cshell c) f
     ==> smooth_map_on {p | n0 <= FST na /\ p IN ns_cshell c} f`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n0 <= FST(na:num#(int#int#int))` THEN
  ASM_REWRITE_TAC[EMPTY_GSPEC; NS_PF_CLASSES_SMOOTH_EMPTY; SET_RULE `{p:real^(3,2)finite_sum | p IN s} = s`]);;

let NS_PF_COV_SH_OPEN = prove
 (`!(c:ns69ctx) n0 (na:num#(int#int#int)).
     ns69_fixed c ==> open {p | n0 <= FST na /\ p IN ns_cshell c}`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n0 <= FST(na:num#(int#int#int))` THEN
  ASM_SIMP_TAC[EMPTY_GSPEC; OPEN_EMPTY; SET_RULE `{p:real^(3,2)finite_sum | p IN s} = s`;
               NS_PF_COV_OPEN_CSHELL]);;

(* Facts on the band-shell family.                                            *)
let NS_PF_COV_SH_FACTS = prove
 (`!(c:ns69ctx) n0.
     ns69_fixed c /\ 1 <= n0
     ==> (!na p. p IN {p | n0 <= FST na /\ p IN ns_cshell c}
                 ==> p IN ns_cshell c /\ &1 <= ns_bS (FST(na:num#(int#int#int))) /\
                     &1 <= ns_shelld c p /\ &1 <= ns_bS (FST na) * ns_shelld c p /\
                     &0 < ns_shellw c p /\ ns_shellw c p <= &1 /\
                     &1 <= sqrt(&2 * ns_bS (FST na)) /\
                     sqrt(&2 * ns_bS (FST na)) <= &2 * ns_bS (FST na)) /\
         (!na:num#(int#int#int). &0 < ns_beps (ns69_h c) (FST na) /\ ns_beps (ns69_h c) (FST na) <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_BEPS] THEN
  MAP_EVERY X_GEN_TAC [`na:num#(int#int#int)`; `p:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1 <= ns_bS (FST(na:num#(int#int#int)))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LSQRT THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN
    SUBGOAL_THEN `&1 * (&2 * ns_bS (FST(na:num#(int#int#int)))) <=
                  (&2 * ns_bS (FST na)) * (&2 * ns_bS (FST na))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

(* The entries (al w1 + be w2) / (sqrt(2S) |w|): weight 1, exponent 0.         *)
let NS_PF_COV_ENTRY_WB = prove
 (`!(c:ns69ctx) n0 al be.
     ns69_fixed c /\ 1 <= n0
     ==> ns_wbound (\na:num#(int#int#int). {p | n0 <= FST na /\ p IN ns_cshell c})
           (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c)
           (\na p. &1) (&0)
           (\na p. lift(inv(sqrt(&2 * ns_bS (FST na))) *
                        ((al * ns_T0star c (fstcart p)$1 + be * ns_T0star c (fstcart p)$2) *
                         inv(norm(ns_T0star c (fstcart p))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_T0_SHELL_FACTS) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_COV_SH_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "shm") ASSUME_TAC) THEN
  ABBREV_TAC `sh = \na:num#(int#int#int). {p:real^(3,2)finite_sum | n0 <= FST na /\ p IN ns_cshell c}` THEN
  SUBGOAL_THEN
   `!na p. p IN (sh:num#(int#int#int)->real^(3,2)finite_sum->bool) na
           ==> p IN ns_cshell c /\ &1 <= ns_bS (FST na) /\ &1 <= ns_bS (FST na) * ns_shelld c p /\
               &0 < ns_shellw c p /\ &1 <= sqrt(&2 * ns_bS (FST na))`
  (LABEL_TAC "sx") THENL
   [EXPAND_TAC "sh" THEN REPEAT GEN_TAC THEN DISCH_THEN(fun th -> USE_THEN "shm" (fun s -> MP_TAC(MATCH_MP s th))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!na. open((sh:num#(int#int#int)->real^(3,2)finite_sum->bool) na) /\ sh na SUBSET sh na /\
         smooth_map_on (sh na) (\p. ns_T0star c (fstcart p)) /\
         (!k. smooth_map_on (sh na) (\p. lift(ns_T0star c (fstcart p)$k))) /\
         smooth_map_on (sh na) (\p. lift(inv(norm(ns_T0star c (fstcart p)))))`
  (LABEL_TAC "sm") THENL
   [GEN_TAC THEN EXPAND_TAC "sh" THEN REWRITE_TAC[SUBSET_REFL] THEN
    ASM_SIMP_TAC[NS_PF_COV_SH_OPEN; NS_PF_COV_SH_SMOOTH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                 `\na:num#(int#int#int). ns_beps (ns69_h c) (FST na)`;
                 `\na:num#(int#int#int). ns_bS (FST na)`] NS_PF_COV_T0STAR_WB) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                 `\na:num#(int#int#int). ns_beps (ns69_h c) (FST na)`;
                 `\na:num#(int#int#int). ns_bS (FST na)`] NS_PF_COV_T0NORM_WB) THEN
  SUBGOAL_THEN
   `ns69_fixed c /\
    (!j x. x IN (sh:num#(int#int#int)->real^(3,2)finite_sum->bool) j
           ==> x IN ns_cshell c /\ &1 <= ns_bS (FST j)) /\
    (!j:num#(int#int#int). &0 < ns_beps (ns69_h c) (FST j))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^(3,2)finite_sum) IN
                     (sh:num#(int#int#int)->real^(3,2)finite_sum->bool) j`))) THEN SIMP_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j x. x IN (sh:num#(int#int#int)->real^(3,2)finite_sum->bool) j
          ==> &1 <= ns_bS (FST j) * ns_shelld c x /\ &0 <= ns_shellw c x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(fun th -> USE_THEN "sx" (fun s -> MP_TAC(MATCH_MP s th))) THEN
    SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (sh:num#(int#int#int)->real^(3,2)finite_sum->bool)
      (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c)
      (\na. ns_shellw c) (&0)
      (\na p. lift(al * ns_T0star c (fstcart p)$1 + be * ns_T0star c (fstcart p)$2))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN
    EXISTS_TAC `sh:num#(int#int#int)->real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_COV_WB_RSCALE THEN EXISTS_TAC `sh:num#(int#int#int)->real^(3,2)finite_sum->bool` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_COV_WB_COMPONENT THEN
      EXISTS_TAC `sh:num#(int#int#int)->real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_COV_WB_RSCALE THEN EXISTS_TAC `sh:num#(int#int#int)->real^(3,2)finite_sum->bool` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_COV_WB_COMPONENT THEN
      EXISTS_TAC `sh:num#(int#int#int)->real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (sh:num#(int#int#int)->real^(3,2)finite_sum->bool)
      (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c)
      (\na p. &1) (&0)
      (\na p. lift((al * ns_T0star c (fstcart p)$1 + be * ns_T0star c (fstcart p)$2) *
                   inv(norm(ns_T0star c (fstcart p)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_WB_WEIGHT_EQ THEN
    EXISTS_TAC `\na:num#(int#int#int) p:real^(3,2)finite_sum. ns_shellw c p * inv(ns_shellw c p)` THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(fun th -> USE_THEN "sx" (fun s -> MP_TAC(MATCH_MP s th))) THEN
      STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                   `sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                   `\na:num#(int#int#int). ns_beps (ns69_h c) (FST na)`;
                   `\na:num#(int#int#int). ns_bS (FST na)`; `\na:num#(int#int#int). ns_shelld c`;
                   `\na:num#(int#int#int). ns_shellw c`;
                   `\na:num#(int#int#int) p:real^(3,2)finite_sum. inv(ns_shellw c p)`; `&0`; `&0`;
                   `\na:num#(int#int#int) p:real^(3,2)finite_sum.
                      lift(al * ns_T0star c (fstcart p)$1 + be * ns_T0star c (fstcart p)$2)`;
                   `\na:num#(int#int#int) p:real^(3,2)finite_sum. lift(inv(norm(ns_T0star c (fstcart p))))`]
           NS_PF_CLASSES_WB_DROPMUL) THEN
    REWRITE_TAC[REAL_ADD_LID; LIFT_DROP; GSYM LIFT_CMUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN DISCH_THEN(fun th -> USE_THEN "sx" (fun s -> MP_TAC(MATCH_MP s th))) THEN
      SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o ABS_CONV o ABS_CONV) [LIFT_CMUL] THEN
  MP_TAC(ISPECL [`sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                 `sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                 `\na:num#(int#int#int). ns_beps (ns69_h c) (FST na)`;
                 `\na:num#(int#int#int). ns_bS (FST na)`; `\na:num#(int#int#int). ns_shelld c`;
                 `\na:num#(int#int#int) p:real^(3,2)finite_sum. &1`; `&0`; `&0`;
                 `\na:num#(int#int#int). inv(sqrt(&2 * ns_bS (FST na)))`; `&1`;
                 `\na:num#(int#int#int) p:real^(3,2)finite_sum.
                    lift((al * ns_T0star c (fstcart p)$1 + be * ns_T0star c (fstcart p)$2) *
                         inv(norm(ns_T0star c (fstcart p))))`] NS_PF_CLASSES_WB_CMUL) THEN
  REWRITE_TAC[REAL_ADD_RID; RPOW_0; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN USE_THEN "sm" (STRIP_ASSUME_TAC o SPEC `j:num#(int#int#int)`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_COV_SM_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_COV_SM_CONST];
    REPEAT GEN_TAC THEN DISCH_THEN(fun th -> USE_THEN "sx" (fun s -> MP_TAC(MATCH_MP s th))) THEN
    SIMP_TAC[REAL_POS];
    X_GEN_TAC `na:num#(int#int#int)` THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:real^(3,2)finite_sum` (fun th -> USE_THEN "sx" (fun s -> MP_TAC(MATCH_MP s th)))) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < sqrt(&2 * ns_bS (FST(na:num#(int#int#int))))` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < x ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]]);;

(* The Cramer weights (sqrt(2S)/2) |T0star| (1, 1): weight zeta, exponent 0. *)
let NS_PF_COV_CRAMER_WB = prove
 (`!(c:ns69ctx) n0.
     ns69_fixed c /\ 1 <= n0
     ==> ns_wbound (\na:num#(int#int#int). {p | n0 <= FST na /\ p IN ns_cshell c})
           (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c)
           (\na. ns_shellw c) (&0)
           (\na p. (sqrt(&2 * ns_bS (FST na)) / &2 * norm(ns_T0star c (fstcart p))) %
                   vector[&1; &1]:real^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_T0_SHELL_FACTS) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_COV_SH_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "shm") ASSUME_TAC) THEN
  ABBREV_TAC `sh = \na:num#(int#int#int). {p:real^(3,2)finite_sum | n0 <= FST na /\ p IN ns_cshell c}` THEN
  SUBGOAL_THEN
   `!na p. p IN (sh:num#(int#int#int)->real^(3,2)finite_sum->bool) na
           ==> p IN ns_cshell c /\ &1 <= ns_bS (FST na) /\ &1 <= ns_shelld c p /\
               &1 <= ns_bS (FST na) * ns_shelld c p /\ &0 < ns_shellw c p /\
               sqrt(&2 * ns_bS (FST na)) <= &2 * ns_bS (FST na)`
  (LABEL_TAC "sx") THENL
   [EXPAND_TAC "sh" THEN REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "shm" (fun s -> MP_TAC(MATCH_MP s th))) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!na. open((sh:num#(int#int#int)->real^(3,2)finite_sum->bool) na) /\ sh na SUBSET sh na /\
         smooth_map_on (sh na) (\p. lift(norm(ns_T0star c (fstcart p)))) /\
         smooth_map_on (sh na) (\p. (sqrt(&2 * ns_bS (FST na)) / &2) % lift(norm(ns_T0star c (fstcart p))))`
  (LABEL_TAC "sm") THENL
   [GEN_TAC THEN EXPAND_TAC "sh" THEN REWRITE_TAC[SUBSET_REFL] THEN
    ASM_SIMP_TAC[NS_PF_COV_SH_OPEN; NS_PF_COV_SH_SMOOTH] THEN MATCH_MP_TAC NS_PF_COV_SH_SMOOTH THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                 `\na:num#(int#int#int). ns_beps (ns69_h c) (FST na)`;
                 `\na:num#(int#int#int). ns_bS (FST na)`] NS_PF_COV_T0NORM_WB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "sx" (fun s -> MP_TAC(MATCH_MP s th))) THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ns_wbound (sh:num#(int#int#int)->real^(3,2)finite_sum->bool)
      (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c)
      (\na. ns_shellw c) (&0)
      (\na p. (sqrt(&2 * ns_bS (FST na)) / &2) % lift(norm(ns_T0star c (fstcart p))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                   `sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                   `\na:num#(int#int#int). ns_beps (ns69_h c) (FST na)`;
                   `\na:num#(int#int#int). ns_bS (FST na)`; `\na:num#(int#int#int). ns_shelld c`;
                   `\na:num#(int#int#int). ns_shellw c`; `&0`;
                   `\na:num#(int#int#int). sqrt(&2 * ns_bS (FST na)) / &2`;
                   `\na:num#(int#int#int) p:real^(3,2)finite_sum. lift(norm(ns_T0star c (fstcart p)))`]
           NS_PF_COV_WB_SCALE_S) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)`; `x:real^(3,2)finite_sum`] THEN
    DISCH_THEN(fun th -> USE_THEN "sx" (fun s -> MP_TAC(MATCH_MP s th))) THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= sqrt(&2 * ns_bS (FST(j:num#(int#int#int))))` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[REAL_LT_IMP_LE]; ASM_REWRITE_TAC[];
      UNDISCH_TAC `sqrt(&2 * ns_bS (FST(j:num#(int#int#int)))) <= &2 * ns_bS (FST j)` THEN
      UNDISCH_TAC `&0 <= sqrt(&2 * ns_bS (FST(j:num#(int#int#int))))` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                 `sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                 `\na:num#(int#int#int). ns_beps (ns69_h c) (FST na)`;
                 `\na:num#(int#int#int). ns_bS (FST na)`; `\na:num#(int#int#int). ns_shelld c`;
                 `\na:num#(int#int#int). ns_shellw c`; `\na:num#(int#int#int) p:real^(3,2)finite_sum. &1`;
                 `&0`; `&0`;
                 `\na:num#(int#int#int) p:real^(3,2)finite_sum.
                    (sqrt(&2 * ns_bS (FST na)) / &2) % lift(norm(ns_T0star c (fstcart p)))`;
                 `\na:num#(int#int#int) p:real^(3,2)finite_sum. vector[&1; &1]:real^2`]
         NS_PF_CLASSES_WB_DROPMUL) THEN
  REWRITE_TAC[REAL_MUL_RID; REAL_ADD_LID; DROP_CMUL; LIFT_DROP; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(fun th -> USE_THEN "sx" (fun s -> MP_TAC(MATCH_MP s th))) THEN
    SIMP_TAC[REAL_LT_IMP_LE; REAL_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_CONST THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> USE_THEN "sx" (fun s -> MP_TAC(MATCH_MP s th))) THEN SIMP_TAC[]);;

(* Pointwise identities for the free covariance matrices.                     *)
let NS_PF_COV_HFREE_ENTRIES = prove
 (`!(c:ns69ctx) n a p.
     let w = ns_T0star c (fstcart p) and s = sqrt(&2 * ns_bS n) in
     ns_pf_cov_Hfree c n a p$1$1 = inv s * ((&1 * w$1 + --(&1) * w$2) * inv(norm w)) /\
     ns_pf_cov_Hfree c n a p$1$2 = inv s * ((&1 * w$1 + &1 * w$2) * inv(norm w)) /\
     ns_pf_cov_Hfree c n a p$2$1 = inv s * ((&1 * w$1 + &1 * w$2) * inv(norm w)) /\
     ns_pf_cov_Hfree c n a p$2$2 = inv s * ((--(&1) * w$1 + &1 * w$2) * inv(norm w))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ns_pf_cov_Hfree; ns_pf_cov_hm; VECTOR_2; real_div; REAL_INV_MUL] THEN
  REAL_ARITH_TAC);;

let NS_PF_COV_HFREE_PT = prove
 (`!(c:ns69ctx) n a p.
     ns69_fixed c /\ 1 <= n /\ p IN ns_cshell c
     ==> ns_det2 (ns_pf_cov_Hfree c n a p) = --(&1 / ns_bS n) /\
         ns_cramer (ns_pf_cov_Hfree c n a p) (ns_T0star c (fstcart p)) =
         (sqrt(&2 * ns_bS n) / &2 * norm(ns_T0star c (fstcart p))) % vector[&1; &1]:real^2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_T0_SHELL_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= ns_bS n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * ns_bS n) /\ sqrt(&2 * ns_bS n) pow 2 = &2 * ns_bS n` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_T0star c (fstcart(p:real^(3,2)finite_sum)) = vec 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NORM_POS_LT] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_T0star c (fstcart(p:real^(3,2)finite_sum))`; `sqrt(&2 * ns_bS n)`] NS_PF_COV_HM_ALG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_cov_Hfree] THEN CONJ_TAC THENL
   [UNDISCH_TAC `sqrt(&2 * ns_bS n) pow 2 = &2 * ns_bS n` THEN
    UNDISCH_TAC `&1 <= ns_bS n` THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC]);;

(* Each entry formula is smooth on the shell.                                 *)
let NS_PF_COV_ENTRY_SMOOTH = prove
 (`!(c:ns69ctx) s al be.
     ns69_fixed c
     ==> smooth_map_on (ns_cshell c)
           (\p. lift(inv s * ((al * ns_T0star c (fstcart p)$1 + be * ns_T0star c (fstcart p)$2) *
                              inv(norm(ns_T0star c (fstcart p))))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_T0_SHELL_FACTS) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_COV_SM_CONST] THEN
  MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_COV_SM_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_COV_SM_CONST]);;

let NS_PF_COV_MATRIX_INDEX = prove
 (`!i j. ?i' j'. (i' = 1 \/ i' = 2) /\ (j' = 1 \/ j' = 2) /\ !M:real^2^2. M$i$j = M$i'$j'`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `i:num` (INST_TYPE [`:real^2`,`:A`; `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
  MP_TAC(ISPEC `j:num` (INST_TYPE [`:real`,`:A`; `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
  REWRITE_TAC[DIMINDEX_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`i':num`; `j':num`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* Proposition 7.5, covariance part: the free matrices satisfy ns_covmat_ok. *)
let NS_PF_COV_HFREE_OK = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c /\ 1 <= ns69g_n0 g ==> ns_covmat_ok c g (ns_pf_cov_Hfree c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_T0_SHELL_FACTS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_T0STAR_LOWER) THEN
  DISCH_THEN(X_CHOOSE_THEN `c':real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low"))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`] NS_PF_COV_SH_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "shm") ASSUME_TAC) THEN
  REWRITE_TAC[ns_covmat_ok] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!n p. ns69g_n0 g <= n /\ p IN ns_cshell c
          ==> 1 <= n /\ &1 <= ns_bS n /\ &1 <= sqrt(&2 * ns_bS n) /\
              sqrt(&2 * ns_bS n) = sqrt(&2) * sqrt(ns_bS n) /\ &1 <= sqrt(ns_bS n) /\
              &0 < ns_shellw c p /\ c' * ns_shellw c p <= norm(ns_T0star c (fstcart p)) /\
              &0 < norm(ns_T0star c (fstcart p))`
  (LABEL_TAC "np") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN {p | ns69g_n0 g <= FST(n:num,a0:int#int#int) /\ p IN ns_cshell c}`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM; FST]; ALL_TAC] THEN
    USE_THEN "shm" (fun th -> MP_TAC(MATCH_MP (SPECL [`(n:num,a0:int#int#int)`; `p:real^(3,2)finite_sum`] th)
      (ASSUME `(p:real^(3,2)finite_sum) IN {p | ns69g_n0 g <= FST(n:num,a0:int#int#int) /\ p IN ns_cshell c}`))) THEN
    REWRITE_TAC[FST] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "low" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME `(p:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
    ASM_SIMP_TAC[SQRT_POS_LE; REAL_LE_MUL; REAL_POS; SQRT_MUL] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_ARITH_TAC THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= sqrt(&2) /\ sqrt(&2) * sqrt(&2) = &2 /\ norm(vector[&1; &1]:real^2) = sqrt(&2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RSQRT THEN REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_POW_2] THEN MATCH_MP_TAC SQRT_POW_2 THEN REAL_ARITH_TAC;
      REWRITE_TAC[vector_norm; DOT_2; VECTOR_2] THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `sh = \na:num#(int#int#int). {p:real^(3,2)finite_sum | ns69g_n0 g <= FST na /\ p IN ns_cshell c}` THEN
  SUBGOAL_THEN `!na. open ((sh:num#(int#int#int)->real^(3,2)finite_sum->bool) na) /\ sh na SUBSET sh na`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "sh" THEN ASM_SIMP_TAC[NS_PF_COV_SH_OPEN; SUBSET_REFL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`c' / &2`; `&1`] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    USE_THEN "np" (fun th -> MP_TAC(MATCH_MP (SPECL [`n:num`; `p:real^(3,2)finite_sum`] th)
      (CONJ (ASSUME `ns69g_n0 g <= n`) (ASSUME `(p:real^(3,2)finite_sum) IN ns_cshell c`)))) THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`] NS_PF_COV_HFREE_PT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ns_strict_cone; VECTOR_MUL_COMPONENT; VECTOR_2; REAL_MUL_RID; NORM_MUL] THEN
    ABBREV_TAC `q2 = sqrt(&2)` THEN ABBREV_TAC `qS = sqrt(ns_bS n)` THEN
    ABBREV_TAC `r = norm(ns_T0star c (fstcart(p:real^(3,2)finite_sum)))` THEN
    ABBREV_TAC `z = ns_shellw c p` THEN
    SUBGOAL_THEN `&0 < (q2 * qS) / &2 * r` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `c' / &2 * qS * z <= (q2 * qS) / &2 * r` ASSUME_TAC THENL
     [SUBGOAL_THEN `c' * z <= q2 * r` ASSUME_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `r:real` THEN ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(qS / &2) * (c' * z) <= (qS / &2) * (q2 * r)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abs((q2 * qS) / &2 * r) = (q2 * qS) / &2 * r` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`]; ALL_TAC] THEN
    SUBGOAL_THEN `((q2 * qS) / &2 * r) * q2 = (q2 * q2) * qS * r / &2` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`n:num`; `a:int#int#int`; `i:num`; `j:num`] THEN
    MP_TAC(SPECL [`i:num`; `j:num`] NS_PF_COV_MATRIX_INDEX) THEN
    DISCH_THEN(X_CHOOSE_THEN `i':num` (X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONV_RULE(TOP_DEPTH_CONV let_CONV) NS_PF_COV_HFREE_ENTRIES] THEN
    MATCH_MP_TAC NS_PF_COV_ENTRY_SMOOTH THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
    EXISTS_TAC `sh:num#(int#int#int)->real^(3,2)finite_sum->bool` THEN CONJ_TAC THENL
     [EXPAND_TAC "sh" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
    MAP_EVERY EXISTS_TAC
     [`sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
      `\na:num#(int#int#int) p:real^(3,2)finite_sum.
         (sqrt(&2 * ns_bS (FST na)) / &2 * norm(ns_T0star c (fstcart p))) % vector[&1; &1]:real^2`] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `na:num#(int#int#int)` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "sh" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN
      STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(SPECL [`c:ns69ctx`; `FST(na:num#(int#int#int))`; `SND(na:num#(int#int#int))`;
                    `p:real^(3,2)finite_sum`] NS_PF_COV_HFREE_PT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; SIMP_TAC[]];
      EXPAND_TAC "sh" THEN MATCH_MP_TAC NS_PF_COV_CRAMER_WB THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    USE_THEN "np" (fun th -> MP_TAC(MATCH_MP (SPECL [`n:num`; `p:real^(3,2)finite_sum`] th)
      (CONJ (ASSUME `ns69g_n0 g <= n`) (ASSUME `(p:real^(3,2)finite_sum) IN ns_cshell c`)))) THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`] NS_PF_COV_HFREE_PT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[REAL_ABS_NEG] THEN
    SUBGOAL_THEN `&0 < &1 / ns_bS n` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_REFL];
    MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
    EXISTS_TAC `sh:num#(int#int#int)->real^(3,2)finite_sum->bool` THEN CONJ_TAC THENL
     [EXPAND_TAC "sh" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CONV_RULE(TOP_DEPTH_CONV let_CONV) NS_PF_COV_HFREE_ENTRIES] THEN
    MP_TAC(ISPECL [`sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                   `sh:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                   `\na:num#(int#int#int). ns_beps (ns69_h c) (FST na)`;
                   `\na:num#(int#int#int). ns_bS (FST na)`; `\na:num#(int#int#int). ns_shelld c`;
                   `\na:num#(int#int#int) p:real^(3,2)finite_sum. &1`; `&0`;
                   `\na:num#(int#int#int) p:real^(3,2)finite_sum.
                      lift(inv(sqrt(&2 * ns_bS (FST na))) *
                           ((&1 * ns_T0star c (fstcart p)$1 + --(&1) * ns_T0star c (fstcart p)$2) *
                            inv(norm(ns_T0star c (fstcart p)))))`;
                   `\na:num#(int#int#int) p:real^(3,2)finite_sum.
                      lift(inv(sqrt(&2 * ns_bS (FST na))) *
                           ((&1 * ns_T0star c (fstcart p)$1 + &1 * ns_T0star c (fstcart p)$2) *
                            inv(norm(ns_T0star c (fstcart p)))))`;
                   `\na:num#(int#int#int) p:real^(3,2)finite_sum.
                      lift(inv(sqrt(&2 * ns_bS (FST na))) *
                           ((&1 * ns_T0star c (fstcart p)$1 + &1 * ns_T0star c (fstcart p)$2) *
                            inv(norm(ns_T0star c (fstcart p)))))`;
                   `\na:num#(int#int#int) p:real^(3,2)finite_sum.
                      lift(inv(sqrt(&2 * ns_bS (FST na))) *
                           ((--(&1) * ns_T0star c (fstcart p)$1 + &1 * ns_T0star c (fstcart p)$2) *
                            inv(norm(ns_T0star c (fstcart p)))))`] NS_PF_COV_WB_VECTOR4) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "sh" THEN ASM_SIMP_TAC[NS_PF_COV_ENTRY_WB; NS_PF_COV_ENTRY_SMOOTH; NS_PF_COV_SH_SMOOTH] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "shm" (MP_TAC o SPECL [`j:num#(int#int#int)`; `x:real^(3,2)finite_sum`]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[REAL_POS]]);;

(* ========================================================================= *)
(* Fragment f16: smooth zero extension of flat functions.  A map smooth on  *)
(* an open set O whose jets are o(|q - p|) at every point p of an open set  *)
(* U outside O extends by zero to a smooth map on U (induction on the      *)
(* order, all jets at once).  On the lifted shell, jets bounded by          *)
(* C sqrt(zeta) delta^(-b) are flat in that sense (the flat weight beats    *)
(* every inverse power of the edge distance, NS_PF_CLASSES_EDGE_1D).        *)
(* ========================================================================= *)

let NS_PF_COV_FE_EXPAND = prove
 (`!(D:real^M->real^N) h. linear D ==> D h = vsum(1..dimindex(:M)) (\i. h$i % D(basis i))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
  ASM_SIMP_TAC[LINEAR_VSUM_MUL; FINITE_NUMSEG]);;

let NS_PF_COV_FE_DERIV = prove
 (`!(U:real^M->bool) (O:real^M->bool) (f:real^M->real^N) l p.
     open O /\ smooth_map_on O f /\
     (!p e. p IN U /\ ~(p IN O) /\ &0 < e
            ==> ?d. &0 < d /\ !q. q IN O /\ norm(q - p) < d
                                  ==> norm(iterated_partial l f q) <= e * norm(q - p)) /\
     p IN U
     ==> ((\q. if q IN O then iterated_partial l f q else vec 0) has_derivative
          (\h. vsum(1..dimindex(:M))
                 (\i. h$i % (if p IN O then iterated_partial (CONS i l) f p else vec 0)))) (at p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `(p:real^M) IN O` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC `iterated_partial l (f:real^M->real^N)` THEN
    EXISTS_TAC `O:real^M->bool` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `smooth_map_on O (iterated_partial l (f:real^M->real^N))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`O:real^M->bool`; `iterated_partial l (f:real^M->real^N)`]
      SMOOTH_MAP_ON_HAS_DERIVATIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:real^M`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `frechet_derivative (iterated_partial l (f:real^M->real^N)) (at p) =
      (\h. vsum(1..dimindex(:M)) (\i. h$i % iterated_partial (CONS i l) f p))`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[FUN_EQ_THM; iterated_partial; partial_derivative] THEN X_GEN_TAC `h:real^M` THEN
    MATCH_MP_TAC NS_PF_COV_FE_EXPAND THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN
    REWRITE_TAC[differentiable] THEN
    EXISTS_TAC `frechet_derivative (iterated_partial l (f:real^M->real^N)) (at p)` THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VSUM_0; HAS_DERIVATIVE_AT_ALT; LINEAR_ZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:real^M`; `e:real`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN EXISTS_TAC `d:real` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[VECTOR_SUB_RZERO] THENL
   [ASM_MESON_TAC[];
    REWRITE_TAC[NORM_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE]]);;

let NS_PF_COV_FE_CD = prove
 (`!(U:real^M->bool) (O:real^M->bool) (f:real^M->real^N).
     open U /\ open O /\ smooth_map_on O f /\
     (!l p e. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ p IN U /\ ~(p IN O) /\ &0 < e
              ==> ?d. &0 < d /\ !q. q IN O /\ norm(q - p) < d
                                    ==> norm(iterated_partial l f q) <= e * norm(q - p))
     ==> !n l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
               ==> continuously_differentiable n U
                     (\q. if q IN O then iterated_partial l f q else vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l p. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ p IN U
          ==> ((\q. if q IN O then iterated_partial l (f:real^M->real^N) q else vec 0) has_derivative
               (\h. vsum(1..dimindex(:M))
                      (\i. h$i % (if p IN O then iterated_partial (CONS i l) f p else vec 0)))) (at p)`
  (LABEL_TAC "der") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_FE_DERIV THEN EXISTS_TAC `U:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `l:num list` THEN DISCH_TAC THEN REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_0] THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN X_GEN_TAC `p:real^M` THEN DISCH_TAC THEN
    MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN REWRITE_TAC[differentiable] THEN
    EXISTS_TAC `(\h:real^M. vsum(1..dimindex(:M))
                       (\i. h$i % (if p IN O then iterated_partial (CONS i l) (f:real^M->real^N) p
                                   else vec 0)))` THEN
    USE_THEN "der" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_WITHIN_OPEN] THEN
  EXISTS_TAC `\(p:real^M) (h:real^M). vsum(1..dimindex(:M))
                      (\i. h$i % (if p IN O then iterated_partial (CONS i l) (f:real^M->real^N) p
                                  else vec 0))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:real^M` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "der" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `h:real^M` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_VSUM_OPEN THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ALL]);;

let NS_PF_COV_FE = prove
 (`!(U:real^M->bool) (O:real^M->bool) (f:real^M->real^N).
     open U /\ open O /\ smooth_map_on O f /\
     (!l p e. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ p IN U /\ ~(p IN O) /\ &0 < e
              ==> ?d. &0 < d /\ !q. q IN O /\ norm(q - p) < d
                                    ==> norm(iterated_partial l f q) <= e * norm(q - p))
     ==> smooth_map_on U (\q. if q IN O then f q else vec 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`U:real^M->bool`; `O:real^M->bool`; `f:real^M->real^N`] NS_PF_COV_FE_CD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`n:num`; `[]:num list`]) THEN
  REWRITE_TAC[ALL; iterated_partial]);;

print_string "NS_PF_COV_F16A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The lifted shell: flatness of jets bounded by C sqrt(zeta) delta^(-b).    *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_XC_LDOM_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on (ns_ldom h) (\p:real^(3,2)finite_sum. lift(ns_Xc h (fstcart p)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\p:real^(3,2)finite_sum. lift(ns_Xc h (fstcart p))) =
    (\x. lift(ns_Xc h x)) o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_cdom h` THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; NS_PF_CLASSES_OPEN_CDOM; NS_PF_CLASSES_XC_SMOOTH] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_ldom; IN_ELIM_THM];
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; LINEAR_FSTCART]]);;

(* Pointwise Lipschitz bound of the chart coordinate X at a lifted point.     *)
let NS_PF_COV_XC_LIP_AT = prove
 (`!h p:real^(3,2)finite_sum.
     &0 < h /\ h < &1 / &2 /\ p IN ns_ldom h
     ==> ?d L. &0 < d /\ &0 < L /\
               !q. norm(q - p) < d
                   ==> abs(ns_Xc h (fstcart q) - ns_Xc h (fstcart p)) <= L * norm(q - p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_ldom h`; `\p:real^(3,2)finite_sum. lift(ns_Xc h (fstcart p))`]
    SMOOTH_MAP_ON_HAS_DERIVATIVE) THEN
  ASM_SIMP_TAC[NS_PF_COV_XC_LDOM_SMOOTH; NS_PF_CLASSES_OPEN_LDOM] THEN
  DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `D = frechet_derivative (\p:real^(3,2)finite_sum. lift(ns_Xc h (fstcart p))) (at p)` THEN
  REWRITE_TAC[HAS_DERIVATIVE_AT_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `&1`)) THEN REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dd"))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lb")) o
              MATCH_MP LINEAR_BOUNDED_POS) THEN
  MAP_EVERY EXISTS_TAC [`d:real`; `B + &1`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  USE_THEN "dd" (fun th -> MP_TAC(MATCH_MP th (ASSUME `norm(q - p:real^(3,2)finite_sum) < d`))) THEN
  USE_THEN "lb" (MP_TAC o SPEC `q - p:real^(3,2)finite_sum`) THEN
  REWRITE_TAC[REAL_MUL_LID] THEN
  SPEC_TAC(`(D:real^(3,2)finite_sum->real^1) (q - p)`, `v:real^1`) THEN GEN_TAC THEN
  REWRITE_TAC[GSYM LIFT_SUB] THEN
  SPEC_TAC(`ns_Xc h (fstcart(q:real^(3,2)finite_sum)) - ns_Xc h (fstcart(p:real^(3,2)finite_sum))`,
           `t:real`) THEN
  GEN_TAC THEN
  MP_TAC(ISPECL [`lift t`; `v:real^1`] NORM_TRIANGLE_SUB) THEN
  REWRITE_TAC[NORM_LIFT] THEN REAL_ARITH_TAC);;

let NS_PF_COV_DELTA_EDGE_LE = prove
 (`!Xa Xb X. &0 < Xa /\ Xa < X /\ X < Xb
             ==> ns_delta Xa Xb X <= abs(X - Xa) / Xa /\ ns_delta Xa Xb X <= abs(X - Xb) / Xa`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Xa:real`; `Xb:real`; `X:real`] NS_PF_CLASSES_DELTA_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(X / Xa)` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `(X - Xa) / Xa` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_LOG_LE_RATIO THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC];
    TRANS_TAC REAL_LE_TRANS `log(Xb / X)` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `(Xb - X) / X` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_LOG_LE_RATIO THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(Xb - X) / Xa` THEN CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC]]);;

let NS_PF_COV_FLAT_ARITH = prove
 (`!N C0 C W D b e Xa L r t.
     &0 < D /\ &0 <= W /\ &0 < e /\ &0 < Xa /\ &0 < L /\ abs C0 + &1 = C /\
     N <= C0 * W * inv D pow b /\
     (inv D pow (b + 1) * W) * (C * L) < e * Xa /\
     D * Xa <= t /\ t <= L * r
     ==> N <= e * r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= inv D pow b * W` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(C * L) * (inv D pow b * W) <= e * Xa * D` ASSUME_TAC THENL
   [SUBGOAL_THEN `(C * L) * (inv D pow b * W) = D * ((inv D pow (b + 1) * W) * (C * L))`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
      SUBGOAL_THEN `D * inv D = &1` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ]; ALL_TAC] THEN
      SPEC_TAC(`inv D pow b`, `P:real`) THEN SPEC_TAC(`inv D`, `Q:real`) THEN
      REPEAT GEN_TAC THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `e * Xa * D = D * (e * Xa)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `N <= C * (inv D pow b * W)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `C0 * W * inv D pow b` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `C0 * W * inv D pow b = C0 * (inv D pow b * W)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(C * (inv D pow b * W)) * L <= (e * r) * L` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `e * Xa * D` THEN CONJ_TAC THENL
     [UNDISCH_TAC `(C * L) * (inv D pow b * W) <= e * Xa * D` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `e * t` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `e * Xa * D = e * (D * Xa)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      SUBGOAL_THEN `(e * r) * L = e * (L * r)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `C * (inv D pow b * W) <= e * r` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `L:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* Jets bounded by C sqrt(zeta) delta^(-b) on the lifted shell are flat at  *)
(* every point of the lifted chart domain outside the shell.                *)
let NS_PF_COV_SHELL_FLAT = prove
 (`!(c:ns69ctx) (f:real^(3,2)finite_sum->real^N).
     ns69_fixed c /\
     (!l. ALL (\i. 1 <= i /\ i <= 5) l
          ==> ?C b. !q. q IN ns_cshell c
                        ==> norm(iterated_partial l f q) <= C * sqrt(ns_shellw c q) * ns_shelld c q pow b)
     ==> !l p e. ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\
                 p IN ns_ldom (ns69_h c) /\ ~(p IN ns_cshell c) /\ &0 < e
                 ==> ?d. &0 < d /\ !q. q IN ns_cshell c /\ norm(q - p) < d
                                       ==> norm(iterated_partial l f q) <= e * norm(q - p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jb")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `p:real^(3,2)finite_sum`; `e:real`] THEN
  REWRITE_TAC[NS_PF_CLASSES_DIM5] THEN STRIP_TAC THEN
  USE_THEN "jb" (fun th -> MP_TAC(MATCH_MP th (ASSUME `ALL (\i. 1 <= i /\ i <= 5) l`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "bd"))) THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `p:real^(3,2)finite_sum`] NS_PF_COV_XC_LIP_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real` (X_CHOOSE_THEN `L:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lip"))))) THEN
  SUBGOAL_THEN `!q:real^(3,2)finite_sum. q IN ns_cshell c
                 ==> ns69_Xa c < ns_Xc (ns69_h c) (fstcart q) /\
                     ns_Xc (ns69_h c) (fstcart q) < ns69_Xb c`
    (LABEL_TAC "sh") THENL
   [REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `X0 = ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` THEN
  SUBGOAL_THEN `X0 <= ns69_Xa c \/ ns69_Xb c <= X0` ASSUME_TAC THENL
   [UNDISCH_TAC `~((p:real^(3,2)finite_sum) IN ns_cshell c)` THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN EXPAND_TAC "X0" THEN
    REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `X0 < ns69_Xa c` THENL
   [EXISTS_TAC `min d0 ((ns69_Xa c - X0) / L)` THEN REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN STRIP_TAC THEN
    USE_THEN "sh" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(q:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
    USE_THEN "lip" (fun th -> MP_TAC(MATCH_MP th (ASSUME `norm(q - p:real^(3,2)finite_sum) < d0`))) THEN
    SUBGOAL_THEN `L * norm(q - p:real^(3,2)finite_sum) < ns69_Xa c - X0` MP_TAC THENL
     [UNDISCH_TAC `norm(q - p:real^(3,2)finite_sum) < (ns69_Xa c - X0) / L` THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `ns69_Xb c < X0` THENL
   [EXISTS_TAC `min d0 ((X0 - ns69_Xb c) / L)` THEN REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN STRIP_TAC THEN
    USE_THEN "sh" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(q:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
    USE_THEN "lip" (fun th -> MP_TAC(MATCH_MP th (ASSUME `norm(q - p:real^(3,2)finite_sum) < d0`))) THEN
    SUBGOAL_THEN `L * norm(q - p:real^(3,2)finite_sum) < X0 - ns69_Xb c` MP_TAC THENL
     [UNDISCH_TAC `norm(q - p:real^(3,2)finite_sum) < (X0 - ns69_Xb c) / L` THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `X0 = ns69_Xa c \/ X0 = ns69_Xb c` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `C = abs C0 + &1` THEN
  SUBGOAL_THEN `&0 < C` ASSUME_TAC THENL [EXPAND_TAC "C" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < C * L` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`; `b + 1`;
                `(e * ns69_Xa c) / (C * L)`] NS_PF_CLASSES_EDGE_1D) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `eta:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "edge")))] THEN
  EXISTS_TAC `min d0 (eta / L)` THEN REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `q:real^(3,2)finite_sum` THEN STRIP_TAC THEN
  USE_THEN "sh" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(q:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
  STRIP_TAC THEN
  USE_THEN "lip" (fun th -> MP_TAC(MATCH_MP th (ASSUME `norm(q - p:real^(3,2)finite_sum) < d0`))) THEN
  DISCH_TAC THEN
  USE_THEN "bd" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(q:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
  REWRITE_TAC[ns_shellw; ns_shelld] THEN DISCH_TAC THEN
  ABBREV_TAC `X = ns_Xc (ns69_h c) (fstcart(q:real^(3,2)finite_sum))` THEN
  SUBGOAL_THEN `abs(X - X0) < eta` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `L * norm(q - p:real^(3,2)finite_sum)` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `norm(q - p:real^(3,2)finite_sum) < eta / L` THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "edge" (MP_TAC o SPEC `X:real`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(ONCE_REWRITE_RULE
    [MATCH_MP REAL_LT_RDIV_EQ (ASSUME `&0 < C * L`)] th)) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_delta (ns69_Xa c) (ns69_Xb c) X * ns69_Xa c <= abs(X - X0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`ns69_Xa c`; `ns69_Xb c`; `X:real`] NS_PF_COV_DELTA_EDGE_LE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP REAL_LE_RDIV_EQ (ASSUME `&0 < ns69_Xa c`)] THEN
    UNDISCH_TAC `X0 = ns69_Xa c \/ X0 = ns69_Xb c` THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_Xa c`; `ns69_Xb c`; `X:real`] NS_PF_CLASSES_DELTA_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`; `X:real`]
    NS_PF_CLASSES_FLATW_BOUNDS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; STRIP_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_FLAT_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`C0:real`; `C:real`; `sqrt(ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) X)`;
    `ns_delta (ns69_Xa c) (ns69_Xb c) X`; `b:num`; `ns69_Xa c`; `L:real`; `abs(X - X0)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SQRT_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* Smooth zero extension across the shell edges.                            *)
let NS_PF_COV_SHELL_FE = prove
 (`!(c:ns69ctx) (f:real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ smooth_map_on (ns_cshell c) f /\
     (!l. ALL (\i. 1 <= i /\ i <= 5) l
          ==> ?C b. !q. q IN ns_cshell c
                        ==> norm(iterated_partial l f q) <= C * sqrt(ns_shellw c q) * ns_shelld c q pow b)
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\q. if q IN ns_cshell c then f q else vec 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MATCH_MP_TAC NS_PF_COV_FE THEN
  ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_COV_SHELL_FLAT THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_COV_F16_LOADED\n";;

