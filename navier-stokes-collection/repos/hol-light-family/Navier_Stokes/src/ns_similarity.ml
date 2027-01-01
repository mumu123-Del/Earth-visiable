(* ========================================================================= *)
(* Similarity variables of the local construction (paper, Section 4.1,     *)
(* eq. (4.1), Lemma 4.1).  For 0 < h < 1/2 and t < 1 put tau = 1 - t,      *)
(* q = ns_qq h z (the root of q - z^2 q^(2h) = tau), D = 1/2 - h,           *)
(* eta = z q^(-D) and X = r^2 / (2q).  Profiles are maps f of w = (X, eta)  *)
(* and physical fields are z |-> q^b f(X, eta).  The operators T_b and Z_b  *)
(* of (4.2) convert time and axial derivatives of such fields into          *)
(* derivatives of the profile.                                              *)
(* Part 0: definitions and general one-variable calculus helpers.          *)
(* ========================================================================= *)

needs "src/ns_qscale.ml";;
needs "src/ns_vcalc.ml";;

prioritize_real();;

type_invention_error := true;;

let ns_eta = new_definition
 `ns_eta h (z:real^(3,1)finite_sum) = fstcart z$3 * ns_qq h z rpow (--(&1 / &2 - h))`;;

let ns_sim_map = new_definition
 `ns_sim_map h (z:real^(3,1)finite_sum) = vector[ns_XX h z; ns_eta h z]:real^2`;;

let ns_Tb = new_definition
 `ns_Tb h b (f:real^2->real^1) (w:real^2) =
    (--b * drop(f w) + (&1 / &2 - h) * w$2 * drop(partial_derivative 2 f w) +
     w$1 * drop(partial_derivative 1 f w)) / (&1 - &2 * h * w$2 pow 2)`;;

let ns_Zb = new_definition
 `ns_Zb h b (f:real^2->real^1) (w:real^2) =
    (&2 * b * w$2 * drop(f w) + (&1 - w$2 pow 2) * drop(partial_derivative 2 f w) -
     &2 * w$2 * w$1 * drop(partial_derivative 1 f w)) / (&1 - &2 * h * w$2 pow 2)`;;

(* ------------------------------------------------------------------------- *)
(* The chain rule for a positive real function raised to a real power.      *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_RPOW_CHAIN = prove
 (`!(g:real->real) g' x a.
     (g has_real_derivative g') (atreal x) /\ &0 < g x
     ==> ((\x. g x rpow a) has_real_derivative g' * a * g x rpow (a - &1))
         (atreal x)`,
  REPEAT GEN_TAC THEN
  MP_TAC(GEN `f':real` (CONJUNCT2(REWRITE_RULE[FORALL_AND_THM]
    (MATCH_MP HAS_REAL_DERIVATIVE_CHAIN
      (SPEC `a:real` (ONCE_REWRITE_RULE[SWAP_FORALL_THM]
                        HAS_REAL_DERIVATIVE_RPOW)))))) THEN
  DISCH_THEN(MP_TAC o SPECL [`g':real`; `g:real->real`; `x:real`]) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A partial derivative of a differentiable real^1-valued map is the        *)
(* derivative along the coordinate line (adapted from ns_bridge,            *)
(* HAS_REAL_DERIVATIVE_ALONG_LINE, plus uniqueness of derivatives).         *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_LINE_HAS_DERIVATIVE = prove
 (`!(G:real^M->real^1) (z:real^M) v.
     G differentiable (at z)
     ==> ((\s. drop(G(z + s % v))) has_real_derivative
          drop(frechet_derivative G (at z) v)) (atreal (&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FRECHET_DERIVATIVE_WORKS] THEN
  ABBREV_TAC `G' = frechet_derivative (G:real^M->real^1) (at z)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `linear (G':real^M->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[has_derivative]; ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT] THEN
  SUBGOAL_THEN
   `(lift o (\s. drop((G:real^M->real^1)(z + s % v))) o drop) =
    G o (\t:real^1. z + drop t % v)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^1. drop((G':real^M->real^1) v) % x) =
    G' o (\d:real^1. drop d % v)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `x:real^1` THEN
    ASM_SIMP_TAC[LINEAR_CMUL] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN REWRITE_TAC[HAS_DERIVATIVE_LINE_PARAM] THEN
  ASM_REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LZERO; VECTOR_ADD_RID]);;

let NS_SIM_PD_LINE = prove
 (`!(G:real^M->real^1) (z:real^M) i d.
     G differentiable (at z) /\
     ((\s. drop(G(z + s % basis i))) has_real_derivative d) (atreal (&0))
     ==> partial_derivative i G z = lift d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative] THEN
  ONCE_REWRITE_TAC[GSYM LIFT_DROP] THEN AP_TERM_TAC THEN
  REWRITE_TAC[LIFT_DROP] THEN
  MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  EXISTS_TAC `\s. drop((G:real^M->real^1)(z + s % basis i))` THEN
  EXISTS_TAC `&0` THEN ASM_SIMP_TAC[NS_SIM_LINE_HAS_DERIVATIVE]);;

(* ------------------------------------------------------------------------- *)
(* The chain rule along a path s |-> (X s, E s) in the plane.               *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_VECTOR2_BASIS = prove
 (`!a b. vector[a; b]:real^2 = a % basis 1 + b % basis 2`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC);;

let NS_SIM_PATH_CHAIN_2D = prove
 (`!(f:real^2->real^1) (X:real->real) (E:real->real) X' E' s0.
     f differentiable (at (vector[X s0; E s0])) /\
     (X has_real_derivative X') (atreal s0) /\
     (E has_real_derivative E') (atreal s0)
     ==> ((\s. drop(f(vector[X s; E s]))) has_real_derivative
          X' * drop(partial_derivative 1 f (vector[X s0; E s0])) +
          E' * drop(partial_derivative 2 f (vector[X s0; E s0]))) (atreal s0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FRECHET_DERIVATIVE_WORKS] THEN
  REWRITE_TAC[partial_derivative] THEN
  ABBREV_TAC `f' = frechet_derivative (f:real^2->real^1)
                     (at (vector[(X:real->real) s0; (E:real->real) s0]))` THEN
  REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `linear (f':real^2->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[has_derivative]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(lift o (\s. drop((f:real^2->real^1)
                       (vector[(X:real->real) s; (E:real->real) s]))) o drop) =
    f o (\t:real^1. drop((lift o X o drop) t) % basis 1 +
                    drop((lift o E o drop) t) % basis 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP; NS_SIM_VECTOR2_BASIS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^1. ((X':real) * drop((f':real^2->real^1) (basis 1)) +
                 (E':real) * drop(f' (basis 2))) % x) =
    f' o (\d:real^1. drop(X' % d) % basis 1 + drop(E' % d) % basis 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `x:real^1` THEN
    ASM_SIMP_TAC[LINEAR_CMUL; LINEAR_ADD] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; DROP_ADD] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_VMUL_DROP THEN REWRITE_TAC[ETA_AX] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[o_THM; LIFT_DROP; GSYM NS_SIM_VECTOR2_BASIS]]);;

(* ========================================================================= *)
(* Part 1: the derivatives of q (paper, proof of Lemma 4.1).  The map       *)
(* (z, tau) |-> q is smooth on tau > 0 (NS_Q_SMOOTH_2D), so its sections are *)
(* differentiable; differentiating the identity q - z^2 q^(2h) = tau gives  *)
(* q_tau = 1/L and q_z = 2 z q^(2h)/L with L = 1 - 2h z^2 q^(2h-1) > 0.      *)
(* ========================================================================= *)

let NS_SIM_Q_DIFF_2D = prove
 (`!h (w:real^2). &0 < h /\ h < &1 / &2 /\ &0 < w$2
         ==> (\w:real^2. lift(ns_q h (w$1) (w$2))) differentiable (at w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
  ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S; IN_ELIM_THM]);;

let NS_SIM_AFFINE_LINE_DIFF = prove
 (`!(a:real^N) v (t:real^1). (\t. a + drop t % v) differentiable (at t)`,
  MESON_TAC[differentiable; HAS_DERIVATIVE_LINE_PARAM]);;

let NS_SIM_Q_REAL_DIFF_TAU = prove
 (`!h z tau. &0 < h /\ h < &1 / &2 /\ &0 < tau
             ==> (\s. ns_q h z s) real_differentiable (atreal tau)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_DIFFERENTIABLE_AT] THEN
  SUBGOAL_THEN
   `(lift o (\s. ns_q h z s) o drop) =
    (\w:real^2. lift(ns_q h (w$1) (w$2))) o
    (\t:real^1. z % basis 1 + drop t % basis 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; GSYM NS_SIM_VECTOR2_BASIS; VECTOR_2];
    ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
  REWRITE_TAC[NS_SIM_AFFINE_LINE_DIFF] THEN
  REWRITE_TAC[GSYM NS_SIM_VECTOR2_BASIS; LIFT_DROP] THEN
  MATCH_MP_TAC NS_SIM_Q_DIFF_2D THEN ASM_REWRITE_TAC[VECTOR_2]);;

let NS_SIM_Q_REAL_DIFF_Z = prove
 (`!h z tau. &0 < h /\ h < &1 / &2 /\ &0 < tau
             ==> (\y. ns_q h y tau) real_differentiable (atreal z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_DIFFERENTIABLE_AT] THEN
  SUBGOAL_THEN
   `(lift o (\y. ns_q h y tau) o drop) =
    (\w:real^2. lift(ns_q h (w$1) (w$2))) o
    (\t:real^1. tau % basis 2 + drop t % basis 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN
    ONCE_REWRITE_TAC[VECTOR_ADD_SYM] THEN
    REWRITE_TAC[GSYM NS_SIM_VECTOR2_BASIS; VECTOR_2];
    ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
  REWRITE_TAC[NS_SIM_AFFINE_LINE_DIFF] THEN
  ONCE_REWRITE_TAC[VECTOR_ADD_SYM] THEN
  REWRITE_TAC[GSYM NS_SIM_VECTOR2_BASIS; LIFT_DROP] THEN
  MATCH_MP_TAC NS_SIM_Q_DIFF_2D THEN ASM_REWRITE_TAC[VECTOR_2]);;

(* ------------------------------------------------------------------------- *)
(* The Jacobian factor L is positive at the root.                           *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_L_POS = prove
 (`!h y. &0 < h /\ h < &1 / &2 /\ &0 <= y /\ y < &1
         ==> &0 < &1 - &2 * h * y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `h * y <= h * &1` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_SIM_Q_RATIO_BOUNDS = prove
 (`!h z tau. &0 < h /\ h < &1 / &2 /\ &0 < tau
             ==> &0 <= z pow 2 * ns_q h z tau rpow (&2 * h - &1) /\
                 z pow 2 * ns_q h z tau rpow (&2 * h - &1) < &1`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN
    MP_TAC(SPECL [`h:real`; `z:real`; `tau:real`] NS_Q_ROOT) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MP_TAC(SPECL [`h:real`; `z:real`; `tau:real`] NS_Q_LOWER) THEN
    ASM_SIMP_TAC[]]);;

let NS_SIM_Q_L_POS = prove
 (`!h z tau. &0 < h /\ h < &1 / &2 /\ &0 < tau
             ==> &0 < &1 - &2 * h * z pow 2 * ns_q h z tau rpow (&2 * h - &1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_L_POS THEN
  ASM_SIMP_TAC[NS_SIM_Q_RATIO_BOUNDS]);;

(* ------------------------------------------------------------------------- *)
(* Implicit differentiation.                                                 *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_ARITH_TAU = prove
 (`!g z h y. ~(&1 - &2 * h * z pow 2 * y = &0) /\
             g - z pow 2 * (g * (&2 * h) * y) = &1
             ==> g = inv(&1 - &2 * h * z pow 2 * y)`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD);;

let NS_SIM_ARITH_Z = prove
 (`!g z h y w. ~(&1 - &2 * h * z pow 2 * y = &0) /\
               g - (z pow 2 * (g * (&2 * h) * y) + (&2 * z) * w) = &0
               ==> g = (&2 * z * w) / (&1 - &2 * h * z pow 2 * y)`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD);;

let NS_Q_DERIV_TAU = prove
 (`!h z tau. &0 < h /\ h < &1 / &2 /\ &0 < tau
    ==> ((\s. ns_q h z s) has_real_derivative
           inv(&1 - &2 * h * z pow 2 * ns_q h z tau rpow (&2 * h - &1))) (atreal tau)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real`; `tau:real`] NS_SIM_Q_REAL_DIFF_TAU) THEN
  ASM_REWRITE_TAC[real_differentiable] THEN
  DISCH_THEN(X_CHOOSE_TAC `g':real`) THEN
  SUBGOAL_THEN `&0 < ns_q h z tau` ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `z:real`; `tau:real`] NS_Q_ROOT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. ns_q h z s - z pow 2 * ns_q h z s rpow (&2 * h)) has_real_derivative
     g' - z pow 2 * (g' * (&2 * h) * ns_q h z tau rpow (&2 * h - &1)))
    (atreal tau)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s. ns_q h z s`; `g':real`; `tau:real`; `&2 * h`]
                  NS_SIM_RPOW_CHAIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\s. ns_q h z s rpow (&2 * h)`;
                   `g' * (&2 * h) * ns_q h z tau rpow (&2 * h - &1)`;
                   `z pow 2`; `tau:real`] HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\s. ns_q h z s`; `g':real`;
                   `\s. z pow 2 * ns_q h z s rpow (&2 * h)`;
                   `z pow 2 * g' * (&2 * h) * ns_q h z tau rpow (&2 * h - &1)`;
                   `atreal tau`] HAS_REAL_DERIVATIVE_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. ns_q h z s - z pow 2 * ns_q h z s rpow (&2 * h)) has_real_derivative
     &1) (atreal tau)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\s:real. s`; `tau:real`] THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`h:real`; `z:real`; `s:real`] NS_Q_ROOT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g' = inv(&1 - &2 * h * z pow 2 * ns_q h z tau rpow (&2 * h - &1))`
  (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC NS_SIM_ARITH_TAU THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
      MATCH_MP_TAC NS_SIM_Q_L_POS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
      EXISTS_TAC `\s. ns_q h z s - z pow 2 * ns_q h z s rpow (&2 * h)` THEN
      EXISTS_TAC `tau:real` THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

let NS_Q_DERIV_Z = prove
 (`!h z tau. &0 < h /\ h < &1 / &2 /\ &0 < tau
    ==> ((\y. ns_q h y tau) has_real_derivative
           (&2 * z * ns_q h z tau rpow (&2 * h)) /
           (&1 - &2 * h * z pow 2 * ns_q h z tau rpow (&2 * h - &1))) (atreal z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real`; `tau:real`] NS_SIM_Q_REAL_DIFF_Z) THEN
  ASM_REWRITE_TAC[real_differentiable] THEN
  DISCH_THEN(X_CHOOSE_TAC `g':real`) THEN
  SUBGOAL_THEN `&0 < ns_q h z tau` ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `z:real`; `tau:real`] NS_Q_ROOT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\y. ns_q h y tau - y pow 2 * ns_q h y tau rpow (&2 * h)) has_real_derivative
     g' - (z pow 2 * (g' * (&2 * h) * ns_q h z tau rpow (&2 * h - &1)) +
           (&2 * z) * ns_q h z tau rpow (&2 * h)))
    (atreal z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\y. ns_q h y tau`; `g':real`; `z:real`; `&2 * h`]
                  NS_SIM_RPOW_CHAIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\y:real. y pow 2`; `&2 * z`;
                   `\y. ns_q h y tau rpow (&2 * h)`;
                   `g' * (&2 * h) * ns_q h z tau rpow (&2 * h - &1)`;
                   `z:real`] HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
    ASM_REWRITE_TAC[NS_QSCALE_HAS_REAL_DERIVATIVE_SQUARE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\y. ns_q h y tau`; `g':real`;
                   `\y. y pow 2 * ns_q h y tau rpow (&2 * h)`;
                   `z pow 2 * g' * (&2 * h) * ns_q h z tau rpow (&2 * h - &1) +
                    (&2 * z) * ns_q h z tau rpow (&2 * h)`;
                   `atreal z`] HAS_REAL_DERIVATIVE_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\y. ns_q h y tau - y pow 2 * ns_q h y tau rpow (&2 * h)) has_real_derivative
     &0) (atreal z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\y:real. (tau:real)`; `&1`] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_LT_01] THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`h:real`; `y:real`; `tau:real`] NS_Q_ROOT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g' = (&2 * z * ns_q h z tau rpow (&2 * h)) /
         (&1 - &2 * h * z pow 2 * ns_q h z tau rpow (&2 * h - &1))`
  (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC NS_SIM_ARITH_Z THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
      MATCH_MP_TAC NS_SIM_Q_L_POS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
      EXISTS_TAC `\y. ns_q h y tau - y pow 2 * ns_q h y tau rpow (&2 * h)` THEN
      EXISTS_TAC `z:real` THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Part 2: smoothness of the similarity map z |-> (X, eta) on t < 1, the    *)
(* bounds |eta| < 1 and X >= 0, and smoothness of the physical fields       *)
(* z |-> q^b f(X, eta) on the open set where (X, eta) lies in V.            *)
(* ========================================================================= *)

let NS_SIM_SPACE_COORD_SMOOTH = prove
 (`!s k. open s ==> smooth_map_on s (\z:real^(3,1)finite_sum. lift(fstcart z$k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
  ASM_REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL]);;

let NS_SIM_QQ_POS = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1 ==> &0 < ns_qq h z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_qq] THEN
  MP_TAC(SPECL [`h:real`; `fstcart(z:real^(3,1)finite_sum)$3`;
                `&1 - drop(sndcart(z:real^(3,1)finite_sum))`] NS_Q_ROOT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

let NS_SIM_RR2_SMOOTH = prove
 (`!s. open s ==> smooth_map_on s (\z:real^(3,1)finite_sum. lift(ns_rr2 z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rr2] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                 `\z:real^(3,1)finite_sum. lift(fstcart z$1 pow 2)`;
                 `\z:real^(3,1)finite_sum. lift(fstcart z$2 pow 2)`]
         SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                   `\z:real^(3,1)finite_sum. lift(fstcart z$1)`; `2`]
           SMOOTH_MAP_ON_LIFT_POW);
    MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                   `\z:real^(3,1)finite_sum. lift(fstcart z$2)`; `2`]
           SMOOTH_MAP_ON_LIFT_POW)] THEN
  ASM_SIMP_TAC[LIFT_DROP; NS_SIM_SPACE_COORD_SMOOTH]);;

let NS_SIM_XX_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                         (\z. lift(ns_XX h z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_XX] THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                 `\z:real^(3,1)finite_sum. lift(ns_rr2 z)`;
                 `\z:real^(3,1)finite_sum. lift(&2 * ns_qq h z)`]
         SMOOTH_MAP_ON_LIFT_DIV) THEN
  REWRITE_TAC[LIFT_DROP; NS_QSCALE_OPEN_TIME] THEN DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[NS_SIM_RR2_SMOOTH; NS_QSCALE_OPEN_TIME] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`; `&2`;
                   `\z:real^(3,1)finite_sum. lift(ns_qq h z)`]
           SMOOTH_MAP_ON_LIFT_CMUL) THEN
    ASM_SIMP_TAC[LIFT_DROP; NS_QSCALE_OPEN_TIME; NS_QQ_SMOOTH];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `y:real^(3,1)finite_sum` THEN
    DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(&2 * x = &0)`) THEN
    MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]]);;

let NS_SIM_QQ_RPOW_SMOOTH = prove
 (`!h a. &0 < h /\ h < &1 / &2
         ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                           (\z. lift(ns_qq h z rpow a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                 `\z:real^(3,1)finite_sum. lift(ns_qq h z)`; `a:real`]
         SMOOTH_MAP_ON_LIFT_RPOW) THEN
  ASM_SIMP_TAC[LIFT_DROP; NS_QSCALE_OPEN_TIME; NS_QQ_SMOOTH] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]);;

let NS_SIM_ETA_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                         (\z. lift(ns_eta h z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_eta] THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                 `\z:real^(3,1)finite_sum. lift(fstcart z$3)`;
                 `\z:real^(3,1)finite_sum. lift(ns_qq h z rpow (--(&1 / &2 - h)))`]
         SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_SIMP_TAC[LIFT_DROP; NS_QSCALE_OPEN_TIME; NS_SIM_SPACE_COORD_SMOOTH;
               NS_SIM_QQ_RPOW_SMOOTH]);;

let NS_SIM_MAP_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
      ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_sim_map h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                 `ns_sim_map h`] SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[NS_QSCALE_OPEN_TIME] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; ns_sim_map; VECTOR_2] THEN
  ASM_SIMP_TAC[NS_SIM_XX_SMOOTH; NS_SIM_ETA_SMOOTH]);;

(* ------------------------------------------------------------------------- *)
(* eta^2 = z^2 q^(2h-1) < 1 and X >= 0.                                      *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_RPOW_D_SQ = prove
 (`!h q. &0 < q ==> (q rpow (--(&1 / &2 - h))) pow 2 = q rpow (&2 * h - &1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RPOW_POW] THEN
  ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

let NS_SIM_ETA_SQ = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> ns_eta h z pow 2 = fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_eta; REAL_POW_MUL] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC NS_SIM_RPOW_D_SQ THEN
  MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]);;

let NS_SIM_ETA_SQ_LT = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> ns_eta h z pow 2 < &1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_SIM_ETA_SQ] THEN REWRITE_TAC[ns_qq] THEN
  MP_TAC(SPECL [`h:real`; `fstcart(z:real^(3,1)finite_sum)$3`;
                `&1 - drop(sndcart(z:real^(3,1)finite_sum))`] NS_Q_LOWER) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

let NS_SIM_XX_POS = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1 ==> &0 <= ns_XX h z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_XX; ns_rr2] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> &0 <= &2 * x`) THEN
    MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]]);;

let NS_SIM_ETA_X_BOUNDS = prove
 (`!h (z:real^(3,1)finite_sum). &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
      ==> abs(ns_eta h z) < &1 /\ &0 <= ns_XX h z`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[GSYM ABS_SQUARE_LT_1] THEN MATCH_MP_TAC NS_SIM_ETA_SQ_LT;
    MATCH_MP_TAC NS_SIM_XX_POS] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of the physical fields q^b f(X, eta).                          *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_OPEN_DOMAIN = prove
 (`!h V. &0 < h /\ h < &1 / &2 /\ open V
         ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                                            ns_sim_map h z IN V}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_sim_map h`;
                 `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                 `V:real^2->bool`] CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; NS_SIM_MAP_SMOOTH; SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
  REWRITE_TAC[IN_ELIM_THM]);;

let NS_SIM_PROFILE_SMOOTH = prove
 (`!h b V (f:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V f
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                                                 ns_sim_map h z IN V}
                       (\z. lift(ns_qq h z rpow b * drop(f(ns_sim_map h z))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `W = {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                                            ns_sim_map h z IN V}` THEN
  SUBGOAL_THEN `open (W:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC NS_SIM_OPEN_DOMAIN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `W SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`W:real^(3,1)finite_sum->bool`;
                 `\z:real^(3,1)finite_sum. lift(ns_qq h z rpow b)`;
                 `(f:real^2->real^1) o ns_sim_map h`] SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_SIMP_TAC[NS_SIM_QQ_RPOW_SMOOTH];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_SIMP_TAC[NS_SIM_MAP_SMOOTH]]);;

(* ========================================================================= *)
(* Part 3: derivatives along the coordinate lines s |-> z + s e_i of q, of  *)
(* r^2 and z, and hence of X = r^2/(2q) and eta = z q^(-D).                  *)
(* ========================================================================= *)

(* Space-time basis vectors (copied from ns_scaling, NS_SCALING_BASIS_SPACE *)
(* and NS_SCALING_BASIS_TIME, renamed).                                      *)
let NS_SIM_BASIS_SPACE = prove
 (`!k. 1 <= k /\ k <= 3
       ==> fstcart(basis k:real^(3,1)finite_sum) = basis k /\
           sndcart(basis k:real^(3,1)finite_sum) = vec 0`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; DIMINDEX_1; FSTCART_COMPONENT; SNDCART_COMPONENT;
           VEC_COMPONENT] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BASIS_COMPONENT; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1;
               ARITH_RULE `i <= 3 ==> i <= 3 + 1`;
               ARITH_RULE `1 <= i ==> 1 <= i + 3`;
               ARITH_RULE `i <= 1 ==> i + 3 <= 3 + 1`] THEN
  ASM_ARITH_TAC);;

let NS_SIM_BASIS_TIME = prove
 (`fstcart(basis 4:real^(3,1)finite_sum) = vec 0 /\
   sndcart(basis 4:real^(3,1)finite_sum) = lift(&1)`,
  SIMP_TAC[CART_EQ; DIMINDEX_3; DIMINDEX_1; FSTCART_COMPONENT; SNDCART_COMPONENT;
           VEC_COMPONENT; FORALL_1; GSYM drop; LIFT_DROP] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BASIS_COMPONENT; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1;
               ARITH_RULE `i <= 3 ==> i <= 4`; ARITH] THEN
  ASM_ARITH_TAC);;

(* The coordinates of the points z + s e_k.                                  *)
let NS_SIM_LINE_SPACE_SND = prove
 (`!(z:real^(3,1)finite_sum) s k.
     1 <= k /\ k <= 3 ==> sndcart(z + s % basis k) = sndcart z`,
  SIMP_TAC[SNDCART_ADD; SNDCART_CMUL; NS_SIM_BASIS_SPACE; VECTOR_MUL_RZERO;
           VECTOR_ADD_RID]);;

let NS_SIM_LINE_SPACE = prove
 (`!(z:real^(3,1)finite_sum) s k j.
     1 <= k /\ k <= 3 /\ 1 <= j /\ j <= 3
     ==> fstcart(z + s % basis k)$j =
         fstcart z$j + (if j = k then s else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FSTCART_ADD; FSTCART_CMUL; NS_SIM_BASIS_SPACE;
               VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
               DIMINDEX_3] THEN
  COND_CASES_TAC THEN REAL_ARITH_TAC);;

let NS_SIM_LINE_TIME = prove
 (`!(z:real^(3,1)finite_sum) s.
     fstcart(z + s % basis 4) = fstcart z /\
     drop(sndcart(z + s % basis 4)) = drop(sndcart z) + s`,
  REWRITE_TAC[FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL;
              NS_SIM_BASIS_TIME; VECTOR_MUL_RZERO; VECTOR_ADD_RID;
              DROP_ADD; DROP_CMUL; LIFT_DROP; REAL_MUL_RID]);;

(* Explicit forms of q, r^2 and z along the four coordinate lines.          *)
let NS_SIM_LINE_FORMS = prove
 (`!h (z:real^(3,1)finite_sum) s.
     (ns_qq h (z + s % basis 1) = ns_qq h z /\
      ns_rr2 (z + s % basis 1) = (fstcart z$1 + s) pow 2 + fstcart z$2 pow 2 /\
      fstcart(z + s % basis 1)$3 = fstcart z$3) /\
     (ns_qq h (z + s % basis 2) = ns_qq h z /\
      ns_rr2 (z + s % basis 2) = fstcart z$1 pow 2 + (fstcart z$2 + s) pow 2 /\
      fstcart(z + s % basis 2)$3 = fstcart z$3) /\
     (ns_qq h (z + s % basis 3) =
        ns_q h (fstcart z$3 + s) (&1 - drop(sndcart z)) /\
      ns_rr2 (z + s % basis 3) = ns_rr2 z /\
      fstcart(z + s % basis 3)$3 = fstcart z$3 + s) /\
     (ns_qq h (z + s % basis 4) =
        ns_q h (fstcart z$3) (&1 - (drop(sndcart z) + s)) /\
      ns_rr2 (z + s % basis 4) = ns_rr2 z /\
      fstcart(z + s % basis 4)$3 = fstcart z$3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_qq; ns_rr2; NS_SIM_LINE_TIME] THEN
  SIMP_TAC[NS_SIM_LINE_SPACE; NS_SIM_LINE_SPACE_SND; ARITH; REAL_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* One-variable derivatives along a line.                                    *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_AFFINE_COMPOSE = prove
 (`!(g:real->real) g' a c.
     (g has_real_derivative g') (atreal a)
     ==> ((\s. g(a + c * s)) has_real_derivative g' * c) (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\s:real. a + c * s`; `g:real->real`; `c:real`; `g':real`;
                 `&0`] REAL_DIFF_CHAIN_ATREAL) THEN
  REWRITE_TAC[o_DEF; REAL_MUL_RZERO; REAL_ADD_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REAL_DIFF_TAC THEN REAL_ARITH_TAC);;

(* The Jacobian factor at the point z.                                       *)
let NS_SIM_QQ_ROOT = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> &0 < ns_qq h z /\
         ns_qq h z - fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h) =
         &1 - drop(sndcart z) /\
         &0 < &1 - &2 * h * fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_qq] THEN
  SUBGOAL_THEN `&0 < &1 - drop(sndcart(z:real^(3,1)finite_sum))` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_Q_ROOT; NS_SIM_Q_L_POS]);;

let NS_SIM_QQ_LINE_TIME = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> ((\s. ns_qq h (z + s % basis 4)) has_real_derivative
          --inv(&1 - &2 * h * fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1)))
         (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s. ns_qq h ((z:real^(3,1)finite_sum) + s % basis 4)) =
    (\s. (\tau. ns_q h (fstcart z$3) tau) ((&1 - drop(sndcart z)) + --(&1) * s))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NS_SIM_LINE_FORMS] THEN GEN_TAC THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\tau. ns_q h (fstcart(z:real^(3,1)finite_sum)$3) tau`;
                 `inv(&1 - &2 * h * fstcart(z:real^(3,1)finite_sum)$3 pow 2 *
                       ns_qq h z rpow (&2 * h - &1))`;
                 `&1 - drop(sndcart(z:real^(3,1)finite_sum))`; `--(&1)`]
         NS_SIM_AFFINE_COMPOSE) THEN
  REWRITE_TAC[REAL_MUL_RNEG; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[ns_qq] THEN MATCH_MP_TAC NS_Q_DERIV_TAU THEN ASM_REAL_ARITH_TAC);;

let NS_SIM_QQ_LINE_Z = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> ((\s. ns_qq h (z + s % basis 3)) has_real_derivative
          (&2 * fstcart z$3 * ns_qq h z rpow (&2 * h)) /
          (&1 - &2 * h * fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1)))
         (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s. ns_qq h ((z:real^(3,1)finite_sum) + s % basis 3)) =
    (\s. (\y. ns_q h y (&1 - drop(sndcart z))) (fstcart z$3 + &1 * s))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NS_SIM_LINE_FORMS; REAL_MUL_LID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y. ns_q h y (&1 - drop(sndcart(z:real^(3,1)finite_sum)))`;
                 `(&2 * fstcart(z:real^(3,1)finite_sum)$3 * ns_qq h z rpow (&2 * h)) /
                  (&1 - &2 * h * fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1))`;
                 `fstcart(z:real^(3,1)finite_sum)$3`; `&1`]
         NS_SIM_AFFINE_COMPOSE) THEN
  REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[ns_qq] THEN MATCH_MP_TAC NS_Q_DERIV_Z THEN ASM_REAL_ARITH_TAC);;

let NS_SIM_QQ_LINE_X = prove
 (`!h (z:real^(3,1)finite_sum) k.
     k = 1 \/ k = 2
     ==> ((\s. ns_qq h (z + s % basis k)) has_real_derivative &0) (atreal (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[NS_SIM_LINE_FORMS; HAS_REAL_DERIVATIVE_CONST]);;

(* ------------------------------------------------------------------------- *)
(* X and eta along a line, from the derivatives of q, r^2 and z.             *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_LINE_XX = prove
 (`!h (z:real^(3,1)finite_sum) v q' R'.
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1 /\
     ((\s. ns_qq h (z + s % v)) has_real_derivative q') (atreal (&0)) /\
     ((\s. ns_rr2 (z + s % v)) has_real_derivative R') (atreal (&0))
     ==> ((\s. ns_XX h (z + s % v)) has_real_derivative
          (R' * (&2 * ns_qq h z) - ns_rr2 z * (&2 * q')) / (&2 * ns_qq h z) pow 2)
         (atreal (&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_XX] THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. ns_qq h ((z:real^(3,1)finite_sum) + s % v)`; `q':real`;
                 `&2`; `&0`] HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\s. ns_rr2 ((z:real^(3,1)finite_sum) + s % v)`; `R':real`;
                 `\s. &2 * ns_qq h ((z:real^(3,1)finite_sum) + s % v)`;
                 `&2 * q'`; `&0`] HAS_REAL_DERIVATIVE_DIV_ATREAL) THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[]]);;

let NS_SIM_LINE_ETA = prove
 (`!h (z:real^(3,1)finite_sum) v q' c.
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1 /\
     ((\s. ns_qq h (z + s % v)) has_real_derivative q') (atreal (&0)) /\
     ((\s. fstcart(z + s % v)$3) has_real_derivative c) (atreal (&0))
     ==> ((\s. ns_eta h (z + s % v)) has_real_derivative
          fstcart z$3 * (q' * --(&1 / &2 - h) *
                         ns_qq h z rpow (--(&1 / &2 - h) - &1)) +
          c * ns_qq h z rpow (--(&1 / &2 - h)))
         (atreal (&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_eta] THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. ns_qq h ((z:real^(3,1)finite_sum) + s % v)`; `q':real`;
                 `&0`; `--(&1 / &2 - h)`] NS_SIM_RPOW_CHAIN) THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\s. fstcart((z:real^(3,1)finite_sum) + s % v)$3`; `c:real`;
                 `\s. ns_qq h ((z:real^(3,1)finite_sum) + s % v) rpow
                      (--(&1 / &2 - h))`;
                 `q' * --(&1 / &2 - h) * ns_qq h z rpow (--(&1 / &2 - h) - &1)`;
                 `&0`] HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID]);;

(* ========================================================================= *)
(* Part 4: Lemma 4.1.  A partial derivative of z |-> q^b f(X, eta) along a  *)
(* coordinate line is computed from the line derivatives of q, X and eta    *)
(* (NS_SIM_PD_GENERIC); the three identities then follow by algebra with   *)
(* eta^2 = z^2 q^(2h-1), L = 1 - 2h eta^2 and L - 2D eta^2 = 1 - eta^2.     *)
(* ========================================================================= *)

let NS_SIM_PD_GENERIC = prove
 (`!h b V (f:real^2->real^1) (z:real^(3,1)finite_sum) i q' X' E'.
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V f /\
     drop(sndcart z) < &1 /\ ns_sim_map h z IN V /\
     ((\s. ns_qq h (z + s % basis i)) has_real_derivative q') (atreal (&0)) /\
     ((\s. ns_XX h (z + s % basis i)) has_real_derivative X') (atreal (&0)) /\
     ((\s. ns_eta h (z + s % basis i)) has_real_derivative E') (atreal (&0))
     ==> partial_derivative i
           (\z. lift(ns_qq h z rpow b * drop(f(ns_sim_map h z)))) z =
         lift(ns_qq h z rpow b *
              (X' * drop(partial_derivative 1 f (ns_sim_map h z)) +
               E' * drop(partial_derivative 2 f (ns_sim_map h z))) +
              (q' * b * ns_qq h z rpow (b - &1)) * drop(f(ns_sim_map h z)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                                          ns_sim_map h z IN V}` THEN
    ASM_SIMP_TAC[NS_SIM_OPEN_DOMAIN; NS_SIM_PROFILE_SMOOTH; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^2->real^1) differentiable (at (ns_sim_map h z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. ns_qq h ((z:real^(3,1)finite_sum) + s % basis i)`;
                 `q':real`; `&0`; `b:real`] NS_SIM_RPOW_CHAIN) THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real^1`;
                 `\s. ns_XX h ((z:real^(3,1)finite_sum) + s % basis i)`;
                 `\s. ns_eta h ((z:real^(3,1)finite_sum) + s % basis i)`;
                 `X':real`; `E':real`; `&0`] NS_SIM_PATH_CHAIN_2D) THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID; GSYM ns_sim_map] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\s. ns_qq h ((z:real^(3,1)finite_sum) + s % basis i) rpow b`;
    `q' * b * ns_qq h z rpow (b - &1)`;
    `\s. drop((f:real^2->real^1)
               (ns_sim_map h ((z:real^(3,1)finite_sum) + s % basis i)))`;
    `X' * drop(partial_derivative 1 (f:real^2->real^1) (ns_sim_map h z)) +
     E' * drop(partial_derivative 2 f (ns_sim_map h z))`;
    `&0`] HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID; LIFT_DROP] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `((\s. drop((f:real^2->real^1)
                 (vector[ns_XX h ((z:real^(3,1)finite_sum) + s % basis i);
                         ns_eta h (z + s % basis i)]))) has_real_derivative
       X' * drop(partial_derivative 1 f (ns_sim_map h z)) +
       E' * drop(partial_derivative 2 f (ns_sim_map h z))) (atreal (&0))` THEN
    REWRITE_TAC[GSYM ns_sim_map];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* rpow identities used in the algebra (q > 0).                              *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_RPOW_SUC = prove
 (`!q b. &0 < q ==> q rpow b = q rpow (b - &1) * q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:real`; `b - &1`; `&1`] RPOW_ADD) THEN
  ASM_REWRITE_TAC[REAL_SUB_ADD; RPOW_POW; REAL_POW_1]);;

let NS_SIM_RPOW_PRED = prove
 (`!q a. &0 < q ==> q rpow (a - &1) = q rpow a / q`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1]);;

let NS_SIM_RPOW_2H = prove
 (`!h q. &0 < q ==> q rpow (&2 * h) = q * (q rpow (--(&1 / &2 - h))) pow 2`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_SIM_RPOW_D_SQ] THEN
  MP_TAC(ISPECL [`q:real`; `&1`; `&2 * h - &1`] RPOW_ADD) THEN
  ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_SIM_RPOW_BD = prove
 (`!h q b. &0 < q
           ==> q rpow (b - (&1 / &2 - h)) = q rpow b * q rpow (--(&1 / &2 - h))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Horizontal derivatives: d_i (q^b f) = q^(b-1) x_i f_X (i = 1, 2).         *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_RR2_LINE_X = prove
 (`!(z:real^(3,1)finite_sum) i.
     i = 1 \/ i = 2
     ==> ((\s. ns_rr2 (z + s % basis i)) has_real_derivative &2 * fstcart z$i)
         (atreal (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[NS_SIM_LINE_FORMS] THEN
  REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC);;

let NS_SIM_Z3_LINE_X = prove
 (`!(z:real^(3,1)finite_sum) i.
     i = 1 \/ i = 2
     ==> ((\s. fstcart(z + s % basis i)$3) has_real_derivative &0) (atreal (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[NS_SIM_LINE_FORMS; HAS_REAL_DERIVATIVE_CONST]);;

let NS_SIM_PROFILE_DX = prove
 (`!h b V (f:real^2->real^1) (z:real^(3,1)finite_sum) i.
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V f /\
     drop(sndcart z) < &1 /\ ns_sim_map h z IN V /\ (i = 1 \/ i = 2)
     ==> partial_derivative i (\z. lift(ns_qq h z rpow b * drop(f(ns_sim_map h z)))) z =
         lift(ns_qq h z rpow (b - &1) * fstcart z$i * drop(partial_derivative 1 f (ns_sim_map h z)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. ns_qq h ((z:real^(3,1)finite_sum) + s % basis i)) has_real_derivative &0)
    (atreal (&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_QQ_LINE_X THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`; `basis i:real^(3,1)finite_sum`;
                 `&0`; `&2 * fstcart(z:real^(3,1)finite_sum)$i`] NS_SIM_LINE_XX) THEN
  ASM_SIMP_TAC[NS_SIM_RR2_LINE_X] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`; `basis i:real^(3,1)finite_sum`;
                 `&0`; `&0`] NS_SIM_LINE_ETA) THEN
  ASM_SIMP_TAC[NS_SIM_Z3_LINE_X] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `V:real^2->bool`; `f:real^2->real^1`;
                 `z:real^(3,1)finite_sum`; `i:num`; `&0`;
                 `((&2 * fstcart(z:real^(3,1)finite_sum)$i) * (&2 * ns_qq h z) -
                   ns_rr2 z * (&2 * &0)) / (&2 * ns_qq h z) pow 2`;
                 `fstcart(z:real^(3,1)finite_sum)$3 *
                  (&0 * --(&1 / &2 - h) * ns_qq h z rpow (--(&1 / &2 - h) - &1)) +
                  &0 * ns_qq h z rpow (--(&1 / &2 - h))`] NS_SIM_PD_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`ns_qq h z`; `b:real`] NS_SIM_RPOW_SUC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `&0 < ns_qq h z` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Time derivative: d_t (q^b f) = q^(b-1) T_b f.                             *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_MAP_COMPONENTS = prove
 (`!h (z:real^(3,1)finite_sum).
     ns_sim_map h z$1 = ns_XX h z /\ ns_sim_map h z$2 = ns_eta h z`,
  REWRITE_TAC[ns_sim_map; VECTOR_2]);;

let NS_SIM_LINE_CONST_TIME = prove
 (`!(z:real^(3,1)finite_sum).
     ((\s. ns_rr2 (z + s % basis 4)) has_real_derivative &0) (atreal (&0)) /\
     ((\s. fstcart(z + s % basis 4)$3) has_real_derivative &0) (atreal (&0))`,
  REWRITE_TAC[NS_SIM_LINE_FORMS; HAS_REAL_DERIVATIVE_CONST]);;

let NS_SIM_PROFILE_DT = prove
 (`!h b V (f:real^2->real^1) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V f /\
     drop(sndcart z) < &1 /\ ns_sim_map h z IN V
     ==> partial_derivative 4 (\z. lift(ns_qq h z rpow b * drop(f(ns_sim_map h z)))) z =
         lift(ns_qq h z rpow (b - &1) * ns_Tb h b f (ns_sim_map h z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_QQ_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_QQ_LINE_TIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`; `basis 4:real^(3,1)finite_sum`;
                 `--inv(&1 - &2 * h * fstcart(z:real^(3,1)finite_sum)$3 pow 2 *
                        ns_qq h z rpow (&2 * h - &1))`;
                 `&0`] NS_SIM_LINE_XX) THEN
  ASM_REWRITE_TAC[NS_SIM_LINE_CONST_TIME] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`; `basis 4:real^(3,1)finite_sum`;
                 `--inv(&1 - &2 * h * fstcart(z:real^(3,1)finite_sum)$3 pow 2 *
                        ns_qq h z rpow (&2 * h - &1))`;
                 `&0`] NS_SIM_LINE_ETA) THEN
  ASM_REWRITE_TAC[NS_SIM_LINE_CONST_TIME] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `V:real^2->bool`; `f:real^2->real^1`;
                 `z:real^(3,1)finite_sum`; `4`;
                 `--inv(&1 - &2 * h * fstcart(z:real^(3,1)finite_sum)$3 pow 2 *
                        ns_qq h z rpow (&2 * h - &1))`;
                 `(&0 * (&2 * ns_qq h z) -
                   ns_rr2 z * (&2 * --inv(&1 - &2 * h *
                     fstcart(z:real^(3,1)finite_sum)$3 pow 2 *
                     ns_qq h z rpow (&2 * h - &1)))) / (&2 * ns_qq h z) pow 2`;
                 `fstcart(z:real^(3,1)finite_sum)$3 *
                  (--inv(&1 - &2 * h * fstcart z$3 pow 2 *
                         ns_qq h z rpow (&2 * h - &1)) * --(&1 / &2 - h) *
                   ns_qq h z rpow (--(&1 / &2 - h) - &1)) +
                  &0 * ns_qq h z rpow (--(&1 / &2 - h))`] NS_SIM_PD_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_Tb; NS_SIM_MAP_COMPONENTS] THEN
  ASM_SIMP_TAC[NS_SIM_ETA_SQ] THEN REWRITE_TAC[ns_eta; ns_XX] THEN
  MP_TAC(ISPECL [`ns_qq h z`; `b:real`] NS_SIM_RPOW_SUC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ns_qq h z`; `--(&1 / &2 - h)`] NS_SIM_RPOW_PRED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `&0 < &1 - &2 * h * fstcart(z:real^(3,1)finite_sum)$3 pow 2 *
                    ns_qq h z rpow (&2 * h - &1)` THEN
  UNDISCH_TAC `&0 < ns_qq h z` THEN
  SPEC_TAC(`ns_qq h z rpow (&2 * h - &1)`,`y:real`) THEN
  SPEC_TAC(`ns_qq h z rpow (b - &1)`,`a:real`) THEN
  SPEC_TAC(`ns_qq h z rpow (--(&1 / &2 - h))`,`p:real`) THEN
  SPEC_TAC(`ns_qq h z`,`q:real`) THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Axial derivative: d_z (q^b f) = q^(b-D) Z_b f.                            *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_LINE_Z_COORDS = prove
 (`!(z:real^(3,1)finite_sum).
     ((\s. ns_rr2 (z + s % basis 3)) has_real_derivative &0) (atreal (&0)) /\
     ((\s. fstcart(z + s % basis 3)$3) has_real_derivative &1) (atreal (&0))`,
  GEN_TAC THEN REWRITE_TAC[NS_SIM_LINE_FORMS; HAS_REAL_DERIVATIVE_CONST] THEN
  REAL_DIFF_TAC THEN REAL_ARITH_TAC);;

let NS_SIM_PROFILE_DZ = prove
 (`!h b V (f:real^2->real^1) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V f /\
     drop(sndcart z) < &1 /\ ns_sim_map h z IN V
     ==> partial_derivative 3 (\z. lift(ns_qq h z rpow b * drop(f(ns_sim_map h z)))) z =
         lift(ns_qq h z rpow (b - (&1 / &2 - h)) * ns_Zb h b f (ns_sim_map h z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_QQ_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_QQ_LINE_Z) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`; `basis 3:real^(3,1)finite_sum`;
                 `(&2 * fstcart(z:real^(3,1)finite_sum)$3 * ns_qq h z rpow (&2 * h)) /
                  (&1 - &2 * h * fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1))`;
                 `&0`] NS_SIM_LINE_XX) THEN
  ASM_REWRITE_TAC[NS_SIM_LINE_Z_COORDS] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`; `basis 3:real^(3,1)finite_sum`;
                 `(&2 * fstcart(z:real^(3,1)finite_sum)$3 * ns_qq h z rpow (&2 * h)) /
                  (&1 - &2 * h * fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1))`;
                 `&1`] NS_SIM_LINE_ETA) THEN
  ASM_REWRITE_TAC[NS_SIM_LINE_Z_COORDS] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `V:real^2->bool`; `f:real^2->real^1`;
                 `z:real^(3,1)finite_sum`; `3`;
                 `(&2 * fstcart(z:real^(3,1)finite_sum)$3 * ns_qq h z rpow (&2 * h)) /
                  (&1 - &2 * h * fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1))`;
                 `(&0 * (&2 * ns_qq h z) -
                   ns_rr2 z * (&2 * ((&2 * fstcart(z:real^(3,1)finite_sum)$3 *
                     ns_qq h z rpow (&2 * h)) /
                    (&1 - &2 * h * fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1))))) /
                  (&2 * ns_qq h z) pow 2`;
                 `fstcart(z:real^(3,1)finite_sum)$3 *
                  ((&2 * fstcart z$3 * ns_qq h z rpow (&2 * h)) /
                   (&1 - &2 * h * fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1)) *
                   --(&1 / &2 - h) *
                   ns_qq h z rpow (--(&1 / &2 - h) - &1)) +
                  &1 * ns_qq h z rpow (--(&1 / &2 - h))`] NS_SIM_PD_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_Zb; NS_SIM_MAP_COMPONENTS] THEN
  ASM_SIMP_TAC[NS_SIM_ETA_SQ] THEN REWRITE_TAC[ns_eta; ns_XX] THEN
  MP_TAC(ASSUME `&0 < &1 - &2 * h * fstcart(z:real^(3,1)finite_sum)$3 pow 2 *
                       ns_qq h z rpow (&2 * h - &1)`) THEN
  MP_TAC(ASSUME `&0 < ns_qq h z`) THEN
  SUBST1_TAC(MP (ISPECL [`h:real`; `ns_qq h z`; `b:real`] NS_SIM_RPOW_BD)
                 (ASSUME `&0 < ns_qq h z`)) THEN
  SUBST1_TAC(MP (ISPECL [`ns_qq h z`; `b:real`] NS_SIM_RPOW_SUC)
                 (ASSUME `&0 < ns_qq h z`)) THEN
  SUBST1_TAC(MP (ISPECL [`ns_qq h z`; `--(&1 / &2 - h)`] NS_SIM_RPOW_PRED)
                 (ASSUME `&0 < ns_qq h z`)) THEN
  SUBST1_TAC(MP (ISPECL [`h:real`; `ns_qq h z`] NS_SIM_RPOW_2H)
                 (ASSUME `&0 < ns_qq h z`)) THEN
  SUBST1_TAC(SYM(MP (ISPECL [`h:real`; `ns_qq h z`] NS_SIM_RPOW_D_SQ)
                     (ASSUME `&0 < ns_qq h z`))) THEN
  SPEC_TAC(`ns_qq h z rpow (b - &1)`,`a:real`) THEN
  SPEC_TAC(`ns_qq h z rpow (--(&1 / &2 - h))`,`p:real`) THEN
  SPEC_TAC(`ns_qq h z`,`q:real`) THEN
  CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* Part 5: reusable companions.  The partial derivatives of q itself, and   *)
(* smoothness of the profiles T_b f and Z_b f where L(w) = 1 - 2h w2^2 is   *)
(* nonzero (e.g. for |w2| < 1), so that Lemma 4.1 can be iterated.          *)
(* ========================================================================= *)

let NS_SIM_QQ_DIFF = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> (\z. lift(ns_qq h z)) differentiable (at z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ASM_SIMP_TAC[NS_QQ_SMOOTH; NS_QSCALE_OPEN_TIME; IN_ELIM_THM]);;

let NS_SIM_PD_QQ_TIME = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> partial_derivative 4 (\z. lift(ns_qq h z)) z =
         lift(--inv(&1 - &2 * h * fstcart z$3 pow 2 *
                    ns_qq h z rpow (&2 * h - &1)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN
  ASM_SIMP_TAC[NS_SIM_QQ_DIFF; LIFT_DROP; NS_SIM_QQ_LINE_TIME]);;

let NS_SIM_PD_QQ_Z = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> partial_derivative 3 (\z. lift(ns_qq h z)) z =
         lift((&2 * fstcart z$3 * ns_qq h z rpow (&2 * h)) /
              (&1 - &2 * h * fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN
  ASM_SIMP_TAC[NS_SIM_QQ_DIFF; LIFT_DROP; NS_SIM_QQ_LINE_Z]);;

let NS_SIM_PD_QQ_X = prove
 (`!h (z:real^(3,1)finite_sum) i.
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1 /\ (i = 1 \/ i = 2)
     ==> partial_derivative i (\z. lift(ns_qq h z)) z = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[GSYM LIFT_NUM] THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN
  ASM_SIMP_TAC[NS_SIM_QQ_DIFF; LIFT_DROP; NS_SIM_QQ_LINE_X]);;

(* ------------------------------------------------------------------------- *)
(* Real-valued forms of the smooth algebra, convenient for MATCH_MP_TAC.     *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_SMOOTH_ADD = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_ADD) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_SIM_SMOOTH_SUB = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_SUB) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_SIM_SMOOTH_MUL = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_MUL) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_SIM_SMOOTH_DIV = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
     (!x. x IN s ==> ~(g x = &0))
     ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_DIV) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_SIM_SMOOTH_POW = prove
 (`!s (f:real^M->real) n.
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`; `n:num`]
         SMOOTH_MAP_ON_LIFT_POW) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_SIM_SMOOTH_DROP = prove
 (`!s (f:real^M->real^1). smooth_map_on s f ==> smooth_map_on s (\x. lift(drop(f x)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_SIM_SMOOTH_PD = prove
 (`!s (f:real^M->real^1) i.
     open s /\ smooth_map_on s f
     ==> smooth_map_on s (\x. lift(drop(partial_derivative i f x)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

(* A small tactic for smoothness of lifted real expressions built from      *)
(* constants, coordinates, f, partials of f, + - * pow.                    *)
let NS_SIM_SMOOTH_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC SMOOTH_MAP_ON_CONST;
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_PD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_DROP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_POW THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The profiles T_b f and Z_b f are smooth where L(w) does not vanish.       *)
(* ------------------------------------------------------------------------- *)

let NS_SIM_LW_POS = prove
 (`!h (w:real^2). &0 < h /\ h < &1 / &2 /\ abs(w$2) < &1
                  ==> &0 < &1 - &2 * h * w$2 pow 2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_L_POS THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2; ABS_SQUARE_LT_1]);;

let NS_SIM_TB_SMOOTH = prove
 (`!h b V (f:real^2->real^1).
     open V /\ smooth_map_on V f /\
     (!w:real^2. w IN V ==> ~(&1 - &2 * h * w$2 pow 2 = &0))
     ==> smooth_map_on V (\w. lift(ns_Tb h b f w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Tb] THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_DIV THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN NS_SIM_SMOOTH_TAC);;

let NS_SIM_ZB_SMOOTH = prove
 (`!h b V (f:real^2->real^1).
     open V /\ smooth_map_on V f /\
     (!w:real^2. w IN V ==> ~(&1 - &2 * h * w$2 pow 2 = &0))
     ==> smooth_map_on V (\w. lift(ns_Zb h b f w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Zb] THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_DIV THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN NS_SIM_SMOOTH_TAC);;

