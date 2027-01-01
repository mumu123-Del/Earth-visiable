(* ========================================================================= *)
(* Unit nsr_riesz: convolutions with smooth kernels and the regularized and  *)
(* singular second-derivative operators of the Newtonian potential on R^3    *)
(* (items K5a to K5f below): smoothness and differentiation of k conv phi,   *)
(* convolution of tests, the Laplacian swap, R^e_ij phi = D^e_i conv d_j     *)
(* phi, d_k R^e_ij = R^e_ij d_k, the uniform rate e ||D^1_i - D^0_i||_1, the *)
(* Green identity R_ij(Lap phi) = -d_i d_j phi, the sup bound, the decay     *)
(* bound, continuity and linearity.  Helper lemmas are prefixed NSR_RZ_.     *)
(* ========================================================================= *)

needs "src/ns_m6_base.ml";;
needs "src/nsr_integrability.ml";;
needs "src/nsr_lp_tools.ml";;
needs "src/nsr_kernels.ml";;
needs "src/ns_param_avg.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Generic tools on tests.  The line derivative, vanishing and support      *)
(* lemmas (NSR_KERN_SMOOTH_LINE, NSR_KERN_SMOOTH_RCONT, NSR_KERN_VANISH_OPEN, *)
(* NSR_KERN_VANISH_BALL, NSR_KERN_TEST_SUPPORT, NSR_KERN_OUTSIDE_BOX,       *)
(* NSR_KERN_UNIV_BOX, NSR_KERN_IBP_UNIV) come from nsr_kernels.ml.            *)
(* ------------------------------------------------------------------------- *)

(* The support bound passes to partial derivatives.                         *)
let NSR_RZ_PD_SUPPORT = prove
 (`!(phi:real^3->real^N) r j x.
     (!x. ~(phi x = vec 0) ==> norm x <= r) /\
     ~(partial_derivative j phi x = vec 0)
     ==> norm x <= r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`phi:real^3->real^N`; `r:real`] NSR_KERN_VANISH_BALL) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:real^3`) THEN
    ASM_CASES_TAC `(phi:real^3->real^N) z = vec 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `x:real^3`) THEN
    ASM_CASES_TAC `r < norm(x:real^3)` THEN ASM_REWRITE_TAC[] THENL
     [ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Tests: continuity, partial derivatives, bounds, integrability.            *)
(* ------------------------------------------------------------------------- *)

let NSR_RZ_TEST_CONT = prove
 (`!(f:real^3->real^N). nsr_test f ==> f continuous_on (:real^3)`,
  SIMP_TAC[nsr_test; SMOOTH_MAP_ON_CONTINUOUS_ON]);;

let NSR_RZ_TEST_BALL = prove
 (`!(f:real^3->real^N).
     nsr_test f ==> ?r. &0 < r /\ !x. ~(f x = vec 0) ==> norm x <= r`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NSR_KERN_TEST_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^3` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

let NSR_RZ_TEST_PD = prove
 (`!(f:real^3->real^N) j. nsr_test f ==> nsr_test (partial_derivative j f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_RZ_TEST_BALL) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[nsr_test] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
    ASM_MESON_TAC[nsr_test; OPEN_UNIV];
    MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,r)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_RZ_PD_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`f:real^3->real^N`; `j:num`] THEN
    ASM_REWRITE_TAC[]]);;

(* Continuous functions vanishing off a ball are absolutely integrable.     *)
let NSR_RZ_CS_ABSINT = prove
 (`!(f:real^3->real^N) r.
     f continuous_on (:real^3) /\ (!x. ~(f x = vec 0) ==> norm x <= r)
     ==> f absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `r:real`] NSR_LP_CONTINUOUS_SUPPORT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NSR_LP_BOUNDED_SUPPORT THEN
  MAP_EVERY EXISTS_TAC [`M:real`; `r:real`] THEN
  ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON] THEN
  ASM_MESON_TAC[REAL_NOT_LE]);;

let NSR_RZ_TEST_ABSINT = prove
 (`!(f:real^3->real^N). nsr_test f ==> f absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_RZ_TEST_BALL) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NSR_RZ_CS_ABSINT THEN EXISTS_TAC `r:real` THEN
  ASM_SIMP_TAC[NSR_RZ_TEST_CONT]);;

let NSR_RZ_TEST_BOUND = prove
 (`!(f:real^3->real^N). nsr_test f ==> ?B. &0 < B /\ !x. norm(f x) <= B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_RZ_TEST_BALL) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NSR_LP_CONTINUOUS_SUPPORT_BOUND THEN EXISTS_TAC `r:real` THEN
  ASM_SIMP_TAC[NSR_RZ_TEST_CONT]);;

(* A continuous kernel against a continuous field vanishing off a ball.     *)
let NSR_RZ_CONV_CONT_ABSINT = prove
 (`!(k:real^3->real) (f:real^3->real^N) r y.
     (\z. lift(k z)) continuous_on (:real^3) /\ f continuous_on (:real^3) /\
     (!x. ~(f x = vec 0) ==> norm x <= r)
     ==> (\x. k(y - x) % f x) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_RZ_CS_ABSINT THEN
  EXISTS_TAC `r:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC NSR_LP_CONTINUOUS_REFLECT THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:real^3` THEN
    ASM_CASES_TAC `(f:real^3->real^N) x = vec 0` THEN
    ASM_REWRITE_TAC[VECTOR_MUL_RZERO] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fragment f1: whole-space integrals of functions vanishing off a ball as   *)
(* box integrals, integration by parts for tests, and partial derivatives    *)
(* of translated and reflected maps.                                         *)
(* ------------------------------------------------------------------------- *)

(* Vector-valued version of the box reduction.                              *)
let NSR_RZ_UNIV_BOX_VEC = prove
 (`!(g:real^3->real^N) r.
     g continuous_on (:real^3) /\ (!x. r <= norm x ==> g x = vec 0)
     ==> g integrable_on (:real^3) /\
         integral (:real^3) g =
         integral (interval[--(abs r + &1) % vec 1,(abs r + &1) % vec 1]) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((g:real^3->real^N) has_integral
     integral (interval[--(abs r + &1) % vec 1,(abs r + &1) % vec 1]) g)
    (:real^3)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_ON_SUPERSET THEN
    EXISTS_TAC `interval[--(abs r + &1) % vec 1:real^3,(abs r + &1) % vec 1]` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC NSR_KERN_OUTSIDE_BOX THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
      MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
    MESON_TAC[integrable_on; INTEGRAL_UNIQUE]]);;

(* Integration by parts: the integral of a coordinate partial of a test     *)
(* vanishes.                                                                 *)
let NSR_RZ_IBP = prove
 (`!(g:real^3->real^N) j.
     nsr_test g /\ 1 <= j /\ j <= 3
     ==> partial_derivative j g absolutely_integrable_on (:real^3) /\
         integral (:real^3) (partial_derivative j g) = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `partial_derivative j (g:real^3->real^N) absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[NSR_RZ_TEST_PD; NSR_RZ_TEST_ABSINT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (g:real^3->real^N)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (:real^3) (partial_derivative j (g:real^3->real^N))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_KERN_TEST_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[CART_EQ; VEC_COMPONENT] THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_COMPONENT
    (MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE th)]) THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\x. (g:real^3->real^N) x$m`;
     `\x. partial_derivative j (g:real^3->real^N) x$m`;
     `j:num`; `r:real`] NSR_KERN_IBP_UNIV)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NSR_KERN_SMOOTH_RCONT; NSR_KERN_SMOOTH_LINE; VEC_COMPONENT] THEN
    GEN_TAC THEN MATCH_MP_TAC NSR_KERN_SMOOTH_RCONT THEN ASM_REWRITE_TAC[ETA_AX];
    SIMP_TAC[DROP_VEC]]);;

(* Partial derivatives of reflected and translated maps.                    *)
let NSR_RZ_PD_REFLECT = prove
 (`!(f:real^3->real^N) y i x.
     f differentiable at (y - x)
     ==> partial_derivative i (\x. f(y - x)) x =
         --(partial_derivative i f (y - x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (f:real^3->real^N)(y - x)) = f o (\x. y - x)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `((\x:real^3. y - x) has_derivative (\h. vec 0 - h)) (at x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `\x:real^3. y - x`; `f:real^3->real^N`; `x:real^3`]
                PARTIAL_DERIVATIVE_CHAIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[differentiable]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE th]) THEN
  REWRITE_TAC[VECTOR_SUB_LZERO; partial_derivative] THEN
  MATCH_MP_TAC LINEAR_NEG THEN MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN
  ASM_REWRITE_TAC[]);;

let NSR_RZ_PD_TRANSLATE = prove
 (`!(f:real^3->real^N) t i w.
     f differentiable at (w - t)
     ==> partial_derivative i (\w. f(w - t)) w = partial_derivative i f (w - t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. (f:real^3->real^N)(w - t)) = f o (\w. w - t)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `((\w:real^3. w - t) has_derivative (\h. h - vec 0)) (at w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `\w:real^3. w - t`; `f:real^3->real^N`; `w:real^3`]
                PARTIAL_DERIVATIVE_CHAIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[differentiable]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE th]) THEN
  REWRITE_TAC[VECTOR_SUB_RZERO; partial_derivative]);;

(* A scalar factor times a constant vector.                                 *)
let NSR_RZ_PD_SCALAR_CONST = prove
 (`!(a:real^3->real^1) (c:real^N) i w.
     a differentiable at w
     ==> partial_derivative i (\w. drop(a w) % c) w =
         drop(partial_derivative i a w) % c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`i:num`; `a:real^3->real^1`; `\w:real^3. (c:real^N)`;
                           `w:real^3`] PARTIAL_DERIVATIVE_MUL)) THEN
  ASM_REWRITE_TAC[DIFFERENTIABLE_CONST; PARTIAL_DERIVATIVE_CONST] THEN
  DISCH_THEN SUBST1_TAC THEN VECTOR_ARITH_TAC);;

(* The slice of the convolution integrand in the convolution variable.      *)
let NSR_RZ_PD_KERNEL_SHIFT = prove
 (`!(k:real^3->real) (c:real^N) t i w.
     (\z. lift(k z)) differentiable at (w - t)
     ==> partial_derivative i (\w. k(w - t) % c) w =
         drop(partial_derivative i (\z. lift(k z)) (w - t)) % c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^3. (k:real^3->real)(w - t) % (c:real^N)) =
                (\w. drop((\w. lift(k(w - t))) w) % c)`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\z:real^3. lift(k z)`; `t:real^3`; `i:num`; `w:real^3`]
                NSR_RZ_PD_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NSR_RZ_PD_SCALAR_CONST THEN
  SUBGOAL_THEN `(\w:real^3. lift((k:real^3->real)(w - t))) =
                (\z. lift(k z)) o (\w:real^3. w - t)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[DIFFERENTIABLE_SUB; DIFFERENTIABLE_CONST; DIFFERENTIABLE_ID]);;

(* Smoothness of reflections.                                               *)
let NSR_RZ_SMOOTH_REFLECT = prove
 (`!(f:real^3->real^N) y.
     smooth_map_on (:real^3) f ==> smooth_map_on (:real^3) (\x. f(y - x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (f:real^3->real^N)(y - x)) = f o (\x. y - x)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^3)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
  REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_ID]);;

(* ------------------------------------------------------------------------- *)
(* Fragment f2: convolution with a smooth kernel (theorems                   *)
(* NSR_CONV_SMOOTH_KERNEL, NSR_CONV_TEST, NSR_CONV_LAP_SWAP).  The test      *)
(* factor puts the integral on a fixed box, so NS_PARAM_INTEGRAL_SMOOTH      *)
(* differentiates under the integral (the partials fall on the kernel); an   *)
(* integration by parts moves them onto the test.                           *)
(* ------------------------------------------------------------------------- *)

let NSR_RZ_DIFF_REFLECT = prove
 (`!(f:real^3->real^N) y x.
     f differentiable at (y - x) ==> (\x. f(y - x)) differentiable at x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (f:real^3->real^N)(y - x)) = f o (\x. y - x)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[DIFFERENTIABLE_SUB; DIFFERENTIABLE_CONST; DIFFERENTIABLE_ID]);;

(* The convolution with a continuous kernel as an integral over a box.      *)
let NSR_RZ_CONV_BOX = prove
 (`!(k:real^3->real) (phi:real^3->real^N) r y.
     (\z. lift(k z)) continuous_on (:real^3) /\ phi continuous_on (:real^3) /\
     (!x. r <= norm x ==> phi x = vec 0)
     ==> (\x. k(y - x) % phi x) integrable_on (:real^3) /\
         nsr_conv k phi y =
         integral (interval[--(abs r + &1) % vec 1,(abs r + &1) % vec 1])
                  (\x. k(y - x) % phi x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nsr_conv] THEN
  MATCH_MP_TAC NSR_RZ_UNIV_BOX_VEC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC NSR_LP_CONTINUOUS_REFLECT THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VECTOR_MUL_RZERO]]);;

(* The integrand of the convolution as a smooth map of (y, x).              *)
let NSR_RZ_CONV_INTEGRAND_SMOOTH = prove
 (`!(k:real^3->real) (phi:real^3->real^N).
     smooth_map_on (:real^3) (\z. lift(k z)) /\ smooth_map_on (:real^3) phi
     ==> smooth_map_on (:real^(3,3)finite_sum)
           (\z. k(fstcart z - sndcart z) % phi(sndcart z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^(3,3)finite_sum)`;
                 `(\z. lift((k:real^3->real) z)) o
                  (\z:real^(3,3)finite_sum. fstcart z - sndcart z)`;
                 `(phi:real^3->real^N) o (sndcart:real^(3,3)finite_sum->real^3)`]
                SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  REWRITE_TAC[o_THM; LIFT_DROP; OPEN_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^3)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  MATCH_MP_TAC NSPA_SMOOTH_LINEAR THEN
  REWRITE_TAC[OPEN_UNIV; LINEAR_SNDCART] THEN
  MATCH_MP_TAC LINEAR_COMPOSE_SUB THEN REWRITE_TAC[LINEAR_FSTCART; LINEAR_SNDCART]);;

(* Smoothness, and the partials falling on the kernel (every index j).      *)
let NSR_RZ_CONV_SMOOTH_PD = prove
 (`!(k:real^3->real) (phi:real^3->real^N).
     smooth_map_on (:real^3) (\z. lift(k z)) /\ nsr_test phi
     ==> smooth_map_on (:real^3) (nsr_conv k phi) /\
         !j y. partial_derivative j (nsr_conv k phi) y =
               nsr_conv (\z. drop(partial_derivative j (\z. lift(k z)) z)) phi y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_KERN_TEST_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (phi:real^3->real^N)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN `(phi:real^3->real^N) continuous_on (:real^3)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. (\z. lift((k:real^3->real) z)) differentiable at x`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nsr_conv (k:real^3->real) (phi:real^3->real^N) =
    (\y. integral (interval[--(abs r + &1) % vec 1,(abs r + &1) % vec 1])
                  (\x. k(y - x) % phi x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
    MP_TAC(ISPECL [`k:real^3->real`; `phi:real^3->real^N`; `r:real`; `y:real^3`]
                  NSR_RZ_CONV_BOX) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(:real^3)`; `(:real^(3,3)finite_sum)`;
                 `--(abs r + &1) % vec 1:real^3`; `(abs r + &1) % vec 1:real^3`;
                 `\z:real^(3,3)finite_sum.
                    (k:real^3->real)(fstcart z - sndcart z) %
                    (phi:real^3->real^N)(sndcart z)`]
                NS_PARAM_INTEGRAL_SMOOTH) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NSR_RZ_CONV_INTEGRAND_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `y:real^3`] THEN
  MP_TAC(ISPECL [`\z. drop(partial_derivative j (\z. lift((k:real^3->real) z)) z)`;
                 `phi:real^3->real^N`; `r:real`; `y:real^3`] NSR_RZ_CONV_BOX) THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC NSR_RZ_PD_KERNEL_SHIFT THEN
  ASM_REWRITE_TAC[]);;

(* Integration by parts moves the partial from the kernel onto the test.    *)
let NSR_RZ_CONV_IBP = prove
 (`!(k:real^3->real) (phi:real^3->real^N) j y.
     smooth_map_on (:real^3) (\z. lift(k z)) /\ nsr_test phi /\ 1 <= j /\ j <= 3
     ==> nsr_conv (\z. drop(partial_derivative j (\z. lift(k z)) z)) phi y =
         nsr_conv k (partial_derivative j phi) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_RZ_TEST_BALL) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (phi:real^3->real^N)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. (\z. lift((k:real^3->real) z)) differentiable at x`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. (phi:real^3->real^N) differentiable at x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (:real^3) (\x. lift((k:real^3->real)(y - x)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\z. lift((k:real^3->real) z)`; `y:real^3`]
                  NSR_RZ_SMOOTH_REFLECT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsr_test (\x. (k:real^3->real)(y - x) % (phi:real^3->real^N) x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[nsr_test] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`(:real^3)`; `\x. lift((k:real^3->real)(y - x))`;
                     `phi:real^3->real^N`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
      REWRITE_TAC[LIFT_DROP; OPEN_UNIV; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,r)` THEN
      REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
      X_GEN_TAC `x:real^3` THEN
      ASM_CASES_TAC `(phi:real^3->real^N) x = vec 0` THEN
      ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. (k:real^3->real)(y - x) % (phi:real^3->real^N) x`; `j:num`]
                NSR_RZ_IBP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `partial_derivative j (\x. (k:real^3->real)(y - x) % (phi:real^3->real^N) x) =
    (\x. k(y - x) % partial_derivative j phi x -
         drop(partial_derivative j (\z. lift(k z)) (y - x)) % phi x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
    MP_TAC(ISPECL [`j:num`; `\x. lift((k:real^3->real)(y - x))`;
                   `phi:real^3->real^N`; `x:real^3`] PARTIAL_DERIVATIVE_MUL) THEN
    REWRITE_TAC[LIFT_DROP] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`\z. lift((k:real^3->real) z)`; `y:real^3`; `j:num`; `x:real^3`]
                  NSR_RZ_PD_REFLECT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DROP_NEG] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (k:real^3->real)(y - x) % partial_derivative j (phi:real^3->real^N) x)
    integrable_on (:real^3) /\
    (\x. drop(partial_derivative j (\z. lift(k z)) (y - x)) % phi x)
    integrable_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THENL
     [MATCH_MP_TAC NSR_RZ_CONV_CONT_ABSINT THEN EXISTS_TAC `r:real` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_RZ_PD_SUPPORT THEN
        MAP_EVERY EXISTS_TAC [`phi:real^3->real^N`; `j:num`] THEN
        ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`\z. drop(partial_derivative j (\z. lift((k:real^3->real) z)) z)`;
                     `phi:real^3->real^N`; `r:real`; `y:real^3`]
                    NSR_RZ_CONV_CONT_ABSINT) THEN
      REWRITE_TAC[LIFT_DROP; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_SUB; VECTOR_SUB_EQ] THEN
  REWRITE_TAC[nsr_conv] THEN SIMP_TAC[]);;

(* NSR_CONV_SMOOTH_KERNEL: convolution with a smooth kernel.                *)
let NSR_CONV_SMOOTH_KERNEL = prove
 (`!(k:real^3->real) (phi:real^3->real^N).
     smooth_map_on (:real^3) (\z. lift(k z)) /\ nsr_test phi
     ==> smooth_map_on (:real^3) (nsr_conv k phi) /\
         !j y. 1 <= j /\ j <= 3
               ==> partial_derivative j (nsr_conv k phi) y =
                   nsr_conv k (partial_derivative j phi) y /\
                   partial_derivative j (nsr_conv k phi) y =
                   nsr_conv (\z. drop(partial_derivative j (\z. lift(k z)) z)) phi y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:real^3->real`; `phi:real^3->real^N`] NSR_RZ_CONV_SMOOTH_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_RZ_CONV_IBP THEN ASM_REWRITE_TAC[]);;

(* NSR_CONV_TEST: convolution of two tests.                                 *)
let NSR_CONV_TEST = prove
 (`!(k:real^3->real) (Phi:real^3->real^N) a b.
     nsr_test (\z. lift(k z)) /\ nsr_test Phi /\
     (!z. ~(k z = &0) ==> norm z <= a) /\ (!x. ~(Phi x = vec 0) ==> norm x <= b)
     ==> nsr_test (nsr_conv k Phi) /\
         (!y. ~(nsr_conv k Phi y = vec 0) ==> norm y <= a + b) /\
         (!j y. 1 <= j /\ j <= 3
                ==> partial_derivative j (nsr_conv k Phi) y =
                    nsr_conv k (partial_derivative j Phi) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\z. lift((k:real^3->real) z))`
  ASSUME_TAC THENL [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:real^3->real`; `Phi:real^3->real^N`] NSR_CONV_SMOOTH_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. ~(nsr_conv k (Phi:real^3->real^N) y = vec 0) ==> norm y <= a + b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_CONV_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`k:real^3->real`; `Phi:real^3->real^N`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[nsr_test] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,a + b)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

(* NSR_CONV_LAP_SWAP: the Laplacian moves from the kernel to the            *)
(* convolution.                                                              *)
let NSR_CONV_LAP_SWAP = prove
 (`!(k:real^3->real) (Phi:real^3->real^N).
     nsr_test (\z. lift(k z)) /\ nsr_test Phi
     ==> nsr_conv (\z. drop(nsr_lap (\z. lift(k z)) z)) Phi = nsr_lap (nsr_conv k Phi)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `Phi:real^3->real^N` NSR_RZ_TEST_BALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\z. lift((k:real^3->real) z))`
  ASSUME_TAC THENL [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. smooth_map_on (:real^3)
          (partial_derivative j (\z. lift((k:real^3->real) z))) /\
        smooth_map_on (:real^3)
          (partial_derivative j (partial_derivative j (\z. lift((k:real^3->real) z))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. partial_derivative j (partial_derivative j (nsr_conv k (Phi:real^3->real^N))) =
        nsr_conv (\z. drop(partial_derivative j
                     (partial_derivative j (\z. lift((k:real^3->real) z))) z)) Phi`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `partial_derivative j (nsr_conv k (Phi:real^3->real^N)) =
      nsr_conv (\z. drop(partial_derivative j (\z. lift((k:real^3->real) z)) z)) Phi`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[NSR_RZ_CONV_SMOOTH_PD]; ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
    MP_TAC(ISPECL [`\z. drop(partial_derivative j (\z. lift((k:real^3->real) z)) z)`;
                   `Phi:real^3->real^N`] NSR_RZ_CONV_SMOOTH_PD) THEN
    REWRITE_TAC[LIFT_DROP; ETA_AX] THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
  REWRITE_TAC[nsr_lap] THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[nsr_conv] THEN
  SIMP_TAC[DROP_VSUM; FINITE_NUMSEG; o_DEF; GSYM VSUM_RMUL] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\j x. drop(partial_derivative j (partial_derivative j
              (\z. lift((k:real^3->real) z))) (y - x)) % (Phi:real^3->real^N) x`;
     `(:real^3)`; `1..3`] INTEGRAL_VSUM)) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MP_TAC(ISPECL [`\z. drop(partial_derivative j (partial_derivative j
                       (\z. lift((k:real^3->real) z))) z)`;
                   `Phi:real^3->real^N`; `r:real`; `y:real^3`]
                  NSR_RZ_CONV_CONT_ABSINT) THEN
    REWRITE_TAC[LIFT_DROP; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; NSR_RZ_TEST_CONT];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fragment f3: the regularized operator R^e_ij = K^e_ij conv (theorems      *)
(* NSR_RIESZ_E_ALT, NSR_RIESZ_E_DERIV), integrability of the singular        *)
(* convolution D^0_i conv f, the uniform rate (NSR_RIESZ_UNIFORM), symmetry  *)
(* R_ik = R_ki, continuity and linearity (NSR_RIESZ_CONT_LINEAR).           *)
(* ------------------------------------------------------------------------- *)

(* K5a: R^e_ij phi = D^e_i conv d_j phi.                                    *)
let NSR_RIESZ_E_ALT = prove
 (`!e i j (phi:real^3->real^1) y.
     &0 < e /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi
     ==> nsr_riesz_e e i j phi y = nsr_conv (nsr_D e i) (partial_derivative j phi) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NSR_NEWTON_DERIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. drop(partial_derivative j (\z. lift(nsr_D e i z)) z)) = nsr_K e i j`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`nsr_D e i`; `phi:real^3->real^1`] NSR_CONV_SMOOTH_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`j:num`; `y:real^3`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[nsr_riesz_e] THEN MESON_TAC[]);;

(* K5b: d_k R^e_ij phi = R^e_ij d_k phi.                                    *)
let NSR_RIESZ_E_DERIV = prove
 (`!e i j k (phi:real^3->real^1) y.
     &0 < e /\ 1 <= k /\ k <= 3 /\ nsr_test phi
     ==> partial_derivative k (nsr_riesz_e e i j phi) y =
         nsr_riesz_e e i j (partial_derivative k phi) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NSR_NEWTON_DERIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[nsr_riesz_e] THEN
  MP_TAC(ISPECL [`nsr_K e i j`; `phi:real^3->real^1`] NSR_CONV_SMOOTH_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`k:num`; `y:real^3`] o CONJUNCT2) THEN
  ASM_MESON_TAC[]);;

(* The singular kernel D^0_i against a continuous field vanishing off a     *)
(* ball: D^0_i = D^1_i - (D^1_i - D^0_i), smooth plus integrable.           *)
let NSR_RZ_D0_CONV_ABSINT = prove
 (`!i (f:real^3->real^1) r y.
     1 <= i /\ i <= 3 /\ f continuous_on (:real^3) /\
     (!x. ~(f x = vec 0) ==> norm x <= r)
     ==> (\x. nsr_D (&0) i (y - x) % f x) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `&1` NSR_NEWTON_DERIVS) THEN REWRITE_TAC[REAL_LT_01] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&1`; `i:num`] NSR_D_L1_CONVERGENCE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:real^3->real^1`; `r:real`] NSR_LP_CONTINUOUS_SUPPORT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\z. lift(nsr_D (&1) i z - nsr_D (&0) i z)`; `y:real^3`]
                NSR_INTEGRAL_REFLECT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`\x. nsr_D (&1) i (y - x) - nsr_D (&0) i (y - x)`;
                 `\x. drop((f:real^3->real^1) x)`; `M:real`] NSR_L1_LINF_PAIRING) THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM NORM_1]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(\x. nsr_D (&0) i (y - x) % (f:real^3->real^1) x) =
    (\x. nsr_D (&1) i (y - x) % f x -
         lift((nsr_D (&1) i (y - x) - nsr_D (&0) i (y - x)) * drop(f x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_CMUL; LIFT_DROP] THEN GEN_TAC THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_SUB THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NSR_RZ_CONV_CONT_ABSINT THEN EXISTS_TAC `r:real` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON]);;

let NSR_RZ_D0_CONV_TEST = prove
 (`!i (f:real^3->real^1) y.
     1 <= i /\ i <= 3 /\ nsr_test f
     ==> (\x. nsr_D (&0) i (y - x) % f x) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_RZ_TEST_BALL) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NSR_RZ_D0_CONV_ABSINT THEN EXISTS_TAC `r:real` THEN
  ASM_SIMP_TAC[NSR_RZ_TEST_CONT]);;

(* The regularized kernel against a test.                                   *)
let NSR_RZ_DE_CONV_TEST = prove
 (`!e i (f:real^3->real^1) y.
     &0 < e /\ nsr_test f
     ==> (\x. nsr_D e i (y - x) % f x) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NSR_NEWTON_DERIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_RZ_TEST_BALL) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NSR_RZ_CONV_CONT_ABSINT THEN EXISTS_TAC `r:real` THEN
  ASM_SIMP_TAC[NSR_RZ_TEST_CONT; SMOOTH_MAP_ON_CONTINUOUS_ON]);;

(* K5c: the uniform rate.                                                    *)
let NSR_RIESZ_UNIFORM = prove
 (`!e i j (phi:real^3->real^1) B y.
     &0 < e /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi /\
     (!x. norm(partial_derivative j phi x) <= B)
     ==> norm(nsr_riesz_e e i j phi y - nsr_riesz i j phi y) <=
         e * drop(integral (:real^3) (\z. lift(abs(nsr_D (&1) i z - nsr_D (&0) i z)))) * B`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NSR_RIESZ_E_ALT; nsr_riesz] THEN
  SUBGOAL_THEN `nsr_test (partial_derivative j (phi:real^3->real^1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_RZ_TEST_PD]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:real`; `i:num`] NSR_D_L1_CONVERGENCE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. nsr_D e i (y - x) % partial_derivative j (phi:real^3->real^1) x)
    integrable_on (:real^3) /\
    (\x. nsr_D (&0) i (y - x) % partial_derivative j phi x)
    integrable_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    ASM_SIMP_TAC[NSR_RZ_DE_CONV_TEST; NSR_RZ_D0_CONV_TEST; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[nsr_conv] THEN ASM_SIMP_TAC[GSYM INTEGRAL_SUB] THEN
  SUBGOAL_THEN
   `(\x. nsr_D e i (y - x) % partial_derivative j (phi:real^3->real^1) x -
         nsr_D (&0) i (y - x) % partial_derivative j phi x) =
    (\x. lift((nsr_D e i (y - x) - nsr_D (&0) i (y - x)) *
              drop(partial_derivative j phi x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_CMUL; LIFT_DROP] THEN GEN_TAC THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. lift(nsr_D e i z - nsr_D (&0) i z)`; `y:real^3`]
                NSR_INTEGRAL_REFLECT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(BETA_RULE(ISPECL [`\z. lift(abs(nsr_D e i z - nsr_D (&0) i z))`; `y:real^3`]
                NSR_INTEGRAL_REFLECT_TRANSLATE)) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`\z. lift(nsr_D e i z - nsr_D (&0) i z)`; `(:real^3)`]
                  ABSOLUTELY_INTEGRABLE_ABS_1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`\x. nsr_D e i (y - x) - nsr_D (&0) i (y - x)`;
                 `\x. drop(partial_derivative j (phi:real^3->real^1) x)`; `B:real`]
                NSR_L1_LINF_PAIRING) THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NSR_RZ_TEST_CONT; GSYM NORM_1]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[NORM_1] THEN REAL_ARITH_TAC);;

(* Symmetry of the regularized kernel and operator.                         *)
let NSR_RZ_K_SYM = prove
 (`!e i j (z:real^3). nsr_K e i j z = nsr_K e j i z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nsr_K] THEN
  SUBGOAL_THEN `(if (i:num) = j then &1 else &0) = (if j = i then &1 else &0)`
  SUBST1_TAC THENL
   [REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[];
    REWRITE_TAC[real_div; REAL_MUL_AC]]);;

let NSR_RZ_RIESZ_E_SYM = prove
 (`!e i j (phi:real^3->real^1). nsr_riesz_e e i j phi = nsr_riesz_e e j i phi`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nsr_riesz_e] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN MATCH_ACCEPT_TAC NSR_RZ_K_SYM);;

(* A vector bounded by e C for every e > 0 is zero.                         *)
let NSR_RZ_ZERO_FROM_RATE = prove
 (`!(v:real^N) C. (!e. &0 < e ==> norm v <= e * C) ==> v = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NORM_EQ_0] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
  REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01; REAL_MUL_LID] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < C` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `norm(v:real^N) / (&2 * C)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `norm(v:real^N) / (&2 * C) * C = norm v / &2` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < C` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC]);;

(* Symmetry of the singular operator on tests: R_ik = R_ki.                 *)
let NSR_RZ_RIESZ_SYM = prove
 (`!i k (g:real^3->real^1) y.
     1 <= i /\ i <= 3 /\ 1 <= k /\ k <= 3 /\ nsr_test g
     ==> nsr_riesz i k g y = nsr_riesz k i g y`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VECTOR_SUB_EQ] THEN
  MP_TAC(ISPEC `partial_derivative k (g:real^3->real^1)` NSR_RZ_TEST_BOUND) THEN
  ASM_SIMP_TAC[NSR_RZ_TEST_PD] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `partial_derivative i (g:real^3->real^1)` NSR_RZ_TEST_BOUND) THEN
  ASM_SIMP_TAC[NSR_RZ_TEST_PD] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NSR_RZ_ZERO_FROM_RATE THEN
  EXISTS_TAC
   `drop(integral (:real^3) (\z. lift(abs(nsr_D (&1) i z - nsr_D (&0) i z)))) * B1 +
    drop(integral (:real^3) (\z. lift(abs(nsr_D (&1) k z - nsr_D (&0) k z)))) * B2` THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`e:real`; `i:num`; `k:num`; `g:real^3->real^1`; `B1:real`; `y:real^3`]
                NSR_RIESZ_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`e:real`; `k:num`; `i:num`; `g:real^3->real^1`; `B2:real`; `y:real^3`]
                NSR_RIESZ_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [NSR_RZ_RIESZ_E_SYM] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_MUL_ASSOC] THEN
  MATCH_ACCEPT_TAC(NORM_ARITH
   `!a u w:real^1 c d. norm(a - w) <= d ==> norm(a - u) <= c ==> norm(u - w) <= c + d`));;

(* Continuity: a uniform limit of the smooth R^e_ij phi.                    *)
let NSR_RZ_RIESZ_CONTINUOUS = prove
 (`!i j (phi:real^3->real^1).
     1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi
     ==> nsr_riesz i j phi continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `partial_derivative j (phi:real^3->real^1)` NSR_RZ_TEST_BOUND) THEN
  ASM_SIMP_TAC[NSR_RZ_TEST_PD] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `I1 = drop(integral (:real^3) (\z. lift(abs(nsr_D (&1) i z - nsr_D (&0) i z))))` THEN
  SUBGOAL_THEN `&0 <= I1` ASSUME_TAC THENL
   [EXPAND_TAC "I1" THEN MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    REWRITE_TAC[LIFT_DROP; REAL_ABS_POS] THEN
    MP_TAC(SPECL [`&1`; `i:num`] NSR_D_L1_CONVERGENCE) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_ABS_1 o CONJUNCT1) THEN
    SIMP_TAC[LIFT_DROP; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` CONTINUOUS_UNIFORM_LIMIT) THEN
  EXISTS_TAC `\n. nsr_riesz_e (inv(&n + &1)) i j (phi:real^3->real^1)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < inv(&n + &1)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `inv(&n + &1)` NSR_NEWTON_DERIVS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REWRITE_TAC[nsr_riesz_e] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MP_TAC(ISPECL [`nsr_K (inv(&n + &1)) i j`; `phi:real^3->real^1`]
                  NSR_CONV_SMOOTH_KERNEL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `eps:real` THEN DISCH_TAC THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  MP_TAC(SPEC `eps / (I1 * B + &1)` REAL_ARCH_INV) THEN
  SUBGOAL_THEN `&0 < I1 * B + &1` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < x + &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < inv(&n + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv(&n + &1) <= inv(&N)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1; REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`inv(&n + &1)`; `i:num`; `j:num`; `phi:real^3->real^1`; `B:real`;
                 `y:real^3`] NSR_RIESZ_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b < c ==> a <= b ==> a < c`) THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `inv(&N) * (I1 * B + &1)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_MUL] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ]]);;

(* Linearity of the singular operator on tests.                             *)
let NSR_RZ_RIESZ_LINEAR = prove
 (`!i j (phi:real^3->real^1) (psi:real^3->real^1) a b.
     1 <= i /\ i <= 3 /\ nsr_test phi /\ nsr_test psi
     ==> nsr_riesz i j (\x. a % phi x + b % psi x) =
         (\y. a % nsr_riesz i j phi y + b % nsr_riesz i j psi y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. (phi:real^3->real^1) differentiable at x /\
        (psi:real^3->real^1) differentiable at x`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test; SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[nsr_riesz] THEN
  SUBGOAL_THEN
   `partial_derivative j (\x. a % (phi:real^3->real^1) x + b % (psi:real^3->real^1) x) =
    (\x. a % partial_derivative j phi x + b % partial_derivative j psi x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
    ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; PARTIAL_DERIVATIVE_CMUL;
                 DIFFERENTIABLE_CMUL; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[nsr_conv; FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
  SUBGOAL_THEN
   `(\x. nsr_D (&0) i (y - x) % partial_derivative j (phi:real^3->real^1) x)
    integrable_on (:real^3) /\
    (\x. nsr_D (&0) i (y - x) % partial_derivative j (psi:real^3->real^1) x)
    integrable_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_RZ_D0_CONV_TEST THEN ASM_SIMP_TAC[NSR_RZ_TEST_PD; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. nsr_D (&0) i (y - x) %
         (a % partial_derivative j (phi:real^3->real^1) x +
          b % partial_derivative j (psi:real^3->real^1) x)) =
    (\x. a % (nsr_D (&0) i (y - x) % partial_derivative j phi x) +
         b % (nsr_D (&0) i (y - x) % partial_derivative j psi x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRAL_CMUL; INTEGRABLE_CMUL]);;

(* NSR_RIESZ_CONT_LINEAR: continuity and linearity.                         *)
let NSR_RIESZ_CONT_LINEAR = prove
 (`!i j (phi:real^3->real^1) (psi:real^3->real^1) a b.
     1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi /\ nsr_test psi
     ==> nsr_riesz i j phi continuous_on (:real^3) /\
         nsr_riesz i j (\x. a % phi x + b % psi x) =
         (\y. a % nsr_riesz i j phi y + b % nsr_riesz i j psi y)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NSR_RZ_RIESZ_CONTINUOUS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NSR_RZ_RIESZ_LINEAR THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fragment f4: the Green identity R_ij(Lap phi) = -d_i d_j phi (theorem     *)
(* NSR_RIESZ_GREEN) and the decay bound (theorem NSR_RIESZ_DECAY).          *)
(* Route for the Green identity: with g = d_j phi, Lap commutes with d_j;   *)
(* D^0_i conv Lap g = sum_k R_ik(d_k g) = sum_k R_ki(d_k g) (symmetry       *)
(* NSR_RZ_RIESZ_SYM, from the symmetric smooth kernels K^e and the uniform  *)
(* rate) = sum_k D^0_k conv d_k(d_i g), and the first-order Green identity  *)
(* at 0 (NSR_GREEN_AT_0) applied to x |-> d_i g(y - x) evaluates this sum.  *)
(* No approximate identity is needed here.                                  *)
(* ------------------------------------------------------------------------- *)

(* Commuting partials of smooth maps on the whole space.                    *)
let NSR_RZ_PD_SYM_UNIV = prove
 (`!(f:real^3->real^N) i j.
     smooth_map_on (:real^3) f /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> partial_derivative i (partial_derivative j f) =
         partial_derivative j (partial_derivative i f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_SYM THEN EXISTS_TAC `(:real^3)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; DIMINDEX_3] THEN
  ASM_MESON_TAC[smooth_map_on]);;

let NSR_RZ_LAP_ALT = prove
 (`!(f:real^3->real^N).
     nsr_lap f = (\x. vsum(1..3) (\k. partial_derivative k (partial_derivative k f) x))`,
  REWRITE_TAC[FUN_EQ_THM; nsr_lap]);;

(* d_j Lap = Lap d_j on smooth maps.                                        *)
let NSR_RZ_PD_LAP_COMM = prove
 (`!(f:real^3->real^N) j.
     smooth_map_on (:real^3) f /\ 1 <= j /\ j <= 3
     ==> partial_derivative j (nsr_lap f) = nsr_lap (partial_derivative j f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
  REWRITE_TAC[NSR_RZ_LAP_ALT] THEN
  SUBGOAL_THEN
   `!k. smooth_map_on (:real^3) (partial_derivative k (f:real^3->real^N)) /\
        smooth_map_on (:real^3) (partial_derivative k (partial_derivative k f))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`j:num`; `\k:num. partial_derivative k (partial_derivative k (f:real^3->real^N))`;
     `1..3`; `x:real^3`] PARTIAL_DERIVATIVE_VSUM)) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`partial_derivative k (f:real^3->real^N)`; `j:num`; `k:num`]
                NSR_RZ_PD_SYM_UNIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `j:num`; `k:num`] NSR_RZ_PD_SYM_UNIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* Reflections of tests are tests.                                          *)
let NSR_RZ_TEST_REFLECT = prove
 (`!(f:real^3->real^N) y. nsr_test f ==> nsr_test (\x. f(y - x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_RZ_TEST_BALL) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[nsr_test] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSR_RZ_SMOOTH_REFLECT THEN ASM_MESON_TAC[nsr_test];
    MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `cball(vec 0:real^3,norm(y:real^3) + r)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y - x:real^3`) THEN ASM_REWRITE_TAC[] THEN
    NORM_ARITH_TAC]);;

(* The convolution written with the reflected factor.                       *)
let NSR_RZ_CONV_REFLECT = prove
 (`!(c:real^3->real) (h:real^3->real^N) y.
     (\x. c(y - x) % h x) absolutely_integrable_on (:real^3)
     ==> integral (:real^3) (\x. c x % h(y - x)) = nsr_conv c h y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_conv] THEN
  MP_TAC(BETA_RULE(ISPECL [`\x. (c:real^3->real)(y - x) % (h:real^3->real^N) x`;
                           `y:real^3`] NSR_INTEGRAL_REFLECT_TRANSLATE)) THEN
  ASM_REWRITE_TAC[VECTOR_ARITH `y - (y - x):real^3 = x`] THEN SIMP_TAC[]);;

(* D^0_i conv Lap g = sum_k D^0_k conv d_k(d_i g) for tests g.               *)
let NSR_RZ_LAP_SPLIT = prove
 (`!i (g:real^3->real^1) y.
     1 <= i /\ i <= 3 /\ nsr_test g
     ==> nsr_conv (nsr_D (&0) i) (nsr_lap g) y =
         vsum(1..3) (\k. nsr_conv (nsr_D (&0) k)
                           (partial_derivative k (partial_derivative i g)) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. nsr_test (partial_derivative k (g:real^3->real^1)) /\
        nsr_test (partial_derivative k (partial_derivative k g))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_RZ_TEST_PD]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (g:real^3->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nsr_conv (nsr_D (&0) i) (nsr_lap (g:real^3->real^1)) y =
    vsum(1..3) (\k. nsr_conv (nsr_D (&0) i)
                      (partial_derivative k (partial_derivative k g)) y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[nsr_conv; nsr_lap; GSYM VSUM_LMUL] THEN
    MP_TAC(BETA_RULE(ISPECL
      [`\k x. nsr_D (&0) i (y - x) %
              partial_derivative k (partial_derivative k (g:real^3->real^1)) x`;
       `(:real^3)`; `1..3`] INTEGRAL_VSUM)) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC NSR_RZ_D0_CONV_TEST THEN ASM_REWRITE_TAC[ETA_AX];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`i:num`; `k:num`; `partial_derivative k (g:real^3->real^1)`;
                 `y:real^3`] NSR_RZ_RIESZ_SYM) THEN
  ASM_REWRITE_TAC[nsr_riesz] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`g:real^3->real^1`; `i:num`; `k:num`] NSR_RZ_PD_SYM_UNIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* The first-order Green identity at 0 applied to x |-> d_i g(y - x).       *)
let NSR_RZ_GREEN_REFLECTED = prove
 (`!i (g:real^3->real^1) y.
     1 <= i /\ i <= 3 /\ nsr_test g
     ==> drop(partial_derivative i g y) =
         --(sum(1..3) (\k. drop(nsr_conv (nsr_D (&0) k)
                                  (partial_derivative k (partial_derivative i g)) y)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `nsr_test (partial_derivative i (g:real^3->real^1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_RZ_TEST_PD]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. partial_derivative i (g:real^3->real^1) differentiable at x`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test; SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPEC `\x. partial_derivative i (g:real^3->real^1) (y - x)` NSR_GREEN_AT_0) THEN
  ANTS_TAC THENL [MATCH_MP_TAC NSR_RZ_TEST_REFLECT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[VECTOR_SUB_RZERO] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM SUM_NEG] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x. partial_derivative k (\x. partial_derivative i (g:real^3->real^1) (y - x)) x =
        --(partial_derivative k (partial_derivative i g) (y - x))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC NSR_RZ_PD_REFLECT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_RNEG] THEN
  SUBGOAL_THEN
   `(\x. nsr_D (&0) k (y - x) %
         partial_derivative k (partial_derivative i (g:real^3->real^1)) x)
    absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_RZ_D0_CONV_TEST THEN ASM_SIMP_TAC[NSR_RZ_TEST_PD; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. nsr_D (&0) k x %
         partial_derivative k (partial_derivative i (g:real^3->real^1)) (y - x))
    integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MP_TAC(BETA_RULE(ISPECL
      [`\x. nsr_D (&0) k (y - x) %
            partial_derivative k (partial_derivative i (g:real^3->real^1)) x`;
       `y:real^3`] NSR_INTEGRAL_REFLECT_TRANSLATE)) THEN
    ASM_REWRITE_TAC[VECTOR_ARITH `y - (y - x):real^3 = x`] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_NEG; DROP_NEG] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NSR_RZ_CONV_REFLECT THEN ASM_REWRITE_TAC[]);;

(* Green identity for D^0_i against the Laplacian of a test.               *)
let NSR_RZ_GREEN_CORE = prove
 (`!i (g:real^3->real^1) y.
     1 <= i /\ i <= 3 /\ nsr_test g
     ==> nsr_conv (nsr_D (&0) i) (nsr_lap g) y = --(partial_derivative i g y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NSR_RZ_LAP_SPLIT] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_NEG] THEN
  ASM_SIMP_TAC[NSR_RZ_GREEN_REFLECTED; DROP_VSUM; FINITE_NUMSEG; o_DEF] THEN
  REWRITE_TAC[REAL_NEG_NEG]);;

(* K5f: the Green identity.                                                  *)
let NSR_RIESZ_GREEN = prove
 (`!i j (phi:real^3->real^1) y.
     1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi
     ==> nsr_riesz i j (nsr_lap phi) y = --(partial_derivative i (partial_derivative j phi) y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_riesz] THEN
  MP_TAC(ISPECL [`phi:real^3->real^1`; `j:num`] NSR_RZ_PD_LAP_COMM) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[nsr_test]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NSR_RZ_GREEN_CORE THEN ASM_SIMP_TAC[NSR_RZ_TEST_PD]);;

(* K5e: decay off the support.                                              *)
let NSR_RIESZ_DECAY = prove
 (`!i j (phi:real^3->real^1) r y.
     1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi /\ &0 <= r /\
     (!x. ~(phi x = vec 0) ==> norm x <= r) /\ &2 * r <= norm y /\ ~(y = vec 0)
     ==> norm(nsr_riesz i j phi y) <=
         &4 * nsr_c * drop(integral (:real^3) (\x. lift(norm(partial_derivative j phi x)))) /
         norm y pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_riesz; nsr_conv] THEN
  SUBGOAL_THEN
   `!x. ~(partial_derivative j (phi:real^3->real^1) x = vec 0) ==> norm x <= r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`phi:real^3->real^1`; `r:real`; `j:num`] NSR_RZ_PD_SUPPORT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nsr_test (partial_derivative j (phi:real^3->real^1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_RZ_TEST_PD]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(y:real^3)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LT]; ALL_TAC] THEN
  MP_TAC NSR_C_POS THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. norm(nsr_D (&0) i (y - x) % partial_derivative j (phi:real^3->real^1) x) <=
        drop((&4 * nsr_c / norm(y:real^3) pow 2) %
             lift(norm(partial_derivative j phi x)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^3` THEN REWRITE_TAC[NORM_MUL; DROP_CMUL; LIFT_DROP] THEN
    ASM_CASES_TAC `partial_derivative j (phi:real^3->real^1) x = vec 0` THEN
    ASM_REWRITE_TAC[NORM_0; REAL_MUL_RZERO; REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    SUBGOAL_THEN `norm(x:real^3) <= r` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `norm(y:real^3) / &2 <= norm(y - x:real^3)` ASSUME_TAC THENL
     [UNDISCH_TAC `norm(x:real^3) <= r` THEN UNDISCH_TAC `&2 * r <= norm(y:real^3)` THEN
      NORM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(y - x:real^3 = vec 0)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM NORM_POS_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`&0`; `i:num`; `j:num`; `y - x:real^3`] NSR_KERNEL_BOUNDS) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    SUBGOAL_THEN `&4 * nsr_c / norm(y:real^3) pow 2 = nsr_c * inv((norm y / &2) pow 2)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < norm(y:real^3)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. nsr_D (&0) i (y - x) % partial_derivative j (phi:real^3->real^1) x`;
                 `\x. (&4 * nsr_c / norm(y:real^3) pow 2) %
                      lift(norm(partial_derivative j (phi:real^3->real^1) x))`;
                 `(:real^3)`] INTEGRAL_NORM_BOUND_INTEGRAL) THEN
  SUBGOAL_THEN
   `(\x. lift(norm(partial_derivative j (phi:real^3->real^1) x))) integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN ASM_SIMP_TAC[NSR_RZ_TEST_ABSINT; ETA_AX];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGRABLE_CMUL; IN_UNIV] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_RZ_D0_CONV_TEST THEN ASM_REWRITE_TAC[ETA_AX];
    ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL]] THEN
  MATCH_MP_TAC(REAL_ARITH `b = c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Fragment f5: the sup bound uniform in e >= 0 (theorem NSR_RIESZ_SUP).     *)
(* The kernel is split at |z| = 1: the near part is dominated by            *)
(* c |z|^-2 on the unit ball (integrable, L1 x Linf pairing), the far part *)
(* by c |z|^-2 off the unit ball (square integrable, Hoelder, p = q = 2).  *)
(* ------------------------------------------------------------------------- *)

let NSR_RZ_D_MEAS = prove
 (`!e i. 1 <= i /\ i <= 3 ==> (\z:real^3. lift(nsr_D e i z)) measurable_on (:real^3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_INTEGR_MEASURABLE_OFF0 THEN
  MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NSR_KERN_D_CONT THEN ASM_REWRITE_TAC[]);;

let NSR_RZ_D_ORIGIN = prove
 (`!e i. nsr_D e i (vec 0:real^3) = &0`,
  REWRITE_TAC[nsr_D; VEC_COMPONENT; REAL_MUL_RZERO; REAL_NEG_0; real_div;
              REAL_MUL_LZERO]);;

(* |D^e_i(z)| <= c |z|^-2 everywhere (both sides vanish at the origin).     *)
let NSR_RZ_D_BOUND = prove
 (`!e i (z:real^3).
     &0 <= e /\ 1 <= i /\ i <= 3
     ==> abs(nsr_D e i z) <= nsr_c * inv(norm z rpow &2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_POW] THEN
  ASM_CASES_TAC `z:real^3 = vec 0` THENL
   [ASM_REWRITE_TAC[NSR_RZ_D_ORIGIN; NORM_0] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
    REWRITE_TAC[REAL_INV_0; REAL_MUL_RZERO; REAL_ABS_0; REAL_LE_REFL];
    MP_TAC(SPECL [`e:real`; `i:num`; `i:num`; `z:real^3`] NSR_KERNEL_BOUNDS) THEN
    ASM_REWRITE_TAC[real_div] THEN MESON_TAC[]]);;

let NSR_RZ_BALL_MEAS = prove
 (`lebesgue_measurable {z:real^3 | norm z <= &1} /\
   lebesgue_measurable {z:real^3 | &1 <= norm z}`,
  CONJ_TAC THEN MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THENL
   [SUBGOAL_THEN `{z:real^3 | norm z <= &1} = cball(vec 0,&1)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CBALL_0]; REWRITE_TAC[CLOSED_CBALL]];
    SUBGOAL_THEN `{z:real^3 | &1 <= norm z} = (:real^3) DIFF ball(vec 0,&1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_BALL_0] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[GSYM OPEN_CLOSED; OPEN_BALL]]]);;

(* Measurability of the two pieces of the kernel.                           *)
let NSR_RZ_PIECES_MEAS = prove
 (`!e i. 1 <= i /\ i <= 3
         ==> (\z:real^3. lift(if norm z <= &1 then nsr_D e i z else &0))
               measurable_on (:real^3) /\
             (\z:real^3. lift(if norm z <= &1 then &0 else nsr_D e i z))
               measurable_on (:real^3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[COND_RAND; LIFT_NUM] THEN
  CONJ_TAC THEN MATCH_MP_TAC MEASURABLE_ON_CASES THEN
  ASM_SIMP_TAC[NSR_RZ_BALL_MEAS; NSR_RZ_D_MEAS; MEASURABLE_ON_CONST]);;

(* The near piece: integrable, with integral of |.| at most c I1.           *)
let NSR_RZ_NEAR_ABSINT = prove
 (`!e i. &0 <= e /\ 1 <= i /\ i <= 3
         ==> (\z:real^3. lift(if norm z <= &1 then nsr_D e i z else &0))
               absolutely_integrable_on (:real^3) /\
             drop(integral (:real^3)
                    (\z. lift(abs(if norm z <= &1 then nsr_D e i z else &0)))) <=
             nsr_c * drop(integral (:real^3)
                    (\z:real^3. lift(if norm z <= &1 then inv(norm z rpow &2) else &0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&2`; `&1`] NSR_RPOW_INTEGRABLE_NEAR0) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC NSR_C_POS THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z:real^3. abs(if norm z <= &1 then nsr_D e i z else &0) <=
               nsr_c * (if norm z <= &1 then inv(norm z rpow &2) else &0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[NSR_RZ_D_BOUND; REAL_ABS_0; REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z:real^3. lift(nsr_c * (if norm z <= &1 then inv(norm z rpow &2) else &0)))
    integrable_on (:real^3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z:real^3. lift(if norm z <= &1 then nsr_D e i z else &0))
    absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC
     `\z:real^3. lift(nsr_c * (if norm z <= &1 then inv(norm z rpow &2) else &0))` THEN
    ASM_SIMP_TAC[NSR_RZ_PIECES_MEAS; NORM_LIFT; LIFT_DROP; IN_UNIV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `drop(integral (:real^3)
      (\z:real^3. lift(nsr_c * (if norm z <= &1 then inv(norm z rpow &2) else &0))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_LE THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MP_TAC(ISPECL [`\z:real^3. lift(if norm z <= &1 then nsr_D e i z else &0)`;
                   `(:real^3)`] ABSOLUTELY_INTEGRABLE_ABS_1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    REWRITE_TAC[LIFT_CMUL] THEN
    ASM_SIMP_TAC[INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; DROP_CMUL;
                 REAL_LE_REFL]]);;

(* The far majorant c |z|^-2 off the unit ball is square integrable.        *)
let NSR_RZ_FAR_MAJORANT = prove
 (`(\z:real^3. lift(nsr_c * (if &1 <= norm z then inv(norm z rpow &2) else &0)))
     IN lspace (:real^3) (&2)`,
  REWRITE_TAC[lspace; IN_ELIM_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC MEASURABLE_ON_CMUL THEN
    MATCH_MP_TAC NSR_INTEGR_MEASURABLE_CASES THEN
    REWRITE_TAC[NSR_RZ_BALL_MEAS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&4`; `&1`] NSR_RPOW_INTEGRABLE_AT_INFINITY) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC NSR_C_POS THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z:real^3. lift(norm(lift(nsr_c * (if &1 <= norm z then inv(norm z rpow &2)
                                         else &0))) rpow &2)) =
    (\z. (nsr_c pow 2) % lift(if &1 <= norm z then inv(norm z rpow &4) else &0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NORM_LIFT; RPOW_POW; GSYM LIFT_CMUL] THEN
    X_GEN_TAC `z:real^3` THEN AP_TERM_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ABS_0] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
    REWRITE_TAC[REAL_POW2_ABS; REAL_POW_MUL; REAL_POW_INV; REAL_POW_POW] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    MATCH_MP_TAC INTEGRABLE_CMUL THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]]);;

(* The far piece is square integrable, with L2 norm at most that of the     *)
(* majorant.                                                                 *)
let NSR_RZ_FAR_L2 = prove
 (`!e i. &0 <= e /\ 1 <= i /\ i <= 3
         ==> (\z:real^3. lift(if norm z <= &1 then &0 else nsr_D e i z))
               IN lspace (:real^3) (&2) /\
             lnorm (:real^3) (&2)
               (\z:real^3. lift(if norm z <= &1 then &0 else nsr_D e i z)) <=
             lnorm (:real^3) (&2)
               (\z:real^3. lift(nsr_c * (if &1 <= norm z then inv(norm z rpow &2)
                                          else &0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC NSR_C_POS THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z:real^3. norm(lift(if norm z <= &1 then &0 else nsr_D e i z)) <=
               norm(lift(nsr_c * (if &1 <= norm z then inv(norm z rpow &2) else &0)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_ABS_0; REAL_ABS_POS] THEN
    SUBGOAL_THEN `&1 <= norm(z:real^3)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `nsr_c * inv(norm(z:real^3) rpow &2)` THEN
    ASM_SIMP_TAC[NSR_RZ_D_BOUND] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z:real^3. lift(if norm z <= &1 then &0 else nsr_D e i z))
    IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`(:real^3)`; `&2`;
      `\z:real^3. lift(if norm z <= &1 then &0 else nsr_D e i z)`;
      `\z:real^3. lift(nsr_c * (if &1 <= norm z then inv(norm z rpow &2) else &0))`]
     LSPACE_BOUNDED_MEASURABLE) THEN
    ASM_SIMP_TAC[NSR_RZ_PIECES_MEAS; NSR_RZ_FAR_MAJORANT; IN_UNIV] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LNORM_MONO THEN
  EXISTS_TAC `{}:real^3->bool` THEN
  ASM_REWRITE_TAC[NSR_RZ_FAR_MAJORANT; NEGLIGIBLE_EMPTY] THEN REAL_ARITH_TAC);;

(* Translation invariance of the L2 norm of a test.                         *)
let NSR_RZ_LNORM2_REFLECT = prove
 (`!(f:real^3->real^1) y.
     nsr_test f
     ==> f IN lspace (:real^3) (&2) /\
         (\z. f(y - z)) IN lspace (:real^3) (&2) /\
         lnorm (:real^3) (&2) (\z. f(y - z)) = lnorm (:real^3) (&2) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!(g:real^3->real^1). nsr_test g ==> g IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_LSPACE_COMPACT_SUPPORT THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_SIMP_TAC[NSR_RZ_TEST_CONT] THEN
    ASM_MESON_TAC[nsr_test];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSR_RZ_TEST_REFLECT] THEN
  REWRITE_TAC[lnorm] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\x. lift(norm((f:real^3->real^1) x) rpow &2)`; `y:real^3`]
                          NSR_INTEGRAL_REFLECT_TRANSLATE)) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `f:real^3->real^1`) THEN
    ASM_REWRITE_TAC[LSPACE_ALT; IN_ELIM_THM] THEN SIMP_TAC[];
    SIMP_TAC[]]);;

(* The two pieces against a reflected test.                                 *)
let NSR_RZ_SUP_CORE = prove
 (`!e i (f:real^3->real^1) B y.
     &0 <= e /\ 1 <= i /\ i <= 3 /\ nsr_test f /\ (!x. norm(f x) <= B)
     ==> norm(nsr_conv (nsr_D e i) f y) <=
         nsr_c * drop(integral (:real^3)
                   (\z:real^3. lift(if norm z <= &1 then inv(norm z rpow &2) else &0))) * B +
         lnorm (:real^3) (&2)
           (\z:real^3. lift(nsr_c * (if &1 <= norm z then inv(norm z rpow &2) else &0))) *
         lnorm (:real^3) (&2) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. nsr_D e i (y - x) % (f:real^3->real^1) x)
                absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `e = &0` THENL
     [ASM_SIMP_TAC[NSR_RZ_D0_CONV_TEST];
      MATCH_MP_TAC NSR_RZ_DE_CONV_TEST THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP NSR_RZ_CONV_REFLECT) THEN
  SUBGOAL_THEN
   `(\z. nsr_D e i z % (f:real^3->real^1)(y - z)) =
    (\z. (if norm z <= &1 then nsr_D e i z else &0) % f(y - z) +
         (if norm z <= &1 then &0 else nsr_D e i z) % f(y - z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm((f:real^3->real^1) (vec 0))` THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\z. (f:real^3->real^1)(y - z)) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_RZ_TEST_CONT THEN ASM_SIMP_TAC[NSR_RZ_TEST_REFLECT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`e:real`; `i:num`] NSR_RZ_NEAR_ABSINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:real`; `i:num`] NSR_RZ_FAR_L2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^3->real^1`; `y:real^3`] NSR_RZ_LNORM2_REFLECT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* near part *)
  MP_TAC(ISPECL [`\z:real^3. if norm z <= &1 then nsr_D e i z else &0`;
                 `\z. drop((f:real^3->real^1)(y - z))`; `B:real`]
                NSR_L1_LINF_PAIRING) THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM NORM_1]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[LIFT_CMUL; LIFT_DROP; GSYM NORM_1]) THEN
  (* far part *)
  MP_TAC(ISPECL [`(:real^3)`; `&2`; `&2`;
                 `\z:real^3. lift(if norm z <= &1 then &0 else nsr_D e i z)`;
                 `\z. (f:real^3->real^1)(y - z)`] HOELDER_INEQUALITY_FULL) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. (if norm z <= &1 then &0 else nsr_D e i z) % (f:real^3->real^1)(y - z))
    absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC
     `\z. lift(norm(lift(if norm z <= &1 then &0 else nsr_D e i z)) *
               norm((f:real^3->real^1)(y - z)))` THEN
    ASM_REWRITE_TAC[IN_UNIV; LIFT_DROP; NORM_MUL; NORM_LIFT; REAL_LE_REFL] THEN
    MATCH_MP_TAC MEASURABLE_ON_MUL THEN
    ASM_SIMP_TAC[NSR_RZ_PIECES_MEAS; CONTINUOUS_IMP_MEASURABLE_ON];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(integral (:real^3)
      (\z. (if norm z <= &1 then &0 else nsr_D e i z) % (f:real^3->real^1)(y - z))) <=
    drop(integral (:real^3)
      (\z. lift(norm(lift(if norm z <= &1 then &0 else nsr_D e i z)) *
                norm((f:real^3->real^1)(y - z)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; IN_UNIV; LIFT_DROP;
                 NORM_MUL; NORM_LIFT; REAL_LE_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  MATCH_MP_TAC(NORM_ARITH
   `!a b:real^1 p q. norm a <= p /\ norm b <= q ==> norm(a + b) <= p + q`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `B * drop(integral (:real^3)
                 (\x:real^3. lift(abs(if norm x <= &1 then nsr_D e i x else &0))))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `B * drop(integral (:real^3)
             (\x:real^3. lift(abs(if norm x <= &1 then nsr_D e i x else &0)))) <=
      B * (nsr_c * drop(integral (:real^3)
             (\z:real^3. lift(if norm z <= &1 then inv(norm z rpow &2) else &0))))`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `lnorm (:real^3) (&2) (\z:real^3. lift(if norm z <= &1 then &0 else nsr_D e i z)) *
      lnorm (:real^3) (&2) (f:real^3->real^1)` THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[REAL_LE_TRANS];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[LNORM_POS_LE]]]);;

(* K5d: the sup bound, uniform in e >= 0.                                   *)
let NSR_RIESZ_SUP = prove
 (`?CR. &0 < CR /\
       !e i j (phi:real^3->real^1) B y.
         &0 <= e /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi /\
         (!x. norm(partial_derivative j phi x) <= B)
         ==> norm(nsr_conv (nsr_D e i) (partial_derivative j phi) y) <=
             CR * (B + lnorm (:real^3) (&2) (partial_derivative j phi))`,
  EXISTS_TAC
   `nsr_c * drop(integral (:real^3)
               (\z:real^3. lift(if norm z <= &1 then inv(norm z rpow &2) else &0))) +
    lnorm (:real^3) (&2)
      (\z:real^3. lift(nsr_c * (if &1 <= norm z then inv(norm z rpow &2) else &0))) +
    &1` THEN
  SUBGOAL_THEN
   `&0 <= drop(integral (:real^3)
            (\z:real^3. lift(if norm z <= &1 then inv(norm z rpow &2) else &0)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_POS THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC NSR_RPOW_INTEGRABLE_NEAR0 THEN REAL_ARITH_TAC;
      REWRITE_TAC[LIFT_DROP; IN_UNIV] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_LE_REFL] THEN MATCH_MP_TAC REAL_LE_INV THEN
      MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[NORM_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= lnorm (:real^3) (&2)
      (\z:real^3. lift(nsr_c * (if &1 <= norm z then inv(norm z rpow &2) else &0)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LNORM_POS_LE THEN REWRITE_TAC[NSR_RZ_FAR_MAJORANT]; ALL_TAC] THEN
  MP_TAC NSR_C_POS THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 <= nsr_c * drop(integral (:real^3)
            (\z:real^3. lift(if norm z <= &1 then inv(norm z rpow &2) else &0)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `nsr_test (partial_derivative j (phi:real^3->real^1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_RZ_TEST_PD]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(partial_derivative j (phi:real^3->real^1) (vec 0))` THEN
    ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= lnorm (:real^3) (&2) (partial_derivative j (phi:real^3->real^1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LNORM_POS_LE THEN
    MP_TAC(ISPECL [`partial_derivative j (phi:real^3->real^1)`; `vec 0:real^3`]
                  NSR_RZ_LNORM2_REFLECT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`e:real`; `i:num`; `partial_derivative j (phi:real^3->real^1)`;
                 `B:real`; `y:real^3`] NSR_RZ_SUP_CORE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= (a * c) * l /\ &0 <= b * B /\ &0 <= B /\ &0 <= l
    ==> x <= a * c * B + b * l ==> x <= (a * c + b + &1) * (B + l)`) THEN
  ASM_SIMP_TAC[REAL_LE_MUL]);;

