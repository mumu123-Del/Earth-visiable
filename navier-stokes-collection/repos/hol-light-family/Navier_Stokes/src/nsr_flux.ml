(* ========================================================================= *)
(* Unit nsr_flux: flux bounds of the comparison lemma on R^3 (paper          *)
(* Lemma 10.5, real-variable route): the transport, Laplacian and coupling   *)
(* terms of the weighted energy identity (NSR_TRANSPORT_BOUND (5.3),         *)
(* NSR_LAPLACIAN_TERM_BOUND (5.2), NSR_COUPLING_BOUND (5.1)), the L^(6/5)    *)
(* bound of the localized stress (NSR_TENSOR_L65), the local Riesz term      *)
(* (NSR_LOCAL_TERM_BOUND (8.2)) and the pressure flux envelope               *)
(* (NSR_PRESSURE_FLUX_ENVELOPE (8.4)). The labels (5.1), (5.2), (5.3), (8.2) *)
(* and (8.4) number steps of the proof of Lemma 10.5 (see nsr_closure.ml);   *)
(* they are not equation numbers of the paper.                               *)
(*                                                                           *)
(* Fragment f0: header and a small calculus layer for lifted real-valued     *)
(* functions on the whole space (smoothness, differentiability and partial   *)
(* derivatives of products, sums, powers and components).                    *)
(* ========================================================================= *)

needs "src/ns_m6_base.ml";;
needs "src/ns_smooth_elem.ml";;
needs "src/nsr_integrability.ml";;
needs "src/nsr_lp_tools.ml";;
needs "src/nsr_bridge.ml";;
needs "src/nsr_energy_w.ml";;
needs "src/nsr_sobolev.ml";;
needs "src/nsr_kernels.ml";;
needs "src/nsr_riesz.ml";;
needs "src/nsr_riesz_l2.ml";;
needs "src/nsr_commutator.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Smoothness on the whole space.                                            *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_SMOOTH_DIFF = prove
 (`!(f:real^3->real^N) x. smooth_map_on (:real^3) f ==> f differentiable at x`,
  MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV]);;

let NSR_FLUX_SMOOTH_LCONST = prove
 (`!c. smooth_map_on (:real^3) (\x:real^3. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NSR_FLUX_SMOOTH_LMUL = prove
 (`!(f:real^3->real) g.
     smooth_map_on (:real^3) (\x. lift(f x)) /\ smooth_map_on (:real^3) (\x. lift(g x))
     ==> smooth_map_on (:real^3) (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^3)`; `\x:real^3. lift(f x)`; `\x:real^3. lift(g x)`]
    SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; LIFT_DROP]);;

let NSR_FLUX_SMOOTH_LADD = prove
 (`!(f:real^3->real) g.
     smooth_map_on (:real^3) (\x. lift(f x)) /\ smooth_map_on (:real^3) (\x. lift(g x))
     ==> smooth_map_on (:real^3) (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^3)`; `\x:real^3. lift(f x)`; `\x:real^3. lift(g x)`]
    SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; LIFT_DROP]);;

let NSR_FLUX_SMOOTH_LPOW = prove
 (`!(f:real^3->real) n.
     smooth_map_on (:real^3) (\x. lift(f x))
     ==> smooth_map_on (:real^3) (\x. lift(f x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^3)`; `\x:real^3. lift(f x)`; `n:num`]
    SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; LIFT_DROP]);;

let NSR_FLUX_SMOOTH_LSUM = prove
 (`!(f:num->real^3->real) n.
     (!k. 1 <= k /\ k <= n ==> smooth_map_on (:real^3) (\x. lift(f k x)))
     ==> smooth_map_on (:real^3) (\x. lift(sum(1..n) (\k. f k x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^3)`; `\k (x:real^3). lift((f:num->real^3->real) k x)`; `1..n`]
    SMOOTH_MAP_ON_LIFT_SUM) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; LIFT_DROP; FINITE_NUMSEG; IN_NUMSEG; ETA_AX]);;

let NSR_FLUX_SMOOTH_LCOMP = prove
 (`!(f:real^3->real^N) k.
     smooth_map_on (:real^3) f ==> smooth_map_on (:real^3) (\x. lift(f x$k))`,
  MESON_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT; OPEN_UNIV]);;

let NSR_FLUX_SMOOTH_LPD = prove
 (`!(f:real^3->real^1) k.
     smooth_map_on (:real^3) f
     ==> smooth_map_on (:real^3) (\x. lift(drop(partial_derivative k f x)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  MESON_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV]);;

let NSR_FLUX_SMOOTH_PD = prove
 (`!(f:real^3->real^N) k.
     smooth_map_on (:real^3) f ==> smooth_map_on (:real^3) (partial_derivative k f)`,
  MESON_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* Differentiability and partial derivatives of lifted real functions.      *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_DIFF_LMUL = prove
 (`!(f:real^3->real) g x.
     (\y. lift(f y)) differentiable at x /\ (\y. lift(g y)) differentiable at x
     ==> (\y. lift(f y * g y)) differentiable at x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC DIFFERENTIABLE_MUL_AT THEN ASM_REWRITE_TAC[o_DEF]);;

(* Product rule (as NS_AX_PD_LIFT_MUL of ns_axisym.ml, restated here).      *)
let NSR_FLUX_PD_LMUL = prove
 (`!i (f:real^3->real) g x.
     (\y. lift(f y)) differentiable at x /\ (\y. lift(g y)) differentiable at x
     ==> drop(partial_derivative i (\y. lift(f y * g y)) x) =
         f x * drop(partial_derivative i (\y. lift(g y)) x) +
         drop(partial_derivative i (\y. lift(f y)) x) * g x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MP_TAC(ISPECL [`i:num`; `\y:real^3. lift(f y)`; `\y:real^3. lift(g y)`;
                 `x:real^3`] PARTIAL_DERIVATIVE_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; DROP_ADD; DROP_CMUL; LIFT_DROP]) THEN
  REAL_ARITH_TAC);;

let NSR_FLUX_PD_LCMUL = prove
 (`!i c (f:real^3->real) x.
     (\y. lift(f y)) differentiable at x
     ==> drop(partial_derivative i (\y. lift(c * f y)) x) =
         c * drop(partial_derivative i (\y. lift(f y)) x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MP_TAC(ISPECL [`i:num`; `c:real`; `\y:real^3. lift(f y)`; `x:real^3`]
    PARTIAL_DERIVATIVE_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th; DROP_CMUL]));;

let NSR_FLUX_PD_LADD = prove
 (`!i (f:real^3->real) g x.
     (\y. lift(f y)) differentiable at x /\ (\y. lift(g y)) differentiable at x
     ==> drop(partial_derivative i (\y. lift(f y + g y)) x) =
         drop(partial_derivative i (\y. lift(f y)) x) +
         drop(partial_derivative i (\y. lift(g y)) x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD] THEN
  MP_TAC(ISPECL [`i:num`; `\y:real^3. lift(f y)`; `\y:real^3. lift(g y)`;
                 `x:real^3`] PARTIAL_DERIVATIVE_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th; DROP_ADD]));;

let NSR_FLUX_PD_LSUM = prove
 (`!i (f:num->real^3->real) n x.
     (!k. 1 <= k /\ k <= n ==> (\y. lift(f k y)) differentiable at x)
     ==> drop(partial_derivative i (\y. lift(sum(1..n) (\k. f k y))) x) =
         sum(1..n) (\k. drop(partial_derivative i (\y. lift(f k y)) x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUM; o_DEF] THEN
  MP_TAC(ISPECL [`i:num`; `\k (y:real^3). lift((f:num->real^3->real) k y)`; `1..n`; `x:real^3`]
    PARTIAL_DERIVATIVE_VSUM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; DROP_VSUM; FINITE_NUMSEG; o_DEF]));;

let NSR_FLUX_PD_LPOW = prove
 (`!i (f:real^3->real) n x.
     (\y. lift(f y)) differentiable at x
     ==> (\y. lift(f y pow n)) differentiable at x /\
         drop(partial_derivative i (\y. lift(f y pow n)) x) =
         &n * f x pow (n - 1) * drop(partial_derivative i (\y. lift(f y)) x)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[real_pow; DIFFERENTIABLE_CONST; PARTIAL_DERIVATIVE_CONST; DROP_VEC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[real_pow] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSR_FLUX_DIFF_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `f:real^3->real`; `\y:real^3. f y pow n`; `x:real^3`]
    NSR_FLUX_PD_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[SUC_SUB1] THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[SUC_SUB1; real_pow; GSYM REAL_OF_NUM_SUC] THEN CONV_TAC REAL_RING);;

let NSR_FLUX_PD_LCOMP = prove
 (`!i (f:real^3->real^N) k x.
     f differentiable at x
     ==> drop(partial_derivative i (\y. lift(f y$k)) x) = partial_derivative i f x$k`,
  SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT; LIFT_DROP]);;

print_string "NSR_FLUX_F0_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Fragment f1: the cutoff psi_R = nsr_cut R, its powers, gradient,          *)
(* Hessian and Laplacian bounds.                                             *)
(* ------------------------------------------------------------------------- *)

(* The basic cutoff facts are NSR_KERN_CUT_BASIC of unit nsr_kernels.      *)

let NSR_FLUX_CUT_DIFF = prove
 (`!R x. &0 < R ==> (\y. lift(nsr_cut R y)) differentiable at x`,
  MESON_TAC[NSR_KERN_CUT_BASIC; NSR_FLUX_SMOOTH_DIFF]);;

let NSR_FLUX_CUT_POW_SMOOTH = prove
 (`!R n. &0 < R ==> smooth_map_on (:real^3) (\x. lift(nsr_cut R x pow n))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_FLUX_SMOOTH_LPOW THEN
  ASM_SIMP_TAC[NSR_KERN_CUT_BASIC]);;

let NSR_FLUX_CUT_POW_BOUNDS = prove
 (`!R n x. &0 < R ==> &0 <= nsr_cut R x pow n /\ nsr_cut R x pow n <= &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `R:real` NSR_KERN_CUT_BASIC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^3` o CONJUNCT1 o CONJUNCT2) THEN
  SIMP_TAC[REAL_POW_LE; REAL_POW_1_LE]);;

(* Monotonicity of the powers of psi (psi in [0,1]).                        *)
let NSR_FLUX_CUT_POW_MONO = prove
 (`!R m n x. &0 < R /\ m <= n ==> nsr_cut R x pow n <= nsr_cut R x pow m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `R:real` NSR_KERN_CUT_BASIC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^3` o CONJUNCT1 o CONJUNCT2) THEN
  STRIP_TAC THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_REWRITE_TAC[]);;

(* psi_R is constant 1 on the open ball of radius R: its partials vanish.   *)
let NSR_FLUX_CUT_PD_INNER = prove
 (`!R k x. &0 < R /\ norm x < R
           ==> partial_derivative k (\y. lift(nsr_cut R y)) x = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `\y:real^3. lift(nsr_cut R y)`; `\y:real^3. lift(&1)`;
                 `ball(vec 0:real^3,R)`; `x:real^3`] PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
  REWRITE_TAC[OPEN_BALL; IN_BALL_0; PARTIAL_DERIVATIVE_CONST] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPEC `R:real` NSR_KERN_CUT_BASIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

let NSR_FLUX_CUT_POW_PD = prove
 (`!R n k x. &0 < R
       ==> drop(partial_derivative k (\y. lift(nsr_cut R y pow n)) x) =
           &n * nsr_cut R x pow (n - 1) *
           drop(partial_derivative k (\y. lift(nsr_cut R y)) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `nsr_cut R`; `n:num`; `x:real^3`] NSR_FLUX_PD_LPOW) THEN
  ASM_SIMP_TAC[NSR_FLUX_CUT_DIFF]);;

let NSR_FLUX_CUT_POW_PD_FUN = prove
 (`!R n k. &0 < R
       ==> partial_derivative k (\y. lift(nsr_cut R y pow n)) =
           (\x. lift(&n * nsr_cut R x pow (n - 1) *
                     drop(partial_derivative k (\y. lift(nsr_cut R y)) x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; LIFT_DROP] THEN
  ASM_SIMP_TAC[NSR_FLUX_CUT_POW_PD]);;

(* ------------------------------------------------------------------------- *)
(* Gradient notation: sum_k d_k f v_k = grad f . v, |grad f|^2 = gradsq f.   *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_GRAD_DOT = prove
 (`!(f:real^3->real^1) (v:real^3) x.
     sum(1..3) (\k. drop(partial_derivative k f x) * v$k) = nsr_grad f x dot v`,
  REWRITE_TAC[nsr_grad; DOT_3; SUM_3] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH]);;

let NSR_FLUX_GRADSQ_EXPAND = prove
 (`!(f:real^3->real^1) x.
     nsr_gradsq f x = sum(1..3) (\k. drop(partial_derivative k f x) pow 2)`,
  REWRITE_TAC[nsr_gradsq; NORM_1; REAL_POW2_ABS]);;

let NSR_FLUX_NORM_GRAD_POW2 = prove
 (`!(f:real^3->real^1) x. norm(nsr_grad f x) pow 2 = nsr_gradsq f x`,
  REWRITE_TAC[NSR_FLUX_GRADSQ_EXPAND; NORM_POW_2; DOT_3; nsr_grad; SUM_3] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

let NSR_FLUX_GRADSQ_POS = prove
 (`!(f:real^3->real^N) x. &0 <= nsr_gradsq f x`,
  REWRITE_TAC[nsr_gradsq] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_LE_POW_2]);;

let NSR_FLUX_NORM_GRAD = prove
 (`!(f:real^3->real^1) x. norm(nsr_grad f x) = sqrt(nsr_gradsq f x)`,
  REWRITE_TAC[GSYM NSR_FLUX_NORM_GRAD_POW2] THEN
  SIMP_TAC[POW_2_SQRT; NORM_POS_LE]);;

let NSR_FLUX_CUT_GRAD = prove
 (`!R x. &0 < R
     ==> norm(nsr_grad (\y. lift(nsr_cut R y)) x) <= nsr_C1 / R /\
         nsr_gradsq (\y. lift(nsr_cut R y)) x <= (nsr_C1 / R) pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `norm(nsr_grad (\y. lift(nsr_cut R y)) x) <= nsr_C1 / R` ASSUME_TAC THENL
   [REWRITE_TAC[NSR_FLUX_NORM_GRAD] THEN ASM_MESON_TAC[NSR_CUT_DERIV_BOUNDS];
    ASM_REWRITE_TAC[GSYM NSR_FLUX_NORM_GRAD_POW2] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE]]);;

let NSR_FLUX_CUT_HESS = prove
 (`!R x. &0 < R
     ==> sum(1..3) (\k. nsr_gradsq (partial_derivative k (\y. lift(nsr_cut R y))) x)
         <= (nsr_C2 / R pow 2) pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `S = sum(1..3) (\k. nsr_gradsq
                    (partial_derivative k (\y. lift(nsr_cut R y))) x)` THEN
  SUBGOAL_THEN `&0 <= S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    REWRITE_TAC[NSR_FLUX_GRADSQ_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt S <= nsr_C2 / R pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_MESON_TAC[NSR_CUT_DERIV_BOUNDS]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP SQRT_POW_2 th)]) THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[SQRT_POS_LE]);;

(* |Lap psi| <= sqrt 3 |Hess psi| <= sqrt 3 C2 / R^2.                         *)
let NSR_FLUX_SUM3_SQ = prove
 (`!a b c. (a + b + c) pow 2 <= &3 * (a pow 2 + b pow 2 + c pow 2)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `a - b:real` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `b - c:real` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `a - c:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let NSR_FLUX_CUT_LAP = prove
 (`!R x. &0 < R
     ==> abs(sum(1..3) (\j. drop(partial_derivative j
                                (partial_derivative j (\y. lift(nsr_cut R y))) x)))
         <= sqrt(&3) * nsr_C2 / R pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `S = sum(1..3) (\k. nsr_gradsq
                    (partial_derivative k (\y. lift(nsr_cut R y))) x)` THEN
  SUBGOAL_THEN `sqrt S <= nsr_C2 / R pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_MESON_TAC[NSR_CUT_DERIV_BOUNDS]; ALL_TAC] THEN
  ABBREV_TAC `s = sum(1..3) (\j. drop(partial_derivative j
                    (partial_derivative j (\y. lift(nsr_cut R y))) x))` THEN
  SUBGOAL_THEN `s pow 2 <= &3 * S` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "S"] THEN
    REWRITE_TAC[NSR_FLUX_GRADSQ_EXPAND; SUM_3] THEN
    MATCH_MP_TAC(REAL_ARITH
     `x pow 2 <= &3 * (a pow 2 + b pow 2 + c pow 2) /\
      &0 <= a1 /\ &0 <= a2 /\ &0 <= b1 /\ &0 <= b2 /\ &0 <= c1 /\ &0 <= c2
      ==> x pow 2 <= &3 * ((a pow 2 + a1 + a2) + (b1 + b pow 2 + b2) +
                            (c1 + c2 + c pow 2))`) THEN
    REWRITE_TAC[NSR_FLUX_SUM3_SQ; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    REWRITE_TAC[NSR_FLUX_GRADSQ_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt(&3 * S)` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM POW_2_SQRT_ABS] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SQRT_MUL; REAL_POS] THEN
    REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[SQRT_POS_LE; REAL_POS; GSYM real_div]]);;

(* Second partials and Laplacian of chi = psi^8.                            *)
let NSR_FLUX_CUT8_PD2 = prove
 (`!R j x. &0 < R
     ==> drop(partial_derivative j (partial_derivative j (\y. lift(nsr_cut R y pow 8))) x) =
         &56 * nsr_cut R x pow 6 * drop(partial_derivative j (\y. lift(nsr_cut R y)) x) pow 2 +
         &8 * nsr_cut R x pow 7 *
         drop(partial_derivative j (partial_derivative j (\y. lift(nsr_cut R y))) x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NSR_FLUX_CUT_POW_PD_FUN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `(\y:real^3. lift(nsr_cut R y pow 7)) differentiable at x /\
                (\y:real^3. lift(drop(partial_derivative j (\y. lift(nsr_cut R y)) y)))
                  differentiable at x`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSR_FLUX_SMOOTH_DIFF THEN
    ASM_SIMP_TAC[NSR_FLUX_CUT_POW_SMOOTH] THEN
    REWRITE_TAC[LIFT_DROP; ETA_AX] THEN MATCH_MP_TAC NSR_FLUX_SMOOTH_PD THEN
    ASM_SIMP_TAC[NSR_KERN_CUT_BASIC];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`j:num`; `&8`;
     `\y:real^3. nsr_cut R y pow 7 * drop(partial_derivative j (\y. lift(nsr_cut R y)) y)`;
     `x:real^3`] NSR_FLUX_PD_LCMUL)) THEN
  ANTS_TAC THENL [MATCH_MP_TAC NSR_FLUX_DIFF_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
    [`j:num`; `\y:real^3. nsr_cut R y pow 7`;
     `\y:real^3. drop(partial_derivative j (\y. lift(nsr_cut R y)) y)`;
     `x:real^3`] NSR_FLUX_PD_LMUL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NSR_FLUX_CUT_POW_PD] THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC);;

let NSR_FLUX_CUT8_LAP = prove
 (`!R x. &0 < R
     ==> drop(nsr_lap (\y. lift(nsr_cut R y pow 8)) x) =
         &56 * nsr_cut R x pow 6 * nsr_gradsq (\y. lift(nsr_cut R y)) x +
         &8 * nsr_cut R x pow 7 *
         sum(1..3) (\j. drop(partial_derivative j
                               (partial_derivative j (\y. lift(nsr_cut R y))) x))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NSR_EW_DROP_LAP; NSR_FLUX_CUT8_PD2; NSR_FLUX_GRADSQ_EXPAND; SUM_3] THEN
  REAL_ARITH_TAC);;

(* |c p a| <= c b for 0 <= c, 0 <= p <= 1 and |a| <= b.                        *)
let NSR_FLUX_ABS_MUL_LE = prove
 (`!c p a b. &0 <= c /\ &0 <= p /\ p <= &1 /\ abs a <= b ==> abs(c * p * a) <= c * b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

(* |Lap chi_R| <= (8 sqrt 3 C2 + 56 C1^2) / R^2.                              *)
let NSR_FLUX_CUT8_LAP_BOUND = prove
 (`!R x. &0 < R
     ==> abs(drop(nsr_lap (\y. lift(nsr_cut R y pow 8)) x)) <=
         (&8 * sqrt(&3) * nsr_C2 + &56 * nsr_C1 pow 2) / R pow 2`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NSR_FLUX_CUT8_LAP] THEN
  SUBGOAL_THEN `(&8 * sqrt(&3) * nsr_C2 + &56 * nsr_C1 pow 2) / R pow 2 =
                &56 * (nsr_C1 / R) pow 2 + &8 * (sqrt(&3) * nsr_C2 / R pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_DIV; real_div] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `abs a <= x /\ abs b <= y ==> abs(a + b) <= x + y`) THEN
  CONJ_TAC THEN MATCH_MP_TAC NSR_FLUX_ABS_MUL_LE THEN
  ASM_SIMP_TAC[NSR_FLUX_CUT_POW_BOUNDS; REAL_POS; NSR_FLUX_CUT_LAP] THEN
  ASM_SIMP_TAC[NSR_FLUX_GRADSQ_POS; NSR_FLUX_CUT_GRAD;
               REAL_ARITH `&0 <= x ==> abs x = x`]);;

print_string "NSR_FLUX_F1_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Fragment f2: an L^p layer on R^3 for continuous fields with bounded      *)
(* support, square integrals, bounds of lnorm by integrals, Hoelder for     *)
(* rpow products and for signed scalar products (6/5, 6), rpow algebra.     *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_CS_LSPACE = prove
 (`!(f:real^3->real^N) r p.
     &0 < p /\ f continuous_on (:real^3) /\ (!x. r < norm x ==> f x = vec 0)
     ==> f IN lspace (:real^3) p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_LSPACE_COMPACT_SUPPORT THEN
  ASM_REWRITE_TAC[bounded; IN_ELIM_THM] THEN EXISTS_TAC `r:real` THEN
  ASM_MESON_TAC[REAL_NOT_LT]);;

let NSR_FLUX_CS_ABSINT = prove
 (`!(f:real^3->real^N) r.
     f continuous_on (:real^3) /\ (!x. r < norm x ==> f x = vec 0)
     ==> f absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LSPACE_1] THEN
  MATCH_MP_TAC NSR_FLUX_CS_LSPACE THEN EXISTS_TAC `r:real` THEN
  ASM_REWRITE_TAC[REAL_LT_01]);;

let NSR_FLUX_CS_ABSINT_REAL = prove
 (`!(g:real^3->real) r.
     (\x. lift(g x)) continuous_on (:real^3) /\ (!x. r < norm x ==> g x = &0)
     ==> (\x. lift(g x)) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_FLUX_CS_ABSINT THEN
  EXISTS_TAC `r:real` THEN ASM_SIMP_TAC[LIFT_NUM]);;

let NSR_FLUX_CS_LSPACE_REAL = prove
 (`!(g:real^3->real) r p.
     &0 < p /\ (\x. lift(g x)) continuous_on (:real^3) /\ (!x. r < norm x ==> g x = &0)
     ==> (\x. lift(g x)) IN lspace (:real^3) p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_FLUX_CS_LSPACE THEN
  EXISTS_TAC `r:real` THEN ASM_SIMP_TAC[LIFT_NUM]);;

(* Square integrals of L2 fields.                                           *)
let NSR_FLUX_L2_SQ = prove
 (`!(f:real^3->real^N).
     f IN lspace (:real^3) (&2)
     ==> (\x. lift(norm(f x) pow 2)) absolutely_integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(norm(f x) pow 2))) =
         lnorm (:real^3) (&2) f pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LSPACE_IMP_INTEGRABLE) THEN
  REWRITE_TAC[RPOW_POW] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
    ASM_REWRITE_TAC[IN_UNIV; DIMINDEX_1; FORALL_1; GSYM drop; LIFT_DROP; REAL_LE_POW_2];
    MP_TAC(ISPECL [`(:real^3)`; `&2`; `f:real^3->real^N`] LNORM_RPOW) THEN
    ASM_REWRITE_TAC[RPOW_POW] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SIMP_TAC[]]);;

let NSR_FLUX_LNORM_SQ_LE = prove
 (`!(f:real^3->real^N) m.
     f IN lspace (:real^3) (&2) /\ lnorm (:real^3) (&2) f <= m
     ==> &0 <= m /\ lnorm (:real^3) (&2) f pow 2 <= m pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= lnorm (:real^3) (&2) (f:real^3->real^N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LNORM_POS_LE]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]);;

(* Bounds of lnorm by integrals of pointwise majorants.                     *)
let NSR_FLUX_LNORM_LE_INTEGRAL = prove
 (`!(f:real^3->real^N) (g:real^3->real) p.
     &0 < p /\ f IN lspace (:real^3) p /\ (\x. lift(g x)) integrable_on (:real^3) /\
     (!x. norm(f x) rpow p <= g x)
     ==> lnorm (:real^3) p f <= drop(integral (:real^3) (\x. lift(g x))) rpow inv p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lnorm] THEN MATCH_MP_TAC RPOW_LE2 THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LSPACE_IMP_INTEGRABLE) THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    ASM_SIMP_TAC[LIFT_DROP; RPOW_POS_LE; NORM_POS_LE];
    MATCH_MP_TAC INTEGRAL_DROP_LE THEN ASM_REWRITE_TAC[LIFT_DROP]]);;

let NSR_FLUX_INV2 = prove
 (`inv(&2) = &1 / &2`,
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let NSR_FLUX_L2_LE_INTEGRAL = prove
 (`!(f:real^3->real^N) (g:real^3->real).
     f IN lspace (:real^3) (&2) /\ (\x. lift(g x)) integrable_on (:real^3) /\
     (!x. norm(f x) pow 2 <= g x)
     ==> lnorm (:real^3) (&2) f <= sqrt(drop(integral (:real^3) (\x. lift(g x))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= drop(integral (:real^3) (\x. lift((g:real^3->real) x)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_POS THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
    ASM_MESON_TAC[REAL_LE_POW_2; REAL_LE_TRANS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RPOW_SQRT; GSYM NSR_FLUX_INV2] THEN
  MATCH_MP_TAC NSR_FLUX_LNORM_LE_INTEGRAL THEN
  ASM_REWRITE_TAC[RPOW_POW] THEN REAL_ARITH_TAC);;

(* rpow algebra.                                                            *)
let NSR_FLUX_RPOW_32 = prove
 (`!x. &0 <= x ==> x rpow (&3 / &2) = x * sqrt x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&3 / &2 = &1 + &1 / &2` SUBST1_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_ADD_ALT; REAL_ARITH `~(&1 + &1 / &2 = &0)`] THEN
  ASM_SIMP_TAC[RPOW_SQRT; REAL_ARITH `&1 = &(1)`; RPOW_POW; REAL_POW_1]);;

let NSR_FLUX_RPOW_FRAC = prove
 (`!x k n. &0 <= x /\ ~(n = 0) ==> x rpow (&k / &n) = (x pow k) rpow (inv(&n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RPOW_POW] THEN
  ASM_SIMP_TAC[RPOW_RPOW; real_div]);;

let NSR_FLUX_RPOW_RPOW_EQ = prove
 (`!x a b c. &0 <= x /\ a * b = c ==> (x rpow a) rpow b = x rpow c`,
  SIMP_TAC[RPOW_RPOW]);;

(* Hoelder for products of rpow powers of nonnegative functions.             *)
let NSR_FLUX_HOELDER_RPOW = prove
 (`!(a:real^3->real) (b:real^3->real) al be p q P Q.
     &1 < p /\ &1 < q /\ inv p + inv q = &1 /\ &0 < al /\ &0 < be /\
     al * p = P /\ be * q = Q /\
     (!x. &0 <= a x /\ &0 <= b x) /\
     (\x. lift(a x)) measurable_on (:real^3) /\ (\x. lift(b x)) measurable_on (:real^3) /\
     (\x. lift(a x rpow P)) integrable_on (:real^3) /\
     (\x. lift(b x rpow Q)) integrable_on (:real^3)
     ==> (\x. lift(a x rpow al * b x rpow be)) integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(a x rpow al * b x rpow be))) <=
         drop(integral (:real^3) (\x. lift(a x rpow P))) rpow inv p *
         drop(integral (:real^3) (\x. lift(b x rpow Q))) rpow inv q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^3. (a:real^3->real) x rpow al`;
                 `\x:real^3. (b:real^3->real) x rpow be`; `p:real`; `q:real`]
    NSR_HOELDER_REAL) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(!x:real^3. ((a:real^3->real) x rpow al) rpow p = a x rpow P) /\
                (!x:real^3. ((b:real^3->real) x rpow be) rpow q = b x rpow Q)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC NSR_FLUX_RPOW_RPOW_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RPOW_POS_LE] THEN CONJ_TAC THEN
  MATCH_MP_TAC MEASURABLE_ON_LIFT_RPOW THEN ASM_REWRITE_TAC[]);;

(* Hoelder (6/5, 6) for a signed product of scalars.                         *)
let NSR_FLUX_HOELDER_65_6 = prove
 (`!(f:real^3->real) (g:real^3->real).
     (\x. lift(f x)) IN lspace (:real^3) (&6 / &5) /\
     (\x. lift(g x)) IN lspace (:real^3) (&6) /\
     (\x. lift(f x * g x)) integrable_on (:real^3)
     ==> abs(drop(integral (:real^3) (\x. lift(f x * g x)))) <=
         lnorm (:real^3) (&6 / &5) (\x. lift(f x)) *
         lnorm (:real^3) (&6) (\x. lift(g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^3)`; `&6 / &5`; `&6`; `\x:real^3. lift(f x)`;
                 `\x:real^3. lift(g x)`] HOELDER_INEQUALITY_FULL) THEN
  ASM_REWRITE_TAC[NORM_LIFT] THEN
  ANTS_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_ABS_MUL] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^3) (\x. lift(abs((f:real^3->real) x * g x))))` THEN
  ASM_REWRITE_TAC[GSYM NORM_1] THEN MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
  ASM_REWRITE_TAC[LIFT_DROP; NORM_LIFT; REAL_LE_REFL]);;

(* Pull a constant out of a real integral (integrable integrand).           *)
let NSR_FLUX_INTEGRAL_CMUL = prove
 (`!(a:real^3->real) c.
     (\x. lift(a x)) integrable_on (:real^3)
     ==> (\x. lift(c * a x)) integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(c * a x))) =
         c * drop(integral (:real^3) (\x. lift(a x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  ASM_SIMP_TAC[INTEGRABLE_CMUL; INTEGRAL_CMUL; DROP_CMUL]);;

(* A real a <= b + e c for all e > 0 is at most b.                           *)
let NSR_FLUX_LE_EPS = prove
 (`!a b c. (!e. &0 < e ==> a <= b + e * c) ==> a <= b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(REAL_ARITH `~(b < a) ==> a <= b`) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(a - b) / (&2 * (abs c + &1))`) THEN
  SUBGOAL_THEN `&0 < &2 * (abs c + &1)` ASSUME_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_SUB_LT] THEN
  SUBGOAL_THEN `(a - b) / (&2 * (abs c + &1)) * c <= (a - b) / &2` MP_TAC THENL
   [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(a - b) / (&2 * (abs c + &1)) * (abs c + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_SUB_LT];
      REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < &2 * (abs c + &1)` THEN CONV_TAC REAL_FIELD]);;

print_string "NSR_FLUX_F2_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Fragment f3: continuity layer for lifted real functions, support facts of *)
(* the cutoff powers, and the bounds NSR_COUPLING_BOUND (5.1),               *)
(* NSR_LAPLACIAN_TERM_BOUND (5.2) and NSR_TRANSPORT_BOUND (5.3).               *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_CONT_LCONST = prove
 (`!c. (\x:real^3. lift c) continuous_on (:real^3)`,
  REWRITE_TAC[CONTINUOUS_ON_CONST]);;

let NSR_FLUX_CONT_LMUL = prove
 (`!(f:real^3->real) g.
     (\x. lift(f x)) continuous_on (:real^3) /\ (\x. lift(g x)) continuous_on (:real^3)
     ==> (\x. lift(f x * g x)) continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF]);;

let NSR_FLUX_CONT_LADD = prove
 (`!(f:real^3->real) g.
     (\x. lift(f x)) continuous_on (:real^3) /\ (\x. lift(g x)) continuous_on (:real^3)
     ==> (\x. lift(f x + g x)) continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD] THEN
  MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[]);;

let NSR_FLUX_CONT_LSUB = prove
 (`!(f:real^3->real) g.
     (\x. lift(f x)) continuous_on (:real^3) /\ (\x. lift(g x)) continuous_on (:real^3)
     ==> (\x. lift(f x - g x)) continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[]);;

let NSR_FLUX_CONT_LPOW = prove
 (`!(f:real^3->real) n.
     (\x. lift(f x)) continuous_on (:real^3)
     ==> (\x. lift(f x pow n)) continuous_on (:real^3)`,
  REWRITE_TAC[CONTINUOUS_ON_LIFT_POW]);;

let NSR_FLUX_CONT_LABS = prove
 (`!(f:real^3->real).
     (\x. lift(f x)) continuous_on (:real^3)
     ==> (\x. lift(abs(f x))) continuous_on (:real^3)`,
  REWRITE_TAC[CONTINUOUS_ON_LIFT_ABS]);;

let NSR_FLUX_CONT_LSUM = prove
 (`!(f:num->real^3->real) n.
     (!k. 1 <= k /\ k <= n ==> (\x. lift(f k x)) continuous_on (:real^3))
     ==> (\x. lift(sum(1..n) (\k. f k x))) continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUM; o_DEF] THEN
  MP_TAC(ISPECL [`(:real^3)`; `\k (x:real^3). lift((f:num->real^3->real) k x)`; `1..n`]
    CONTINUOUS_ON_VSUM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG]);;

let NSR_FLUX_CONT_LCOMP = prove
 (`!(f:real^3->real^N) k.
     f continuous_on (:real^3) ==> (\x. lift(f x$k)) continuous_on (:real^3)`,
  REWRITE_TAC[CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE]);;

let NSR_FLUX_CONT_LNORM = prove
 (`!(f:real^3->real^N).
     f continuous_on (:real^3) ==> (\x. lift(norm(f x))) continuous_on (:real^3)`,
  REWRITE_TAC[CONTINUOUS_ON_LIFT_NORM_COMPOSE]);;

let NSR_FLUX_CONT_LDROP = prove
 (`!(f:real^3->real^1).
     f continuous_on (:real^3) ==> (\x. lift(drop(f x))) continuous_on (:real^3)`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NSR_FLUX_CONT_SMOOTH = prove
 (`!(f:real^3->real^N). smooth_map_on (:real^3) f ==> f continuous_on (:real^3)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON]);;

(* A recursive continuity tactic for lifted polynomial expressions, with    *)
(* the leaves given in the list ths.                                         *)
let NSR_FLUX_CONT_TAC ths =
  let base = FIRST (map MATCH_ACCEPT_TAC (ths @ [NSR_FLUX_CONT_LCONST])) in
  let rec tac g =
    (base ORELSE
     (MATCH_MP_TAC NSR_FLUX_CONT_LMUL THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NSR_FLUX_CONT_LADD THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NSR_FLUX_CONT_LSUB THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NSR_FLUX_CONT_LPOW THEN tac) ORELSE
     (MATCH_MP_TAC NSR_FLUX_CONT_LABS THEN tac) ORELSE
     (MATCH_MP_TAC NSR_FLUX_CONT_LSUM THEN GEN_TAC THEN DISCH_TAC THEN tac)) g in
  tac;;

(* The same with all assumptions as leaves.                                  *)
let NSR_FLUX_CONT_ASM_TAC = W(fun (asl,w) -> NSR_FLUX_CONT_TAC (map snd asl));;

let NSR_FLUX_LAP_CONT = prove
 (`!(f:real^3->real^N). smooth_map_on (:real^3) f ==> nsr_lap f continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `nsr_lap (f:real^3->real^N) =
                (\x. vsum(1..3) (\j. partial_derivative j (partial_derivative j f) x))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; nsr_lap]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(:real^3)`;
                 `\j:num. partial_derivative j (partial_derivative j (f:real^3->real^N))`;
                 `1..3`] CONTINUOUS_ON_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  ASM_SIMP_TAC[NSR_FLUX_SMOOTH_PD]);;

(* ------------------------------------------------------------------------- *)
(* Support and continuity facts of the cutoff powers.                       *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_CUT_POW_ZERO = prove
 (`!R n x. &0 < R /\ ~(n = 0) /\ &2 * R <= norm x ==> nsr_cut R x pow n = &0`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REAL_POW_EQ_0] THEN
  ASM_MESON_TAC[NSR_KERN_CUT_BASIC]);;

let NSR_FLUX_CUT_POW_CONT = prove
 (`!R n. &0 < R ==> (\x. lift(nsr_cut R x pow n)) continuous_on (:real^3)`,
  SIMP_TAC[NSR_FLUX_CUT_POW_SMOOTH; NSR_FLUX_CONT_SMOOTH]);;

let NSR_FLUX_CUT_CONT = prove
 (`!R. &0 < R ==> (\x. lift(nsr_cut R x)) continuous_on (:real^3)`,
  SIMP_TAC[NSR_KERN_CUT_BASIC; NSR_FLUX_CONT_SMOOTH]);;

let NSR_FLUX_CUT_PD_CONT = prove
 (`!R k. &0 < R
         ==> (\x. lift(drop(partial_derivative k (\y. lift(nsr_cut R y)) x)))
               continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_FLUX_CONT_SMOOTH THEN
  MATCH_MP_TAC NSR_FLUX_SMOOTH_LPD THEN ASM_SIMP_TAC[NSR_KERN_CUT_BASIC]);;

(* B = || psi^4 W ||_6 is a finite L6 norm for continuous W.                  *)
let NSR_FLUX_BL6 = prove
 (`!R (W:real^3->real^3).
     &0 < R /\ W continuous_on (:real^3)
     ==> (\x. nsr_cut R x pow 4 % W x) IN lspace (:real^3) (&6) /\
         &0 <= nsr_bl6 R W /\
         drop(integral (:real^3) (\x. lift(norm(nsr_cut R x pow 4 % W x) rpow &6))) =
         nsr_bl6 R W rpow &6`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. nsr_cut R x pow 4 % (W:real^3->real^3) x) IN lspace (:real^3) (&6)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_FLUX_CS_LSPACE THEN EXISTS_TAC `&2 * R` THEN
    REWRITE_TAC[REAL_ARITH `&0 < &6`] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_SIMP_TAC[o_DEF; NSR_FLUX_CUT_POW_CONT];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`R:real`; `4`; `x:real^3`] NSR_FLUX_CUT_POW_ZERO) THEN
      ANTS_TAC THENL [REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
                      SIMP_TAC[VECTOR_MUL_LZERO]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[nsr_bl6; LNORM_POS_LE; LNORM_RPOW; REAL_ARITH `~(&6 = &0)`]);;

(* ------------------------------------------------------------------------- *)
(* (5.1) Coupling: |int chi sum_ij W_i W_j d_j U_i| <= G E.                   *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_DOUBLE_SUM_BOUND = prove
 (`!(t:num->num->real) (a:num->num->real) c.
     (!i j. abs(t i j) <= c * abs(a i j))
     ==> abs(sum(1..3) (\i. sum(1..3) (\j. t i j))) <=
         c * sum(1..3) (\i. sum(1..3) (\j. abs(a i j)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..3) (\i. sum(1..3) (\j. abs((t:num->num->real) i j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(1..3) (\i. abs(sum(1..3) (\j. (t:num->num->real) i j)))` THEN
    REWRITE_TAC[SUM_ABS_NUMSEG] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
    REWRITE_TAC[SUM_ABS_NUMSEG];
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
    ASM_REWRITE_TAC[]]);;

(* The pointwise coupling bound |c sum_ij w_i w_j A_ij| <= G c |w|^2.        *)
let NSR_FLUX_COUPLING_PTWISE = prove
 (`!(w:real^3) (A:num->num->real) c G.
     &0 <= c /\ sum(1..3) (\i. sum(1..3) (\j. abs(A i j))) <= G
     ==> abs(c * sum(1..3) (\i. sum(1..3) (\j. w$i * w$j * A i j))) <=
         G * c * norm(w) pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= c ==> abs c = c`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `c * (norm(w:real^3) pow 2 *
                   sum(1..3) (\i. sum(1..3) (\j. abs((A:num->num->real) i j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NSR_FLUX_DOUBLE_SUM_BOUND THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_POW_2; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS; COMPONENT_LE_NORM];
    MATCH_MP_TAC(REAL_ARITH `c * n * S <= c * n * G ==> c * (n * S) <= G * c * n`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]]);;

let NSR_COUPLING_BOUND = prove
 (`!R (W:real^3->real^3) (U:real^3->real^3) G.
     &0 < R /\ W continuous_on (:real^3) /\ smooth_map_on (:real^3) U /\
     (!x. sum(1..3) (\i. sum(1..3) (\j. abs(partial_derivative j U x$i))) <= G)
     ==> abs(drop(integral (:real^3)
               (\x. lift(nsr_cut R x pow 8 *
                         sum(1..3) (\i. sum(1..3) (\j.
                           W x$i * W x$j * partial_derivative j U x$i)))))) <=
         G * nsr_energy R W`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. (\x. lift((W:real^3->real^3) x$k)) continuous_on (:real^3)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_FLUX_CONT_LCOMP]; ALL_TAC] THEN
  SUBGOAL_THEN `!j k. (\x. lift(partial_derivative j (U:real^3->real^3) x$k))
                        continuous_on (:real^3)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC NSR_FLUX_CONT_LCOMP THEN
    MATCH_MP_TAC NSR_FLUX_CONT_SMOOTH THEN ASM_SIMP_TAC[NSR_FLUX_SMOOTH_PD; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. lift(norm((W:real^3->real^3) x))) continuous_on (:real^3)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_FLUX_CONT_LNORM]; ALL_TAC] THEN
  MP_TAC(SPECL [`R:real`; `8`] NSR_FLUX_CUT_POW_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:real^3. &2 * R < norm x ==> nsr_cut R x pow 8 = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_FLUX_CUT_POW_ZERO THEN
    REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(nsr_cut R x pow 8 * norm((W:real^3->real^3) x) pow 2))
      integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_FLUX_CS_ABSINT_REAL THEN EXISTS_TAC `&2 * R` THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO] THEN NSR_FLUX_CONT_ASM_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[nsr_energy] THEN
  MP_TAC(ISPECL [`\x:real^3. nsr_cut R x pow 8 * norm((W:real^3->real^3) x) pow 2`;
                 `G:real`] NSR_FLUX_INTEGRAL_CMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM NORM_1] THEN MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
  ASM_REWRITE_TAC[IN_UNIV; LIFT_DROP; NORM_LIFT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_FLUX_CS_ABSINT_REAL THEN EXISTS_TAC `&2 * R` THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO] THEN NSR_FLUX_CONT_ASM_TAC;
    X_GEN_TAC `x:real^3` THEN MATCH_MP_TAC NSR_FLUX_COUPLING_PTWISE THEN
    ASM_SIMP_TAC[NSR_FLUX_CUT_POW_BOUNDS]]);;

(* ------------------------------------------------------------------------- *)
(* (5.2) Laplacian term: |int Lap chi |W|^2| <= C_L m^2 / R^2.                 *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_CL_POS = prove
 (`&0 <= &8 * sqrt(&3) * nsr_C2 + &56 * nsr_C1 pow 2`,
  MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
  REWRITE_TAC[REAL_POS; REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[SQRT_POS_LE; REAL_POS] THEN
  MP_TAC NSR_CUT_DERIV_BOUNDS THEN REAL_ARITH_TAC);;

let NSR_LAPLACIAN_TERM_BOUND = prove
 (`!R (W:real^3->real^3) m.
     &0 < R /\ W continuous_on (:real^3) /\ W IN lspace (:real^3) (&2) /\
     lnorm (:real^3) (&2) W <= m
     ==> abs(drop(integral (:real^3)
               (\x. lift(drop(nsr_lap (\y. lift(nsr_cut R y pow 8)) x) * norm(W x) pow 2)))) <=
         (&8 * sqrt(&3) * nsr_C2 + &56 * nsr_C1 pow 2) * m pow 2 / R pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^3. lift(drop(nsr_lap (\y. lift(nsr_cut R y pow 8)) x) *
                     norm((W:real^3->real^3) x) pow 2)) =
    (\x. lift(norm(W x) pow 2 * drop(nsr_lap (\y. lift(nsr_cut R y pow 8)) x)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; REAL_MUL_SYM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^3. norm((W:real^3->real^3) x) pow 2`;
                 `\x:real^3. drop(nsr_lap (\y. lift(nsr_cut R y pow 8)) x)`;
                 `(&8 * sqrt(&3) * nsr_C2 + &56 * nsr_C1 pow 2) / R pow 2`]
    NSR_L1_LINF_PAIRING) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[NSR_FLUX_L2_SQ; NSR_FLUX_CUT8_LAP_BOUND] THEN
    MATCH_MP_TAC NSR_FLUX_CONT_LDROP THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NSR_FLUX_LAP_CONT THEN
    ASM_SIMP_TAC[NSR_FLUX_CUT_POW_SMOOTH];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[REAL_ABS_POW; REAL_ABS_NORM] THEN
  ASM_SIMP_TAC[NSR_FLUX_L2_SQ] THEN
  MP_TAC(ISPECL [`W:real^3->real^3`; `m:real`] NSR_FLUX_LNORM_SQ_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&8 * sqrt(&3) * nsr_C2 + &56 * nsr_C1 pow 2) / R pow 2 * m pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE; NSR_FLUX_CL_POS];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

print_string "NSR_FLUX_F3_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Fragment f4: the transport flux (5.3), NSR_TRANSPORT_BOUND:               *)
(* int (grad chi . V) |W|^2 with V = W on supp grad chi, bounded through     *)
(* |grad chi| <= 8 C1 R^-1 psi^7 and Hoelder (4, 4/3) on psi^6 |W|^3 =        *)
(* (psi^4 |W|)^(3/2) |W|^(3/2).                                               *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_TRANSPORT_DENSITY = prove
 (`!R (W:real^3->real^3) (V:real^3->real^3) x.
     &0 < R /\ (!x. R <= norm x ==> V x = W x)
     ==> sum(1..3) (\k. drop(partial_derivative k (\y. lift(nsr_cut R y pow 8)) x) *
                        V x$k) =
         &8 * nsr_cut R x pow 7 *
         sum(1..3) (\k. drop(partial_derivative k (\y. lift(nsr_cut R y)) x) * W x$k)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NSR_FLUX_CUT_POW_PD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_CASES_TAC `R <= norm(x:real^3)` THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[SUM_3] THEN CONV_TAC REAL_RING;
    SUBGOAL_THEN `!k. partial_derivative k (\y. lift(nsr_cut R y)) (x:real^3) = vec 0`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC NSR_FLUX_CUT_PD_INNER THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[DROP_VEC; SUM_3] THEN REAL_ARITH_TAC]]);;

let NSR_FLUX_POW2_RPOW32 = prove
 (`!t. &0 <= t ==> (t pow 2) rpow (&3 / &2) = t pow 3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RPOW_POW] THEN
  ASM_SIMP_TAC[RPOW_RPOW] THEN AP_TERM_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let NSR_FLUX_TRANSPORT_IDENTITY = prove
 (`!R (W:real^3->real^3) x.
     &0 < R
     ==> norm(nsr_cut R x pow 4 % W x) rpow (&3 / &2) * norm(W x) rpow (&3 / &2) =
         nsr_cut R x pow 6 * norm(W x) pow 3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RPOW_MUL; NORM_MUL] THEN
  MP_TAC(SPECL [`R:real`; `4`; `x:real^3`] NSR_FLUX_CUT_POW_BOUNDS) THEN
  MP_TAC(SPECL [`R:real`; `2`; `x:real^3`] NSR_FLUX_CUT_POW_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  SUBGOAL_THEN `(nsr_cut R x pow 4 * norm((W:real^3->real^3) x)) * norm(W x) =
                (nsr_cut R x pow 2 * norm(W x)) pow 2` SUBST1_TAC THENL
   [CONV_TAC REAL_RING; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= nsr_cut R x pow 2 * norm((W:real^3->real^3) x)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  ASM_SIMP_TAC[NSR_FLUX_POW2_RPOW32] THEN CONV_TAC REAL_RING);;

(* int psi^6 |W|^3 <= B^(3/2) ||W||_2^(3/2).                                    *)
let NSR_FLUX_HOELDER_TRANSPORT = prove
 (`!R (W:real^3->real^3).
     &0 < R /\ W continuous_on (:real^3) /\ W IN lspace (:real^3) (&2)
     ==> (\x. lift(nsr_cut R x pow 6 * norm(W x) pow 3)) integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(nsr_cut R x pow 6 * norm(W x) pow 3))) <=
         (nsr_bl6 R W * sqrt(nsr_bl6 R W)) *
         (lnorm (:real^3) (&2) W * sqrt(lnorm (:real^3) (&2) W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_BL6) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. nsr_cut R x pow 4 % (W:real^3->real^3) x) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_SIMP_TAC[o_DEF; NSR_FLUX_CUT_POW_CONT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^3. norm(nsr_cut R x pow 4 % (W:real^3->real^3) x)`;
                 `\x:real^3. norm((W:real^3->real^3) x)`;
                 `&3 / &2`; `&3 / &2`; `&4`; `&4 / &3`; `&6`; `&2`]
    NSR_FLUX_HOELDER_RPOW) THEN
  REWRITE_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
      MATCH_MP_TAC NSR_FLUX_CONT_LNORM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
      MATCH_MP_TAC NSR_FLUX_CONT_LNORM THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP LSPACE_IMP_INTEGRABLE o
        check (fun th -> can (find_term ((=) `&6`)) (concl th))) THEN
      REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP LSPACE_IMP_INTEGRABLE o
        check (fun th -> concl th = `(W:real^3->real^3) IN lspace (:real^3) (&2)`)) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSR_FLUX_TRANSPORT_IDENTITY] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `drop(integral (:real^3) (\x. lift(norm((W:real^3->real^3) x) rpow &2))) =
                lnorm (:real^3) (&2) W rpow &2`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[LNORM_RPOW; REAL_ARITH `~(&2 = &0)`]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lnorm (:real^3) (&2) (W:real^3->real^3)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LNORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `(nsr_bl6 R W rpow &6) rpow inv(&4) = nsr_bl6 R W * sqrt(nsr_bl6 R W) /\
                (lnorm (:real^3) (&2) W rpow &2) rpow inv(&4 / &3) =
                lnorm (:real^3) (&2) W * sqrt(lnorm (:real^3) (&2) (W:real^3->real^3))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[RPOW_RPOW] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_SIMP_TAC[NSR_FLUX_RPOW_32];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* Pointwise: |8 psi^7 (grad psi . W) |W|^2| <= 8 C1 R^-1 psi^6 |W|^3.           *)
let NSR_FLUX_TRANSPORT_PTWISE = prove
 (`!R (W:real^3->real^3) x.
     &0 < R
     ==> abs((&8 * nsr_cut R x pow 7 *
              sum(1..3) (\k. drop(partial_derivative k (\y. lift(nsr_cut R y)) x) *
                             W x$k)) * norm(W x) pow 2) <=
         (&8 * nsr_C1 / R) * (nsr_cut R x pow 6 * norm(W x) pow 3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NSR_FLUX_GRAD_DOT] THEN
  ABBREV_TAC `s = nsr_grad (\y. lift(nsr_cut R y)) x dot (W:real^3->real^3) x` THEN
  ABBREV_TAC `n = norm((W:real^3->real^3) x)` THEN
  SUBGOAL_THEN `abs s <= nsr_C1 / R * n` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "n"] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(nsr_grad (\y. lift(nsr_cut R y)) x) * norm((W:real^3->real^3) x)` THEN
    REWRITE_TAC[NORM_CAUCHY_SCHWARZ_ABS] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[NSR_FLUX_CUT_GRAD; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  MP_TAC(SPECL [`R:real`; `7`; `x:real^3`] NSR_FLUX_CUT_POW_BOUNDS) THEN
  MP_TAC(SPECL [`R:real`; `6`; `7`; `x:real^3`] NSR_FLUX_CUT_POW_MONO) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`; REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&8 * nsr_cut R x pow 6 * (nsr_C1 / R * n)) * n pow 2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING]);;

let NSR_TRANSPORT_BOUND = prove
 (`!R (W:real^3->real^3) (V:real^3->real^3) m.
     &0 < R /\ smooth_map_on (:real^3) W /\ V continuous_on (:real^3) /\
     W IN lspace (:real^3) (&2) /\ lnorm (:real^3) (&2) W <= m /\
     (!x. R <= norm x ==> V x = W x)
     ==> abs(drop(integral (:real^3)
               (\x. lift(sum(1..3) (\k. drop(partial_derivative k
                                              (\y. lift(nsr_cut R y pow 8)) x) * V x$k) *
                         norm(W x) pow 2)))) <=
         &8 * nsr_C1 * m * sqrt m / R * (nsr_bl6 R W * sqrt(nsr_bl6 R W))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NSR_FLUX_TRANSPORT_DENSITY] THEN
  SUBGOAL_THEN `(W:real^3->real^3) continuous_on (:real^3)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_FLUX_CONT_SMOOTH]; ALL_TAC] THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_HOELDER_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^3. nsr_cut R x pow 6 * norm((W:real^3->real^3) x) pow 3`;
                 `&8 * nsr_C1 / R`] NSR_FLUX_INTEGRAL_CMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^3)
                (\x. lift((&8 * nsr_C1 / R) *
                          (nsr_cut R x pow 6 * norm((W:real^3->real^3) x) pow 3))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM NORM_1] THEN MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
    ASM_REWRITE_TAC[IN_UNIV; LIFT_DROP; NORM_LIFT; NSR_FLUX_TRANSPORT_PTWISE] THEN
    ASM_SIMP_TAC[NSR_FLUX_TRANSPORT_PTWISE] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_FLUX_CS_ABSINT_REAL THEN EXISTS_TAC `&2 * R` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`R:real`; `7`] NSR_FLUX_CUT_POW_CONT) THEN
      MP_TAC(SPEC `R:real` NSR_FLUX_CUT_PD_CONT) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `!k. (\x. lift((W:real^3->real^3) x$k)) continuous_on (:real^3)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_FLUX_CONT_LCOMP]; ALL_TAC] THEN
      SUBGOAL_THEN `(\x. lift(norm((W:real^3->real^3) x))) continuous_on (:real^3)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_FLUX_CONT_LNORM]; ALL_TAC] THEN
      NSR_FLUX_CONT_ASM_TAC;
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`R:real`; `7`; `x:real^3`] NSR_FLUX_CUT_POW_ZERO) THEN
      ANTS_TAC THENL [REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`W:real^3->real^3`; `m:real`] NSR_FLUX_LNORM_SQ_LE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= lnorm (:real^3) (&2) (W:real^3->real^3)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LNORM_POS_LE]; ALL_TAC] THEN
    MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_BL6) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&8 * nsr_C1 / R) * ((nsr_bl6 R W * sqrt(nsr_bl6 R W)) * (m * sqrt m))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        MP_TAC NSR_CUT_DERIV_BOUNDS THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(nsr_bl6 R W * sqrt(nsr_bl6 R W)) *
                  (lnorm (:real^3) (&2) W * sqrt(lnorm (:real^3) (&2) (W:real^3->real^3)))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; SQRT_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[SQRT_POS_LE; SQRT_MONO_LE];
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]]);;

print_string "NSR_FLUX_F4_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Fragment f5: the localized stress in L^(6/5), NSR_TENSOR_L65:             *)
(* || psi^2 W_i W_j ||_(6/5) <= B^(1/2) ||W||_2^(3/2) by                     *)
(* Hoelder (10, 10/9) on (psi^4 |W|)^(3/5) |W|^(9/5), and                       *)
(* || psi^2 W_i U_j ||_(6/5) <= ||W||_2 ||U||_3 by Hoelder (5/3, 5/2).           *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_RPOW_MUL_RPOW = prove
 (`!x y a b c. &0 <= x /\ &0 <= y
               ==> (x rpow a * y rpow b) rpow c = x rpow (a * c) * y rpow (b * c)`,
  SIMP_TAC[RPOW_MUL; RPOW_RPOW]);;

let NSR_FLUX_RPOW_ID_65 = prove
 (`!t w. &0 <= t /\ &0 <= w
         ==> (t pow 4 * w) rpow (&3 / &5) * w rpow (&9 / &5) =
             (t pow 2 * w pow 2) rpow (&6 / &5)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= t pow 4 * w /\ &0 <= t pow 2 * w pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSR_FLUX_RPOW_FRAC; ARITH_EQ] THEN REWRITE_TAC[GSYM RPOW_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RING);;

(* The quadratic part: |f| <= psi^2 |W|^2 gives ||f||_(6/5) <= B^(1/2) ||W||^(3/2). *)
let NSR_FLUX_L65_QUAD = prove
 (`!(f:real^3->real) R (W:real^3->real^3).
     &0 < R /\ W continuous_on (:real^3) /\ W IN lspace (:real^3) (&2) /\
     (\x. lift(f x)) IN lspace (:real^3) (&6 / &5) /\
     (!x. abs(f x) <= nsr_cut R x pow 2 * norm(W x) pow 2)
     ==> lnorm (:real^3) (&6 / &5) (\x. lift(f x)) <=
         sqrt(nsr_bl6 R W) * (lnorm (:real^3) (&2) W * sqrt(lnorm (:real^3) (&2) W))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_BL6) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. nsr_cut R x pow 4 % (W:real^3->real^3) x) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_SIMP_TAC[o_DEF; NSR_FLUX_CUT_POW_CONT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lnorm (:real^3) (&2) (W:real^3->real^3)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LNORM_POS_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^3. norm(nsr_cut R x pow 4 % (W:real^3->real^3) x)`;
                 `\x:real^3. norm((W:real^3->real^3) x)`;
                 `&3 / &5`; `&9 / &5`; `&10`; `&10 / &9`; `&6`; `&2`]
    NSR_FLUX_HOELDER_RPOW) THEN
  REWRITE_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
      MATCH_MP_TAC NSR_FLUX_CONT_LNORM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
      MATCH_MP_TAC NSR_FLUX_CONT_LNORM THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP LSPACE_IMP_INTEGRABLE o
        check (fun th -> can (find_term ((=) `&6`)) (concl th))) THEN
      REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP LSPACE_IMP_INTEGRABLE o
        check (fun th -> concl th = `(W:real^3->real^3) IN lspace (:real^3) (&2)`)) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(integral (:real^3) (\x. lift(norm((W:real^3->real^3) x) rpow &2))) =
                lnorm (:real^3) (&2) W rpow &2`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[LNORM_RPOW; REAL_ARITH `~(&2 = &0)`]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^3)
                (\x. lift(norm(nsr_cut R x pow 4 % (W:real^3->real^3) x) rpow (&3 / &5) *
                          norm(W x) rpow (&9 / &5)))) rpow inv(&6 / &5)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSR_FLUX_LNORM_LE_INTEGRAL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[NORM_MUL; NORM_LIFT] THEN
    MP_TAC(SPECL [`R:real`; `1`; `x:real^3`] NSR_FLUX_CUT_POW_BOUNDS) THEN
    ASM_REWRITE_TAC[REAL_POW_1] THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs(nsr_cut R x pow 4) = nsr_cut R x pow 4` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_ABS_REFL; REAL_POW_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[NSR_FLUX_RPOW_ID_65; NORM_POS_LE] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(nsr_bl6 R W rpow &6 rpow inv(&10) *
               (lnorm (:real^3) (&2) (W:real^3->real^3) rpow &2) rpow inv(&10 / &9))
              rpow inv(&6 / &5)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
    MATCH_MP_TAC INTEGRAL_DROP_POS THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
    SIMP_TAC[REAL_LE_MUL; RPOW_POS_LE; NORM_POS_LE];
    ASM_SIMP_TAC[RPOW_RPOW] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_SIMP_TAC[NSR_FLUX_RPOW_MUL_RPOW] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_SIMP_TAC[RPOW_SQRT; NSR_FLUX_RPOW_32; REAL_LE_REFL]]);;

(* The cross part: |f| <= |W| |U| gives ||f||_(6/5) <= ||W||_2 ||U||_3.          *)
let NSR_FLUX_L65_CROSS = prove
 (`!(f:real^3->real) (W:real^3->real^3) (U:real^3->real^3).
     W continuous_on (:real^3) /\ U continuous_on (:real^3) /\
     W IN lspace (:real^3) (&2) /\ U IN lspace (:real^3) (&3) /\
     (\x. lift(f x)) IN lspace (:real^3) (&6 / &5) /\
     (!x. abs(f x) <= norm(W x) * norm(U x))
     ==> lnorm (:real^3) (&6 / &5) (\x. lift(f x)) <=
         lnorm (:real^3) (&2) W * lnorm (:real^3) (&3) U`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= lnorm (:real^3) (&2) (W:real^3->real^3) /\
                &0 <= lnorm (:real^3) (&3) (U:real^3->real^3)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LNORM_POS_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^3. norm((W:real^3->real^3) x)`;
                 `\x:real^3. norm((U:real^3->real^3) x)`;
                 `&6 / &5`; `&6 / &5`; `&5 / &3`; `&5 / &2`; `&2`; `&3`]
    NSR_FLUX_HOELDER_RPOW) THEN
  REWRITE_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
      MATCH_MP_TAC NSR_FLUX_CONT_LNORM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
      MATCH_MP_TAC NSR_FLUX_CONT_LNORM THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP LSPACE_IMP_INTEGRABLE o
        check (fun th -> concl th = `(W:real^3->real^3) IN lspace (:real^3) (&2)`)) THEN
      REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP LSPACE_IMP_INTEGRABLE o
        check (fun th -> concl th = `(U:real^3->real^3) IN lspace (:real^3) (&3)`)) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(integral (:real^3) (\x. lift(norm((W:real^3->real^3) x) rpow &2))) =
                lnorm (:real^3) (&2) W rpow &2 /\
                drop(integral (:real^3) (\x. lift(norm((U:real^3->real^3) x) rpow &3))) =
                lnorm (:real^3) (&3) U rpow &3`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[LNORM_RPOW; REAL_ARITH `~(&2 = &0) /\ ~(&3 = &0)`]; ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^3)
                (\x. lift(norm((W:real^3->real^3) x) rpow (&6 / &5) *
                          norm((U:real^3->real^3) x) rpow (&6 / &5)))) rpow inv(&6 / &5)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSR_FLUX_LNORM_LE_INTEGRAL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[NORM_LIFT; GSYM RPOW_MUL] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `((lnorm (:real^3) (&2) (W:real^3->real^3) rpow &2) rpow inv(&5 / &3) *
               (lnorm (:real^3) (&3) (U:real^3->real^3) rpow &3) rpow inv(&5 / &2))
              rpow inv(&6 / &5)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
    MATCH_MP_TAC INTEGRAL_DROP_POS THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
    SIMP_TAC[REAL_LE_MUL; RPOW_POS_LE; NORM_POS_LE];
    ASM_SIMP_TAC[RPOW_RPOW] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_SIMP_TAC[NSR_FLUX_RPOW_MUL_RPOW] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_ARITH `&1 = &(1)`; RPOW_POW; REAL_POW_1; REAL_LE_REFL]]);;

let NSR_FLUX_QUAD_PTWISE = prove
 (`!c (w:real^3) i j. &0 <= c ==> abs(c * w$i * w$j) <= c * norm w pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POW_2] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS; COMPONENT_LE_NORM]);;

let NSR_FLUX_CROSS_PTWISE = prove
 (`!c (w:real^3) (u:real^3) i j.
     &0 <= c /\ c <= &1
     ==> abs(c * w$i * u$j) <= norm w * norm u /\
         abs(c * u$i * w$j) <= norm w * norm u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * norm(w:real^3) * norm(u:real^3)`;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * norm(u:real^3) * norm(w:real^3)`] THEN
  (CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC]) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
  (CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC]) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS; COMPONENT_LE_NORM]);;

let NSR_TENSOR_L65 = prove
 (`!R (W:real^3->real^3) (U:real^3->real^3) m U3 i j.
     &0 < R /\ W continuous_on (:real^3) /\ U continuous_on (:real^3) /\
     W IN lspace (:real^3) (&2) /\ lnorm (:real^3) (&2) W <= m /\
     U IN lspace (:real^3) (&3) /\ lnorm (:real^3) (&3) U <= U3 /\
     1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> (\x. lift(nsr_cut R x pow 2 * nsr_tensor W U i j x)) IN lspace (:real^3) (&6 / &5) /\
         lnorm (:real^3) (&6 / &5) (\x. lift(nsr_cut R x pow 2 * nsr_tensor W U i j x)) <=
         m * sqrt m * sqrt(nsr_bl6 R W) + &2 * m * U3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. lift(nsr_cut R x pow 2 * nsr_tensor W U i j x)) =
    (\x. lift(nsr_cut R x pow 2 * (W:real^3->real^3) x$i * W x$j) +
         (lift(nsr_cut R x pow 2 * W x$i * (U:real^3->real^3) x$j) +
          lift(nsr_cut R x pow 2 * U x$i * W x$j)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; nsr_tensor; GSYM LIFT_ADD] THEN GEN_TAC THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. (\x. lift((W:real^3->real^3) x$k)) continuous_on (:real^3)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_FLUX_CONT_LCOMP]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. (\x. lift((U:real^3->real^3) x$k)) continuous_on (:real^3)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_FLUX_CONT_LCOMP]; ALL_TAC] THEN
  MP_TAC(SPECL [`R:real`; `2`] NSR_FLUX_CUT_POW_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:real^3. &2 * R < norm x ==> nsr_cut R x pow 2 = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_FLUX_CUT_POW_ZERO THEN
    REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(nsr_cut R x pow 2 * (W:real^3->real^3) x$i * W x$j))
      IN lspace (:real^3) (&6 / &5) /\
    (\x. lift(nsr_cut R x pow 2 * W x$i * (U:real^3->real^3) x$j))
      IN lspace (:real^3) (&6 / &5) /\
    (\x. lift(nsr_cut R x pow 2 * U x$i * W x$j)) IN lspace (:real^3) (&6 / &5)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NSR_FLUX_CS_LSPACE_REAL THEN
    EXISTS_TAC `&2 * R` THEN ASM_SIMP_TAC[REAL_MUL_LZERO] THEN
    (CONJ_TAC THENL [REAL_ARITH_TAC; NSR_FLUX_CONT_ASM_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(nsr_cut R x pow 2 * W x$i * (U:real^3->real^3) x$j) +
         lift(nsr_cut R x pow 2 * U x$i * (W:real^3->real^3) x$j))
      IN lspace (:real^3) (&6 / &5)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LSPACE_ADD THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LSPACE_ADD THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^3. &0 <= nsr_cut R x pow 2 /\ nsr_cut R x pow 2 <= &1`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_FLUX_CUT_POW_BOUNDS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `lnorm (:real^3) (&6 / &5) (\x. lift(nsr_cut R x pow 2 * (W:real^3->real^3) x$i * W x$j))
    <= sqrt(nsr_bl6 R W) * (lnorm (:real^3) (&2) W * sqrt(lnorm (:real^3) (&2) W))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_FLUX_L65_QUAD THEN ASM_SIMP_TAC[NSR_FLUX_QUAD_PTWISE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lnorm (:real^3) (&6 / &5) (\x. lift(nsr_cut R x pow 2 * W x$i * (U:real^3->real^3) x$j))
    <= lnorm (:real^3) (&2) (W:real^3->real^3) * lnorm (:real^3) (&3) U /\
    lnorm (:real^3) (&6 / &5) (\x. lift(nsr_cut R x pow 2 * U x$i * (W:real^3->real^3) x$j))
    <= lnorm (:real^3) (&2) W * lnorm (:real^3) (&3) (U:real^3->real^3)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSR_FLUX_L65_CROSS THEN
    ASM_SIMP_TAC[NSR_FLUX_CROSS_PTWISE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lnorm (:real^3) (&2) (W:real^3->real^3) /\
                &0 <= lnorm (:real^3) (&3) (U:real^3->real^3) /\
                &0 <= nsr_bl6 R W`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LNORM_POS_LE; NSR_FLUX_BL6]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `lnorm (:real^3) (&6 / &5) (\x. lift(nsr_cut R x pow 2 * (W:real^3->real^3) x$i * W x$j)) +
    lnorm (:real^3) (&6 / &5)
      (\x. lift(nsr_cut R x pow 2 * W x$i * (U:real^3->real^3) x$j) +
           lift(nsr_cut R x pow 2 * U x$i * W x$j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LNORM_TRIANGLE THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`(:real^3)`; `&6 / &5`;
                 `\x. lift(nsr_cut R x pow 2 * (W:real^3->real^3) x$i * (U:real^3->real^3) x$j)`;
                 `\x. lift(nsr_cut R x pow 2 * (U:real^3->real^3) x$i * (W:real^3->real^3) x$j)`]
    LNORM_TRIANGLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `sqrt(nsr_bl6 R W) * (lnorm (:real^3) (&2) (W:real^3->real^3) *
                         sqrt(lnorm (:real^3) (&2) W)) <= sqrt(nsr_bl6 R W) * (m * sqrt m) /\
    lnorm (:real^3) (&2) W * lnorm (:real^3) (&3) (U:real^3->real^3) <= m * U3`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[SQRT_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[SQRT_POS_LE; SQRT_MONO_LE];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NSR_FLUX_F5_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Fragment f6: tests, the gradient of a scalar field as an L2 vector field, *)
(* and the Leibniz bound for zeta R^e phi used by the local term (8.2):       *)
(*   ||grad(zeta R^e phi)||_2 <= ||grad phi||_2 + (C1 / R) ||phi||_2           *)
(* for zeta = psi_R, from the L2 bound of R^e (unit nsr_riesz_l2) applied to   *)
(* phi and to each d_k phi.                                                   *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_TEST_CONT = prove
 (`!(phi:real^3->real^N). nsr_test phi ==> phi continuous_on (:real^3)`,
  SIMP_TAC[nsr_test; NSR_FLUX_CONT_SMOOTH]);;

let NSR_FLUX_TEST_LSPACE = prove
 (`!(phi:real^3->real^N) p. &0 < p /\ nsr_test phi ==> phi IN lspace (:real^3) p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_LSPACE_COMPACT_SUPPORT THEN
  ASM_MESON_TAC[nsr_test; NSR_FLUX_CONT_SMOOTH]);;

let NSR_FLUX_TEST_PD = prove
 (`!(phi:real^3->real^N) k. nsr_test phi ==> nsr_test (partial_derivative k phi)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_EW_TEST_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[nsr_test] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSR_FLUX_SMOOTH_PD THEN ASM_MESON_TAC[nsr_test];
    REWRITE_TAC[bounded; IN_ELIM_THM] THEN EXISTS_TAC `r:real` THEN
    X_GEN_TAC `x:real^3` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN
    ASM_MESON_TAC[REAL_LT_IMP_LE]]);;

let NSR_FLUX_RIESZ_E_SMOOTH = prove
 (`!e i j (phi:real^3->real^1).
     &0 < e /\ nsr_test phi ==> smooth_map_on (:real^3) (nsr_riesz_e e i j phi)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_riesz_e] THEN
  MP_TAC(ISPECL [`nsr_K e i j`; `phi:real^3->real^1`] NSR_CONV_SMOOTH_KERNEL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NSR_NEWTON_DERIVS]; SIMP_TAC[]]);;

(* The gradient of a scalar field as a vector field.                          *)
let NSR_FLUX_GRAD_ALT = prove
 (`!(f:real^3->real^1).
     nsr_grad f = (\x. (lambda k. drop(partial_derivative k f x)):real^3)`,
  REWRITE_TAC[FUN_EQ_THM; nsr_grad]);;

let NSR_FLUX_CONT_LAMBDA = prove
 (`!(g:num->real^3->real).
     (!k. 1 <= k /\ k <= 3 ==> (\x. lift(g k x)) continuous_on (:real^3))
     ==> (\x. (lambda k. g k x):real^3) continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_3]);;

let NSR_FLUX_GRAD_CONT = prove
 (`!(f:real^3->real^1).
     smooth_map_on (:real^3) f ==> nsr_grad f continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NSR_FLUX_GRAD_ALT] THEN
  MATCH_MP_TAC NSR_FLUX_CONT_LAMBDA THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN MATCH_MP_TAC NSR_FLUX_CONT_SMOOTH THEN
  ASM_SIMP_TAC[NSR_FLUX_SMOOTH_PD]);;

let NSR_FLUX_NORM_LAMBDA3 = prove
 (`!(g:num->real). norm((lambda k. g k):real^3) pow 2 = sum(1..3) (\k. g k pow 2)`,
  REWRITE_TAC[NORM_POW_2; DOT_3; SUM_3] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

let NSR_FLUX_L2GRAD_LNORM = prove
 (`!(f:real^3->real^1).
     nsr_grad f IN lspace (:real^3) (&2)
     ==> nsr_l2grad f = lnorm (:real^3) (&2) (nsr_grad f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_l2grad; GSYM NSR_FLUX_NORM_GRAD_POW2] THEN
  MP_TAC(ISPEC `nsr_grad (f:real^3->real^1)` NSR_FLUX_L2_SQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[POW_2_SQRT; LNORM_POS_LE]);;

let NSR_FLUX_TEST_GRAD_L2 = prove
 (`!(f:real^3->real^1). nsr_test f ==> nsr_grad f IN lspace (:real^3) (&2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_EW_TEST_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NSR_FLUX_CS_LSPACE THEN EXISTS_TAC `r:real` THEN
  REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSR_FLUX_GRAD_CONT THEN ASM_MESON_TAC[nsr_test];
    REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_grad] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; VEC_COMPONENT] THEN
    SUBGOAL_THEN `!k. partial_derivative k (f:real^3->real^1) x = vec 0`
      (fun th -> REWRITE_TAC[th; DROP_VEC]) THEN
    ASM_MESON_TAC[REAL_LT_IMP_LE]]);;

(* The gradient of psi_R vanishes for |x| > 2R.                               *)
let NSR_FLUX_CUT_VANISH = prove
 (`!R. &0 < R
       ==> !x. &2 * R < norm x
               ==> lift(nsr_cut R x) = vec 0 /\
                   (!k. partial_derivative k (\y. lift(nsr_cut R y)) x = vec 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\y:real^3. lift(nsr_cut R y)`; `&2 * R`] NSR_EW_VANISH_BALL) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
    MP_TAC(SPEC `R:real` NSR_KERN_CUT_BASIC) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    SIMP_TAC[]]);;

let NSR_FLUX_CUT_GRAD_SUPPORT = prove
 (`!R x. &0 < R /\ &2 * R < norm x ==> nsr_grad (\y. lift(nsr_cut R y)) x = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_grad] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; VEC_COMPONENT] THEN
  ASM_SIMP_TAC[NSR_FLUX_CUT_VANISH; DROP_VEC]);;

(* The Leibniz bound for zeta R^e phi, zeta = psi_R.                          *)
let NSR_FLUX_RIESZ_CUT = prove
 (`!e i j R (phi:real^3->real^1).
     &0 < e /\ &0 < R /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi
     ==> nsr_test (\x. nsr_cut R x % nsr_riesz_e e i j phi x) /\
         nsr_l2grad (\x. nsr_cut R x % nsr_riesz_e e i j phi x) <=
         nsr_l2grad phi + nsr_C1 / R * lnorm (:real^3) (&2) phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\x. lift(nsr_cut R x))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_KERN_CUT_BASIC]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (nsr_riesz_e e i j (phi:real^3->real^1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_FLUX_RIESZ_E_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. nsr_test (partial_derivative k (phi:real^3->real^1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_FLUX_TEST_PD]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. smooth_map_on (:real^3)
                      (nsr_riesz_e e i j (partial_derivative k (phi:real^3->real^1)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_FLUX_RIESZ_E_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. nsr_riesz_e e i j (partial_derivative k (phi:real^3->real^1))
          IN lspace (:real^3) (&2) /\
        lnorm (:real^3) (&2) (nsr_riesz_e e i j (partial_derivative k phi)) <=
        lnorm (:real^3) (&2) (partial_derivative k phi)`
  ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC NSR_RIESZ_E_L2 THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
  MP_TAC(ISPECL [`e:real`; `i:num`; `j:num`; `phi:real^3->real^1`] NSR_RIESZ_E_L2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* smoothness and support of F = zeta R^e phi *)
  SUBGOAL_THEN `smooth_map_on (:real^3)
                  (\x. nsr_cut R x % nsr_riesz_e e i j (phi:real^3->real^1) x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(:real^3)`; `\x:real^3. lift(nsr_cut R x)`;
                   `nsr_riesz_e e i j (phi:real^3->real^1)`]
      SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^3. &2 * R < norm x ==> nsr_cut R x = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `R:real` NSR_KERN_CUT_BASIC) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[nsr_test; bounded; IN_ELIM_THM] THEN EXISTS_TAC `&2 * R` THEN
    X_GEN_TAC `x:real^3` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[VECTOR_MUL_LZERO];
    ALL_TAC] THEN
  (* the gradient of F *)
  SUBGOAL_THEN
   `!x. nsr_grad (\x. nsr_cut R x % nsr_riesz_e e i j (phi:real^3->real^1) x) x =
        nsr_cut R x %
        ((lambda k. drop(nsr_riesz_e e i j (partial_derivative k phi) x)):real^3) +
        drop(nsr_riesz_e e i j phi x) % nsr_grad (\y. lift(nsr_cut R y)) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^3` THEN REWRITE_TAC[nsr_grad] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
             DIMINDEX_3] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `\y:real^3. lift(nsr_cut R y)`;
                   `nsr_riesz_e e i j (phi:real^3->real^1)`; `x:real^3`]
      PARTIAL_DERIVATIVE_MUL) THEN
    REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NSR_FLUX_SMOOTH_DIFF THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[NSR_RIESZ_E_DERIV; DROP_ADD; DROP_CMUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the two pieces are continuous with compact support, hence in L2 *)
  SUBGOAL_THEN
   `(\x. nsr_cut R x %
         ((lambda k. drop(nsr_riesz_e e i j (partial_derivative k (phi:real^3->real^1)) x)):real^3)) IN lspace (:real^3) (&2) /\
    (\x. drop(nsr_riesz_e e i j phi x) % nsr_grad (\y. lift(nsr_cut R y)) x)
      IN lspace (:real^3) (&2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSR_FLUX_CS_LSPACE THEN EXISTS_TAC `&2 * R` THEN
    REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
    ASM_SIMP_TAC[VECTOR_MUL_LZERO; NSR_FLUX_CUT_GRAD_SUPPORT; VECTOR_MUL_RZERO] THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF] THENL
     [ASM_SIMP_TAC[NSR_FLUX_CUT_CONT] THEN MATCH_MP_TAC NSR_FLUX_CONT_LAMBDA THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
      MATCH_MP_TAC NSR_FLUX_CONT_SMOOTH THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[NSR_FLUX_GRAD_CONT; LIFT_DROP; ETA_AX; NSR_FLUX_CONT_SMOOTH]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsr_grad (\x. nsr_cut R x % nsr_riesz_e e i j (phi:real^3->real^1) x) =
    (\x. nsr_cut R x %
         ((lambda k. drop(nsr_riesz_e e i j (partial_derivative k phi) x)):real^3) +
         drop(nsr_riesz_e e i j phi x) % nsr_grad (\y. lift(nsr_cut R y)) x)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nsr_grad (\x. nsr_cut R x % nsr_riesz_e e i j (phi:real^3->real^1) x)
      IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LSPACE_ADD THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSR_FLUX_L2GRAD_LNORM] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `lnorm (:real^3) (&2)
      (\x. nsr_cut R x %
           ((lambda k. drop(nsr_riesz_e e i j (partial_derivative k (phi:real^3->real^1)) x)):real^3)) +
    lnorm (:real^3) (&2)
      (\x. drop(nsr_riesz_e e i j phi x) % nsr_grad (\y. lift(nsr_cut R y)) x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LNORM_TRIANGLE THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
   [(* the first piece: bounded by ||grad phi||_2 through the L2 bound of R^e *)
    SUBGOAL_THEN
     `!k. (\x. lift(norm(nsr_riesz_e e i j (partial_derivative k (phi:real^3->real^1)) x)
                      pow 2)) integrable_on (:real^3) /\
          drop(integral (:real^3)
                 (\x. lift(norm(nsr_riesz_e e i j (partial_derivative k phi) x) pow 2))) =
          lnorm (:real^3) (&2) (nsr_riesz_e e i j (partial_derivative k phi)) pow 2`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPEC `nsr_riesz_e e i j (partial_derivative k (phi:real^3->real^1))`
        NSR_FLUX_L2_SQ) THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\k (x:real^3). norm(nsr_riesz_e e i j
                       (partial_derivative k (phi:real^3->real^1)) x) pow 2`; `3`]
      NSR_EW_INTEGRAL_SUM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sqrt(drop(integral (:real^3)
                  (\x. lift(sum(1..3) (\k. norm(nsr_riesz_e e i j
                          (partial_derivative k (phi:real^3->real^1)) x) pow 2)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSR_FLUX_L2_LE_INTEGRAL THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:real^3` THEN REWRITE_TAC[NORM_MUL; REAL_POW_MUL] THEN
      REWRITE_TAC[NSR_FLUX_NORM_LAMBDA3; NORM_1; REAL_POW2_ABS] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
                               REWRITE_TAC[REAL_LE_POW_2]] THEN
      ASM_SIMP_TAC[NSR_FLUX_CUT_POW_BOUNDS];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[nsr_l2grad; nsr_gradsq] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    SUBGOAL_THEN
     `!k. (\x. lift(norm(partial_derivative k (phi:real^3->real^1) x) pow 2))
            integrable_on (:real^3) /\
          drop(integral (:real^3)
                 (\x. lift(norm(partial_derivative k phi x) pow 2))) =
          lnorm (:real^3) (&2) (partial_derivative k phi) pow 2`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPEC `partial_derivative k (phi:real^3->real^1)` NSR_FLUX_L2_SQ) THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; NSR_FLUX_TEST_LSPACE;
                   REAL_ARITH `&0 < &2`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\k (x:real^3). norm(partial_derivative k (phi:real^3->real^1) x) pow 2`;
                   `3`] NSR_EW_INTEGRAL_SUM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_LE_NUMSEG THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[LNORM_POS_LE];
    (* the second piece: bounded by (C1 / R) ||phi||_2 *)
    SUBGOAL_THEN `&0 <= nsr_C1 / R` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MP_TAC NSR_CUT_DERIV_BOUNDS THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `lnorm (:real^3) (&2)
                  (\x. (nsr_C1 / R) % nsr_riesz_e e i j (phi:real^3->real^1) x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LNORM_MONO THEN EXISTS_TAC `{}:real^3->bool` THEN
      ASM_SIMP_TAC[LSPACE_CMUL; NEGLIGIBLE_EMPTY; REAL_ARITH `&0 <= &2`; ETA_AX;
                   IN_DIFF; IN_UNIV; NOT_IN_EMPTY] THEN
      X_GEN_TAC `x:real^3` THEN REWRITE_TAC[NORM_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      REWRITE_TAC[GSYM NORM_1] THEN GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[NSR_FLUX_CUT_GRAD; NORM_POS_LE];
      ASM_SIMP_TAC[LNORM_MUL; REAL_ARITH `~(&2 = &0)`; ETA_AX;
                   REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]]);;

print_string "NSR_FLUX_F6_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Fragment f7: the test phi = 8 psi^5 (grad psi . W) of the local term       *)
(* smoothness and support, ||phi||_2 <= 8 C1 m / R, and                      *)
(*   ||grad phi||_2 <= 8 (5 C1^2 + C2) m / R^2 + 8 C1 A / R                    *)
(* from d_l phi = 8 [5 psi^4 d_l psi (grad psi . W) + psi^5 (d_l grad psi . W) *)
(*                  + psi^5 (grad psi . d_l W)].                                *)
(* ------------------------------------------------------------------------- *)

(* A recursive smoothness tactic for lifted polynomial expressions.           *)
let NSR_FLUX_SMOOTH_TAC ths =
  let base = FIRST (map MATCH_ACCEPT_TAC (ths @ [NSR_FLUX_SMOOTH_LCONST])) in
  let rec tac g =
    (base ORELSE
     (MATCH_MP_TAC NSR_FLUX_SMOOTH_LMUL THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NSR_FLUX_SMOOTH_LADD THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NSR_FLUX_SMOOTH_LPOW THEN tac) ORELSE
     (MATCH_MP_TAC NSR_FLUX_SMOOTH_LSUM THEN GEN_TAC THEN DISCH_TAC THEN tac)) g in
  tac;;

let NSR_FLUX_SMOOTH_ASM_TAC = W(fun (asl,w) -> NSR_FLUX_SMOOTH_TAC (map snd asl));;

(* The smooth building blocks of phi and of its partials.                     *)
let NSR_FLUX_PHI_BLOCKS = prove
 (`!R (W:real^3->real^3).
     &0 < R /\ smooth_map_on (:real^3) W
     ==> smooth_map_on (:real^3) (\x. lift(nsr_cut R x)) /\
         (!k. smooth_map_on (:real^3)
                (\x. lift(drop(partial_derivative k (\z. lift(nsr_cut R z)) x)))) /\
         (!k l. smooth_map_on (:real^3)
                (\x. lift(drop(partial_derivative l
                                (partial_derivative k (\z. lift(nsr_cut R z))) x)))) /\
         (!k. smooth_map_on (:real^3) (\x. lift(W x$k))) /\
         (!k l. smooth_map_on (:real^3) (\x. lift(partial_derivative l W x$k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\z. lift(nsr_cut R z))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_KERN_CUT_BASIC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[LIFT_DROP; ETA_AX; NSR_FLUX_SMOOTH_PD; NSR_FLUX_SMOOTH_LCOMP]);;

let NSR_FLUX_PHI_TEST = prove
 (`!R (W:real^3->real^3).
     &0 < R /\ smooth_map_on (:real^3) W
     ==> nsr_test (\y. lift(&8 * nsr_cut R y pow 5 *
                             sum(1..3) (\k. drop(partial_derivative k
                                                  (\z. lift(nsr_cut R z)) y) *
                                            W y$k))) /\
         (!y. &2 * R <= norm y
              ==> lift(&8 * nsr_cut R y pow 5 *
                       sum(1..3) (\k. drop(partial_derivative k
                                            (\z. lift(nsr_cut R z)) y) * W y$k)) =
                  vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_PHI_BLOCKS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. &2 * R <= norm y
        ==> lift(&8 * nsr_cut R y pow 5 *
                 sum(1..3) (\k. drop(partial_derivative k
                                      (\z. lift(nsr_cut R z)) y) *
                                (W:real^3->real^3) y$k)) = vec 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`R:real`; `5`; `y:real^3`] NSR_FLUX_CUT_POW_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; LIFT_NUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[nsr_test] THEN CONJ_TAC THENL
   [NSR_FLUX_SMOOTH_ASM_TAC;
    REWRITE_TAC[bounded; IN_ELIM_THM] THEN EXISTS_TAC `&2 * R` THEN
    X_GEN_TAC `y:real^3` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* The partials of phi.                                                         *)
let NSR_FLUX_PHI_PD = prove
 (`!R (W:real^3->real^3) l x.
     &0 < R /\ smooth_map_on (:real^3) W
     ==> drop(partial_derivative l
               (\y. lift(&8 * nsr_cut R y pow 5 *
                         sum(1..3) (\k. drop(partial_derivative k
                                              (\z. lift(nsr_cut R z)) y) *
                                        W y$k))) x) =
         &8 * (nsr_cut R x pow 5 *
               sum(1..3) (\k. drop(partial_derivative k (\z. lift(nsr_cut R z)) x) *
                              partial_derivative l W x$k +
                              drop(partial_derivative l
                                    (partial_derivative k (\z. lift(nsr_cut R z))) x) *
                              W x$k) +
               (&5 * nsr_cut R x pow 4 *
                drop(partial_derivative l (\z. lift(nsr_cut R z)) x)) *
               sum(1..3) (\k. drop(partial_derivative k (\z. lift(nsr_cut R z)) x) *
                              W x$k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_PHI_BLOCKS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. (\y. lift(drop(partial_derivative k (\z. lift(nsr_cut R z)) y) *
                  (W:real^3->real^3) y$k)) differentiable at x`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NSR_FLUX_SMOOTH_DIFF THEN NSR_FLUX_SMOOTH_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. lift(sum(1..3) (\k. drop(partial_derivative k (\z. lift(nsr_cut R z)) y) *
                             (W:real^3->real^3) y$k))) differentiable at x /\
    (\y. lift(nsr_cut R y pow 5)) differentiable at x /\
    (\y. lift(nsr_cut R y pow 5 *
              sum(1..3) (\k. drop(partial_derivative k (\z. lift(nsr_cut R z)) y) *
                             W y$k))) differentiable at x`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NSR_FLUX_SMOOTH_DIFF THEN
    NSR_FLUX_SMOOTH_ASM_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`l:num`; `&8`;
     `\y:real^3. nsr_cut R y pow 5 *
                 sum(1..3) (\k. drop(partial_derivative k (\z. lift(nsr_cut R z)) y) *
                                (W:real^3->real^3) y$k)`;
     `x:real^3`] NSR_FLUX_PD_LCMUL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
    [`l:num`; `\y:real^3. nsr_cut R y pow 5`;
     `\y:real^3. sum(1..3) (\k. drop(partial_derivative k (\z. lift(nsr_cut R z)) y) *
                                (W:real^3->real^3) y$k)`;
     `x:real^3`] NSR_FLUX_PD_LMUL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NSR_FLUX_CUT_POW_PD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(BETA_RULE(ISPECL
    [`l:num`;
     `\k (y:real^3). drop(partial_derivative k (\z. lift(nsr_cut R z)) y) *
                     (W:real^3->real^3) y$k`; `3`; `x:real^3`] NSR_FLUX_PD_LSUM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN
  MP_TAC(BETA_RULE(ISPECL
    [`l:num`; `\y:real^3. drop(partial_derivative k (\z. lift(nsr_cut R z)) y)`;
     `\y:real^3. (W:real^3->real^3) y$k`; `x:real^3`] NSR_FLUX_PD_LMUL)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSR_FLUX_SMOOTH_DIFF THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[NSR_FLUX_PD_LCOMP; NSR_FLUX_SMOOTH_DIFF] THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

(* |grad psi . v| <= C1 / R |v|.                                              *)
let NSR_FLUX_GRADPSI_DOT = prove
 (`!R (v:real^3) x.
     &0 < R
     ==> abs(sum(1..3) (\k. drop(partial_derivative k (\z. lift(nsr_cut R z)) x) * v$k))
         <= nsr_C1 / R * norm v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NSR_FLUX_GRAD_DOT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(nsr_grad (\z. lift(nsr_cut R z)) x) * norm(v:real^3)` THEN
  REWRITE_TAC[NORM_CAUCHY_SCHWARZ_ABS] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[NSR_FLUX_CUT_GRAD; NORM_POS_LE]);;

let NSR_FLUX_C1R_POS = prove
 (`!R. &0 < R ==> &0 <= nsr_C1 / R`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MP_TAC NSR_CUT_DERIV_BOUNDS THEN REAL_ARITH_TAC);;

let NSR_FLUX_C2R_POS = prove
 (`!R. &0 < R ==> &0 <= nsr_C2 / R pow 2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
  MP_TAC NSR_CUT_DERIV_BOUNDS THEN REAL_ARITH_TAC);;

(* Cauchy-Schwarz in three variables (Lagrange identity).                    *)
let NSR_FLUX_CS3 = prove
 (`!a1 a2 a3 b1 b2 b3.
     (a1 * b1 + a2 * b2 + a3 * b3) pow 2 <=
     (a1 pow 2 + a2 pow 2 + a3 pow 2) * (b1 pow 2 + b2 pow 2 + b3 pow 2)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `a1 * b2 - a2 * b1` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `a1 * b3 - a3 * b1` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `a2 * b3 - a3 * b2` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let NSR_FLUX_MATVEC_BOUND = prove
 (`!(H:num->num->real) (v:real^3).
     sum(1..3) (\l. sum(1..3) (\k. H l k * v$k) pow 2) <=
     sum(1..3) (\l. sum(1..3) (\k. H l k pow 2)) * norm v pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUM_3; NORM_POW_2; DOT_3] THEN
  MP_TAC(SPECL [`(H:num->num->real) 1 1`; `(H:num->num->real) 1 2`;
                `(H:num->num->real) 1 3`; `(v:real^3)$1`; `(v:real^3)$2`;
                `(v:real^3)$3`] NSR_FLUX_CS3) THEN
  MP_TAC(SPECL [`(H:num->num->real) 2 1`; `(H:num->num->real) 2 2`;
                `(H:num->num->real) 2 3`; `(v:real^3)$1`; `(v:real^3)$2`;
                `(v:real^3)$3`] NSR_FLUX_CS3) THEN
  MP_TAC(SPECL [`(H:num->num->real) 3 1`; `(H:num->num->real) 3 2`;
                `(H:num->num->real) 3 3`; `(v:real^3)$1`; `(v:real^3)$2`;
                `(v:real^3)$3`] NSR_FLUX_CS3) THEN
  REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC);;

(* |Hess psi v| <= C2 / R^2 |v|.                                              *)
let NSR_FLUX_HESS_VEC = prove
 (`!R (v:real^3) x.
     &0 < R
     ==> norm((lambda l. sum(1..3) (\k. drop(partial_derivative l
                                (partial_derivative k (\z. lift(nsr_cut R z))) x) *
                              v$k)):real^3)
         <= nsr_C2 / R pow 2 * norm v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  ASM_SIMP_TAC[ARITH_EQ; REAL_LE_MUL; NORM_POS_LE; NSR_FLUX_C2R_POS] THEN
  REWRITE_TAC[NSR_FLUX_NORM_LAMBDA3] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..3) (\l. sum(1..3) (\k. drop(partial_derivative l
                 (partial_derivative k (\z. lift(nsr_cut R z))) x) pow 2)) *
              norm(v:real^3) pow 2` THEN
  CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`\l k. drop(partial_derivative l (partial_derivative k (\z. lift(nsr_cut R z)))
                                     (x:real^3))`; `v:real^3`] NSR_FLUX_MATVEC_BOUND)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN
  MP_TAC(SPECL [`R:real`; `x:real^3`] NSR_FLUX_CUT_HESS) THEN
  ASM_REWRITE_TAC[NSR_FLUX_GRADSQ_EXPAND] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SUM_SWAP_NUMSEG] THEN
  BETA_TAC THEN DISCH_THEN(fun th -> MATCH_ACCEPT_TAC th));;

(* |(grad psi . d_l W)_l|^2 <= (C1 / R)^2 |grad W|^2.                         *)
let NSR_FLUX_GRAD_DW = prove
 (`!R (W:real^3->real^3) x.
     &0 < R
     ==> norm((lambda l. sum(1..3) (\k. drop(partial_derivative k
                                               (\z. lift(nsr_cut R z)) x) *
                                         partial_derivative l W x$k)):real^3) pow 2
         <= (nsr_C1 / R) pow 2 * nsr_gradsq W x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NSR_FLUX_NORM_LAMBDA3; nsr_gradsq; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  REWRITE_TAC[REAL_ABS_POS] THEN ASM_SIMP_TAC[NSR_FLUX_GRADPSI_DOT]);;

(* ||phi||_2 <= 8 C1 m / R.                                                  *)
let NSR_FLUX_PHI_L2 = prove
 (`!R (W:real^3->real^3) m.
     &0 < R /\ smooth_map_on (:real^3) W /\ W IN lspace (:real^3) (&2) /\
     lnorm (:real^3) (&2) W <= m
     ==> lnorm (:real^3) (&2)
           (\y. lift(&8 * nsr_cut R y pow 5 *
                     sum(1..3) (\k. drop(partial_derivative k (\z. lift(nsr_cut R z)) y) *
                                    W y$k))) <= &8 * nsr_C1 * m / R`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_PHI_TEST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `R:real` NSR_FLUX_C1R_POS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(&8 * nsr_C1 / R) = &8 * nsr_C1 / R` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `lnorm (:real^3) (&2) (\y. (&8 * nsr_C1 / R) % (W:real^3->real^3) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LNORM_MONO THEN EXISTS_TAC `{}:real^3->bool` THEN
    ASM_SIMP_TAC[LSPACE_CMUL; NEGLIGIBLE_EMPTY; REAL_ARITH `&0 <= &2`; ETA_AX;
                 IN_DIFF; IN_UNIV; NOT_IN_EMPTY; NSR_FLUX_TEST_LSPACE;
                 REAL_ARITH `&0 < &2`] THEN
    X_GEN_TAC `x:real^3` THEN ASM_REWRITE_TAC[NORM_MUL; NORM_LIFT] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&8 * (nsr_C1 / R * norm((W:real^3->real^3) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSR_FLUX_ABS_MUL_LE THEN
      ASM_SIMP_TAC[NSR_FLUX_CUT_POW_BOUNDS; NSR_FLUX_GRADPSI_DOT; REAL_POS];
      REAL_ARITH_TAC];
    ASM_SIMP_TAC[LNORM_MUL; REAL_ARITH `~(&2 = &0)`; ETA_AX] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&8 * nsr_C1 / R) * m` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS];
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]]);;

(* The gradient of phi as 8 (P1 + P2 + P3).                                   *)
let NSR_FLUX_PHI_GRAD_FORM = prove
 (`!R (W:real^3->real^3).
     &0 < R /\ smooth_map_on (:real^3) W
     ==> nsr_grad (\y. lift(&8 * nsr_cut R y pow 5 *
                             sum(1..3) (\k. drop(partial_derivative k
                                                  (\z. lift(nsr_cut R z)) y) *
                                            W y$k))) =
         (\x. &8 %
              ((&5 * nsr_cut R x pow 4 *
                sum(1..3) (\k. drop(partial_derivative k (\z. lift(nsr_cut R z)) x) *
                               W x$k)) % nsr_grad (\z. lift(nsr_cut R z)) x +
               nsr_cut R x pow 5 %
               ((lambda l. sum(1..3) (\k. drop(partial_derivative l
                                         (partial_derivative k (\z. lift(nsr_cut R z))) x) *
                                       W x$k)):real^3) +
               nsr_cut R x pow 5 %
               ((lambda l. sum(1..3) (\k. drop(partial_derivative k
                                                 (\z. lift(nsr_cut R z)) x) *
                                       partial_derivative l W x$k)):real^3)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; nsr_grad] THEN X_GEN_TAC `x:real^3` THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
           DIMINDEX_3] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[NSR_FLUX_PHI_PD] THEN
  REWRITE_TAC[SUM_3] THEN REAL_ARITH_TAC);;

let NSR_FLUX_P1_BOUND = prove
 (`!R (W:real^3->real^3) x.
     &0 < R
     ==> norm((&5 * nsr_cut R x pow 4 *
               sum(1..3) (\k. drop(partial_derivative k (\z. lift(nsr_cut R z)) x) *
                              W x$k)) % nsr_grad (\z. lift(nsr_cut R z)) x)
         <= (&5 * (nsr_C1 / R) pow 2) * norm(W x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL] THEN
  MP_TAC(SPEC `R:real` NSR_FLUX_C1R_POS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&5 * (nsr_C1 / R * norm((W:real^3->real^3) x))) * nsr_C1 / R` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
    ASM_SIMP_TAC[NSR_FLUX_CUT_GRAD] THEN MATCH_MP_TAC NSR_FLUX_ABS_MUL_LE THEN
    ASM_SIMP_TAC[NSR_FLUX_CUT_POW_BOUNDS; NSR_FLUX_GRADPSI_DOT; REAL_POS];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NSR_FLUX_P2_BOUND = prove
 (`!R (W:real^3->real^3) x.
     &0 < R
     ==> norm(nsr_cut R x pow 5 %
              ((lambda l. sum(1..3) (\k. drop(partial_derivative l
                                        (partial_derivative k (\z. lift(nsr_cut R z))) x) *
                                      W x$k)):real^3))
         <= nsr_C2 / R pow 2 * norm(W x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL] THEN
  MP_TAC(SPECL [`R:real`; `5`; `x:real^3`] NSR_FLUX_CUT_POW_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE; NSR_FLUX_HESS_VEC]);;

let NSR_FLUX_P3_BOUND = prove
 (`!R (W:real^3->real^3) x.
     &0 < R
     ==> norm(nsr_cut R x pow 5 %
              ((lambda l. sum(1..3) (\k. drop(partial_derivative k
                                                (\z. lift(nsr_cut R z)) x) *
                                      partial_derivative l W x$k)):real^3)) pow 2
         <= (nsr_C1 / R) pow 2 * (nsr_cut R x pow 8 * nsr_gradsq W x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL; REAL_POW_MUL] THEN
  MP_TAC(SPECL [`R:real`; `5`; `x:real^3`] NSR_FLUX_CUT_POW_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `nsr_cut R x pow 8 * ((nsr_C1 / R) pow 2 * nsr_gradsq (W:real^3->real^3) x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LE_POW_2; NSR_FLUX_GRAD_DW] THEN
    REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC NSR_FLUX_CUT_POW_MONO THEN ASM_REWRITE_TAC[ARITH];
    REAL_ARITH_TAC]);;

(* Minkowski for three L2 fields with a scalar factor.                        *)
let NSR_FLUX_LNORM3 = prove
 (`!(P1:real^3->real^3) (P2:real^3->real^3) (P3:real^3->real^3) c.
     P1 IN lspace (:real^3) (&2) /\ P2 IN lspace (:real^3) (&2) /\
     P3 IN lspace (:real^3) (&2)
     ==> lnorm (:real^3) (&2) (\x. c % (P1 x + P2 x + P3 x)) <=
         abs c * (lnorm (:real^3) (&2) P1 + lnorm (:real^3) (&2) P2 +
                  lnorm (:real^3) (&2) P3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (P2:real^3->real^3) x + P3 x) IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LSPACE_ADD THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(\x. (P1:real^3->real^3) x + P2 x + P3 x) IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL [`(:real^3)`; `&2`; `P1:real^3->real^3`;
                             `\x. (P2:real^3->real^3) x + P3 x`] LSPACE_ADD)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`(:real^3)`; `&2`; `\x. (P1:real^3->real^3) x + P2 x + P3 x`;
                           `c:real`] LNORM_MUL)) THEN
  ASM_REWRITE_TAC[REAL_ARITH `~(&2 = &0)`] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `lnorm (:real^3) (&2) (P1:real^3->real^3) +
              lnorm (:real^3) (&2) (\x. (P2:real^3->real^3) x + P3 x)` THEN
  CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL [`(:real^3)`; `&2`; `P1:real^3->real^3`;
                             `\x. (P2:real^3->real^3) x + P3 x`] LNORM_TRIANGLE)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; REWRITE_TAC[]];
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a + b <= a + c`) THEN
    MATCH_MP_TAC LNORM_TRIANGLE THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* Continuity of the building blocks of phi.                                  *)
let NSR_FLUX_PHI_BLOCKS_CONT = prove
 (`!R (W:real^3->real^3).
     &0 < R /\ smooth_map_on (:real^3) W
     ==> (\x. lift(nsr_cut R x)) continuous_on (:real^3) /\
         (!k. (\x. lift(drop(partial_derivative k (\z. lift(nsr_cut R z)) x)))
                continuous_on (:real^3)) /\
         (!k l. (\x. lift(drop(partial_derivative l
                              (partial_derivative k (\z. lift(nsr_cut R z))) x)))
                  continuous_on (:real^3)) /\
         (!k. (\x. lift(W x$k)) continuous_on (:real^3)) /\
         (!k l. (\x. lift(partial_derivative l W x$k)) continuous_on (:real^3)) /\
         (\x. lift(norm(W x))) continuous_on (:real^3) /\
         (!l. (\x. lift(norm(partial_derivative l W x))) continuous_on (:real^3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_PHI_BLOCKS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NSR_FLUX_CONT_SMOOTH] THEN CONJ_TAC THEN TRY GEN_TAC THEN
  MATCH_MP_TAC NSR_FLUX_CONT_LNORM THEN MATCH_MP_TAC NSR_FLUX_CONT_SMOOTH THEN
  ASM_SIMP_TAC[NSR_FLUX_SMOOTH_PD; ETA_AX]);;

(* Abstract form of the gradient bound: three L2 pieces with pointwise bounds. *)
let NSR_FLUX_GRAD3_ABSTRACT = prove
 (`!(P1:real^3->real^3) (P2:real^3->real^3) (P3:real^3->real^3) c B
    (W:real^3->real^3) (g:real^3->real) a b.
     P1 IN lspace (:real^3) (&2) /\ P2 IN lspace (:real^3) (&2) /\
     P3 IN lspace (:real^3) (&2) /\ W IN lspace (:real^3) (&2) /\
     &0 <= a /\ &0 <= b /\
     (!x. norm(P1 x) <= a * norm(W x)) /\ (!x. norm(P2 x) <= b * norm(W x)) /\
     (\x. lift(g x)) integrable_on (:real^3) /\ (!x. norm(P3 x) pow 2 <= g x) /\
     abs c * (a * lnorm (:real^3) (&2) W + b * lnorm (:real^3) (&2) W +
              sqrt(drop(integral (:real^3) (\x. lift(g x))))) <= B
     ==> lnorm (:real^3) (&2) (\x. c % (P1 x + P2 x + P3 x)) <= B`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs c * (lnorm (:real^3) (&2) (P1:real^3->real^3) +
                       lnorm (:real^3) (&2) (P2:real^3->real^3) +
                       lnorm (:real^3) (&2) (P3:real^3->real^3))` THEN
  ASM_SIMP_TAC[NSR_FLUX_LNORM3] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs c * (a * lnorm (:real^3) (&2) (W:real^3->real^3) +
                       b * lnorm (:real^3) (&2) W +
                       sqrt(drop(integral (:real^3) (\x. lift((g:real^3->real) x)))))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC) THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `lnorm (:real^3) (&2) (\x. a % (W:real^3->real^3) x)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LNORM_MONO THEN EXISTS_TAC `{}:real^3->bool` THEN
      ASM_SIMP_TAC[LSPACE_CMUL; NEGLIGIBLE_EMPTY; REAL_ARITH `&0 <= &2`; ETA_AX;
                   IN_DIFF; IN_UNIV; NOT_IN_EMPTY; NORM_MUL;
                   REAL_ARITH `&0 <= x ==> abs x = x`];
      ASM_SIMP_TAC[LNORM_MUL; REAL_ARITH `~(&2 = &0)`; ETA_AX;
                   REAL_ARITH `&0 <= x ==> abs x = x`; REAL_LE_REFL]];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `lnorm (:real^3) (&2) (\x. b % (W:real^3->real^3) x)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LNORM_MONO THEN EXISTS_TAC `{}:real^3->bool` THEN
      ASM_SIMP_TAC[LSPACE_CMUL; NEGLIGIBLE_EMPTY; REAL_ARITH `&0 <= &2`; ETA_AX;
                   IN_DIFF; IN_UNIV; NOT_IN_EMPTY; NORM_MUL;
                   REAL_ARITH `&0 <= x ==> abs x = x`];
      ASM_SIMP_TAC[LNORM_MUL; REAL_ARITH `~(&2 = &0)`; ETA_AX;
                   REAL_ARITH `&0 <= x ==> abs x = x`; REAL_LE_REFL]];
    MATCH_MP_TAC NSR_FLUX_L2_LE_INTEGRAL THEN ASM_REWRITE_TAC[]]);;

(* ||grad phi||_2 <= 8 (5 C1^2 + C2) m / R^2 + 8 C1 A / R.                       *)
let NSR_FLUX_PHI_GRAD = prove
 (`!R (W:real^3->real^3) m.
     &0 < R /\ smooth_map_on (:real^3) W /\ W IN lspace (:real^3) (&2) /\
     lnorm (:real^3) (&2) W <= m
     ==> nsr_l2grad (\y. lift(&8 * nsr_cut R y pow 5 *
                               sum(1..3) (\k. drop(partial_derivative k
                                                    (\z. lift(nsr_cut R z)) y) *
                                              W y$k))) <=
         &8 * (&5 * nsr_C1 pow 2 + nsr_C2) * m / R pow 2 +
         &8 * nsr_C1 * nsr_diss R W / R`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_PHI_TEST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NSR_FLUX_TEST_GRAD_L2) THEN
  ASM_SIMP_TAC[NSR_FLUX_L2GRAD_LNORM] THEN ASM_SIMP_TAC[NSR_FLUX_PHI_GRAD_FORM] THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_PHI_BLOCKS_CONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `R:real` NSR_FLUX_C1R_POS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `R:real` NSR_FLUX_C2R_POS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:real^3 n. &2 * R <= norm x /\ ~(n = 0) ==> nsr_cut R x pow n = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_FLUX_CUT_POW_ZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nsr_grad (\z. lift(nsr_cut R z)) continuous_on (:real^3)` ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_FLUX_GRAD_CONT THEN ASM_SIMP_TAC[NSR_KERN_CUT_BASIC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(nsr_cut R x pow 8 * nsr_gradsq (W:real^3->real^3) x))
      integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_FLUX_CS_ABSINT_REAL THEN EXISTS_TAC `&2 * R` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[nsr_gradsq] THEN NSR_FLUX_CONT_ASM_TAC;
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `nsr_cut R x pow 8 = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^3. nsr_cut R x pow 8 * nsr_gradsq (W:real^3->real^3) x`;
                 `(nsr_C1 / R) pow 2`] NSR_FLUX_INTEGRAL_CMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NSR_FLUX_GRAD3_ABSTRACT THEN
  MAP_EVERY EXISTS_TAC
   [`W:real^3->real^3`;
    `\x:real^3. (nsr_C1 / R) pow 2 * (nsr_cut R x pow 8 * nsr_gradsq (W:real^3->real^3) x)`;
    `&5 * (nsr_C1 / R) pow 2`; `nsr_C2 / R pow 2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NSR_FLUX_CS_LSPACE THEN EXISTS_TAC `&2 * R` THEN
    REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF; ETA_AX] THEN
      NSR_FLUX_CONT_ASM_TAC;
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `nsr_cut R x pow 4 = &0`
        (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; REAL_MUL_RZERO; VECTOR_MUL_LZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NSR_FLUX_CS_LSPACE THEN EXISTS_TAC `&2 * R` THEN
    REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF] THEN CONJ_TAC THENL
       [NSR_FLUX_CONT_ASM_TAC;
        MATCH_MP_TAC NSR_FLUX_CONT_LAMBDA THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        NSR_FLUX_CONT_ASM_TAC];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `nsr_cut R x pow 5 = &0`
        (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; REAL_MUL_RZERO; VECTOR_MUL_LZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NSR_FLUX_CS_LSPACE THEN EXISTS_TAC `&2 * R` THEN
    REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF] THEN CONJ_TAC THENL
       [NSR_FLUX_CONT_ASM_TAC;
        MATCH_MP_TAC NSR_FLUX_CONT_LAMBDA THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        NSR_FLUX_CONT_ASM_TAC];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `nsr_cut R x pow 5 = &0`
        (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; REAL_MUL_RZERO; VECTOR_MUL_LZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS; REAL_LE_POW_2];
    ASM_SIMP_TAC[NSR_FLUX_P1_BOUND];
    ASM_SIMP_TAC[NSR_FLUX_P2_BOUND];
    ASM_SIMP_TAC[NSR_FLUX_P3_BOUND];
    ALL_TAC] THEN
  (* the final arithmetic *)
  SUBGOAL_THEN `&0 <= drop(integral (:real^3)
                  (\x. lift(nsr_cut R x pow 8 * nsr_gradsq (W:real^3->real^3) x)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_POS THEN ASM_REWRITE_TAC[LIFT_DROP; IN_UNIV] THEN
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[NSR_FLUX_CUT_POW_BOUNDS; NSR_FLUX_GRADSQ_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_MUL; REAL_LE_POW_2; POW_2_SQRT] THEN
  REWRITE_TAC[GSYM nsr_diss] THEN
  MP_TAC(ISPECL [`W:real^3->real^3`; `m:real`] NSR_FLUX_LNORM_SQ_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (&5 * nsr_C1 pow 2 + nsr_C2) / R pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN
    SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_LE_POW_2] THEN
    MP_TAC NSR_CUT_DERIV_BOUNDS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&5 * nsr_C1 pow 2 + nsr_C2) / R pow 2 *
                lnorm (:real^3) (&2) (W:real^3->real^3) <=
                (&5 * nsr_C1 pow 2 + nsr_C2) / R pow 2 * m`
  MP_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_DIV; real_div; REAL_ABS_NUM] THEN REAL_ARITH_TAC);;

print_string "NSR_FLUX_F7_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Fragment f8: the local term (8.2), NSR_LOCAL_TERM_BOUND:                  *)
(* int psi^2 G R^e phi = int (psi^2 G) (zeta R^e phi) with zeta = psi_(2R),   *)
(* Hoelder (6/5, 6), the Sobolev inequality for the test zeta R^e phi, the    *)
(* Leibniz bound NSR_FLUX_RIESZ_CUT and the bounds of phi of fragment f7.     *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_LOCAL_ABSTRACT = prove
 (`!e i j R (G:real^3->real) (phi:real^3->real^1) Q X.
     &0 < e /\ &0 < R /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi /\
     (\x. lift(G x)) continuous_on (:real^3) /\
     (\x. lift(nsr_cut R x pow 2 * G x)) IN lspace (:real^3) (&6 / &5) /\
     lnorm (:real^3) (&6 / &5) (\x. lift(nsr_cut R x pow 2 * G x)) <= Q /\
     &4 * (nsr_l2grad phi + nsr_C1 / (&2 * R) * lnorm (:real^3) (&2) phi) <= X
     ==> abs(drop(integral (:real^3)
               (\x. lift(nsr_cut R x pow 2 * G x * drop(nsr_riesz_e e i j phi x))))) <=
         Q * X`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`e:real`; `i:num`; `j:num`; `&2 * R`; `phi:real^3->real^1`]
    NSR_FLUX_RIESZ_CUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPEC `\x. nsr_cut (&2 * R) x % nsr_riesz_e e i j (phi:real^3->real^1) x`
    NSR_SOBOLEV_L6) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:real^3. nsr_cut R x pow 2 * G x * drop(nsr_riesz_e e i j phi x) =
               (nsr_cut R x pow 2 * G x) *
               drop(nsr_cut (&2 * R) x % nsr_riesz_e e i j phi x)`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `x:real^3` THEN REWRITE_TAC[DROP_CMUL] THEN
    ASM_CASES_TAC `norm(x:real^3) <= &2 * R` THENL
     [MP_TAC(SPEC `&2 * R` NSR_KERN_CUT_BASIC) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `nsr_cut R x pow 2 = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC NSR_FLUX_CUT_POW_ZERO THEN REWRITE_TAC[ARITH_EQ] THEN
        ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(drop(nsr_cut (&2 * R) x % nsr_riesz_e e i j (phi:real^3->real^1) x)))
      continuous_on (:real^3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_DROP] THEN MATCH_MP_TAC NSR_FLUX_TEST_CONT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`R:real`; `2`] NSR_FLUX_CUT_POW_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\x:real^3. nsr_cut R x pow 2 * G x`;
                 `\x:real^3. drop(nsr_cut (&2 * R) x %
                                  nsr_riesz_e e i j (phi:real^3->real^1) x)`]
    NSR_FLUX_HOELDER_65_6) THEN
  REWRITE_TAC[LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_FLUX_CS_ABSINT_REAL THEN EXISTS_TAC `&2 * R` THEN CONJ_TAC THENL
     [NSR_FLUX_CONT_ASM_TAC;
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `nsr_cut R x pow 2 = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC NSR_FLUX_CUT_POW_ZERO THEN REWRITE_TAC[ARITH_EQ] THEN
        ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `lnorm (:real^3) (&6 / &5) (\x. lift(nsr_cut R x pow 2 * G x)) *
              lnorm (:real^3) (&6)
                (\x. nsr_cut (&2 * R) x % nsr_riesz_e e i j (phi:real^3->real^1) x)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[LNORM_POS_LE] THEN ASM_REAL_ARITH_TAC);;

let NSR_LOCAL_TERM_BOUND = prove
 (`!e R (W:real^3->real^3) (G:real^3->real) Q m i j.
     &0 < e /\ &1 <= R /\ smooth_map_on (:real^3) W /\
     W IN lspace (:real^3) (&2) /\ lnorm (:real^3) (&2) W <= m /\
     (\x. lift(G x)) continuous_on (:real^3) /\
     (\x. lift(nsr_cut R x pow 2 * G x)) IN lspace (:real^3) (&6 / &5) /\
     lnorm (:real^3) (&6 / &5) (\x. lift(nsr_cut R x pow 2 * G x)) <= Q /\
     1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> abs(drop(integral (:real^3)
               (\x. lift(nsr_cut R x pow 2 * G x *
                         drop(nsr_riesz_e e i j
                                (\y. lift(&8 * nsr_cut R y pow 5 *
                                          sum(1..3) (\k. drop(partial_derivative k
                                                               (\z. lift(nsr_cut R z)) y) *
                                                         W y$k))) x))))) <=
         Q * (&32 * nsr_C1 * nsr_diss R W / R +
              (&176 * nsr_C1 pow 2 + &32 * nsr_C2) * m / R pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NSR_FLUX_LOCAL_ABSTRACT THEN ASM_SIMP_TAC[NSR_FLUX_PHI_TEST] THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`; `m:real`] NSR_FLUX_PHI_GRAD) THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`; `m:real`] NSR_FLUX_PHI_L2) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Lp = lnorm (:real^3) (&2)
                     (\y. lift(&8 * nsr_cut R y pow 5 *
                               sum(1..3) (\k. drop(partial_derivative k
                                                    (\z. lift(nsr_cut R z)) y) *
                                              (W:real^3->real^3) y$k)))` THEN
  ABBREV_TAC `Gp = nsr_l2grad
                     (\y. lift(&8 * nsr_cut R y pow 5 *
                               sum(1..3) (\k. drop(partial_derivative k
                                                    (\z. lift(nsr_cut R z)) y) *
                                              (W:real^3->real^3) y$k)))` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= nsr_C1 / (&2 * R)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MP_TAC NSR_CUT_DERIV_BOUNDS THEN REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `nsr_C1 / (&2 * R) * Lp <= nsr_C1 / (&2 * R) * (&8 * nsr_C1 * m / R)`
  MP_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `Gp <= &8 * (&5 * nsr_C1 pow 2 + nsr_C2) * m / R pow 2 +
                     &8 * nsr_C1 * nsr_diss R W / R` THEN
  REWRITE_TAC[real_div; REAL_INV_MUL; GSYM REAL_POW_INV] THEN REAL_ARITH_TAC);;

print_string "NSR_FLUX_F8_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Fragment f9: the pressure flux of one stress component:                   *)
(* the flux test grad(psi^8) . W = psi^2 phi, the L6 bound of phi, and the   *)
(* abstract pair bound: for e > 0 split R^e(h phi) = h R^e phi + [R^e, h] phi *)
(* (local term + commutator), and let e -> 0 through the uniform convergence *)
(* of R^e to R (an epsilon argument, no limit theorem).                       *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_CUT_POW_PD_Z = prove
 (`!R n k x. &0 < R
       ==> drop(partial_derivative k (\z. lift(nsr_cut R z pow n)) x) =
           &n * nsr_cut R x pow (n - 1) *
           drop(partial_derivative k (\z. lift(nsr_cut R z)) x)`,
  MATCH_ACCEPT_TAC NSR_FLUX_CUT_POW_PD);;

(* grad(psi^8) . W = psi^2 (8 psi^5 grad psi . W).  The bound variable y of    *)
(* the inner lambda is the one of nsr_fluxtest: rewriting keeps the names of   *)
(* the rewritten term, and REAL_RING treats alpha-variants as distinct atoms.  *)
let NSR_FLUX_FLUXTEST_SPLIT = prove
 (`!R (W:real^3->real^3).
     &0 < R
     ==> nsr_fluxtest R W =
         (\x. nsr_cut R x pow 2 %
              lift(&8 * nsr_cut R x pow 5 *
                   sum(1..3) (\k. drop(partial_derivative k (\y. lift(nsr_cut R y)) x) *
                                  W x$k)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; nsr_fluxtest] THEN
  X_GEN_TAC `x:real^3` THEN ASM_SIMP_TAC[NSR_FLUX_CUT_POW_PD_Z] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[GSYM LIFT_CMUL] THEN AP_TERM_TAC THEN
  REWRITE_TAC[SUM_3] THEN CONV_TAC REAL_RING);;

(* ||phi||_6 <= 8 C1 R^-1 B.                                                     *)
let NSR_FLUX_PHI_L6 = prove
 (`!R (W:real^3->real^3).
     &0 < R /\ smooth_map_on (:real^3) W
     ==> lnorm (:real^3) (&6)
           (\y. lift(&8 * nsr_cut R y pow 5 *
                     sum(1..3) (\k. drop(partial_derivative k (\z. lift(nsr_cut R z)) y) *
                                    W y$k))) <= &8 * nsr_C1 / R * nsr_bl6 R W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_PHI_TEST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_BL6) THEN
  ASM_SIMP_TAC[NSR_FLUX_CONT_SMOOTH] THEN STRIP_TAC THEN
  MP_TAC(SPEC `R:real` NSR_FLUX_C1R_POS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= &8 * nsr_C1 / R` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `lnorm (:real^3) (&6)
                (\x. (&8 * nsr_C1 / R) % (nsr_cut R x pow 4 % (W:real^3->real^3) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LNORM_MONO THEN EXISTS_TAC `{}:real^3->bool` THEN
    ASM_SIMP_TAC[LSPACE_CMUL; NEGLIGIBLE_EMPTY; REAL_ARITH `&0 <= &6`; ETA_AX;
                 IN_DIFF; IN_UNIV; NOT_IN_EMPTY; NSR_FLUX_TEST_LSPACE;
                 REAL_ARITH `&0 < &6`] THEN
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[NORM_MUL; NORM_LIFT] THEN
    MP_TAC(SPECL [`R:real`; `4`; `x:real^3`] NSR_FLUX_CUT_POW_BOUNDS) THEN
    MP_TAC(SPECL [`R:real`; `5`; `x:real^3`] NSR_FLUX_CUT_POW_BOUNDS) THEN
    MP_TAC(SPECL [`R:real`; `4`; `5`; `x:real^3`] NSR_FLUX_CUT_POW_MONO) THEN
    ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    MP_TAC(SPECL [`R:real`; `(W:real^3->real^3) x`; `x:real^3`] NSR_FLUX_GRADPSI_DOT) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `s = abs(sum(1..3) (\k. drop(partial_derivative k (\z. lift(nsr_cut R z)) x) *
                                       (W:real^3->real^3) x$k))` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= s` ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&8 * nsr_cut R x pow 4 * (nsr_C1 / R * norm((W:real^3->real^3) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ASM_SIMP_TAC[LNORM_MUL; REAL_ARITH `~(&6 = &0)`; ETA_AX;
                 REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    REWRITE_TAC[nsr_bl6] THEN REAL_ARITH_TAC]);;

(* Nine bounded terms.                                                          *)
let NSR_FLUX_SUM9_BOUND = prove
 (`!(t:num->num->real) B.
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 ==> abs(t i j) <= B)
     ==> abs(sum(1..3) (\i. sum(1..3) (\j. t i j))) <= &9 * B`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..3) (\i. sum(1..3) (\j. abs((t:num->num->real) i j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(1..3) (\i. abs(sum(1..3) (\j. (t:num->num->real) i j)))` THEN
    REWRITE_TAC[SUM_ABS_NUMSEG] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
    REWRITE_TAC[SUM_ABS_NUMSEG];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(1..3) (\i. sum(1..3) (\j. B))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC SUM_LE_NUMSEG THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUM_CONST_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REAL_ARITH_TAC]]);;

(* The product of the cutoff square and a test is a test.                     *)
let NSR_FLUX_CUT2_TEST = prove
 (`!R (phi:real^3->real^1).
     &0 < R /\ nsr_test phi ==> nsr_test (\x. nsr_cut R x pow 2 % phi x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_test] THEN CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL [`(:real^3)`; `\x:real^3. lift(nsr_cut R x pow 2)`;
                             `phi:real^3->real^1`] SMOOTH_MAP_ON_MUL_DROP_OPEN)) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[OPEN_UNIV; NSR_FLUX_CUT_POW_SMOOTH] THEN ASM_MESON_TAC[nsr_test];
    MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `{x | ~((phi:real^3->real^1) x = vec 0)}` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[nsr_test];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[VECTOR_MUL_RZERO]]]);;

(* Partials of a test are bounded.                                            *)
let NSR_FLUX_TEST_PD_BOUNDED = prove
 (`!(f:real^3->real^1) j. nsr_test f ==> ?B. !x. norm(partial_derivative j f x) <= B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_EW_TEST_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`partial_derivative j (f:real^3->real^1)`; `r:real`]
    NSR_LP_CONTINUOUS_SUPPORT_BOUND) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NSR_FLUX_CONT_SMOOTH THEN MATCH_MP_TAC NSR_FLUX_SMOOTH_PD THEN
      ASM_MESON_TAC[nsr_test];
      X_GEN_TAC `x:real^3` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN ASM_MESON_TAC[REAL_LT_IMP_LE]];
    MESON_TAC[]]);;

(* The abstract pair bound: local term + commutator, then e -> 0.             *)
let NSR_FLUX_PAIR_ABSTRACT = prove
 (`!R (G:real^3->real) (phi:real^3->real^1) i j G1 LB KB.
     &0 < R /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi /\
     (\x. lift(G x)) continuous_on (:real^3) /\
     (\x. lift(G x)) absolutely_integrable_on (:real^3) /\
     drop(integral (:real^3) (\x. lift(abs(G x)))) <= G1 /\
     (!e. &0 < e
          ==> abs(drop(integral (:real^3)
                    (\x. lift(nsr_cut R x pow 2 * G x *
                              drop(nsr_riesz_e e i j phi x))))) <= LB) /\
     lnorm (:real^3) (&6 / &5) (\z. lift(nsr_kappa (&2 * nsr_C1 / R) (&1) z)) *
     lnorm (:real^3) (&6) phi <= KB
     ==> abs(drop(integral (:real^3)
               (\x. lift(G x * drop(nsr_riesz i j (\x. nsr_cut R x pow 2 % phi x) x)))))
         <= LB + G1 * KB`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nsr_test (\x. nsr_cut R x pow 2 % (phi:real^3->real^1) x)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_FLUX_CUT2_TEST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. nsr_cut R x pow 2 % (phi:real^3->real^1) x`; `j:num`]
    NSR_FLUX_TEST_PD_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `BF:real`) THEN
  SUBGOAL_THEN `&0 <= KB` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `lnorm (:real^3) (&6 / &5) (\z. lift(nsr_kappa (&2 * nsr_C1 / R) (&1) z)) *
                lnorm (:real^3) (&6) (phi:real^3->real^1)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC LNORM_POS_LE THEN ASM_SIMP_TAC[NSR_FLUX_TEST_LSPACE; REAL_ARITH `&0 < &6`] THEN
    MATCH_MP_TAC NSR_KAPPA_L65 THEN MATCH_MP_TAC REAL_LT_MUL THEN
    REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REWRITE_TAC[] THEN MP_TAC NSR_CUT_DERIV_BOUNDS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= drop(integral (:real^3) (\x. lift(abs((G:real^3->real) x))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_POS THEN REWRITE_TAC[LIFT_DROP; REAL_ABS_POS] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[absolutely_integrable_on]) THEN
    REWRITE_TAC[NORM_LIFT];
    ALL_TAC] THEN
  MATCH_MP_TAC NSR_FLUX_LE_EPS THEN
  EXISTS_TAC `drop(integral (:real^3) (\z. lift(abs(nsr_D (&1) i z - nsr_D (&0) i z)))) *
              BF * drop(integral (:real^3) (\x. lift(abs((G:real^3->real) x))))` THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  (* continuity of the three Riesz fields *)
  SUBGOAL_THEN
   `nsr_riesz_e e i j (\x. nsr_cut R x pow 2 % (phi:real^3->real^1) x)
      continuous_on (:real^3) /\
    nsr_riesz i j (\x. nsr_cut R x pow 2 % phi x) continuous_on (:real^3) /\
    nsr_riesz_e e i j phi continuous_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_FLUX_RIESZ_E_SMOOTH; NSR_FLUX_CONT_SMOOTH] THEN
    MP_TAC(ISPECL [`i:num`; `j:num`; `\x. nsr_cut R x pow 2 % (phi:real^3->real^1) x`;
                   `\x. nsr_cut R x pow 2 % (phi:real^3->real^1) x`; `&0`; `&0`]
      NSR_RIESZ_CONT_LINEAR) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the commutator and the uniform convergence bounds *)
  SUBGOAL_THEN
   `!y. norm(nsr_riesz_e e i j (\x. nsr_cut R x pow 2 % (phi:real^3->real^1) x) y -
             nsr_cut R y pow 2 % nsr_riesz_e e i j phi y) <= KB`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real^3` THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `lnorm (:real^3) (&6 / &5) (\z. lift(nsr_kappa (&2 * nsr_C1 / R) (&1) z)) *
                lnorm (:real^3) (&6) (phi:real^3->real^1)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`e:real`; `i:num`; `j:num`; `\x:real^3. nsr_cut R x pow 2`;
                   `phi:real^3->real^1`; `&2 * nsr_C1 / R`; `y:real^3`]
      NSR_COMMUTATOR_BOUND) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NSR_FLUX_CUT_POW_CONT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
      MP_TAC NSR_CUT_DERIV_BOUNDS THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; NSR_CUT_LIPSCHITZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. norm(nsr_riesz_e e i j (\x. nsr_cut R x pow 2 % (phi:real^3->real^1) x) y -
             nsr_riesz i j (\x. nsr_cut R x pow 2 % phi x) y) <=
        e * drop(integral (:real^3) (\z. lift(abs(nsr_D (&1) i z - nsr_D (&0) i z)))) * BF`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NSR_RIESZ_UNIFORM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the three pieces *)
  SUBGOAL_THEN
   `(\x. lift(nsr_cut R x pow 2 * (G:real^3->real) x *
              drop(nsr_riesz_e e i j (phi:real^3->real^1) x)))
      absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_FLUX_CS_ABSINT_REAL THEN EXISTS_TAC `&2 * R` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`R:real`; `2`] NSR_FLUX_CUT_POW_CONT) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(\x. lift(drop(nsr_riesz_e e i j (phi:real^3->real^1) x)))
                      continuous_on (:real^3)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]; ALL_TAC] THEN
      NSR_FLUX_CONT_ASM_TAC;
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `nsr_cut R x pow 2 = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC NSR_FLUX_CUT_POW_ZERO THEN REWRITE_TAC[ARITH_EQ] THEN
        ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:real^3->real`;
    `\x. drop(nsr_riesz_e e i j (\x. nsr_cut R x pow 2 % (phi:real^3->real^1) x) x -
              nsr_cut R x pow 2 % nsr_riesz_e e i j phi x)`; `KB:real`]
   NSR_L1_LINF_PAIRING) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LIFT_DROP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_SIMP_TAC[o_DEF; NSR_FLUX_CUT_POW_CONT; ETA_AX];
      GEN_TAC THEN REWRITE_TAC[GSYM NORM_1] THEN ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`G:real^3->real`;
    `\x. drop(nsr_riesz i j (\x. nsr_cut R x pow 2 % (phi:real^3->real^1) x) x -
              nsr_riesz_e e i j (\x. nsr_cut R x pow 2 % phi x) x)`;
    `e * drop(integral (:real^3) (\z. lift(abs(nsr_D (&1) i z - nsr_D (&0) i z)))) * BF`]
   NSR_L1_LINF_PAIRING) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LIFT_DROP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX];
      GEN_TAC THEN REWRITE_TAC[GSYM NORM_1] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  (* the decomposition of the pairing *)
  SUBGOAL_THEN
   `(\x. lift((G:real^3->real) x *
              drop(nsr_riesz i j (\x. nsr_cut R x pow 2 % (phi:real^3->real^1) x) x))) =
    (\x. lift(nsr_cut R x pow 2 * G x * drop(nsr_riesz_e e i j phi x)) +
         (lift(G x * drop(nsr_riesz_e e i j (\x. nsr_cut R x pow 2 % phi x) x -
                          nsr_cut R x pow 2 % nsr_riesz_e e i j phi x)) +
          lift(G x * drop(nsr_riesz i j (\x. nsr_cut R x pow 2 % phi x) x -
                          nsr_riesz_e e i j (\x. nsr_cut R x pow 2 % phi x) x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_ADD] THEN GEN_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[DROP_SUB; DROP_CMUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRABLE_ADD; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  REWRITE_TAC[DROP_ADD] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs a <= LB /\ abs b <= KB * g /\ abs c <= (e * D * BF) * g /\ KB * g <= G1 * KB
    ==> abs(a + b + c) <= (LB + G1 * KB) + e * (D * BF * g)`) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

(* The concrete pair bound for one stress component.                           *)
let NSR_FLUX_PAIR_BOUND = prove
 (`!R (W:real^3->real^3) (U:real^3->real^3) m U3 G1 i j.
     &1 <= R /\ smooth_map_on (:real^3) W /\ smooth_map_on (:real^3) U /\
     W IN lspace (:real^3) (&2) /\ lnorm (:real^3) (&2) W <= m /\
     U IN lspace (:real^3) (&3) /\ lnorm (:real^3) (&3) U <= U3 /\
     (\x. lift(nsr_tensor W U i j x)) absolutely_integrable_on (:real^3) /\
     drop(integral (:real^3) (\x. lift(abs(nsr_tensor W U i j x)))) <= G1 /\
     1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> abs(drop(integral (:real^3)
               (\x. lift(nsr_tensor W U i j x *
                         drop(nsr_riesz i j (nsr_fluxtest R W) x))))) <=
         (m * sqrt m * sqrt(nsr_bl6 R W) + &2 * m * U3) *
         (&32 * nsr_C1 * nsr_diss R W / R +
          (&176 * nsr_C1 pow 2 + &32 * nsr_C2) * m / R pow 2) +
         G1 * (inv(sqrt R) *
               lnorm (:real^3) (&6 / &5) (\z. lift(nsr_kappa (&2 * nsr_C1) (&1) z)) *
               (&8 * nsr_C1 / R * nsr_bl6 R W))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(W:real^3->real^3) continuous_on (:real^3) /\
                (U:real^3->real^3) continuous_on (:real^3)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_FLUX_CONT_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x. lift(nsr_tensor W U i j x)) continuous_on (:real^3)` ASSUME_TAC THENL
   [SUBGOAL_THEN `!k. (\x. lift((W:real^3->real^3) x$k)) continuous_on (:real^3) /\
                      (\x. lift((U:real^3->real^3) x$k)) continuous_on (:real^3)`
    MP_TAC THENL [ASM_SIMP_TAC[NSR_FLUX_CONT_LCOMP]; ALL_TAC] THEN
    REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[nsr_tensor] THEN NSR_FLUX_CONT_ASM_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSR_FLUX_FLUXTEST_SPLIT] THEN
  MATCH_MP_TAC NSR_FLUX_PAIR_ABSTRACT THEN ASM_SIMP_TAC[NSR_FLUX_PHI_TEST] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN MATCH_MP_TAC NSR_LOCAL_TERM_BOUND THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NSR_TENSOR_L65 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * nsr_C1` ASSUME_TAC THENL
   [MP_TAC NSR_CUT_DERIV_BOUNDS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `lnorm (:real^3) (&6 / &5) (\z. lift(nsr_kappa (&2 * nsr_C1 / R) (&1) z)) =
    inv(sqrt R) * lnorm (:real^3) (&6 / &5) (\z. lift(nsr_kappa (&2 * nsr_C1) (&1) z))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `&2 * nsr_C1 / R = (&2 * nsr_C1) / R` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
    MATCH_MP_TAC NSR_KAPPA_SCALING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; SQRT_POS_LE; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC LNORM_POS_LE THEN ASM_SIMP_TAC[NSR_KAPPA_L65]; ALL_TAC] THEN
  MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_PHI_L6) THEN
  ASM_REWRITE_TAC[]);;

(* The envelope arithmetic: the pair bound is at most (c1 c2 + c3) times the  *)
(* envelope (sqrt B + 1)(A / R + R^-2) + B / (R sqrt R).                         *)
let NSR_FLUX_ENVELOPE_ARITH = prove
 (`!m U3 G1 K0 C1 C2 R A B.
     &0 <= m /\ &0 <= U3 /\ &0 <= G1 /\ &0 <= K0 /\ &0 <= C1 /\ &0 <= C2 /\
     &1 <= R /\ &0 <= A /\ &0 <= B
     ==> (m * sqrt m * sqrt B + &2 * m * U3) *
         (&32 * C1 * A / R + (&176 * C1 pow 2 + &32 * C2) * m / R pow 2) +
         G1 * (inv(sqrt R) * K0 * (&8 * C1 / R * B)) <=
         ((m * sqrt m + &2 * m * U3) * (&32 * C1 + (&176 * C1 pow 2 + &32 * C2) * m) +
          &8 * C1 * G1 * K0) *
         ((sqrt B + &1) * (A / R + &1 / R pow 2) + B / (R * sqrt R))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < R /\ &0 < sqrt R /\ &0 <= sqrt m /\ &0 <= sqrt B`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LE; SQRT_POS_LT; REAL_ARITH `&1 <= R ==> &0 < R`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv R /\ &0 <= inv(sqrt R)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ABBREV_TAC `iR = inv R` THEN ABBREV_TAC `iS = inv(sqrt R)` THEN
  ABBREV_TAC `sm = sqrt m` THEN ABBREV_TAC `sB = sqrt B` THEN
  SUBGOAL_THEN `inv(R * sqrt R) = iR * iS /\ inv(R pow 2) = iR pow 2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["iR"; "iS"] THEN REWRITE_TAC[REAL_INV_MUL; REAL_POW_INV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[real_div; REAL_MUL_LID] THEN
  ABBREV_TAC `Q = m * sm * sB + &2 * m * U3` THEN
  ABBREV_TAC `X = &32 * C1 * A * iR + (&176 * C1 pow 2 + &32 * C2) * m * iR pow 2` THEN
  ABBREV_TAC `c1 = m * sm + &2 * m * U3` THEN
  ABBREV_TAC `c2 = &32 * C1 + (&176 * C1 pow 2 + &32 * C2) * m` THEN
  ABBREV_TAC `c3 = &8 * C1 * G1 * K0` THEN
  ABBREV_TAC `P = sB + &1` THEN ABBREV_TAC `S = A * iR + iR pow 2` THEN
  ABBREV_TAC `Tm = B * iR * iS` THEN
  SUBGOAL_THEN `G1 * iS * K0 * &8 * C1 * iR * B = c3 * Tm` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c3"; "Tm"] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Q /\ &0 <= X /\ &0 <= c1 /\ &0 <= c2 /\ &0 <= c3 /\
                &0 <= P /\ &0 <= S /\ &0 <= Tm`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Q"; "X"; "c1"; "c2"; "c3"; "P"; "S"; "Tm"] THEN
    REPEAT CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC REAL_LE_ADD ORELSE MATCH_MP_TAC REAL_LE_MUL) THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POS; REAL_POW_LE; REAL_LE_POW_2; REAL_LE_MUL; REAL_LE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `Q <= c1 * P` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Q"; "c1"; "P"] THEN
    SUBGOAL_THEN `&0 <= m * sm /\ &0 <= m * U3 * sB` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `X <= c2 * S` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X"; "c2"; "S"] THEN
    SUBGOAL_THEN `&0 <= C1 * iR pow 2 /\
                  &0 <= (&176 * C1 pow 2 + &32 * C2) * m * A * iR` MP_TAC THENL
     [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_ADD; REAL_LE_MUL; REAL_POS; REAL_LE_POW_2];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `Q * X <= (c1 * P) * (c2 * S)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= c1 * c2 * Tm /\ &0 <= c3 * P * S` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  UNDISCH_TAC `Q * X <= (c1 * P) * (c2 * S)` THEN
  UNDISCH_TAC `G1 * iS * K0 * &8 * C1 * iR * B = c3 * Tm` THEN REAL_ARITH_TAC);;

print_string "NSR_FLUX_F9_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Fragment f10: the pressure flux envelope (8.4),                           *)
(* NSR_PRESSURE_FLUX_ENVELOPE: the nine pair bounds of fragment f9 and the    *)
(* envelope arithmetic, with CP = 9 ((m^(3/2) + 2 m U3)(32 C1 + (176 C1^2 +    *)
(* 32 C2) m) + 8 C1 G1 ||kappa_(2 C1)||_(6/5)).                                  *)
(* ------------------------------------------------------------------------- *)

let NSR_FLUX_DISS_POS = prove
 (`!R (W:real^3->real^3).
     &0 < R /\ smooth_map_on (:real^3) W ==> &0 <= nsr_diss R W`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_diss] THEN MATCH_MP_TAC SQRT_POS_LE THEN
  MATCH_MP_TAC INTEGRAL_DROP_POS THEN REWRITE_TAC[LIFT_DROP; IN_UNIV] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_FLUX_CS_ABSINT_REAL THEN EXISTS_TAC `&2 * R` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_PHI_BLOCKS_CONT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[nsr_gradsq] THEN
      NSR_FLUX_CONT_ASM_TAC;
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `nsr_cut R x pow 8 = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN
      MATCH_MP_TAC NSR_FLUX_CUT_POW_ZERO THEN REWRITE_TAC[ARITH_EQ] THEN
      ASM_REAL_ARITH_TAC];
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[NSR_FLUX_CUT_POW_BOUNDS; NSR_FLUX_GRADSQ_POS]]);;

let NSR_PRESSURE_FLUX_ENVELOPE = prove
 (`!m U3 G1.
     ?CP. &0 <= CP /\
          !R (W:real^3->real^3) (U:real^3->real^3).
            &1 <= R /\ smooth_map_on (:real^3) W /\ smooth_map_on (:real^3) U /\
            W IN lspace (:real^3) (&2) /\ lnorm (:real^3) (&2) W <= m /\
            U IN lspace (:real^3) (&3) /\ lnorm (:real^3) (&3) U <= U3 /\
            (!i j. (\x. lift(nsr_tensor W U i j x)) absolutely_integrable_on (:real^3) /\
                   drop(integral (:real^3) (\x. lift(abs(nsr_tensor W U i j x)))) <= G1)
            ==> abs(nsr_rpair (nsr_tensor W U) (nsr_fluxtest R W)) <=
                CP * nsr_envelope R (nsr_diss R W) (nsr_bl6 R W)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `K0 = lnorm (:real^3) (&6 / &5) (\z. lift(nsr_kappa (&2 * nsr_C1) (&1) z))` THEN
  SUBGOAL_THEN `&0 <= nsr_C1 /\ &0 <= nsr_C2 /\ &0 < &2 * nsr_C1` STRIP_ASSUME_TAC THENL
   [MP_TAC NSR_CUT_DERIV_BOUNDS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K0` ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN MATCH_MP_TAC LNORM_POS_LE THEN
    MATCH_MP_TAC NSR_KAPPA_L65 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `&9 * ((abs m * sqrt(abs m) + &2 * abs m * abs U3) *
                    (&32 * nsr_C1 + (&176 * nsr_C1 pow 2 + &32 * nsr_C2) * abs m) +
                    &8 * nsr_C1 * abs G1 * K0)` THEN
  CONJ_TAC THENL
   [REPEAT((MATCH_MP_TAC REAL_LE_ADD ORELSE MATCH_MP_TAC REAL_LE_MUL) THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POS; REAL_ABS_POS; SQRT_POS_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= m /\ &0 <= U3 /\ &0 <= G1` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `lnorm (:real^3) (&2) (W:real^3->real^3)` THEN
      ASM_SIMP_TAC[LNORM_POS_LE];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `lnorm (:real^3) (&3) (U:real^3->real^3)` THEN
      ASM_SIMP_TAC[LNORM_POS_LE];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `drop(integral (:real^3) (\x. lift(abs(nsr_tensor W U 1 1 x))))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGRAL_DROP_POS THEN REWRITE_TAC[LIFT_DROP; REAL_ABS_POS] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[absolutely_integrable_on] o
                    CONJUNCT1 o SPECL [`1`; `1`]) THEN
      REWRITE_TAC[NORM_LIFT]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  REWRITE_TAC[nsr_rpair; nsr_envelope] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `&9 * ((m * sqrt m * sqrt(nsr_bl6 R W) + &2 * m * U3) *
          (&32 * nsr_C1 * nsr_diss R W / R +
           (&176 * nsr_C1 pow 2 + &32 * nsr_C2) * m / R pow 2) +
          G1 * (inv(sqrt R) * K0 * (&8 * nsr_C1 / R * nsr_bl6 R W)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSR_FLUX_SUM9_BOUND THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    EXPAND_TAC "K0" THEN MATCH_MP_TAC NSR_FLUX_PAIR_BOUND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC NSR_FLUX_ENVELOPE_ARITH THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSR_FLUX_DISS_POS THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`R:real`; `W:real^3->real^3`] NSR_FLUX_BL6) THEN
    ASM_SIMP_TAC[NSR_FLUX_CONT_SMOOTH; REAL_ARITH `&1 <= R ==> &0 < R`]]);;

print_string "NSR_FLUX_F10_LOADED\n";;

