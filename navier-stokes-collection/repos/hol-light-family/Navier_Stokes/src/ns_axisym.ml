(* ========================================================================= *)
(* Cartesian calculus of axisymmetric fields (paper, Sections 4-5).         *)
(* A field u = (x1 al - x2 be, x2 al + x1 be, ga) whose profiles al, be, ga  *)
(* and pressure pr are functions of w = (rho, z, t) with rho = x1^2 + x2^2,  *)
(* so that u_r = r al, u_theta = r be, u_z = ga.  This unit computes the     *)
(* divergence and the Navier-Stokes residual of such a field in the same    *)
(* Cartesian form.                                                           *)
(* ========================================================================= *)

needs "src/ns_vcalc.ml";;
prioritize_real();;
type_invention_error := true;;

(* The axisymmetric coordinates (rho, z, t) of a space-time point; the same *)
(* formula as ns_axi_map of the unit ns_localize, which is not loaded here. *)
let ns_cyl_map = new_definition
 `ns_cyl_map (z:real^(3,1)finite_sum) =
    vector[fstcart z$1 pow 2 + fstcart z$2 pow 2; fstcart z$3; drop(sndcart z)]:real^3`;;

let ns_axisym_field = new_definition
 `ns_axisym_field (al:real^3->real^1) (be:real^3->real^1) (ga:real^3->real^1)
                  (z:real^(3,1)finite_sum) =
    vector[fstcart z$1 * drop(al(ns_cyl_map z)) - fstcart z$2 * drop(be(ns_cyl_map z));
           fstcart z$2 * drop(al(ns_cyl_map z)) + fstcart z$1 * drop(be(ns_cyl_map z));
           drop(ga(ns_cyl_map z))]:real^3`;;

let ns_pd = new_definition
 `ns_pd i (f:real^3->real^1) w = drop(partial_derivative i f w)`;;

(* SIMP with a larger level for nested conditional side conditions: the    *)
(* default SIMP_TAC gives up after three nested side conditions, too few   *)
(* for the differentiability of nested sums and products below.           *)
let NS_AX_SIMP_TAC thl =
  CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 12 thl);;

let NS_AX_ASM_SIMP_TAC = ASM NS_AX_SIMP_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calculus of lifted real-valued functions: partial derivatives and         *)
(* differentiability of sums, differences, negations, products, constants.  *)
(* These are conditional rewrites meant for SIMP.                           *)
(* ------------------------------------------------------------------------- *)

let NS_AX_PD_LIFT_CONST = prove
 (`!i (c:real) (z:real^M). drop(partial_derivative i (\y:real^M. lift c) z) = &0`,
  REWRITE_TAC[PARTIAL_DERIVATIVE_CONST; DROP_VEC]);;

let NS_AX_PD_LIFT_ADD = prove
 (`!i (f:real^M->real) g z.
      (\y. lift(f y)) differentiable at z /\ (\y. lift(g y)) differentiable at z
      ==> drop(partial_derivative i (\y. lift(f y + g y)) z) =
          drop(partial_derivative i (\y. lift(f y)) z) +
          drop(partial_derivative i (\y. lift(g y)) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD] THEN
  MP_TAC(ISPECL [`i:num`; `\y:real^M. lift(f y)`; `\y:real^M. lift(g y)`;
                 `z:real^M`] PARTIAL_DERIVATIVE_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th; DROP_ADD]));;

let NS_AX_PD_LIFT_SUB = prove
 (`!i (f:real^M->real) g z.
      (\y. lift(f y)) differentiable at z /\ (\y. lift(g y)) differentiable at z
      ==> drop(partial_derivative i (\y. lift(f y - g y)) z) =
          drop(partial_derivative i (\y. lift(f y)) z) -
          drop(partial_derivative i (\y. lift(g y)) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
  MP_TAC(ISPECL [`i:num`; `\y:real^M. lift(f y)`; `\y:real^M. lift(g y)`;
                 `z:real^M`] PARTIAL_DERIVATIVE_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th; DROP_SUB]));;

let NS_AX_PD_LIFT_NEG = prove
 (`!i (f:real^M->real) z.
      (\y. lift(f y)) differentiable at z
      ==> drop(partial_derivative i (\y. lift(--(f y))) z) =
          --drop(partial_derivative i (\y. lift(f y)) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_NEG] THEN
  MP_TAC(ISPECL [`i:num`; `\y:real^M. lift(f y)`; `z:real^M`]
    PARTIAL_DERIVATIVE_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th; DROP_NEG]));;

let NS_AX_PD_LIFT_MUL = prove
 (`!i (f:real^M->real) g z.
      (\y. lift(f y)) differentiable at z /\ (\y. lift(g y)) differentiable at z
      ==> drop(partial_derivative i (\y. lift(f y * g y)) z) =
          f z * drop(partial_derivative i (\y. lift(g y)) z) +
          drop(partial_derivative i (\y. lift(f y)) z) * g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MP_TAC(ISPECL [`i:num`; `\y:real^M. lift(f y)`; `\y:real^M. lift(g y)`;
                 `z:real^M`] PARTIAL_DERIVATIVE_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; DROP_ADD; DROP_CMUL; LIFT_DROP]));;

let NS_AX_DIFF_LIFT_ADD = prove
 (`!(f:real^M->real) g z.
      (\y. lift(f y)) differentiable at z /\ (\y. lift(g y)) differentiable at z
      ==> (\y. lift(f y + g y)) differentiable at z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD] THEN
  MATCH_MP_TAC DIFFERENTIABLE_ADD THEN ASM_REWRITE_TAC[]);;

let NS_AX_DIFF_LIFT_SUB = prove
 (`!(f:real^M->real) g z.
      (\y. lift(f y)) differentiable at z /\ (\y. lift(g y)) differentiable at z
      ==> (\y. lift(f y - g y)) differentiable at z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
  MATCH_MP_TAC DIFFERENTIABLE_SUB THEN ASM_REWRITE_TAC[]);;

let NS_AX_DIFF_LIFT_NEG = prove
 (`!(f:real^M->real) z.
      (\y. lift(f y)) differentiable at z
      ==> (\y. lift(--(f y))) differentiable at z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_NEG] THEN
  MATCH_MP_TAC DIFFERENTIABLE_NEG THEN ASM_REWRITE_TAC[]);;

let NS_AX_DIFF_LIFT_MUL = prove
 (`!(f:real^M->real) g z.
      (\y. lift(f y)) differentiable at z /\ (\y. lift(g y)) differentiable at z
      ==> (\y. lift(f y * g y)) differentiable at z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC DIFFERENTIABLE_MUL_AT THEN ASM_REWRITE_TAC[o_DEF]);;

(* Smoothness of lifted sums, differences, negations and products.         *)
let NS_AX_SMOOTH_LIFT_ADD = prove
 (`!s (f:real^M->real) g.
      open s /\ smooth_map_on s (\y. lift(f y)) /\ smooth_map_on s (\y. lift(g y))
      ==> smooth_map_on s (\y. lift(f y + g y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[]);;

let NS_AX_SMOOTH_LIFT_SUB = prove
 (`!s (f:real^M->real) g.
      open s /\ smooth_map_on s (\y. lift(f y)) /\ smooth_map_on s (\y. lift(g y))
      ==> smooth_map_on s (\y. lift(f y - g y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[]);;

let NS_AX_SMOOTH_LIFT_MUL = prove
 (`!s (f:real^M->real) g.
      open s /\ smooth_map_on s (\y. lift(f y)) /\ smooth_map_on s (\y. lift(g y))
      ==> smooth_map_on s (\y. lift(f y * g y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\y:real^M. lift(f y)`; `\y:real^M. lift(g y)`]
    SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

(* ------------------------------------------------------------------------- *)
(* Space coordinates of a space-time point as lifted functions.             *)
(* ------------------------------------------------------------------------- *)

let NS_AX_LINEAR_LIFT_FSTCART = prove
 (`!k. linear(\y:real^(3,1)finite_sum. lift(fstcart y$k))`,
  REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL]);;

let NS_AX_DIFF_LIFT_FSTCART = prove
 (`!k (z:real^(3,1)finite_sum).
      (\y:real^(3,1)finite_sum. lift(fstcart y$k)) differentiable at z`,
  SIMP_TAC[DIFFERENTIABLE_LINEAR; NS_AX_LINEAR_LIFT_FSTCART]);;

let NS_AX_SMOOTH_LIFT_FSTCART = prove
 (`!s k. open s
         ==> smooth_map_on s (\y:real^(3,1)finite_sum. lift(fstcart y$k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
  ASM_REWRITE_TAC[NS_AX_LINEAR_LIFT_FSTCART]);;

let NS_AX_PD_LIFT_FSTCART = prove
 (`!i k (z:real^(3,1)finite_sum).
      1 <= k /\ k <= 3
      ==> drop(partial_derivative i (\y:real^(3,1)finite_sum. lift(fstcart y$k)) z) =
          if k = i then &1 else &0`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; NS_AX_LINEAR_LIFT_FSTCART; LIFT_DROP;
               FSTCART_COMPONENT; DIMINDEX_3] THEN
  MATCH_MP_TAC BASIS_COMPONENT THEN
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1] THEN ASM_ARITH_TAC);;

let NS_AX_DROP_SNDCART_BASIS = prove
 (`!i. drop(sndcart(basis i:real^(3,1)finite_sum)) = if i = 4 then &1 else &0`,
  GEN_TAC THEN REWRITE_TAC[drop] THEN
  SIMP_TAC[SNDCART_COMPONENT; DIMINDEX_1; DIMINDEX_3; LE_REFL; ARITH] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1; ARITH] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The map ns_cyl_map: components, smoothness, partial derivatives, and the *)
(* chain rule for profiles composed with it.                                *)
(* ------------------------------------------------------------------------- *)

let NS_CYL_MAP_COMPONENTS = prove
 (`!z:real^(3,1)finite_sum.
      ns_cyl_map z$1 = fstcart z$1 pow 2 + fstcart z$2 pow 2 /\
      ns_cyl_map z$2 = fstcart z$3 /\
      ns_cyl_map z$3 = drop(sndcart z)`,
  REWRITE_TAC[ns_cyl_map; VECTOR_3]);;

let NS_CYL_MAP_SMOOTH = prove
 (`smooth_map_on (:real^(3,1)finite_sum) ns_cyl_map`,
  MP_TAC(ISPECL [`(:real^(3,1)finite_sum)`; `ns_cyl_map`]
    SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_3; FORALL_3; NS_CYL_MAP_COMPONENTS; LIFT_DROP; ETA_AX] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC NS_AX_SMOOTH_LIFT_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_AX_SMOOTH_LIFT_MUL THEN
    SIMP_TAC[OPEN_UNIV; NS_AX_SMOOTH_LIFT_FSTCART];
    SIMP_TAC[OPEN_UNIV; NS_AX_SMOOTH_LIFT_FSTCART];
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    REWRITE_TAC[OPEN_UNIV; LINEAR_SNDCART]]);;

let NS_CYL_MAP_DIFFERENTIABLE = prove
 (`!z:real^(3,1)finite_sum. ns_cyl_map differentiable at z`,
  GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_CYL_MAP_SMOOTH]);;

let NS_CYL_PREIMAGE_OPEN = prove
 (`!W:real^3->bool. open W ==> open {z:real^(3,1)finite_sum | ns_cyl_map z IN W}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_AT; NS_CYL_MAP_DIFFERENTIABLE]);;

(* The partial derivatives of ns_cyl_map: (2 x1) e1, (2 x2) e1, e2, e3.     *)
let NS_CYL_MAP_PARTIAL = prove
 (`!z:real^(3,1)finite_sum.
      partial_derivative 1 ns_cyl_map z = (&2 * fstcart z$1) % basis 1 /\
      partial_derivative 2 ns_cyl_map z = (&2 * fstcart z$2) % basis 1 /\
      partial_derivative 3 ns_cyl_map z = basis 2 /\
      partial_derivative 4 ns_cyl_map z = basis 3`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!i k. partial_derivative i ns_cyl_map (z:real^(3,1)finite_sum)$k =
          drop(partial_derivative i (\y. lift(ns_cyl_map y$k)) z)`
   (fun th -> REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; th]) THENL
   [SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT; NS_CYL_MAP_DIFFERENTIABLE; LIFT_DROP];
    ALL_TAC] THEN
  REWRITE_TAC[NS_CYL_MAP_COMPONENTS; LIFT_DROP; ETA_AX; REAL_POW_2] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LINEAR_SNDCART; NS_AX_DROP_SNDCART_BASIS] THEN
  SIMP_TAC[NS_AX_PD_LIFT_ADD; NS_AX_PD_LIFT_MUL; NS_AX_PD_LIFT_FSTCART;
           NS_AX_DIFF_LIFT_MUL; NS_AX_DIFF_LIFT_FSTCART; VECTOR_MUL_COMPONENT;
           BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
  REAL_ARITH_TAC);;

(* Profiles composed with ns_cyl_map: chain rule and differentiability.    *)
let NS_CYL_DIFF_COMPOSE = prove
 (`!(f:real^3->real^N) z.
      f differentiable at (ns_cyl_map z)
      ==> (\y. f(ns_cyl_map y)) differentiable at z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y:real^(3,1)finite_sum. (f:real^3->real^N)(ns_cyl_map y)) =
                f o ns_cyl_map` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
  ASM_REWRITE_TAC[NS_CYL_MAP_DIFFERENTIABLE]);;

let NS_CYL_PD_COMPOSE = prove
 (`!(f:real^3->real^N) z.
      f differentiable at (ns_cyl_map z)
      ==> partial_derivative 1 (\y. f(ns_cyl_map y)) z =
            (&2 * fstcart z$1) % partial_derivative 1 f (ns_cyl_map z) /\
          partial_derivative 2 (\y. f(ns_cyl_map y)) z =
            (&2 * fstcart z$2) % partial_derivative 1 f (ns_cyl_map z) /\
          partial_derivative 3 (\y. f(ns_cyl_map y)) z =
            partial_derivative 2 f (ns_cyl_map z) /\
          partial_derivative 4 (\y. f(ns_cyl_map y)) z =
            partial_derivative 3 f (ns_cyl_map z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\y:real^(3,1)finite_sum. (f:real^3->real^N)(ns_cyl_map y)) =
                f o ns_cyl_map` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; NS_CYL_MAP_DIFFERENTIABLE;
               NS_CYL_MAP_PARTIAL] THEN
  REWRITE_TAC[partial_derivative] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP LINEAR_CMUL (MATCH_MP LINEAR_FRECHET_DERIVATIVE th)]));;

let NS_CYL_PD_COMPOSE_DROP = prove
 (`!(f:real^3->real^1) z.
      f differentiable at (ns_cyl_map z)
      ==> drop(partial_derivative 1 (\y. f(ns_cyl_map y)) z) =
            (&2 * fstcart z$1) * drop(partial_derivative 1 f (ns_cyl_map z)) /\
          drop(partial_derivative 2 (\y. f(ns_cyl_map y)) z) =
            (&2 * fstcart z$2) * drop(partial_derivative 1 f (ns_cyl_map z)) /\
          drop(partial_derivative 3 (\y. f(ns_cyl_map y)) z) =
            drop(partial_derivative 2 f (ns_cyl_map z)) /\
          drop(partial_derivative 4 (\y. f(ns_cyl_map y)) z) =
            drop(partial_derivative 3 f (ns_cyl_map z))`,
  SIMP_TAC[NS_CYL_PD_COMPOSE; DROP_CMUL]);;

let NS_CYL_SMOOTH_COMPOSE = prove
 (`!W (f:real^3->real^N).
      open W /\ smooth_map_on W f
      ==> smooth_map_on {z:real^(3,1)finite_sum | ns_cyl_map z IN W}
                        (\z. f(ns_cyl_map z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y:real^(3,1)finite_sum. (f:real^3->real^N)(ns_cyl_map y)) =
                f o ns_cyl_map` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `W:real^3->bool` THEN
  ASM_SIMP_TAC[NS_CYL_PREIMAGE_OPEN] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    REWRITE_TAC[SUBSET_UNIV; NS_CYL_MAP_SMOOTH]]);;

(* ------------------------------------------------------------------------- *)
(* The axisymmetric field: differentiability and smoothness.                *)
(* ------------------------------------------------------------------------- *)

let NS_AXISYM_FIELD_DIFFERENTIABLE = prove
 (`!al be ga (y:real^(3,1)finite_sum).
      al differentiable at (ns_cyl_map y) /\ be differentiable at (ns_cyl_map y) /\
      ga differentiable at (ns_cyl_map y)
      ==> ns_axisym_field al be ga differentiable at y`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[DIFFERENTIABLE_COMPONENTWISE_AT] THEN
  REWRITE_TAC[DIMINDEX_3; FORALL_3; ns_axisym_field; VECTOR_3] THEN
  ASM_SIMP_TAC[NS_AX_DIFF_LIFT_ADD; NS_AX_DIFF_LIFT_SUB; NS_AX_DIFF_LIFT_MUL;
               NS_AX_DIFF_LIFT_FSTCART; LIFT_DROP; NS_CYL_DIFF_COMPOSE]);;

let NS_AXISYM_FIELD_SMOOTH = prove
 (`!W al be ga.
      open W /\ smooth_map_on W al /\ smooth_map_on W be /\ smooth_map_on W ga
      ==> open {z:real^(3,1)finite_sum | ns_cyl_map z IN W} /\
          smooth_map_on {z:real^(3,1)finite_sum | ns_cyl_map z IN W}
                        (ns_axisym_field al be ga)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {z:real^(3,1)finite_sum | ns_cyl_map z IN W}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_CYL_PREIMAGE_OPEN]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | ns_cyl_map z IN W}`;
                 `ns_axisym_field al be ga`] SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_3; FORALL_3; ns_axisym_field; VECTOR_3] THEN
  ASM_SIMP_TAC[NS_AX_SMOOTH_LIFT_ADD; NS_AX_SMOOTH_LIFT_SUB; NS_AX_SMOOTH_LIFT_MUL;
               NS_AX_SMOOTH_LIFT_FSTCART; LIFT_DROP; NS_CYL_SMOOTH_COMPOSE]);;

(* ------------------------------------------------------------------------- *)
(* First partial derivatives of the axisymmetric field, and its divergence. *)
(* With F1 the field of the rho-derivatives of the profiles:                 *)
(*   d1 u = (al, be, 0) + 2 x1 F1,   d2 u = (-be, al, 0) + 2 x2 F1,          *)
(*   d3 u = field of the z-derivatives, d4 u = field of the t-derivatives.   *)
(* ------------------------------------------------------------------------- *)

let NS_AXISYM_FIELD_PD = prove
 (`!al be ga (y:real^(3,1)finite_sum).
      al differentiable at (ns_cyl_map y) /\ be differentiable at (ns_cyl_map y) /\
      ga differentiable at (ns_cyl_map y)
      ==> partial_derivative 1 (ns_axisym_field al be ga) y =
            vector[drop(al(ns_cyl_map y)); drop(be(ns_cyl_map y)); &0] +
            (&2 * fstcart y$1) %
            ns_axisym_field (partial_derivative 1 al) (partial_derivative 1 be)
                            (partial_derivative 1 ga) y /\
          partial_derivative 2 (ns_axisym_field al be ga) y =
            vector[--drop(be(ns_cyl_map y)); drop(al(ns_cyl_map y)); &0] +
            (&2 * fstcart y$2) %
            ns_axisym_field (partial_derivative 1 al) (partial_derivative 1 be)
                            (partial_derivative 1 ga) y /\
          partial_derivative 3 (ns_axisym_field al be ga) y =
            ns_axisym_field (partial_derivative 2 al) (partial_derivative 2 be)
                            (partial_derivative 2 ga) y /\
          partial_derivative 4 (ns_axisym_field al be ga) y =
            ns_axisym_field (partial_derivative 3 al) (partial_derivative 3 be)
                            (partial_derivative 3 ga) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_axisym_field al be ga differentiable at (y:real^(3,1)finite_sum)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NS_AXISYM_FIELD_DIFFERENTIABLE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i k. partial_derivative i (ns_axisym_field al be ga) (y:real^(3,1)finite_sum)$k =
          drop(partial_derivative i (\x. lift(ns_axisym_field al be ga x$k)) y)`
   (fun th -> REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; th]) THENL
   [ASM_SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT; LIFT_DROP; ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[ns_axisym_field; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  ASM_SIMP_TAC[NS_AX_PD_LIFT_ADD; NS_AX_PD_LIFT_SUB; NS_AX_PD_LIFT_MUL;
               NS_AX_PD_LIFT_FSTCART; NS_AX_DIFF_LIFT_MUL; NS_AX_DIFF_LIFT_FSTCART;
               LIFT_DROP; NS_CYL_DIFF_COMPOSE; NS_CYL_PD_COMPOSE_DROP; ARITH] THEN
  REAL_ARITH_TAC);;

(* The same under smoothness of the profiles on an open set W.             *)
let NS_AXISYM_FIELD_PD_SMOOTH = prove
 (`!W al be ga (y:real^(3,1)finite_sum).
      open W /\ smooth_map_on W al /\ smooth_map_on W be /\ smooth_map_on W ga /\
      ns_cyl_map y IN W
      ==> partial_derivative 1 (ns_axisym_field al be ga) y =
            vector[drop(al(ns_cyl_map y)); drop(be(ns_cyl_map y)); &0] +
            (&2 * fstcart y$1) %
            ns_axisym_field (partial_derivative 1 al) (partial_derivative 1 be)
                            (partial_derivative 1 ga) y /\
          partial_derivative 2 (ns_axisym_field al be ga) y =
            vector[--drop(be(ns_cyl_map y)); drop(al(ns_cyl_map y)); &0] +
            (&2 * fstcart y$2) %
            ns_axisym_field (partial_derivative 1 al) (partial_derivative 1 be)
                            (partial_derivative 1 ga) y /\
          partial_derivative 3 (ns_axisym_field al be ga) y =
            ns_axisym_field (partial_derivative 2 al) (partial_derivative 2 be)
                            (partial_derivative 2 ga) y /\
          partial_derivative 4 (ns_axisym_field al be ga) y =
            ns_axisym_field (partial_derivative 3 al) (partial_derivative 3 be)
                            (partial_derivative 3 ga) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_AXISYM_FIELD_PD THEN
  ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]);;

let NS_AXISYM_DIV = prove
 (`!W (al:real^3->real^1) be ga z.
    open W /\ smooth_map_on W al /\ smooth_map_on W be /\ smooth_map_on W ga /\
    ns_cyl_map z IN W
    ==> ns_div (ns_axisym_field al be ga) z =
          let w = ns_cyl_map z in
          &2 * drop(al w) + &2 * w$1 * ns_pd 1 al w + ns_pd 2 ga w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`W:real^3->bool`; `al:real^3->real^1`; `be:real^3->real^1`;
                 `ga:real^3->real^1`; `z:real^(3,1)finite_sum`]
         NS_AXISYM_FIELD_PD_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_div; SUM_3] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; ns_pd; NS_CYL_MAP_COMPONENTS; ns_axisym_field;
              VECTOR_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Second partial derivatives, the Laplacian, and the momentum residual.    *)
(* ------------------------------------------------------------------------- *)

(* A component of a second partial derivative, through a closed form of    *)
(* the first partial derivative valid on an open set.                      *)
let NS_AX_PD2_LOCAL_COMPONENT = prove
 (`!s (u:real^(3,1)finite_sum->real^3) (G:real^(3,1)finite_sum->real^3) i j k z.
      open s /\ smooth_map_on s u /\ z IN s /\
      (!y. y IN s ==> partial_derivative j u y = G y)
      ==> partial_derivative i (partial_derivative j u) z$k =
          drop(partial_derivative i (\y. lift(G y$k)) z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                 `partial_derivative j (u:real^(3,1)finite_sum->real^3)`;
                 `i:num`; `k:num`; `z:real^(3,1)finite_sum`] NS_PD_COMPONENT) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
  EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[]);;

(* d1 d1 u = 4 x1 (al_rho, be_rho, 0) + 2 F1 + 4 x1^2 F11.                   *)
let NS_AXISYM_FIELD_PD11 = prove
 (`!W al be ga (z:real^(3,1)finite_sum).
      open W /\ smooth_map_on W al /\ smooth_map_on W be /\ smooth_map_on W ga /\
      ns_cyl_map z IN W
      ==> partial_derivative 1 (partial_derivative 1 (ns_axisym_field al be ga)) z =
            (&4 * fstcart z$1) %
            vector[drop(partial_derivative 1 al (ns_cyl_map z));
                   drop(partial_derivative 1 be (ns_cyl_map z)); &0] +
            &2 % ns_axisym_field (partial_derivative 1 al) (partial_derivative 1 be)
                                 (partial_derivative 1 ga) z +
            (&4 * fstcart z$1 pow 2) %
            ns_axisym_field (partial_derivative 1 (partial_derivative 1 al))
                            (partial_derivative 1 (partial_derivative 1 be))
                            (partial_derivative 1 (partial_derivative 1 ga)) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`W:real^3->bool`; `al:real^3->real^1`; `be:real^3->real^1`;
                 `ga:real^3->real^1`] NS_AXISYM_FIELD_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!f:real^3->real^1. smooth_map_on W f
                                    ==> f differentiable at (ns_cyl_map z)`
  ASSUME_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. partial_derivative 1 (partial_derivative 1 (ns_axisym_field al be ga)) z$k =
        drop(partial_derivative 1
          (\y. lift((vector[drop(al(ns_cyl_map y)); drop(be(ns_cyl_map y)); &0] +
                     (&2 * fstcart y$1) %
                     ns_axisym_field (partial_derivative 1 al)
                       (partial_derivative 1 be) (partial_derivative 1 ga) y)$k)) z)`
   (fun th -> REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_AX_PD2_LOCAL_COMPONENT THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | ns_cyl_map z IN W}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`W:real^3->bool`; `al:real^3->real^1`; `be:real^3->real^1`;
                   `ga:real^3->real^1`; `y:real^(3,1)finite_sum`]
           NS_AXISYM_FIELD_PD_SMOOTH) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_axisym_field; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  NS_AX_ASM_SIMP_TAC[NS_AX_PD_LIFT_ADD; NS_AX_PD_LIFT_SUB; NS_AX_PD_LIFT_MUL;
               NS_AX_PD_LIFT_NEG; NS_AX_PD_LIFT_CONST; NS_AX_PD_LIFT_FSTCART;
               NS_AX_DIFF_LIFT_ADD; NS_AX_DIFF_LIFT_SUB; NS_AX_DIFF_LIFT_MUL;
               NS_AX_DIFF_LIFT_NEG; DIFFERENTIABLE_CONST; NS_AX_DIFF_LIFT_FSTCART;
               LIFT_DROP; NS_CYL_DIFF_COMPOSE; NS_CYL_PD_COMPOSE_DROP;
               SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX; ARITH] THEN
  REAL_ARITH_TAC);;

(* d2 d2 u = 4 x2 (-be_rho, al_rho, 0) + 2 F1 + 4 x2^2 F11.                  *)
let NS_AXISYM_FIELD_PD22 = prove
 (`!W al be ga (z:real^(3,1)finite_sum).
      open W /\ smooth_map_on W al /\ smooth_map_on W be /\ smooth_map_on W ga /\
      ns_cyl_map z IN W
      ==> partial_derivative 2 (partial_derivative 2 (ns_axisym_field al be ga)) z =
            (&4 * fstcart z$2) %
            vector[--drop(partial_derivative 1 be (ns_cyl_map z));
                   drop(partial_derivative 1 al (ns_cyl_map z)); &0] +
            &2 % ns_axisym_field (partial_derivative 1 al) (partial_derivative 1 be)
                                 (partial_derivative 1 ga) z +
            (&4 * fstcart z$2 pow 2) %
            ns_axisym_field (partial_derivative 1 (partial_derivative 1 al))
                            (partial_derivative 1 (partial_derivative 1 be))
                            (partial_derivative 1 (partial_derivative 1 ga)) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`W:real^3->bool`; `al:real^3->real^1`; `be:real^3->real^1`;
                 `ga:real^3->real^1`] NS_AXISYM_FIELD_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!f:real^3->real^1. smooth_map_on W f
                                    ==> f differentiable at (ns_cyl_map z)`
  ASSUME_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. partial_derivative 2 (partial_derivative 2 (ns_axisym_field al be ga)) z$k =
        drop(partial_derivative 2
          (\y. lift((vector[--drop(be(ns_cyl_map y)); drop(al(ns_cyl_map y)); &0] +
                     (&2 * fstcart y$2) %
                     ns_axisym_field (partial_derivative 1 al)
                       (partial_derivative 1 be) (partial_derivative 1 ga) y)$k)) z)`
   (fun th -> REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_AX_PD2_LOCAL_COMPONENT THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | ns_cyl_map z IN W}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`W:real^3->bool`; `al:real^3->real^1`; `be:real^3->real^1`;
                   `ga:real^3->real^1`; `y:real^(3,1)finite_sum`]
           NS_AXISYM_FIELD_PD_SMOOTH) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_axisym_field; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  NS_AX_ASM_SIMP_TAC[NS_AX_PD_LIFT_ADD; NS_AX_PD_LIFT_SUB; NS_AX_PD_LIFT_MUL;
               NS_AX_PD_LIFT_NEG; NS_AX_PD_LIFT_CONST; NS_AX_PD_LIFT_FSTCART;
               NS_AX_DIFF_LIFT_ADD; NS_AX_DIFF_LIFT_SUB; NS_AX_DIFF_LIFT_MUL;
               NS_AX_DIFF_LIFT_NEG; DIFFERENTIABLE_CONST; NS_AX_DIFF_LIFT_FSTCART;
               LIFT_DROP; NS_CYL_DIFF_COMPOSE; NS_CYL_PD_COMPOSE_DROP;
               SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX; ARITH] THEN
  REAL_ARITH_TAC);;

(* d3 d3 u = the field of the second z-derivatives.                         *)
let NS_AXISYM_FIELD_PD33 = prove
 (`!W al be ga (z:real^(3,1)finite_sum).
      open W /\ smooth_map_on W al /\ smooth_map_on W be /\ smooth_map_on W ga /\
      ns_cyl_map z IN W
      ==> partial_derivative 3 (partial_derivative 3 (ns_axisym_field al be ga)) z =
            ns_axisym_field (partial_derivative 2 (partial_derivative 2 al))
                            (partial_derivative 2 (partial_derivative 2 be))
                            (partial_derivative 2 (partial_derivative 2 ga)) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`W:real^3->bool`; `al:real^3->real^1`; `be:real^3->real^1`;
                 `ga:real^3->real^1`] NS_AXISYM_FIELD_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `partial_derivative 3 (partial_derivative 3 (ns_axisym_field al be ga)) z =
    partial_derivative 3 (ns_axisym_field (partial_derivative 2 al)
                            (partial_derivative 2 be) (partial_derivative 2 ga)) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | ns_cyl_map z IN W}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`W:real^3->bool`; `al:real^3->real^1`; `be:real^3->real^1`;
                   `ga:real^3->real^1`; `y:real^(3,1)finite_sum`]
           NS_AXISYM_FIELD_PD_SMOOTH) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`W:real^3->bool`; `partial_derivative 2 (al:real^3->real^1)`;
                 `partial_derivative 2 (be:real^3->real^1)`;
                 `partial_derivative 2 (ga:real^3->real^1)`; `z:real^(3,1)finite_sum`]
         NS_AXISYM_FIELD_PD_SMOOTH) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

(* The Laplacian: Lap(x_i f) = x_i (8 f_rho + 4 rho f_rhorho + f_zz) for    *)
(* i = 1, 2 and Lap f = 4 f_rho + 4 rho f_rhorho + f_zz.                     *)
let NS_AXISYM_LAPLACIAN = prove
 (`!W al be ga (z:real^(3,1)finite_sum).
      open W /\ smooth_map_on W al /\ smooth_map_on W be /\ smooth_map_on W ga /\
      ns_cyl_map z IN W
      ==> ns_laplacian (ns_axisym_field al be ga) z =
          let w = ns_cyl_map z in
          let lA = &8 * ns_pd 1 al w + &4 * w$1 * ns_pd 1 (partial_derivative 1 al) w +
                   ns_pd 2 (partial_derivative 2 al) w
          and lB = &8 * ns_pd 1 be w + &4 * w$1 * ns_pd 1 (partial_derivative 1 be) w +
                   ns_pd 2 (partial_derivative 2 be) w
          and lG = &4 * ns_pd 1 ga w + &4 * w$1 * ns_pd 1 (partial_derivative 1 ga) w +
                   ns_pd 2 (partial_derivative 2 ga) w in
          vector[fstcart z$1 * lA - fstcart z$2 * lB;
                 fstcart z$2 * lA + fstcart z$1 * lB; lG]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_laplacian; VSUM_3] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`W:real^3->bool`; `al:real^3->real^1`; `be:real^3->real^1`;
                   `ga:real^3->real^1`; `z:real^(3,1)finite_sum`] th) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC)
   [NS_AXISYM_FIELD_PD11; NS_AXISYM_FIELD_PD22; NS_AXISYM_FIELD_PD33] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; ns_pd; NS_CYL_MAP_COMPONENTS] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; ns_axisym_field; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Navier-Stokes residual of an axisymmetric field with pressure         *)
(* pr(rho, z, t), in the same Cartesian form.  The advection is              *)
(* (u.grad)u = (x1 A - x2 B, x2 A + x1 B, D ga) with D f = 2 rho al f_rho    *)
(* + ga f_z, A = al^2 - be^2 + D al and B = 2 al be + D be; the pressure     *)
(* gradient is (2 x1 pr_rho, 2 x2 pr_rho, pr_z).                             *)
(* ------------------------------------------------------------------------- *)

let NS_AXISYM_RESIDUAL = prove
 (`!W (al:real^3->real^1) be ga (pr:real^3->real^1) nu z.
    open W /\ smooth_map_on W al /\ smooth_map_on W be /\ smooth_map_on W ga /\
    smooth_map_on W pr /\ ns_cyl_map z IN W
    ==> let w = ns_cyl_map z in
        let aR = ns_pd 3 al w + drop(al w) pow 2 - drop(be w) pow 2 +
                 &2 * w$1 * drop(al w) * ns_pd 1 al w + drop(ga w) * ns_pd 2 al w -
                 nu * (&8 * ns_pd 1 al w + &4 * w$1 * ns_pd 1 (partial_derivative 1 al) w +
                       ns_pd 2 (partial_derivative 2 al) w) +
                 &2 * ns_pd 1 pr w
        and bR = ns_pd 3 be w + &2 * drop(al w) * drop(be w) +
                 &2 * w$1 * drop(al w) * ns_pd 1 be w + drop(ga w) * ns_pd 2 be w -
                 nu * (&8 * ns_pd 1 be w + &4 * w$1 * ns_pd 1 (partial_derivative 1 be) w +
                       ns_pd 2 (partial_derivative 2 be) w)
        and gR = ns_pd 3 ga w + &2 * w$1 * drop(al w) * ns_pd 1 ga w + drop(ga w) * ns_pd 2 ga w -
                 nu * (&4 * ns_pd 1 ga w + &4 * w$1 * ns_pd 1 (partial_derivative 1 ga) w +
                       ns_pd 2 (partial_derivative 2 ga) w) +
                 ns_pd 2 pr w in
        ns_residual nu (ns_axisym_field al be ga) (\z. pr(ns_cyl_map z)) z =
        vector[fstcart z$1 * aR - fstcart z$2 * bR; fstcart z$2 * aR + fstcart z$1 * bR; gR]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`W:real^3->bool`; `al:real^3->real^1`; `be:real^3->real^1`;
                 `ga:real^3->real^1`; `z:real^(3,1)finite_sum`]
         NS_AXISYM_FIELD_PD_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`W:real^3->bool`; `al:real^3->real^1`; `be:real^3->real^1`;
                 `ga:real^3->real^1`; `z:real^(3,1)finite_sum`]
         NS_AXISYM_LAPLACIAN) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`pr:real^3->real^1`; `z:real^(3,1)finite_sum`]
         NS_CYL_PD_COMPOSE_DROP) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; STRIP_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[ns_residual; ns_grad; VSUM_3] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; LAMBDA_BETA; ARITH; VECTOR_ADD_COMPONENT;
           VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pd; NS_CYL_MAP_COMPONENTS; ns_axisym_field; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

