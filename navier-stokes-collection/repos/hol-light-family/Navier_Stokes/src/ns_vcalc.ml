(* ========================================================================= *)
(* Vector calculus for space-time fields: curl and divergence identities.   *)
(* ========================================================================= *)

needs "src/ns_local_iface.ml";;
needs "src/ns_smooth_elem.ml";;
needs "Multivariate/cross.ml";;

(* cross.ml calls prioritize_vector(): restore the default real priority. *)
prioritize_real();;

type_invention_error := true;;

let NS_SPACE_COMPONENT_SMOOTH = prove
 (`!s (a:real^(3,1)finite_sum->real^N) i k.
      open s /\ smooth_map_on s a
      ==> smooth_map_on s (\z. lift(partial_derivative i a z$k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
  ASM_SIMP_TAC[ETA_AX; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

let SMOOTH_MAP_ON_NS_CURL = prove
 (`!s (a:real^(3,1)finite_sum->real^3).
      open s /\ smooth_map_on s a ==> smooth_map_on s (ns_curl a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC I [MATCH_MP SMOOTH_MAP_ON_COMPONENTWISE th]) THEN
  REWRITE_TAC[DIMINDEX_3; ns_curl] THEN
  REWRITE_TAC[ARITH_RULE `1 <= k /\ k <= 3 <=> k = 1 \/ k = 2 \/ k = 3`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_3] THEN
  REWRITE_TAC[LIFT_SUB] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
  ASM_SIMP_TAC[NS_SPACE_COMPONENT_SMOOTH]);;

(* Components of partials of a smooth space-time field.                     *)
let NS_PD_COMPONENT = prove
 (`!s (a:real^(3,1)finite_sum->real^N) i k z.
      open s /\ smooth_map_on s a /\ z IN s
      ==> partial_derivative i a z$k = drop(partial_derivative i (\z. lift(a z$k)) z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`i:num`; `k:num`; `a:real^(3,1)finite_sum->real^N`; `z:real^(3,1)finite_sum`]
         PARTIAL_DERIVATIVE_COMPONENT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  SIMP_TAC[LIFT_DROP]);;

(* Mixed partials of a smooth space-time map commute.                       *)
let NS_PD_SYM = prove
 (`!s (f:real^(3,1)finite_sum->real^N) z i j.
      open s /\ smooth_map_on s f /\ z IN s /\ 1 <= i /\ i <= 4 /\ 1 <= j /\ j <= 4
      ==> partial_derivative i (partial_derivative j f) z =
          partial_derivative j (partial_derivative i f) z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_SYM THEN
  EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1; ARITH] THEN
  ASM_MESON_TAC[smooth_map_on]);;

let NS_DIV_CURL = prove
 (`!s (a:real^(3,1)finite_sum->real^3) z.
      open s /\ smooth_map_on s a /\ z IN s ==> ns_div (ns_curl a) z = &0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = \k z:real^(3,1)finite_sum. lift((a:real^(3,1)finite_sum->real^3) z$k)` THEN
  SUBGOAL_THEN `!k. smooth_map_on s ((c:num->real^(3,1)finite_sum->real^1) k)` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN s ==> lift(ns_curl a y$1) =
                    partial_derivative 2 ((c:num->real^(3,1)finite_sum->real^1) 3) y -
                    partial_derivative 3 (c 2) y) /\
    (!y. y IN s ==> lift(ns_curl a y$2) =
                    partial_derivative 3 (c 1) y - partial_derivative 1 (c 3) y) /\
    (!y. y IN s ==> lift(ns_curl a y$3) =
                    partial_derivative 1 (c 2) y - partial_derivative 2 (c 1) y)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_curl; VECTOR_3] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_SUB; LIFT_DROP] THEN EXPAND_TAC "c" THEN
    ASM_MESON_TAC[NS_PD_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (ns_curl (a:real^(3,1)finite_sum->real^3))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_NS_CURL]; ALL_TAC] THEN
  REWRITE_TAC[ns_div; SUM_3] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `ns_curl (a:real^(3,1)finite_sum->real^3)`]
         NS_PD_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> SIMP_TAC[th; ASSUME `(z:real^(3,1)finite_sum) IN s`]) THEN
  SUBGOAL_THEN
   `partial_derivative 1 (\y:real^(3,1)finite_sum. lift(ns_curl a y$1)) z =
    partial_derivative 1 (\y. partial_derivative 2 ((c:num->real^(3,1)finite_sum->real^1) 3) y -
                             partial_derivative 3 (c 2) y) z /\
    partial_derivative 2 (\y:real^(3,1)finite_sum. lift(ns_curl a y$2)) z =
    partial_derivative 2 (\y. partial_derivative 3 (c 1) y - partial_derivative 1 (c 3) y) z /\
    partial_derivative 3 (\y:real^(3,1)finite_sum. lift(ns_curl a y$3)) z =
    partial_derivative 3 (\y. partial_derivative 1 (c 2) y - partial_derivative 2 (c 1) y) z`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j k. partial_derivative j ((c:num->real^(3,1)finite_sum->real^1) k)
                      differentiable at z`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_SUB; DROP_SUB; ETA_AX] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `(c:num->real^(3,1)finite_sum->real^1) 3`;
                `z:real^(3,1)finite_sum`; `1`; `2`] NS_PD_SYM) THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `(c:num->real^(3,1)finite_sum->real^1) 2`;
                `z:real^(3,1)finite_sum`; `1`; `3`] NS_PD_SYM) THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `(c:num->real^(3,1)finite_sum->real^1) 1`;
                `z:real^(3,1)finite_sum`; `2`; `3`] NS_PD_SYM) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REAL_ARITH_TAC);;

(* div (c b) = c div b + grad c . b for a scalar c and a vector field b.     *)
let NS_DIV_MUL = prove
 (`!s (c:real^(3,1)finite_sum->real^1) (b:real^(3,1)finite_sum->real^3) z.
      open s /\ smooth_map_on s c /\ smooth_map_on s b /\ z IN s
      ==> ns_div (\z. drop(c z) % b z) z =
          drop(c z) * ns_div b z + ns_grad c z dot b z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on s (\z:real^(3,1)finite_sum. drop(c z) % (b:real^(3,1)finite_sum->real^3) z)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_MUL_DROP_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:real^(3,1)finite_sum->real^1) differentiable at z /\
                (b:real^(3,1)finite_sum->real^3) differentiable at z`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  ASM_SIMP_TAC[ns_div; ns_grad; PARTIAL_DERIVATIVE_MUL; ETA_AX] THEN
  REWRITE_TAC[SUM_3; DOT_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

(* For an azimuthal field b (no axial part, orthogonal to (x1,x2,0)) and a   *)
(* scalar c whose horizontal gradient is a multiple of (x1,x2): grad c . b = 0. *)
let NS_GRAD_DOT_AZIMUTHAL = prove
 (`!(c:real^(3,1)finite_sum->real^1) (b:real^(3,1)finite_sum->real^3) z g.
      b z$3 = &0 /\ fstcart z$1 * b z$1 + fstcart z$2 * b z$2 = &0 /\
      drop(partial_derivative 1 c z) = fstcart z$1 * g /\
      drop(partial_derivative 2 c z) = fstcart z$2 * g
      ==> ns_grad c z dot b z = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_grad; DOT_3] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `fstcart(z:real^(3,1)finite_sum)$1 * (b:real^(3,1)finite_sum->real^3) z$1 +
               fstcart z$2 * b z$2 = &0` THEN
  CONV_TAC REAL_RING);;
(* curl (c a) = c curl a + grad c x a.                                       *)
let NS_CURL_MUL = prove
 (`!s (c:real^(3,1)finite_sum->real^1) (a:real^(3,1)finite_sum->real^3) z.
      open s /\ smooth_map_on s c /\ smooth_map_on s a /\ z IN s
      ==> ns_curl (\z. drop(c z) % a z) z =
          drop(c z) % ns_curl a z + ns_grad c z cross a z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c:real^(3,1)finite_sum->real^1) differentiable at z /\
                (a:real^(3,1)finite_sum->real^3) differentiable at z`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  ASM_SIMP_TAC[ns_curl; ns_grad; PARTIAL_DERIVATIVE_MUL; ETA_AX] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; CROSS_COMPONENTS;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_SUB_COMPONENT] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

(* The curl and divergence only depend on the field near the point.         *)
let NS_CURL_LOCAL = prove
 (`!(a:real^(3,1)finite_sum->real^3) b s z.
      open s /\ z IN s /\ (!y. y IN s ==> a y = b y) ==> ns_curl a z = ns_curl b z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_curl] THEN
  SUBGOAL_THEN `!i. partial_derivative i (a:real^(3,1)finite_sum->real^3) z =
                    partial_derivative i b z`
  (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
  EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[]);;

let NS_DIV_LOCAL = prove
 (`!(a:real^(3,1)finite_sum->real^3) b s z.
      open s /\ z IN s /\ (!y. y IN s ==> a y = b y) ==> ns_div a z = ns_div b z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_div] THEN
  SUBGOAL_THEN `!i. partial_derivative i (a:real^(3,1)finite_sum->real^3) z =
                    partial_derivative i b z`
  (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
  EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[]);;

