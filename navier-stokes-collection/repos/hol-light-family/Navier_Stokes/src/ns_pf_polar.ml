(* ========================================================================= *)
(* File ns_pf_polar.ml: the generic layers of Proposition 8.1 and of the     *)
(* Section 9 field identities: polar map and cylindrical calculus, angular   *)
(* means of the NS residual, torus shifts and the bridge, chart readings     *)
(* along graphs, chart operators as physical derivatives.                    *)
(*                                                                           *)
(* Fragment f0: the polar map w = (r, z, t, theta) |-> space-time point,    *)
(* the cylindrical frame, cylindrical components of a space-time vector     *)
(* field, and the polar chain rule (first order).  Generic: no Section 6-9  *)
(* objects.                                                                  *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_graph.ml";;
needs "src/ns_pf_classes.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The polar map.  A point w of real^(3,1)finite_sum is read as             *)
(* (r, z, t; theta) = (fstcart w$1, fstcart w$2, fstcart w$3; drop(sndcart w)) *)
(* and mapped to the space-time point (r cos theta, r sin theta, z; t).     *)
(* The cylindrical frame e_r, e_theta at angle theta; the cylindrical       *)
(* components of a space-time vector field u, pulled back to w; the angular *)
(* average over [0, 2 pi] of a function of w, as a function of m = (r,z,t). *)
(* ------------------------------------------------------------------------- *)

let ns_pfpol_pol = new_definition
 `ns_pfpol_pol (w:real^(3,1)finite_sum) =
    pastecart (vector[fstcart w$1 * cos(drop(sndcart w)); fstcart w$1 * sin(drop(sndcart w));
                      fstcart w$2]:real^3)
              (lift(fstcart w$3))`;;

let ns_pfpol_er = new_definition
 `ns_pfpol_er th = vector[cos th; sin th; &0]:real^3`;;

let ns_pfpol_eth = new_definition
 `ns_pfpol_eth th = vector[--(sin th); cos th; &0]:real^3`;;

let ns_pfpol_cyl = new_definition
 `ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) (w:real^(3,1)finite_sum) =
    vector[u(ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w));
           u(ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w));
           u(ns_pfpol_pol w)$3]:real^3`;;

let ns_pfpol_avg = new_definition
 `ns_pfpol_avg (G:real^(3,1)finite_sum->real^N) (m:real^3) =
    inv(&2 * pi) % integral (interval[lift(&0),lift(&2 * pi)]) (\s. G(pastecart m s))`;;

let NS_PF_POLAR_POL_COMPONENTS = prove
 (`!w:real^(3,1)finite_sum.
     fstcart(ns_pfpol_pol w)$1 = fstcart w$1 * cos(drop(sndcart w)) /\
     fstcart(ns_pfpol_pol w)$2 = fstcart w$1 * sin(drop(sndcart w)) /\
     fstcart(ns_pfpol_pol w)$3 = fstcart w$2 /\
     drop(sndcart(ns_pfpol_pol w)) = fstcart w$3`,
  REWRITE_TAC[ns_pfpol_pol; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP]);;

(* ------------------------------------------------------------------------- *)
(* Derivatives of the angle functions and of the frame.                     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_POLAR_HAS_DERIVATIVE_COS_TH = prove
 (`!w:real^(3,1)finite_sum.
     ((\w:real^(3,1)finite_sum. lift(cos(drop(sndcart w)))) has_derivative
      (\h. --(sin(drop(sndcart w))) % sndcart h)) (at w)`,
  GEN_TAC THEN
  SUBGOAL_THEN `(\w:real^(3,1)finite_sum. lift(cos(drop(sndcart w)))) =
                (lift o cos o drop) o (sndcart:real^(3,1)finite_sum->real^1)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(\h:real^(3,1)finite_sum. --(sin(drop(sndcart(w:real^(3,1)finite_sum)))) % sndcart h) =
                (\x:real^1. --(sin(drop(sndcart(w:real^(3,1)finite_sum)))) % x) o
                (sndcart:real^(3,1)finite_sum->real^1)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN
  SIMP_TAC[HAS_DERIVATIVE_LINEAR; LINEAR_SNDCART] THEN
  MP_TAC(SPEC `drop(sndcart(w:real^(3,1)finite_sum))` HAS_REAL_DERIVATIVE_COS) THEN
  REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT; LIFT_DROP]);;

let NS_PF_POLAR_HAS_DERIVATIVE_SIN_TH = prove
 (`!w:real^(3,1)finite_sum.
     ((\w:real^(3,1)finite_sum. lift(sin(drop(sndcart w)))) has_derivative
      (\h. cos(drop(sndcart w)) % sndcart h)) (at w)`,
  GEN_TAC THEN
  SUBGOAL_THEN `(\w:real^(3,1)finite_sum. lift(sin(drop(sndcart w)))) =
                (lift o sin o drop) o (sndcart:real^(3,1)finite_sum->real^1)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(\h:real^(3,1)finite_sum. cos(drop(sndcart(w:real^(3,1)finite_sum))) % sndcart h) =
                (\x:real^1. cos(drop(sndcart(w:real^(3,1)finite_sum))) % x) o
                (sndcart:real^(3,1)finite_sum->real^1)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN
  SIMP_TAC[HAS_DERIVATIVE_LINEAR; LINEAR_SNDCART] THEN
  MP_TAC(SPEC `drop(sndcart(w:real^(3,1)finite_sum))` HAS_REAL_DERIVATIVE_SIN) THEN
  REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT; LIFT_DROP]);;

let NS_PF_POLAR_PASTECART_EXPAND = prove
 (`!(x:real^3) (y:real^1).
     pastecart x y = x$1 % basis 1 + x$2 % basis 2 + x$3 % basis 3 + drop y % basis 4`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  SIMP_TAC[FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL; NS_SIM_BASIS_SPACE;
           NS_SIM_BASIS_TIME; ARITH] THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_LID; VECTOR_ADD_RID] THEN CONJ_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT; ARITH; VEC_COMPONENT] THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP; REAL_MUL_RID]]);;

let NS_PF_POLAR_ER_HAS_DERIVATIVE = prove
 (`!w:real^(3,1)finite_sum.
     ((\w. ns_pfpol_er(drop(sndcart w))) has_derivative
      (\h. drop(sndcart h) % ns_pfpol_eth(drop(sndcart w)))) (at w)`,
  GEN_TAC THEN
  SUBGOAL_THEN `(\w:real^(3,1)finite_sum. ns_pfpol_er(drop(sndcart w))) =
                (\w. drop(lift(cos(drop(sndcart w)))) % basis 1 + drop(lift(sin(drop(sndcart w)))) % basis 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pfpol_er; LIFT_DROP] THEN GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT; ARITH; VECTOR_3] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\h:real^(3,1)finite_sum. drop(sndcart h) % ns_pfpol_eth(drop(sndcart(w:real^(3,1)finite_sum)))) =
                (\h. drop(--(sin(drop(sndcart w))) % sndcart h) % basis 1 +
                     drop(cos(drop(sndcart w)) % sndcart h) % basis 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pfpol_eth; DROP_CMUL] THEN GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT; ARITH; VECTOR_3] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC HAS_DERIVATIVE_VMUL_DROP THEN
  REWRITE_TAC[NS_PF_POLAR_HAS_DERIVATIVE_COS_TH; NS_PF_POLAR_HAS_DERIVATIVE_SIN_TH]);;

let NS_PF_POLAR_ETH_HAS_DERIVATIVE = prove
 (`!w:real^(3,1)finite_sum.
     ((\w. ns_pfpol_eth(drop(sndcart w))) has_derivative
      (\h. --(drop(sndcart h)) % ns_pfpol_er(drop(sndcart w)))) (at w)`,
  GEN_TAC THEN
  SUBGOAL_THEN `(\w:real^(3,1)finite_sum. ns_pfpol_eth(drop(sndcart w))) =
                (\w. --(drop(lift(sin(drop(sndcart w)))) % basis 1) + drop(lift(cos(drop(sndcart w)))) % basis 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pfpol_eth; LIFT_DROP] THEN GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
             VECTOR_NEG_COMPONENT; BASIS_COMPONENT; ARITH; VECTOR_3] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\h:real^(3,1)finite_sum. --(drop(sndcart h)) % ns_pfpol_er(drop(sndcart(w:real^(3,1)finite_sum)))) =
                (\h. --(drop(cos(drop(sndcart w)) % sndcart h) % basis 1) +
                     drop(--(sin(drop(sndcart w))) % sndcart h) % basis 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pfpol_er; DROP_CMUL] THEN GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
             VECTOR_NEG_COMPONENT; BASIS_COMPONENT; ARITH; VECTOR_3] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_NEG; ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_VMUL_DROP THEN
  REWRITE_TAC[NS_PF_POLAR_HAS_DERIVATIVE_COS_TH; NS_PF_POLAR_HAS_DERIVATIVE_SIN_TH]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of the polar map, its smoothness and partial derivatives,  *)
(* and the first-order polar chain rule with its inversion (r <> 0).        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_POLAR_POL_HAS_DERIVATIVE = prove
 (`!w:real^(3,1)finite_sum.
     (ns_pfpol_pol has_derivative
      (\h. pastecart (fstcart h$1 % ns_pfpol_er(drop(sndcart w)) +
                      fstcart w$1 % (drop(sndcart h) % ns_pfpol_eth(drop(sndcart w))) +
                      fstcart h$2 % basis 3)
                     (lift(fstcart h$3)))) (at w)`,
  GEN_TAC THEN
  SUBGOAL_THEN `ns_pfpol_pol =
                (\w:real^(3,1)finite_sum.
                   pastecart (fstcart w$1 % ns_pfpol_er(drop(sndcart w)) + drop(lift(fstcart w$2)) % basis 3)
                             (lift(fstcart w$3)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pfpol_pol; ns_pfpol_er; PASTECART_INJ; LIFT_DROP] THEN GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT; ARITH; VECTOR_3] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\h:real^(3,1)finite_sum.
       pastecart (fstcart h$1 % ns_pfpol_er(drop(sndcart(w:real^(3,1)finite_sum))) +
                  fstcart w$1 % (drop(sndcart h) % ns_pfpol_eth(drop(sndcart w))) +
                  fstcart h$2 % basis 3)
                 (lift(fstcart h$3))) =
    (\h. pastecart ((fstcart w$1 % (drop(sndcart h) % ns_pfpol_eth(drop(sndcart w))) +
                     fstcart h$1 % ns_pfpol_er(drop(sndcart w))) +
                    drop(lift(fstcart h$2)) % basis 3)
                   (lift(fstcart h$3)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP] THEN GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\w:real^(3,1)finite_sum. fstcart w$1`; `\h:real^(3,1)finite_sum. fstcart h$1`;
                     `\w:real^(3,1)finite_sum. ns_pfpol_er(drop(sndcart w))`;
                     `\h:real^(3,1)finite_sum. drop(sndcart h) % ns_pfpol_eth(drop(sndcart(w:real^(3,1)finite_sum)))`;
                     `w:real^(3,1)finite_sum`] HAS_DERIVATIVE_MUL_AT) THEN
      REWRITE_TAC[NS_PF_POLAR_ER_HAS_DERIVATIVE] THEN
      REWRITE_TAC[o_DEF] THEN
      SIMP_TAC[HAS_DERIVATIVE_LINEAR; NS_AX_LINEAR_LIFT_FSTCART; ETA_AX];
      MATCH_MP_TAC HAS_DERIVATIVE_VMUL_DROP THEN
      SIMP_TAC[HAS_DERIVATIVE_LINEAR; NS_AX_LINEAR_LIFT_FSTCART; ETA_AX]];
    SIMP_TAC[HAS_DERIVATIVE_LINEAR; NS_AX_LINEAR_LIFT_FSTCART; ETA_AX]]);;

let NS_PF_POLAR_SMOOTH_LINEAR = prove
 (`!s (f:real^M->real^N). open s /\ linear f ==> smooth_map_on s f`,
  SIMP_TAC[smooth_map_on; CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN]);;

let NS_PF_POLAR_SMOOTH_VECTOR3 = prove
 (`!s (a:real^M->real) b c.
     open s /\ smooth_map_on s (\x. lift(a x)) /\ smooth_map_on s (\x. lift(b x)) /\
     smooth_map_on s (\x. lift(c x))
     ==> smooth_map_on s (\x. vector[a x; b x; c x]:real^3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. vector[a x; b x; c x]:real^3`]
    SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_3; FORALL_3; VECTOR_3] THEN ASM_REWRITE_TAC[]);;

let NS_PF_POLAR_SMOOTH_FST_COMP = prove
 (`!s k. open s ==> smooth_map_on s (\w:real^(3,1)finite_sum. lift(fstcart w$k))`,
  SIMP_TAC[NS_PF_POLAR_SMOOTH_LINEAR; NS_AX_LINEAR_LIFT_FSTCART]);;

let NS_PF_POLAR_SMOOTH_COS_TH = prove
 (`!s. open s ==> smooth_map_on s (\w:real^(3,1)finite_sum. lift(cos(drop(sndcart w))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COS THEN
  ASM_SIMP_TAC[NS_PF_POLAR_SMOOTH_LINEAR; LINEAR_SNDCART]);;

let NS_PF_POLAR_SMOOTH_SIN_TH = prove
 (`!s. open s ==> smooth_map_on s (\w:real^(3,1)finite_sum. lift(sin(drop(sndcart w))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_SIN THEN
  ASM_SIMP_TAC[NS_PF_POLAR_SMOOTH_LINEAR; LINEAR_SNDCART]);;

let NS_PF_POLAR_SMOOTH_MUL = prove
 (`!s (a:real^M->real) b.
     open s /\ smooth_map_on s (\x. lift(a x)) /\ smooth_map_on s (\x. lift(b x))
     ==> smooth_map_on s (\x. lift(a x * b x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(a x)`; `\x:real^M. lift(b x)`]
    SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_POLAR_POL_SMOOTH = prove
 (`smooth_map_on (:real^(3,1)finite_sum) ns_pfpol_pol`,
  SUBGOAL_THEN
   `ns_pfpol_pol =
    (\w:real^(3,1)finite_sum.
       pastecart (vector[fstcart w$1 * cos(drop(sndcart w)); fstcart w$1 * sin(drop(sndcart w));
                         fstcart w$2]:real^3) (lift(fstcart w$3)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pfpol_pol]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
  SIMP_TAC[NS_PF_POLAR_SMOOTH_FST_COMP; OPEN_UNIV] THEN
  MATCH_MP_TAC NS_PF_POLAR_SMOOTH_VECTOR3 THEN
  SIMP_TAC[OPEN_UNIV; NS_PF_POLAR_SMOOTH_FST_COMP] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_POLAR_SMOOTH_MUL THEN
  SIMP_TAC[OPEN_UNIV; NS_PF_POLAR_SMOOTH_FST_COMP; NS_PF_POLAR_SMOOTH_COS_TH;
           NS_PF_POLAR_SMOOTH_SIN_TH]);;

let NS_PF_POLAR_POL_DIFFERENTIABLE = prove
 (`!w. ns_pfpol_pol differentiable (at w)`,
  GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_PF_POLAR_POL_SMOOTH]);;

let NS_PF_POLAR_POL_PD = prove
 (`!w:real^(3,1)finite_sum.
     partial_derivative 1 ns_pfpol_pol w = pastecart (ns_pfpol_er(drop(sndcart w))) (vec 0) /\
     partial_derivative 2 ns_pfpol_pol w = basis 3 /\
     partial_derivative 3 ns_pfpol_pol w = basis 4 /\
     partial_derivative 4 ns_pfpol_pol w =
       pastecart (fstcart w$1 % ns_pfpol_eth(drop(sndcart w))) (vec 0)`,
  GEN_TAC THEN
  MP_TAC(SPEC `w:real^(3,1)finite_sum` NS_PF_POLAR_POL_HAS_DERIVATIVE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[partial_derivative; GSYM(MATCH_MP FRECHET_DERIVATIVE_AT th)]) THEN
  SIMP_TAC[NS_SIM_BASIS_SPACE; NS_SIM_BASIS_TIME; ARITH] THEN
  SIMP_TAC[BASIS_COMPONENT; VEC_COMPONENT; DIMINDEX_3; ARITH; DROP_VEC; LIFT_DROP] THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_MUL_LID; VECTOR_MUL_RZERO; VECTOR_ADD_LID; VECTOR_ADD_RID;
              LIFT_NUM] THEN
  REWRITE_TAC[NS_PF_POLAR_PASTECART_EXPAND; VEC_COMPONENT; DROP_VEC; LIFT_DROP;
              VECTOR_MUL_LZERO; VECTOR_ADD_LID; VECTOR_ADD_RID; VECTOR_MUL_LID] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH; VECTOR_MUL_LZERO; VECTOR_MUL_LID;
           VECTOR_ADD_LID; VECTOR_ADD_RID]);;

let NS_PF_POLAR_FD_LINEAR = prove
 (`!(G:real^M->real^N) x. G differentiable (at x) ==> linear(frechet_derivative G (at x))`,
  REWRITE_TAC[FRECHET_DERIVATIVE_WORKS] THEN MESON_TAC[has_derivative]);;

let NS_PF_POLAR_DIFF_BILINEAR = prove
 (`!(h:real^N->real^P->real^Q) (f:real^M->real^N) g x.
     bilinear h /\ f differentiable (at x) /\ g differentiable (at x)
     ==> (\x. h (f x) (g x)) differentiable (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[differentiable] THEN
  EXISTS_TAC `\d. (h:real^N->real^P->real^Q) ((f:real^M->real^N) x) (frechet_derivative g (at x) d) +
                  h (frechet_derivative f (at x) d) ((g:real^M->real^P) x)` THEN
  MATCH_MP_TAC HAS_DERIVATIVE_BILINEAR_AT THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]);;


let NS_PF_POLAR_DIFF_COMPONENT = prove
 (`!(f:real^M->real^N) x k. f differentiable (at x) ==> (\x. lift(f x$k)) differentiable (at x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. lift((f:real^M->real^N) x$k)) = (\y:real^N. lift(y$k)) o f` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[DIFFERENTIABLE_LIFT_COMPONENT]);;


let NS_PF_POLAR_POL_CHAIN = prove
 (`!(G:real^(3,1)finite_sum->real^N) w.
     G differentiable (at (ns_pfpol_pol w))
     ==> partial_derivative 1 (\w. G(ns_pfpol_pol w)) w =
           cos(drop(sndcart w)) % partial_derivative 1 G (ns_pfpol_pol w) +
           sin(drop(sndcart w)) % partial_derivative 2 G (ns_pfpol_pol w) /\
         partial_derivative 2 (\w. G(ns_pfpol_pol w)) w = partial_derivative 3 G (ns_pfpol_pol w) /\
         partial_derivative 3 (\w. G(ns_pfpol_pol w)) w = partial_derivative 4 G (ns_pfpol_pol w) /\
         partial_derivative 4 (\w. G(ns_pfpol_pol w)) w =
           (fstcart w$1 * --(sin(drop(sndcart w)))) % partial_derivative 1 G (ns_pfpol_pol w) +
           (fstcart w$1 * cos(drop(sndcart w))) % partial_derivative 2 G (ns_pfpol_pol w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\w. (G:real^(3,1)finite_sum->real^N)(ns_pfpol_pol w)) = G o ns_pfpol_pol`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; NS_PF_POLAR_POL_DIFFERENTIABLE; NS_PF_POLAR_POL_PD] THEN
  REWRITE_TAC[NS_PF_POLAR_PASTECART_EXPAND; ns_pfpol_er; ns_pfpol_eth; VECTOR_3; VEC_COMPONENT;
              DROP_VEC; VECTOR_MUL_COMPONENT; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_POLAR_FD_LINEAR) THEN
  ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL; partial_derivative] THEN
  REWRITE_TAC[REAL_MUL_RZERO; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  ASM_SIMP_TAC[LINEAR_0; VECTOR_ADD_RID]);;

let NS_PF_POLAR_POL_INV = prove
 (`!(G:real^(3,1)finite_sum->real^N) w.
     G differentiable (at (ns_pfpol_pol w)) /\ ~(fstcart w$1 = &0)
     ==> partial_derivative 1 G (ns_pfpol_pol w) =
           cos(drop(sndcart w)) % partial_derivative 1 (\w. G(ns_pfpol_pol w)) w -
           (sin(drop(sndcart w)) / fstcart w$1) % partial_derivative 4 (\w. G(ns_pfpol_pol w)) w /\
         partial_derivative 2 G (ns_pfpol_pol w) =
           sin(drop(sndcart w)) % partial_derivative 1 (\w. G(ns_pfpol_pol w)) w +
           (cos(drop(sndcart w)) / fstcart w$1) % partial_derivative 4 (\w. G(ns_pfpol_pol w)) w /\
         partial_derivative 3 G (ns_pfpol_pol w) = partial_derivative 2 (\w. G(ns_pfpol_pol w)) w /\
         partial_derivative 4 G (ns_pfpol_pol w) = partial_derivative 3 (\w. G(ns_pfpol_pol w)) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_POLAR_POL_CHAIN) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(SPEC `drop(sndcart(w:real^(3,1)finite_sum))` SIN_CIRCLE) THEN
  ABBREV_TAC `cc = cos(drop(sndcart(w:real^(3,1)finite_sum)))` THEN
  ABBREV_TAC `ss = sin(drop(sndcart(w:real^(3,1)finite_sum)))` THEN
  ABBREV_TAC `rr = fstcart(w:real^(3,1)finite_sum)$1` THEN
  DISCH_TAC THEN
  SIMP_TAC[CART_EQ; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `ss pow 2 + cc pow 2 = &1` THEN UNDISCH_TAC `~(rr = &0)` THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Partial derivatives of the cylindrical components.                       *)
(* ------------------------------------------------------------------------- *)

let NS_PF_POLAR_POL_COMPOSE_DIFF = prove
 (`!(G:real^(3,1)finite_sum->real^N) w.
     G differentiable (at (ns_pfpol_pol w)) ==> (\w. G(ns_pfpol_pol w)) differentiable (at w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. (G:real^(3,1)finite_sum->real^N)(ns_pfpol_pol w)) = G o ns_pfpol_pol`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[NS_PF_POLAR_POL_DIFFERENTIABLE]);;

let NS_PF_POLAR_ER_DIFF = prove
 (`!w:real^(3,1)finite_sum. (\w. ns_pfpol_er(drop(sndcart w))) differentiable (at w)`,
  MESON_TAC[differentiable; NS_PF_POLAR_ER_HAS_DERIVATIVE]);;

let NS_PF_POLAR_ETH_DIFF = prove
 (`!w:real^(3,1)finite_sum. (\w. ns_pfpol_eth(drop(sndcart w))) differentiable (at w)`,
  MESON_TAC[differentiable; NS_PF_POLAR_ETH_HAS_DERIVATIVE]);;

let NS_PF_POLAR_ER_PD = prove
 (`!w:real^(3,1)finite_sum i.
     partial_derivative i (\w. ns_pfpol_er(drop(sndcart w))) w =
     (if i = 4 then ns_pfpol_eth(drop(sndcart w)) else vec 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[partial_derivative] THEN
  MP_TAC(SPEC `w:real^(3,1)finite_sum` NS_PF_POLAR_ER_HAS_DERIVATIVE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP FRECHET_DERIVATIVE_AT th)]) THEN
  REWRITE_TAC[NS_AX_DROP_SNDCART_BASIS] THEN COND_CASES_TAC THEN
  REWRITE_TAC[VECTOR_MUL_LID; VECTOR_MUL_LZERO]);;

let NS_PF_POLAR_ETH_PD = prove
 (`!w:real^(3,1)finite_sum i.
     partial_derivative i (\w. ns_pfpol_eth(drop(sndcart w))) w =
     (if i = 4 then --(ns_pfpol_er(drop(sndcart w))) else vec 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[partial_derivative] THEN
  MP_TAC(SPEC `w:real^(3,1)finite_sum` NS_PF_POLAR_ETH_HAS_DERIVATIVE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP FRECHET_DERIVATIVE_AT th)]) THEN
  REWRITE_TAC[NS_AX_DROP_SNDCART_BASIS] THEN COND_CASES_TAC THEN
  REWRITE_TAC[VECTOR_MUL_LNEG; VECTOR_MUL_LID; VECTOR_MUL_LZERO; VECTOR_NEG_0; REAL_NEG_0]);;

let NS_PF_POLAR_PD_DOT = prove
 (`!(f:real^M->real^N) g x i.
     f differentiable (at x) /\ g differentiable (at x)
     ==> partial_derivative i (\x. lift(f x dot g x)) x =
         lift(partial_derivative i f x dot g x + f x dot partial_derivative i g x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\a b:real^N. lift(a dot b)`; `f:real^M->real^N`; `g:real^M->real^N`;
                 `i:num`; `x:real^M`] NS_PF_CLASSES_PARTIAL_BILINEAR) THEN
  ASM_REWRITE_TAC[BILINEAR_DOT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LIFT_ADD] THEN VECTOR_ARITH_TAC);;

let NS_PF_POLAR_CYL_PD = prove
 (`!(u:real^(3,1)finite_sum->real^3) w i.
     u differentiable (at (ns_pfpol_pol w))
     ==> partial_derivative i (\w. lift(ns_pfpol_cyl u w$1)) w =
           lift(partial_derivative i (\w. u(ns_pfpol_pol w)) w dot ns_pfpol_er(drop(sndcart w)) +
                (if i = 4 then u(ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w)) else &0)) /\
         partial_derivative i (\w. lift(ns_pfpol_cyl u w$2)) w =
           lift(partial_derivative i (\w. u(ns_pfpol_pol w)) w dot ns_pfpol_eth(drop(sndcart w)) -
                (if i = 4 then u(ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w)) else &0)) /\
         partial_derivative i (\w. lift(ns_pfpol_cyl u w$3)) w =
           lift(partial_derivative i (\w. u(ns_pfpol_pol w)) w$3)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_POLAR_POL_COMPOSE_DIFF) THEN
  REWRITE_TAC[ns_pfpol_cyl; VECTOR_3] THEN
  ASM_SIMP_TAC[NS_PF_POLAR_PD_DOT; NS_PF_POLAR_ER_DIFF; NS_PF_POLAR_ETH_DIFF;
               NS_PF_POLAR_ER_PD; NS_PF_POLAR_ETH_PD; PARTIAL_DERIVATIVE_COMPONENT] THEN
  ASM_CASES_TAC `i = 4` THEN
  ASM_REWRITE_TAC[DOT_RZERO; DOT_RNEG; REAL_ADD_RID; REAL_SUB_RZERO; real_sub; REAL_NEG_0]);;

(* ========================================================================= *)
(* Fragment f1: the cylindrical forms of divergence, curl, gradient, time    *)
(* derivative and transport at a point of the polar tube (r <> 0), in terms  *)
(* of the polar partial derivatives ns_pfpol_cd of the cylindrical            *)
(* components.  Generic.                                                     *)
(* ========================================================================= *)

let ns_pfpol_cd = new_definition
 `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) i k (w:real^(3,1)finite_sum) =
    drop(partial_derivative i (\w. lift(ns_pfpol_cyl u w$k)) w)`;;

let NS_PF_POLAR_CD = prove
 (`!(u:real^(3,1)finite_sum->real^3) w i.
     u differentiable (at (ns_pfpol_pol w))
     ==> ns_pfpol_cd u i 1 w =
           partial_derivative i (\w. u(ns_pfpol_pol w)) w dot ns_pfpol_er(drop(sndcart w)) +
           (if i = 4 then u(ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w)) else &0) /\
         ns_pfpol_cd u i 2 w =
           partial_derivative i (\w. u(ns_pfpol_pol w)) w dot ns_pfpol_eth(drop(sndcart w)) -
           (if i = 4 then u(ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w)) else &0) /\
         ns_pfpol_cd u i 3 w = partial_derivative i (\w. u(ns_pfpol_pol w)) w$3`,
  SIMP_TAC[ns_pfpol_cd; NS_PF_POLAR_CYL_PD; LIFT_DROP]);;

let NS_PF_POLAR_K_DIV = prove
 (`!(u:real^(3,1)finite_sum->real^3) w.
     u differentiable (at (ns_pfpol_pol w)) /\ ~(fstcart w$1 = &0)
     ==> ns_div u (ns_pfpol_pol w) =
         ns_pfpol_cd u 1 1 w + ns_pfpol_cyl u w$1 / fstcart w$1 +
         ns_pfpol_cd u 4 2 w / fstcart w$1 + ns_pfpol_cd u 2 3 w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `w:real^(3,1)finite_sum`] NS_PF_POLAR_POL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_POLAR_CD; ns_div; SUM_3; ARITH] THEN
  REWRITE_TAC[ns_pfpol_cyl; ns_pfpol_er; ns_pfpol_eth; DOT_3; VECTOR_3; ARITH;
              VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  MP_TAC(SPEC `drop(sndcart(w:real^(3,1)finite_sum))` SIN_CIRCLE) THEN
  UNDISCH_TAC `~(fstcart(w:real^(3,1)finite_sum)$1 = &0)` THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_POLAR_POLAR_TAC =
  REWRITE_TAC[ns_pfpol_cyl; ns_pfpol_er; ns_pfpol_eth; DOT_3; VECTOR_3; ARITH;
              VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  MP_TAC(SPEC `drop(sndcart(w:real^(3,1)finite_sum))` SIN_CIRCLE) THEN
  UNDISCH_TAC `~(fstcart(w:real^(3,1)finite_sum)$1 = &0)` THEN
  CONV_TAC REAL_FIELD;;

let NS_PF_POLAR_K_CURL = prove
 (`!(u:real^(3,1)finite_sum->real^3) w.
     u differentiable (at (ns_pfpol_pol w)) /\ ~(fstcart w$1 = &0)
     ==> ns_curl u (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w)) =
           ns_pfpol_cd u 4 3 w / fstcart w$1 - ns_pfpol_cd u 2 2 w /\
         ns_curl u (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w)) =
           ns_pfpol_cd u 2 1 w - ns_pfpol_cd u 1 3 w /\
         ns_curl u (ns_pfpol_pol w)$3 =
           ns_pfpol_cd u 1 2 w + ns_pfpol_cyl u w$2 / fstcart w$1 -
           ns_pfpol_cd u 4 1 w / fstcart w$1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `w:real^(3,1)finite_sum`] NS_PF_POLAR_POL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_POLAR_CD; ns_curl; ARITH] THEN NS_PF_POLAR_POLAR_TAC);;

let NS_PF_POLAR_K_GRAD = prove
 (`!(P:real^(3,1)finite_sum->real^1) w.
     P differentiable (at (ns_pfpol_pol w)) /\ ~(fstcart w$1 = &0)
     ==> ns_grad P (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w)) =
           drop(partial_derivative 4 (\w. P(ns_pfpol_pol w)) w) / fstcart w$1 /\
         ns_grad P (ns_pfpol_pol w)$3 = drop(partial_derivative 2 (\w. P(ns_pfpol_pol w)) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`P:real^(3,1)finite_sum->real^1`; `w:real^(3,1)finite_sum`] NS_PF_POLAR_POL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SIMP_TAC[ns_grad; LAMBDA_BETA; DIMINDEX_3; ARITH; DOT_3; ns_pfpol_eth; VECTOR_3] THEN
  ASM_REWRITE_TAC[DROP_ADD; DROP_SUB; DROP_CMUL] THEN
  MP_TAC(SPEC `drop(sndcart(w:real^(3,1)finite_sum))` SIN_CIRCLE) THEN
  UNDISCH_TAC `~(fstcart(w:real^(3,1)finite_sum)$1 = &0)` THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_POLAR_K_T = prove
 (`!(u:real^(3,1)finite_sum->real^3) w.
     u differentiable (at (ns_pfpol_pol w)) /\ ~(fstcart w$1 = &0)
     ==> partial_derivative 4 u (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w)) = ns_pfpol_cd u 3 1 w /\
         partial_derivative 4 u (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w)) = ns_pfpol_cd u 3 2 w /\
         partial_derivative 4 u (ns_pfpol_pol w)$3 = ns_pfpol_cd u 3 3 w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `w:real^(3,1)finite_sum`] NS_PF_POLAR_POL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_POLAR_CD; ARITH] THEN NS_PF_POLAR_POLAR_TAC);;

let NS_PF_POLAR_K_TRANS = prove
 (`!(u:real^(3,1)finite_sum->real^3) w.
     u differentiable (at (ns_pfpol_pol w)) /\ ~(fstcart w$1 = &0)
     ==> vsum(1..3) (\j. u (ns_pfpol_pol w)$j % partial_derivative j u (ns_pfpol_pol w))
           dot ns_pfpol_eth(drop(sndcart w)) =
           ns_pfpol_cyl u w$1 * ns_pfpol_cd u 1 2 w +
           ns_pfpol_cyl u w$2 / fstcart w$1 * (ns_pfpol_cd u 4 2 w + ns_pfpol_cyl u w$1) +
           ns_pfpol_cyl u w$3 * ns_pfpol_cd u 2 2 w /\
         vsum(1..3) (\j. u (ns_pfpol_pol w)$j % partial_derivative j u (ns_pfpol_pol w))$3 =
           ns_pfpol_cyl u w$1 * ns_pfpol_cd u 1 3 w +
           ns_pfpol_cyl u w$2 / fstcart w$1 * ns_pfpol_cd u 4 3 w +
           ns_pfpol_cyl u w$3 * ns_pfpol_cd u 2 3 w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `w:real^(3,1)finite_sum`] NS_PF_POLAR_POL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_POLAR_CD; VSUM_3; ARITH] THEN NS_PF_POLAR_POLAR_TAC);;

(* ------------------------------------------------------------------------- *)
(* The vector identity Laplacian = grad div - curl curl (Schwarz).           *)
(* ------------------------------------------------------------------------- *)

let NS_PF_POLAR_PD2_COMPONENT = prove
 (`!s (u:real^(3,1)finite_sum->real^N) z i j k.
     open s /\ smooth_map_on s u /\ z IN s
     ==> (\z. lift(partial_derivative i u z$j)) differentiable (at z) /\
         partial_derivative k (\z. lift(partial_derivative i u z$j)) z =
         lift(partial_derivative k (partial_derivative i u) z$j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `partial_derivative i (u:real^(3,1)finite_sum->real^N) differentiable (at z)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_POLAR_DIFF_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
    MP_TAC(ISPECL [`k:num`; `j:num`; `partial_derivative i (u:real^(3,1)finite_sum->real^N)`;
                   `z:real^(3,1)finite_sum`] PARTIAL_DERIVATIVE_COMPONENT) THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_POLAR_GRAD_DIV = prove
 (`!s (u:real^(3,1)finite_sum->real^3) z k.
     open s /\ smooth_map_on s u /\ z IN s
     ==> drop(partial_derivative k (\z. lift(ns_div u z)) z) =
         partial_derivative k (partial_derivative 1 u) z$1 +
         partial_derivative k (partial_derivative 2 u) z$2 +
         partial_derivative k (partial_derivative 3 u) z$3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. lift(ns_div (u:real^(3,1)finite_sum->real^3) z)) =
                (\z. lift(partial_derivative 1 u z$1) +
                     (lift(partial_derivative 2 u z$2) + lift(partial_derivative 3 u z$3)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_div; SUM_3; LIFT_ADD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `z:real^(3,1)finite_sum`] NS_PF_POLAR_PD2_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; DIFFERENTIABLE_ADD; DROP_ADD; LIFT_DROP]);;

let NS_PF_POLAR_PD_CURL = prove
 (`!s (u:real^(3,1)finite_sum->real^3) z j.
     open s /\ smooth_map_on s u /\ z IN s
     ==> partial_derivative j (ns_curl u) z$1 =
           partial_derivative j (partial_derivative 2 u) z$3 - partial_derivative j (partial_derivative 3 u) z$2 /\
         partial_derivative j (ns_curl u) z$2 =
           partial_derivative j (partial_derivative 3 u) z$1 - partial_derivative j (partial_derivative 1 u) z$3 /\
         partial_derivative j (ns_curl u) z$3 =
           partial_derivative j (partial_derivative 1 u) z$2 - partial_derivative j (partial_derivative 2 u) z$1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `ns_curl (u:real^(3,1)finite_sum->real^3)`]
                NS_PD_COMPONENT) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `z:real^(3,1)finite_sum`] NS_PF_POLAR_PD2_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_curl; VECTOR_3; LIFT_SUB] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_SUB; DROP_SUB; LIFT_DROP]);;

let NS_PF_POLAR_LAPLACIAN_CURL = prove
 (`!s (u:real^(3,1)finite_sum->real^3) z.
     open s /\ smooth_map_on s u /\ z IN s
     ==> ns_laplacian u z = ns_grad (\z. lift(ns_div u z)) z - ns_curl (ns_curl u) z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_SUB_COMPONENT] THEN
  SIMP_TAC[ns_laplacian; ns_grad; LAMBDA_BETA; DIMINDEX_3; ARITH; VSUM_3; VECTOR_ADD_COMPONENT] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `z:real^(3,1)finite_sum`] NS_PF_POLAR_GRAD_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ns_curl; VECTOR_3] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `z:real^(3,1)finite_sum`] NS_PF_POLAR_PD_CURL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `z:real^(3,1)finite_sum`] NS_PD_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPECL [`1`; `2`] th) THEN MP_TAC(SPECL [`1`; `3`] th) THEN
                        MP_TAC(SPECL [`2`; `3`] th)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f2: angular averages over the polar tube: smoothness and         *)
(* derivatives of averages (differentiation under the integral), slice       *)
(* integrability, averages of constants, and the vanishing average of the    *)
(* angular derivative of a 2 pi periodic function.  Generic.                 *)
(* ========================================================================= *)

let NS_PF_POLAR_BASIS_SPACE_PASTE = prove
 (`!i. 1 <= i /\ i <= 3
       ==> pastecart (basis i:real^3) (vec 0:real^1) = basis i:real^(3,1)finite_sum`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
  ASM_SIMP_TAC[NS_SIM_BASIS_SPACE]);;

let NS_PF_POLAR_SLICE_PD = prove
 (`!W (G:real^(3,1)finite_sum->real^N) (m:real^3) (s:real^1) i.
     open W /\ smooth_map_on W G /\ pastecart m s IN W /\ 1 <= i /\ i <= 3
     ==> partial_derivative i (\m. G(pastecart m s)) m = partial_derivative i G (pastecart m s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative] THEN
  MP_TAC(ISPECL [`W:real^(3,1)finite_sum->bool`; `G:real^(3,1)finite_sum->real^N`;
                 `m:real^3`; `s:real^1`] NSPA_SLICE_FRECHET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NS_PF_POLAR_BASIS_SPACE_PASTE]);;

let NS_PF_POLAR_AVG_SMOOTH = prove
 (`!W V (G:real^(3,1)finite_sum->real^N).
     open W /\ open V /\ smooth_map_on W G /\
     (!m s. m IN V /\ s IN interval[lift(&0),lift(&2 * pi)] ==> pastecart m s IN W)
     ==> smooth_map_on V (ns_pfpol_avg G) /\
         !m i. m IN V /\ 1 <= i /\ i <= 3
               ==> partial_derivative i (ns_pfpol_avg G) m = ns_pfpol_avg (partial_derivative i G) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^3->bool`; `W:real^(3,1)finite_sum->bool`; `lift(&0)`; `lift(&2 * pi)`;
                 `G:real^(3,1)finite_sum->real^N`] NS_PARAM_INTEGRAL_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_pfpol_avg (G:real^(3,1)finite_sum->real^N) =
                (\m. inv(&2 * pi) % integral (interval[lift(&0),lift(&2 * pi)]) (\s. G(pastecart m s)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pfpol_avg]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`i:num`; `inv(&2 * pi)`;
     `\m. integral (interval[lift(&0),lift(&2 * pi)]) (\s. (G:real^(3,1)finite_sum->real^N)(pastecart m s))`;
     `m:real^3`] PARTIAL_DERIVATIVE_CMUL)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[ns_pfpol_avg] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC INTEGRAL_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_POLAR_SLICE_PD THEN EXISTS_TAC `W:real^(3,1)finite_sum->bool` THEN
  ASM_SIMP_TAC[]);;

let NS_PF_POLAR_SLICE_INTEGRABLE = prove
 (`!W (G:real^(3,1)finite_sum->real^N) (m:real^3).
     G continuous_on W /\
     (!s. s IN interval[lift(&0),lift(&2 * pi)] ==> pastecart m s IN W)
     ==> (\s. G(pastecart m s)) integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  SUBGOAL_THEN `(\s. (G:real^(3,1)finite_sum->real^N)(pastecart m s)) = G o (\s. pastecart m s)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `W:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]]);;

let NS_PF_POLAR_AVG_CONST = prove
 (`!(G:real^(3,1)finite_sum->real^N) m v.
     (!s. s IN interval[lift(&0),lift(&2 * pi)] ==> G(pastecart m s) = v)
     ==> ns_pfpol_avg G m = v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_avg] THEN
  SUBGOAL_THEN `integral (interval[lift(&0),lift(&2 * pi)]) (\s. (G:real^(3,1)finite_sum->real^N)(pastecart m s)) =
                integral (interval[lift(&0),lift(&2 * pi)]) (\s. v)`
  SUBST1_TAC THENL [MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[INTEGRAL_CONST] THEN
  SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE; VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN `inv(&2 * pi) * (&2 * pi - &0) = &1` (fun th -> REWRITE_TAC[th; VECTOR_MUL_LID]) THEN
  MP_TAC PI_POS THEN CONV_TAC REAL_FIELD);;

let NS_PF_POLAR_PASTE_TIME = prove
 (`!h:real^1. pastecart (vec 0:real^3) h = drop h % basis 4:real^(3,1)finite_sum`,
  GEN_TAC THEN REWRITE_TAC[NS_PF_POLAR_PASTECART_EXPAND; VEC_COMPONENT; VECTOR_MUL_LZERO;
                           VECTOR_ADD_LID]);;

let NS_PF_POLAR_SLICE_VECTOR_DERIVATIVE = prove
 (`!W (G:real^(3,1)finite_sum->real^N) (m:real^3) x.
     open W /\ smooth_map_on W G /\ pastecart m x IN W
     ==> ((\s. G(pastecart m s)) has_vector_derivative partial_derivative 4 G (pastecart m x)) (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[has_vector_derivative] THEN
  SUBGOAL_THEN `(G:real^(3,1)finite_sum->real^N) differentiable (at (pastecart m x))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_POLAR_FD_LINEAR) THEN
  SUBGOAL_THEN
   `(\h:real^1. drop h % partial_derivative 4 (G:real^(3,1)finite_sum->real^N) (pastecart m x)) =
    frechet_derivative G (at (pastecart m x)) o (\h. pastecart (vec 0:real^3) h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; NS_PF_POLAR_PASTE_TIME] THEN
    ASM_SIMP_TAC[LINEAR_CMUL; partial_derivative];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\s. (G:real^(3,1)finite_sum->real^N)(pastecart m s)) = G o (\s. pastecart m s)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_ID];
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]]);;

let NS_PF_POLAR_AVG_PD4 = prove
 (`!W (G:real^(3,1)finite_sum->real^N) (m:real^3).
     open W /\ smooth_map_on W G /\
     (!s. s IN interval[lift(&0),lift(&2 * pi)] ==> pastecart m s IN W) /\
     G(pastecart m (lift(&0))) = G(pastecart m (lift(&2 * pi)))
     ==> ns_pfpol_avg (partial_derivative 4 G) m = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_avg] THEN
  SUBGOAL_THEN
   `((\s. partial_derivative 4 (G:real^(3,1)finite_sum->real^N) (pastecart m s)) has_integral
     ((\s. G(pastecart m s)) (lift(&2 * pi)) - (\s. G(pastecart m s)) (lift(&0))))
    (interval[lift(&0),lift(&2 * pi)])`
  MP_TAC THENL
   [MATCH_MP_TAC FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
    SIMP_TAC[LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    MATCH_MP_TAC NS_PF_POLAR_SLICE_VECTOR_DERIVATIVE THEN
    EXISTS_TAC `W:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VECTOR_SUB_REFL] THEN DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[VECTOR_MUL_RZERO]);;

let NS_PF_POLAR_CYL_DIFF = prove
 (`!(u:real^(3,1)finite_sum->real^3) w k.
     u differentiable (at (ns_pfpol_pol w)) /\ 1 <= k /\ k <= 3
     ==> (\w. lift(ns_pfpol_cyl u w$k)) differentiable (at w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_POLAR_POL_COMPOSE_DIFF) THEN
  SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_pfpol_cyl; VECTOR_3] THENL
   [MP_TAC(ISPECL [`\a b:real^3. lift(a dot b)`; `\w:real^(3,1)finite_sum. u(ns_pfpol_pol w):real^3`;
                   `\w:real^(3,1)finite_sum. ns_pfpol_er(drop(sndcart w))`; `w:real^(3,1)finite_sum`]
                  NS_PF_POLAR_DIFF_BILINEAR) THEN
    ASM_REWRITE_TAC[BILINEAR_DOT; NS_PF_POLAR_ER_DIFF];
    MP_TAC(ISPECL [`\a b:real^3. lift(a dot b)`; `\w:real^(3,1)finite_sum. u(ns_pfpol_pol w):real^3`;
                   `\w:real^(3,1)finite_sum. ns_pfpol_eth(drop(sndcart w))`; `w:real^(3,1)finite_sum`]
                  NS_PF_POLAR_DIFF_BILINEAR) THEN
    ASM_REWRITE_TAC[BILINEAR_DOT; NS_PF_POLAR_ETH_DIFF];
    MATCH_MP_TAC NS_PF_POLAR_DIFF_COMPONENT THEN ASM_REWRITE_TAC[]]);;

let NS_PF_POLAR_CD_MUL = prove
 (`!(u:real^(3,1)finite_sum->real^3) w i a b.
     u differentiable (at (ns_pfpol_pol w)) /\ 1 <= a /\ a <= 3 /\ 1 <= b /\ b <= 3
     ==> drop(partial_derivative i (\w. lift(ns_pfpol_cyl u w$a * ns_pfpol_cyl u w$b)) w) =
         ns_pfpol_cd u i a w * ns_pfpol_cyl u w$b + ns_pfpol_cyl u w$a * ns_pfpol_cd u i b w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`i:num`; `\w:real^(3,1)finite_sum. ns_pfpol_cyl u w$a`;
                 `\w:real^(3,1)finite_sum. ns_pfpol_cyl u w$b`; `w:real^(3,1)finite_sum`]
                NS_AX_PD_LIFT_MUL) THEN
  ASM_SIMP_TAC[NS_PF_POLAR_CYL_DIFF; ns_pfpol_cd] THEN DISCH_THEN(K ALL_TAC) THEN REAL_ARITH_TAC);;

let NS_PF_POLAR_OPEN_TUBE = prove
 (`!S:real^(3,1)finite_sum->bool. open S ==> open {w | ns_pfpol_pol w IN S}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_AT; NS_PF_POLAR_POL_DIFFERENTIABLE]);;

let NS_PF_POLAR_POL_COMPOSE_SMOOTH = prove
 (`!S (G:real^(3,1)finite_sum->real^N).
     open S /\ smooth_map_on S G ==> smooth_map_on {w | ns_pfpol_pol w IN S} (\w. G(ns_pfpol_pol w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. (G:real^(3,1)finite_sum->real^N)(ns_pfpol_pol w)) = G o ns_pfpol_pol` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `S:real^(3,1)finite_sum->bool` THEN
  ASM_SIMP_TAC[NS_PF_POLAR_OPEN_TUBE; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[NS_PF_POLAR_POL_SMOOTH; SUBSET_UNIV]);;

let NS_PF_POLAR_ER_SMOOTH = prove
 (`!s. open s ==> smooth_map_on s (\w:real^(3,1)finite_sum. ns_pfpol_er(drop(sndcart w)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_er] THEN MATCH_MP_TAC NS_PF_POLAR_SMOOTH_VECTOR3 THEN
  ASM_SIMP_TAC[NS_PF_POLAR_SMOOTH_COS_TH; NS_PF_POLAR_SMOOTH_SIN_TH; SMOOTH_MAP_ON_CONST; LIFT_NUM]);;

let NS_PF_POLAR_ETH_SMOOTH = prove
 (`!s. open s ==> smooth_map_on s (\w:real^(3,1)finite_sum. ns_pfpol_eth(drop(sndcart w)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_eth] THEN MATCH_MP_TAC NS_PF_POLAR_SMOOTH_VECTOR3 THEN
  ASM_SIMP_TAC[NS_PF_POLAR_SMOOTH_COS_TH; NS_PF_POLAR_SMOOTH_SIN_TH; SMOOTH_MAP_ON_CONST; LIFT_NUM;
               LIFT_NEG; SMOOTH_MAP_ON_NEG_OPEN]);;

let NS_PF_POLAR_CYL_SMOOTH = prove
 (`!S (u:real^(3,1)finite_sum->real^3) k.
     open S /\ smooth_map_on S u /\ 1 <= k /\ k <= 3
     ==> smooth_map_on {w | ns_pfpol_pol w IN S} (\w. lift(ns_pfpol_cyl u w$k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_POLAR_OPEN_TUBE) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`]
         NS_PF_POLAR_POL_COMPOSE_SMOOTH) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_pfpol_cyl; VECTOR_3] THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[NS_PF_POLAR_ER_SMOOTH];
    MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[NS_PF_POLAR_ETH_SMOOTH];
    MP_TAC(ISPECL [`{w | ns_pfpol_pol w IN S}`; `\w. (u:real^(3,1)finite_sum->real^3)(ns_pfpol_pol w)`; `3`]
           SMOOTH_MAP_ON_LIFT_COMPONENT) THEN ASM_REWRITE_TAC[]]);;

let NS_PF_POLAR_COS_SIN_2PI = prove
 (`cos(&2 * pi) = &1 /\ sin(&2 * pi) = &0`,
  REWRITE_TAC[COS_NPI; SIN_NPI] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let NS_PF_POLAR_POL_PERIODIC = prove
 (`!m:real^3. ns_pfpol_pol(pastecart m (lift(&2 * pi))) = ns_pfpol_pol(pastecart m (lift(&0))) /\
              ns_pfpol_er(drop(sndcart(pastecart m (lift(&2 * pi))))) =
              ns_pfpol_er(drop(sndcart(pastecart m (lift(&0))))) /\
              ns_pfpol_eth(drop(sndcart(pastecart m (lift(&2 * pi))))) =
              ns_pfpol_eth(drop(sndcart(pastecart m (lift(&0)))))`,
  REWRITE_TAC[ns_pfpol_pol; ns_pfpol_er; ns_pfpol_eth; SNDCART_PASTECART; FSTCART_PASTECART; LIFT_DROP;
              NS_PF_POLAR_COS_SIN_2PI; COS_0; SIN_0]);;

let NS_PF_POLAR_CYL_PERIODIC = prove
 (`!(u:real^(3,1)finite_sum->real^3) m.
     ns_pfpol_cyl u (pastecart m (lift(&0))) = ns_pfpol_cyl u (pastecart m (lift(&2 * pi)))`,
  REWRITE_TAC[ns_pfpol_cyl; NS_PF_POLAR_POL_PERIODIC]);;

(* ------------------------------------------------------------------------- *)
(* Real-valued averages ns_pfpol_ravg over a polar tube (ns_pfpol_tube S V):   *)
(* derivatives, smoothness, integrability, linearity, the angular derivative.*)
(* ------------------------------------------------------------------------- *)

let ns_pfpol_ravg = new_definition
 `ns_pfpol_ravg (f:real^(3,1)finite_sum->real) (m:real^3) = drop(ns_pfpol_avg (\w. lift(f w)) m)`;;

let ns_pfpol_tube = new_definition
 `ns_pfpol_tube (S:real^(3,1)finite_sum->bool) (V:real^3->bool) <=>
    open S /\ open V /\ (!m. m IN V ==> &0 < m$1) /\
    (!m s. m IN V /\ s IN interval[lift(&0),lift(&2 * pi)] ==> ns_pfpol_pol(pastecart m s) IN S)`;;

let NS_PF_POLAR_TUBE_W = prove
 (`!S V m s. ns_pfpol_tube S V /\ m IN V /\ s IN interval[lift(&0),lift(&2 * pi)]
             ==> pastecart m s IN {w | ns_pfpol_pol w IN S}`,
  SIMP_TAC[ns_pfpol_tube; IN_ELIM_THM]);;

let NS_PF_POLAR_RAVG_D1 = prove
 (`!S V (f:real^(3,1)finite_sum->real) m i.
     ns_pfpol_tube S V /\ smooth_map_on {w | ns_pfpol_pol w IN S} (\w. lift(f w)) /\
     m IN V /\ 1 <= i /\ i <= 3
     ==> ns_d1 i (ns_pfpol_ravg f) m =
         ns_pfpol_ravg (\w. drop(partial_derivative i (\w. lift(f w)) w)) m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}`; `V:real^3->bool`;
                 `\w:real^(3,1)finite_sum. lift(f w)`] NS_PF_POLAR_AVG_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ns_pfpol_tube; NS_PF_POLAR_OPEN_TUBE; NS_PF_POLAR_TUBE_W]; ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[ns_d1; ns_pfpol_ravg; o_DEF; LIFT_DROP; ETA_AX] THEN
  ASM_SIMP_TAC[]);;

let NS_PF_POLAR_RAVG_SMOOTH = prove
 (`!S V (f:real^(3,1)finite_sum->real).
     ns_pfpol_tube S V /\ smooth_map_on {w | ns_pfpol_pol w IN S} (\w. lift(f w))
     ==> smooth_map_on V (lift o ns_pfpol_ravg f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}`; `V:real^3->bool`;
                 `\w:real^(3,1)finite_sum. lift(f w)`] NS_PF_POLAR_AVG_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ns_pfpol_tube; NS_PF_POLAR_OPEN_TUBE; NS_PF_POLAR_TUBE_W]; ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[ns_pfpol_ravg; o_DEF; LIFT_DROP; ETA_AX] THEN ASM_REWRITE_TAC[]);;

let NS_PF_POLAR_RAVG_INTEGRABLE = prove
 (`!S V (f:real^(3,1)finite_sum->real) m.
     ns_pfpol_tube S V /\ smooth_map_on {w | ns_pfpol_pol w IN S} (\w. lift(f w)) /\ m IN V
     ==> (\s. lift(f(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}`;
                 `\w:real^(3,1)finite_sum. lift(f w)`; `m:real^3`] NS_PF_POLAR_SLICE_INTEGRABLE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN ASM_MESON_TAC[NS_PF_POLAR_TUBE_W]);;

let NS_PF_POLAR_RAVG_ADD = prove
 (`!(f:real^(3,1)finite_sum->real) g m.
     (\s. lift(f(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)] /\
     (\s. lift(g(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)]
     ==> ns_pfpol_ravg (\w. f w + g w) m = ns_pfpol_ravg f m + ns_pfpol_ravg g m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_ravg; ns_pfpol_avg; LIFT_ADD] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; VECTOR_ADD_LDISTRIB; DROP_ADD]);;

let NS_PF_POLAR_RAVG_SUB = prove
 (`!(f:real^(3,1)finite_sum->real) g m.
     (\s. lift(f(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)] /\
     (\s. lift(g(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)]
     ==> ns_pfpol_ravg (\w. f w - g w) m = ns_pfpol_ravg f m - ns_pfpol_ravg g m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_ravg; ns_pfpol_avg; LIFT_SUB] THEN
  ASM_SIMP_TAC[INTEGRAL_SUB; VECTOR_SUB_LDISTRIB; DROP_SUB]);;

let NS_PF_POLAR_RAVG_CMUL = prove
 (`!(f:real^(3,1)finite_sum->real) c m.
     (\s. lift(f(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)]
     ==> ns_pfpol_ravg (\w. c * f w) m = c * ns_pfpol_ravg f m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_ravg; ns_pfpol_avg] THEN
  SUBGOAL_THEN `(\s. lift(c * (f:real^(3,1)finite_sum->real)(pastecart m s))) =
                (\s. c % lift(f(pastecart m s)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_CMUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL] THEN REAL_ARITH_TAC);;

let NS_PF_POLAR_RAVG_EQ = prove
 (`!(f:real^(3,1)finite_sum->real) g m.
     (!s. s IN interval[lift(&0),lift(&2 * pi)] ==> f(pastecart m s) = g(pastecart m s))
     ==> ns_pfpol_ravg f m = ns_pfpol_ravg g m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_ravg; ns_pfpol_avg] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]);;

let NS_PF_POLAR_RAVG_RMUL = prove
 (`!(a:real^3->real) (f:real^(3,1)finite_sum->real) m.
     (\s. lift(f(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)]
     ==> ns_pfpol_ravg (\w. a(fstcart w) * f w) m = a m * ns_pfpol_ravg f m`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `ns_pfpol_ravg (\w. (a:real^3->real) m * f w) m` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN REWRITE_TAC[FSTCART_PASTECART];
    ASM_SIMP_TAC[NS_PF_POLAR_RAVG_CMUL]]);;

let NS_PF_POLAR_RAVG_DIVR = prove
 (`!(f:real^(3,1)finite_sum->real) m.
     (\s. lift(f(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)]
     ==> ns_pfpol_ravg (\w. f w / fstcart w$1) m = ns_pfpol_ravg f m / m$1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^3. inv(x$1)`; `f:real^(3,1)finite_sum->real`; `m:real^3`]
                NS_PF_POLAR_RAVG_RMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\w. (f:real^(3,1)finite_sum->real) w / fstcart w$1) = (\w. inv(fstcart w$1) * f w)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_POLAR_RAVG_PD4 = prove
 (`!S V (f:real^(3,1)finite_sum->real) m.
     ns_pfpol_tube S V /\ smooth_map_on {w | ns_pfpol_pol w IN S} (\w. lift(f w)) /\ m IN V /\
     f(pastecart m (lift(&0))) = f(pastecart m (lift(&2 * pi)))
     ==> ns_pfpol_ravg (\w. drop(partial_derivative 4 (\w. lift(f w)) w)) m = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_ravg; LIFT_DROP; ETA_AX] THEN
  SUBGOAL_THEN `ns_pfpol_avg (partial_derivative 4 (\w. lift((f:real^(3,1)finite_sum->real) w))) m = vec 0`
    (fun th -> REWRITE_TAC[th; DROP_VEC]) THEN
  MATCH_MP_TAC NS_PF_POLAR_AVG_PD4 THEN
  EXISTS_TAC `{w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[ns_pfpol_tube; NS_PF_POLAR_OPEN_TUBE; NS_PF_POLAR_TUBE_W]);;

(* ========================================================================= *)
(* Fragment f3: the physical angular-mean identities.  For a field u smooth *)
(* on an open set S containing the polar tube over V (ns_pfpol_tube S V),     *)
(* the angular averages of div u, curl u, grad P, d_t u, the transport and   *)
(* the Laplacian of u are expressed through the averages of the cylindrical  *)
(* components and their products (first-order polar calculus, Schwarz, and   *)
(* Laplacian = grad div - curl curl).  Main result: the theta and z          *)
(* rows of the angularly averaged Navier-Stokes residual of a                *)
(* divergence-free field, NS_PF_POLAR_MEAN_RESIDUAL.  Generic (no Section    *)
(* 6-9 objects).                                                             *)
(* ========================================================================= *)

let NS_PF_POLAR_RAVG_LIN4 = prove
 (`!(f:real^(3,1)finite_sum->real) f1 f2 f3 f4 a1 a2 a3 a4 m.
     (!s. s IN interval[lift(&0),lift(&2 * pi)]
          ==> f(pastecart m s) = a1 * f1(pastecart m s) + a2 * f2(pastecart m s) +
                                 a3 * f3(pastecart m s) + a4 * f4(pastecart m s)) /\
     (\s. lift(f1(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)] /\
     (\s. lift(f2(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)] /\
     (\s. lift(f3(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)] /\
     (\s. lift(f4(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)]
     ==> ns_pfpol_ravg f m = a1 * ns_pfpol_ravg f1 m + a2 * ns_pfpol_ravg f2 m +
                            a3 * ns_pfpol_ravg f3 m + a4 * ns_pfpol_ravg f4 m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_ravg; ns_pfpol_avg] THEN
  SUBGOAL_THEN
   `integral (interval[lift(&0),lift(&2 * pi)]) (\s. lift((f:real^(3,1)finite_sum->real)(pastecart m s))) =
    integral (interval[lift(&0),lift(&2 * pi)])
      (\s. a1 % lift(f1(pastecart m s)) + a2 % lift(f2(pastecart m s)) +
           a3 % lift(f3(pastecart m s)) + a4 % lift(f4(pastecart m s)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD];
    ALL_TAC] THEN
  NS_AX_ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRAL_CMUL; INTEGRABLE_ADD; INTEGRABLE_CMUL] THEN
  REWRITE_TAC[DROP_ADD; DROP_CMUL] THEN REAL_ARITH_TAC);;

let NS_PF_POLAR_TUBE_POINT = prove
 (`!S V (u:real^(3,1)finite_sum->real^N) m s.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V /\ s IN interval[lift(&0),lift(&2 * pi)]
     ==> u differentiable (at (ns_pfpol_pol(pastecart m s))) /\
         ~(fstcart(pastecart m s)$1 = &0) /\ fstcart(pastecart m s) = m`,
  REWRITE_TAC[ns_pfpol_tube; FSTCART_PASTECART] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `S:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ASM_MESON_TAC[REAL_LT_IMP_NZ]]);;

let NS_PF_POLAR_TUBE_SMOOTH = prove
 (`!S V (G:real^(3,1)finite_sum->real^N).
     ns_pfpol_tube S V /\ smooth_map_on S G
     ==> smooth_map_on {w | ns_pfpol_pol w IN S} (\w. G(ns_pfpol_pol w))`,
  MESON_TAC[ns_pfpol_tube; NS_PF_POLAR_POL_COMPOSE_SMOOTH]);;

let NS_PF_POLAR_TUBE_INTEGRABLE = prove
 (`!S V (G:real^(3,1)finite_sum->real^N) m.
     ns_pfpol_tube S V /\ smooth_map_on {w | ns_pfpol_pol w IN S} G /\ m IN V
     ==> (\s. G(pastecart m s)) integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_POLAR_SLICE_INTEGRABLE THEN
  EXISTS_TAC `{w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN ASM_MESON_TAC[NS_PF_POLAR_TUBE_W]);;

let NS_PF_POLAR_CYL_TUBE = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) k a b m i.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V /\ 1 <= k /\ k <= 3 /\
     1 <= a /\ a <= 3 /\ 1 <= b /\ b <= 3
     ==> smooth_map_on {w | ns_pfpol_pol w IN S} (\w. lift(ns_pfpol_cyl u w$k)) /\
         smooth_map_on {w | ns_pfpol_pol w IN S} (\w. lift(ns_pfpol_cyl u w$a * ns_pfpol_cyl u w$b)) /\
         smooth_map_on {w | ns_pfpol_pol w IN S} (\w. lift(ns_pfpol_cd u i k w)) /\
         (\s. lift(ns_pfpol_cyl u (pastecart m s)$k)) integrable_on interval[lift(&0),lift(&2 * pi)] /\
         (\s. lift(ns_pfpol_cyl u (pastecart m s)$a * ns_pfpol_cyl u (pastecart m s)$b))
            integrable_on interval[lift(&0),lift(&2 * pi)] /\
         (\s. lift(ns_pfpol_cd u i k (pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)] /\
         (\s. lift(drop(partial_derivative i (\w. lift(ns_pfpol_cyl u w$a * ns_pfpol_cyl u w$b))
                                            (pastecart m s))))
            integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfpol_tube; NS_PF_POLAR_OPEN_TUBE]; ALL_TAC] THEN
  SUBGOAL_THEN `open (S:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= 3
                    ==> smooth_map_on {w | ns_pfpol_pol w IN S} (\w. lift(ns_pfpol_cyl u w$j))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_POLAR_CYL_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w | ns_pfpol_pol w IN S}
                  (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$a * ns_pfpol_cyl u w$b))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_POLAR_SMOOTH_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(\w. lift(ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) i k w)) =
                partial_derivative i (\w. lift(ns_pfpol_cyl u w$k))` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pfpol_cd; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w | ns_pfpol_pol w IN S}
                  (\w. lift(ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) i k w))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w | ns_pfpol_pol w IN S}
                  (\w. lift(drop(partial_derivative i
                     (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$a * ns_pfpol_cyl u w$b)) w)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_DROP; ETA_AX] THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  let itac g = MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; g; `m:real^3`]
                             NS_PF_POLAR_TUBE_INTEGRABLE) THEN
               REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] in
  REPEAT CONJ_TAC THENL
   [itac `\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$k)`;
    itac `\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$a * ns_pfpol_cyl u w$b)`;
    itac `\w. lift(ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) i k w)`;
    itac `\w. lift(drop(partial_derivative i
                (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$a * ns_pfpol_cyl u w$b)) w))`]);;

let NS_PF_POLAR_CD_RAVG = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) m i k.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V /\ 1 <= k /\ k <= 3
     ==> (1 <= i /\ i <= 3
          ==> ns_pfpol_ravg (ns_pfpol_cd u i k) m =
              ns_d1 i (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$k)) m) /\
         ns_pfpol_ravg (ns_pfpol_cd u 4 k) m = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `k:num`; `k:num`; `k:num`; `m:real^3`; `i:num`] NS_PF_POLAR_CYL_TUBE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) j k =
                    (\w. drop(partial_derivative j (\w. lift(ns_pfpol_cyl u w$k)) w))`
  (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[FUN_EQ_THM; ns_pfpol_cd]; ALL_TAC] THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_POLAR_RAVG_D1 THEN
    MAP_EVERY EXISTS_TAC [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_POLAR_RAVG_PD4 THEN
    MAP_EVERY EXISTS_TAC [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`] THEN
    ASM_REWRITE_TAC[NS_PF_POLAR_CYL_PERIODIC]]);;

let NS_PF_POLAR_PROD_RAVG = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) m i a b.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V /\ 1 <= a /\ a <= 3 /\ 1 <= b /\ b <= 3
     ==> (1 <= i /\ i <= 3
          ==> ns_pfpol_ravg (\w. drop(partial_derivative i
                                  (\w. lift(ns_pfpol_cyl u w$a * ns_pfpol_cyl u w$b)) w)) m =
              ns_d1 i (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$a * ns_pfpol_cyl u w$b)) m) /\
         ns_pfpol_ravg (\w. drop(partial_derivative 4
                             (\w. lift(ns_pfpol_cyl u w$a * ns_pfpol_cyl u w$b)) w)) m = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `a:num`; `a:num`; `b:num`; `m:real^3`; `i:num`] NS_PF_POLAR_CYL_TUBE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_POLAR_RAVG_D1 THEN
    MAP_EVERY EXISTS_TAC [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_POLAR_RAVG_PD4 THEN
    MAP_EVERY EXISTS_TAC [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`] THEN
    ASM_REWRITE_TAC[NS_PF_POLAR_CYL_PERIODIC]]);;

let NS_PF_POLAR_LIN4_TAC tms =
  MP_TAC(ISPECL (tms @ [`m:real^3`]) NS_PF_POLAR_RAVG_LIN4) THEN
  BETA_TAC THEN ANTS_TAC;;

let NS_PF_POLAR_MEAN_DIV = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V
     ==> ns_pfpol_ravg (\w. ns_div u (ns_pfpol_pol w)) m =
         ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1)) m +
         ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1) m / m$1 +
         ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3)) m`,
  REPEAT STRIP_TAC THEN
  NS_PF_POLAR_LIN4_TAC
   [`\w. ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)`; `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 1 1`;
    `\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1`; `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 4 2`;
    `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 2 3`; `&1`; `inv((m:real^3)$1)`; `inv((m:real^3)$1)`; `&1`] THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                     `m:real^3`; `s:real^1`] NS_PF_POLAR_TUBE_POINT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[NS_PF_POLAR_K_DIV] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(fstcart(pastecart (m:real^3) (s:real^1))$1 = &0)` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD;
      MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                     `1`; `1`; `1`; `m:real^3`; `1`] NS_PF_POLAR_CYL_TUBE) THEN
      ASM_SIMP_TAC[ARITH];
      MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                     `1`; `1`; `1`; `m:real^3`; `1`] NS_PF_POLAR_CYL_TUBE) THEN
      ASM_SIMP_TAC[ARITH];
      MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                     `2`; `1`; `1`; `m:real^3`; `4`] NS_PF_POLAR_CYL_TUBE) THEN
      ASM_SIMP_TAC[ARITH];
      MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                     `3`; `1`; `1`; `m:real^3`; `2`] NS_PF_POLAR_CYL_TUBE) THEN
      ASM_SIMP_TAC[ARITH]];
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                   `m:real^3`] NS_PF_POLAR_CD_RAVG) THEN
    ASM_SIMP_TAC[ARITH; LE_REFL] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_PF_POLAR_CYLT_TAC i j k =
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 k; i; j; `m:real^3`; `1`] NS_PF_POLAR_CYL_TUBE) THEN
  ASM_SIMP_TAC[ARITH];;

let NS_PF_POLAR_CDT_TAC i k =
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 k; `1`; `1`; `m:real^3`; i] NS_PF_POLAR_CYL_TUBE) THEN
  ASM_SIMP_TAC[ARITH];;

let NS_PF_POLAR_POINT_TAC =
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `m:real^3`; `s:real^1`] NS_PF_POLAR_TUBE_POINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let NS_PF_POLAR_MEAN_CURL = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V
     ==> ns_pfpol_ravg (\w. ns_curl u (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))) m =
           --(ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2)) m) /\
         ns_pfpol_ravg (\w. ns_curl u (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))) m =
           ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1)) m -
           ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3)) m /\
         ns_pfpol_ravg (\w. ns_curl u (ns_pfpol_pol w)$3) m =
           ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2)) m +
           ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2) m / m$1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `m:real^3`] NS_PF_POLAR_CD_RAVG) THEN
  ASM_SIMP_TAC[ARITH; LE_REFL] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [NS_PF_POLAR_LIN4_TAC
     [`\w. ns_curl (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))`;
      `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 4 3`; `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 2 2`;
      `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 2 2`; `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 2 2`;
      `inv((m:real^3)$1)`; `--(&1)`; `&0`; `&0`] THENL
     [REPEAT CONJ_TAC THENL
       [NS_PF_POLAR_POINT_TAC THEN ASM_SIMP_TAC[NS_PF_POLAR_K_CURL] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
        NS_PF_POLAR_CDT_TAC `4` `3`; NS_PF_POLAR_CDT_TAC `2` `2`; NS_PF_POLAR_CDT_TAC `2` `2`;
        NS_PF_POLAR_CDT_TAC `2` `2`];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[ARITH; LE_REFL] THEN REAL_ARITH_TAC];
    NS_PF_POLAR_LIN4_TAC
     [`\w. ns_curl (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))`;
      `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 2 1`; `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 1 3`;
      `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 1 3`; `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 1 3`;
      `&1`; `--(&1)`; `&0`; `&0`] THENL
     [REPEAT CONJ_TAC THENL
       [NS_PF_POLAR_POINT_TAC THEN ASM_SIMP_TAC[NS_PF_POLAR_K_CURL] THEN REAL_ARITH_TAC;
        NS_PF_POLAR_CDT_TAC `2` `1`; NS_PF_POLAR_CDT_TAC `1` `3`; NS_PF_POLAR_CDT_TAC `1` `3`;
        NS_PF_POLAR_CDT_TAC `1` `3`];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[ARITH; LE_REFL] THEN REAL_ARITH_TAC];
    NS_PF_POLAR_LIN4_TAC
     [`\w. ns_curl (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)$3`;
      `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 1 2`; `\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$2`;
      `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 4 1`; `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 4 1`;
      `&1`; `inv((m:real^3)$1)`; `--inv((m:real^3)$1)`; `&0`] THENL
     [REPEAT CONJ_TAC THENL
       [NS_PF_POLAR_POINT_TAC THEN ASM_SIMP_TAC[NS_PF_POLAR_K_CURL] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
        NS_PF_POLAR_CDT_TAC `1` `2`; NS_PF_POLAR_CYLT_TAC `1` `1` `2`; NS_PF_POLAR_CDT_TAC `4` `1`;
        NS_PF_POLAR_CDT_TAC `4` `1`];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[ARITH; LE_REFL] THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]]);;

let NS_PF_POLAR_MEAN_GRAD = prove
 (`!S V (P:real^(3,1)finite_sum->real^1) m.
     ns_pfpol_tube S V /\ smooth_map_on S P /\ m IN V
     ==> ns_pfpol_ravg (\w. ns_grad P (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))) m = &0 /\
         ns_pfpol_ravg (\w. ns_grad P (ns_pfpol_pol w)$3) m =
           ns_d1 2 (ns_pfpol_ravg (\w. drop(P(ns_pfpol_pol w)))) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on {w | ns_pfpol_pol w IN S} (\w. (P:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w))`
  ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_POLAR_TUBE_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN `open {w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfpol_tube; NS_PF_POLAR_OPEN_TUBE]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. smooth_map_on {w | ns_pfpol_pol w IN S}
                  (\w. lift(drop(partial_derivative i (\w. (P:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w)) w)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ns_pfpol_ravg (\w. drop(partial_derivative 4 (\w. (P:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w)) w) /
                        fstcart w$1) m` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `P:real^(3,1)finite_sum->real^1`;
                     `m:real^3`; `s:real^1`] NS_PF_POLAR_TUBE_POINT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_POLAR_K_GRAD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\w. drop(partial_derivative 4 (\w. (P:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w)) w)`;
                   `m:real^3`] NS_PF_POLAR_RAVG_DIVR) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
        `\w. lift(drop(partial_derivative 4 (\w. (P:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w)) w))`;
        `m:real^3`] NS_PF_POLAR_TUBE_INTEGRABLE) THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                   `\w. drop((P:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w))`; `m:real^3`]
                  NS_PF_POLAR_RAVG_PD4) THEN
    ASM_REWRITE_TAC[LIFT_DROP; ETA_AX; NS_PF_POLAR_POL_PERIODIC] THEN
    DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    TRANS_TAC EQ_TRANS
     `ns_pfpol_ravg (\w. drop(partial_derivative 2 (\w. lift(drop((P:real^(3,1)finite_sum->real^1)
                                                                       (ns_pfpol_pol w)))) w)) m` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
      MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `P:real^(3,1)finite_sum->real^1`;
                     `m:real^3`; `s:real^1`] NS_PF_POLAR_TUBE_POINT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_POLAR_K_GRAD];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_POLAR_RAVG_D1 THEN
      MAP_EVERY EXISTS_TAC [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`] THEN
      ASM_REWRITE_TAC[LIFT_DROP; ETA_AX; ARITH]]]);;

let NS_PF_POLAR_MEAN_T = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V
     ==> ns_pfpol_ravg (\w. partial_derivative 4 u (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))) m =
           ns_d1 3 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2)) m /\
         ns_pfpol_ravg (\w. partial_derivative 4 u (ns_pfpol_pol w)$3) m =
           ns_d1 3 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3)) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `m:real^3`] NS_PF_POLAR_CD_RAVG) THEN
  ASM_SIMP_TAC[ARITH; LE_REFL] THEN DISCH_TAC THEN CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `ns_pfpol_ravg (ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 3 2) m`;
    TRANS_TAC EQ_TRANS `ns_pfpol_ravg (ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 3 3) m`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN NS_PF_POLAR_POINT_TAC THEN ASM_SIMP_TAC[NS_PF_POLAR_K_T];
    ASM_SIMP_TAC[ARITH; LE_REFL];
    MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN NS_PF_POLAR_POINT_TAC THEN ASM_SIMP_TAC[NS_PF_POLAR_K_T];
    ASM_SIMP_TAC[ARITH; LE_REFL]]);;

let NS_PF_POLAR_PRODT_TAC i a b =
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `1`; a; b; `m:real^3`; i] NS_PF_POLAR_CYL_TUBE) THEN
  ASM_SIMP_TAC[ARITH];;

let NS_PF_POLAR_MEAN_TRANS = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V /\ (!z. z IN S ==> ns_div u z = &0)
     ==> ns_pfpol_ravg (\w. vsum(1..3) (\j. u (ns_pfpol_pol w)$j % partial_derivative j u (ns_pfpol_pol w))
                           dot ns_pfpol_eth(drop(sndcart w))) m =
           ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$2)) m +
           &2 * ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$2) m / m$1 +
           ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3 * ns_pfpol_cyl u w$2)) m /\
         ns_pfpol_ravg (\w. vsum(1..3) (\j. u (ns_pfpol_pol w)$j % partial_derivative j u (ns_pfpol_pol w))$3) m =
           ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$3)) m +
           ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$3) m / m$1 +
           ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3 * ns_pfpol_cyl u w$3)) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s IN interval[lift(&0),lift(&2 * pi)]
        ==> ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 1 1 (pastecart m s) +
            ns_pfpol_cyl u (pastecart m s)$1 / m$1 +
            ns_pfpol_cd u 4 2 (pastecart m s) / m$1 + ns_pfpol_cd u 2 3 (pastecart m s) = &0`
  ASSUME_TAC THENL
   [NS_PF_POLAR_POINT_TAC THEN
    MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `pastecart (m:real^3) (s:real^1)`] NS_PF_POLAR_K_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[ns_pfpol_tube];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [NS_PF_POLAR_LIN4_TAC
     [`\w. vsum(1..3) (\j. (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)$j %
                          partial_derivative j u (ns_pfpol_pol w)) dot ns_pfpol_eth(drop(sndcart w))`;
      `\w. drop(partial_derivative 1 (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1 *
                                                ns_pfpol_cyl u w$2)) w)`;
      `\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1 * ns_pfpol_cyl u w$2`;
      `\w. drop(partial_derivative 4 (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$2 *
                                                ns_pfpol_cyl u w$2)) w)`;
      `\w. drop(partial_derivative 2 (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$3 *
                                                ns_pfpol_cyl u w$2)) w)`;
      `&1`; `&2 * inv((m:real^3)$1)`; `inv((m:real^3)$1)`; `&1`] THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `s:real^1`) THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                       `m:real^3`; `s:real^1`] NS_PF_POLAR_TUBE_POINT) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[NS_PF_POLAR_K_TRANS; NS_PF_POLAR_CD_MUL; ARITH] THEN
        UNDISCH_TAC `~(fstcart(pastecart (m:real^3) (s:real^1))$1 = &0)` THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC REAL_FIELD;
        NS_PF_POLAR_PRODT_TAC `1` `1` `2`; NS_PF_POLAR_PRODT_TAC `1` `1` `2`;
        NS_PF_POLAR_PRODT_TAC `4` `2` `2`; NS_PF_POLAR_PRODT_TAC `2` `3` `2`];
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                     `m:real^3`] NS_PF_POLAR_PROD_RAVG) THEN
      ASM_SIMP_TAC[ARITH; LE_REFL] THEN DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    NS_PF_POLAR_LIN4_TAC
     [`\w. vsum(1..3) (\j. (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)$j %
                          partial_derivative j u (ns_pfpol_pol w))$3`;
      `\w. drop(partial_derivative 1 (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1 *
                                                ns_pfpol_cyl u w$3)) w)`;
      `\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1 * ns_pfpol_cyl u w$3`;
      `\w. drop(partial_derivative 4 (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$2 *
                                                ns_pfpol_cyl u w$3)) w)`;
      `\w. drop(partial_derivative 2 (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$3 *
                                                ns_pfpol_cyl u w$3)) w)`;
      `&1`; `inv((m:real^3)$1)`; `inv((m:real^3)$1)`; `&1`] THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `s:real^1`) THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                       `m:real^3`; `s:real^1`] NS_PF_POLAR_TUBE_POINT) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[NS_PF_POLAR_K_TRANS; NS_PF_POLAR_CD_MUL; ARITH] THEN
        UNDISCH_TAC `~(fstcart(pastecart (m:real^3) (s:real^1))$1 = &0)` THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC REAL_FIELD;
        NS_PF_POLAR_PRODT_TAC `1` `1` `3`; NS_PF_POLAR_PRODT_TAC `1` `1` `3`;
        NS_PF_POLAR_PRODT_TAC `4` `2` `3`; NS_PF_POLAR_PRODT_TAC `2` `3` `3`];
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                     `m:real^3`] NS_PF_POLAR_PROD_RAVG) THEN
      ASM_SIMP_TAC[ARITH; LE_REFL] THEN DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]]);;

let NS_PF_POLAR_D1_LOCAL = prove
 (`!(F1:real^3->real) G V m i.
     open V /\ m IN V /\ (!y. y IN V ==> F1 y = G y) ==> ns_d1 i F1 m = ns_d1 i G m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_d1] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `V:real^3->bool` THEN
  ASM_SIMP_TAC[o_THM]);;

let NS_PF_POLAR_D1_ADD = prove
 (`!(F1:real^3->real) G m i.
     (lift o F1) differentiable (at m) /\ (lift o G) differentiable (at m)
     ==> ns_d1 i (\y. F1 y + G y) m = ns_d1 i F1 m + ns_d1 i G m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_d1; o_DEF; LIFT_ADD] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; DROP_ADD]);;

let NS_PF_POLAR_D1_SUB = prove
 (`!(F1:real^3->real) G m i.
     (lift o F1) differentiable (at m) /\ (lift o G) differentiable (at m)
     ==> ns_d1 i (\y. F1 y - G y) m = ns_d1 i F1 m - ns_d1 i G m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_d1; o_DEF; LIFT_SUB] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_SUB; DROP_SUB]);;

let NS_PF_POLAR_D1_NEG = prove
 (`!(F1:real^3->real) m i.
     (lift o F1) differentiable (at m) ==> ns_d1 i (\y. --(F1 y)) m = --(ns_d1 i F1 m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_d1; o_DEF; LIFT_NEG] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_NEG; DROP_NEG]);;

let NS_PF_POLAR_INV1_DIFF = prove
 (`!(m:real^3). ~(m$1 = &0) ==> (\y:real^3. lift(inv(y$1))) differentiable (at m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y:real^3. lift(inv(y$1))) = (lift o inv o drop) o (\y:real^3. lift(y$1))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
  SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_LIFT_COMPONENT] THEN
  REWRITE_TAC[differentiable] THEN EXISTS_TAC `\x:real^1. --inv((m:real^3)$1 pow 2) % x` THEN
  MP_TAC(SPEC `(m:real^3)$1` HAS_REAL_DERIVATIVE_INV_BASIC) THEN
  ASM_REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT]);;

let NS_PF_POLAR_INV1_PD = prove
 (`!(m:real^3) i. ~(m$1 = &0)
     ==> drop(partial_derivative i (\y:real^3. lift(inv(y$1))) m) =
         if i = 1 then --(inv(m$1 pow 2)) else &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!d. ((\s. inv((m:real^3)$1 + s * (basis i:real^3)$1)) has_real_derivative d) (atreal (&0))
                    ==> drop(partial_derivative i (\y:real^3. lift(inv(y$1))) m) = d`
  MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\y:real^3. lift(inv(y$1))`; `m:real^3`; `i:num`; `d:real`] NS_SIM_PD_LINE) THEN
    ASM_SIMP_TAC[NS_PF_POLAR_INV1_DIFF] THEN REWRITE_TAC[LIFT_DROP; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THENL
   [SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH; REAL_MUL_RID] THEN
    MP_TAC(DISCH_ALL(INST [`&0`,`x:real`]
      (REAL_DIFF_CONV `((\s. inv((m:real^3)$1 + s)) has_real_derivative f') (atreal x)`))) THEN
    ASM_REWRITE_TAC[REAL_ADD_RID] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~((m:real^3)$1 = &0)` THEN CONV_TAC REAL_FIELD;
    SUBGOAL_THEN `(basis i:real^3)$1 = &0` (fun th -> REWRITE_TAC[th]) THENL
     [SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN ASM_MESON_TAC[];
      REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; HAS_REAL_DERIVATIVE_CONST]]]);;

let NS_PF_POLAR_D1_DIVR = prove
 (`!(F1:real^3->real) m i.
     (lift o F1) differentiable (at m) /\ ~(m$1 = &0)
     ==> ns_d1 i (\y. F1 y / y$1) m =
         ns_d1 i F1 m / m$1 - (if i = 1 then F1 m / m$1 pow 2 else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_d1; o_DEF; real_div] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN
  MP_TAC(ISPECL [`i:num`; `F1:real^3->real`; `\y:real^3. inv(y$1)`; `m:real^3`] NS_AX_PD_LIFT_MUL) THEN
  ASM_SIMP_TAC[NS_PF_POLAR_INV1_DIFF; NS_PF_POLAR_INV1_PD] THEN DISCH_THEN(K ALL_TAC) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  UNDISCH_TAC `~((m:real^3)$1 = &0)` THEN CONV_TAC REAL_FIELD);;

let NS_PF_POLAR_D1_FUN = prove
 (`!(F1:real^3->real) i. lift o ns_d1 i F1 = partial_derivative i (lift o F1)`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; ns_d1; LIFT_DROP]);;

let NS_PF_POLAR_D1_SMOOTH = prove
 (`!V (F1:real^3->real) i.
     open V /\ smooth_map_on V (lift o F1) ==> smooth_map_on V (lift o ns_d1 i F1)`,
  SIMP_TAC[NS_PF_POLAR_D1_FUN; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

let NS_PF_POLAR_D1_SYM = prove
 (`!V (F1:real^3->real) m i j.
     open V /\ smooth_map_on V (lift o F1) /\ m IN V /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> ns_d1 i (ns_d1 j F1) m = ns_d1 j (ns_d1 i F1) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_d1] THEN REWRITE_TAC[NS_PF_POLAR_D1_FUN] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_SYM THEN EXISTS_TAC `V:real^3->bool` THEN
  ASM_REWRITE_TAC[DIMINDEX_3] THEN ASM_MESON_TAC[smooth_map_on]);;

let NS_PF_POLAR_D1_DIFF = prove
 (`!V (F1:real^3->real) m.
     open V /\ smooth_map_on V (lift o F1) /\ m IN V ==> (lift o F1) differentiable (at m)`,
  MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]);;

let NS_PF_POLAR_DIV_SMOOTH = prove
 (`!s (u:real^(3,1)finite_sum->real^3).
     open s /\ smooth_map_on s u ==> smooth_map_on s (\z. lift(ns_div u z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_div; SUM_3; LIFT_ADD] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_SPACE_COMPONENT_SMOOTH]);;

let NS_PF_POLAR_LSM_ADD = prove
 (`!V (A:real^3->real) B.
     open V /\ smooth_map_on V (lift o A) /\ smooth_map_on V (lift o B)
     ==> smooth_map_on V (lift o (\y. A y + B y)) /\ smooth_map_on V (lift o (\y. A y - B y)) /\
         smooth_map_on V (lift o (\y. --(A y)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[o_DEF; LIFT_ADD; LIFT_SUB; LIFT_NEG] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ADD_OPEN; SMOOTH_MAP_ON_SUB_OPEN; SMOOTH_MAP_ON_NEG_OPEN]);;

let NS_PF_POLAR_LSM_DIVR = prove
 (`!V (A:real^3->real).
     open V /\ smooth_map_on V (lift o A) /\ (!y. y IN V ==> &0 < y$1)
     ==> smooth_map_on V (lift o (\y. A y / y$1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[o_DEF; real_div] THEN
  MATCH_MP_TAC NS_PF_POLAR_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^3->bool`; `\y:real^3. lift(y$1)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; LIFT_DROP; REAL_LT_IMP_NZ]);;

let NS_PF_POLAR_CDT_OM_TAC i k =
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                 `om:real^(3,1)finite_sum->real^3`;
                 k; `1`; `1`; `m:real^3`; i] NS_PF_POLAR_CYL_TUBE) THEN
  ASM_SIMP_TAC[ARITH];;

let NS_PF_POLAR_DIT_TAC i =
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                  subst [i,`i:num`]
                    `\w. lift(drop(partial_derivative i
                       (\w. lift(ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w))) w))`;
                  `m:real^3`] NS_PF_POLAR_TUBE_INTEGRABLE) THEN ASM_REWRITE_TAC[];;

let NS_PF_POLAR_MEAN_LAPL_PRE = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V
     ==> ns_pfpol_ravg (\w. ns_laplacian u (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))) m =
           --(ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$1)) m) +
           ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$3)) m /\
         ns_pfpol_ravg (\w. ns_laplacian u (ns_pfpol_pol w)$3) m =
           ns_d1 2 (ns_pfpol_ravg (\w. ns_div u (ns_pfpol_pol w))) m -
           ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$2)) m -
           ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$2) m / m$1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `om = ns_curl (u:real^(3,1)finite_sum->real^3)` THEN
  SUBGOAL_THEN `open (S:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  SUBGOAL_THEN `open {w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_POLAR_OPEN_TUBE]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (om:real^(3,1)finite_sum->real^3)` ASSUME_TAC THENL
   [EXPAND_TAC "om" THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (\z. lift(ns_div (u:real^(3,1)finite_sum->real^3) z))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_POLAR_DIV_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w | ns_pfpol_pol w IN S}
                  (\w. lift(ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                   `\z. lift(ns_div (u:real^(3,1)finite_sum->real^3) z)`] NS_PF_POLAR_TUBE_SMOOTH) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. smooth_map_on {w | ns_pfpol_pol w IN S}
                  (\w. lift(drop(partial_derivative i
                     (\w. lift(ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w))) w)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN interval[lift(&0),lift(&2 * pi)]
        ==> ns_laplacian u (ns_pfpol_pol (pastecart m s)) =
            ns_grad (\z. lift(ns_div (u:real^(3,1)finite_sum->real^3) z)) (ns_pfpol_pol (pastecart m s)) -
            ns_curl om (ns_pfpol_pol (pastecart m s)) /\
            (\z. lift(ns_div u z)) differentiable (at (ns_pfpol_pol (pastecart m s))) /\
            om differentiable (at (ns_pfpol_pol (pastecart m s))) /\
            ~(fstcart(pastecart m s)$1 = &0) /\ fstcart(pastecart m s) = m`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `om:real^(3,1)finite_sum->real^3`;
                   `m:real^3`; `s:real^1`] NS_PF_POLAR_TUBE_POINT) THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                   `\z. lift(ns_div (u:real^(3,1)finite_sum->real^3) z)`;
                   `m:real^3`; `s:real^1`] NS_PF_POLAR_TUBE_POINT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "om" THEN MATCH_MP_TAC NS_PF_POLAR_LAPLACIAN_CURL THEN
    EXISTS_TAC `S:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns_pfpol_tube]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `om:real^(3,1)finite_sum->real^3`;
                 `m:real^3`] NS_PF_POLAR_CD_RAVG) THEN
  ASM_SIMP_TAC[ARITH; LE_REFL] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [NS_PF_POLAR_LIN4_TAC
     [`\w. ns_laplacian (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))`;
      `\w. drop(partial_derivative 4 (\w. lift(ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w))) w)`;
      `ns_pfpol_cd (om:real^(3,1)finite_sum->real^3) 2 1`; `ns_pfpol_cd (om:real^(3,1)finite_sum->real^3) 1 3`;
      `ns_pfpol_cd (om:real^(3,1)finite_sum->real^3) 1 3`;
      `inv((m:real^3)$1)`; `--(&1)`; `&1`; `&0`] THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `s:real^1`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[DOT_LSUB] THEN
        MP_TAC(ISPECL [`\z. lift(ns_div (u:real^(3,1)finite_sum->real^3) z)`; `pastecart (m:real^3) (s:real^1)`]
               NS_PF_POLAR_K_GRAD) THEN
        MP_TAC(ISPECL [`om:real^(3,1)finite_sum->real^3`; `pastecart (m:real^3) (s:real^1)`]
               NS_PF_POLAR_K_CURL) THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
        NS_PF_POLAR_DIT_TAC `4`; NS_PF_POLAR_CDT_OM_TAC `2` `1`; NS_PF_POLAR_CDT_OM_TAC `1` `3`;
        NS_PF_POLAR_CDT_OM_TAC `1` `3`];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[ARITH; LE_REFL] THEN
      MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                     `\w. ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)`; `m:real^3`]
                    NS_PF_POLAR_RAVG_PD4) THEN
      ASM_REWRITE_TAC[NS_PF_POLAR_POL_PERIODIC] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC];
    NS_PF_POLAR_LIN4_TAC
     [`\w. ns_laplacian (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)$3`;
      `\w. drop(partial_derivative 2 (\w. lift(ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w))) w)`;
      `ns_pfpol_cd (om:real^(3,1)finite_sum->real^3) 1 2`;
      `\w. ns_pfpol_cyl (om:real^(3,1)finite_sum->real^3) w$2`;
      `ns_pfpol_cd (om:real^(3,1)finite_sum->real^3) 4 1`;
      `&1`; `--(&1)`; `--inv((m:real^3)$1)`; `inv((m:real^3)$1)`] THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `s:real^1`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[VECTOR_SUB_COMPONENT] THEN
        MP_TAC(ISPECL [`\z. lift(ns_div (u:real^(3,1)finite_sum->real^3) z)`; `pastecart (m:real^3) (s:real^1)`]
               NS_PF_POLAR_K_GRAD) THEN
        MP_TAC(ISPECL [`om:real^(3,1)finite_sum->real^3`; `pastecart (m:real^3) (s:real^1)`]
               NS_PF_POLAR_K_CURL) THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
        NS_PF_POLAR_DIT_TAC `2`; NS_PF_POLAR_CDT_OM_TAC `1` `2`;
        MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                       `om:real^(3,1)finite_sum->real^3`;
                       `2`; `1`; `1`; `m:real^3`; `1`] NS_PF_POLAR_CYL_TUBE) THEN ASM_SIMP_TAC[ARITH];
        NS_PF_POLAR_CDT_OM_TAC `4` `1`];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[ARITH; LE_REFL] THEN
      MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                     `\w. ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)`; `m:real^3`; `2`]
                    NS_PF_POLAR_RAVG_D1) THEN
      ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]]);;

let NS_PF_POLAR_CYL_COMPONENTS = prove
 (`!(u:real^(3,1)finite_sum->real^3) w.
     ns_pfpol_cyl u w$1 = u(ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w)) /\
     ns_pfpol_cyl u w$2 = u(ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w)) /\
     ns_pfpol_cyl u w$3 = u(ns_pfpol_pol w)$3`,
  REWRITE_TAC[ns_pfpol_cyl; VECTOR_3]);;

let NS_PF_POLAR_MEAN_LAPL = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V
     ==> ns_pfpol_ravg (\w. ns_laplacian u (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))) m =
           ns_d1 1 (ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2))) m +
           ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2)) m / m$1 +
           ns_d1 2 (ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2))) m -
           ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2) m / m$1 pow 2 /\
         ns_pfpol_ravg (\w. ns_laplacian u (ns_pfpol_pol w)$3) m =
           ns_d1 1 (ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3))) m +
           ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3)) m / m$1 +
           ns_d1 2 (ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3))) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `m:real^3`] NS_PF_POLAR_MEAN_LAPL_PRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN `open (S:real^(3,1)finite_sum->bool) /\ open (V:real^3->bool) /\ &0 < (m:real^3)$1 /\
                (!y:real^3. y IN V ==> &0 < y$1)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (lift o ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1)) /\
                smooth_map_on V (lift o ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$2)) /\
                smooth_map_on V (lift o ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$3))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_POLAR_RAVG_SMOOTH THEN
    EXISTS_TAC `S:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[NS_PF_POLAR_CYL_SMOOTH; ARITH];
    ALL_TAC] THEN
  ABBREV_TAC `M1 = ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1)` THEN
  ABBREV_TAC `M2 = ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$2)` THEN
  ABBREV_TAC `M3 = ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$3)` THEN
  SUBGOAL_THEN `!(F1:real^3->real) i. smooth_map_on V (lift o F1) ==> smooth_map_on V (lift o ns_d1 i F1)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_POLAR_D1_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN `!F1:real^3->real. smooth_map_on V (lift o F1) ==> (lift o F1) differentiable (at m)`
  ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_POLAR_D1_DIFF]; ALL_TAC] THEN
  (* identities on V from the first-order mean identities *)
  SUBGOAL_THEN
   `!y. y IN V
        ==> ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$1) y = --(ns_d1 2 M2 y) /\
            ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$2) y = ns_d1 2 M1 y - ns_d1 1 M3 y /\
            ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$3) y = ns_d1 1 M2 y + M2 y / y$1 /\
            ns_pfpol_ravg (\w. ns_div u (ns_pfpol_pol w)) y = ns_d1 1 M1 y + M1 y / y$1 + ns_d1 2 M3 y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                   `y:real^3`] NS_PF_POLAR_MEAN_CURL) THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                   `y:real^3`] NS_PF_POLAR_MEAN_DIV) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[NS_PF_POLAR_CYL_COMPONENTS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$1)) m = --(ns_d1 2 (ns_d1 2 M2) m) /\
    ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$3)) m =
      ns_d1 1 (ns_d1 1 M2) m + ns_d1 1 M2 m / m$1 - M2 m / m$1 pow 2 /\
    ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$2)) m = ns_d1 1 (ns_d1 2 M1) m - ns_d1 1 (ns_d1 1 M3) m /\
    ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$2) m = ns_d1 2 M1 m - ns_d1 1 M3 m /\
    ns_d1 2 (ns_pfpol_ravg (\w. ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w))) m =
      ns_d1 2 (ns_d1 1 M1) m + ns_d1 2 M1 m / m$1 + ns_d1 2 (ns_d1 2 M3) m`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `ns_d1 2 (\y. --(ns_d1 2 (M2:real^3->real) y)) m` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_POLAR_D1_LOCAL THEN EXISTS_TAC `V:real^3->bool` THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC NS_PF_POLAR_D1_NEG THEN ASM_SIMP_TAC[]];
      TRANS_TAC EQ_TRANS `ns_d1 1 (\y. ns_d1 1 (M2:real^3->real) y + M2 y / y$1) m` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_POLAR_D1_LOCAL THEN EXISTS_TAC `V:real^3->bool` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      W(fun (asl,w) -> MP_TAC(ISPECL [`ns_d1 1 (M2:real^3->real)`; `\y:real^3. (M2:real^3->real) y / y$1`;
                                       `m:real^3`; `1`] NS_PF_POLAR_D1_ADD)) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC NS_PF_POLAR_LSM_DIVR THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`M2:real^3->real`; `m:real^3`; `1`] NS_PF_POLAR_D1_DIVR) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC;
      TRANS_TAC EQ_TRANS `ns_d1 1 (\y. ns_d1 2 (M1:real^3->real) y - ns_d1 1 (M3:real^3->real) y) m` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_POLAR_D1_LOCAL THEN EXISTS_TAC `V:real^3->bool` THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC NS_PF_POLAR_D1_SUB THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[];
      TRANS_TAC EQ_TRANS `ns_d1 2 (\y. ns_d1 1 (M1:real^3->real) y + M1 y / y$1 + ns_d1 2 (M3:real^3->real) y) m` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_POLAR_D1_LOCAL THEN EXISTS_TAC `V:real^3->bool` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      W(fun (asl,w) -> MP_TAC(ISPECL [`ns_d1 1 (M1:real^3->real)`;
                                       `\y:real^3. (M1:real^3->real) y / y$1 + ns_d1 2 (M3:real^3->real) y`;
                                       `m:real^3`; `2`] NS_PF_POLAR_D1_ADD)) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        MP_TAC(ISPECL [`V:real^3->bool`; `\y:real^3. (M1:real^3->real) y / y$1`; `ns_d1 2 (M3:real^3->real)`]
                      NS_PF_POLAR_LSM_ADD) THEN
        ASM_SIMP_TAC[NS_PF_POLAR_LSM_DIVR] THEN REWRITE_TAC[ETA_AX] THEN SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      W(fun (asl,w) -> MP_TAC(ISPECL [`\y:real^3. (M1:real^3->real) y / y$1`; `ns_d1 2 (M3:real^3->real)`;
                                       `m:real^3`; `2`] NS_PF_POLAR_D1_ADD)) THEN
      REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC NS_PF_POLAR_LSM_DIVR THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`M1:real^3->real`; `m:real^3`; `2`] NS_PF_POLAR_D1_DIVR) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ; ARITH] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`V:real^3->bool`; `M1:real^3->real`; `m:real^3`; `2`; `1`] NS_PF_POLAR_D1_SYM) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_POLAR_TUBE_DOT_INTEGRABLE = prove
 (`!S V (G:real^(3,1)finite_sum->real^3) m.
     ns_pfpol_tube S V /\ smooth_map_on S G /\ m IN V
     ==> (\s. lift(G(ns_pfpol_pol(pastecart m s)) dot ns_pfpol_eth(drop(sndcart(pastecart m s)))))
           integrable_on interval[lift(&0),lift(&2 * pi)] /\
         (\s. lift(G(ns_pfpol_pol(pastecart m s))$3)) integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfpol_tube; NS_PF_POLAR_OPEN_TUBE]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w | ns_pfpol_pol w IN S} (\w. (G:real^(3,1)finite_sum->real^3)(ns_pfpol_pol w))`
  ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_POLAR_TUBE_SMOOTH]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                   `\w. lift((G:real^(3,1)finite_sum->real^3)(ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w)))`;
                   `m:real^3`] NS_PF_POLAR_TUBE_INTEGRABLE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[NS_PF_POLAR_ETH_SMOOTH];
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                   `\w. lift((G:real^(3,1)finite_sum->real^3)(ns_pfpol_pol w)$3)`;
                   `m:real^3`] NS_PF_POLAR_TUBE_INTEGRABLE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`{w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}`;
                   `\w. (G:real^(3,1)finite_sum->real^3)(ns_pfpol_pol w)`; `3`] SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_POLAR_RESIDUAL_FIELDS_SMOOTH = prove
 (`!s (u:real^(3,1)finite_sum->real^3) (P:real^(3,1)finite_sum->real^1).
     open s /\ smooth_map_on s u /\ smooth_map_on s P
     ==> smooth_map_on s (partial_derivative 4 u) /\
         smooth_map_on s (\z. vsum(1..3) (\j. u z$j % partial_derivative j u z)) /\
         smooth_map_on s (ns_laplacian u) /\
         smooth_map_on s (ns_grad P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `\z. lift((u:real^(3,1)finite_sum->real^3) z$j)`;
                   `partial_derivative j (u:real^(3,1)finite_sum->real^3)`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; SMOOTH_MAP_ON_LIFT_COMPONENT; LIFT_DROP];
    SUBGOAL_THEN `ns_laplacian (u:real^(3,1)finite_sum->real^3) =
                  (\z. vsum(1..3) (\j. partial_derivative j (partial_derivative j u) z))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_laplacian]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    SUBGOAL_THEN `ns_grad (P:real^(3,1)finite_sum->real^1) =
                  (\z. (lambda k. drop((\k. partial_derivative k P) k z)):real^3)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_grad]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LAMBDA THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]]);;

let NS_PF_POLAR_MEAN_RESIDUAL = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) (P:real^(3,1)finite_sum->real^1) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ smooth_map_on S P /\ m IN V /\
     (!z. z IN S ==> ns_div u z = &0)
     ==> ns_pfpol_ravg (\w. ns_residual (&1) u P (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))) m =
           ns_d1 3 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2)) m +
           ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$2)) m +
           &2 * ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$2) m / m$1 +
           ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3 * ns_pfpol_cyl u w$2)) m -
           (ns_d1 1 (ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2))) m +
            ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2)) m / m$1 +
            ns_d1 2 (ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2))) m -
            ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2) m / m$1 pow 2) /\
         ns_pfpol_ravg (\w. ns_residual (&1) u P (ns_pfpol_pol w)$3) m =
           ns_d1 3 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3)) m +
           ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$3)) m +
           ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$3) m / m$1 +
           ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3 * ns_pfpol_cyl u w$3)) m -
           (ns_d1 1 (ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3))) m +
            ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3)) m / m$1 +
            ns_d1 2 (ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3))) m) +
           ns_d1 2 (ns_pfpol_ravg (\w. drop(P(ns_pfpol_pol w)))) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (S:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `P:real^(3,1)finite_sum->real^1`] NS_PF_POLAR_RESIDUAL_FIELDS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `m:real^3`] NS_PF_POLAR_MEAN_T) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `m:real^3`] NS_PF_POLAR_MEAN_TRANS) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `m:real^3`] NS_PF_POLAR_MEAN_LAPL) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `P:real^(3,1)finite_sum->real^1`;
                 `m:real^3`] NS_PF_POLAR_MEAN_GRAD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  let dit g = MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; g; `m:real^3`]
                            NS_PF_POLAR_TUBE_DOT_INTEGRABLE) THEN ASM_SIMP_TAC[] in
  CONJ_TAC THENL
   [NS_PF_POLAR_LIN4_TAC
     [`\w. ns_residual (&1) (u:real^(3,1)finite_sum->real^3) (P:real^(3,1)finite_sum->real^1) (ns_pfpol_pol w) dot
           ns_pfpol_eth(drop(sndcart w))`;
      `\w. partial_derivative 4 (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))`;
      `\w. vsum(1..3) (\j. (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)$j % partial_derivative j u (ns_pfpol_pol w))
           dot ns_pfpol_eth(drop(sndcart w))`;
      `\w. ns_laplacian (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))`;
      `\w. ns_grad (P:real^(3,1)finite_sum->real^1) (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))`;
      `&1`; `&1`; `--(&1)`; `&1`] THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ns_residual; DOT_LADD; DOT_LSUB; DOT_LMUL] THEN REAL_ARITH_TAC;
        dit `partial_derivative 4 (u:real^(3,1)finite_sum->real^3)`;
        dit `\z. vsum(1..3) (\j. (u:real^(3,1)finite_sum->real^3) z$j % partial_derivative j u z)`;
        dit `ns_laplacian (u:real^(3,1)finite_sum->real^3)`;
        dit `ns_grad (P:real^(3,1)finite_sum->real^1)`];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    NS_PF_POLAR_LIN4_TAC
     [`\w. ns_residual (&1) (u:real^(3,1)finite_sum->real^3) (P:real^(3,1)finite_sum->real^1) (ns_pfpol_pol w)$3`;
      `\w. partial_derivative 4 (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)$3`;
      `\w. vsum(1..3) (\j. (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)$j % partial_derivative j u (ns_pfpol_pol w))$3`;
      `\w. ns_laplacian (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)$3`;
      `\w. ns_grad (P:real^(3,1)finite_sum->real^1) (ns_pfpol_pol w)$3`;
      `&1`; `&1`; `--(&1)`; `&1`] THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ns_residual; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
        REAL_ARITH_TAC;
        dit `partial_derivative 4 (u:real^(3,1)finite_sum->real^3)`;
        dit `\z. vsum(1..3) (\j. (u:real^(3,1)finite_sum->real^3) z$j % partial_derivative j u z)`;
        dit `ns_laplacian (u:real^(3,1)finite_sum->real^3)`;
        dit `ns_grad (P:real^(3,1)finite_sum->real^1)`];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]]);;


(* ========================================================================= *)
(* Fragment f4: lifted fields shifted in the torus variable (y |-> y + a):   *)
(* invariance of the graph partials, curl and residual; the bridge to the    *)
(* physical field z |-> V z (Y(z) + a) on an open set; partial derivatives   *)
(* of the meridional map ns_mer; divergence-free azimuthal fields            *)
(* Phi(mer z) e_theta.  Generic.                                             *)
(* ========================================================================= *)

let NS_PF_POLAR_HAS_DERIVATIVE_SHIFT_EQ = prove
 (`!(f:real^N->real^M) f' a y.
     ((\z. f(z + a)) has_derivative f') (at y) <=> (f has_derivative f') (at (y + a))`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`\z:real^N. (f:real^N->real^M)(z + a)`; `f':real^N->real^M`; `--a:real^N`;
                   `y + a:real^N`] HAS_DERIVATIVE_TRANSLATION) THEN
    REWRITE_TAC[VECTOR_ARITH `(y + a) + --a:real^N = y`; VECTOR_ARITH `(z + --a) + a:real^N = z`;
                ETA_AX] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSLATION THEN ASM_REWRITE_TAC[]]);;

let NS_PF_POLAR_FD_SHIFT = prove
 (`!(f:real^N->real^M) a y.
     frechet_derivative (\z. f(z + a)) (at y) = frechet_derivative f (at (y + a))`,
  REWRITE_TAC[frechet_derivative; NS_PF_POLAR_HAS_DERIVATIVE_SHIFT_EQ]);;

let NS_PF_POLAR_GPARTIAL_SHIFT = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) i a.
     ns_gpartial h i (\z y. U z (y + a)) = (\z y. ns_gpartial h i U z (y + a))`,
  REWRITE_TAC[FUN_EQ_THM; ns_gpartial] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[NS_PF_POLAR_FD_SHIFT] THEN
  SUBGOAL_THEN `(\y'. (U:real^(3,1)finite_sum->real^2->real^N) x y') = U x` (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ETA_AX]);;

let NS_PF_POLAR_GPARTIAL2_SHIFT = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) j a.
     ns_gpartial h j (\z y. ns_gpartial h j U z (y + a)) =
     (\z y. ns_gpartial h j (ns_gpartial h j U) z (y + a))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`h:real`; `ns_gpartial h j (U:real^(3,1)finite_sum->real^2->real^N)`; `j:num`; `a:real^2`]
                NS_PF_POLAR_GPARTIAL_SHIFT) THEN
  REWRITE_TAC[ETA_AX]);;

let NS_PF_POLAR_GRESIDUAL_SHIFT = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1) a z y.
     ns_gresidual h (\z y. U z (y + a)) (\z y. P z (y + a)) z y = ns_gresidual h U P z (y + a)`,
  REWRITE_TAC[ns_gresidual; NS_PF_POLAR_GPARTIAL_SHIFT; NS_PF_POLAR_GPARTIAL2_SHIFT]);;

let NS_PF_POLAR_SHIFT_SMOOTH = prove
 (`!O (V:real^(3,1)finite_sum->real^2->real^N) a.
     open O /\ smooth_map_on O (\w. V (fstcart w) (sndcart w))
     ==> open {w:real^((3,1)finite_sum,2)finite_sum | pastecart (fstcart w) (sndcart w + a) IN O} /\
         smooth_map_on {w | pastecart (fstcart w) (sndcart w + a) IN O}
                       (\w. V (fstcart w) (sndcart w + a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w:real^((3,1)finite_sum,2)finite_sum.
                  pastecart (fstcart w) (sndcart w + a) = w + pastecart (vec 0) a`
  ASSUME_TAC THENL
   [GEN_TAC THEN GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM PASTECART_FST_SND] THEN
    REWRITE_TAC[PASTECART_ADD; VECTOR_ADD_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `open {w:real^((3,1)finite_sum,2)finite_sum | w + pastecart (vec 0) a IN O}` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ADD THEN REWRITE_TAC[CONTINUOUS_AT_ID; CONTINUOUS_CONST];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. V (fstcart w) (sndcart w + a):real^N) =
                (\w. V (fstcart w) (sndcart w)) o (\w. w + pastecart (vec 0) a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `x:real^((3,1)finite_sum,2)finite_sum`) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `O:real^((3,1)finite_sum,2)finite_sum->bool` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^((3,1)finite_sum,2)finite_sum)` THEN
  REWRITE_TAC[SUBSET_UNIV; SMOOTH_MAP_ON_ID]);;

let NS_PF_POLAR_SHIFT_BRIDGE = prove
 (`!h O (V:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1) a z.
     open O /\ smooth_map_on O (\w. V (fstcart w) (sndcart w)) /\
     smooth_map_on O (\w. P (fstcart w) (sndcart w)) /\
     &0 < ns_rr2 z /\ pastecart z (ns_yph h (ns_mer z) + a) IN O
     ==> ns_residual (&1) (ns_phys h (\z y. V z (y + a))) (ns_phys h (\z y. P z (y + a))) z =
         ns_gresidual h V P z (ns_yph h (ns_mer z) + a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`O:real^((3,1)finite_sum,2)finite_sum->bool`; `V:real^(3,1)finite_sum->real^2->real^3`;
                 `a:real^2`] NS_PF_POLAR_SHIFT_SMOOTH) THEN
  MP_TAC(ISPECL [`O:real^((3,1)finite_sum,2)finite_sum->bool`; `P:real^(3,1)finite_sum->real^2->real^1`;
                 `a:real^2`] NS_PF_POLAR_SHIFT_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `\z y. (V:real^(3,1)finite_sum->real^2->real^3) z (y + a)`;
                 `\z y. (P:real^(3,1)finite_sum->real^2->real^1) z (y + a)`;
                 `{w:real^((3,1)finite_sum,2)finite_sum | pastecart (fstcart w) (sndcart w + a) IN O}`;
                 `z:real^(3,1)finite_sum`] NS_PF_GRAPH_BRIDGE_RESIDUAL_ON) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ns_phys; NS_PF_POLAR_GRESIDUAL_SHIFT]);;

let NS_PF_POLAR_GCURL_SHIFT = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) a.
     ns_gcurl h (\z y. U z (y + a)) = (\z y. ns_gcurl h U z (y + a))`,
  REWRITE_TAC[FUN_EQ_THM; ns_gcurl; NS_PF_POLAR_GPARTIAL_SHIFT]);;

let NS_PF_POLAR_SHIFT_CURL = prove
 (`!h O (U:real^(3,1)finite_sum->real^2->real^3) a z.
     open O /\ smooth_map_on O (\w. U (fstcart w) (sndcart w)) /\
     &0 < ns_rr2 z /\ pastecart z (ns_yph h (ns_mer z) + a) IN O
     ==> ns_curl (ns_phys h (\z y. U z (y + a))) z = ns_gcurl h U z (ns_yph h (ns_mer z) + a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`O:real^((3,1)finite_sum,2)finite_sum->bool`; `U:real^(3,1)finite_sum->real^2->real^3`;
                 `a:real^2`] NS_PF_POLAR_SHIFT_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `\z y. (U:real^(3,1)finite_sum->real^2->real^3) z (y + a)`;
                 `z:real^(3,1)finite_sum`] NS_PF_GRAPH_BRIDGE_CURL_AT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | pastecart (fstcart w) (sndcart w + a) IN O}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ns_phys; NS_PF_POLAR_GCURL_SHIFT]]);;

let NS_PF_POLAR_MER_SMOOTH = prove
 (`smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} ns_mer`,
  SUBGOAL_THEN `ns_mer = (\z:real^(3,1)finite_sum.
                  vector[sqrt(ns_rr2 z); fstcart z$3; drop(sndcart z)]:real^3)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_mer]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_POLAR_SMOOTH_VECTOR3 THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_GRAPH_SQRT_SMOOTH; LIFT_DROP; ETA_AX] THEN
  SIMP_TAC[NS_PF_POLAR_SMOOTH_FST_COMP; NS_FL_OPEN_RR2_POS] THEN
  MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN REWRITE_TAC[NS_FL_OPEN_RR2_POS; LINEAR_SNDCART]);;

let NS_PF_POLAR_SQRT_LINE_DERIV = prove
 (`!a b. &0 < a pow 2 + b
         ==> ((\s. sqrt((a + s) pow 2 + b)) has_real_derivative a / sqrt(a pow 2 + b)) (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(DISCH_ALL(INST [`&0`,`x:real`]
    (REAL_DIFF_CONV `((\s. sqrt((a + s) pow 2 + b)) has_real_derivative f') (atreal x)`))) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
  SUBGOAL_THEN `&0 < sqrt(a pow 2 + b)` MP_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_POLAR_SQRT_RR2_PD = prove
 (`!(z:real^(3,1)finite_sum) i.
     &0 < ns_rr2 z /\ (i = 1 \/ i = 2)
     ==> partial_derivative i (\z. lift(sqrt(ns_rr2 z))) z = lift(fstcart z$i / sqrt(ns_rr2 z))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x}` THEN
    ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_GRAPH_SQRT_SMOOTH; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN REWRITE_TAC[NS_SIM_LINE_FORMS] THENL
   [UNDISCH_TAC `&0 < ns_rr2 (z:real^(3,1)finite_sum)` THEN REWRITE_TAC[ns_rr2] THEN
    DISCH_TAC THEN MATCH_MP_TAC NS_PF_POLAR_SQRT_LINE_DERIV THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(!s. fstcart(z:real^(3,1)finite_sum)$1 pow 2 + (fstcart z$2 + s) pow 2 =
                       (fstcart z$2 + s) pow 2 + fstcart z$1 pow 2) /\
                  ns_rr2 z = fstcart z$2 pow 2 + fstcart z$1 pow 2`
      (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
     [REWRITE_TAC[ns_rr2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_POLAR_SQRT_LINE_DERIV THEN ASM_MESON_TAC[]]);;

let NS_PF_POLAR_MER_DIFF = prove
 (`!z:real^(3,1)finite_sum. &0 < ns_rr2 z ==> ns_mer differentiable (at z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
  ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_POLAR_MER_SMOOTH; IN_ELIM_THM]);;

let NS_PF_POLAR_MER_PD12 = prove
 (`!(z:real^(3,1)finite_sum) i.
     &0 < ns_rr2 z /\ (i = 1 \/ i = 2)
     ==> partial_derivative i ns_mer z = (fstcart z$i / sqrt(ns_rr2 z)) % basis 1`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_POLAR_MER_DIFF) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3] THEN
  SUBGOAL_THEN `!k. partial_derivative i ns_mer (z:real^(3,1)finite_sum)$k =
                    drop(partial_derivative i (\z. lift(ns_mer z$k)) z)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT; LIFT_DROP]; ALL_TAC] THEN
  REWRITE_TAC[ns_mer; VECTOR_3; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
  ASM_SIMP_TAC[NS_PF_POLAR_SQRT_RR2_PD; LIFT_DROP; REAL_MUL_RID; REAL_MUL_RZERO] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; NS_AX_LINEAR_LIFT_FSTCART; LIFT_DROP; ETA_AX; LINEAR_SNDCART] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  SIMP_TAC[NS_SIM_BASIS_SPACE; ARITH; BASIS_COMPONENT; DIMINDEX_3; LIFT_DROP; DROP_VEC]);;

let NS_PF_POLAR_AZI_LINEAR = prove
 (`linear (\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3)`,
  REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* Copied from ns_p55_asm.ml (NS_P55_AZI_DIV), renamed. *)
let NS_PF_POLAR_AZI_DIV = prove
 (`!z:real^(3,1)finite_sum.
     ns_div (\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3) z = &0`,
  GEN_TAC THEN REWRITE_TAC[ns_div] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; NS_PF_POLAR_AZI_LINEAR] THEN
  REWRITE_TAC[SUM_3] THEN SIMP_TAC[NS_SIM_BASIS_SPACE; ARITH] THEN
  SIMP_TAC[VECTOR_3; BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

let NS_PF_POLAR_OPEN_MER_PRE = prove
 (`!U3:real^3->bool. open U3 ==> open {z:real^(3,1)finite_sum | &0 < ns_rr2 z /\ ns_mer z IN U3}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{z:real^(3,1)finite_sum | &0 < ns_rr2 z /\ ns_mer z IN U3} =
                {z | z IN {z | &0 < ns_rr2 z} /\ ns_mer z IN U3}` SUBST1_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[NS_PF_POLAR_MER_SMOOTH]);;

let NS_PF_POLAR_AZI_FIELD_DIV = prove
 (`!(Phi:real^3->real^1) U3 z.
     open U3 /\ smooth_map_on U3 Phi /\ (!m. m IN U3 ==> &0 < m$1) /\
     &0 < ns_rr2 z /\ ns_mer z IN U3
     ==> ns_div (\z. drop(Phi(ns_mer z)) % ns_eth(fstcart z)) z = &0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S3 = {z:real^(3,1)finite_sum | &0 < ns_rr2 z /\ ns_mer z IN U3}` THEN
  SUBGOAL_THEN `open (S3:real^(3,1)finite_sum->bool) /\ (z:real^(3,1)finite_sum) IN S3`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S3" THEN ASM_SIMP_TAC[NS_PF_POLAR_OPEN_MER_PRE; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on U3 (lift o (\m:real^3. drop((Phi:real^3->real^1) m) / m$1))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_POLAR_LSM_DIVR THEN ASM_REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. drop((Phi:real^3->real^1)(ns_mer z)) % ns_eth(fstcart z)) =
    (\z. drop(((lift o (\m:real^3. drop(Phi m) / m$1)) o ns_mer) z) %
         vector[--(fstcart z$2); fstcart z$1; &0]:real^3)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP; ns_eth; ns_mer; VECTOR_3; ns_rr2; VECTOR_MUL_ASSOC] THEN
    REWRITE_TAC[real_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S3 ((lift o (\m:real^3. drop((Phi:real^3->real^1) m) / m$1)) o ns_mer)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `U3:real^3->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "S3" THEN SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
      REWRITE_TAC[NS_PF_POLAR_MER_SMOOTH] THEN EXPAND_TAC "S3" THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S3:real^(3,1)finite_sum->bool`;
                 `(lift o (\m:real^3. drop((Phi:real^3->real^1) m) / m$1)) o ns_mer`;
                 `\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3`;
                 `z:real^(3,1)finite_sum`] NS_DIV_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_POLAR_SMOOTH_LINEAR; NS_PF_POLAR_AZI_LINEAR]; ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_PF_POLAR_AZI_DIV; REAL_MUL_RZERO; REAL_ADD_LID] THEN
  MATCH_MP_TAC NS_GRAD_DOT_AZIMUTHAL THEN
  EXISTS_TAC `drop(partial_derivative 1 (lift o (\m:real^3. drop((Phi:real^3->real^1) m) / m$1))
                                     (ns_mer z)) / sqrt(ns_rr2 z)` THEN
  REWRITE_TAC[VECTOR_3] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(lift o (\m:real^3. drop((Phi:real^3->real^1) m) / m$1)) differentiable (at (ns_mer z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `U3:real^3->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_POLAR_FD_LINEAR) THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; NS_PF_POLAR_MER_DIFF; NS_PF_POLAR_MER_PD12; LINEAR_CMUL] THEN
  REWRITE_TAC[GSYM partial_derivative; DROP_CMUL] THEN
  SUBGOAL_THEN `&0 < sqrt(ns_rr2 (z:real^(3,1)finite_sum))` MP_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;


(* ========================================================================= *)
(* Fragment f5: band-n chart readings along a graph.  For a shift a, the     *)
(* graph map ns_pfpol_gr x = (x, Jg^clev(Y(unchart x) + a)) carries a chart   *)
(* point to the lifted point read by the physical field z |-> V z (Y z + a). *)
(* Chart readings ns_ccyl, means ns_cmean and products at graph points are   *)
(* physical cylindrical quantities (NS_PF_POLAR_CCYL_GR, _CMEAN_GR,         *)
(* _COVAR_GR); the chart operators cop_r, eps d_Z, -eps d_T are the          *)
(* derivatives along the graph (NS_PF_POLAR_GR_CHAIN: checks the factors     *)
(* Mfac = Lg^clev Q^(d_r/2) and cfac = Tg^clev Q^(1+h) of (6.6)).            *)
(* ========================================================================= *)

let ns_pfpol_gr = new_definition
 `ns_pfpol_gr h n (a:real^2) (x:real^3) =
    pastecart x (ns_Jpow (ns_clev h n) (ns_yph h (ns_unchart h n x) + a)):real^(3,2)finite_sum`;;

let NS_PF_POLAR_JIPOW_JPOW = prove
 (`!c (y:real^2). ns_Jipow c (ns_Jpow c y) = y`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `c:num` NS_PF_CLASSES_JPOW_LINEAR) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x y:real^2. ns_Jpow c x = ns_Jpow c y ==> x = y` MATCH_MP_TAC THENL
   [MP_TAC(ISPEC `ns_Jpow c` LINEAR_SURJECTIVE_IMP_INJECTIVE) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[NS_PF_CLASSES_JPOW_JIPOW]; SIMP_TAC[]];
    REWRITE_TAC[NS_PF_CLASSES_JPOW_JIPOW]]);;

let NS_PF_POLAR_GR = prove
 (`!h n (a:real^2) x.
     fstcart(ns_pfpol_gr h n a x) = x /\
     ns_Jipow (ns_clev h n) (sndcart(ns_pfpol_gr h n a x)) = ns_yph h (ns_unchart h n x) + a`,
  REWRITE_TAC[ns_pfpol_gr; FSTCART_PASTECART; SNDCART_PASTECART; NS_PF_POLAR_JIPOW_JPOW]);;

let NS_PF_POLAR_GR_POINT = prove
 (`!h n (p:real^(3,2)finite_sum).
     ns_pfpol_gr h n (ns_Jipow (ns_clev h n) (sndcart p) - ns_yph h (ns_unchart h n (fstcart p)))
                (fstcart p) = p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfpol_gr; VECTOR_ARITH `a + (b - a):real^2 = b`] THEN
  REWRITE_TAC[NS_PF_CLASSES_JPOW_JIPOW; PASTECART_FST_SND]);;

let NS_PF_POLAR_POL_RR2 = prove
 (`!w:real^(3,1)finite_sum. ns_rr2(ns_pfpol_pol w) = fstcart w$1 pow 2`,
  GEN_TAC THEN REWRITE_TAC[ns_rr2; NS_PF_POLAR_POL_COMPONENTS] THEN
  MP_TAC(SPEC `drop(sndcart(w:real^(3,1)finite_sum))` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

let NS_PF_POLAR_MER_POL = prove
 (`!m:real^3 s. &0 < m$1 ==> ns_mer(ns_pfpol_pol(pastecart m s)) = m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_mer; NS_PF_POLAR_POL_RR2; FSTCART_PASTECART] THEN
  ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; NS_PF_POLAR_POL_COMPONENTS; FSTCART_PASTECART]);;

let NS_PF_POLAR_CPOINT_POL = prove
 (`!h n (p:real^(3,2)finite_sum) th.
     ns_cpoint h n p th = ns_pfpol_pol(pastecart (ns_unchart h n (fstcart p)) (lift th))`,
  REWRITE_TAC[ns_cpoint; ns_pfpol_pol; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]);;

let NS_PF_POLAR_ER_POL = prove
 (`!m:real^3 th. &0 < m$1
       ==> ns_er(fstcart(ns_pfpol_pol(pastecart m (lift th)))) = ns_pfpol_er th /\
           ns_eth(fstcart(ns_pfpol_pol(pastecart m (lift th)))) = ns_pfpol_eth th`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `fstcart(ns_pfpol_pol(pastecart (m:real^3) (lift th)))$1 pow 2 +
                fstcart(ns_pfpol_pol(pastecart m (lift th)))$2 pow 2 = m$1 pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `pastecart (m:real^3) (lift th)` NS_PF_POLAR_POL_RR2) THEN
    REWRITE_TAC[ns_rr2; FSTCART_PASTECART];
    ALL_TAC] THEN
  REWRITE_TAC[ns_er; ns_eth] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[ns_pfpol_er; ns_pfpol_eth; NS_PF_POLAR_POL_COMPONENTS; FSTCART_PASTECART; SNDCART_PASTECART;
              LIFT_DROP; VECTOR_3] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT] THEN
  UNDISCH_TAC `&0 < (m:real^3)$1` THEN CONV_TAC REAL_FIELD);;

let NS_PF_POLAR_CCYL_GR = prove
 (`!h n b (V:real^(3,1)finite_sum->real^2->real^3) (a:real^2) x th.
     &0 < (ns_unchart h n x)$1
     ==> ns_ccyl h n b V (ns_pfpol_gr h n a x) th =
         ns_bQ n rpow b % ns_pfpol_cyl (ns_phys h (\z y. V z (y + a))) (pastecart (ns_unchart h n x) (lift th))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_ccyl; LET_DEF; LET_END_DEF; NS_PF_POLAR_CPOINT_POL; NS_PF_POLAR_GR] THEN
  ASM_SIMP_TAC[NS_PF_POLAR_ER_POL] THEN
  REWRITE_TAC[ns_pfpol_cyl; ns_phys; SNDCART_PASTECART; LIFT_DROP] THEN
  ASM_SIMP_TAC[NS_PF_POLAR_MER_POL]);;

let NS_PF_POLAR_CYL_VEC_SMOOTH = prove
 (`!S (u:real^(3,1)finite_sum->real^3).
     open S /\ smooth_map_on S u ==> smooth_map_on {w | ns_pfpol_pol w IN S} (ns_pfpol_cyl u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) =
                (\w. vector[ns_pfpol_cyl u w$1; ns_pfpol_cyl u w$2; ns_pfpol_cyl u w$3]:real^3)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pfpol_cyl; VECTOR_3]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_POLAR_SMOOTH_VECTOR3 THEN
  ASM_SIMP_TAC[NS_PF_POLAR_OPEN_TUBE; NS_PF_POLAR_CYL_SMOOTH; ARITH]);;

let NS_PF_POLAR_AVG_COMPONENT = prove
 (`!(G:real^(3,1)finite_sum->real^N) m k.
     (\s. G(pastecart m s)) integrable_on interval[lift(&0),lift(&2 * pi)]
     ==> ns_pfpol_avg G m$k = ns_pfpol_ravg (\w. G w$k) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_ravg; ns_pfpol_avg; VECTOR_MUL_COMPONENT; DROP_CMUL] THEN
  ASM_SIMP_TAC[INTEGRAL_COMPONENT]);;

let NS_PF_POLAR_THMEAN_RAVG = prove
 (`!(phi:real^(3,2)finite_sum->real->real) p (m:real^3).
     ns_thmean (\q th. lift(phi q th)) p = lift(ns_pfpol_ravg (\w. phi p (drop(sndcart w))) m)`,
  REWRITE_TAC[ns_thmean; ns_pfpol_ravg; ns_pfpol_avg; SNDCART_PASTECART; LIFT_DROP; ETA_AX]);;

let NS_PF_POLAR_CMEAN_GR = prove
 (`!h n b (V:real^(3,1)finite_sum->real^2->real^3) (a:real^2) x.
     &0 < (ns_unchart h n x)$1 /\
     (\s. ns_pfpol_cyl (ns_phys h (\z y. V z (y + a))) (pastecart (ns_unchart h n x) s))
       integrable_on interval[lift(&0),lift(&2 * pi)]
     ==> ns_cmean h n b V (ns_pfpol_gr h n a x) =
         ns_bQ n rpow b % ns_pfpol_avg (ns_pfpol_cyl (ns_phys h (\z y. V z (y + a)))) (ns_unchart h n x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cmean; ns_thmean; ns_pfpol_avg] THEN
  ASM_SIMP_TAC[NS_PF_POLAR_CCYL_GR; LIFT_DROP] THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL; VECTOR_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

let NS_PF_POLAR_SLICE_INTEGRABLE_S = prove
 (`!S (G:real^(3,1)finite_sum->real^N) (m:real^3).
     open S /\ smooth_map_on {w | ns_pfpol_pol w IN S} G /\
     (!s. s IN interval[lift(&0),lift(&2 * pi)] ==> ns_pfpol_pol(pastecart m s) IN S)
     ==> (\s. G(pastecart m s)) integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_POLAR_SLICE_INTEGRABLE THEN
  EXISTS_TAC `{w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; IN_ELIM_THM]);;

let NS_PF_POLAR_RAVG_ONE = prove
 (`!m. ns_pfpol_ravg (\w:real^(3,1)finite_sum. &1) m = &1`,
  GEN_TAC THEN REWRITE_TAC[ns_pfpol_ravg] THEN
  MP_TAC(ISPECL [`\w:real^(3,1)finite_sum. lift(&1)`; `m:real^3`; `lift(&1)`] NS_PF_POLAR_AVG_CONST) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_DROP]);;

let NS_PF_POLAR_COVAR_GR = prove
 (`!h n b (V:real^(3,1)finite_sum->real^2->real^3) (a:real^2) x i j S.
     &0 < (ns_unchart h n x)$1 /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\
     open S /\ smooth_map_on S (ns_phys h (\z y. V z (y + a))) /\
     (!s. s IN interval[lift(&0),lift(&2 * pi)] ==> ns_pfpol_pol(pastecart (ns_unchart h n x) s) IN S)
     ==> ns_thmean (\q th. lift((ns_ccyl h n b V q th - ns_cmean h n b V q)$i *
                                (ns_ccyl h n b V q th - ns_cmean h n b V q)$j)) (ns_pfpol_gr h n a x) =
         lift((ns_bQ n rpow b) pow 2 *
              (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_phys h (\z y. V z (y + a))) w$i *
                                 ns_pfpol_cyl (ns_phys h (\z y. V z (y + a))) w$j) (ns_unchart h n x) -
               ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_phys h (\z y. V z (y + a))) w$i) (ns_unchart h n x) *
               ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_phys h (\z y. V z (y + a))) w$j) (ns_unchart h n x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `u = ns_phys h (\z y. (V:real^(3,1)finite_sum->real^2->real^3) z (y + a))` THEN
  ABBREV_TAC `m = ns_unchart h n x` THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                    ==> (\s. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) (pastecart m s)$k))
                          integrable_on interval[lift(&0),lift(&2 * pi)]` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$k)`;
                   `m:real^3`] NS_PF_POLAR_SLICE_INTEGRABLE_S) THEN
    ASM_SIMP_TAC[NS_PF_POLAR_CYL_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\s. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) (pastecart m s)$i *
                          ns_pfpol_cyl u (pastecart m s)$j))
                integrable_on interval[lift(&0),lift(&2 * pi)]` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`;
                   `\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$i * ns_pfpol_cyl u w$j)`;
                   `m:real^3`] NS_PF_POLAR_SLICE_INTEGRABLE_S) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC NS_PF_POLAR_SMOOTH_MUL THEN ASM_SIMP_TAC[NS_PF_POLAR_OPEN_TUBE; NS_PF_POLAR_CYL_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\s. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) (pastecart m s))
                integrable_on interval[lift(&0),lift(&2 * pi)]` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3)`;
                   `m:real^3`] NS_PF_POLAR_SLICE_INTEGRABLE_S) THEN
    ASM_SIMP_TAC[NS_PF_POLAR_CYL_VEC_SMOOTH];
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_POLAR_THMEAN_RAVG] THEN AP_TERM_TAC THEN
  ABBREV_TAC `Mi = ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$i) m` THEN
  ABBREV_TAC `Mj = ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$j) m` THEN
  ABBREV_TAC `qb = ns_bQ n rpow b` THEN
  NS_PF_POLAR_LIN4_TAC
   [`\w:real^(3,1)finite_sum. (ns_ccyl h n b (V:real^(3,1)finite_sum->real^2->real^3) (ns_pfpol_gr h n a x) (drop(sndcart w)) -
          ns_cmean h n b V (ns_pfpol_gr h n a x))$i *
         (ns_ccyl h n b V (ns_pfpol_gr h n a x) (drop(sndcart w)) - ns_cmean h n b V (ns_pfpol_gr h n a x))$j`;
    `\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$i * ns_pfpol_cyl u w$j`;
    `\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$j`;
    `\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$i`;
    `\w:real^(3,1)finite_sum. &1`;
    `(qb:real) pow 2`; `--((qb:real) pow 2 * Mi)`; `--((qb:real) pow 2 * Mj)`; `(qb:real) pow 2 * Mi * Mj`] THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:real`; `n:num`; `b:real`; `V:real^(3,1)finite_sum->real^2->real^3`; `a:real^2`;
                     `x:real^3`] NS_PF_POLAR_CMEAN_GR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[NS_PF_POLAR_CCYL_GR; SNDCART_PASTECART; LIFT_DROP] THEN
      ASM_SIMP_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; NS_PF_POLAR_AVG_COMPONENT] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]; ASM_SIMP_TAC[];
      REWRITE_TAC[INTEGRABLE_CONST]];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[NS_PF_POLAR_RAVG_ONE] THEN REAL_ARITH_TAC]);;

let NS_PF_POLAR_PD_PASTECART = prove
 (`!(f:real^M->real^N) (g:real^M->real^P) x i.
     f differentiable (at x) /\ g differentiable (at x)
     ==> partial_derivative i (\x. pastecart (f x) (g x)) x =
         pastecart (partial_derivative i f x) (partial_derivative i g x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FRECHET_DERIVATIVE_WORKS] THEN STRIP_TAC THEN
  REWRITE_TAC[partial_derivative] THEN
  SUBGOAL_THEN `frechet_derivative (\x. pastecart ((f:real^M->real^N) x) ((g:real^M->real^P) x)) (at x) =
                (\h. pastecart (frechet_derivative f (at x) h) (frechet_derivative g (at x) h))`
  (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
  MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN ASM_REWRITE_TAC[ETA_AX]);;

let NS_PF_POLAR_UNCHART_RPOW_PD = prove
 (`!h n (x:real^3) d i.
     &0 < x$1 /\ 1 <= i /\ i <= 3
     ==> (\x. lift(ns_unchart h n x$1 rpow d)) differentiable (at x) /\
         partial_derivative i (\x. lift(ns_unchart h n x$1 rpow d)) x =
         lift(if i = 1 then sqrt(ns_bQ n) * d * (sqrt(ns_bQ n) * x$1) rpow (d - &1) else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(ns_bQ n)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN REWRITE_TAC[ns_bQ; REAL_LT_INV_EQ] THEN
    MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^3. lift(ns_unchart h n x$1 rpow d)) = (\x. lift((sqrt(ns_bQ n) * x$1) rpow d))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_unchart; VECTOR_3]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^3. lift((sqrt(ns_bQ n) * x$1) rpow d)) differentiable (at x)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{y:real^3 | &0 < y$1}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`{y:real^3 | &0 < y$1}`; `\y:real^3. lift(sqrt(ns_bQ n) * y$1)`; `d:real`]
                  SMOOTH_MAP_ON_LIFT_RPOW) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[REAL_LT_MUL] THEN
    REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    REWRITE_TAC[REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN
    REWRITE_TAC[REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
  SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; LE_REFL; ARITH] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[REAL_MUL_RID] THEN
    MP_TAC(DISCH_ALL(INST [`&0`,`x':real`; `sqrt(ns_bQ n)`,`c:real`; `(x:real^3)$1`,`a:real`]
      (REAL_DIFF_CONV `((\s. (c * (a + s)) rpow d) has_real_derivative f') (atreal x')`))) THEN
    ASM_SIMP_TAC[REAL_ADD_RID; REAL_LT_MUL] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `~(1 = i)` (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; HAS_REAL_DERIVATIVE_CONST]]);;

(* Copied from ns_pf_labels.ml (NS_PF_LABELS_EIGEN, _JG_CMUL, _JPOW_EIGEN), adapted. *)
let NS_PF_POLAR_EIGEN = prove
 (`ns_Jg ns_vr = ns_Lg % ns_vr /\ ns_Jg ns_vt = ns_Tg % ns_vt`,
  SUBGOAL_THEN `sqrt(&2) pow 2 = &2` MP_TAC THENL [SIMP_TAC[SQRT_POW_2; REAL_POS]; ALL_TAC] THEN
  REWRITE_TAC[ns_Jg; ns_vr; ns_vt; ns_Lg; ns_Tg; ns_bg; CART_EQ; DIMINDEX_2; FORALL_2;
              VECTOR_2; VECTOR_MUL_COMPONENT] THEN
  CONV_TAC REAL_RING);;

let NS_PF_POLAR_JG_CMUL = prove
 (`!a (x:real^2). ns_Jg (a % x) = a % ns_Jg x`,
  REWRITE_TAC[ns_Jg; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_POLAR_JPOW_EIGEN = prove
 (`!d. ns_Jpow d ns_vr = ns_Lg pow d % ns_vr /\ ns_Jpow d ns_vt = ns_Tg pow d % ns_vt`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow; real_pow; VECTOR_MUL_LID] THEN
  REWRITE_TAC[NS_PF_POLAR_JG_CMUL; NS_PF_POLAR_EIGEN; VECTOR_MUL_ASSOC] THEN
  REWRITE_TAC[REAL_MUL_SYM]);;

let NS_PF_POLAR_BQ_POS = prove
 (`!n. &0 < ns_bQ n`,
  GEN_TAC THEN REWRITE_TAC[ns_bQ; REAL_LT_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC);;

let NS_PF_POLAR_DIFF_DROPV = prove
 (`!(f:real^M->real^1) (v:real^N) x. f differentiable (at x) ==> (\x. drop(f x) % v) differentiable (at x)`,
  REWRITE_TAC[differentiable] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\h. drop((f':real^M->real^1) h) % (v:real^N)` THEN
  MATCH_MP_TAC HAS_DERIVATIVE_VMUL_DROP THEN ASM_REWRITE_TAC[]);;

let NS_PF_POLAR_DIFF_PASTECART = prove
 (`!(f:real^M->real^N) (g:real^M->real^P) x.
     f differentiable (at x) /\ g differentiable (at x)
     ==> (\x. pastecart (f x) (g x)) differentiable (at x)`,
  REWRITE_TAC[differentiable] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\h. pastecart ((f':real^M->real^N) h) ((f'':real^M->real^P) h)` THEN
  MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN ASM_REWRITE_TAC[]);;

let NS_PF_POLAR_UNCHART3_PD = prove
 (`!h n (x:real^3) i.
     (\x:real^3. lift(ns_unchart h n x$3)) differentiable (at x) /\
     partial_derivative i (\x:real^3. lift(ns_unchart h n x$3)) x =
     lift(if i = 3 then --(ns_bQ n) else &0)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\x:real^3. lift(ns_unchart h n x$3)) = (\x. lift(&1) + --(ns_bQ n) % lift(x$3))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_unchart; VECTOR_3; GSYM LIFT_CMUL; GSYM LIFT_ADD] THEN
    GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^3. lift(x$3)) differentiable (at x) /\
                (\x:real^3. lift(&1)) differentiable (at x)` STRIP_ASSUME_TAC THENL
   [SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_LIFT_COMPONENT; DIFFERENTIABLE_CONST]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_ADD THEN ASM_SIMP_TAC[DIFFERENTIABLE_CMUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; DIFFERENTIABLE_CMUL; PARTIAL_DERIVATIVE_CMUL;
               PARTIAL_DERIVATIVE_CONST; PARTIAL_DERIVATIVE_LINEAR; LINEAR_LIFT_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH; LE_REFL] THEN
  REWRITE_TAC[VECTOR_ADD_LID; GSYM LIFT_CMUL] THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `i = 3` THEN ASM_REWRITE_TAC[] THENL
   [REAL_ARITH_TAC;
    SUBGOAL_THEN `~(3 = i)` (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; REAL_ARITH_TAC]]);;

let NS_PF_POLAR_GR_PD = prove
 (`!h n (a:real^2) (x:real^3).
     &0 < x$1
     ==> ns_pfpol_gr h n a differentiable (at x) /\
         partial_derivative 1 (ns_pfpol_gr h n a) x =
           pastecart (basis 1)
             ((sqrt(ns_bQ n) * ns_dr h * (sqrt(ns_bQ n) * x$1) rpow (ns_dr h - &1) *
               ns_Lg pow (ns_clev h n)) % ns_vr) /\
         partial_derivative 2 (ns_pfpol_gr h n a) x = pastecart (basis 2) (vec 0) /\
         partial_derivative 3 (ns_pfpol_gr h n a) x =
           pastecart (basis 3) ((--(ns_bQ n) * ns_Tg pow (ns_clev h n)) % ns_vt)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `c = ns_clev h n` THEN
  ABBREV_TAC `F1 = \x:real^3. drop(lift(ns_unchart h n x$1 rpow ns_dr h)) % (ns_Lg pow c % ns_vr) +
                               drop(lift(ns_unchart h n x$3)) % (ns_Tg pow c % ns_vt)` THEN
  SUBGOAL_THEN `ns_pfpol_gr h n (a:real^2) = (\x:real^3. pastecart x ((F1:real^3->real^2) x + ns_Jpow c a))`
  SUBST1_TAC THENL
   [EXPAND_TAC "F1" THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[FUN_EQ_THM; ns_pfpol_gr; ns_yph; LIFT_DROP] THEN GEN_TAC THEN
    MP_TAC(SPEC `ns_clev h n` NS_PF_CLASSES_JPOW_LINEAR) THEN
    SIMP_TAC[LINEAR_ADD; LINEAR_CMUL; NS_PF_POLAR_JPOW_EIGEN; VECTOR_ADD_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `x:real^3`; `ns_dr h`] NS_PF_POLAR_UNCHART_RPOW_PD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\x:real^3. lift(ns_unchart h n x$1 rpow ns_dr h)) differentiable (at x)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN REWRITE_TAC[LE_REFL; ARITH] THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `x:real^3`] NS_PF_POLAR_UNCHART3_PD) THEN
  REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(F1:real^3->real^2) differentiable (at x)` ASSUME_TAC THENL
   [EXPAND_TAC "F1" THEN
    MATCH_MP_TAC DIFFERENTIABLE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_POLAR_DIFF_DROPV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 3
                    ==> partial_derivative i (F1:real^3->real^2) x =
                        drop(lift(if i = 1 then sqrt(ns_bQ n) * ns_dr h * (sqrt(ns_bQ n) * x$1) rpow (ns_dr h - &1)
                                  else &0)) % (ns_Lg pow c % ns_vr) +
                        drop(lift(if i = 3 then --(ns_bQ n) else &0)) % (ns_Tg pow c % ns_vt)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "F1" THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhs o rand) NS_PF_GRAPH_PD_AFFINE2 (lhs w))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^3. (F1:real^3->real^2) x + ns_Jpow c a) differentiable (at x) /\
                !i. partial_derivative i (\x:real^3. (F1:real^3->real^2) x + ns_Jpow c a) x =
                    partial_derivative i F1 x`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIFFERENTIABLE_ADD THEN ASM_REWRITE_TAC[DIFFERENTIABLE_CONST; ETA_AX];
      GEN_TAC THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; DIFFERENTIABLE_CONST; PARTIAL_DERIVATIVE_CONST;
                                VECTOR_ADD_RID; ETA_AX]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\x:real^3. x`; `\x:real^3. (F1:real^3->real^2) x + ns_Jpow c a`; `x:real^3`]
                  NS_PF_POLAR_DIFF_PASTECART) THEN ASM_REWRITE_TAC[DIFFERENTIABLE_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^3. x`; `\x:real^3. (F1:real^3->real^2) x + ns_Jpow c a`; `x:real^3`]
                NS_PF_POLAR_PD_PASTECART) THEN
  ASM_REWRITE_TAC[DIFFERENTIABLE_ID] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[PARTIAL_DERIVATIVE_ID] THEN
  ASM_SIMP_TAC[ARITH; LE_REFL] THEN
  REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LZERO; VECTOR_ADD_RID; VECTOR_ADD_LID; VECTOR_MUL_ASSOC] THEN
  REWRITE_TAC[REAL_MUL_LZERO; VECTOR_MUL_LZERO; VECTOR_ADD_RID; VECTOR_ADD_LID] THEN
  REWRITE_TAC[REAL_MUL_ASSOC]);;

let NS_PF_POLAR_MFAC_ID = prove
 (`!Q d x1 L. &0 < Q /\ &0 < x1
       ==> sqrt Q * d * (sqrt Q * x1) rpow (d - &1) * L = (L * Q rpow (d / &2)) * d * x1 rpow (d - &1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_MUL] THEN
  SUBGOAL_THEN `sqrt Q * sqrt Q rpow (d - &1) = Q rpow (d / &2)` MP_TAC THENL
   [SUBGOAL_THEN `&0 < sqrt Q` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`sqrt Q`; `&1`; `d - &1`] RPOW_ADD) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `&1 + d - &1 = d`; GSYM REAL_OF_NUM_EQ] THEN
    REWRITE_TAC[REAL_ARITH `&1 = &1`] THEN
    SUBGOAL_THEN `sqrt Q rpow &1 = sqrt Q` SUBST1_TAC THENL [REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE; RPOW_RPOW] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC REAL_RING);;

let NS_PF_POLAR_CFAC_ID = prove
 (`!h n. ns_beps h n * ns_bQ n = ns_bQ n rpow (&1 + h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_beps] THEN
  MP_TAC(ISPECL [`ns_bQ n`; `h:real`; `&1`] RPOW_ADD) THEN REWRITE_TAC[NS_PF_POLAR_BQ_POS] THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_PF_POLAR_PASTECART32_EXPAND = prove
 (`!(x:real^3) (y:real^2).
     pastecart x y = x$1 % basis 1 + x$2 % basis 2 + x$3 % basis 3 + y$1 % basis 4 +
                     y$2 % basis 5:real^(3,2)finite_sum`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH; VECTOR_ADD_COMPONENT;
           VECTOR_MUL_COMPONENT; BASIS_COMPONENT] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
  SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN
  REAL_ARITH_TAC);;

let NS_PF_POLAR_GR_CHAIN = prove
 (`!h n (a:real^2) (G:real^(3,2)finite_sum->real^N) x.
     &0 < x$1 /\ G differentiable (at (ns_pfpol_gr h n a x))
     ==> partial_derivative 1 (\x. G(ns_pfpol_gr h n a x)) x = ns_cop_r h n G (ns_pfpol_gr h n a x) /\
         ns_beps h n % partial_derivative 2 (\x. G(ns_pfpol_gr h n a x)) x = ns_cop_z h n G (ns_pfpol_gr h n a x) /\
         --(ns_beps h n) % partial_derivative 3 (\x. G(ns_pfpol_gr h n a x)) x =
         ns_cop_t h n G (ns_pfpol_gr h n a x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `x:real^3`] NS_PF_POLAR_GR_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (G:real^(3,2)finite_sum->real^N)(ns_pfpol_gr h n a x)) = G o ns_pfpol_gr h n a`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN] THEN
  MP_TAC(ISPECL [`G:real^(3,2)finite_sum->real^N`; `ns_pfpol_gr h n a x`] NS_PF_POLAR_FD_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[NS_PF_POLAR_PASTECART32_EXPAND; VEC_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_LID; VECTOR_ADD_RID; VECTOR_MUL_LID; REAL_MUL_RZERO] THEN
  ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL; LINEAR_0] THEN
  REWRITE_TAC[GSYM partial_derivative; ns_cop_r; ns_cop_z; ns_cop_t; ns_tdir; NS_PF_POLAR_GR] THEN
  REWRITE_TAC[ns_vr; ns_vt; VECTOR_2; ns_Mfac; ns_cfac] THEN
  MP_TAC(ISPECL [`ns_bQ n`; `ns_dr h`; `(x:real^3)$1`; `ns_Lg pow ns_clev h n`] NS_PF_POLAR_MFAC_ID) THEN
  ASM_REWRITE_TAC[NS_PF_POLAR_BQ_POS] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM NS_PF_POLAR_CFAC_ID] THEN
  REWRITE_TAC[VECTOR_ADD_LDISTRIB; VECTOR_MUL_ASSOC] THEN
  REPEAT CONJ_TAC THEN VECTOR_ARITH_TAC);;


(* ========================================================================= *)
(* Fragment f6: from chart operators to physical derivatives.  The unchart   *)
(* chain rule; smoothness of cop_r, cop_z, cop_t; NS_PF_POLAR_CHART_TERM: a  *)
(* chart function equal to c * phi(unchart x) along a graph has cop_r,       *)
(* cop_z, cop_t, cop_r cop_r, cop_z cop_z equal to the corresponding Q-power *)
(* multiples of the physical derivatives of phi.                             *)
(* ========================================================================= *)

let NS_PF_POLAR_UNCHART_PD = prove
 (`!h n (x:real^3).
     ns_unchart h n differentiable (at x) /\
     partial_derivative 1 (ns_unchart h n) x = sqrt(ns_bQ n) % basis 1 /\
     partial_derivative 2 (ns_unchart h n) x = (ns_bQ n rpow ns_dexp h) % basis 2 /\
     partial_derivative 3 (ns_unchart h n) x = --(ns_bQ n) % basis 3`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_unchart h n = (\x:real^3. vector[&0; &0; &1] +
                  (\x:real^3. vector[sqrt(ns_bQ n) * x$1; ns_bQ n rpow ns_dexp h * x$2;
                                     --(ns_bQ n) * x$3]:real^3) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_unchart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `linear (\x:real^3. vector[sqrt(ns_bQ n) * x$1; ns_bQ n rpow ns_dexp h * x$2;
                                          --(ns_bQ n) * x$3]:real^3)` ASSUME_TAC THENL
   [REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_ADD; DIFFERENTIABLE_CONST; DIFFERENTIABLE_LINEAR; PARTIAL_DERIVATIVE_ADD;
               PARTIAL_DERIVATIVE_CONST; PARTIAL_DERIVATIVE_LINEAR; VECTOR_ADD_LID; ETA_AX] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
  REAL_ARITH_TAC);;

let NS_PF_POLAR_UNCHART_CHAIN = prove
 (`!h n (phi:real^3->real^N) (x:real^3).
     phi differentiable (at (ns_unchart h n x))
     ==> partial_derivative 1 (\x. phi(ns_unchart h n x)) x =
           sqrt(ns_bQ n) % partial_derivative 1 phi (ns_unchart h n x) /\
         partial_derivative 2 (\x. phi(ns_unchart h n x)) x =
           (ns_bQ n rpow ns_dexp h) % partial_derivative 2 phi (ns_unchart h n x) /\
         partial_derivative 3 (\x. phi(ns_unchart h n x)) x =
           --(ns_bQ n) % partial_derivative 3 phi (ns_unchart h n x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\x. (phi:real^3->real^N)(ns_unchart h n x)) = phi o ns_unchart h n`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `x:real^3`] NS_PF_POLAR_UNCHART_PD) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN] THEN
  MP_TAC(ISPECL [`phi:real^3->real^N`; `ns_unchart h n x`] NS_PF_POLAR_FD_LINEAR) THEN
  ASM_SIMP_TAC[LINEAR_CMUL; partial_derivative]);;

let NS_PF_POLAR_TDIR_SMOOTH = prove
 (`!s (F1:real^(3,2)finite_sum->real^N) v.
     open s /\ smooth_map_on s F1 ==> smooth_map_on s (ns_tdir v F1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_tdir v (F1:real^(3,2)finite_sum->real^N) =
                (\p. v$1 % partial_derivative 4 F1 p + v$2 % partial_derivative 5 F1 p)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_tdir]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX]);;

let NS_PF_POLAR_COP_SMOOTH = prove
 (`!s h n (F1:real^(3,2)finite_sum->real^N).
     open s /\ (!p. p IN s ==> &0 < (fstcart p)$1) /\ smooth_map_on s F1
     ==> smooth_map_on s (ns_cop_r h n F1) /\ smooth_map_on s (ns_cop_z h n F1) /\
         smooth_map_on s (ns_cop_t h n F1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `ns_cop_r h n (F1:real^(3,2)finite_sum->real^N) =
                  (\p. partial_derivative 1 F1 p +
                       drop(lift(ns_Mfac h n * ns_dr h * (fstcart p)$1 rpow (ns_dr h - &1))) %
                       ns_tdir ns_vr F1 p)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_cop_r; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_SIMP_TAC[NS_PF_POLAR_TDIR_SMOOTH; ETA_AX] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC NS_PF_POLAR_SMOOTH_MUL THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
    MP_TAC(ISPECL [`s:real^(3,2)finite_sum->bool`; `\p:real^(3,2)finite_sum. lift((fstcart p)$1)`;
                   `ns_dr h - &1`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
    ASM_SIMP_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`s:real^(3,2)finite_sum->bool`; `fstcart:real^(3,2)finite_sum->real^3`; `1`]
                  SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
    ASM_SIMP_TAC[NS_PF_POLAR_SMOOTH_LINEAR; LINEAR_FSTCART];
    SUBGOAL_THEN `ns_cop_z h n (F1:real^(3,2)finite_sum->real^N) =
                  (\p. ns_beps h n % partial_derivative 2 F1 p)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_cop_z]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
    SUBGOAL_THEN `ns_cop_t h n (F1:real^(3,2)finite_sum->real^N) =
                  (\p. --(ns_beps h n) % partial_derivative 3 F1 p + ns_cfac h n % ns_tdir ns_vt F1 p)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_cop_t]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NS_PF_POLAR_TDIR_SMOOTH; ETA_AX]]);;

let NS_PF_POLAR_OPEN_N5 = prove
 (`open {q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3}`,
  SUBGOAL_THEN `{q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3} =
                {q | fstcart q IN {x:real^3 | &0 < x$1 /\ &0 < x$3}}` SUBST1_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART] THEN
  SUBGOAL_THEN `{x:real^3 | &0 < x$1 /\ &0 < x$3} = {x | x$1 > &0} INTER {x | x$3 > &0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT]);;

let NS_PF_POLAR_OPEN_N3 = prove
 (`open {x:real^3 | &0 < x$1 /\ &0 < x$3} /\ open {m:real^3 | &0 < m$1 /\ m$3 < &1}`,
  CONJ_TAC THENL
   [SUBGOAL_THEN `{x:real^3 | &0 < x$1 /\ &0 < x$3} = {x | x$1 > &0} INTER {x | x$3 > &0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT];
    SUBGOAL_THEN `{m:real^3 | &0 < m$1 /\ m$3 < &1} = {x | x$1 > &0} INTER {x | x$3 < &1}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]]);;

let NS_PF_POLAR_UNCHART_N3 = prove
 (`!h n (x:real^3). &0 < x$1 /\ &0 < x$3
     ==> &0 < (ns_unchart h n x)$1 /\ (ns_unchart h n x)$3 < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_unchart; VECTOR_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[SQRT_POS_LT];
    REWRITE_TAC[REAL_ARITH `&1 - a < &1 <=> &0 < a`] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]]);;

let NS_PF_POLAR_GRAPH_DERIV1 = prove
 (`!h n (a:real^2) (F1:real^(3,2)finite_sum->real^1) (phi:real^3->real) c (x:real^3) i.
     smooth_map_on {q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3} F1 /\
     smooth_map_on {m:real^3 | &0 < m$1 /\ m$3 < &1} (lift o phi) /\
     (!x. &0 < x$1 /\ &0 < x$3 ==> F1(ns_pfpol_gr h n a x) = lift(c * phi(ns_unchart h n x))) /\
     &0 < x$1 /\ &0 < x$3
     ==> partial_derivative i (\x. F1(ns_pfpol_gr h n a x)) x =
         c % partial_derivative i (\x. lift(phi(ns_unchart h n x))) x`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `partial_derivative i (\x. c % lift((phi:real^3->real)(ns_unchart h n x))) x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_POLAR_OPEN_N3; IN_ELIM_THM; LIFT_CMUL];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN
    SUBGOAL_THEN `(\x. lift((phi:real^3->real)(ns_unchart h n x))) = (lift o phi) o ns_unchart h n`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN REWRITE_TAC[NS_PF_POLAR_UNCHART_PD] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{m:real^3 | &0 < m$1 /\ m$3 < &1}` THEN
    ASM_SIMP_TAC[NS_PF_POLAR_OPEN_N3; IN_ELIM_THM; NS_PF_POLAR_UNCHART_N3]]);;

let NS_PF_POLAR_UNCHART_D1 = prove
 (`!h n (phi:real^3->real) (x:real^3).
     (lift o phi) differentiable (at (ns_unchart h n x))
     ==> drop(partial_derivative 1 (\x. lift(phi(ns_unchart h n x))) x) =
           sqrt(ns_bQ n) * ns_d1 1 phi (ns_unchart h n x) /\
         drop(partial_derivative 2 (\x. lift(phi(ns_unchart h n x))) x) =
           ns_bQ n rpow ns_dexp h * ns_d1 2 phi (ns_unchart h n x) /\
         drop(partial_derivative 3 (\x. lift(phi(ns_unchart h n x))) x) =
           --(ns_bQ n) * ns_d1 3 phi (ns_unchart h n x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `lift o (phi:real^3->real)`; `x:real^3`] NS_PF_POLAR_UNCHART_CHAIN) THEN
  ASM_REWRITE_TAC[o_THM] THEN SIMP_TAC[ns_d1; DROP_CMUL]);;

let NS_PF_POLAR_CHART_TERM = prove
 (`!h n (a:real^2) (F1:real^(3,2)finite_sum->real^1) (phi:real^3->real) c (x0:real^3).
     smooth_map_on {q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3} F1 /\
     smooth_map_on {m:real^3 | &0 < m$1 /\ m$3 < &1} (lift o phi) /\
     (!x. &0 < x$1 /\ &0 < x$3 ==> F1(ns_pfpol_gr h n a x) = lift(c * phi(ns_unchart h n x))) /\
     &0 < x0$1 /\ &0 < x0$3
     ==> drop(ns_cop_r h n F1 (ns_pfpol_gr h n a x0)) = c * sqrt(ns_bQ n) * ns_d1 1 phi (ns_unchart h n x0) /\
         drop(ns_cop_z h n F1 (ns_pfpol_gr h n a x0)) =
           c * (ns_beps h n * ns_bQ n rpow ns_dexp h) * ns_d1 2 phi (ns_unchart h n x0) /\
         drop(ns_cop_t h n F1 (ns_pfpol_gr h n a x0)) =
           c * (ns_beps h n * ns_bQ n) * ns_d1 3 phi (ns_unchart h n x0) /\
         drop(ns_cop_r h n (ns_cop_r h n F1) (ns_pfpol_gr h n a x0)) =
           c * ns_bQ n * ns_d1 1 (ns_d1 1 phi) (ns_unchart h n x0) /\
         drop(ns_cop_z h n (ns_cop_z h n F1) (ns_pfpol_gr h n a x0)) =
           c * (ns_beps h n * ns_bQ n rpow ns_dexp h) pow 2 * ns_d1 2 (ns_d1 2 phi) (ns_unchart h n x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `N5 = {q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3}` THEN
  ABBREV_TAC `V3 = {m:real^3 | &0 < m$1 /\ m$3 < &1}` THEN
  SUBGOAL_THEN `open (N5:real^(3,2)finite_sum->bool) /\ open (V3:real^3->bool) /\
                (!p:real^(3,2)finite_sum. p IN N5 ==> &0 < (fstcart p)$1) /\
                (!x:real^3. &0 < x$1 /\ &0 < x$3 ==> ns_pfpol_gr h n a x IN N5 /\ ns_unchart h n x IN V3)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["N5"; "V3"] THEN
    SIMP_TAC[NS_PF_POLAR_OPEN_N5; NS_PF_POLAR_OPEN_N3; IN_ELIM_THM; NS_PF_POLAR_GR] THEN
    MESON_TAC[NS_PF_POLAR_UNCHART_N3];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(G:real^(3,2)finite_sum->real^1) x. smooth_map_on N5 G /\ &0 < x$1 /\ &0 < x$3
                ==> G differentiable (at (ns_pfpol_gr h n a x))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `N5:real^(3,2)finite_sum->bool` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!(psi:real^3->real) x. smooth_map_on V3 (lift o psi) /\ &0 < x$1 /\ &0 < x$3
                ==> (lift o psi) differentiable (at (ns_unchart h n x))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `V3:real^3->bool` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N5:real^(3,2)finite_sum->bool`; `h:real`; `n:num`; `F1:real^(3,2)finite_sum->real^1`]
                NS_PF_POLAR_COP_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* first-order formulas at every graph point of N3 *)
  SUBGOAL_THEN
   `!x:real^3. &0 < x$1 /\ &0 < x$3
       ==> ns_cop_r h n F1 (ns_pfpol_gr h n a x) = lift((c * sqrt(ns_bQ n)) * ns_d1 1 phi (ns_unchart h n x)) /\
           ns_cop_z h n F1 (ns_pfpol_gr h n a x) =
             lift((c * (ns_beps h n * ns_bQ n rpow ns_dexp h)) * ns_d1 2 phi (ns_unchart h n x)) /\
           ns_cop_t h n F1 (ns_pfpol_gr h n a x) = lift(c * (ns_beps h n * ns_bQ n) * ns_d1 3 phi (ns_unchart h n x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `F1:real^(3,2)finite_sum->real^1`; `x:real^3`]
                  NS_PF_POLAR_GR_CHAIN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (CONJUNCTS_THEN (SUBST1_TAC o SYM))) THEN
    MP_TAC(GEN `i:num` (ISPECL [`h:real`; `n:num`; `a:real^2`; `F1:real^(3,2)finite_sum->real^1`; `phi:real^3->real`;
                   `c:real`; `x:real^3`; `i:num`] NS_PF_POLAR_GRAPH_DERIV1)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `phi:real^3->real`; `x:real^3`] NS_PF_POLAR_UNCHART_D1) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(ns_cop_r h n (ns_cop_r h n F1) (ns_pfpol_gr h n a x0)) =
                c * ns_bQ n * ns_d1 1 (ns_d1 1 phi) (ns_unchart h n x0) /\
                drop(ns_cop_z h n (ns_cop_z h n F1) (ns_pfpol_gr h n a x0)) =
                c * (ns_beps h n * ns_bQ n rpow ns_dexp h) pow 2 * ns_d1 2 (ns_d1 2 phi) (ns_unchart h n x0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `ns_cop_r h n (F1:real^(3,2)finite_sum->real^1)`;
                   `x0:real^3`] NS_PF_POLAR_GR_CHAIN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `ns_cop_r h n (F1:real^(3,2)finite_sum->real^1)`;
                   `ns_d1 1 (phi:real^3->real)`; `c * sqrt(ns_bQ n)`; `x0:real^3`; `1`] NS_PF_POLAR_GRAPH_DERIV1) THEN
    ANTS_TAC THENL
     [MAP_EVERY EXPAND_TAC ["N5"; "V3"] THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC NS_PF_POLAR_D1_SMOOTH THEN EXPAND_TAC "V3" THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `ns_d1 1 (phi:real^3->real)`; `x0:real^3`] NS_PF_POLAR_UNCHART_D1) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_POLAR_D1_SMOOTH THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[DROP_CMUL] THEN
    SUBGOAL_THEN `sqrt(ns_bQ n) * sqrt(ns_bQ n) = ns_bQ n` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_2] THEN MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC[NS_PF_POLAR_BQ_POS];
      CONV_TAC REAL_RING];
    MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `ns_cop_z h n (F1:real^(3,2)finite_sum->real^1)`;
                   `x0:real^3`] NS_PF_POLAR_GR_CHAIN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `ns_cop_z h n (F1:real^(3,2)finite_sum->real^1)`;
                   `ns_d1 2 (phi:real^3->real)`; `c * (ns_beps h n * ns_bQ n rpow ns_dexp h)`; `x0:real^3`; `2`]
                  NS_PF_POLAR_GRAPH_DERIV1) THEN
    ANTS_TAC THENL
     [MAP_EVERY EXPAND_TAC ["N5"; "V3"] THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC NS_PF_POLAR_D1_SMOOTH THEN EXPAND_TAC "V3" THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `ns_d1 2 (phi:real^3->real)`; `x0:real^3`] NS_PF_POLAR_UNCHART_D1) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_POLAR_D1_SMOOTH THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[DROP_CMUL] THEN CONV_TAC REAL_RING];
    ASM_SIMP_TAC[LIFT_DROP] THEN REAL_ARITH_TAC]);;

let NS_PF_POLAR_JIPOW_LINEAR = prove
 (`!c. linear (ns_Jipow c)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[linear; ns_Jipow];
    SUBGOAL_THEN `ns_Jipow (SUC c) = ns_Jginv o ns_Jipow c` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_Jipow]; ALL_TAC] THEN
    MATCH_MP_TAC LINEAR_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[linear; ns_Jginv; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN
    REAL_ARITH_TAC]);;

let NS_PF_POLAR_GAMMA_SMOOTH = prove
 (`!h n. smooth_map_on (:real^((3,2)finite_sum,1)finite_sum)
           (\w. pastecart (ns_pfpol_pol(pastecart (ns_unchart h n (fstcart(fstcart w))) (sndcart w)))
                          (ns_Jipow (ns_clev h n) (sndcart(fstcart w))))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN REWRITE_TAC[OPEN_UNIV] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(\w:real^((3,2)finite_sum,1)finite_sum.
                     ns_pfpol_pol(pastecart (ns_unchart h n (fstcart(fstcart w))) (sndcart w))) =
                  ns_pfpol_pol o (\w. pastecart (ns_unchart h n (fstcart(fstcart w))) (sndcart w))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_PF_POLAR_POL_SMOOTH] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN REWRITE_TAC[OPEN_UNIV; LINEAR_SNDCART]] THEN
    SUBGOAL_THEN `(\w:real^((3,2)finite_sum,1)finite_sum. ns_unchart h n (fstcart(fstcart w))) =
                  (\w. vector[&0; &0; &1] +
                       (\x:real^3. vector[sqrt(ns_bQ n) * x$1; ns_bQ n rpow ns_dexp h * x$2;
                                          --(ns_bQ n) * x$3]:real^3) (fstcart(fstcart w)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_unchart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN REWRITE_TAC[OPEN_UNIV] THEN
    SUBGOAL_THEN `(\w:real^((3,2)finite_sum,1)finite_sum.
                    (\x:real^3. vector[sqrt(ns_bQ n) * x$1; ns_bQ n rpow ns_dexp h * x$2;
                                       --(ns_bQ n) * x$3]:real^3) (fstcart(fstcart w))) =
                  (\x:real^3. vector[sqrt(ns_bQ n) * x$1; ns_bQ n rpow ns_dexp h * x$2;
                                     --(ns_bQ n) * x$3]:real^3) o fstcart o fstcart`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    REWRITE_TAC[linear; o_THM; FSTCART_ADD; FSTCART_CMUL; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN REWRITE_TAC[OPEN_UNIV] THEN
    SUBGOAL_THEN `(\w:real^((3,2)finite_sum,1)finite_sum. ns_Jipow (ns_clev h n) (sndcart(fstcart w))) =
                  ns_Jipow (ns_clev h n) o sndcart o fstcart`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[NS_PF_POLAR_JIPOW_LINEAR] THEN
    MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[LINEAR_FSTCART; LINEAR_SNDCART]]);;

let NS_PF_POLAR_FRAME_SMOOTH_GEN = prove
 (`!s. open s
       ==> smooth_map_on s (\w:real^(M,1)finite_sum. ns_pfpol_er(drop(sndcart w))) /\
           smooth_map_on s (\w:real^(M,1)finite_sum. ns_pfpol_eth(drop(sndcart w)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on s (\w:real^(M,1)finite_sum. lift(cos(drop(sndcart w)))) /\
                smooth_map_on s (\w:real^(M,1)finite_sum. lift(sin(drop(sndcart w))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COS; MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_SIN] THEN
    ASM_SIMP_TAC[NS_PF_POLAR_SMOOTH_LINEAR; LINEAR_SNDCART];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfpol_er; ns_pfpol_eth] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_POLAR_SMOOTH_VECTOR3 THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST; LIFT_NUM; LIFT_NEG; SMOOTH_MAP_ON_NEG_OPEN]);;

let NS_PF_POLAR_CCYL6_SMOOTH = prove
 (`!h n b (V:real^(3,1)finite_sum->real^2->real^3).
     smooth_map_on {w | &0 < ns_rr2(fstcart w) /\ drop(sndcart(fstcart w)) < &1}
                   (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on {w:real^((3,2)finite_sum,1)finite_sum |
                          &0 < (fstcart(fstcart w))$1 /\ &0 < (fstcart(fstcart w))$3}
                       (\w. ns_ccyl h n b V (fstcart w) (drop(sndcart w)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `N6 = {w:real^((3,2)finite_sum,1)finite_sum |
                     &0 < (fstcart(fstcart w))$1 /\ &0 < (fstcart(fstcart w))$3}` THEN
  ABBREV_TAC `Ga = \w:real^((3,2)finite_sum,1)finite_sum.
                     pastecart (ns_pfpol_pol(pastecart (ns_unchart h n (fstcart(fstcart w))) (sndcart w)))
                               (ns_Jipow (ns_clev h n) (sndcart(fstcart w)))` THEN
  SUBGOAL_THEN `open (N6:real^((3,2)finite_sum,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "N6" THEN
    SUBGOAL_THEN `{w:real^((3,2)finite_sum,1)finite_sum |
                     &0 < (fstcart(fstcart w))$1 /\ &0 < (fstcart(fstcart w))$3} =
                  {w | fstcart w IN {q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3}}`
    SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; NS_PF_POLAR_OPEN_N5];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\w:real^((3,2)finite_sum,1)finite_sum.
                ns_bQ n rpow b %
                vector[(\w. (V:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)) (Ga w) dot
                         ns_pfpol_er(drop(sndcart w));
                       (\w. V (fstcart w) (sndcart w)) (Ga w) dot ns_pfpol_eth(drop(sndcart w));
                       (\w. V (fstcart w) (sndcart w)) (Ga w)$3]:real^3` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "N6" THEN EXPAND_TAC "Ga" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ns_ccyl; LET_DEF; LET_END_DEF; NS_PF_POLAR_CPOINT_POL; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    MP_TAC(ISPECL [`ns_unchart h n (fstcart(fstcart(x:real^((3,2)finite_sum,1)finite_sum)))`;
                   `drop(sndcart(x:real^((3,2)finite_sum,1)finite_sum))`] NS_PF_POLAR_ER_POL) THEN
    ASM_SIMP_TAC[NS_PF_POLAR_UNCHART_N3; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `smooth_map_on (N6:real^((3,2)finite_sum,1)finite_sum->bool)
                  ((\w. (V:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)) o
                   (Ga:real^((3,2)finite_sum,1)finite_sum->real^((3,1)finite_sum,2)finite_sum))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2(fstcart w) /\ drop(sndcart(fstcart w)) < &1}` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2(fstcart w) /\ drop(sndcart(fstcart w)) < &1} =
                    {w | fstcart w IN {z | &0 < ns_rr2 z} INTER {z | drop(sndcart z) < &1}}` SUBST1_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM; IN_INTER]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
      SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART] THEN MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[NS_FL_OPEN_RR2_POS] THEN
      SUBGOAL_THEN `{z:real^(3,1)finite_sum | drop(sndcart z) < &1} = {z | z$4 < &1}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; drop] THEN
        SIMP_TAC[SNDCART_COMPONENT; DIMINDEX_1; DIMINDEX_3; LE_REFL; ARITH];
        REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT]];
      EXPAND_TAC "N6" THEN EXPAND_TAC "Ga" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART; NS_PF_POLAR_POL_RR2] THEN
      REWRITE_TAC[NS_PF_POLAR_POL_COMPONENTS; FSTCART_PASTECART] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`h:real`; `n:num`; `fstcart(fstcart(x:real^((3,2)finite_sum,1)finite_sum))`]
                   NS_PF_POLAR_UNCHART_N3) THEN
      ASM_SIMP_TAC[REAL_POW_LT];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^((3,2)finite_sum,1)finite_sum)` THEN
      EXPAND_TAC "Ga" THEN REWRITE_TAC[SUBSET_UNIV; NS_PF_POLAR_GAMMA_SMOOTH]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `N6:real^((3,2)finite_sum,1)finite_sum->bool` NS_PF_POLAR_FRAME_SMOOTH_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_POLAR_SMOOTH_VECTOR3 THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_DOT_OPEN] THEN
  MP_TAC(ISPECL [`N6:real^((3,2)finite_sum,1)finite_sum->bool`;
                 `\x. (V:real^(3,1)finite_sum->real^2->real^3) (fstcart ((Ga:real^((3,2)finite_sum,1)finite_sum->real^((3,1)finite_sum,2)finite_sum) x)) (sndcart (Ga x))`;
                 `3`] SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_POLAR_N6_N5 = prove
 (`!q:real^(3,2)finite_sum s:real^1.
     (&0 < (fstcart q)$1 /\ &0 < (fstcart q)$3) ==>
     pastecart q s IN {w:real^((3,2)finite_sum,1)finite_sum |
                        &0 < (fstcart(fstcart w))$1 /\ &0 < (fstcart(fstcart w))$3}`,
  SIMP_TAC[IN_ELIM_THM; FSTCART_PASTECART]);;

let NS_PF_POLAR_OPEN_N6 = prove
 (`open {w:real^((3,2)finite_sum,1)finite_sum | &0 < (fstcart(fstcart w))$1 /\ &0 < (fstcart(fstcart w))$3}`,
  SUBGOAL_THEN `{w:real^((3,2)finite_sum,1)finite_sum |
                   &0 < (fstcart(fstcart w))$1 /\ &0 < (fstcart(fstcart w))$3} =
                {w | fstcart w IN {q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3}}`
  SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; NS_PF_POLAR_OPEN_N5]);;

let NS_PF_POLAR_THMEAN5_SMOOTH = prove
 (`!(G:real^(3,2)finite_sum->real->real^N).
     smooth_map_on {w:real^((3,2)finite_sum,1)finite_sum |
                      &0 < (fstcart(fstcart w))$1 /\ &0 < (fstcart(fstcart w))$3}
                   (\w. G (fstcart w) (drop(sndcart w)))
     ==> smooth_map_on {q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3}
                       (ns_thmean G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_thmean (G:real^(3,2)finite_sum->real->real^N) =
                (\q. inv(&2 * pi) %
                     integral (interval[lift(&0),lift(&2 * pi)])
                       (\s. (\w. G (fstcart w) (drop(sndcart w))) (pastecart q s)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_thmean; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN REWRITE_TAC[NS_PF_POLAR_OPEN_N5] THEN
  MP_TAC(ISPECL [`{q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3}`;
                 `{w:real^((3,2)finite_sum,1)finite_sum |
                     &0 < (fstcart(fstcart w))$1 /\ &0 < (fstcart(fstcart w))$3}`;
                 `lift(&0)`; `lift(&2 * pi)`;
                 `\w:real^((3,2)finite_sum,1)finite_sum. (G:real^(3,2)finite_sum->real->real^N) (fstcart w) (drop(sndcart w))`]
                NS_PARAM_INTEGRAL_SMOOTH) THEN
  ASM_REWRITE_TAC[NS_PF_POLAR_OPEN_N5; NS_PF_POLAR_OPEN_N6] THEN
  ANTS_TAC THENL [SIMP_TAC[IN_ELIM_THM; FSTCART_PASTECART]; SIMP_TAC[]]);;

let NS_PF_POLAR_CMEAN5_SMOOTH = prove
 (`!h n b (V:real^(3,1)finite_sum->real^2->real^3).
     smooth_map_on {w | &0 < ns_rr2(fstcart w) /\ drop(sndcart(fstcart w)) < &1}
                   (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on {q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3}
                       (ns_cmean h n b V)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_cmean h n b (V:real^(3,1)finite_sum->real^2->real^3) = ns_thmean (ns_ccyl h n b V)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_cmean]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_POLAR_THMEAN5_SMOOTH THEN ASM_SIMP_TAC[NS_PF_POLAR_CCYL6_SMOOTH]);;

let NS_PF_POLAR_COV5_SMOOTH = prove
 (`!h n b (V:real^(3,1)finite_sum->real^2->real^3) i j.
     smooth_map_on {w | &0 < ns_rr2(fstcart w) /\ drop(sndcart(fstcart w)) < &1}
                   (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on {q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3}
           (ns_thmean (\q th. lift((ns_ccyl h n b V q th - ns_cmean h n b V q)$i *
                                   (ns_ccyl h n b V q th - ns_cmean h n b V q)$j)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_POLAR_THMEAN5_SMOOTH THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `smooth_map_on {w:real^((3,2)finite_sum,1)finite_sum |
                     &0 < (fstcart(fstcart w))$1 /\ &0 < (fstcart(fstcart w))$3}
      (\w. ns_ccyl h n b (V:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (drop(sndcart w)) -
           ns_cmean h n b V (fstcart w))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[NS_PF_POLAR_OPEN_N6; NS_PF_POLAR_CCYL6_SMOOTH] THEN
    SUBGOAL_THEN `(\w:real^((3,2)finite_sum,1)finite_sum. ns_cmean h n b (V:real^(3,1)finite_sum->real^2->real^3) (fstcart w)) =
                  ns_cmean h n b V o fstcart` SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3}` THEN
    ASM_SIMP_TAC[NS_PF_POLAR_OPEN_N5; NS_PF_POLAR_OPEN_N6; NS_PF_POLAR_CMEAN5_SMOOTH] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
      MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN REWRITE_TAC[NS_PF_POLAR_OPEN_N6; LINEAR_FSTCART]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_POLAR_SMOOTH_MUL THEN REWRITE_TAC[NS_PF_POLAR_OPEN_N6] THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[NS_PF_POLAR_OPEN_N6]);;


