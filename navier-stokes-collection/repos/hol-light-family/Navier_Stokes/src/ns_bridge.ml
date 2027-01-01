needs "src/ns_spacetime.ml";;
type_invention_error := true;;

(* ========================================================================= *)
(* Bridge from smooth space-time maps (Frechet calculus of ns_smooth.ml) to  *)
(* the classical curried notions of ns_statement.ml and ns_spacetime.ml.     *)
(*                                                                           *)
(* Part 0: the basis vectors of space-time, lines through a point, and the  *)
(* one-dimensional derivatives of a differentiable map along such lines.    *)
(* ========================================================================= *)

let NS_ST_BASIS_SPACE = prove
 (`!k. 1 <= k /\ k <= 3
       ==> (basis k:real^(3,1)finite_sum) = pastecart (basis k:real^3) (vec 0:real^1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1;
               BASIS_COMPONENT; VEC_COMPONENT] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3] THEN
  ASM_ARITH_TAC);;

let NS_ST_BASIS_TIME = prove
 (`(basis 4:real^(3,1)finite_sum) = pastecart (vec 0:real^3) (lift(&1))`,
  REWRITE_TAC[CART_EQ; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1;
               BASIS_COMPONENT; VEC_COMPONENT] THEN
  ASM_CASES_TAC `i = 4` THEN ASM_REWRITE_TAC[] THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[LIFT_COMPONENT];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC]);;

let NS_ST_LINE_TIME = prove
 (`!(x:real^3) s. pastecart x (lift s) = pastecart x (vec 0) + s % basis 4`,
  REWRITE_TAC[NS_ST_BASIS_TIME; GSYM PASTECART_CMUL; PASTECART_ADD;
              VECTOR_MUL_RZERO; VECTOR_ADD_LID; VECTOR_ADD_RID; GSYM LIFT_CMUL;
              REAL_MUL_RID]);;

let NS_ST_LINE_SPACE = prove
 (`!k (x:real^3) s t.
     1 <= k /\ k <= 3
     ==> pastecart (x + s % basis k) (lift t) = pastecart x (lift t) + s % basis k`,
  SIMP_TAC[NS_ST_BASIS_SPACE; GSYM PASTECART_CMUL; PASTECART_ADD;
           VECTOR_MUL_RZERO; VECTOR_ADD_RID]);;

let HAS_REAL_DERIVATIVE_ALONG_LINE = prove
 (`!(g:real^M->real^1) g' a v s0.
     (g has_derivative g') (at (a + s0 % v))
     ==> ((\s. drop(g(a + s % v))) has_real_derivative drop(g' v)) (atreal s0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; has_vector_derivative; LIFT_DROP; o_DEF] THEN
  SUBGOAL_THEN `linear (g':real^M->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[has_derivative]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\t:real^1. a + drop t % (v:real^M)`; `g:real^M->real^1`;
                 `\d:real^1. drop d % (v:real^M)`; `g':real^M->real^1`; `lift s0`]
         DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[HAS_DERIVATIVE_LINE_PARAM; LIFT_DROP; o_DEF] THEN
  ASM_SIMP_TAC[LINEAR_CMUL]);;

let NS_HAS_REAL_DERIVATIVE_TIME = prove
 (`!(G:real^(3,1)finite_sum->real^1) x t.
     G differentiable (at (pastecart x (lift t)))
     ==> ((\s. drop(G(pastecart x (lift s)))) has_real_derivative
          drop(partial_derivative 4 G (pastecart x (lift t)))) (atreal t)`,
  REWRITE_TAC[NS_ST_LINE_TIME; partial_derivative; FRECHET_DERIVATIVE_WORKS] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ALONG_LINE THEN
  ASM_REWRITE_TAC[]);;

let NS_HAS_REAL_DERIVATIVE_SPACE = prove
 (`!(G:real^(3,1)finite_sum->real^1) k x t.
     1 <= k /\ k <= 3 /\ G differentiable (at (pastecart x (lift t)))
     ==> ((\s. drop(G(pastecart (x + s % basis k) (lift t)))) has_real_derivative
          drop(partial_derivative k G (pastecart x (lift t)))) (atreal (&0))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_ST_LINE_SPACE] THEN
  REWRITE_TAC[partial_derivative] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ALONG_LINE THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID; GSYM FRECHET_DERIVATIVE_WORKS] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part 1: classical partial derivatives of the curried view of a smooth    *)
(* scalar map are its Frechet partial derivatives (index 0 = time = 4).     *)
(* ========================================================================= *)

let NS_BRIDGE_HAS_PARTIAL_STEP = prove
 (`!s (G:real^(3,1)finite_sum->real^1) (w:real^3->real->real) k x t.
     open s /\ smooth_map_on s G /\ k <= 3 /\ pastecart x (lift t) IN s /\ &0 <= t /\
     (!y u. pastecart y (lift u) IN s /\ &0 <= u ==> w y u = drop(G(pastecart y (lift u))))
     ==> ns_has_partial k w x t
           (drop(partial_derivative (ns_st_index k) G (pastecart x (lift t))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(G:real^(3,1)finite_sum->real^1) differentiable (at (pastecart x (lift t)))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  SUBGOAL_THEN `?e. &0 < e /\
                    !y:real^(3,1)finite_sum. dist(y,pastecart x (lift t)) < e ==> y IN s`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[open_def]; ALL_TAC] THEN
  REWRITE_TAC[ns_has_partial; ns_st_index] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`\u:real. drop((G:real^(3,1)finite_sum->real^1)(pastecart (x:real^3) (lift u)))`;
                          `e:real`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:real` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[DIST_PASTECART_CANCEL; DIST_LIFT] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC NS_HAS_REAL_DERIVATIVE_TIME THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\u:real. drop((G:real^(3,1)finite_sum->real^1)
                             (pastecart ((x:real^3) + u % basis k) (lift t)))`;
                          `e:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:real` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[DIST_PASTECART_CANCEL; dist;
                  VECTOR_ARITH `(x + u % b) - x:real^3 = u % b`; NORM_MUL] THEN
      SUBGOAL_THEN `norm(basis k:real^3) = &1` SUBST1_TAC THENL
       [MATCH_MP_TAC NORM_BASIS THEN REWRITE_TAC[DIMINDEX_3] THEN ASM_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC NS_HAS_REAL_DERIVATIVE_SPACE THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC]]);;

let NS_BRIDGE_ITER_PARTIAL_ALL = prove
 (`!s (g:real^(3,1)finite_sum->real^1) l.
     open s /\ smooth_map_on s g /\ ALL (\k. k <= 3) l
     ==> !y u. pastecart y (lift u) IN s /\ &0 <= u
               ==> ns_iter_partial l (ns_curry_scalar g) y u =
                   drop(iterated_partial (MAP ns_st_index l) g (pastecart y (lift u)))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ns_iter_partial; MAP; iterated_partial; ns_curry_scalar];
    REWRITE_TAC[ALL; ns_iter_partial; MAP; iterated_partial] THEN
    DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PARTIAL_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_BRIDGE_HAS_PARTIAL_STEP THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

let NS_BRIDGE_ITER_PARTIAL = prove
 (`!s (g:real^(3,1)finite_sum->real^1) l x t.
     open s /\ smooth_map_on s g /\ ALL (\k. k <= 3) l /\ pastecart x (lift t) IN s /\ &0 <= t
     ==> ns_iter_partial l (ns_curry_scalar g) x t =
         drop(iterated_partial (MAP ns_st_index l) g (pastecart x (lift t)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:real^(3,1)finite_sum->bool`; `g:real^(3,1)finite_sum->real^1`;
                `l:num list`] NS_BRIDGE_ITER_PARTIAL_ALL) THEN
  ASM_SIMP_TAC[]);;

let NS_BRIDGE_HAS_PARTIAL = prove
 (`!s (g:real^(3,1)finite_sum->real^1) l k x t.
     open s /\ smooth_map_on s g /\ ALL (\k. k <= 3) l /\ k <= 3 /\ pastecart x (lift t) IN s /\ &0 <= t
     ==> ns_has_partial k (ns_iter_partial l (ns_curry_scalar g)) x t
           (drop(iterated_partial (CONS (ns_st_index k) (MAP ns_st_index l)) g (pastecart x (lift t))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[iterated_partial] THEN
  MATCH_MP_TAC NS_BRIDGE_HAS_PARTIAL_STEP THEN
  EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL] THEN
  MATCH_MP_TAC NS_BRIDGE_ITER_PARTIAL_ALL THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part 2: regularity, smoothness and the Navier-Stokes equations for the   *)
(* curried views of smooth space-time maps.                                 *)
(* ========================================================================= *)

let NS_ST_INDEX_0 = prove
 (`ns_st_index 0 = 4`,
  REWRITE_TAC[ns_st_index]);;

let NS_ST_INDEX_SPACE = prove
 (`!k. 1 <= k ==> ns_st_index k = k`,
  REWRITE_TAC[ns_st_index] THEN MESON_TAC[ARITH_RULE `1 <= k ==> ~(k = 0)`]);;

let NS_BRIDGE_COMPONENT = prove
 (`!(u:real^(3,1)finite_sum->real^N) i.
     (\x t. ns_curry u x t$i) = ns_curry_scalar (\z. lift(u z$i))`,
  REWRITE_TAC[ns_curry; ns_curry_scalar; LIFT_DROP]);;

let NS_SMOOTH_MAP_ON_LIFT_COMPONENT = prove
 (`!s (u:real^M->real^N) i.
     open s /\ smooth_map_on s u ==> smooth_map_on s (\z. lift(u z$i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. lift((u:real^M->real^N) z$i)) = (\y:real^N. lift(y$i)) o u`
    SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF];
    MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[LINEAR_LIFT_COMPONENT]]);;

let NS_STRIP_IN = prove
 (`!s tmax (x:real^3) t.
     {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} SUBSET s /\
     &0 <= t /\ t <= tmax
     ==> pastecart x (lift t) IN s`,
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP]);;

let NS_HALFSPACE_IN = prove
 (`!s (x:real^3) t.
     {z:real^(3,1)finite_sum | &0 <= drop(sndcart z)} SUBSET s /\ &0 <= t
     ==> pastecart x (lift t) IN s`,
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP]);;

let NS_BRIDGE_CONTINUOUS = prove
 (`!s (g:real^(3,1)finite_sum->real^1) l c.
     open s /\ smooth_map_on s g /\ ALL (\k. k <= 3) l /\ c SUBSET s /\
     (!z. z IN c ==> &0 <= drop(sndcart z))
     ==> (lift o (\z. ns_iter_partial l (ns_curry_scalar g) (fstcart z) (drop(sndcart z))))
           continuous_on c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
  EXISTS_TAC `iterated_partial (MAP ns_st_index l) (g:real^(3,1)finite_sum->real^1)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(SPECL [`s:real^(3,1)finite_sum->bool`; `g:real^(3,1)finite_sum->real^1`;
                  `l:num list`; `fstcart(z:real^(3,1)finite_sum)`;
                  `drop(sndcart(z:real^(3,1)finite_sum))`] NS_BRIDGE_ITER_PARTIAL) THEN
    REWRITE_TAC[LIFT_DROP; PASTECART_FST_SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_DROP]];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

let NS_BRIDGE_REGULAR_UPTO = prove
 (`!s (g:real^(3,1)finite_sum->real^1) m tmax.
     open s /\ smooth_map_on s g /\ {z | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} SUBSET s
     ==> ns_regular_upto m tmax (ns_curry_scalar g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_regular_upto] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_BRIDGE_CONTINUOUS THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    EXISTS_TAC `drop(iterated_partial (CONS (ns_st_index k) (MAP ns_st_index l))
                     (g:real^(3,1)finite_sum->real^1) (pastecart x (lift t)))` THEN
    MATCH_MP_TAC NS_BRIDGE_HAS_PARTIAL THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_STRIP_IN THEN EXISTS_TAC `tmax:real` THEN ASM_REWRITE_TAC[]]);;

let NS_BRIDGE_SMOOTH = prove
 (`!s (g:real^(3,1)finite_sum->real^1).
     open s /\ smooth_map_on s g /\ {z | &0 <= drop(sndcart z)} SUBSET s ==> ns_smooth (ns_curry_scalar g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_smooth] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_BRIDGE_CONTINUOUS THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    EXISTS_TAC `drop(iterated_partial (CONS (ns_st_index k) (MAP ns_st_index l))
                     (g:real^(3,1)finite_sum->real^1) (pastecart x (lift t)))` THEN
    MATCH_MP_TAC NS_BRIDGE_HAS_PARTIAL THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_HALFSPACE_IN THEN ASM_REWRITE_TAC[]]);;

let NS_BRIDGE_SMOOTH_FIELD = prove
 (`!s (u:real^(3,1)finite_sum->real^3).
     open s /\ smooth_map_on s u /\ {z | &0 <= drop(sndcart z)} SUBSET s ==> ns_smooth_field (ns_curry u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_smooth_field; NS_BRIDGE_COMPONENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BRIDGE_SMOOTH THEN
  EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_SIMP_TAC[NS_SMOOTH_MAP_ON_LIFT_COMPONENT]);;

(* ========================================================================= *)
(* Part 3: the classical Navier-Stokes equations from the space-time ones.  *)
(* ========================================================================= *)

let NS_BRIDGE_PARTIAL_SCALAR = prove
 (`!s (p:real^(3,1)finite_sum->real^1) k x t.
     open s /\ smooth_map_on s p /\ k <= 3 /\ pastecart x (lift t) IN s /\ &0 <= t
     ==> ns_partial k (ns_curry_scalar p) x t =
         drop(partial_derivative (ns_st_index k) p (pastecart x (lift t)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:real^(3,1)finite_sum->bool`; `p:real^(3,1)finite_sum->real^1`;
                `[k:num]`; `x:real^3`; `t:real`] NS_BRIDGE_ITER_PARTIAL) THEN
  ASM_SIMP_TAC[ALL; ns_iter_partial; MAP; iterated_partial]);;

let NS_BRIDGE_PARTIAL_COMPONENT = prove
 (`!s (u:real^(3,1)finite_sum->real^N) i k x t.
     open s /\ smooth_map_on s u /\ k <= 3 /\ pastecart x (lift t) IN s /\ &0 <= t
     ==> ns_partial k (ns_curry_scalar (\z. lift(u z$i))) x t =
         partial_derivative (ns_st_index k) u (pastecart x (lift t))$i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                 `\z. lift((u:real^(3,1)finite_sum->real^N) z$i)`;
                 `k:num`; `x:real^3`; `t:real`] NS_BRIDGE_PARTIAL_SCALAR) THEN
  ASM_SIMP_TAC[NS_SMOOTH_MAP_ON_LIFT_COMPONENT] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(u:real^(3,1)finite_sum->real^N) differentiable (at (pastecart x (lift t)))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT; LIFT_DROP]);;

let NS_BRIDGE_PARTIAL2_COMPONENT = prove
 (`!s (u:real^(3,1)finite_sum->real^N) i j k x t.
     open s /\ smooth_map_on s u /\ j <= 3 /\ k <= 3 /\ pastecart x (lift t) IN s /\ &0 <= t
     ==> ns_partial j (ns_partial k (ns_curry_scalar (\z. lift(u z$i)))) x t =
         partial_derivative (ns_st_index j) (partial_derivative (ns_st_index k) u)
           (pastecart x (lift t))$i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                 `\z. lift((u:real^(3,1)finite_sum->real^N) z$i)`;
                 `[j:num; k]`; `x:real^3`; `t:real`] NS_BRIDGE_ITER_PARTIAL) THEN
  ASM_SIMP_TAC[NS_SMOOTH_MAP_ON_LIFT_COMPONENT; ALL; ns_iter_partial; MAP; iterated_partial] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `partial_derivative (ns_st_index j)
      (partial_derivative (ns_st_index k) (\z. lift((u:real^(3,1)finite_sum->real^N) z$i)))
      (pastecart x (lift t)) =
    partial_derivative (ns_st_index j)
      (\y. lift(partial_derivative (ns_st_index k) u y$i)) (pastecart x (lift t))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_COMPONENT THEN
    ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative (ns_st_index k) (u:real^(3,1)finite_sum->real^N)
                  differentiable (at (pastecart x (lift t)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_st_index j`; `i:num`;
                 `partial_derivative (ns_st_index k) (u:real^(3,1)finite_sum->real^N)`;
                 `pastecart (x:real^3) (lift t)`] PARTIAL_DERIVATIVE_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_DROP]);;

let NS_RESIDUAL_COMPONENT = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) z i.
     1 <= i /\ i <= 3
     ==> ns_residual nu u p z$i =
         partial_derivative 4 u z$i +
         sum(1..3) (\j. u z$j * partial_derivative j u z$i) -
         nu * sum(1..3) (\j. partial_derivative j (partial_derivative j u) z$i) +
         drop(partial_derivative i p z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_residual; ns_laplacian; ns_grad; VECTOR_ADD_COMPONENT;
              VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; VSUM_COMPONENT] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_3]);;

let NS_BRIDGE_EQUATIONS = prove
 (`!s nu tmax (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) (f:real^(3,1)finite_sum->real^3).
     open s /\ {z | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} SUBSET s /\
     smooth_map_on s u /\ smooth_map_on s p /\
     (!z. z IN s ==> ns_residual nu u p z = f z /\ ns_div u z = &0)
     ==> ns_equations_upto nu tmax (ns_curry f) (ns_curry u) (ns_curry_scalar p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_equations_upto; NS_BRIDGE_COMPONENT] THEN
  X_GEN_TAC `x:real^3` THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `pastecart (x:real^3) (lift t) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_STRIP_IN THEN EXISTS_TAC `tmax:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_residual nu u p (pastecart x (lift t)) =
    (f:real^(3,1)finite_sum->real^3) (pastecart x (lift t)) /\
    ns_div u (pastecart x (lift t)) = &0`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i k. k <= 3
          ==> ns_partial k (ns_curry_scalar (\z. lift((u:real^(3,1)finite_sum->real^3) z$i))) x t =
              partial_derivative (ns_st_index k) u (pastecart x (lift t))$i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BRIDGE_PARTIAL_COMPONENT THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. j <= 3
          ==> ns_partial j (ns_partial j
                (ns_curry_scalar (\z. lift((u:real^(3,1)finite_sum->real^3) z$i)))) x t =
              partial_derivative (ns_st_index j) (partial_derivative (ns_st_index j) u)
                (pastecart x (lift t))$i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BRIDGE_PARTIAL2_COMPONENT THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `sum(1..3) (\j. ns_curry (u:real^(3,1)finite_sum->real^3) x t$j *
                     ns_partial j (ns_curry_scalar (\z. lift(u z$i))) x t) =
      sum(1..3) (\j. u(pastecart x (lift t))$j *
                     partial_derivative j u (pastecart x (lift t))$i)`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[NS_ST_INDEX_SPACE] THEN REWRITE_TAC[ns_curry];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sum(1..3) (\j. ns_partial j (ns_partial j
          (ns_curry_scalar (\z. lift((u:real^(3,1)finite_sum->real^3) z$i)))) x t) =
      sum(1..3) (\j. partial_derivative j (partial_derivative j u) (pastecart x (lift t))$i)`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[NS_ST_INDEX_SPACE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_partial 0 (ns_curry_scalar (\z. lift((u:real^(3,1)finite_sum->real^3) z$i))) x t =
      partial_derivative 4 u (pastecart x (lift t))$i`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[LE_0] THEN REWRITE_TAC[NS_ST_INDEX_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_partial i (ns_curry_scalar (p:real^(3,1)finite_sum->real^1)) x t =
      drop(partial_derivative i p (pastecart x (lift t)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [MP_TAC(SPECL [`s:real^(3,1)finite_sum->bool`; `p:real^(3,1)finite_sum->real^1`;
                    `i:num`; `x:real^3`; `t:real`] NS_BRIDGE_PARTIAL_SCALAR) THEN
      ASM_SIMP_TAC[NS_ST_INDEX_SPACE];
      ALL_TAC] THEN
    MP_TAC(SPECL [`nu:real`; `u:real^(3,1)finite_sum->real^3`;
                  `p:real^(3,1)finite_sum->real^1`; `pastecart (x:real^3) (lift t)`;
                  `i:num`] NS_RESIDUAL_COMPONENT) THEN
    ASM_REWRITE_TAC[ns_curry] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN
     `sum(1..3) (\i. ns_partial i
          (ns_curry_scalar (\z. lift((u:real^(3,1)finite_sum->real^3) z$i))) x t) =
      ns_div u (pastecart x (lift t))`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[ns_div] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[NS_ST_INDEX_SPACE]]);;

(* ========================================================================= *)
(* Part 4: iterated partials vanish where the map vanishes on an open set,  *)
(* and inherit translation invariance (periodicity).                        *)
(* ========================================================================= *)

let ITERATED_PARTIAL_VANISH_OPEN = prove
 (`!l (g:real^M->real^N) w.
     open w /\ (!z. z IN w ==> g z = vec 0)
     ==> !z. z IN w ==> iterated_partial l g z = vec 0`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THENL
   [MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `partial_derivative h (\z:real^M. vec 0:real^N) z` THEN CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `w:real^M->bool` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]]]);;

let FRECHET_DERIVATIVE_PERIODIC = prove
 (`!(g:real^M->real^N) c z.
     (!y. g(y + c) = g y)
     ==> frechet_derivative g (at (z + c)) = frechet_derivative g (at z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[frechet_derivative] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g':real^M->real^N` THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`g:real^M->real^N`; `g':real^M->real^N`; `c:real^M`; `z:real^M`]
      HAS_DERIVATIVE_TRANSLATION) THEN
    ASM_REWRITE_TAC[ETA_AX];
    SUBGOAL_THEN `!y:real^M. (g:real^M->real^N)(y + --c) = g y` ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `y + --c:real^M`) THEN
      REWRITE_TAC[VECTOR_ARITH `(y + --c) + c:real^N = y`] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`g:real^M->real^N`; `g':real^M->real^N`; `--c:real^M`; `z + c:real^M`]
      HAS_DERIVATIVE_TRANSLATION) THEN
    ASM_REWRITE_TAC[VECTOR_ARITH `(z + c) + --c:real^N = z`; ETA_AX]]);;

let ITERATED_PARTIAL_PERIODIC = prove
 (`!l (g:real^M->real^N) c.
     (!z. g(z + c) = g z) ==> !z. iterated_partial l g (z + c) = iterated_partial l g z`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[partial_derivative] THEN AP_THM_TAC THEN
  MATCH_MP_TAC FRECHET_DERIVATIVE_PERIODIC THEN ASM_MESON_TAC[]);;

let PERIODIC_INTEGER_MULTIPLE = prove
 (`!(g:real^M->real^N) c.
     (!z. g(z + c) = g z) ==> !a z. integer a ==> g(z + a % c) = g z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!m z. (g:real^M->real^N)(z + &m % c) = g z` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC; VECTOR_ADD_RDISTRIB; VECTOR_MUL_LID;
                    VECTOR_ADD_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGER_CASES] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `z + --(&n) % c:real^M`]) THEN
  REWRITE_TAC[VECTOR_ARITH `(z + --a % c) + a % c:real^N = z`] THEN MESON_TAC[]);;

(* ========================================================================= *)
(* Part 5: space periodicity and reduction to the unit cube, open sets of   *)
(* space-time, and bounds for continuous maps vanishing for large time.     *)
(* ========================================================================= *)

let NS_ST_PASTECART_TRANSLATE = prove
 (`!k (x:real^3) s (y:real^1).
     1 <= k /\ k <= 3
     ==> pastecart (x + s % basis k) y = pastecart x y + s % basis k`,
  SIMP_TAC[NS_ST_BASIS_SPACE; GSYM PASTECART_CMUL; PASTECART_ADD;
           VECTOR_MUL_RZERO; VECTOR_ADD_RID]);;

let NS_PERIODIC_HYP = prove
 (`!(g:real^(3,1)finite_sum->real^N).
     (!z j. 1 <= j /\ j <= 3 ==> g(pastecart (fstcart z + basis j) (sndcart z)) = g z)
     ==> !z j. 1 <= j /\ j <= 3 ==> g(z + basis j) = g z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `z + basis j:real^(3,1)finite_sum = pastecart (fstcart z + basis j) (sndcart z)`
    SUBST1_TAC THENL
   [ASM_SIMP_TAC[PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART; FSTCART_ADD;
                 SNDCART_ADD; NS_ST_BASIS_SPACE; VECTOR_ADD_RID];
    ASM_SIMP_TAC[]]);;

let NS_PERIODIC_STEP = prove
 (`!(h:real^(3,1)finite_sum->real^N) a j (x:real^3) y.
     (!z j. 1 <= j /\ j <= 3 ==> h(z + basis j) = h z) /\
     integer a /\ 1 <= j /\ j <= 3
     ==> h(pastecart (x + a % basis j) y) = h(pastecart x y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_ST_PASTECART_TRANSLATE] THEN
  SUBGOAL_THEN `!z. (h:real^(3,1)finite_sum->real^N)(z + basis j) = h z` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[PERIODIC_INTEGER_MULTIPLE]);;

let NS_PERIODIC_FRAC = prove
 (`!(h:real^(3,1)finite_sum->real^N).
     (!z j. 1 <= j /\ j <= 3 ==> h(z + basis j) = h z)
     ==> !x y. h(pastecart x y) = h(pastecart ((lambda j. frac(x$j)):real^3) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((lambda j. frac(x$j)):real^3) =
    ((x + (--floor(x$1)) % basis 1) + (--floor(x$2)) % basis 2) + (--floor(x$3)) % basis 3`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT;
             VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH; FRAC_FLOOR] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[NS_PERIODIC_STEP; INTEGER_NEG; FLOOR; ARITH]]);;

let NS_FRAC_IN_UNIT = prove
 (`!x:real^3. ((lambda j. frac(x$j)):real^3) IN interval[vec 0,vec 1]`,
  SIMP_TAC[IN_INTERVAL; LAMBDA_BETA; VEC_COMPONENT; DIMINDEX_3] THEN
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `(x:real^3)$i` FLOOR) THEN
  REWRITE_TAC[FRAC_FLOOR] THEN REAL_ARITH_TAC);;

let NS_OPEN_TIME_GT = prove
 (`!a. open {z:real^(3,1)finite_sum | a < drop(sndcart z)}`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`sndcart:real^(3,1)finite_sum->real^1`; `{y:real^1 | y$1 > a}`]
    CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM; drop; real_gt] THEN
  DISCH_THEN MATCH_MP_TAC THEN MESON_TAC[LINEAR_CONTINUOUS_AT; LINEAR_SNDCART]);;

let NS_OPEN_SPACE_NOTIN = prove
 (`!c:real^3->bool. closed c ==> open {z:real^(3,1)finite_sum | ~(fstcart z IN c)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`fstcart:real^(3,1)finite_sum->real^3`; `(:real^3) DIFF c`]
    CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MESON_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART];
    ASM_REWRITE_TAC[GSYM closed]]);;

let CONTINUOUS_COMPACT_NORM_BOUND = prove
 (`!(h:real^M->real^N) s.
     h continuous_on s /\ compact s ==> ?b. &0 < b /\ !w. w IN s ==> norm(h w) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real^M->real^N`; `s:real^M->bool`] COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE]);;

(* ========================================================================= *)
(* Part 6: decay bounds and the force-decay conditions (5) and (9) for     *)
(* smooth forces supported in bounded time (and compact space).            *)
(* ========================================================================= *)

let NS_PERIODIC_DECAY_BOUND = prove
 (`!(h:real^(3,1)finite_sum->real^1) n.
     h continuous_on (:real^(3,1)finite_sum) /\
     (!z j. 1 <= j /\ j <= 3 ==> h(z + basis j) = h z) /\
     (!z. &2 < drop(sndcart z) ==> h z = vec 0)
     ==> ?C. !x t. &0 <= t
                   ==> abs(drop(h(pastecart x (lift t)))) <= C / (&1 + abs t) pow n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real^(3,1)finite_sum->real^1`;
                 `interval[vec 0:real^3,vec 1] PCROSS interval[lift(&0),lift(&2)]`]
    CONTINUOUS_COMPACT_NORM_BOUND) THEN
  ANTS_TAC THENL
   [SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^(3,1)finite_sum)` THEN ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b * &3 pow n` THEN MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (&1 + abs t) pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  ASM_CASES_TAC `t <= &2` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b * (&1 + abs t) pow n` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      FIRST_ASSUM(MP_TAC o SPEC `x:real^3` o MATCH_MP NS_PERIODIC_FRAC) THEN
      DISCH_THEN(MP_TAC o SPEC `lift t`) THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM NORM_1] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[PASTECART_IN_PCROSS; NS_FRAC_IN_UNIT; IN_INTERVAL_1; LIFT_DROP] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `(h:real^(3,1)finite_sum->real^1) (pastecart x (lift t)) = vec 0`
      SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[DROP_VEC; REAL_ABS_NUM; REAL_MUL_LZERO] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE; REAL_POS]]]);;

let NS_COMPACT_DECAY_BOUND = prove
 (`!(h:real^(3,1)finite_sum->real^1) c n.
     h continuous_on (:real^(3,1)finite_sum) /\ compact c /\
     (!z. ~(fstcart z IN c) \/ &2 < drop(sndcart z) ==> h z = vec 0)
     ==> ?C. !x t. &0 <= t
                   ==> abs(drop(h(pastecart x (lift t)))) <= C / (&1 + norm x + t) pow n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real^(3,1)finite_sum->real^1`;
                 `(c:real^3->bool) PCROSS interval[lift(&0),lift(&2)]`]
    CONTINUOUS_COMPACT_NORM_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^(3,1)finite_sum)` THEN ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b * (&3 + r) pow n` THEN MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (&1 + norm(x:real^3) + t) pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC(ISPEC `x:real^3` NORM_POS_LE) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  ASM_CASES_TAC `(x:real^3) IN c /\ t <= &2` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b * (&1 + norm(x:real^3) + t) pow n` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      REWRITE_TAC[GSYM NORM_1] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[PASTECART_IN_PCROSS; IN_INTERVAL_1; LIFT_DROP];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN
      SUBGOAL_THEN `norm(x:real^3) <= r` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPEC `x:real^3` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `(h:real^(3,1)finite_sum->real^1) (pastecart x (lift t)) = vec 0`
      SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[SNDCART_PASTECART; FSTCART_PASTECART; LIFT_DROP] THEN
      UNDISCH_TAC `~((x:real^3) IN c /\ t <= &2)` THEN MESON_TAC[REAL_NOT_LE];
      REWRITE_TAC[DROP_VEC; REAL_ABS_NUM; REAL_MUL_LZERO] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]]]);;

let NS_FORCE_DECAY_PERIODIC_FROM_SMOOTH = prove
 (`!(g:real^(3,1)finite_sum->real^3).
     smooth_map_on (:real^(3,1)finite_sum) g /\
     (!z j. 1 <= j /\ j <= 3 ==> g(pastecart (fstcart z + basis j) (sndcart z)) = g z) /\
     (!z. &2 <= drop(sndcart z) ==> g z = vec 0)
     ==> ns_force_decay_periodic (ns_curry g)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP NS_PERIODIC_HYP) THEN
  REWRITE_TAC[ns_force_decay_periodic; NS_BRIDGE_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `l:num list`; `n:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`iterated_partial (MAP ns_st_index l) (\z. lift((g:real^(3,1)finite_sum->real^3) z$i))`;
    `n:num`] NS_PERIODIC_DECAY_BOUND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN
      ASM_SIMP_TAC[OPEN_UNIV; NS_SMOOTH_MAP_ON_LIFT_COMPONENT];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`MAP ns_st_index l`;
                     `\z. lift((g:real^(3,1)finite_sum->real^3) z$i)`;
                     `basis j:real^(3,1)finite_sum`] ITERATED_PARTIAL_PERIODIC) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`MAP ns_st_index l`;
                     `\z. lift((g:real^(3,1)finite_sum->real^3) z$i)`;
                     `{z:real^(3,1)finite_sum | &2 < drop(sndcart z)}`]
        ITERATED_PARTIAL_VANISH_OPEN) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[NS_OPEN_TIME_GT] THEN
      X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:real^(3,1)finite_sum->real^3) z = vec 0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        REWRITE_TAC[VEC_COMPONENT; LIFT_NUM]]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(:real^(3,1)finite_sum)`;
                   `\z. lift((g:real^(3,1)finite_sum->real^3) z$i)`;
                   `l:num list`; `x:real^3`; `t:real`] NS_BRIDGE_ITER_PARTIAL) THEN
    ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; NS_SMOOTH_MAP_ON_LIFT_COMPONENT]]);;

let NS_FORCE_DECAY_FROM_SMOOTH_COMPACT = prove
 (`!(g:real^(3,1)finite_sum->real^3) K.
     smooth_map_on (:real^(3,1)finite_sum) g /\ compact K /\
     (!z. ~(fstcart z IN K) \/ &2 <= drop(sndcart z) ==> g z = vec 0)
     ==> ns_force_decay (ns_curry g)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_force_decay; NS_BRIDGE_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `l:num list`; `n:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`iterated_partial (MAP ns_st_index l) (\z. lift((g:real^(3,1)finite_sum->real^3) z$i))`;
    `K:real^3->bool`; `n:num`] NS_COMPACT_DECAY_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN
      ASM_SIMP_TAC[OPEN_UNIV; NS_SMOOTH_MAP_ON_LIFT_COMPONENT];
      MP_TAC(ISPECL [`MAP ns_st_index l`;
                     `\z. lift((g:real^(3,1)finite_sum->real^3) z$i)`;
                     `{z:real^(3,1)finite_sum | ~(fstcart z IN K)} UNION
                      {z:real^(3,1)finite_sum | &2 < drop(sndcart z)}`]
        ITERATED_PARTIAL_VANISH_OPEN) THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_UNION THEN
        ASM_SIMP_TAC[NS_OPEN_TIME_GT; NS_OPEN_SPACE_NOTIN; COMPACT_IMP_CLOSED];
        X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(g:real^(3,1)finite_sum->real^3) z = vec 0` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
          MESON_TAC[REAL_LT_IMP_LE];
          REWRITE_TAC[VEC_COMPONENT; LIFT_NUM]]]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(:real^(3,1)finite_sum)`;
                   `\z. lift((g:real^(3,1)finite_sum->real^3) z$i)`;
                   `l:num list`; `x:real^3`; `t:real`] NS_BRIDGE_ITER_PARTIAL) THEN
    ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; NS_SMOOTH_MAP_ON_LIFT_COMPONENT]]);;

