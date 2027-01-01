(* ========================================================================= *)
(* Affine scaling and spatial periodization of Navier-Stokes blowup         *)
(* candidates (unit ns_scaling).                                            *)
(*                                                                           *)
(* Space-time points are z = pastecart x (lift t) : real^(3,1)finite_sum,    *)
(* coordinates 1, 2, 3 are space and 4 is time.  The affine map             *)
(* ns_affine_map b c d sends (x,t) to (b x, c t + d); ns_periodize u         *)
(* evaluates u at the representative of x in the cube [-1/2,1/2)^3.         *)
(* ========================================================================= *)

needs "src/ns_spacetime.ml";;

type_invention_error := true;;

let ns_affine_map = new_definition
 `ns_affine_map b c d (z:real^(3,1)finite_sum) =
    pastecart (b % fstcart z) (lift(c * drop(sndcart z) + d))`;;

let ns_periodize = new_definition
 `ns_periodize (u:real^(3,1)finite_sum->real^N) (z:real^(3,1)finite_sum) =
    u(pastecart ((lambda i. fstcart z$i - floor(fstcart z$i + &1 / &2)):real^3) (sndcart z))`;;

(* ------------------------------------------------------------------------- *)
(* Basis vectors of space-time as pastecarts.                                *)
(* ------------------------------------------------------------------------- *)

let NS_SCALING_BASIS_SPACE = prove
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

let NS_SCALING_BASIS_TIME = prove
 (`fstcart(basis 4:real^(3,1)finite_sum) = vec 0 /\
   sndcart(basis 4:real^(3,1)finite_sum) = lift(&1)`,
  SIMP_TAC[CART_EQ; DIMINDEX_3; DIMINDEX_1; FSTCART_COMPONENT; SNDCART_COMPONENT;
           VEC_COMPONENT; FORALL_1; GSYM drop; LIFT_DROP] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BASIS_COMPONENT; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1;
               ARITH_RULE `i <= 3 ==> i <= 4`; ARITH] THEN
  ASM_ARITH_TAC);;

let NS_SCALING_BASIS_PASTECART = prove
 (`(!k. 1 <= k /\ k <= 3
        ==> basis k:real^(3,1)finite_sum = pastecart (basis k) (vec 0)) /\
   basis 4:real^(3,1)finite_sum = pastecart (vec 0) (lift(&1))`,
  SIMP_TAC[PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART;
           NS_SCALING_BASIS_SPACE; NS_SCALING_BASIS_TIME]);;

(* ------------------------------------------------------------------------- *)
(* The affine map: its linear part, derivative and partial derivatives of   *)
(* compositions with it.                                                     *)
(* ------------------------------------------------------------------------- *)

let NS_AFFINE_MAP_ALT = prove
 (`!b c d (z:real^(3,1)finite_sum).
      ns_affine_map b c d z =
      pastecart (b % fstcart z) (c % sndcart z) + pastecart (vec 0) (lift d)`,
  REWRITE_TAC[ns_affine_map; PASTECART_ADD; VECTOR_ADD_RID] THEN
  REWRITE_TAC[LIFT_ADD; LIFT_CMUL; LIFT_DROP]);;

let NS_AFFINE_LINEAR_PART = prove
 (`!b c. linear (\h:real^(3,1)finite_sum. pastecart (b % fstcart h) (c % sndcart h))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC LINEAR_PASTECART THEN CONJ_TAC THEN
  MATCH_MP_TAC LINEAR_COMPOSE_CMUL THEN
  REWRITE_TAC[LINEAR_FSTCART; LINEAR_SNDCART]);;

let NS_AFFINE_MAP_HAS_DERIVATIVE = prove
 (`!b c d (z:real^(3,1)finite_sum).
      (ns_affine_map b c d has_derivative
       (\h. pastecart (b % fstcart h) (c % sndcart h))) (at z)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`\h:real^(3,1)finite_sum. pastecart (b % fstcart h) (c % sndcart h)`;
    `\h:real^(3,1)finite_sum. pastecart (b % fstcart h) (c % sndcart h)`;
    `\h:real^(3,1)finite_sum. pastecart (vec 0:real^3) (lift d)`;
    `\h:real^(3,1)finite_sum. vec 0:real^(3,1)finite_sum`;
    `at (z:real^(3,1)finite_sum)`] HAS_DERIVATIVE_ADD) THEN
  REWRITE_TAC[HAS_DERIVATIVE_CONST; VECTOR_ADD_RID] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[NS_AFFINE_LINEAR_PART];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; NS_AFFINE_MAP_ALT]);;

let NS_AFFINE_MAP_DIFFERENTIABLE = prove
 (`!b c d (z:real^(3,1)finite_sum). ns_affine_map b c d differentiable (at z)`,
  REWRITE_TAC[differentiable] THEN MESON_TAC[NS_AFFINE_MAP_HAS_DERIVATIVE]);;

let NS_AFFINE_MAP_CONTINUOUS = prove
 (`!b c d (z:real^(3,1)finite_sum). ns_affine_map b c d continuous (at z)`,
  SIMP_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_AT; NS_AFFINE_MAP_DIFFERENTIABLE]);;

let NS_AFFINE_BASIS_IMAGE = prove
 (`!b c i. 1 <= i /\ i <= 4
           ==> pastecart (b % fstcart(basis i:real^(3,1)finite_sum))
                         (c % sndcart(basis i:real^(3,1)finite_sum)) =
               (if i = 4 then c else b) % basis i`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = 4` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[NS_SCALING_BASIS_PASTECART; FSTCART_PASTECART; SNDCART_PASTECART;
                GSYM PASTECART_CMUL; VECTOR_MUL_RZERO];
    SUBGOAL_THEN `i <= 3` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_SCALING_BASIS_PASTECART; FSTCART_PASTECART; SNDCART_PASTECART;
                 GSYM PASTECART_CMUL; VECTOR_MUL_RZERO]]);;

let NS_AFFINE_COMPOSE_DIFFERENTIABLE = prove
 (`!(u:real^(3,1)finite_sum->real^N) b c d z.
      u differentiable (at (ns_affine_map b c d z))
      ==> (\z. u(ns_affine_map b c d z)) differentiable (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. (u:real^(3,1)finite_sum->real^N)(ns_affine_map b c d z)) =
                u o ns_affine_map b c d` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
  ASM_REWRITE_TAC[NS_AFFINE_MAP_DIFFERENTIABLE]);;

let PARTIAL_DERIVATIVE_NS_AFFINE = prove
 (`!(u:real^(3,1)finite_sum->real^N) b c d z i.
      u differentiable (at (ns_affine_map b c d z)) /\ 1 <= i /\ i <= 4
      ==> partial_derivative i (\z. u(ns_affine_map b c d z)) z =
          (if i = 4 then c else b) % partial_derivative i u (ns_affine_map b c d z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. (u:real^(3,1)finite_sum->real^N)(ns_affine_map b c d z)) =
                u o ns_affine_map b c d` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `ns_affine_map b c d`; `u:real^(3,1)finite_sum->real^N`;
                 `z:real^(3,1)finite_sum`] PARTIAL_DERIVATIVE_CHAIN) THEN
  ASM_REWRITE_TAC[NS_AFFINE_MAP_DIFFERENTIABLE] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`i:num`; `ns_affine_map b c d`;
                 `\h:real^(3,1)finite_sum. pastecart (b % fstcart h) (c % sndcart h)`;
                 `z:real^(3,1)finite_sum`] PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  REWRITE_TAC[NS_AFFINE_MAP_HAS_DERIVATIVE] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NS_AFFINE_BASIS_IMAGE] THEN
  REWRITE_TAC[partial_derivative] THEN
  MATCH_MP_TAC LINEAR_CMUL THEN
  MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]);;

let PARTIAL_DERIVATIVE_NS_AFFINE_CMUL = prove
 (`!(u:real^(3,1)finite_sum->real^N) k b c d z i.
      u differentiable (at (ns_affine_map b c d z)) /\ 1 <= i /\ i <= 4
      ==> partial_derivative i (\z. k % u(ns_affine_map b c d z)) z =
          (k * (if i = 4 then c else b)) %
          partial_derivative i u (ns_affine_map b c d z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`i:num`; `k:real`;
                 `\z. (u:real^(3,1)finite_sum->real^N)(ns_affine_map b c d z)`;
                 `z:real^(3,1)finite_sum`] PARTIAL_DERIVATIVE_CMUL) THEN
  ASM_SIMP_TAC[NS_AFFINE_COMPOSE_DIFFERENTIABLE] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_NS_AFFINE; VECTOR_MUL_ASSOC]);;

let NS_AFFINE_PREIMAGE_OPEN = prove
 (`!b c d s. open s ==> open {z:real^(3,1)finite_sum | ns_affine_map b c d z IN s}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_REWRITE_TAC[ETA_AX; NS_AFFINE_MAP_CONTINUOUS]);;

let PARTIAL_DERIVATIVE2_NS_AFFINE_CMUL = prove
 (`!(u:real^(3,1)finite_sum->real^N) s k b c d z i j.
      open s /\ smooth_map_on s u /\ ns_affine_map b c d z IN s /\
      1 <= i /\ i <= 4 /\ 1 <= j /\ j <= 4
      ==> partial_derivative i
            (partial_derivative j (\z. k % u(ns_affine_map b c d z))) z =
          ((k * (if j = 4 then c else b)) * (if i = 4 then c else b)) %
          partial_derivative i (partial_derivative j u) (ns_affine_map b c d z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`i:num`;
    `partial_derivative j (\z. (k:real) % (u:real^(3,1)finite_sum->real^N)
                                           (ns_affine_map b c d z))`;
    `\y. ((k:real) * (if j = 4 then (c:real) else b)) %
         partial_derivative j (u:real^(3,1)finite_sum->real^N) (ns_affine_map b c d y)`;
    `{y:real^(3,1)finite_sum | ns_affine_map b c d y IN s}`;
    `z:real^(3,1)finite_sum`] PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_AFFINE_PREIMAGE_OPEN; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_NS_AFFINE_CMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`partial_derivative j (u:real^(3,1)finite_sum->real^N)`;
                 `(k:real) * (if j = 4 then (c:real) else b)`;
                 `b:real`; `c:real`; `d:real`; `z:real^(3,1)finite_sum`; `i:num`]
         PARTIAL_DERIVATIVE_NS_AFFINE_CMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* Scaling congruences for the operators of ns_spacetime: if the partial    *)
(* derivatives of two fields are proportional, so are the operators.        *)
(* ------------------------------------------------------------------------- *)

let NS_LAPLACIAN_SCALE = prove
 (`!(u:real^(3,1)finite_sum->real^N) u' z z' k.
      (!j. 1 <= j /\ j <= 3
           ==> partial_derivative j (partial_derivative j u) z =
               k % partial_derivative j (partial_derivative j u') z')
      ==> ns_laplacian u z = k % ns_laplacian u' z'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_laplacian; GSYM VSUM_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN ASM_SIMP_TAC[]);;

let NS_GRAD_SCALE = prove
 (`!(p:real^(3,1)finite_sum->real^1) p' z z' k.
      (!i. 1 <= i /\ i <= 3
           ==> partial_derivative i p z = k % partial_derivative i p' z')
      ==> ns_grad p z = k % ns_grad p' z'`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[ns_grad; CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT; DIMINDEX_3] THEN
  ASM_SIMP_TAC[DROP_CMUL]);;

let NS_DIV_SCALE = prove
 (`!(u:real^(3,1)finite_sum->real^3) u' z z' k.
      (!i. 1 <= i /\ i <= 3
           ==> partial_derivative i u z = k % partial_derivative i u' z')
      ==> ns_div u z = k * ns_div u' z'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_div; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[VECTOR_MUL_COMPONENT]);;

let NS_RESIDUAL_SCALE = prove
 (`!nu nu' (u:real^(3,1)finite_sum->real^3) u'
    (p:real^(3,1)finite_sum->real^1) p' z z' k.
      partial_derivative 4 u z = k % partial_derivative 4 u' z' /\
      (!j. 1 <= j /\ j <= 3
           ==> u z$j % partial_derivative j u z =
               k % (u' z'$j % partial_derivative j u' z')) /\
      nu % ns_laplacian u z = k % (nu' % ns_laplacian u' z') /\
      ns_grad p z = k % ns_grad p' z'
      ==> ns_residual nu u p z = k % ns_residual nu' u' p' z'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_residual] THEN
  SUBGOAL_THEN
   `vsum(1..3) (\j. (u:real^(3,1)finite_sum->real^3) z$j % partial_derivative j u z) =
    k % vsum(1..3) (\j. (u':real^(3,1)finite_sum->real^3) z'$j %
                        partial_derivative j u' z')`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VSUM_LMUL] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Target: the residual and the divergence of an affinely rescaled field.   *)
(* ------------------------------------------------------------------------- *)

let NS_RESIDUAL_AFFINE = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) s b c d z.
     open s /\ smooth_map_on s u /\ smooth_map_on s p /\ &0 < b /\ &0 < c /\
     ns_affine_map b c d z IN s
     ==> ns_residual (nu * c / b pow 2) (\z. (c / b) % u(ns_affine_map b c d z))
                     (\z. (c pow 2 / b pow 2) % p(ns_affine_map b c d z)) z =
         (c pow 2 / b) % ns_residual nu u p (ns_affine_map b c d z) /\
         ns_div (\z. (c / b) % u(ns_affine_map b c d z)) z = c * ns_div u (ns_affine_map b c d z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u:real^(3,1)finite_sum->real^3) differentiable (at (ns_affine_map b c d z)) /\
    (p:real^(3,1)finite_sum->real^1) differentiable (at (ns_affine_map b c d z))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> partial_derivative i
              (\z. (c / b) % (u:real^(3,1)finite_sum->real^3)(ns_affine_map b c d z)) z =
            c % partial_derivative i u (ns_affine_map b c d z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[PARTIAL_DERIVATIVE_NS_AFFINE_CMUL; ARITH_RULE `i <= 3 ==> i <= 4`;
                 ARITH_RULE `i <= 3 ==> ~(i = 4)`] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_RESIDUAL_SCALE THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[PARTIAL_DERIVATIVE_NS_AFFINE_CMUL; ARITH] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VECTOR_MUL_COMPONENT; VECTOR_MUL_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD;
      SUBGOAL_THEN
       `ns_laplacian (\z. (c / b) % (u:real^(3,1)finite_sum->real^3)
                                     (ns_affine_map b c d z)) z =
        (c * b) % ns_laplacian u (ns_affine_map b c d z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC NS_LAPLACIAN_SCALE THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `s:real^(3,1)finite_sum->bool`;
                       `(c:real) / b`; `b:real`; `c:real`; `d:real`;
                       `z:real^(3,1)finite_sum`; `j:num`; `j:num`]
               PARTIAL_DERIVATIVE2_NS_AFFINE_CMUL) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
        SUBGOAL_THEN `~(j = 4)` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD;
        REWRITE_TAC[VECTOR_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD];
      MATCH_MP_TAC NS_GRAD_SCALE THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[PARTIAL_DERIVATIVE_NS_AFFINE_CMUL; ARITH_RULE `i <= 3 ==> i <= 4`;
                   ARITH_RULE `i <= 3 ==> ~(i = 4)`] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD];
    MATCH_MP_TAC NS_DIV_SCALE THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Elementary facts for the affine rescaling of a blowup candidate.          *)
(* ------------------------------------------------------------------------- *)

let NS_AFFINE_SPACE = prove
 (`!b c d (z:real^(3,1)finite_sum). fstcart(ns_affine_map b c d z) = b % fstcart z`,
  REWRITE_TAC[ns_affine_map; FSTCART_PASTECART]);;

let NS_AFFINE_TIME = prove
 (`!b c d (z:real^(3,1)finite_sum).
      drop(sndcart(ns_affine_map b c d z)) = c * drop(sndcart z) + d`,
  REWRITE_TAC[ns_affine_map; SNDCART_PASTECART; LIFT_DROP]);;

let NS_AFFINE_TIME_FACTS = prove
 (`!c t. &1 <= c
         ==> (c * t + (&1 - c) < &1 <=> t < &1) /\
             (t <= &0 ==> c * t + (&1 - c) <= &0) /\
             (&2 <= t ==> &2 <= c * t + (&1 - c))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:real`; `t - &1`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`c:real`; `&1 - t`] REAL_LT_MUL) THEN
  MP_TAC(SPECL [`c:real`; `--t`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`c:real`; `t - &2`] REAL_LE_MUL) THEN
  REWRITE_TAC[REAL_SUB_LDISTRIB; REAL_MUL_RNEG; REAL_MUL_RID] THEN
  ASM_REAL_ARITH_TAC);;

let NS_TIME_LT_OPEN = prove
 (`!a. open {z:real^(3,1)finite_sum | drop(sndcart z) < a}`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`sndcart:real^(3,1)finite_sum->real^1`; `{y:real^1 | y$1 < a}`]
         CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; IN_ELIM_THM; drop] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[LINEAR_SNDCART]);;

let NS_IMAGE_SCALING_MEM = prove
 (`!b (s:real^N->bool) x.
      &0 < b ==> (x IN IMAGE (\x. inv b % x) s <=> b % x IN s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:real^N` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID];
    DISCH_TAC THEN EXISTS_TAC `b % x:real^N` THEN
    ASM_REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID]]);;

let NS_AFFINE_MAP_SMOOTH = prove
 (`!b c d (s:real^(3,1)finite_sum->bool).
      open s ==> smooth_map_on s (ns_affine_map b c d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_affine_map b c d =
    (\z. (\h:real^(3,1)finite_sum. pastecart (b % fstcart h) (c % sndcart h)) z +
         (\h:real^(3,1)finite_sum. pastecart (vec 0:real^3) (lift d)) z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; NS_AFFINE_MAP_ALT]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
  ASM_REWRITE_TAC[NS_AFFINE_LINEAR_PART]);;

let NS_AFFINE_SMOOTH_CMUL = prove
 (`!(u:real^(3,1)finite_sum->real^N) s t k b c d.
      open s /\ open t /\ (!z. z IN s ==> ns_affine_map b c d z IN t) /\
      smooth_map_on t u
      ==> smooth_map_on s (\z. k % u(ns_affine_map b c d z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\z. (u:real^(3,1)finite_sum->real^N)(ns_affine_map b c d z)) =
                u o ns_affine_map b c d` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `t:real^(3,1)finite_sum->bool` THEN
  ASM_SIMP_TAC[NS_AFFINE_MAP_SMOOTH] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]);;

(* The inverse of the affine map with d = 1 - c on the half space t < 1.    *)
let NS_AFFINE_MAP_ONTO = prove
 (`!b c (w:real^(3,1)finite_sum).
      &0 < b /\ &0 < c
      ==> ns_affine_map b c (&1 - c)
            (pastecart (inv b % fstcart w) (lift((drop(sndcart w) - (&1 - c)) / c))) = w /\
          (drop(sndcart(pastecart (inv b % fstcart w)
                          (lift((drop(sndcart w) - (&1 - c)) / c)):real^(3,1)finite_sum)) < &1
           <=> drop(sndcart w) < &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_affine_map; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; VECTOR_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ;
               REAL_DIV_LMUL; VECTOR_MUL_LID] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `(x - (&1 - c)) + (&1 - c) = x`; LIFT_DROP; PASTECART_FST_SND];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Target: affine rescaling of a blowup candidate.                           *)
(* ------------------------------------------------------------------------- *)

let NS_CANDIDATE_AFFINE = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) (f:real^(3,1)finite_sum->real^3) K b c.
     ns_blowup_candidate nu u p f K /\ &0 < b /\ &1 <= c
     ==> ns_blowup_candidate (nu * c / b pow 2)
           (\z. (c / b) % u(ns_affine_map b c (&1 - c) z))
           (\z. (c pow 2 / b pow 2) % p(ns_affine_map b c (&1 - c) z))
           (\z. (c pow 2 / b) % f(ns_affine_map b c (&1 - c) z))
           (IMAGE (\x. inv b % x) K)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_blowup_candidate] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `open {z:real^(3,1)finite_sum | drop(sndcart z) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[NS_TIME_LT_OPEN]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_SCALING THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_AFFINE_SMOOTH_CMUL THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[NS_AFFINE_TIME; NS_AFFINE_TIME_FACTS];
    MATCH_MP_TAC NS_AFFINE_SMOOTH_CMUL THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[NS_AFFINE_TIME; NS_AFFINE_TIME_FACTS];
    MATCH_MP_TAC NS_AFFINE_SMOOTH_CMUL THEN
    EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    ASM_REWRITE_TAC[IN_UNIV; OPEN_UNIV];
    EXISTS_TAC `(t0 + c - &1) / c` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN
    ASM_SIMP_TAC[NS_IMAGE_SCALING_MEM; REAL_LE_RDIV_EQ] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(u:real^(3,1)finite_sum->real^3)(ns_affine_map b c (&1 - c) z) = vec 0 /\
      (p:real^(3,1)finite_sum->real^1)(ns_affine_map b c (&1 - c) z) = vec 0`
    (fun th -> REWRITE_TAC[th; VECTOR_MUL_RZERO]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NS_AFFINE_TIME; NS_AFFINE_SPACE] THEN
    ASM_SIMP_TAC[NS_AFFINE_TIME_FACTS] THEN
    ASM_MESON_TAC[REAL_ARITH `t * c <= t0 + c - &1 ==> c * t + (&1 - c) <= t0`];
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN
    ASM_SIMP_TAC[NS_IMAGE_SCALING_MEM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:real^(3,1)finite_sum->real^3)(ns_affine_map b c (&1 - c) z) = vec 0`
    (fun th -> REWRITE_TAC[th; VECTOR_MUL_RZERO]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NS_AFFINE_TIME; NS_AFFINE_SPACE] THEN
    ASM_MESON_TAC[NS_AFFINE_TIME_FACTS];
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`nu:real`; `u:real^(3,1)finite_sum->real^3`;
                   `p:real^(3,1)finite_sum->real^1`;
                   `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                   `b:real`; `c:real`; `&1 - c`; `z:real^(3,1)finite_sum`]
           NS_RESIDUAL_AFFINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM; NS_AFFINE_TIME] THEN
      ASM_SIMP_TAC[NS_AFFINE_TIME_FACTS];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    SUBGOAL_THEN
     `ns_residual nu u p (ns_affine_map b c (&1 - c) z) =
      (f:real^(3,1)finite_sum->real^3)(ns_affine_map b c (&1 - c) z) /\
      ns_div u (ns_affine_map b c (&1 - c) z) = &0`
    (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NS_AFFINE_TIME] THEN
    ASM_SIMP_TAC[NS_AFFINE_TIME_FACTS];
    UNDISCH_TAC
     `~bounded (IMAGE (u:real^(3,1)finite_sum->real^3) {z | drop(sndcart z) < &1})` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b / c * B` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
    X_GEN_TAC `w:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`b:real`; `c:real`; `w:real^(3,1)finite_sum`] NS_AFFINE_MAP_ONTO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `pastecart (inv b % fstcart w) (lift((drop(sndcart w) - (&1 - c)) / c)):
      real^(3,1)finite_sum`) THEN
    ASM_REWRITE_TAC[NORM_MUL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `norm((u:real^(3,1)finite_sum->real^3) w) = b / c * (abs(c / b) * norm(u w))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_LT_DIV] THEN
      UNDISCH_TAC `&0 < b` THEN UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_DIV]]]);;

(* ------------------------------------------------------------------------- *)
(* Translations: partial derivatives and the Navier-Stokes operators commute *)
(* with translations (no differentiability needed).                         *)
(* ------------------------------------------------------------------------- *)

let PARTIAL_DERIVATIVE_TRANSLATE = prove
 (`!i (u:real^M->real^N) (w:real^M).
      partial_derivative i (\z. u(z + w)) = \x. partial_derivative i u (x + w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; partial_derivative] THEN
  X_GEN_TAC `x:real^M` THEN AP_THM_TAC THEN
  REWRITE_TAC[frechet_derivative] THEN AP_TERM_TAC THEN ABS_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`\z:real^M. (u:real^M->real^N)(z + w)`; `f':real^M->real^N`;
                   `--w:real^M`; `x + w:real^M`] HAS_DERIVATIVE_TRANSLATION) THEN
    REWRITE_TAC[VECTOR_ARITH `(x + w) + --w:real^M = x`;
                VECTOR_ARITH `(z + --w) + w:real^M = z`; ETA_AX] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_TRANSLATION THEN ASM_REWRITE_TAC[]]);;

let NS_RESIDUAL_TRANSLATE = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) w z.
      ns_residual nu (\z. u(z + w)) (\z. p(z + w)) z = ns_residual nu u p (z + w) /\
      ns_div (\z. u(z + w)) z = ns_div u (z + w)`,
  REWRITE_TAC[ns_residual; ns_div; ns_laplacian; ns_grad; PARTIAL_DERIVATIVE_TRANSLATE]);;

(* The residual and the divergence at z only depend on the fields near z.   *)
let NS_RESIDUAL_LOCAL = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) u' p' s z.
      open s /\ z IN s /\ (!y. y IN s ==> u y = u' y /\ p y = p' y)
      ==> ns_residual nu u p z = ns_residual nu u' p' z /\
          ns_div u z = ns_div u' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i y. y IN s ==> partial_derivative i (u:real^(3,1)finite_sum->real^3) y =
                     partial_derivative i u' y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. partial_derivative i (p:real^(3,1)finite_sum->real^1) z = partial_derivative i p' z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. partial_derivative i (partial_derivative j (u:real^(3,1)finite_sum->real^3)) z =
          partial_derivative i (partial_derivative j u') z`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:real^(3,1)finite_sum->real^3) z = u' z` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ns_residual; ns_div; ns_laplacian; ns_grad]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness is local, and is preserved by translations.                    *)
(* ------------------------------------------------------------------------- *)

let SMOOTH_MAP_ON_LOCAL_EQ = prove
 (`!s (f:real^M->real^N).
      open s /\
      (!x. x IN s ==> ?t g. open t /\ x IN t /\ t SUBSET s /\ smooth_map_on t g /\
                            !y. y IN t ==> f y = g y)
      ==> smooth_map_on s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN X_GEN_TAC `n:num` THEN
  GEN_REWRITE_TAC I
   [MATCH_MP CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN (ASSUME `open (s:real^M->bool)`)] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real^M->bool`
   (X_CHOOSE_THEN `g:real^M->real^N` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `t:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ_OPEN THEN
  EXISTS_TAC `g:real^M->real^N` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[smooth_map_on]) THEN ASM_MESON_TAC[]);;

let SMOOTH_MAP_ON_TRANSLATE = prove
 (`!s t (g:real^M->real^N) w.
      open s /\ open t /\ (!z. z IN s ==> z + w IN t) /\ smooth_map_on t g
      ==> smooth_map_on s (\z. g(z + w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. (g:real^M->real^N)(z + w)) = g o (\z. z + w)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `t:real^M->bool` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; SMOOTH_MAP_ON_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Floors and compact subsets of the open unit cube.                         *)
(* ------------------------------------------------------------------------- *)

let NS_FLOOR_SHIFT_ONE = prove
 (`!x. floor(x + &1) = floor x + &1`,
  GEN_TAC THEN REWRITE_TAC[GSYM FLOOR_UNIQUE] THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN SIMP_TAC[INTEGER_CLOSED] THEN REAL_ARITH_TAC);;

(* Near a point where the rounding floor(x + 1/2) jumps, both candidate     *)
(* representatives are farther than a from 0.                               *)
let NS_FLOOR_NEAR = prove
 (`!a x x0. &0 <= a /\ abs(x - x0) < &1 / &2 - a /\
            ~(floor(x + &1 / &2) = floor(x0 + &1 / &2))
            ==> a < abs(x - floor(x + &1 / &2)) /\
                a < abs(x - floor(x0 + &1 / &2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`floor(x + &1 / &2)`; `floor(x0 + &1 / &2)`] REAL_EQ_INTEGERS) THEN
  REWRITE_TAC[FLOOR] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(CONJUNCT2(SPEC `x + &1 / &2` FLOOR)) THEN
  MP_TAC(CONJUNCT2(SPEC `x0 + &1 / &2` FLOOR)) THEN
  ASM_REAL_ARITH_TAC);;

let NS_COMPACT_COMPONENT_MARGIN = prove
 (`!(s:real^N->bool) i.
      compact s /\ (!x. x IN s ==> abs(x$i) < &1 / &2)
      ==> ?a. &0 <= a /\ a < &1 / &2 /\ !x. x IN s ==> abs(x$i) <= a`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s:real^N->bool = {}` THENL
   [EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (\x:real^N. abs(x$i)) s` COMPACT_ATTAINS_SUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_ABS_COMPONENT THEN
    REWRITE_TAC[CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:real^N` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `abs((y:real^N)$i)` THEN ASM_SIMP_TAC[REAL_ABS_POS]);;

let NS_COMPACT_CUBE_MARGIN = prove
 (`!k:real^3->bool.
      compact k /\ (!x. x IN k ==> !i. 1 <= i /\ i <= 3 ==> abs(x$i) < &1 / &2)
      ==> ?a. &0 <= a /\ a < &1 / &2 /\
              !x. x IN k ==> !i. 1 <= i /\ i <= 3 ==> abs(x$i) <= a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:real^3->bool`; `1`] NS_COMPACT_COMPONENT_MARGIN) THEN
  MP_TAC(ISPECL [`k:real^3->bool`; `2`] NS_COMPACT_COMPONENT_MARGIN) THEN
  MP_TAC(ISPECL [`k:real^3->bool`; `3`] NS_COMPACT_COMPONENT_MARGIN) THEN
  ASM_SIMP_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `a3:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `max a1 (max a2 a3)` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs((x:real^3)$1) <= a1 /\ abs(x$2) <= a2 /\ abs(x$3) <= a3`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 3 <=> i = 1 \/ i = 2 \/ i = 3`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The periodization: translation form, periodicity, local representation.  *)
(* ------------------------------------------------------------------------- *)

let NS_PASTECART_TRANSLATE = prove
 (`!(z:real^(3,1)finite_sum) (v:real^3).
      z + pastecart v (vec 0) = pastecart (fstcart z + v) (sndcart z)`,
  REWRITE_TAC[PASTECART_EQ; FSTCART_ADD; SNDCART_ADD; FSTCART_PASTECART;
              SNDCART_PASTECART; VECTOR_ADD_RID]);;

let NS_SPACE_INVARIANT_TRANSLATE = prove
 (`!s (z:real^(3,1)finite_sum) (v:real^3).
      (!x y t. pastecart x t IN s ==> pastecart y t IN s) /\ z IN s
      ==> z + pastecart v (vec 0) IN s`,
  REWRITE_TAC[NS_PASTECART_TRANSLATE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `fstcart(z:real^(3,1)finite_sum)` THEN
  ASM_REWRITE_TAC[PASTECART_FST_SND]);;

let NS_PERIODIZE_SELF = prove
 (`!(g:real^(3,1)finite_sum->real^N) z.
      ns_periodize g z =
      g(z + pastecart (--((lambda i. floor(fstcart z$i + &1 / &2)):real^3)) (vec 0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_periodize; NS_PASTECART_TRANSLATE] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_ADD_COMPONENT; VECTOR_NEG_COMPONENT;
           DIMINDEX_3] THEN
  REAL_ARITH_TAC);;

let NS_PERIODIZE_PERIODIC = prove
 (`!(g:real^(3,1)finite_sum->real^N) z j.
      1 <= j /\ j <= 3
      ==> ns_periodize g (pastecart (fstcart z + basis j) (sndcart z)) =
          ns_periodize g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_periodize; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VECTOR_ADD_COMPONENT; BASIS_COMPONENT; DIMINDEX_3] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_ADD_RID] THEN
  REWRITE_TAC[REAL_ARITH `(x + &1) + &1 / &2 = (x + &1 / &2) + &1`; NS_FLOOR_SHIFT_ONE] THEN
  REAL_ARITH_TAC);;

let NS_PERIODIZE_CUBE = prove
 (`!(g:real^(3,1)finite_sum->real^N) z.
      (!i. 1 <= i /\ i <= 3 ==> abs(fstcart z$i) < &1 / &2)
      ==> ns_periodize g z = g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_periodize] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `(g:real^(3,1)finite_sum->real^N) (pastecart (fstcart z) (sndcart z))` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[PASTECART_FST_SND]] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `floor(fstcart (z:real^(3,1)finite_sum)$i + &1 / &2) = &0` SUBST1_TAC THENL
   [REWRITE_TAC[FLOOR_EQ_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* Near z0 the periodization is the translate of g by the integer vector    *)
(* rounding fstcart z0, provided g vanishes off k (k inside a cube of       *)
(* half-width a < 1/2) on a set s invariant under spatial changes.          *)
let NS_PERIODIZE_LOCAL = prove
 (`!(g:real^(3,1)finite_sum->real^N) (k:real^3->bool) s a z0 z.
      &0 <= a /\
      (!x. x IN k ==> !i. 1 <= i /\ i <= 3 ==> abs(x$i) <= a) /\
      (!x y t. pastecart x t IN s ==> pastecart y t IN s) /\
      (!z. z IN s /\ ~(fstcart z IN k) ==> g z = vec 0) /\
      z IN s /\ dist(z0,z) < &1 / &2 - a
      ==> ns_periodize g z =
          g(z + pastecart (--((lambda i. floor(fstcart z0$i + &1 / &2)):real^3)) (vec 0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "K")
    (CONJUNCTS_THEN2 (LABEL_TAC "inv")
      (CONJUNCTS_THEN2 (LABEL_TAC "zero") STRIP_ASSUME_TAC)))) THEN
  REWRITE_TAC[NS_PASTECART_TRANSLATE; ns_periodize] THEN
  SUBGOAL_THEN
   `fstcart (z:real^(3,1)finite_sum) +
    --((lambda i. floor(fstcart (z0:real^(3,1)finite_sum)$i + &1 / &2)):real^3) =
    (lambda i. fstcart z$i - floor(fstcart z0$i + &1 / &2))`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_ADD_COMPONENT; VECTOR_NEG_COMPONENT;
             DIMINDEX_3] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!i. 1 <= i /\ i <= 3
        ==> floor(fstcart (z:real^(3,1)finite_sum)$i + &1 / &2) =
            floor(fstcart (z0:real^(3,1)finite_sum)$i + &1 / &2)` THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `abs(fstcart (z:real^(3,1)finite_sum)$j - fstcart (z0:real^(3,1)finite_sum)$j)
    < &1 / &2 - a`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `dist(z0:real^(3,1)finite_sum,z)` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `dist(fstcart(z:real^(3,1)finite_sum),fstcart(z0:real^(3,1)finite_sum))` THEN
    REWRITE_TAC[DIST_FSTCART] THEN
    REWRITE_TAC[dist; GSYM VECTOR_SUB_COMPONENT; COMPONENT_LE_NORM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `fstcart (z:real^(3,1)finite_sum)$j`;
                `fstcart (z0:real^(3,1)finite_sum)$j`] NS_FLOOR_NEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y:real^3. a < abs(y$j) ==> ~(y IN k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_NOT_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:real^3. a < abs(y$j)
               ==> (g:real^(3,1)finite_sum->real^N)
                     (pastecart y (sndcart (z:real^(3,1)finite_sum))) = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN USE_THEN "zero" MATCH_MP_TAC THEN
    REWRITE_TAC[FSTCART_PASTECART] THEN ASM_SIMP_TAC[] THEN
    USE_THEN "inv" MATCH_MP_TAC THEN EXISTS_TAC `fstcart (z:real^(3,1)finite_sum)` THEN
    ASM_REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `vec 0:real^N` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_3];
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_3]]);;

let NS_PERIODIZE_SMOOTH = prove
 (`!(g:real^(3,1)finite_sum->real^N) (k:real^3->bool) s a.
      open s /\ &0 <= a /\ a < &1 / &2 /\
      (!x. x IN k ==> !i. 1 <= i /\ i <= 3 ==> abs(x$i) <= a) /\
      (!x y t. pastecart x t IN s ==> pastecart y t IN s) /\
      (!z. z IN s /\ ~(fstcart z IN k) ==> g z = vec 0) /\
      smooth_map_on s g
      ==> smooth_map_on s (ns_periodize g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z0:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  EXISTS_TAC `s INTER ball(z0:real^(3,1)finite_sum, &1 / &2 - a)` THEN
  EXISTS_TAC
   `\z. (g:real^(3,1)finite_sum->real^N)
          (z + pastecart (--((lambda i. floor(fstcart (z0:real^(3,1)finite_sum)$i +
                                               &1 / &2)):real^3)) (vec 0))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL];
    ASM_REWRITE_TAC[IN_INTER; CENTRE_IN_BALL] THEN ASM_REAL_ARITH_TAC;
    SET_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_TRANSLATE THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL; IN_INTER] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SPACE_INVARIANT_TRANSLATE THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_INTER; IN_BALL] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC NS_PERIODIZE_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`k:real^3->bool`; `s:real^(3,1)finite_sum->bool`; `a:real`] THEN
    ASM_REWRITE_TAC[]]);;

let NS_PERIODIZE_EQUATIONS = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
    (f:real^(3,1)finite_sum->real^3) (k:real^3->bool) s a z0.
      open s /\ z0 IN s /\ &0 <= a /\ a < &1 / &2 /\
      (!x. x IN k ==> !i. 1 <= i /\ i <= 3 ==> abs(x$i) <= a) /\
      (!x y t. pastecart x t IN s ==> pastecart y t IN s) /\
      (!z. z IN s /\ ~(fstcart z IN k) ==> u z = vec 0 /\ p z = vec 0) /\
      (!z. z IN s ==> ns_residual nu u p z = f z /\ ns_div u z = &0)
      ==> ns_residual nu (ns_periodize u) (ns_periodize p) z0 = ns_periodize f z0 /\
          ns_div (ns_periodize u) z0 = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`nu:real`; `ns_periodize (u:real^(3,1)finite_sum->real^3)`;
    `ns_periodize (p:real^(3,1)finite_sum->real^1)`;
    `\z. (u:real^(3,1)finite_sum->real^3)
           (z + pastecart (--((lambda i. floor(fstcart (z0:real^(3,1)finite_sum)$i +
                                                &1 / &2)):real^3)) (vec 0))`;
    `\z. (p:real^(3,1)finite_sum->real^1)
           (z + pastecart (--((lambda i. floor(fstcart (z0:real^(3,1)finite_sum)$i +
                                                &1 / &2)):real^3)) (vec 0))`;
    `s INTER ball(z0:real^(3,1)finite_sum, &1 / &2 - a)`;
    `z0:real^(3,1)finite_sum`] NS_RESIDUAL_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL; IN_INTER; CENTRE_IN_BALL; REAL_SUB_LT] THEN
    REWRITE_TAC[IN_BALL] THEN X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_PERIODIZE_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`k:real^3->bool`; `s:real^(3,1)finite_sum->bool`; `a:real`] THEN
    ASM_MESON_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REWRITE_TAC[NS_RESIDUAL_TRANSLATE; NS_PERIODIZE_SELF] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC NS_SPACE_INVARIANT_TRANSLATE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Target: the spatial periodization of a blowup candidate supported in the *)
(* open cube (-1/2,1/2)^3 is a periodic blowup candidate.                   *)
(* ------------------------------------------------------------------------- *)

let NS_CANDIDATE_PERIODIZE = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) (f:real^(3,1)finite_sum->real^3) K.
     ns_blowup_candidate nu u p f K /\
     (!x. x IN K ==> !i. 1 <= i /\ i <= 3 ==> abs(x$i) < &1 / &2)
     ==> smooth_map_on {z | drop(sndcart z) < &1} (ns_periodize u) /\
         smooth_map_on {z | drop(sndcart z) < &1} (ns_periodize p) /\
         smooth_map_on (:real^(3,1)finite_sum) (ns_periodize f) /\
         (!z. drop(sndcart z) < &1
              ==> ns_residual nu (ns_periodize u) (ns_periodize p) z = ns_periodize f z /\
                  ns_div (ns_periodize u) z = &0) /\
         (!z j. 1 <= j /\ j <= 3
                ==> ns_periodize u (pastecart (fstcart z + basis j) (sndcart z)) = ns_periodize u z /\
                    ns_periodize p (pastecart (fstcart z + basis j) (sndcart z)) = ns_periodize p z /\
                    ns_periodize f (pastecart (fstcart z + basis j) (sndcart z)) = ns_periodize f z) /\
         (!z. drop(sndcart z) <= &0 \/ &2 <= drop(sndcart z) ==> ns_periodize f z = vec 0) /\
         (?t0. &0 < t0 /\ !z. drop(sndcart z) < &1 /\ drop(sndcart z) <= t0 ==> ns_periodize u z = vec 0) /\
         ~bounded (IMAGE (ns_periodize u)
                     {z | drop(sndcart z) < &1 /\ fstcart z IN interval[--vec 1:real^3, vec 1]})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_blowup_candidate] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `K:real^3->bool` NS_COMPACT_CUBE_MARGIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `open {z:real^(3,1)finite_sum | drop(sndcart z) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[NS_TIME_LT_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y t. pastecart x t IN {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
            ==> pastecart y t IN {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`
  ASSUME_TAC THENL [REWRITE_TAC[IN_ELIM_THM; SNDCART_PASTECART]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PERIODIZE_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`K:real^3->bool`; `a:real`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC NS_PERIODIZE_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`K:real^3->bool`; `a:real`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC NS_PERIODIZE_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`K:real^3->bool`; `a:real`] THEN
    ASM_REWRITE_TAC[IN_UNIV; OPEN_UNIV] THEN ASM_MESON_TAC[];
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PERIODIZE_EQUATIONS THEN
    MAP_EVERY EXISTS_TAC [`K:real^3->bool`; `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                          `a:real`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[NS_PERIODIZE_PERIODIC];
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[ns_periodize] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[SNDCART_PASTECART] THEN
    ASM_MESON_TAC[];
    EXISTS_TAC `t0:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ns_periodize; SNDCART_PASTECART];
    UNDISCH_TAC
     `~bounded (IMAGE (u:real^(3,1)finite_sum->real^3) {z | drop(sndcart z) < &1})` THEN
    REWRITE_TAC[CONTRAPOS_THM; BOUNDED_POS; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    ASM_CASES_TAC `fstcart (z:real^(3,1)finite_sum) IN K` THENL
     [SUBGOAL_THEN
       `!i. 1 <= i /\ i <= 3 ==> abs(fstcart (z:real^(3,1)finite_sum)$i) < &1 / &2`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(u:real^(3,1)finite_sum->real^3) z = ns_periodize u z` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PERIODIZE_CUBE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INTERVAL; DIMINDEX_3] THEN
      SIMP_TAC[VEC_COMPONENT; VECTOR_NEG_COMPONENT] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `(u:real^(3,1)finite_sum->real^3) z = vec 0` SUBST1_TAC THENL
       [ASM_MESON_TAC[]; ASM_SIMP_TAC[NORM_0; REAL_LT_IMP_LE]]]]);;

