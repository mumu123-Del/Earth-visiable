(* ========================================================================= *)
(* Unit ns_t46_flatprim: Lemma A.9, the flat primitive factor, as            *)
(* NS_T46L49_A9.  Shared by ns_t46_l49x (Prop A.10) and by ns_t46_p410b_core *)
(* (Prop 4.10, factorization (4.33)).                                        *)
(*                                                                           *)
(* Route (the paper's, with u = d (1 + d^2 t^2)^(-1/2), i.e.                *)
(* v = t^2): B(d, eta) is the sum over n of the integrals over [n, n+1] of *)
(*   2 t exp(-c t^2) (1 + d^2 t^2)^((j-3)/2) b(d (1 + d^2 t^2)^(-1/2), eta), *)
(* each smooth in (d, eta) by NS_PARAM_REAL_INTEGRAL_SMOOTH; the series of *)
(* every iterated partial converges uniformly (jets polynomial in t, the   *)
(* weight Gaussian), so SMOOTH_MAP_ON_SERIES gives smoothness.  On each     *)
(* piece the fundamental theorem of calculus for the primitive of the flat *)
(* integrand along u(t) gives the identity, and the pieces telescope.      *)
(*   f0: smoothness helpers and the flat weight (from ns_t46_asm.ml);       *)
(*   f1: jet calculus (jets of F(g1, g2), tempered families);               *)
(*   f2: the integrand, the series, the substitution, NS_T46L49_A9.         *)
(* ========================================================================= *)

needs "src/ns_t46_l49_base.ml";;
needs "src/ns_time_ext.ml";;
needs "src/ns_jet_bounds.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Smoothness of lifted real expressions (copied from NS_BP_SL_ADD and the  *)
(* neighbouring lemmas of ns_t46_asm.ml, renamed).                          *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_SL_ADD = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L49X_SL_SUB = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_SUB) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L49X_SL_MUL = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L49X_SL_NEG = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L49X_SL_POW = prove
 (`!s (f:real^M->real) n. open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `n:num`] SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L49X_SL_DIV = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
     (!x. x IN s ==> ~(g x = &0))
     ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_DIV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46L49X_SL_EXP = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(exp(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_EXP) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L49X_SL_LOG = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(log(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_LOG) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46L49X_SL_CONST = prove
 (`!s c. smooth_map_on s (\x:real^M. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_T46L49X_SL_COORD = prove
 (`!s k. open s ==> smooth_map_on s (\x:real^M. lift(x$k))`,
  REWRITE_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;

let NS_T46L49X_SL_DROP = prove
 (`!s (f:real^M->real^1). smooth_map_on s f ==> smooth_map_on s (\x. lift(drop(f x)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

(* Composition with a function of one variable that is smooth on the line. *)
let NS_T46L49X_SL_COMP = prove
 (`!s (f:real^M->real) (g:real->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on (:real^1) (lift o g o drop)
     ==> smooth_map_on s (\x. lift(g(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `(:real^1)`; `\x:real^M. lift(f x)`; `g:real->real`]
                SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; LIFT_DROP]);;

let NS_T46L49X_SL_TAC =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_T46L49X_SL_ADD ORELSE MATCH_MP_TAC NS_T46L49X_SL_SUB ORELSE
          MATCH_MP_TAC NS_T46L49X_SL_MUL ORELSE MATCH_MP_TAC NS_T46L49X_SL_NEG ORELSE
          MATCH_MP_TAC NS_T46L49X_SL_POW ORELSE MATCH_MP_TAC NS_T46L49X_SL_EXP ORELSE
          MATCH_MP_TAC NS_T46L49X_SL_DIV ORELSE MATCH_MP_TAC NS_T46L49X_SL_LOG ORELSE
          MATCH_MP_TAC NS_T46L49X_SL_DROP) THEN REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_T46L49X_SL_CONST; NS_T46L49X_SL_COORD];;

(* ------------------------------------------------------------------------- *)
(* The flat weight exp(-c / y^2) (y > 0), 0 (y <= 0) is smooth, with an     *)
(* explicit derivative sequence (copied from NS_BP_POLY_SEQUENCE2 ..         *)
(* NS_BP_FLATW_SMOOTH of ns_t46_asm.ml, renamed; those were adapted from    *)
(* CUTOFF_FLAT_SMOOTH of ns_cutoff).                                        *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_POLY_SEQUENCE2 = prove
 (`!c. ?Q Q':num->real->real.
      Q 0 = (\y. &1) /\
      (!n. polynomial_function (Q n)) /\
      (!n y. (Q n has_real_derivative Q' n y) (atreal y)) /\
      (!n y. Q (SUC n) y = y pow 2 * (&2 * c * y * Q n y - Q' n y))`,
  GEN_TAC THEN
  X_CHOOSE_TAC `D:(real->real)->real->real`
   (REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] CUTOFF_POLY_DERIV) THEN
  MP_TAC(ISPECL [`\y:real. &1`;
                 `\(p:real->real) (n:num) (y:real). y pow 2 * (&2 * c * y * p y - D p y)`]
         num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:num->real->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n. polynomial_function ((Q:num->real->real) n)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[POLYNOMIAL_FUNCTION_CONST] THEN
    MATCH_MP_TAC POLYNOMIAL_FUNCTION_MUL THEN
    ASM_SIMP_TAC[POLYNOMIAL_FUNCTION_POW; POLYNOMIAL_FUNCTION_ID] THEN
    MATCH_MP_TAC POLYNOMIAL_FUNCTION_SUB THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC POLYNOMIAL_FUNCTION_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[POLYNOMIAL_FUNCTION_CONST; POLYNOMIAL_FUNCTION_ID; ETA_AX];
      ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`Q:num->real->real`; `\n:num. (D:(real->real)->real->real) (Q n)`] THEN
  ASM_SIMP_TAC[]);;

let NS_T46L49X_HAS_DERIV_POLY_EXP2 = prove
 (`!(p:real->real) p' c x.
     ~(x = &0) /\ (!y. (p has_real_derivative p' y) (atreal y))
     ==> ((\x. p(inv x) * exp(--(c * inv x pow 2))) has_real_derivative
          (inv x pow 2 * (&2 * c * inv x * p(inv x) - p'(inv x)) *
           exp(--(c * inv x pow 2))))
         (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\x. (p:real->real)(inv x) * exp(--(c * inv x pow 2))) has_real_derivative
     (p(inv x) * (exp(--(c * inv x pow 2)) * (&2 * c * inv x pow 3)) +
      ((p':real->real)(inv x) * --inv(x pow 2)) * exp(--(c * inv x pow 2)))) (atreal x)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`inv:real->real`; `p:real->real`; `--inv(x pow 2)`;
                     `(p':real->real)(inv x)`; `x:real`]
                    REAL_DIFF_CHAIN_ATREAL) THEN
      ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_INV_BASIC; o_DEF];
      REAL_DIFF_TAC THEN UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_FIELD];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_POW_INV] THEN UNDISCH_TAC `~(x = &0)` THEN
    CONV_TAC REAL_FIELD]);;

let NS_T46L49X_POLY_EXP2_BOUND = prove
 (`!p c. polynomial_function p /\ &0 < c
         ==> ?C. !t. &0 < t /\ t <= &1
                     ==> abs(p(inv t) * exp(--(c * inv t pow 2))) <= C * t pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CUTOFF_POLY_BOUND) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:real`; `k:num`] THEN DISCH_TAC THEN
  EXISTS_TAC `b * &(k + 2) pow (k + 2) * inv c pow (k + 2)` THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= inv t` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs((p:real->real)(inv t)) <= b * inv t pow k` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `inv(t / c) <= c * inv t pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_INV_DIV; real_div; REAL_POW_2] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(c * inv t pow 2)) <= exp(--inv(t / c))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2]; ALL_TAC] THEN
  SUBGOAL_THEN `exp(--inv(t / c)) <= &(k + 2) pow (k + 2) * (t / c) pow (k + 2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUTOFF_EXP_NEG_INV_LE THEN ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(b * inv t pow k) * (&(k + 2) pow (k + 2) * (t / c) pow (k + 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= b`) THEN
  SUBGOAL_THEN `inv t pow k * t pow k = &1` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_POW_ONE];
    ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_POW_MUL] THEN
  REWRITE_TAC[SPECL [`t:real`; `k:num`; `2`] REAL_POW_ADD] THEN
  CONV_TAC REAL_RING);;
let NS_T46L49X_FLAT2_SEQ_DERIV = prove
 (`!c Q Q':num->real->real.
      &0 < c /\
      (!n. polynomial_function (Q n)) /\
      (!n y. (Q n has_real_derivative Q' n y) (atreal y)) /\
      (!n y. Q (SUC n) y = y pow 2 * (&2 * c * y * Q n y - Q' n y))
      ==> !n x. ((\t. if t <= &0 then &0 else Q n (inv t) * exp(--(c * inv t pow 2)))
                 has_real_derivative
                 (if x <= &0 then &0 else Q (SUC n) (inv x) * exp(--(c * inv x pow 2))))
                (atreal x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `n:num` THEN X_GEN_TAC `x:real` THEN
  ASM_CASES_TAC `x = &0` THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL] THEN MATCH_MP_TAC CUTOFF_DERIV_AT_0 THEN
    MP_TAC(SPECL [`(Q:num->real->real) n`; `c:real`] NS_T46L49X_POLY_EXP2_BOUND) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `C:real` THEN DISCH_TAC THEN CONJ_TAC THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~(t <= &0)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  ASM_CASES_TAC `x < &0` THENL
   [SUBGOAL_THEN `x <= &0` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\t:real. &0`; `--x:real`] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `y:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN `y <= &0` (fun th -> REWRITE_TAC[th]) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(x <= &0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC
   [`\t. (Q:num->real->real) n (inv t) * exp(--(c * inv t pow 2))`; `x:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(y <= &0)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`(Q:num->real->real) n`; `(Q':num->real->real) n`; `c:real`;
                   `x:real`] NS_T46L49X_HAS_DERIV_POLY_EXP2) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC]);;

let NS_T46L49X_FLATW_SMOOTH = prove
 (`!c. &0 < c ==> smooth_map_on (:real^1) (lift o ns_bp_flatw c o drop)`,
  GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_THEN `Q:num->real->real`
   (X_CHOOSE_THEN `Q':num->real->real` STRIP_ASSUME_TAC)
   (SPEC `c:real` NS_T46L49X_POLY_SEQUENCE2) THEN
  MP_TAC(ISPECL
   [`(:real)`;
    `\n:num t:real. if t <= &0 then &0
                    else (Q:num->real->real) n (inv t) * exp(--(c * inv t pow 2))`]
   SMOOTH_MAP_ON_REAL_SEQUENCE) THEN
  REWRITE_TAC[REAL_OPEN_UNIV; IN_UNIV; IMAGE_LIFT_UNIV] THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`c:real`; `Q:num->real->real`; `Q':num->real->real`]
                 NS_T46L49X_FLAT2_SEQ_DERIV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; ns_bp_flatw; real_div; REAL_POW_INV]);;


(* ========================================================================= *)
(* Fragment f1: jet calculus.  The chain rule and jet bounds for F(g1, g2)  *)
(* with F on real^2 (NS_T46L49X_JET_COMPOSE2), jet bounds on compact sets,  *)
(* and families of maps indexed by a real t whose jets grow at most        *)
(* polynomially in t (ns_l49x_ptemp), closed under sums, products, powers, *)
(* composition with real functions with bounded derivative sequences and   *)
(* with smooth maps of two variables.                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Maps into real^2 built from two real^1 components, and the chain rule    *)
(* for F(g1 x, g2 x) (first partials and jet bounds).                       *)
(* ------------------------------------------------------------------------- *)

(* Copied from NS_BP_SMOOTH_VECTOR2 of ns_t46_asm.ml, renamed.              *)
let NS_T46L49X_SMOOTH_VECTOR2 = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. vector[f x; g x]:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. vector[f x; g x]:real^2`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2]);;

let NS_T46L49X_LINEAR_VECTOR2 = prove
 (`!(L:real^2->real^N) a b.
     linear L ==> L(vector[a; b]) = a % L(basis 1) + b % L(basis 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `vector[a; b]:real^2 = a % basis 1 + b % basis 2` SUBST1_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL]]);;

let NS_T46L49X_HAS_DERIVATIVE_VECTOR2 = prove
 (`!(g1:real^M->real^1) g2 g1' g2' y.
     (g1 has_derivative g1') (at y) /\ (g2 has_derivative g2') (at y)
     ==> ((\x. vector[drop(g1 x); drop(g2 x)]:real^2) has_derivative
          (\v. vector[drop(g1' v); drop(g2' v)])) (at y)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
  REWRITE_TAC[DIMINDEX_2; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2; LIFT_DROP; ETA_AX]);;

let NS_T46L49X_SMOOTH_COMPOSE2 = prove
 (`!s t (g1:real^M->real^1) (g2:real^M->real^1) (FF:real^2->real^N).
     open s /\ open t /\ smooth_map_on s g1 /\ smooth_map_on s g2 /\ smooth_map_on t FF /\
     (!x. x IN s ==> vector[drop(g1 x); drop(g2 x)] IN t)
     ==> smooth_map_on s (\x. FF(vector[drop(g1 x); drop(g2 x)]))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (FF:real^2->real^N)(vector[drop((g1:real^M->real^1) x); drop(g2 x)])) =
                FF o (\x. vector[drop(g1 x); drop(g2 x)])` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `t:real^2->bool` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC NS_T46L49X_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_T46L49X_PARTIAL_COMPOSE2 = prove
 (`!s t (g1:real^M->real^1) (g2:real^M->real^1) (FF:real^2->real^N) i y.
     open s /\ open t /\ smooth_map_on s g1 /\ smooth_map_on s g2 /\ smooth_map_on t FF /\
     (!x. x IN s ==> vector[drop(g1 x); drop(g2 x)] IN t) /\ y IN s
     ==> partial_derivative i (\x. FF(vector[drop(g1 x); drop(g2 x)])) y =
         drop(partial_derivative i g1 y) %
           partial_derivative 1 FF (vector[drop(g1 y); drop(g2 y)]) +
         drop(partial_derivative i g2 y) %
           partial_derivative 2 FF (vector[drop(g1 y); drop(g2 y)])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(g1:real^M->real^1) differentiable (at y) /\ (g2:real^M->real^1) differentiable (at y) /\
                (FF:real^2->real^N) differentiable (at (vector[drop(g1 y); drop(g2 y)]))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THENL
     [EXISTS_TAC `s:real^M->bool`; EXISTS_TAC `s:real^M->bool`; EXISTS_TAC `t:real^2->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. vector[drop((g1:real^M->real^1) x); drop((g2:real^M->real^1) x)]:real^2) has_derivative
     (\v. vector[drop(frechet_derivative g1 (at y) v); drop(frechet_derivative g2 (at y) v)])) (at y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_HAS_DERIVATIVE_VECTOR2 THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. (FF:real^2->real^N)(vector[drop((g1:real^M->real^1) x); drop(g2 x)])) =
                FF o (\x. vector[drop(g1 x); drop(g2 x)])` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `\x. vector[drop((g1:real^M->real^1) x); drop((g2:real^M->real^1) x)]:real^2`;
                 `FF:real^2->real^N`; `y:real^M`] PARTIAL_DERIVATIVE_CHAIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[differentiable] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE th]) THEN
  SUBGOAL_THEN `linear(frechet_derivative (FF:real^2->real^N)
                         (at (vector[drop((g1:real^M->real^1) y); drop((g2:real^M->real^1) y)])))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_T46L49X_LINEAR_VECTOR2] THEN REWRITE_TAC[partial_derivative]);;

let NS_T46L49X_COMPOSE2_ARITH = prove
 (`!m A B. &0 <= A /\ &0 <= B
           ==> &2 pow m * A * (&4 pow (m * m) * B * (&1 + A) pow m) +
               &2 pow m * A * (&4 pow (m * m) * B * (&1 + A) pow m) <=
               &4 pow (SUC m * SUC m) * B * (&1 + A) pow (SUC m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= &4 pow (m * m) * B * (&1 + A) pow m` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 pow (SUC m * SUC m) * B * (&1 + A) pow (SUC m) =
                (&4 * &4 pow m * &4 pow m * (&1 + A)) *
                (&4 pow (m * m) * B * (&1 + A) pow m)` SUBST1_TAC THENL
   [SUBGOAL_THEN `SUC m * SUC m = SUC(m + m) + m * m` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ADD; real_pow] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow m * A * (&4 pow (m * m) * B * (&1 + A) pow m) +
                &2 pow m * A * (&4 pow (m * m) * B * (&1 + A) pow m) =
                (&2 * &2 pow m * A) * (&4 pow (m * m) * B * (&1 + A) pow m)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= &2 pow m /\ &2 pow m <= &4 pow m /\ &1 <= &4 pow m` MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SPEC_TAC(`&4 pow m`, `y:real`) THEN SPEC_TAC(`&2 pow m`, `x:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= A * (y - x) /\ &0 <= A * y * (y - &1) /\ &0 <= y * y /\ &0 <= A * x`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_T46L49X_JET_COMPOSE2 = prove
 (`!m s t (g1:real^M->real^1) (g2:real^M->real^1) (FF:real^2->real^N) A B.
     open s /\ open t /\ smooth_map_on s g1 /\ smooth_map_on s g2 /\ smooth_map_on t FF /\
     (!x. x IN s ==> vector[drop(g1 x); drop(g2 x)] IN t) /\
     ns_jet_bound m t FF B /\ &0 <= B /\
     (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= m /\ x IN s
            ==> norm(iterated_partial l g1 x) <= A /\ norm(iterated_partial l g2 x) <= A) /\
     &0 <= A
     ==> ns_jet_bound m s (\x. FF(vector[drop(g1 x); drop(g2 x)]))
                      (&4 pow (m * m) * B * (&1 + A) pow m)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[NS_JET_BOUND_0; MULT_CLAUSES; real_pow; REAL_MUL_LID; REAL_MUL_RID] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH") THEN
  MAP_EVERY X_GEN_TAC [`s:real^M->bool`; `t:real^2->bool`; `g1:real^M->real^1`;
                       `g2:real^M->real^1`; `FF:real^2->real^N`; `A:real`; `B:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "JF") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "JG") ASSUME_TAC))))))))) THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 2
                    ==> ns_jet_bound m t (partial_derivative k (FF:real^2->real^N)) B`
  (LABEL_TAC "dF") THENL
   [USE_THEN "JF" MP_TAC THEN REWRITE_TAC[NS_JET_BOUND_SUC; DIMINDEX_2] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 2
        ==> ns_jet_bound m s
              (\x. partial_derivative k (FF:real^2->real^N)
                     (vector[drop((g1:real^M->real^1) x); drop((g2:real^M->real^1) x)]))
              (&4 pow (m * m) * B * (&1 + A) pow m)`
  (LABEL_TAC "dFG") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "IH" MATCH_MP_TAC THEN EXISTS_TAC `t:real^2->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "JG" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `n <= m ==> n <= SUC m`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:M)
        ==> ns_jet_bound m s (partial_derivative i (g1:real^M->real^1)) A /\
            ns_jet_bound m s (partial_derivative i (g2:real^M->real^1)) A`
  (LABEL_TAC "dg") THENL
   [SUBGOAL_THEN
     `(!i. 1 <= i /\ i <= dimindex(:M)
           ==> ns_jet_bound m s (partial_derivative i (g1:real^M->real^1)) A) /\
      (!i. 1 <= i /\ i <= dimindex(:M)
           ==> ns_jet_bound m s (partial_derivative i (g2:real^M->real^1)) A)`
    MP_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    REWRITE_TAC[GSYM NS_JET_NONEMPTY_SUC] THEN CONJ_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "JG" (MP_TAC o SPECL [`l:num list`; `x:real^M`]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[NS_JET_BOUND_SUC] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `B:real` THEN CONJ_TAC THENL
     [USE_THEN "JF" MP_TAC THEN REWRITE_TAC[NS_JET_BOUND_SUC] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC NS_JET_COMPOSE_ARITH0 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
  EXISTS_TAC
   `\x. drop(partial_derivative i (g1:real^M->real^1) x) %
        partial_derivative 1 (FF:real^2->real^N)
          (vector[drop(g1 x); drop((g2:real^M->real^1) x)]) +
        drop(partial_derivative i g2 x) %
        partial_derivative 2 FF (vector[drop(g1 x); drop(g2 x)])` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_T46L49X_PARTIAL_COMPOSE2 THEN
    MAP_EVERY EXISTS_TAC [`s:real^M->bool`; `t:real^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `&2 pow m * A * (&4 pow (m * m) * B * (&1 + A) pow m) +
              &2 pow m * A * (&4 pow (m * m) * B * (&1 + A) pow m)` THEN
  CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC NS_T46L49X_COMPOSE2_ARITH THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 2
        ==> smooth_map_on s
              (\x. partial_derivative k (FF:real^2->real^N)
                     (vector[drop((g1:real^M->real^1) x); drop((g2:real^M->real^1) x)]))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49X_SMOOTH_COMPOSE2 THEN
    EXISTS_TAC `t:real^2->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_ADD THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  TRY(MATCH_MP_TAC NS_JET_BOUND_MUL) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ARITH; LE_REFL; ETA_AX]);;

(* Copied from NS_BP_CSTRIP_INTERVAL .. NS_BP_ITERATED_PARTIAL_BOUNDED of    *)
(* ns_t46_asm.ml, renamed.                                                 *)
let NS_T46L49X_CSTRIP_INTERVAL = prove
 (`!a b. ns_bp_cstrip a b = interval[vector[a; -- &1], vector[b; &1]]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_bp_cstrip; EXTENSION; IN_ELIM_THM; IN_INTERVAL; DIMINDEX_2;
              FORALL_2; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let NS_T46L49X_CSTRIP_COMPACT = prove
 (`!a b. compact(ns_bp_cstrip a b)`,
  REWRITE_TAC[NS_T46L49X_CSTRIP_INTERVAL; COMPACT_INTERVAL]);;

let NS_T46L49X_IN_CSTRIP = prove
 (`!a b X eta. vector[X; eta] IN ns_bp_cstrip a b <=>
               a <= X /\ X <= b /\ abs eta <= &1`,
  REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM; VECTOR_2]);;

(* A compact subset of an open set has a uniform neighbourhood inside it.   *)
let NS_T46L49X_THICKEN = prove
 (`!(k:real^N->bool) v.
     compact k /\ open v /\ k SUBSET v
     ==> ?d. &0 < d /\ !x y. x IN k /\ dist(x,y) < d ==> y IN v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:real^N->bool`; `(:real^N) DIFF v`] SEPARATE_COMPACT_CLOSED) THEN
  ASM_REWRITE_TAC[GSYM OPEN_CLOSED] THEN ANTS_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(y:real^N) IN v` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real^N`; `y:real^N`]) THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_UNIV] THEN ASM_REAL_ARITH_TAC);;

(* A continuous map is bounded on a compact set.                            *)
let NS_T46L49X_CONTINUOUS_BOUNDED = prove
 (`!(f:real^M->real^N) k.
     compact k /\ f continuous_on k ==> ?B. !x. x IN k ==> norm(f x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `k:real^M->bool`] COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE]);;

(* Iterated partials of a map smooth near a compact set are bounded there. *)
let NS_T46L49X_ITERATED_PARTIAL_BOUNDED = prove
 (`!(f:real^M->real^N) v k l.
     open v /\ smooth_map_on v f /\ compact k /\ k SUBSET v
     ==> ?B. !x. x IN k ==> norm(iterated_partial l f x) <= B`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49X_CONTINUOUS_BOUNDED THEN
  ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `v:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[]);;

(* Jet bounds of every order on a subset of a compact set inside the open   *)
(* domain of smoothness.                                                    *)
let NS_T46L49X_JET_BOUND_COMPACT = prove
 (`!m (f:real^M->real^N) v k s.
     open v /\ smooth_map_on v f /\ compact k /\ k SUBSET v /\ s SUBSET k
     ==> ?A. &0 <= A /\ ns_jet_bound m s f A`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!l:num list. ?B. !x. x IN k ==> norm(iterated_partial l (f:real^M->real^N) x) <= B`
  MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_T46L49X_ITERATED_PARTIAL_BOUNDED THEN
    EXISTS_TAC `v:real^M->bool` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `Bd:(num)list->real`)] THEN
  EXISTS_TAC `sum {l:(num)list | LENGTH l <= m /\ ALL (\i. 1 <= i /\ i <= dimindex(:M)) l}
                  (\l. abs((Bd:(num)list->real) l))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[TEXT_FINITE_LISTS; REAL_ABS_POS];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `abs((Bd:(num)list->real) l)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    MP_TAC(ISPECL [`\l:(num)list. abs((Bd:(num)list->real) l)`;
                   `sum {l:(num)list | LENGTH l <= m /\ ALL (\i. 1 <= i /\ i <= dimindex(:M)) l}
                        (\l. abs((Bd:(num)list->real) l))`;
                   `{l:(num)list | LENGTH l <= m /\ ALL (\i. 1 <= i /\ i <= dimindex(:M)) l}`]
           SUM_POS_BOUND) THEN
    REWRITE_TAC[TEXT_FINITE_LISTS; REAL_ABS_POS; REAL_LE_REFL] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Iterated partials of constant and coordinate maps; their jet bounds.     *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_ITERATED_PARTIAL_CONST = prove
 (`!l (c:real^N). iterated_partial l (\x:real^M. c) =
                  if l = [] then (\x. c) else (\x. vec 0)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; NOT_CONS_NIL] THEN GEN_TAC THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]);;

let NS_T46L49X_JET_BOUND_CONST = prove
 (`!m s (c:real^N). ns_jet_bound m (s:real^M->bool) (\x. c) (norm c)`,
  REWRITE_TAC[ns_jet_bound; NS_T46L49X_ITERATED_PARTIAL_CONST] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[REAL_LE_REFL; NORM_0; NORM_POS_LE]);;

let NS_T46L49X_ITERATED_PARTIAL_COORD = prove
 (`!l k. iterated_partial l (\x:real^M. lift(x$k)) =
         if l = [] then (\x. lift(x$k))
         else if TL l = [] then (\x. lift((basis (HD l):real^M)$k)) else (\x. vec 0)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; NOT_CONS_NIL; HD; TL] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    COND_CASES_TAC THEN REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]]);;

let NS_T46L49X_JET_BOUND_COORD = prove
 (`!m (s:real^M->bool) k R.
     1 <= k /\ k <= dimindex(:M) /\ &0 <= R /\ (!x. x IN s ==> abs(x$k) <= R)
     ==> ns_jet_bound m s (\x. lift(x$k)) (R + &1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_jet_bound; NS_T46L49X_ITERATED_PARTIAL_COORD] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [REWRITE_TAC[NORM_LIFT] THEN MATCH_MP_TAC(REAL_ARITH `x <= R ==> x <= R + &1`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NORM_0; NORM_LIFT] THENL
   [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `1 <= HD(l:num list) /\ HD l <= dimindex(:M)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:M)) l` THEN
    UNDISCH_TAC `~(l:num list = [])` THEN SPEC_TAC(`l:num list`, `l:num list`) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; ALL; HD] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm(basis (HD l):real^M)` THEN
  ASM_SIMP_TAC[COMPONENT_LE_NORM; NORM_BASIS] THEN ASM_REAL_ARITH_TAC);;

(* Iterated partials commute with a constant multiple on an open set.       *)
let NS_T46L49X_ITERATED_PARTIAL_CMUL = prove
 (`!l s c (f:real^M->real^N).
     open s /\ smooth_map_on s f
     ==> !x. x IN s ==> iterated_partial l (\x. c % f x) x = c % iterated_partial l f x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `partial_derivative h (\x. c % iterated_partial t (f:real^M->real^N) x) x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s:real^M->bool`; `c:real`; `f:real^M->real^N`]) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

(* ------------------------------------------------------------------------- *)
(* Families of maps (indexed by a real t) whose jets of each order grow at  *)
(* most polynomially in t: the integrands of the flat-integral factor.      *)
(* ------------------------------------------------------------------------- *)

let ns_l49x_ptemp = new_definition
 `ns_l49x_ptemp (s:real^M->bool) (FF:real->real^M->real^N) <=>
    (!t. smooth_map_on s (FF t)) /\
    (!m. ?C N. &0 <= C /\ !t. ns_jet_bound m s (FF t) (C * (&1 + t pow 2) pow N))`;;

let NS_T46L49X_TPOW_MONO = prove
 (`!t N N'. N <= N' ==> (&1 + t pow 2) pow N <= (&1 + t pow 2) pow N'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let NS_T46L49X_TPOW_POS = prove
 (`!t N. &1 <= (&1 + t pow 2) pow N`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
  MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let NS_T46L49X_PTEMP_ADD = prove
 (`!s (FF:real->real^M->real^N) GG.
     open s /\ ns_l49x_ptemp s FF /\ ns_l49x_ptemp s GG
     ==> ns_l49x_ptemp s (\t x. FF t x + GG t x)`,
  REWRITE_TAC[ns_l49x_ptemp] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `N2:num` STRIP_ASSUME_TAC) o
    SPEC `m:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC) o
    SPEC `m:num`) THEN
  MAP_EVERY EXISTS_TAC [`C1 + C2:real`; `N1 + N2:num`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `C1 * (&1 + t pow 2) pow N1 + C2 * (&1 + t pow 2) pow N2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_JET_BOUND_ADD THEN ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L49X_TPOW_MONO THEN ARITH_TAC]);;

let NS_T46L49X_PTEMP_MUL = prove
 (`!s (FF:real->real^M->real^1) (GG:real->real^M->real^N).
     open s /\ ns_l49x_ptemp s FF /\ ns_l49x_ptemp s GG
     ==> ns_l49x_ptemp s (\t x. drop(FF t x) % GG t x)`,
  REWRITE_TAC[ns_l49x_ptemp] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `N2:num` STRIP_ASSUME_TAC) o
    SPEC `m:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC) o
    SPEC `m:num`) THEN
  MAP_EVERY EXISTS_TAC [`&2 pow m * C1 * C2:real`; `N1 + N2:num`] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `&2 pow m * (C1 * (&1 + t pow 2) pow N1) * (C2 * (&1 + t pow 2) pow N2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_JET_BOUND_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC]);;

let NS_T46L49X_PTEMP_CONST = prove
 (`!s (f:real^M->real^N).
     smooth_map_on s f /\ (!m. ?A. ns_jet_bound m s f A)
     ==> ns_l49x_ptemp s (\t. f)`,
  REWRITE_TAC[ns_l49x_ptemp] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `A:real` o SPEC `m:num`) THEN
  MAP_EVERY EXISTS_TAC [`abs A`; `0`] THEN
  REWRITE_TAC[REAL_ABS_POS; real_pow; REAL_MUL_RID] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `A:real` THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_T46L49X_PTEMP_TPOW = prove
 (`!(s:real^M->bool) k. ns_l49x_ptemp s (\t x. lift(t pow k))`,
  REWRITE_TAC[ns_l49x_ptemp; SMOOTH_MAP_ON_CONST] THEN REPEAT GEN_TAC THEN
  MAP_EVERY EXISTS_TAC [`&1`; `k:num`] THEN REWRITE_TAC[REAL_POS; REAL_MUL_LID] THEN
  GEN_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `norm(lift(t pow k))` THEN REWRITE_TAC[NS_T46L49X_JET_BOUND_CONST] THEN
  REWRITE_TAC[NORM_LIFT; REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  REWRITE_TAC[REAL_ABS_POS] THEN
  MP_TAC(SPEC `abs t - &1 / &2` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `t:real` REAL_POW2_ABS) THEN
  REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC);;

let NS_T46L49X_PTEMP_COORD = prove
 (`!(s:real^M->bool) k R.
     open s /\ 1 <= k /\ k <= dimindex(:M) /\ &0 <= R /\ (!x. x IN s ==> abs(x$k) <= R)
     ==> ns_l49x_ptemp s (\t x. lift(x$k))`,
  REWRITE_TAC[ns_l49x_ptemp] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE];
    MAP_EVERY EXISTS_TAC [`R + &1`; `0`] THEN
    ASM_SIMP_TAC[real_pow; REAL_MUL_RID; NS_T46L49X_JET_BOUND_COORD] THEN
    ASM_REAL_ARITH_TAC]);;

let NS_T46L49X_PTEMP_COMPOSE_REAL = prove
 (`!s tt (GG:real->real^M->real^1) (phi:num->real->real).
     open s /\ real_open tt /\ ns_l49x_ptemp s GG /\
     (!t x. x IN s ==> drop(GG t x) IN tt) /\
     (!k x. x IN tt ==> (phi k has_real_derivative phi (SUC k) x) (atreal x)) /\
     (!m. ?B. !k x. k <= m /\ x IN tt ==> abs(phi k x) <= B)
     ==> ns_l49x_ptemp s (\t x. lift(phi 0 (drop(GG t x))))`,
  REWRITE_TAC[ns_l49x_ptemp] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_JET_SMOOTH_COMPOSE_SEQ THEN EXISTS_TAC `tt:real->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_CHOOSE_THEN `Cm:real` STRIP_ASSUME_TAC (SPEC `m:num` NS_JET_BOUND_COMPOSE_REAL) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `B:real` o SPEC `m:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `CG:real` (X_CHOOSE_THEN `NG:num` STRIP_ASSUME_TAC) o
    SPEC `m:num`) THEN
  MAP_EVERY EXISTS_TAC [`Cm * abs B * (&1 + CG) pow m`; `NG * m:num`] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_ABS_POS] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `Cm * abs B * (&1 + CG * (&1 + t pow 2) pow NG) pow m` THEN
  SUBGOAL_THEN `!k x. k <= m /\ x IN tt ==> abs((phi:num->real->real) k x) <= abs B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `B:real` THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= CG * (&1 + t pow 2) pow NG` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= m /\ x IN s
          ==> norm(iterated_partial l ((GG:real->real^M->real^1) t) x) <=
              CG * (&1 + t pow 2) pow NG`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ns_jet_bound] o SPEC `t:real`) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    EXISTS_TAC `tt:real->bool` THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_POW] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_POW_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    MP_TAC(SPECL [`t:real`; `NG:num`] NS_T46L49X_TPOW_POS) THEN
    SPEC_TAC(`(&1 + t pow 2) pow NG`, `P:real`) THEN REAL_ARITH_TAC]);;

let NS_T46L49X_PTEMP_COMPOSE2 = prove
 (`!s tt (G1:real->real^M->real^1) (G2:real->real^M->real^1) (FF:real^2->real^N).
     open s /\ open tt /\ ns_l49x_ptemp s G1 /\ ns_l49x_ptemp s G2 /\ smooth_map_on tt FF /\
     (!t x. x IN s ==> vector[drop(G1 t x); drop(G2 t x)] IN tt) /\
     (!m. ?B. ns_jet_bound m tt FF B)
     ==> ns_l49x_ptemp s (\t x. FF(vector[drop(G1 t x); drop(G2 t x)]))`,
  REWRITE_TAC[ns_l49x_ptemp] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SMOOTH_COMPOSE2 THEN EXISTS_TAC `tt:real^2->bool` THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `B:real` o SPEC `m:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `N2:num` STRIP_ASSUME_TAC) o
    SPEC `m:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC) o
    SPEC `m:num`) THEN
  MAP_EVERY EXISTS_TAC [`&4 pow (m * m) * abs B * (&1 + C1 + C2) pow m`;
                        `(N1 + N2) * m:num`] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `&4 pow (m * m) * abs B * (&1 + (C1 + C2) * (&1 + t pow 2) pow (N1 + N2)) pow m` THEN
  SUBGOAL_THEN `&1 <= (&1 + t pow 2) pow N1 /\ &1 <= (&1 + t pow 2) pow N2 /\
                (&1 + t pow 2) pow N1 <= (&1 + t pow 2) pow (N1 + N2) /\
                (&1 + t pow 2) pow N2 <= (&1 + t pow 2) pow (N1 + N2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46L49X_TPOW_POS] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_T46L49X_TPOW_MONO THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 + t pow 2) pow N1 /\ &0 <= (&1 + t pow 2) pow N2 /\
                &0 <= (&1 + t pow 2) pow (N1 + N2)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
    MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `C1 * (&1 + t pow 2) pow N1 <= (C1 + C2) * (&1 + t pow 2) pow (N1 + N2) /\
                C2 * (&1 + t pow 2) pow N2 <= (C1 + C2) * (&1 + t pow 2) pow (N1 + N2) /\
                &0 <= (C1 + C2) * (&1 + t pow 2) pow (N1 + N2)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `C1 * (&1 + t pow 2) pow N1 <= C1 * (&1 + t pow 2) pow (N1 + N2) /\
                  C2 * (&1 + t pow 2) pow N2 <= C2 * (&1 + t pow 2) pow (N1 + N2) /\
                  &0 <= C1 * (&1 + t pow 2) pow (N1 + N2) /\
                  &0 <= C2 * (&1 + t pow 2) pow (N1 + N2)` MP_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= m /\ x IN s
          ==> norm(iterated_partial l ((G1:real->real^M->real^1) t) x) <=
              (C1 + C2) * (&1 + t pow 2) pow (N1 + N2) /\
              norm(iterated_partial l ((G2:real->real^M->real^1) t) x) <=
              (C1 + C2) * (&1 + t pow 2) pow (N1 + N2)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `C1 * (&1 + t pow 2) pow N1` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `!t. ns_jet_bound m s ((G1:real->real^M->real^1) t)
                         (C1 * (&1 + t pow 2) pow N1)`;
      TRANS_TAC REAL_LE_TRANS `C2 * (&1 + t pow 2) pow N2` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `!t. ns_jet_bound m s ((G2:real->real^M->real^1) t)
                         (C2 * (&1 + t pow 2) pow N2)`] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[ns_jet_bound] o SPEC `t:real`) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`m:num`; `s:real^M->bool`; `tt:real^2->bool`;
                   `(G1:real->real^M->real^1) t`; `(G2:real->real^M->real^1) t`;
                   `FF:real^2->real^N`; `(C1 + C2) * (&1 + t pow 2) pow (N1 + N2)`;
                   `abs B`] NS_T46L49X_JET_COMPOSE2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `B:real` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_POW] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_POW_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE THEN MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    MP_TAC(SPECL [`t:real`; `N1 + N2:num`] NS_T46L49X_TPOW_POS) THEN
    SPEC_TAC(`(&1 + t pow 2) pow (N1 + N2)`, `P:real`) THEN
    UNDISCH_TAC `&0 <= C1` THEN UNDISCH_TAC `&0 <= C2` THEN REAL_ARITH_TAC]);;

let NS_T46L49X_PTEMP_POW = prove
 (`!s (FF:real->real^M->real^1) n.
     open s /\ ns_l49x_ptemp s FF ==> ns_l49x_ptemp s (\t x. lift(drop(FF t x) pow n))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[real_pow] THEN MATCH_MP_TAC NS_T46L49X_PTEMP_CONST THEN
    REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN GEN_TAC THEN
    EXISTS_TAC `norm(lift(&1))` THEN REWRITE_TAC[NS_T46L49X_JET_BOUND_CONST];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `FF:real->real^M->real^1`;
                 `\t (x:real^M). lift(drop((FF:real->real^M->real^1) t x) pow n)`]
         NS_T46L49X_PTEMP_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; real_pow; LIFT_CMUL; LIFT_DROP]);;


(* ========================================================================= *)
(* Fragment f2: the flat-integral factor.  The integrand ns_l49x_k9, its    *)
(* tempered jets and joint smoothness, parameter integrals over [n, n+1],  *)
(* Gaussian summability, the series (NS_T46L49X_A9_SERIES), the            *)
(* substitution on one piece (NS_T46L49X_A9_PIECE), the telescoping        *)
(* identity (NS_T46L49X_A9_IDENTITY), the value at d = 0                    *)
(* (NS_T46L49X_A9_ZERO), and the theorem NS_T46L49_A9.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The integrand of the flat-integral factor (Lemma A.9) in the variable t  *)
(* with u = d (1 + d^2 t^2)^(-1/2):                                          *)
(*   K(t, (d, eta)) = 2 t exp(-c t^2) (1 + d^2 t^2)^((j-3)/2)                *)
(*                    b(d (1 + d^2 t^2)^(-1/2), eta),                        *)
(* written with m = (1 + d^2 t^2)^(-1/2) as (1 + d^2 t^2)^j m^(j+3).         *)
(* ------------------------------------------------------------------------- *)

let ns_l49x_mt = new_definition
 `ns_l49x_mt t (w:real^2) = (&1 + t pow 2 * w$1 pow 2) rpow (--(&1 / &2))`;;

let ns_l49x_om = new_definition
 `ns_l49x_om j t (w:real^2) = (&1 + t pow 2 * w$1 pow 2) pow j * ns_l49x_mt t w pow (j + 3)`;;

let ns_l49x_k9 = new_definition
 `ns_l49x_k9 c j (b:real^2->real^1) t (w:real^2) =
    &2 * t * exp(--(c * t pow 2)) * ns_l49x_om j t w *
    drop(b(vector[w$1 * ns_l49x_mt t w; w$2]))`;;

let NS_T46L49X_MT_PROPS = prove
 (`!t (w:real^2). &0 < ns_l49x_mt t w /\ ns_l49x_mt t w <= &1 /\
                  ns_l49x_mt t w pow 2 * (&1 + t pow 2 * w$1 pow 2) = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49x_mt] THEN
  SUBGOAL_THEN `&1 <= &1 + t pow 2 * (w:real^2)$1 pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 <= &1 + x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + t pow 2 * (w:real^2)$1 pow 2` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN CONJ_TAC THENL
   [REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
    MATCH_MP_TAC RPOW_LE_1 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_2; GSYM RPOW_ADD] THEN
  REWRITE_TAC[REAL_ARITH `--(&1 / &2) + --(&1 / &2) = --(&1)`; RPOW_NEG] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; RPOW_POW; REAL_POW_1] THEN
  MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REAL_ARITH_TAC);;

(* The derivative sequence of x rpow (-1/2), bounded on x > 1/2.             *)
let NS_T46L49X_RPOWM_SEQ = prove
 (`?phi:num->real->real.
      (!x. &0 < x ==> phi 0 x = x rpow (--(&1 / &2))) /\
      (!k x. x IN {x | x > &1 / &2}
             ==> (phi k has_real_derivative phi (SUC k) x) (atreal x)) /\
      (!m. ?B. !k x. k <= m /\ x IN {x | x > &1 / &2} ==> abs(phi k x) <= B)`,
  EXISTS_TAC `\k x. product {i | i < k} (\i. --(&1 / &2) - &i) *
                    x rpow (--(&1 / &2) - &k)` THEN
  REWRITE_TAC[IN_ELIM_THM; real_gt; NS_PRODUCT_LT_CLAUSES] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_MUL_LID; REAL_SUB_RZERO];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`x:real`; `--(&1 / &2) - &k`] HAS_REAL_DERIVATIVE_RPOW) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o BETA_RULE o SPEC `product {i | i < k} (\i. --(&1 / &2) - &i)` o
      MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ARITH `(a - k) - &1 = a - (k + &1)`] THEN
    REWRITE_TAC[REAL_MUL_AC];
    ALL_TAC] THEN
  GEN_TAC THEN
  EXISTS_TAC `sum (0..m) (\k. abs(product {i | i < k} (\i. --(&1 / &2) - &i)) *
                              (&1 / &2) rpow (--(&1 / &2) - &k))` THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs(product {i | i < k} (\i. --(&1 / &2) - &i)) *
              (&1 / &2) rpow (--(&1 / &2) - &k)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; RPOW_POS_LT] THEN
    REWRITE_TAC[REAL_ARITH `--(&1 / &2) - &k = --(&1 / &2 + &k)`; RPOW_NEG] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC];
    MP_TAC(ISPECL [`\k. abs(product {i | i < k} (\i. --(&1 / &2) - &i)) *
                        (&1 / &2) rpow (--(&1 / &2) - &k)`;
                   `sum (0..m) (\k. abs(product {i | i < k} (\i. --(&1 / &2) - &i)) *
                                    (&1 / &2) rpow (--(&1 / &2) - &k))`;
                   `0..m`] SUM_POS_BOUND) THEN
    REWRITE_TAC[FINITE_NUMSEG; REAL_LE_REFL; IN_NUMSEG; LE_0] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC RPOW_POS_LT THEN REAL_ARITH_TAC;
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let NS_T46L49X_PTEMP_EQ = prove
 (`!s (FF:real->real^M->real^N) GG.
     open s /\ (!t x. x IN s ==> FF t x = GG t x) /\ ns_l49x_ptemp s FF
     ==> ns_l49x_ptemp s GG`,
  REWRITE_TAC[ns_l49x_ptemp] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `(FF:real->real^M->real^N) t` THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) o
      SPEC `m:num`) THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `N:num`] THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
    EXISTS_TAC `(FF:real->real^M->real^N) t` THEN ASM_SIMP_TAC[]]);;

let NS_T46L49X_PTEMP_TRANSFER = prove
 (`!s (FF:real->real^M->real^N) GG.
     ns_l49x_ptemp s FF
     ==> open s /\ (!t x. x IN s ==> FF t x = GG t x) ==> ns_l49x_ptemp s GG`,
  MESON_TAC[NS_T46L49X_PTEMP_EQ]);;

let NS_T46L49X_IN_BOX2 = prove
 (`!D E1 (w:real^2). w IN interval(vector[--D; --E1], vector[D; E1]) <=>
                     abs(w$1) < D /\ abs(w$2) < E1`,
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN REAL_ARITH_TAC);;

let NS_T46L49X_K9_PTEMP = prove
 (`!j D E1 (b:real^2->real^1).
     &0 < D /\ &0 < E1 /\
     smooth_map_on (interval(vector[--D; --E1], vector[D; E1])) b /\
     (!m. ?A. ns_jet_bound m (interval(vector[--D; --E1], vector[D; E1])) b A)
     ==> ns_l49x_ptemp (interval(vector[--D; --E1], vector[D; E1]))
           (\t w. lift(ns_l49x_om j t w * drop(b(vector[w$1 * ns_l49x_mt t w; w$2]))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = interval(vector[--D; --E1], vector[D; E1]):real^2->bool` THEN
  SUBGOAL_THEN `open(P:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[OPEN_INTERVAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN P <=> abs(w$1) < D /\ abs(w$2) < E1` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[NS_T46L49X_IN_BOX2]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_ptemp (P:real^2->bool) (\t x. lift(x$1)) /\
                ns_l49x_ptemp (P:real^2->bool) (\t x. lift(x$2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46L49X_PTEMP_COORD THENL
     [EXISTS_TAC `D:real`; EXISTS_TAC `E1:real`] THEN
    ASM_SIMP_TAC[DIMINDEX_2; ARITH; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  (* 1 + t^2 x1^2 *)
  SUBGOAL_THEN `ns_l49x_ptemp (P:real^2->bool) (\t x. lift(&1 + t pow 2 * x$1 pow 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:real^2->bool`; `\t:real. \x:real^2. lift(&1)`;
                   `\t:real (x:real^2). drop(lift(t pow 2)) % lift(drop(lift(x$1)) pow 2)`]
      NS_T46L49X_PTEMP_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46L49X_PTEMP_CONST THEN REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
        GEN_TAC THEN EXISTS_TAC `norm(lift(&1))` THEN
        REWRITE_TAC[NS_T46L49X_JET_BOUND_CONST];
        MATCH_MP_TAC NS_T46L49X_PTEMP_MUL THEN ASM_REWRITE_TAC[NS_T46L49X_PTEMP_TPOW] THEN
        MATCH_MP_TAC NS_T46L49X_PTEMP_POW THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_T46L49X_PTEMP_TRANSFER) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP]];
    ALL_TAC] THEN
  (* m = (1 + t^2 x1^2) rpow (-1/2) *)
  X_CHOOSE_THEN `phi:num->real->real` STRIP_ASSUME_TAC NS_T46L49X_RPOWM_SEQ THEN
  SUBGOAL_THEN `ns_l49x_ptemp (P:real^2->bool) (\t x. lift(ns_l49x_mt t x))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:real^2->bool`; `{x:real | x > &1 / &2}`;
                   `\t:real (x:real^2). lift(&1 + t pow 2 * x$1 pow 2)`; `phi:num->real->real`]
      NS_T46L49X_PTEMP_COMPOSE_REAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_OPEN_HALFSPACE_GT; IN_ELIM_THM; LIFT_DROP; real_gt] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 / &2 < &1 + x`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_T46L49X_PTEMP_TRANSFER) THEN
      ASM_REWRITE_TAC[LIFT_DROP; ns_l49x_mt] THEN REPEAT STRIP_TAC THEN
      AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < &1 + x`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  (* omega *)
  SUBGOAL_THEN `ns_l49x_ptemp (P:real^2->bool) (\t x. lift(ns_l49x_om j t x))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:real^2->bool`;
                   `\t:real (x:real^2). lift(drop(lift(&1 + t pow 2 * x$1 pow 2)) pow j)`;
                   `\t:real (x:real^2). lift(drop(lift(ns_l49x_mt t x)) pow (j + 3))`]
      NS_T46L49X_PTEMP_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46L49X_PTEMP_POW THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_T46L49X_PTEMP_TRANSFER) THEN
      ASM_REWRITE_TAC[ns_l49x_om] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP]];
    ALL_TAC] THEN
  (* x1 * m *)
  SUBGOAL_THEN `ns_l49x_ptemp (P:real^2->bool) (\t x. lift(x$1 * ns_l49x_mt t x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:real^2->bool`; `\t:real (x:real^2). lift(x$1)`;
                   `\t:real (x:real^2). lift(ns_l49x_mt t x)`] NS_T46L49X_PTEMP_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_T46L49X_PTEMP_TRANSFER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP];
    ALL_TAC] THEN
  (* b(x1 m, x2) *)
  SUBGOAL_THEN `ns_l49x_ptemp (P:real^2->bool)
                  (\t x. (b:real^2->real^1)(vector[x$1 * ns_l49x_mt t x; x$2]))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:real^2->bool`; `P:real^2->bool`;
                   `\t:real (x:real^2). lift(x$1 * ns_l49x_mt t x)`;
                   `\t:real (x:real^2). lift(x$2)`; `b:real^2->real^1`]
      NS_T46L49X_PTEMP_COMPOSE2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LIFT_DROP; VECTOR_2] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
      MP_TAC(SPECL [`t:real`; `x:real^2`] NS_T46L49X_MT_PROPS) THEN STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < mm ==> abs mm = mm`] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `abs((x:real^2)$1)` THEN
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_T46L49X_PTEMP_TRANSFER) THEN
      ASM_REWRITE_TAC[LIFT_DROP]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:real^2->bool`; `\t:real (x:real^2). lift(ns_l49x_om j t x)`;
                 `\t:real (x:real^2). (b:real^2->real^1)(vector[x$1 * ns_l49x_mt t x; x$2])`]
    NS_T46L49X_PTEMP_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_T46L49X_PTEMP_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP]);;

(* ------------------------------------------------------------------------- *)
(* Joint smoothness of the integrand in (w, t) on {z | fstcart z IN P}.     *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_SL_RPOW = prove
 (`!s (f:real^M->real) a. open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(f x rpow a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `a:real`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46L49X_SL_COMPOSE2 = prove
 (`!s tt (f1:real^M->real) f2 (FF:real^2->real^1).
     open s /\ open tt /\ smooth_map_on s (\x. lift(f1 x)) /\ smooth_map_on s (\x. lift(f2 x)) /\
     smooth_map_on tt FF /\ (!x. x IN s ==> vector[f1 x; f2 x] IN tt)
     ==> smooth_map_on s (\x. FF(vector[f1 x; f2 x]))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `tt:real^2->bool`; `\x:real^M. lift(f1 x)`;
                 `\x:real^M. lift(f2 x)`; `FF:real^2->real^1`] NS_T46L49X_SMOOTH_COMPOSE2) THEN
  ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_T46L49X_FSTCART_COMPONENT = prove
 (`!(z:real^(M,N)finite_sum) k. 1 <= k /\ k <= dimindex(:M) ==> (fstcart z)$k = z$k`,
  SIMP_TAC[fstcart; LAMBDA_BETA]);;

let NS_T46L49X_SL_CART = prove
 (`!s k. open s /\ 1 <= k /\ k <= 2
         ==> smooth_map_on s (\z:real^(2,1)finite_sum. lift((fstcart z)$k)) /\
             smooth_map_on s (\z:real^(2,1)finite_sum. lift(drop(sndcart z)))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\z:real^(2,1)finite_sum. lift(z$k)` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; NS_T46L49X_FSTCART_COMPONENT; DIMINDEX_2];
    REWRITE_TAC[LIFT_DROP; ETA_AX] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `(:real^(2,1)finite_sum)` THEN
    REWRITE_TAC[TEXT_SMOOTH_MAP_ON_FSTCART_SNDCART; SUBSET_UNIV]]);;

let NS_T46L49X_K9_JOINT_SMOOTH = prove
 (`!c j D E1 (b:real^2->real^1).
     &0 < D /\ &0 < E1 /\
     smooth_map_on (interval(vector[--D; --E1], vector[D; E1])) b
     ==> open {z:real^(2,1)finite_sum | fstcart z IN interval(vector[--D; --E1], vector[D; E1])} /\
         smooth_map_on {z:real^(2,1)finite_sum | fstcart z IN interval(vector[--D; --E1], vector[D; E1])}
           (\z. lift(ns_l49x_k9 c j b (drop(sndcart z)) (fstcart z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = interval(vector[--D; --E1], vector[D; E1]):real^2->bool` THEN
  ABBREV_TAC `S3 = {z:real^(2,1)finite_sum | fstcart z IN P}` THEN
  SUBGOAL_THEN `open(P:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[OPEN_INTERVAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN P <=> abs(w$1) < D /\ abs(w$2) < E1` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[NS_T46L49X_IN_BOX2]; ALL_TAC] THEN
  SUBGOAL_THEN `open(S3:real^(2,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S3" THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`S3:real^(2,1)finite_sum->bool`; `1`] NS_T46L49X_SL_CART) THEN
  MP_TAC(SPECL [`S3:real^(2,1)finite_sum->bool`; `2`] NS_T46L49X_SL_CART) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (S3:real^(2,1)finite_sum->bool) sndcart` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(2,1)finite_sum)` THEN
    REWRITE_TAC[TEXT_SMOOTH_MAP_ON_FSTCART_SNDCART; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:real^(2,1)finite_sum. &0 < &1 + drop(sndcart z) pow 2 * (fstcart z)$1 pow 2`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < &1 + x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (S3:real^(2,1)finite_sum->bool)
                  (\z. lift(ns_l49x_mt (drop(sndcart z)) (fstcart z)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49x_mt] THEN MATCH_MP_TAC NS_T46L49X_SL_RPOW THEN
    ASM_REWRITE_TAC[] THEN NS_T46L49X_SL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49x_k9; ns_l49x_om] THEN
  NS_T46L49X_SL_TAC THEN
  MATCH_MP_TAC NS_T46L49X_SL_COMPOSE2 THEN EXISTS_TAC `P:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [NS_T46L49X_SL_TAC; ALL_TAC] THEN
  EXPAND_TAC "S3" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `z:real^(2,1)finite_sum` THEN ASM_REWRITE_TAC[VECTOR_2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
  MP_TAC(SPECL [`drop(sndcart(z:real^(2,1)finite_sum))`; `fstcart(z:real^(2,1)finite_sum)`]
    NS_T46L49X_MT_PROPS) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < mm ==> abs mm = mm`] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `abs((fstcart(z:real^(2,1)finite_sum))$1)` THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

(* Iterated partials of a smooth parameter integral over [a,b].              *)
let NS_T46L49X_PARAM_ITERATED = prove
 (`!V W a b (G:real^(M,1)finite_sum->real^1).
     open V /\ open W /\ smooth_map_on W G /\
     (!w s. w IN V /\ s IN real_interval[a,b] ==> pastecart w (lift s) IN W)
     ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
             ==> !w. w IN V
                     ==> iterated_partial l
                           (\w. lift(real_integral (real_interval[a,b])
                                       (\s. drop(G(pastecart w (lift s)))))) w =
                         lift(real_integral (real_interval[a,b])
                                (\s. drop(iterated_partial l G (pastecart w (lift s)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; ALL] THEN
  STRIP_TAC THEN X_GEN_TAC `w:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `partial_derivative h
      (\w. lift(real_integral (real_interval[a,b])
                 (\s. drop(iterated_partial t (G:real^(M,1)finite_sum->real^1)
                             (pastecart w (lift s)))))) w` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `V:real^M->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^M->bool`; `W:real^(M,1)finite_sum->bool`; `a:real`; `b:real`;
                 `iterated_partial t (G:real^(M,1)finite_sum->real^1)`]
    NS_PARAM_REAL_INTEGRAL_SMOOTH) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL] THEN
  DISCH_THEN(MP_TAC o SPECL [`w:real^M`; `h:num`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`iterated_partial t (G:real^(M,1)finite_sum->real^1)`; `lift s`;
                 `w:real^M`; `h:num`] TEXT_PARTIAL_DERIVATIVE_SLICE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
    SIMP_TAC[]]);;

(* Iterated partials of a slice y -> G(y, c) are those of G (first block).  *)
let NS_T46L49X_SLICE_ITERATED = prove
 (`!W (G:real^(M,N)finite_sum->real^P) c.
     open W /\ smooth_map_on W G
     ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
             ==> !y. pastecart y c IN W
                     ==> iterated_partial l (\y. G(pastecart y c)) y =
                         iterated_partial l G (pastecart y c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {y:real^M | pastecart y (c:real^N) IN W}` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_AT_ID; CONTINUOUS_CONST];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; ALL] THEN
  STRIP_TAC THEN X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `partial_derivative h
                (\y. iterated_partial t (G:real^(M,N)finite_sum->real^P) (pastecart y c)) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{y:real^M | pastecart y (c:real^N) IN W}` THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    MP_TAC(ISPECL [`iterated_partial t (G:real^(M,N)finite_sum->real^P)`; `c:real^N`;
                   `y:real^M`; `h:num`] TEXT_PARTIAL_DERIVATIVE_SLICE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `W:real^(M,N)finite_sum->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
      SIMP_TAC[]]]);;

let NS_T46L49X_SLICE_INTEGRABLE = prove
 (`!W (H:real^(M,1)finite_sum->real^1) w a b.
     H continuous_on W /\
     (!s. s IN real_interval[a,b] ==> pastecart w (lift s) IN W)
     ==> (\s. drop(H(pastecart w (lift s)))) real_integrable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON; o_DEF; LIFT_DROP] THEN
  SUBGOAL_THEN `(\x:real^1. (H:real^(M,1)finite_sum->real^1)(pastecart w x)) =
                H o (\x. pastecart w x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_PASTECART THEN REWRITE_TAC[CONTINUOUS_AT_ID; CONTINUOUS_CONST];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE_LIFT_DROP] THEN
    X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
    SUBGOAL_THEN `v = lift(drop v)` SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Summability of polynomial times Gaussian weights.                         *)
let NS_T46L49X_GAUSS_SUMMABLE = prove
 (`!c N. &0 < c
         ==> real_summable (from 0)
               (\n. (&n + &1) * (&1 + (&n + &1) pow 2) pow N * exp(--(c * &n pow 2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n. &(2 * N + 1) pow (2 * N + 1) * exp(&2 + inv c) * exp(--(&1)) pow n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
    MATCH_MP_TAC REAL_SUMMABLE_GP THEN REWRITE_TAC[REAL_ABS_EXP] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (&n + &1) * (&1 + (&n + &1) pow 2) pow N * exp(--(c * &n pow 2))`
  ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN
    MP_TAC(SPEC `&n + &1` REAL_LE_POW_2) THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  SUBGOAL_THEN `(&n + &1) * (&1 + (&n + &1) pow 2) pow N <= (&n + &2) pow (2 * N + 1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(&n + &2) pow (2 * N + 1) = (&n + &2) * ((&n + &2) pow 2) pow N`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_POW; REAL_POW_ADD; REAL_POW_1] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN MP_TAC(SPEC `&n + &1` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
       [MP_TAC(SPEC `&n + &1` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        REWRITE_TAC[REAL_POW_2] THEN MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2 * N + 1`; `&n + &2`] CUTOFF_POW_LE_EXP) THEN
  ANTS_TAC THENL [MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `exp(&n + &2) * exp(--(c * &n pow 2)) <= exp(&2 + inv c) * exp(--(&1)) pow n`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `&0 <= c * (&n - inv c) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `c * inv c = &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`inv c`, `ic:real`) THEN GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_POW_2] THEN
    SUBGOAL_THEN `c * (&n - ic) * (&n - ic) = c * &n * &n - &2 * &n * (c * ic) + ic * (c * ic)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&n + &2) pow (2 * N + 1) * exp(--(c * &n pow 2))` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE; GSYM REAL_MUL_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&(2 * N + 1) pow (2 * N + 1) * exp(&n + &2)) * exp(--(c * &n pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POS]]);;

(* The integrand at a point of the slice, as a multiple of the tempered    *)
(* family.                                                                  *)
let NS_T46L49X_K9_SLICE = prove
 (`!c j (b:real^2->real^1) s.
     (\w. lift(drop((\z:real^(2,1)finite_sum. lift(ns_l49x_k9 c j b (drop(sndcart z)) (fstcart z)))
                    (pastecart w (lift s))))) =
     (\w. (&2 * s * exp(--(c * s pow 2))) %
          lift(ns_l49x_om j s w * drop(b(vector[w$1 * ns_l49x_mt s w; w$2]))))`,
  REWRITE_TAC[FUN_EQ_THM; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP; ns_l49x_k9] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; REAL_MUL_ASSOC]);;

let NS_T46L49X_REAL_SUMMABLE_LIFT = prove
 (`!s (f:num->real). real_summable s f ==> summable s (\n. lift(f n))`,
  REWRITE_TAC[REAL_SUMMABLE; o_DEF]);;

(* The slice partials of the joint integrand are multiples of those of the *)
(* tempered family.                                                         *)
let NS_T46L49X_K9_ITER_SLICE = prove
 (`!c j D E1 (b:real^2->real^1) l s x.
     &0 < D /\ &0 < E1 /\
     smooth_map_on (interval(vector[--D; --E1], vector[D; E1])) b /\
     (!m. ?A. ns_jet_bound m (interval(vector[--D; --E1], vector[D; E1])) b A) /\
     ALL (\i. 1 <= i /\ i <= 2) l /\ x IN interval(vector[--D; --E1], vector[D; E1])
     ==> iterated_partial l
           (\z:real^(2,1)finite_sum. lift(ns_l49x_k9 c j b (drop(sndcart z)) (fstcart z)))
           (pastecart x (lift s)) =
         (&2 * s * exp(--(c * s pow 2))) %
         iterated_partial l
           (\w. lift(ns_l49x_om j s w * drop(b(vector[w$1 * ns_l49x_mt s w; w$2])))) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `j:num`; `D:real`; `E1:real`; `b:real^2->real^1`]
    NS_T46L49X_K9_JOINT_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{z:real^(2,1)finite_sum | fstcart z IN interval(vector[--D; --E1], vector[D; E1])}`;
                 `\z:real^(2,1)finite_sum. lift(ns_l49x_k9 c j b (drop(sndcart z)) (fstcart z))`;
                 `lift s`] NS_T46L49X_SLICE_ITERATED) THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^2`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP] THEN
  SUBGOAL_THEN
   `(\y. lift(ns_l49x_k9 c j (b:real^2->real^1) s y)) =
    (\w. (&2 * s * exp(--(c * s pow 2))) %
         lift(ns_l49x_om j s w * drop(b(vector[w$1 * ns_l49x_mt s w; w$2]))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_l49x_k9; GSYM LIFT_CMUL; REAL_MUL_ASSOC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `interval(vector[--D; --E1], vector[D; E1]):real^2->bool`;
                 `&2 * s * exp(--(c * s pow 2))`;
                 `\w. lift(ns_l49x_om j s w * drop((b:real^2->real^1)
                                                   (vector[w$1 * ns_l49x_mt s w; w$2])))`]
    NS_T46L49X_ITERATED_PARTIAL_CMUL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[OPEN_INTERVAL] THEN
    MP_TAC(SPECL [`j:num`; `D:real`; `E1:real`; `b:real^2->real^1`] NS_T46L49X_K9_PTEMP) THEN
    ASM_REWRITE_TAC[ns_l49x_ptemp] THEN SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPEC `x:real^2`) THEN ASM_REWRITE_TAC[]]);;

let NS_T46L49X_GAUSS_WEIGHT_BOUND = prove
 (`!c C N n s. &0 < c /\ &0 <= C /\ &n <= s /\ s <= &n + &1
               ==> abs(&2 * s * exp(--(c * s pow 2))) * (C * (&1 + s pow 2) pow N) <=
                   &2 * C * ((&n + &1) * (&1 + (&n + &1) pow 2) pow N *
                             exp(--(c * &n pow 2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= s` ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_EXP;
               REAL_ARITH `&0 <= s ==> abs s = s`] THEN
  SUBGOAL_THEN `exp(--(c * s pow 2)) <= exp(--(c * &n pow 2)) /\
                (&1 + s pow 2) pow N <= (&1 + (&n + &1) pow 2) pow N`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS];
      MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
       [MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `x <= y ==> &1 + x <= &1 + y`) THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= exp(--(c * s pow 2)) /\ &0 <= (&1 + s pow 2) pow N`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_POS_LE] THEN MATCH_MP_TAC REAL_POW_LE THEN
    MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * s * exp(--(c * s pow 2))) * (C * (&1 + s pow 2) pow N) =
                &2 * C * (s * (&1 + s pow 2) pow N * exp(--(c * s pow 2)))`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[REAL_LE_MUL]);;

let NS_T46L49X_BN_ITER_BOUND = prove
 (`!c j D E1 (b:real^2->real^1) C N l n x.
     &0 < c /\ &0 < D /\ &0 < E1 /\ &0 <= C /\
     smooth_map_on (interval(vector[--D; --E1], vector[D; E1])) b /\
     (!m. ?A. ns_jet_bound m (interval(vector[--D; --E1], vector[D; E1])) b A) /\
     (!t. ns_jet_bound (LENGTH l) (interval(vector[--D; --E1], vector[D; E1]))
            (\w. lift(ns_l49x_om j t w * drop(b(vector[w$1 * ns_l49x_mt t w; w$2]))))
            (C * (&1 + t pow 2) pow N)) /\
     ALL (\i. 1 <= i /\ i <= 2) l /\ x IN interval(vector[--D; --E1], vector[D; E1])
     ==> norm(iterated_partial l
                (\w. lift(real_integral (real_interval[&n,&n + &1])
                           (\t. ns_l49x_k9 c j b t w))) x) <=
         &2 * C * ((&n + &1) * (&1 + (&n + &1) pow 2) pow N * exp(--(c * &n pow 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `j:num`; `D:real`; `E1:real`; `b:real^2->real^1`]
    NS_T46L49X_K9_JOINT_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\w. lift(real_integral (real_interval[&n,&n + &1]) (\t. ns_l49x_k9 c j b t w))) =
    (\w. lift(real_integral (real_interval[&n,&n + &1])
               (\s. drop((\z:real^(2,1)finite_sum. lift(ns_l49x_k9 c j b (drop(sndcart z)) (fstcart z)))
                         (pastecart w (lift s))))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`interval(vector[--D; --E1], vector[D; E1]):real^2->bool`;
                 `{z:real^(2,1)finite_sum | fstcart z IN interval(vector[--D; --E1], vector[D; E1])}`;
                 `&n`; `&n + &1`;
                 `\z:real^(2,1)finite_sum. lift(ns_l49x_k9 c j b (drop(sndcart z)) (fstcart z))`]
    NS_T46L49X_PARAM_ITERATED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[OPEN_INTERVAL; IN_ELIM_THM; FSTCART_PASTECART] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[DIMINDEX_2] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
  MATCH_MP_TAC(REAL_ARITH `abs x <= b * ((&n + &1) - &n) ==> abs x <= b`) THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN
  EXISTS_TAC `\s. drop(iterated_partial l
                        (\z:real^(2,1)finite_sum. lift(ns_l49x_k9 c j b (drop(sndcart z)) (fstcart z)))
                        (pastecart x (lift s)))` THEN
  REPEAT CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE; REAL_POS] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN
    MP_TAC(SPEC `&n + &1` REAL_LE_POW_2) THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
    REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC NS_T46L49X_SLICE_INTEGRABLE THEN
    EXISTS_TAC `{z:real^(2,1)finite_sum | fstcart z IN interval(vector[--D; --E1], vector[D; E1])}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
    ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `j:num`; `D:real`; `E1:real`; `b:real^2->real^1`;
                `l:num list`; `s:real`; `x:real^2`] NS_T46L49X_K9_ITER_SLICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DROP_CMUL] THEN GEN_REWRITE_TAC LAND_CONV [REAL_ABS_MUL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs(&2 * s * exp(--(c * s pow 2))) * (C * (&1 + s pow 2) pow N)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(iterated_partial l
                  (\w. lift(ns_l49x_om j s w * drop((b:real^2->real^1)
                               (vector[w$1 * ns_l49x_mt s w; w$2])))) x)` THEN
    CONJ_TAC THENL [REWRITE_TAC[drop; COMPONENT_LE_NORM]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ns_jet_bound] o SPEC `s:real`) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[DIMINDEX_2; LE_REFL];
    MATCH_MP_TAC NS_T46L49X_GAUSS_WEIGHT_BOUND THEN ASM_REWRITE_TAC[]]);;

let NS_T46L49X_BN_SMOOTH = prove
 (`!c j D E1 (b:real^2->real^1) a1 a2.
     &0 < D /\ &0 < E1 /\ smooth_map_on (interval(vector[--D; --E1], vector[D; E1])) b
     ==> smooth_map_on (interval(vector[--D; --E1], vector[D; E1]))
           (\w. lift(real_integral (real_interval[a1,a2]) (\t. ns_l49x_k9 c j b t w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `j:num`; `D:real`; `E1:real`; `b:real^2->real^1`]
    NS_T46L49X_K9_JOINT_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`interval(vector[--D; --E1], vector[D; E1]):real^2->bool`;
                 `{z:real^(2,1)finite_sum | fstcart z IN interval(vector[--D; --E1], vector[D; E1])}`;
                 `a1:real`; `a2:real`;
                 `\z:real^(2,1)finite_sum. lift(ns_l49x_k9 c j b (drop(sndcart z)) (fstcart z))`]
    NS_PARAM_REAL_INTEGRAL_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[OPEN_INTERVAL; IN_ELIM_THM; FSTCART_PASTECART] THEN MESON_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]);;

let NS_T46L49X_A9_SERIES = prove
 (`!c j D E1 (b:real^2->real^1).
     &0 < c /\ &0 < D /\ &0 < E1 /\
     smooth_map_on (interval(vector[--D; --E1], vector[D; E1])) b /\
     (!m. ?A. ns_jet_bound m (interval(vector[--D; --E1], vector[D; E1])) b A)
     ==> smooth_map_on (interval(vector[--D; --E1], vector[D; E1]))
           (\w. infsum (from 0)
                  (\n. lift(real_integral (real_interval[&n,&n + &1])
                              (\t. ns_l49x_k9 c j b t w)))) /\
         !w. w IN interval(vector[--D; --E1], vector[D; E1])
             ==> ((\n. lift(real_integral (real_interval[&n,&n + &1])
                             (\t. ns_l49x_k9 c j b t w))) sums
                  infsum (from 0)
                    (\n. lift(real_integral (real_interval[&n,&n + &1])
                              (\t. ns_l49x_k9 c j b t w)))) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`interval(vector[--D; --E1], vector[D; E1]):real^2->bool`;
                 `\n w. lift(real_integral (real_interval[&n,&n + &1])
                              (\t. ns_l49x_k9 c j (b:real^2->real^1) t w))`]
    SMOOTH_MAP_ON_SERIES) THEN
  REWRITE_TAC[DIMINDEX_2; OPEN_INTERVAL] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC NS_T46L49X_BN_SMOOTH THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`j:num`; `D:real`; `E1:real`; `b:real^2->real^1`] NS_T46L49X_K9_PTEMP) THEN
    ASM_REWRITE_TAC[ns_l49x_ptemp] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) o
      SPEC `LENGTH(l:num list)` o CONJUNCT2) THEN
    EXISTS_TAC `\n. &2 * C * ((&n + &1) * (&1 + (&n + &1) pow 2) pow N *
                              exp(--(c * &n pow 2)))` THEN
    EXISTS_TAC `0` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_REAL_SUMMABLE_LIFT THEN
      MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
      MATCH_MP_TAC NS_T46L49X_GAUSS_SUMMABLE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `x:real^2`] THEN STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC NS_T46L49X_BN_ITER_BOUND THEN
    MAP_EVERY EXISTS_TAC [`D:real`; `E1:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o BETA_RULE) (MP_TAC o BETA_RULE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `w:real^2`]) THEN
  ASM_REWRITE_TAC[ALL; iterated_partial]);;

(* ------------------------------------------------------------------------- *)
(* The flat integrand u -> flatw c u * u^(-j) is differentiable everywhere.  *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_FLATPOW_DERIV = prove
 (`!c j x. &0 < c ==> (\u. ns_bp_flatw c u * inv(u pow j)) real_differentiable (atreal x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_differentiable] THEN
  ASM_CASES_TAC `x = &0` THENL
   [EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CUTOFF_DERIV_AT_0 THEN
    MP_TAC(ISPECL [`\y:real. y pow j`; `c:real`] NS_T46L49X_POLY_EXP2_BOUND) THEN
    ASM_SIMP_TAC[POLYNOMIAL_FUNCTION_POW; POLYNOMIAL_FUNCTION_ID] THEN
    DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN EXISTS_TAC `C:real` THEN CONJ_TAC THENL
     [SIMP_TAC[ns_bp_flatw; REAL_MUL_LZERO];
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `x = y ==> abs x <= b ==> abs y <= b`) THEN
      ASM_SIMP_TAC[ns_bp_flatw; REAL_ARITH `&0 < t ==> ~(t <= &0)`] THEN
      REWRITE_TAC[REAL_POW_INV; real_div; REAL_MUL_SYM]];
    ALL_TAC] THEN
  ASM_CASES_TAC `x < &0` THENL
   [EXISTS_TAC `&0` THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\u:real. &0`; `--x:real`] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `y <= &0` (fun th -> SIMP_TAC[th; ns_bp_flatw; REAL_MUL_LZERO]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real. y pow j`; `\y:real. &j * y pow (j - 1)`; `c:real`; `x:real`]
    NS_T46L49X_HAS_DERIV_POLY_EXP2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    MP_TAC(ISPECL [`\y:real. y`; `&1`; `y:real`; `j:num`] HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_RID];
    ALL_TAC] THEN
  DISCH_TAC THEN EXISTS_TAC
   `inv x pow 2 * (&2 * c * inv x * (\y:real. y pow j) (inv x) - (\y. &j * y pow (j - 1)) (inv x)) *
    exp(--(c * inv x pow 2))` THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\x. (\y:real. y pow j) (inv x) * exp(--(c * inv x pow 2))`; `x:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ns_bp_flatw; REAL_ARITH `&0 < y ==> ~(y <= &0)`] THEN
  REWRITE_TAC[REAL_POW_INV; real_div; REAL_MUL_SYM]);;

let NS_T46L49X_FLATPOW_CONT = prove
 (`!c j s. &0 < c ==> (\u. ns_bp_flatw c u * inv(u pow j)) real_continuous_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `(:real)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  SIMP_TAC[REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT; REAL_OPEN_UNIV; IN_UNIV] THEN
  GEN_TAC THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL THEN
  ASM_SIMP_TAC[NS_T46L49X_FLATPOW_DERIV]);;

(* ------------------------------------------------------------------------- *)
(* The substitution u = d m(t), m = (1 + d^2 t^2)^(-1/2): derivative and    *)
(* the transformed integrand.                                               *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_A9_ALG = prove
 (`!c j d t mt g bv.
     &0 < d /\ &0 < mt /\ mt pow 2 * g = &1 /\ g = &1 + t pow 2 * d pow 2
     ==> --((exp(--(c / (d * mt) pow 2)) * inv((d * mt) pow j) * bv) *
            --(t * d pow 3 * mt pow 3)) =
         (inv(&2) * exp(--(c / d pow 2)) * d pow 3 / d pow j) *
         (&2 * t * exp(--(c * t pow 2)) * (g pow j * mt pow (j + 3)) * bv)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--(c / (d * mt) pow 2) = --(c / d pow 2) + --(c * t pow 2)` SUBST1_TAC THENL
   [UNDISCH_TAC `mt pow 2 * g = &1` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < d` THEN UNDISCH_TAC `&0 < mt` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN
  SUBGOAL_THEN `(g:real) pow j * mt pow j * mt pow j = &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `(mt pow 2 * g) pow j = &1` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_POW_ONE]; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL; REAL_POW_POW] THEN
    REWRITE_TAC[ARITH_RULE `2 * j = j + j`; REAL_POW_ADD] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv((d * mt) pow j) = inv(d pow j) * (g pow j * mt pow j)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL; REAL_INV_MUL] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC REAL_MUL_LINV_UNIQ THEN ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD] THEN
  SUBGOAL_THEN `~(d pow j = &0)` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_NZ THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_T46L49X_MT_DERIV = prove
 (`!d eta t. ((\t. d * ns_l49x_mt t (vector[d; eta])) has_real_derivative
              --(t * d pow 3 * ns_l49x_mt t (vector[d; eta]) pow 3)) (atreal t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49x_mt; VECTOR_2] THEN
  SUBGOAL_THEN `&0 < &1 + t pow 2 * d pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < &1 + x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t. &1 + t pow 2 * d pow 2) has_real_derivative (&2 * t * d pow 2)) (atreal t)`
  ASSUME_TAC THENL
   [REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&1 + t pow 2 * d pow 2`; `--(&1 / &2)`] HAS_REAL_DERIVATIVE_RPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\t. &1 + t pow 2 * d pow 2`; `\x. x rpow (--(&1 / &2))`;
                 `&2 * t * d pow 2`;
                 `--(&1 / &2) * (&1 + t pow 2 * d pow 2) rpow (--(&1 / &2) - &1)`;
                 `t:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  ASM_REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `d:real` o MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(&1 + t pow 2 * d pow 2) rpow (--(&1 / &2) - &1) =
                ((&1 + t pow 2 * d pow 2) rpow (--(&1 / &2))) pow 3`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE; GSYM RPOW_POW] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_T46L49X_INTEGRAL_DIV = prove
 (`!f K a b v. ~(K = &0)
               ==> ((\t. K * f t) has_real_integral v) (real_interval[a,b])
               ==> K * real_integral (real_interval[a,b]) f = v`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `inv K:real` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_LID]);;

let NS_T46L49X_A9_PIECE = prove
 (`!c j D E1 D1 (b:real^2->real^1) d eta n.
     &0 < c /\ &0 < d /\ d < D1 /\ D1 < D /\ abs eta < E1 /\
     smooth_map_on (interval(vector[--D; --E1], vector[D; E1])) b
     ==> inv(&2) * ns_bp_flatw c d * d rpow (&3 - &j) *
         real_integral (real_interval[&n,&n + &1]) (\t. ns_l49x_k9 c j b t (vector[d; eta])) =
         real_integral (real_interval[&0, d * ns_l49x_mt (&n) (vector[d; eta])])
           (\u. ns_bp_flatw c u * inv(u pow j) * drop(b(vector[u; eta]))) -
         real_integral (real_interval[&0, d * ns_l49x_mt (&n + &1) (vector[d; eta])])
           (\u. ns_bp_flatw c u * inv(u pow j) * drop(b(vector[u; eta])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `fF = \u. ns_bp_flatw c u * inv(u pow j) * drop((b:real^2->real^1)(vector[u; eta]))` THEN
  ABBREV_TAC `FF = \x. real_integral (real_interval[&0,x]) (fF:real->real)` THEN
  SUBGOAL_THEN `!x. real_integral (real_interval[&0,x]) (\u. ns_bp_flatw c u * inv(u pow j) *
                       drop((b:real^2->real^1)(vector[u; eta]))) = (FF:real->real) x`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MAP_EVERY EXPAND_TAC ["FF"; "fF"] THEN REWRITE_TAC[]; ALL_TAC] THEN
  (* continuity of the integrand on [0, D1] *)
  SUBGOAL_THEN `(fF:real->real) real_continuous_on real_interval[&0,D1]` ASSUME_TAC THENL
   [SUBGOAL_THEN `(fF:real->real) =
                  (\u. (ns_bp_flatw c u * inv(u pow j)) * drop((b:real^2->real^1)(vector[u; eta])))`
    SUBST1_TAC THENL [EXPAND_TAC "fF" THEN REWRITE_TAC[FUN_EQ_THM; REAL_MUL_ASSOC]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_SIMP_TAC[NS_T46L49X_FLATPOW_CONT] THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON; o_DEF; LIFT_DROP] THEN
    SUBGOAL_THEN `(\x:real^1. (b:real^2->real^1)(vector[drop x; eta])) =
                  b o (\x. vector[drop x; eta])` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC NS_T46L49X_SMOOTH_VECTOR2 THEN
      REWRITE_TAC[OPEN_UNIV; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX; SMOOTH_MAP_ON_CONST];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval(vector[--D; --E1], vector[D; E1]):real^2->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE_LIFT_DROP; NS_T46L49X_IN_BOX2;
                  VECTOR_2; IN_REAL_INTERVAL; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* derivative of the primitive inside (0, D1) *)
  SUBGOAL_THEN `!x. &0 < x /\ x < D1 ==> ((FF:real->real) has_real_derivative fF x) (atreal x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`fF:real->real`; `&0`; `D1:real`] REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real`) THEN
    ANTS_TAC THENL [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `real_interval(&0,D1)` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_DERIVATIVE_WITHIN_SUBSET)) THEN
    REWRITE_TAC[REAL_INTERVAL_OPEN_SUBSET_CLOSED] THEN
    EXPAND_TAC "FF" THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN THEN
    ASM_REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL];
    ALL_TAC] THEN
  (* the substitution u = d m(t) *)
  ABBREV_TAC `uu = \t. d * ns_l49x_mt t (vector[d; eta])` THEN
  SUBGOAL_THEN `!t. &0 < (uu:real->real) t /\ uu t <= d` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "uu" THEN
    MP_TAC(SPECL [`t:real`; `vector[d; eta]:real^2`] NS_T46L49X_MT_PROPS) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:real. ((\t. --((FF:real->real)((uu:real->real) t))) has_real_derivative
                    --((fF:real->real)((uu:real->real) t) * --(t * d pow 3 * ns_l49x_mt t (vector[d; eta]) pow 3)))
                   (atreal t)`
  (LABEL_TAC "DV") THENL
   [GEN_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN
    MP_TAC(ISPECL [`uu:real->real`; `FF:real->real`;
                   `--(t * d pow 3 * ns_l49x_mt t (vector[d; eta]) pow 3)`;
                   `(fF:real->real)((uu:real->real) t)`; `t:real`] REAL_DIFF_CHAIN_ATREAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "uu" THEN REWRITE_TAC[NS_T46L49X_MT_DERIV];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `d:real` THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[o_DEF; ETA_AX]];
    ALL_TAC] THEN
  (* the transformed integrand *)
  SUBGOAL_THEN
   `!t:real. --((fF:real->real)((uu:real->real) t) *
               --(t * d pow 3 * ns_l49x_mt t (vector[d; eta]) pow 3)) =
             (inv(&2) * ns_bp_flatw c d * d rpow (&3 - &j)) *
             ns_l49x_k9 c j b t (vector[d; eta])`
  (LABEL_TAC "TR") THENL
   [GEN_TAC THEN MAP_EVERY EXPAND_TAC ["fF"; "uu"] THEN
    MP_TAC(SPECL [`t:real`; `vector[d; eta]:real^2`] NS_T46L49X_MT_PROPS) THEN
    REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ns_bp_flatw; REAL_LT_MUL; REAL_ARITH `&0 < x ==> ~(x <= &0)`] THEN
    ASM_SIMP_TAC[RPOW_SUB; RPOW_POW] THEN
    REWRITE_TAC[ns_l49x_k9; ns_l49x_om; VECTOR_2] THEN
    MP_TAC(SPECL [`c:real`; `j:num`; `d:real`; `t:real`; `ns_l49x_mt t (vector[d; eta])`;
                  `&1 + t pow 2 * d pow 2`;
                  `drop((b:real^2->real^1)(vector[d * ns_l49x_mt t (vector[d; eta]); eta]))`]
      NS_T46L49X_A9_ALG) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_ASSOC];
    ALL_TAC] THEN
  (* fundamental theorem on [n, n+1] *)
  MP_TAC(ISPECL [`\t. --((FF:real->real)((uu:real->real) t))`;
                 `\t. (inv(&2) * ns_bp_flatw c d * d rpow (&3 - &j)) *
                      ns_l49x_k9 c j (b:real^2->real^1) t (vector[d; eta])`;
                 `&n`; `&n + &1`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_ARITH `x <= x + &1`] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    USE_THEN "TR" (fun th -> REWRITE_TAC[GSYM th]) THEN USE_THEN "DV" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(inv(&2) * ns_bp_flatw c d * d rpow (&3 - &j) = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ns_bp_flatw; REAL_ARITH `&0 < x ==> ~(x <= &0)`; REAL_ENTIRE;
                 REAL_EXP_NZ; RPOW_POS_LT; REAL_LT_IMP_NZ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MATCH_MP NS_T46L49X_INTEGRAL_DIV (ASSUME
    `~(inv(&2) * ns_bp_flatw c d * d rpow (&3 - &j) = &0)`))) THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY EXPAND_TAC ["FF"; "uu"] THEN REAL_ARITH_TAC);;

let NS_T46L49X_FF_CONT = prove
 (`!c j D E1 D1 (b:real^2->real^1) eta.
     &0 < c /\ D1 < D /\ abs eta < E1 /\
     smooth_map_on (interval(vector[--D; --E1], vector[D; E1])) b
     ==> (\u. ns_bp_flatw c u * inv(u pow j) * drop(b(vector[u; eta])))
           real_continuous_on real_interval[&0,D1]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\u. ns_bp_flatw c u * inv(u pow j) * drop((b:real^2->real^1)(vector[u; eta]))) =
                (\u. (ns_bp_flatw c u * inv(u pow j)) * drop(b(vector[u; eta])))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; REAL_MUL_ASSOC]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_SIMP_TAC[NS_T46L49X_FLATPOW_CONT] THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON; o_DEF; LIFT_DROP] THEN
  SUBGOAL_THEN `(\x:real^1. (b:real^2->real^1)(vector[drop x; eta])) =
                b o (\x. vector[drop x; eta])` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC NS_T46L49X_SMOOTH_VECTOR2 THEN
    REWRITE_TAC[OPEN_UNIV; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX; SMOOTH_MAP_ON_CONST];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval(vector[--D; --E1], vector[D; E1]):real^2->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE_LIFT_DROP; NS_T46L49X_IN_BOX2;
                VECTOR_2; IN_REAL_INTERVAL; LIFT_DROP] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L49X_REALLIM_LIFT = prove
 (`!(f:A->real) l net. (f ---> l) net ==> ((\x. lift(f x)) --> lift l) net`,
  REWRITE_TAC[TENDSTO_REAL; o_DEF]);;

let NS_T46L49X_A9_IDENTITY = prove
 (`!c j D E1 D1 (b:real^2->real^1) d eta Bv.
     &0 < c /\ &0 < d /\ d < D1 /\ D1 < D /\ abs eta < E1 /\
     smooth_map_on (interval(vector[--D; --E1], vector[D; E1])) b /\
     ((\n. lift(real_integral (real_interval[&n,&n + &1])
                 (\t. ns_l49x_k9 c j b t (vector[d; eta])))) sums Bv) (from 0)
     ==> real_integral (real_interval[&0,d])
           (\u. ns_bp_flatw c u * inv(u pow j) * drop(b(vector[u; eta]))) =
         inv(&2) * ns_bp_flatw c d * d rpow (&3 - &j) * drop Bv`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `j:num`; `D:real`; `E1:real`; `D1:real`; `b:real^2->real^1`;
                `eta:real`] NS_T46L49X_FF_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `fF = \u. ns_bp_flatw c u * inv(u pow j) * drop((b:real^2->real^1)(vector[u; eta]))` THEN
  (* a bound for fF on [0, D1] *)
  SUBGOAL_THEN `?M. !x. x IN real_interval[&0,D1] ==> abs((fF:real->real) x) <= M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`fF:real->real`; `real_interval[&0,D1]`] REAL_COMPACT_CONTINUOUS_IMAGE) THEN
    ASM_REWRITE_TAC[REAL_COMPACT_INTERVAL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[real_bounded; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= D1
                    ==> abs(real_integral (real_interval[&0,x]) (fF:real->real)) <= M * x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `a <= M * (x - &0) ==> a <= M * x`) THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN EXISTS_TAC `fF:real->real` THEN
    ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN REPEAT CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `abs((fF:real->real) (&0))` THEN REWRITE_TAC[REAL_ABS_POS] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `real_interval[&0,D1]` THEN
      ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the nodes un n *)
  SUBGOAL_THEN `!n. &0 < d * ns_l49x_mt (&n) (vector[d; eta]) /\
                    d * ns_l49x_mt (&n) (vector[d; eta]) <= d /\
                    &n * (d * ns_l49x_mt (&n) (vector[d; eta])) <= &1`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`&n`; `vector[d; eta]:real^2`] NS_T46L49X_MT_PROPS) THEN
    REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ABBREV_TAC `mm = ns_l49x_mt (&n) (vector[d; eta])` THEN
    MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[ARITH_EQ; REAL_POS; REAL_POW_ONE] THEN
    SUBGOAL_THEN `(&n * d * mm) pow 2 <= mm pow 2 * (&1 + &n pow 2 * d pow 2)` MP_TAC THENL
     [REWRITE_TAC[REAL_POW_MUL] THEN
      MP_TAC(SPEC `mm:real` REAL_LE_POW_2) THEN
      SPEC_TAC(`mm pow 2`, `q:real`) THEN GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= q * &1` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_MUL_RID]; REAL_ARITH_TAC];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* convergence of the primitive along the nodes *)
  SUBGOAL_THEN
   `((\n. lift(real_integral (real_interval[&0, d * ns_l49x_mt (&n) (vector[d; eta])])
                 (fF:real->real))) --> vec 0) sequentially`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LIM_NULL_COMPARISON THEN EXISTS_TAC `\n. M * inv(&n)` THEN CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `M * (d * ns_l49x_mt (&n) (vector[d; eta]))` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `abs((fF:real->real) (&0))` THEN
        REWRITE_TAC[REAL_ABS_POS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `inv(x:real) = &1 / x`] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM LIFT_NUM] THEN MATCH_MP_TAC NS_T46L49X_REALLIM_LIFT THEN
      SUBGOAL_THEN `&0 = M * &0` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REALLIM_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_N]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o BETA_RULE o SPEC `0` o MATCH_MP SERIES_DIFFS) THEN
  SUBGOAL_THEN `d * ns_l49x_mt (&0) (vector[d; eta]) = d` SUBST1_TAC THENL
   [REWRITE_TAC[ns_l49x_mt; REAL_ARITH `&0 pow 2 = &0`; REAL_MUL_LZERO; REAL_ADD_RID;
                RPOW_ONE; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. lift(real_integral (real_interval[&0, d * ns_l49x_mt (&n) (vector[d; eta])]) fF) -
        lift(real_integral (real_interval[&0, d * ns_l49x_mt (&(n + 1)) (vector[d; eta])]) fF) =
        (inv(&2) * ns_bp_flatw c d * d rpow (&3 - &j)) %
        lift(real_integral (real_interval[&n,&n + &1])
              (\t. ns_l49x_k9 c j (b:real^2->real^1) t (vector[d; eta])))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM LIFT_SUB; GSYM LIFT_CMUL; LIFT_EQ] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_MUL_ASSOC] THEN
    CONV_TAC SYM_CONV THEN EXPAND_TAC "fF" THEN
    MATCH_MP_TAC NS_T46L49X_A9_PIECE THEN
    MAP_EVERY EXISTS_TAC [`D:real`; `E1:real`; `D1:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o BETA_RULE o SPEC `inv(&2) * ns_bp_flatw c d * d rpow (&3 - &j)` o
    MATCH_MP SERIES_CMUL o check (fun th -> is_comb(concl th) &&
      can (find_term (fun t -> t = `Bv:real^1`)) (concl th))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\n. (inv(&2) * ns_bp_flatw c d * d rpow (&3 - &j)) %
                      lift(real_integral (real_interval[&n,&n + &1])
                            (\t. ns_l49x_k9 c j (b:real^2->real^1) t (vector[d; eta])))`;
                 `lift(real_integral (real_interval[&0,d]) (fF:real->real))`;
                 `(inv(&2) * ns_bp_flatw c d * d rpow (&3 - &j)) % (Bv:real^1)`;
                 `from 0`] SERIES_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `drop`) THEN
  REWRITE_TAC[LIFT_DROP; DROP_CMUL; REAL_MUL_ASSOC]);;

let NS_T46L49X_GAUSS_TAIL0 = prove
 (`!c. &0 < c ==> ((\n. exp(--(c * &n pow 2))) ---> &0) sequentially`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. inv c * inv(&n)` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_EXP; REAL_EXP_NEG] THEN
    SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_INV_MUL] THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&1 + c * &n pow 2` THEN REWRITE_TAC[REAL_EXP_LE_X] THEN
    SUBGOAL_THEN `c * &n <= c * &n pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      REWRITE_TAC[REAL_POW_2] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    SUBGOAL_THEN `&0 = inv c * &0` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REALLIM_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_N]]);;

let NS_T46L49X_GAUSS_PIECE = prove
 (`!c n. &0 < c
         ==> ((\t. &2 * t * exp(--(c * t pow 2))) has_real_integral
              (exp(--(c * &n pow 2)) / c - exp(--(c * (&n + &1) pow 2)) / c))
             (real_interval[&n,&n + &1])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. --(exp(--(c * t pow 2)) / c)`; `\t. &2 * t * exp(--(c * t pow 2))`;
                 `&n`; `&n + &1`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[REAL_ARITH `x <= x + &1`] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC]);;

let NS_T46L49X_A9_ZERO = prove
 (`!c j (b:real^2->real^1) eta Bv.
     &0 < c /\
     ((\n. lift(real_integral (real_interval[&n,&n + &1])
                 (\t. ns_l49x_k9 c j b t (vector[&0; eta])))) sums Bv) (from 0)
     ==> drop Bv = drop(b(vector[&0; eta])) / c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!t. ns_l49x_k9 c j (b:real^2->real^1) t (vector[&0; eta]) =
                    drop(b(vector[&0; eta])) * (&2 * t * exp(--(c * t pow 2)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[ns_l49x_k9; ns_l49x_om; ns_l49x_mt; VECTOR_2;
                REAL_ARITH `&0 pow 2 = &0`; REAL_MUL_RZERO; REAL_ADD_RID; RPOW_ONE;
                REAL_POW_ONE; REAL_MUL_LZERO; REAL_MUL_LID; REAL_MUL_RID] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. real_integral (real_interval[&n,&n + &1])
          (\t. ns_l49x_k9 c j (b:real^2->real^1) t (vector[&0; eta])) =
        drop(b(vector[&0; eta])) * exp(--(c * &n pow 2)) / c -
        drop(b(vector[&0; eta])) * exp(--(c * &(n + 1) pow 2)) / c`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `drop((b:real^2->real^1)(vector[&0; eta])) *
                real_integral (real_interval[&n,&n + &1]) (\t. &2 * t * exp(--(c * t pow 2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN REWRITE_TAC[real_integrable_on] THEN
      ASM_MESON_TAC[NS_T46L49X_GAUSS_PIECE];
      ASM_SIMP_TAC[MATCH_MP REAL_INTEGRAL_UNIQUE (SPEC_ALL (UNDISCH (SPEC_ALL NS_T46L49X_GAUSS_PIECE)));
                   GSYM REAL_OF_NUM_ADD] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. lift(drop((b:real^2->real^1)(vector[&0; eta])) * exp(--(c * &n pow 2)) / c)`;
                 `0`] SERIES_DIFFS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM LIFT_NUM] THEN MATCH_MP_TAC NS_T46L49X_REALLIM_LIFT THEN
    REWRITE_TAC[real_div] THEN
    MP_TAC(MATCH_MP NS_T46L49X_GAUSS_TAIL0 (ASSUME `&0 < c`)) THEN
    DISCH_THEN(MP_TAC o SPEC `inv c` o MATCH_MP REALLIM_RMUL) THEN
    DISCH_THEN(MP_TAC o SPEC `drop((b:real^2->real^1)(vector[&0; eta]))` o
      MATCH_MP REALLIM_LMUL) THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LIFT_SUB] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\n. lift(drop((b:real^2->real^1)(vector[&0; eta])) * exp(--(c * &n pow 2)) / c -
                           drop(b(vector[&0; eta])) * exp(--(c * &(n + 1) pow 2)) / c)`;
                 `Bv:real^1`;
                 `lift(drop((b:real^2->real^1)(vector[&0; eta])) * exp(--(c * &0 pow 2)) / c)`;
                 `from 0`] SERIES_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LIFT_DROP; REAL_ARITH `&0 pow 2 = &0`; REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0;
              REAL_MUL_RID; real_div; REAL_MUL_LID]);;

(* A closed box around the closed strip inside an open set containing it.  *)
let NS_T46L49X_STRIP_BOX = prove
 (`!d0 W. &0 < d0 /\ open W /\ ns_bp_cstrip (--d0) d0 SUBSET W
          ==> ?e. &0 < e /\ e <= &1 /\
                  interval[vector[--(d0 + e); --(&1 + e)], vector[d0 + e; &1 + e]] SUBSET W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_cstrip (--d0) d0`; `W:real^2->bool`] NS_T46L49X_THICKEN) THEN
  ASM_REWRITE_TAC[NS_T46L49X_CSTRIP_COMPACT] THEN
  DISCH_THEN(X_CHOOSE_THEN `del:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (&1) (del / &4)` THEN
  REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `vector[max (--d0) (min d0 ((y:real^2)$1)); max (--(&1)) (min (&1) (y$2))]:real^2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NS_T46L49X_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[dist] THEN MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `sum(1..dimindex(:2))
                (\i. abs((vector[max (--d0) (min d0 ((y:real^2)$1));
                                  max (--(&1)) (min (&1) (y$2))]:real^2 - y)$i))` THEN
  REWRITE_TAC[NORM_LE_L1] THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L49_A9 = prove
 (`!c j d0 (b:real^2->real^1).
     &0 < c /\ &0 < d0 /\
     (?W. open W /\ ns_bp_cstrip (--d0) d0 SUBSET W /\ smooth_map_on W b)
     ==> ?B:real^2->real^1.
           (?W. open W /\ ns_bp_cstrip (--d0) d0 SUBSET W /\ smooth_map_on W B) /\
           (!eta. abs eta <= &1 ==> drop(B(vector[&0; eta])) = drop(b(vector[&0; eta])) / c) /\
           (!d eta. &0 < d /\ d <= d0 /\ abs eta <= &1
                    ==> (\u. ns_bp_flatw c u * inv(u pow j) * drop(b(vector[u; eta])))
                          real_integrable_on real_interval[&0,d] /\
                        real_integral (real_interval[&0,d])
                          (\u. ns_bp_flatw c u * inv(u pow j) * drop(b(vector[u; eta]))) =
                        inv(&2) * ns_bp_flatw c d * d rpow (&3 - &j) * drop(B(vector[d; eta])))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `W:real^2->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`d0:real`; `W:real^2->bool`] NS_T46L49X_STRIP_BOX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `interval(vector[--(d0 + e); --(&1 + e)], vector[d0 + e; &1 + e]) SUBSET
                (W:real^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `interval[vector[--(d0 + e); --(&1 + e)], vector[d0 + e; &1 + e]]:real^2->bool` THEN
    ASM_REWRITE_TAC[INTERVAL_OPEN_SUBSET_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < d0 + e /\ &0 < &1 + e` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (interval(vector[--(d0 + e); --(&1 + e)], vector[d0 + e; &1 + e]))
                  (b:real^2->real^1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ?A. ns_jet_bound m (interval(vector[--(d0 + e); --(&1 + e)],
                                                  vector[d0 + e; &1 + e])) (b:real^2->real^1) A`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`m:num`; `b:real^2->real^1`; `W:real^2->bool`;
                   `interval[vector[--(d0 + e); --(&1 + e)], vector[d0 + e; &1 + e]]:real^2->bool`;
                   `interval(vector[--(d0 + e); --(&1 + e)], vector[d0 + e; &1 + e]):real^2->bool`]
      NS_T46L49X_JET_BOUND_COMPACT) THEN
    ASM_REWRITE_TAC[COMPACT_INTERVAL; INTERVAL_OPEN_SUBSET_CLOSED] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:real`; `j:num`; `d0 + e`; `&1 + e`; `b:real^2->real^1`]
    NS_T46L49X_A9_SERIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `\w. infsum (from 0)
                    (\n. lift(real_integral (real_interval[&n,&n + &1])
                                (\t. ns_l49x_k9 c j (b:real^2->real^1) t w)))` THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `interval(vector[--(d0 + e); --(&1 + e)], vector[d0 + e; &1 + e]):real^2->bool` THEN
    ASM_REWRITE_TAC[OPEN_INTERVAL] THEN
    REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM; NS_T46L49X_IN_BOX2] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC NS_T46L49X_A9_ZERO THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NS_T46L49X_IN_BOX2; VECTOR_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`d:real`; `eta:real`] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `real_interval[&0,d0 + e / &2]` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_FF_CONT THEN
      MAP_EVERY EXISTS_TAC [`d0 + e`; `&1 + e`] THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC];
    BETA_TAC THEN MATCH_MP_TAC NS_T46L49X_A9_IDENTITY THEN
    MAP_EVERY EXISTS_TAC [`d0 + e`; `&1 + e`; `d0 + e / &2`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NS_T46L49X_IN_BOX2; VECTOR_2] THEN
    ASM_REAL_ARITH_TAC]);;


