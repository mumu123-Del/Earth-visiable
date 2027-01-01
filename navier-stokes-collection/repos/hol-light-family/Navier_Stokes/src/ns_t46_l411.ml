needs "src/ns_t46_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Unit ns_t46_l411: Lemma 4.11 of the paper (= Lemma C.1), the periodic     *)
(* loop of shears, in the form NS_LEMMA_4_11 (periodic primitives Ap, Bp on  *)
(* real^3, w = (X, eta, phi)).                                               *)
(*                                                                           *)
(* Route (the paper's, with an explicit tilt).  In an auxiliary angle u the *)
(* ratio t = ts + mu H(x, u) has mean ts and variance mu^2 R (H mixes two   *)
(* fixed spiky periodic shapes according to the sign of p2, which keeps     *)
(* Pc(t) = p1 + t p2 above 2 + d0); mu is an explicit smooth function, so   *)
(* no implicit function theorem is needed for the variance.  The speed is   *)
(* v = a (1 + ts^2 + mu^2 R) = vs + rho.  The phase phi(x, u) =             *)
(* (a / v) int_0^u (1 + t^2) has period one; its inverse Th (smooth by the  *)
(* smooth inverse function theorem of ns_smooth.ml) gives                   *)
(*   Ap = (a / 2) (phi - Th),  Bp = (a / 2) (ts (phi - Th) - mu K1(Th)),    *)
(* with a - 2 d_phi Ap = v / (1 + t^2) and bs + 2 d_phi Bp = -v t/(1 + t^2).*)
(* Fragment f0: one-variable tools: a global primitive of a continuous      *)
(* function, increments, periodic increments.                                *)
(* Helper names are prefixed NS_T46L411_, constants ns_t46l411_.            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A global primitive of a real function that is continuous on the line.    *)
(* ------------------------------------------------------------------------- *)

let ns_t46l411_prim = new_definition
 `ns_t46l411_prim (f:real->real) u =
    if &0 <= u then real_integral (real_interval[&0,u]) f
    else --(real_integral (real_interval[u,&0]) f)`;;

let NS_T46L411_CONT_INTEGRABLE = prove
 (`!f:real->real a b.
     (!x. f real_continuous atreal x) ==> f real_integrable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
  ASM_SIMP_TAC[REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT; REAL_OPEN_UNIV;
               IN_UNIV; SUBSET_UNIV]);;

let NS_T46L411_PRIM_DERIV = prove
 (`!f:real->real.
     (!x. f real_continuous atreal x)
     ==> !x. (ns_t46l411_prim f has_real_derivative f x) (atreal x)`,
  GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:real` THEN
  ABBREV_TAC `n = abs x + &1` THEN
  SUBGOAL_THEN `f real_continuous_on real_interval[--n,n]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT; REAL_OPEN_UNIV;
                 IN_UNIV; SUBSET_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  EXISTS_TAC `\u. real_integral (real_interval[--n,u]) f -
                  real_integral (real_interval[--n,&0]) f` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_t46l411_prim] THEN
    COND_CASES_TAC THENL
     [MP_TAC(ISPECL [`f:real->real`; `--n:real`; `u:real`; `&0`]
        REAL_INTEGRAL_COMBINE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[NS_T46L411_CONT_INTEGRABLE] THEN
        EXPAND_TAC "n" THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      MP_TAC(ISPECL [`f:real->real`; `--n:real`; `&0`; `u:real`]
        REAL_INTEGRAL_COMBINE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[NS_T46L411_CONT_INTEGRABLE] THEN
        UNDISCH_TAC `abs(u - x) < &1` THEN UNDISCH_TAC `~(&0 <= u)` THEN
        EXPAND_TAC "n" THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:real->real) x = f x - &0` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
  SUBGOAL_THEN `x IN real_interval(--n,n)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN EXPAND_TAC "n" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\u. real_integral (real_interval[--n,u]) (f:real->real)`;
                 `(f:real->real) x`; `x:real`; `real_interval(--n,n)`]
    HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
  ASM_REWRITE_TAC[REAL_OPEN_REAL_INTERVAL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
  EXISTS_TAC `real_interval[--n,n]` THEN
  REWRITE_TAC[REAL_INTERVAL_OPEN_SUBSET_CLOSED] THEN
  MP_TAC(ISPECL [`f:real->real`; `--n:real`; `n:real`]
    REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `x IN real_interval(--n,n)` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Increments from derivative information on the whole line.                *)
(* ------------------------------------------------------------------------- *)

let NS_T46L411_DERIV_ZERO_CONST = prove
 (`!f:real->real.
     (!x. (f has_real_derivative &0) (atreal x)) ==> !x y. f x = f y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `(:real)`] HAS_REAL_DERIVATIVE_ZERO_CONSTANT) THEN
  ASM_REWRITE_TAC[IS_REALINTERVAL_UNIV; IN_UNIV; WITHINREAL_UNIV] THEN
  MESON_TAC[]);;

(* Two primitives of one function differ by a constant.                     *)
let NS_T46L411_PRIM_UNIQUE = prove
 (`!(Fp:real->real) (Gp:real->real) (f:real->real).
     (!x. (Fp has_real_derivative f x) (atreal x)) /\
     (!x. (Gp has_real_derivative f x) (atreal x))
     ==> !x y. Fp y - Fp x = Gp y - Gp x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `\x. (Fp:real->real) x - Gp x` NS_T46L411_DERIV_ZERO_CONST) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `&0 = (f:real->real) x - f x` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `y:real`]) THEN REAL_ARITH_TAC]);;

(* Bounds for increments: derivative in [lo, hi] on [a, b].                 *)
let NS_T46L411_INCR_BOUNDS = prove
 (`!(Fp:real->real) f a b lo hi.
     a <= b /\
     (!x. (Fp has_real_derivative f x) (atreal x)) /\
     (!x. a <= x /\ x <= b ==> lo <= f x /\ f x <= hi)
     ==> lo * (b - a) <= Fp b - Fp a /\ Fp b - Fp a <= hi * (b - a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Fp:real->real`; `f:real->real`; `a:real`; `b:real`]
    REAL_MVT_VERY_SIMPLE) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:real`) THEN
  UNDISCH_TAC `z IN real_interval[a,b]` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC);;

(* Translates: x + c has derivative 1; F(x + c) has derivative f(x + c).   *)
let NS_T46L411_DERIV_SHIFT = prove
 (`!c:real x:real. ((\x:real. x + c) has_real_derivative &1) (atreal x)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\x:real. x`; `&1`; `\x:real. (c:real)`; `&0`; `atreal x`]
    HAS_REAL_DERIVATIVE_ADD) THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; HAS_REAL_DERIVATIVE_CONST; REAL_ADD_RID]);;

let NS_T46L411_DERIV_TRANSLATE = prove
 (`!(Fp:real->real) f c.
     (!x. (Fp has_real_derivative f x) (atreal x))
     ==> !x. ((\x. Fp(x + c)) has_real_derivative f(x + c)) (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real. x + c`; `Fp:real->real`; `&1`;
                 `(f:real->real)(x + c)`; `x:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  ASM_REWRITE_TAC[o_DEF; NS_T46L411_DERIV_SHIFT; REAL_MUL_RID]);;

(* A primitive of a 1-periodic function has constant increments over a     *)
(* period, equal to the increment over [-1/2, 1/2].                         *)
let NS_T46L411_PERIODIC_INCR = prove
 (`!(Fp:real->real) f.
     (!x. (Fp has_real_derivative f x) (atreal x)) /\ (!x. f(x + &1) = f x)
     ==> !x. Fp(x + &1) = Fp x + (Fp(&1 / &2) - Fp(--(&1 / &2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `\x. (Fp:real->real)(x + &1) - Fp x` NS_T46L411_DERIV_ZERO_CONST) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:real` THEN
    SUBGOAL_THEN `&0 = (f:real->real)(x + &1) - f x` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`Fp:real->real`; `f:real->real`; `&1`]
        NS_T46L411_DERIV_TRANSLATE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real`) THEN
      REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `x:real` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `--(&1 / &2)`]) THEN
    REWRITE_TAC[REAL_ARITH `--(&1 / &2) + &1 = &1 / &2`] THEN REAL_ARITH_TAC]);;

(* Integer translates of a 1-periodic function.                             *)
let NS_T46L411_PERIODIC_INT = prove
 (`!f:real->A. (!x. f(x + &1) = f x) ==> !x k. integer k ==> f(x + k) = f x`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n x. (f:real->A)(x + &n) = f x` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[REAL_ADD_RID] THEN
    GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    ASM_REWRITE_TAC[REAL_ADD_ASSOC];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[INTEGER_CASES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x + --(&n)`]) THEN
  REWRITE_TAC[REAL_ARITH `(x + --n) + n = x`] THEN MESON_TAC[]);;

(* ========================================================================= *)
(* Fragment f1: closure rules for smoothness of lifted real expressions,    *)
(* smooth one-variable functions and their primitives, and the spiky        *)
(* periodic bump of width lam (cos-based, smooth_step profile).             *)
(* ========================================================================= *)

let NS_T46L411_SL_ADD = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L411_SL_SUB = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_SUB) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L411_SL_MUL = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L411_SL_NEG = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L411_SL_POW = prove
 (`!s (f:real^M->real) n.
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `n:num`]
    SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L411_SL_DIV = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
     (!x. x IN s ==> ~(g x = &0))
     ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_DIV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46L411_SL_INV = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> ~(f x = &0))
     ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46L411_SL_SQRT = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_SQRT) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46L411_SL_COS = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(cos(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_COS) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L411_SL_STEP = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(smooth_step(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`]
    SMOOTH_MAP_ON_SMOOTH_STEP_COMPOSE) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L411_SL_CONST = prove
 (`!s c. smooth_map_on s (\x:real^M. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_T46L411_SL_COORD = prove
 (`!s k. open s ==> smooth_map_on s (\x:real^M. lift(x$k))`,
  REWRITE_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;

let NS_T46L411_SL_DROPX = prove
 (`!s. smooth_map_on s (\x:real^1. lift(drop x))`,
  REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_ID]);;

let NS_T46L411_SL_DROP = prove
 (`!s (f:real^M->real^1). smooth_map_on s f ==> smooth_map_on s (\x. lift(drop(f x)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

(* Composition with a smooth function of one real variable.                 *)
let NS_T46L411_SL_COMP1 = prove
 (`!s (f:real^M->real) (g:real->real).
     open s /\ smooth_map_on (:real^1) (lift o g o drop) /\
     smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(g(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `(:real^1)`; `\x:real^M. lift(f x)`;
                 `g:real->real`] SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; LIFT_DROP]);;

let NS_T46L411_SL_TAC =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_T46L411_SL_ADD ORELSE MATCH_MP_TAC NS_T46L411_SL_SUB ORELSE
          MATCH_MP_TAC NS_T46L411_SL_MUL ORELSE MATCH_MP_TAC NS_T46L411_SL_NEG ORELSE
          MATCH_MP_TAC NS_T46L411_SL_POW ORELSE MATCH_MP_TAC NS_T46L411_SL_COS ORELSE
          MATCH_MP_TAC NS_T46L411_SL_STEP) THEN REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_T46L411_SL_CONST; NS_T46L411_SL_COORD; NS_T46L411_SL_DROPX;
               OPEN_UNIV];;

(* ------------------------------------------------------------------------- *)
(* Smooth functions of one variable: continuity, primitives.                *)
(* ------------------------------------------------------------------------- *)

let NS_T46L411_SMOOTH1_CONT = prove
 (`!f:real->real.
     smooth_map_on (:real^1) (lift o f o drop) ==> !x. f real_continuous atreal x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS_ATREAL] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]);;

let NS_T46L411_SMOOTH1_PRIM = prove
 (`!f:real->real.
     smooth_map_on (:real^1) (lift o f o drop)
     ==> (!x. (ns_t46l411_prim f has_real_derivative f x) (atreal x)) /\
         smooth_map_on (:real^1) (lift o ns_t46l411_prim f o drop)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x. (ns_t46l411_prim f has_real_derivative f x) (atreal x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L411_PRIM_DERIV THEN
    MATCH_MP_TAC NS_T46L411_SMOOTH1_CONT THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_REAL_DERIVATIVE_1D THEN
  EXISTS_TAC `f:real->real` THEN ASM_REWRITE_TAC[OPEN_UNIV]);;

(* A function with a smooth derivative everywhere is smooth.                *)
let NS_T46L411_SMOOTH1_DERIV = prove
 (`!(Fp:real->real) f.
     smooth_map_on (:real^1) (lift o f o drop) /\
     (!x. (Fp has_real_derivative f x) (atreal x))
     ==> smooth_map_on (:real^1) (lift o Fp o drop)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_REAL_DERIVATIVE_1D THEN
  EXISTS_TAC `f:real->real` THEN ASM_REWRITE_TAC[OPEN_UNIV]);;

(* The 1-dimensional form of smoothness of lifted expressions.              *)
let NS_T46L411_SMOOTH1_EQ = prove
 (`!f:real->real.
     smooth_map_on (:real^1) (lift o f o drop) <=>
     smooth_map_on (:real^1) (\x. lift(f(drop x)))`,
  REWRITE_TAC[o_DEF]);;

let NS_T46L411_SMOOTH1_TRANSLATE = prove
 (`!f:real->real c.
     smooth_map_on (:real^1) (lift o f o drop)
     ==> smooth_map_on (:real^1) (lift o (\u. f(u + c)) o drop)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46L411_SMOOTH1_EQ] THEN
  MATCH_MP_TAC NS_T46L411_SL_COMP1 THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN
  NS_T46L411_SL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bump: smooth_step of (cos(2 pi u) - cos(2 th)) / (cos th - cos(2 th)),*)
(* equal to 1 for abs u <= th/(2 pi), to 0 for th/pi <= abs u <= 1/2, and  *)
(* with disjoint support from its half-period translate.                    *)
(* ------------------------------------------------------------------------- *)

let ns_t46l411_bump = new_definition
 `ns_t46l411_bump th u =
    smooth_step((cos(&2 * pi * u) - cos(&2 * th)) / (cos th - cos(&2 * th)))`;;

let NS_T46L411_COS_GAP = prove
 (`!th. &0 < th /\ &2 * th <= pi ==> &0 < cos th - cos(&2 * th)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_SUB_LT] THEN
  MP_TAC(SPECL [`&2 * th`; `th:real`] COS_MONO_LT_EQ) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L411_BUMP_SMOOTH = prove
 (`!th. &0 < th /\ &2 * th <= pi
        ==> smooth_map_on (:real^1) (lift o ns_t46l411_bump th o drop)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < cos th - cos(&2 * th)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L411_COS_GAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[o_DEF; ns_t46l411_bump] THEN
  MATCH_MP_TAC NS_T46L411_SL_STEP THEN REWRITE_TAC[OPEN_UNIV] THEN
  MATCH_MP_TAC NS_T46L411_SL_DIV THEN
  ASM_SIMP_TAC[OPEN_UNIV; REAL_LT_IMP_NZ] THEN
  NS_T46L411_SL_TAC);;

let NS_T46L411_BUMP_BOUNDS = prove
 (`!th u. &0 <= ns_t46l411_bump th u /\ ns_t46l411_bump th u <= &1`,
  REWRITE_TAC[ns_t46l411_bump; SMOOTH_STEP_BOUNDS]);;

let NS_T46L411_BUMP_PERIODIC = prove
 (`!th u. ns_t46l411_bump th (u + &1) = ns_t46l411_bump th u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l411_bump] THEN
  REWRITE_TAC[REAL_ARITH `&2 * pi * (u + &1) = &2 * pi * u + &2 * pi`] THEN
  REWRITE_TAC[COS_PERIODIC]);;

let NS_T46L411_COS_ABS_ARG = prove
 (`!u. cos(&2 * pi * u) = cos(&2 * pi * abs u)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM COS_ABS] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_PI; REAL_ABS_ABS]);;

let NS_T46L411_PI_ABS_POS = prove
 (`!u. &0 <= pi * abs u`,
  GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
  SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE; PI_POS]);;

let NS_T46L411_BUMP_ZERO = prove
 (`!th u. &0 < th /\ &2 * th <= pi /\ abs u <= &1 / &2 /\ th / pi <= abs u
          ==> ns_t46l411_bump th u = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_t46l411_bump] THEN
  MATCH_MP_TAC SMOOTH_STEP_0 THEN
  SUBGOAL_THEN `&0 < cos th - cos(&2 * th)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L411_COS_GAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LZERO] THEN
  REWRITE_TAC[REAL_ARITH `!x y:real. x - y <= &0 <=> x <= y`] THEN
  SUBST1_TAC(SPEC `u:real` NS_T46L411_COS_ABS_ARG) THEN
  SUBGOAL_THEN `th <= pi * abs u` ASSUME_TAC THENL
   [UNDISCH_TAC `th / pi <= abs u` THEN SIMP_TAC[REAL_LE_LDIV_EQ; PI_POS] THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * pi * abs u <= pi` ASSUME_TAC THENL
   [MP_TAC PI_POS THEN UNDISCH_TAC `abs u <= &1 / &2` THEN
    REWRITE_TAC[REAL_ARITH `&2 * pi * a <= pi <=> &0 <= pi * (&1 - &2 * a)`] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `u:real` NS_T46L411_PI_ABS_POS) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&2 * pi * abs u`; `&2 * th`] COS_MONO_LE_EQ) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L411_BUMP_ONE = prove
 (`!th u. &0 < th /\ &2 * th <= pi /\ abs u <= th / (&2 * pi)
          ==> ns_t46l411_bump th u = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_t46l411_bump] THEN
  MATCH_MP_TAC SMOOTH_STEP_1 THEN
  SUBGOAL_THEN `&0 < cos th - cos(&2 * th)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L411_COS_GAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
  REWRITE_TAC[REAL_ARITH `!x y z:real. x - z <= y - z <=> x <= y`] THEN
  SUBST1_TAC(SPEC `u:real` NS_T46L411_COS_ABS_ARG) THEN
  SUBGOAL_THEN `&2 * pi * abs u <= th` ASSUME_TAC THENL
   [UNDISCH_TAC `abs u <= th / (&2 * pi)` THEN
    SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < pi ==> &0 < &2 * pi`; PI_POS] THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `u:real` NS_T46L411_PI_ABS_POS) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`th:real`; `&2 * pi * abs u`] COS_MONO_LE_EQ) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L411_BUMP_DISJOINT = prove
 (`!th u. &0 < th /\ &4 * th <= pi
          ==> ns_t46l411_bump th u * ns_t46l411_bump th (u + &1 / &2) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < cos th - cos(&2 * th)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L411_COS_GAP THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= cos(&2 * th)` ASSUME_TAC THENL
   [MATCH_MP_TAC COS_POS_PI_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `(cos(&2 * pi * u) - cos(&2 * th)) / (cos th - cos(&2 * th)) <= &0`
  THENL
   [SUBGOAL_THEN `ns_t46l411_bump th u = &0` SUBST1_TAC THENL
     [REWRITE_TAC[ns_t46l411_bump] THEN MATCH_MP_TAC SMOOTH_STEP_0 THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_MUL_LZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_t46l411_bump th (u + &1 / &2) = &0` SUBST1_TAC THENL
   [ALL_TAC; REWRITE_TAC[REAL_MUL_RZERO]] THEN
  REWRITE_TAC[ns_t46l411_bump] THEN MATCH_MP_TAC SMOOTH_STEP_0 THEN
  UNDISCH_TAC `~((cos(&2 * pi * u) - cos(&2 * th)) / (cos th - cos(&2 * th)) <= &0)` THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LZERO] THEN
  REWRITE_TAC[REAL_ARITH `&2 * pi * (u + &1 / &2) = &2 * pi * u + pi`] THEN
  REWRITE_TAC[COS_PERIODIC_PI] THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f2: the spiky shape g = (B - m) / s of mean 0 and mean square 1 *)
(* with g >= -mt, its primitives G1, G2, G3 (of g, g^2, g(u) g(u + 1/2)),   *)
(* and the half-period correlation c3 = -m^2/s^2 (abs c3 <= 1/2).          *)
(* All means are increments of primitives over [-1/2, 1/2].                 *)
(* ========================================================================= *)

(* Derivative of the primitive of a smooth function, as used below.         *)
let NS_T46L411_PRIM_HAS_DERIV = prove
 (`!f:real->real.
     smooth_map_on (:real^1) (lift o f o drop)
     ==> !x. (ns_t46l411_prim f has_real_derivative f x) (atreal x)`,
  SIMP_TAC[NS_T46L411_SMOOTH1_PRIM]);;

(* Special cases of the increment bounds.                                   *)
let NS_T46L411_INCR_CONST = prove
 (`!(Fp:real->real) f a b c.
     (!x. (Fp has_real_derivative f x) (atreal x)) /\ a <= b /\
     (!x. a <= x /\ x <= b ==> f x = c)
     ==> Fp b - Fp a = c * (b - a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Fp:real->real`; `f:real->real`; `a:real`; `b:real`; `c:real`; `c:real`]
    NS_T46L411_INCR_BOUNDS) THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC);;

let NS_T46L411_INCR_LE = prove
 (`!(Fp:real->real) f a b lo hi.
     (!x. (Fp has_real_derivative f x) (atreal x)) /\ a <= b /\
     (!x. a <= x /\ x <= b ==> lo <= f x /\ f x <= hi)
     ==> lo * (b - a) <= Fp b - Fp a /\ Fp b - Fp a <= hi * (b - a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Fp:real->real`; `f:real->real`; `a:real`; `b:real`; `lo:real`; `hi:real`]
    NS_T46L411_INCR_BOUNDS) THEN
  ASM_SIMP_TAC[]);;

(* Increment bounds for the bump of width lam (th = pi lam).                *)
let NS_T46L411_BUMP_MOMENTS = prove
 (`!lam. &0 < lam /\ lam <= &1 / &16
     ==> &0 <= ns_t46l411_prim (ns_t46l411_bump (pi * lam)) (&1 / &2) -
               ns_t46l411_prim (ns_t46l411_bump (pi * lam)) (--(&1 / &2)) /\
         ns_t46l411_prim (ns_t46l411_bump (pi * lam)) (&1 / &2) -
         ns_t46l411_prim (ns_t46l411_bump (pi * lam)) (--(&1 / &2)) <= &2 * lam /\
         lam <= ns_t46l411_prim (\u. ns_t46l411_bump (pi * lam) u pow 2) (&1 / &2) -
                ns_t46l411_prim (\u. ns_t46l411_bump (pi * lam) u pow 2) (--(&1 / &2))`,
  GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `B = ns_t46l411_bump (pi * lam)` THEN
  SUBGOAL_THEN `&0 < pi * lam /\ &2 * (pi * lam) <= pi` STRIP_ASSUME_TAC THENL
   [MP_TAC PI_POS THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_ARITH `&2 * (pi * lam) <= pi <=> &0 <= pi * (&1 - &2 * lam)`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(pi * lam) / pi = lam /\ (pi * lam) / (&2 * pi) = lam / &2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `!u. abs u <= &1 / &2 /\ lam <= abs u ==> (B:real->real) u = &0`
  (LABEL_TAC "B0") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "B" THEN
    MATCH_MP_TAC NS_T46L411_BUMP_ZERO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!u. abs u <= lam / &2 ==> (B:real->real) u = &1`
  (LABEL_TAC "B1") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "B" THEN
    MATCH_MP_TAC NS_T46L411_BUMP_ONE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!u. &0 <= (B:real->real) u /\ B u <= &1` (LABEL_TAC "BB") THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[NS_T46L411_BUMP_BOUNDS]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (lift o (B:real->real) o drop)` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN MATCH_MP_TAC NS_T46L411_BUMP_SMOOTH THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (:real^1) (lift o (\u. (B:real->real) u pow 2) o drop)`
  ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46L411_SMOOTH1_EQ] THEN MATCH_MP_TAC NS_T46L411_SL_POW THEN
    REWRITE_TAC[OPEN_UNIV] THEN MATCH_MP_TAC NS_T46L411_SL_COMP1 THEN
    ASM_REWRITE_TAC[OPEN_UNIV; NS_T46L411_SL_DROPX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. (ns_t46l411_prim B has_real_derivative (B:real->real) x) (atreal x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L411_PRIM_HAS_DERIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. (ns_t46l411_prim (\u. (B:real->real) u pow 2) has_real_derivative
         (\u. B u pow 2) x) (atreal x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L411_PRIM_HAS_DERIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `PB = ns_t46l411_prim B` THEN
  ABBREV_TAC `PQ = ns_t46l411_prim (\u. (B:real->real) u pow 2)` THEN
  (* the bump vanishes on the two outer pieces *)
  MP_TAC(ISPECL [`PB:real->real`; `B:real->real`; `--(&1 / &2)`; `--lam`; `&0`]
    NS_T46L411_INCR_CONST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN USE_THEN "B0" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`PB:real->real`; `B:real->real`; `lam:real`; `&1 / &2`; `&0`]
    NS_T46L411_INCR_CONST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN USE_THEN "B0" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`PB:real->real`; `B:real->real`; `--lam`; `lam:real`; `&0`; `&1`]
    NS_T46L411_INCR_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  (* the square equals 1 on the middle piece and is nonnegative *)
  MP_TAC(ISPECL [`PQ:real->real`; `\u. (B:real->real) u pow 2`;
                 `--(&1 / &2)`; `--lam / &2`; `&0`; `&1`] NS_T46L411_INCR_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`PQ:real->real`; `\u. (B:real->real) u pow 2`;
                 `lam / &2`; `&1 / &2`; `&0`; `&1`] NS_T46L411_INCR_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`PQ:real->real`; `\u. (B:real->real) u pow 2`;
                 `--lam / &2`; `lam / &2`; `&1`] NS_T46L411_INCR_CONST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(B:real->real) x = &1` SUBST1_TAC THENL
     [USE_THEN "B1" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_ONE]];
    DISCH_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* Linear combinations of two primitives and a linear term.                 *)
let NS_T46L411_DERIV_LIN = prove
 (`!(F1:real->real) F2 f1 f2 a b c.
     (!x. (F1 has_real_derivative f1 x) (atreal x)) /\
     (!x. (F2 has_real_derivative f2 x) (atreal x))
     ==> !x. ((\u. a * F1 u + b * F2 u + c * u) has_real_derivative
              a * f1 x + b * f2 x + c) (atreal x)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `c = c * &1` (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th])
  THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ID]);;

(* Primitive uniqueness with the derivatives given in two forms.            *)
let NS_T46L411_PRIM_UNIQUE2 = prove
 (`!(Fp:real->real) Gp f g x y.
     (!x. (Fp has_real_derivative f x) (atreal x)) /\
     (!x. (Gp has_real_derivative g x) (atreal x)) /\ (!x. f x = g x)
     ==> Fp y - Fp x = Gp y - Gp x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Fp:real->real`; `Gp:real->real`; `f:real->real`]
    NS_T46L411_PRIM_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_ACCEPT_TAC);;

(* The shape, from any bump B with the moment bounds of BUMP_MOMENTS.       *)
let NS_T46L411_SHAPE_ALG = prove
 (`!(B:real->real) lam mt.
     smooth_map_on (:real^1) (lift o B o drop) /\ (!u. B(u + &1) = B u) /\
     (!u. &0 <= B u /\ B u <= &1) /\ (!u. B u * B(u + &1 / &2) = &0) /\
     &0 < lam /\ &32 * lam <= mt pow 2 /\ &0 < mt /\ mt <= &1 / &2 /\
     &0 <= ns_t46l411_prim B (&1 / &2) - ns_t46l411_prim B (--(&1 / &2)) /\
     ns_t46l411_prim B (&1 / &2) - ns_t46l411_prim B (--(&1 / &2)) <= &2 * lam /\
     lam <= ns_t46l411_prim (\u. B u pow 2) (&1 / &2) -
            ns_t46l411_prim (\u. B u pow 2) (--(&1 / &2))
     ==> ?g G1 G2 G3 c3 MG.
           smooth_map_on (:real^1) (lift o g o drop) /\
           smooth_map_on (:real^1) (lift o G1 o drop) /\
           smooth_map_on (:real^1) (lift o G2 o drop) /\
           smooth_map_on (:real^1) (lift o G3 o drop) /\
           (!u. (G1 has_real_derivative g u) (atreal u)) /\
           (!u. (G2 has_real_derivative g u pow 2) (atreal u)) /\
           (!u. (G3 has_real_derivative g u * g(u + &1 / &2)) (atreal u)) /\
           (!u. g(u + &1) = g u) /\
           (!u. G1(u + &1) = G1 u) /\
           (!u. G2(u + &1) = G2 u + &1) /\
           (!u. G3(u + &1) = G3 u + c3) /\
           abs c3 <= &1 / &2 /\
           (!u. --mt <= g u) /\
           (!u. abs(g u) <= MG)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on (:real^1) (lift o (\u. (B:real->real) u pow 2) o drop)`
  ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46L411_SMOOTH1_EQ] THEN MATCH_MP_TAC NS_T46L411_SL_POW THEN
    REWRITE_TAC[OPEN_UNIV] THEN MATCH_MP_TAC NS_T46L411_SL_COMP1 THEN
    ASM_REWRITE_TAC[OPEN_UNIV; NS_T46L411_SL_DROPX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. (ns_t46l411_prim B has_real_derivative (B:real->real) x) (atreal x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L411_PRIM_HAS_DERIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. (ns_t46l411_prim (\u. (B:real->real) u pow 2) has_real_derivative
         B x pow 2) (atreal x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `\u:real. (B:real->real) u pow 2` NS_T46L411_PRIM_HAS_DERIV) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `PB = ns_t46l411_prim B` THEN
  ABBREV_TAC `PQ = ns_t46l411_prim (\u. (B:real->real) u pow 2)` THEN
  ABBREV_TAC `m = PB(&1 / &2) - PB(--(&1 / &2))` THEN
  ABBREV_TAC `q = PQ(&1 / &2) - PQ(--(&1 / &2))` THEN
  SUBGOAL_THEN `!x. PB(x + &1) = PB x + m` (LABEL_TAC "PBper") THENL
   [EXPAND_TAC "m" THEN MATCH_MP_TAC NS_T46L411_PERIODIC_INCR THEN
    EXISTS_TAC `B:real->real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `m pow 2 <= &4 * lam pow 2 /\ &4 * lam pow 2 <= lam / &2 /\
                &16 * lam pow 2 <= mt pow 2 * (lam / &2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `&4 * lam pow 2 = (&2 * lam) pow 2`] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_POW_2; REAL_ARITH `&4 * lam * lam <= lam / &2 <=>
                                            &0 <= lam * (&1 - &8 * lam)`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `mt pow 2 <= &1 / &4` MP_TAC THENL
       [REWRITE_TAC[REAL_ARITH `&1 / &4 = (&1 / &2) pow 2`] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_POW_2; REAL_ARITH `&16 * lam * lam <= m * (lam / &2) <=>
                                            &0 <= lam * (m - &32 * lam)`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `s2 = q - m pow 2` THEN
  SUBGOAL_THEN `lam / &2 <= s2` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < s2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `s = sqrt s2` THEN
  SUBGOAL_THEN `&0 < s /\ s pow 2 = s2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s = &0) /\ ~(s2 = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `lam <= &1 / &128` ASSUME_TAC THENL
   [SUBGOAL_THEN `mt pow 2 <= &1 / &4` MP_TAC THENL
     [REWRITE_TAC[REAL_ARITH `&1 / &4 = (&1 / &2) pow 2`] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 * lam pow 2 <= lam / &4` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2; REAL_ARITH `&4 * lam * lam <= lam / &4 <=>
                                         &0 <= lam * (&1 - &16 * lam)`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m <= mt * s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[ARITH_RULE `~(2 = 0)`; REAL_POW_MUL] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `mt pow 2 * (lam / &2)` THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `lam:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  ABBREV_TAC `g = \u. ((B:real->real) u - m) / s` THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (lift o g o drop)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[NS_T46L411_SMOOTH1_EQ] THEN
    MATCH_MP_TAC NS_T46L411_SL_DIV THEN
    ASM_REWRITE_TAC[OPEN_UNIV; NS_T46L411_SL_CONST] THEN
    MATCH_MP_TAC NS_T46L411_SL_SUB THEN
    REWRITE_TAC[OPEN_UNIV; NS_T46L411_SL_CONST] THEN
    MATCH_MP_TAC NS_T46L411_SL_COMP1 THEN
    ASM_REWRITE_TAC[OPEN_UNIV; NS_T46L411_SL_DROPX]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (lift o (\u. (g:real->real) u pow 2) o drop) /\
                smooth_map_on (:real^1)
                  (lift o (\u. (g:real->real) u * g(u + &1 / &2)) o drop)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46L411_SMOOTH1_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L411_SL_POW;
      MATCH_MP_TAC NS_T46L411_SL_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC] THEN
    REWRITE_TAC[OPEN_UNIV] THEN MATCH_MP_TAC NS_T46L411_SL_COMP1 THEN
    ASM_REWRITE_TAC[OPEN_UNIV] THEN NS_T46L411_SL_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`g:real->real`; `ns_t46l411_prim g`;
    `ns_t46l411_prim (\u. (g:real->real) u pow 2)`;
    `ns_t46l411_prim (\u. (g:real->real) u * g(u + &1 / &2))`;
    `--(m pow 2) / s2`; `inv s`] THEN
  ASM_SIMP_TAC[NS_T46L411_SMOOTH1_PRIM] THEN
  MP_TAC(ISPEC `g:real->real` NS_T46L411_PRIM_HAS_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\u. (g:real->real) u pow 2` NS_T46L411_PRIM_HAS_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\u. (g:real->real) u * g(u + &1 / &2)` NS_T46L411_PRIM_HAS_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!u. (g:real->real)(u + &1) = g u` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `s2 * inv s2 = &1 /\ inv s pow 2 = inv s2 /\ s * inv s = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_RINV; GSYM REAL_POW_INV] THEN
    ASM_REWRITE_TAC[REAL_POW_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `PB(&1) = PB(&0) + m` ASSUME_TAC THENL
   [USE_THEN "PBper" (MP_TAC o SPEC `&0`) THEN REWRITE_TAC[REAL_ADD_LID];
    ALL_TAC] THEN
  ABBREV_TAC `G1 = ns_t46l411_prim g` THEN
  ABBREV_TAC `G2 = ns_t46l411_prim (\u. (g:real->real) u pow 2)` THEN
  ABBREV_TAC `G3 = ns_t46l411_prim (\u. (g:real->real) u * g(u + &1 / &2))` THEN
  (* G1: increment 0 *)
  SUBGOAL_THEN `G1(&1 / &2) - G1(--(&1 / &2)) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G1:real->real`;
                   `\u. inv s * PB u + &0 * PB u + (--(m * inv s)) * u`;
                   `g:real->real`;
                   `\x. inv s * (B:real->real) x + &0 * B x + --(m * inv s)`;
                   `--(&1 / &2)`; `&1 / &2`] NS_T46L411_PRIM_UNIQUE2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46L411_DERIV_LIN THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "g" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `PB (&1 / &2) - PB (--(&1 / &2)) = m` THEN
      UNDISCH_TAC `s * inv s = &1` THEN CONV_TAC REAL_RING];
    ALL_TAC] THEN
  (* G2: increment 1 *)
  SUBGOAL_THEN `G2(&1 / &2) - G2(--(&1 / &2)) = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G2:real->real`;
                   `\u. inv s2 * PQ u + (--(&2 * m * inv s2)) * PB u +
                        (m pow 2 * inv s2) * u`;
                   `\u. (g:real->real) u pow 2`;
                   `\x. inv s2 * (B:real->real) x pow 2 + --(&2 * m * inv s2) * B x +
                        m pow 2 * inv s2`;
                   `--(&1 / &2)`; `&1 / &2`] NS_T46L411_PRIM_UNIQUE2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46L411_DERIV_LIN THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "g" THEN REWRITE_TAC[real_div; REAL_POW_MUL] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING];
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `PB (&1 / &2) - PB (--(&1 / &2)) = m` THEN
      UNDISCH_TAC `PQ (&1 / &2) - PQ (--(&1 / &2)) = q` THEN
      UNDISCH_TAC `q - m pow 2 = s2` THEN
      UNDISCH_TAC `s2 * inv s2 = &1` THEN CONV_TAC REAL_RING];
    ALL_TAC] THEN
  (* G3: increment -m^2/s2 *)
  SUBGOAL_THEN `G3(&1 / &2) - G3(--(&1 / &2)) = --(m pow 2) / s2` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G3:real->real`;
                   `\u. (--(m * inv s2)) * PB u + (--(m * inv s2)) * PB(u + &1 / &2) +
                        (m pow 2 * inv s2) * u`;
                   `\u. (g:real->real) u * g(u + &1 / &2)`;
                   `\x. --(m * inv s2) * (B:real->real) x +
                        --(m * inv s2) * B(x + &1 / &2) + m pow 2 * inv s2`;
                   `--(&1 / &2)`; `&1 / &2`] NS_T46L411_PRIM_UNIQUE2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`PB:real->real`; `\u. (PB:real->real)(u + &1 / &2)`;
                       `B:real->real`; `\u. (B:real->real)(u + &1 / &2)`;
                       `--(m * inv s2)`; `--(m * inv s2)`; `m pow 2 * inv s2`]
          NS_T46L411_DERIV_LIN) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC NS_T46L411_DERIV_TRANSLATE THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `x:real` THEN
        FIRST_ASSUM(MP_TAC o SPEC `x:real` o
          check (fun th -> can (term_match [] `!u. (B:real->real) u * B(u + &1 / &2) = &0`)
                 (concl th))) THEN
        UNDISCH_TAC `inv s pow 2 = inv s2` THEN
        EXPAND_TAC "g" THEN REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING];
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[REAL_ARITH `&1 / &2 + &1 / &2 = &1`;
                  REAL_ARITH `--(&1 / &2) + &1 / &2 = &0`] THEN
      UNDISCH_TAC `PB (&1 / &2) - PB (--(&1 / &2)) = m` THEN
      UNDISCH_TAC `PB(&1) = PB(&0) + m` THEN
      REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. (\u. (g:real->real) u * g(u + &1 / &2))(u + &1) =
                    (\u. g u * g(u + &1 / &2)) u` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[REAL_ARITH `(u + &1) + &1 / &2 = (u + &1 / &2) + &1`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!u. (\u. (g:real->real) u pow 2)(u + &1) = (\u. g u pow 2) u`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`G1:real->real`; `g:real->real`] NS_T46L411_PERIODIC_INCR) THEN
    ASM_REWRITE_TAC[REAL_ADD_RID];
    MP_TAC(ISPECL [`G2:real->real`; `\u. (g:real->real) u pow 2`]
      NS_T46L411_PERIODIC_INCR) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`G3:real->real`; `\u. (g:real->real) u * g(u + &1 / &2)`]
      NS_T46L411_PERIODIC_INCR) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NEG; REAL_ABS_POW] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
    REWRITE_TAC[REAL_POW2_ABS] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `u:real` THEN EXPAND_TAC "g" THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    FIRST_ASSUM(MP_TAC o SPEC `u:real` o
      check (fun th -> can (term_match [] `!u. &0 <= (B:real->real) u /\ B u <= &1`)
             (concl th))) THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `u:real` THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[REAL_ABS_DIV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < s ==> abs s = s`] THEN
    REWRITE_TAC[real_div] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    FIRST_ASSUM(MP_TAC o SPEC `u:real` o
      check (fun th -> can (term_match [] `!u. &0 <= (B:real->real) u /\ B u <= &1`)
             (concl th))) THEN
    ASM_REAL_ARITH_TAC]);;

(* The shape for a prescribed lower bound -mt, mt in (0, 1/2].              *)
let NS_T46L411_SHAPE = prove
 (`!mt. &0 < mt /\ mt <= &1 / &2
     ==> ?g G1 G2 G3 c3 MG.
           smooth_map_on (:real^1) (lift o g o drop) /\
           smooth_map_on (:real^1) (lift o G1 o drop) /\
           smooth_map_on (:real^1) (lift o G2 o drop) /\
           smooth_map_on (:real^1) (lift o G3 o drop) /\
           (!u. (G1 has_real_derivative g u) (atreal u)) /\
           (!u. (G2 has_real_derivative g u pow 2) (atreal u)) /\
           (!u. (G3 has_real_derivative g u * g(u + &1 / &2)) (atreal u)) /\
           (!u. g(u + &1) = g u) /\
           (!u. G1(u + &1) = G1 u) /\
           (!u. G2(u + &1) = G2 u + &1) /\
           (!u. G3(u + &1) = G3 u + c3) /\
           abs c3 <= &1 / &2 /\
           (!u. --mt <= g u) /\
           (!u. abs(g u) <= MG)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_T46L411_SHAPE_ALG THEN
  MAP_EVERY EXISTS_TAC [`ns_t46l411_bump (pi * mt pow 2 / &32)`; `mt pow 2 / &32`] THEN
  SUBGOAL_THEN `&0 < mt pow 2 / &32 /\ mt pow 2 / &32 <= &1 / &128` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
      MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `mt pow 2 <= (&1 / &2) pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < pi * mt pow 2 / &32 /\ &4 * (pi * mt pow 2 / &32) <= pi`
  STRIP_ASSUME_TAC THENL
   [MP_TAC PI_POS THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_ARITH `&4 * (pi * x) <= pi <=> &0 <= pi * (&1 - &4 * x)`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `mt pow 2 / &32` NS_T46L411_BUMP_MOMENTS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[NS_T46L411_BUMP_PERIODIC; NS_T46L411_BUMP_BOUNDS] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L411_BUMP_SMOOTH THEN ASM_REAL_ARITH_TAC;
    GEN_TAC THEN MATCH_MP_TAC NS_T46L411_BUMP_DISJOINT THEN ASM_REWRITE_TAC[];
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f3: the third coordinate.  put w c is w with third coordinate  *)
(* c; slices along basis 3 and partial_derivative 3; the global smooth     *)
(* inverse in the third variable of a phase function F with positive      *)
(* partial_derivative 3 and F(w + basis 3) = F w + 1 (from the local smooth *)
(* inverse function theorem of ns_smooth.ml and uniqueness).                *)
(* ========================================================================= *)

let ns_t46l411_put = new_definition
 `ns_t46l411_put (w:real^3) c = w + (c - w$3) % basis 3`;;

let NS_T46L411_PUT_COMPONENT = prove
 (`!w:real^3 c. (ns_t46l411_put w c)$1 = w$1 /\ (ns_t46l411_put w c)$2 = w$2 /\
                (ns_t46l411_put w c)$3 = c`,
  REWRITE_TAC[ns_t46l411_put; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

let NS_T46L411_PUT_VECTOR = prove
 (`!w:real^3 c. ns_t46l411_put w c = vector[w$1; w$2; c]`,
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; NS_T46L411_PUT_COMPONENT]);;

let NS_T46L411_PUT_PUT = prove
 (`!w:real^3 c d. ns_t46l411_put (ns_t46l411_put w c) d = ns_t46l411_put w d`,
  REWRITE_TAC[NS_T46L411_PUT_VECTOR; VECTOR_3]);;

let NS_T46L411_PUT_SELF = prove
 (`!w:real^3. ns_t46l411_put w (w$3) = w`,
  REWRITE_TAC[ns_t46l411_put; REAL_SUB_REFL; VECTOR_MUL_LZERO; VECTOR_ADD_RID]);;

let NS_T46L411_PUT_BASIS = prove
 (`!w:real^3 c. ns_t46l411_put w c + basis 3 = ns_t46l411_put w (c + &1)`,
  REWRITE_TAC[ns_t46l411_put] THEN VECTOR_ARITH_TAC);;

let NS_T46L411_SHIFT_COMPONENT = prove
 (`!w:real^3 s. (w + s % basis 3)$1 = w$1 /\ (w + s % basis 3)$2 = w$2 /\
                (w + s % basis 3)$3 = w$3 + s`,
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

let NS_T46L411_PUT_SHIFT = prove
 (`!w:real^3 s c. ns_t46l411_put (w + s % basis 3) c = ns_t46l411_put w c /\
                  w + s % basis 3 = ns_t46l411_put w (w$3 + s)`,
  REWRITE_TAC[NS_T46L411_PUT_VECTOR; NS_T46L411_SHIFT_COMPONENT] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; NS_T46L411_SHIFT_COMPONENT]);;

let NS_T46L411_PUT_SMOOTH = prove
 (`!s (f:real^3->real).
     open s /\ smooth_map_on s (\w. lift(f w))
     ==> smooth_map_on s (\w. ns_t46l411_put w (f w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_t46l411_put] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID] THEN
  MP_TAC(ISPECL [`s:real^3->bool`; `\w:real^3. lift(f w - w$3)`;
                 `\w:real^3. basis 3:real^3`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  ASM_REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC NS_T46L411_SL_SUB THEN ASM_SIMP_TAC[NS_T46L411_SL_COORD]);;

(* ------------------------------------------------------------------------- *)
(* Slices and partial_derivative 3.                                          *)
(* ------------------------------------------------------------------------- *)

let NS_T46L411_DERIV_SUBC = prove
 (`!c:real x:real. ((\s:real. s - c) has_real_derivative &1) (atreal x)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\x:real. x`; `&1`; `\x:real. (c:real)`; `&0`; `atreal x`]
    HAS_REAL_DERIVATIVE_SUB) THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; HAS_REAL_DERIVATIVE_CONST; REAL_SUB_RZERO]);;

let NS_T46L411_SLICE3 = prove
 (`!(G:real^3->real^1) w u.
     G differentiable at (ns_t46l411_put w u)
     ==> ((\s. drop(G(ns_t46l411_put w s))) has_real_derivative
          drop(partial_derivative 3 G (ns_t46l411_put w u))) (atreal u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:real^3->real^1`; `ns_t46l411_put w u`; `basis 3:real^3`]
    NS_SIM_LINE_HAS_DERIVATIVE) THEN
  ASM_REWRITE_TAC[GSYM partial_derivative] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. ns_t46l411_put w u + (s - u) % basis 3 = ns_t46l411_put (w:real^3) s`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_t46l411_put] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\s:real. s - u`;
                 `\t. drop((G:real^3->real^1)(ns_t46l411_put w u + t % basis 3))`;
                 `&1`; `drop(partial_derivative 3 (G:real^3->real^1) (ns_t46l411_put w u))`;
                 `u:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  ASM_REWRITE_TAC[o_DEF; REAL_SUB_REFL; NS_T46L411_DERIV_SUBC; REAL_MUL_RID]);;

let NS_T46L411_PD3_SLICE = prove
 (`!(Fv:real^3->real^1) w d.
     Fv differentiable at w /\
     ((\s. drop(Fv(ns_t46l411_put w s))) has_real_derivative d) (atreal (w$3))
     ==> partial_derivative 3 Fv w = lift d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT2(SPEC_ALL NS_T46L411_PUT_SHIFT)] THEN
  MP_TAC(ISPECL [`\s:real. (w:real^3)$3 + s`;
                 `\s. drop((Fv:real^3->real^1)(ns_t46l411_put w s))`;
                 `&1`; `d:real`; `&0`] REAL_DIFF_CHAIN_ATREAL) THEN
  ASM_REWRITE_TAC[o_DEF; REAL_ADD_RID; REAL_MUL_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN REWRITE_TAC[NS_T46L411_DERIV_SHIFT]);;

(* ------------------------------------------------------------------------- *)
(* One-variable facts for the inverse.                                       *)
(* ------------------------------------------------------------------------- *)

let NS_T46L411_DERIV_CONT_ON = prove
 (`!(f:real->real) f' s.
     (!u. (f has_real_derivative f' u) (atreal u)) ==> f real_continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
  ASM_MESON_TAC[]);;

let NS_T46L411_STRICT_MONO = prove
 (`!(f:real->real) f'.
     (!u. (f has_real_derivative f' u) (atreal u)) /\ (!u. &0 < f' u)
     ==> !u v. u < v ==> f u < f v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `f':real->real`; `u:real`; `v:real`]
    REAL_MVT_VERY_SIMPLE) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; REAL_LT_IMP_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < (f':real->real) z * (v - u)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_T46L411_PERIODIC_SHIFT_N = prove
 (`!f:real->real. (!u. f(u + &1) = f u + &1)
     ==> !n u. f(u + &n) = f u + &n /\ f(u - &n) = f u - &n`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n u. (f:real->real)(u + &n) = f u + &n` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[REAL_ADD_RID] THEN GEN_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ADD_ASSOC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `u - &n`]) THEN
  REWRITE_TAC[REAL_SUB_ADD] THEN REAL_ARITH_TAC);;

let NS_T46L411_ONTO = prove
 (`!(f:real->real) f'.
     (!u. (f has_real_derivative f' u) (atreal u)) /\ (!u. f(u + &1) = f u + &1)
     ==> !c. ?u. f u = c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `abs(c - (f:real->real) (&0))` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `&0`] o MATCH_MP NS_T46L411_PERIODIC_SHIFT_N) THEN
  REWRITE_TAC[REAL_ADD_LID; REAL_SUB_LZERO] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `--(&n)`; `&n`; `c:real`] REAL_IVT_INCREASING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46L411_DERIV_CONT_ON THEN ASM_MESON_TAC[];
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Derivative of w |-> put w (f w), and partial_derivative 3 of             *)
(* w |-> G(put w (Th w)).                                                    *)
(* ------------------------------------------------------------------------- *)

let NS_T46L411_PUT_HAS_DERIVATIVE = prove
 (`!(f:real^3->real) f' w.
     ((\w. lift(f w)) has_derivative f') (at w)
     ==> ((\w. ns_t46l411_put w (f w)) has_derivative
          (\h. h + (drop(f' h) - h$3) % basis 3)) (at w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_t46l411_put] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_DERIVATIVE_ID] THEN
  SUBGOAL_THEN
   `(\w:real^3. (f w - w$3) % basis 3:real^3) =
    (\w. drop((\w. lift(f w) - lift(w$3)) w) % basis 3) /\
    (\h:real^3. (drop(f' h) - h$3) % basis 3:real^3) =
    (\h. drop((\h. (f':real^3->real^1) h - lift(h$3)) h) % basis 3)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; DROP_SUB; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_VMUL_DROP THEN
  MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN
  ASM_REWRITE_TAC[HAS_DERIVATIVE_LIFT_COMPONENT]);;

let NS_T46L411_PD3_COMPOSE = prove
 (`!(G:real^3->real^1) (Th:real^3->real) w.
     G differentiable at (ns_t46l411_put w (Th w)) /\
     (\w. lift(Th w)) differentiable at w
     ==> partial_derivative 3 (\w. G(ns_t46l411_put w (Th w))) w =
         drop(partial_derivative 3 (\w. lift(Th w)) w) %
         partial_derivative 3 G (ns_t46l411_put w (Th w))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Th' = frechet_derivative (\w. lift((Th:real^3->real) w)) (at w)` THEN
  SUBGOAL_THEN `((\w. lift((Th:real^3->real) w)) has_derivative Th') (at w)`
  ASSUME_TAC THENL [ASM_MESON_TAC[FRECHET_DERIVATIVE_WORKS]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_T46L411_PUT_HAS_DERIVATIVE) THEN
  MP_TAC(ISPECL [`3`; `\w. ns_t46l411_put w ((Th:real^3->real) w)`;
                 `G:real^3->real^1`; `w:real^3`] PARTIAL_DERIVATIVE_CHAIN) THEN
  REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[differentiable]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SPEC `3` o
    MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SPEC `3` o
    MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(basis 3:real^3) +
                (drop((Th':real^3->real^1)(basis 3)) - (basis 3:real^3)$3) %
                (basis 3:real^3) =
                drop(Th'(basis 3)) % (basis 3:real^3)` SUBST1_TAC THENL
   [SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[partial_derivative] THEN
  MATCH_MP_TAC LINEAR_CMUL THEN
  MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]);;

(* The map put w (drop(Fv w)) has invertible derivative where             *)
(* partial_derivative 3 Fv is nonzero.                                       *)
let NS_T46L411_PHI_DET = prove
 (`!(Fv:real^3->real^1) a.
     Fv differentiable at a /\ ~(drop(partial_derivative 3 Fv a) = &0)
     ==> ~(det(matrix(frechet_derivative
                        (\w. ns_t46l411_put w (drop(Fv w))) (at a))) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Fv' = frechet_derivative (Fv:real^3->real^1) (at a)` THEN
  SUBGOAL_THEN `((Fv:real^3->real^1) has_derivative Fv') (at a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FRECHET_DERIVATIVE_WORKS]; ALL_TAC] THEN
  SUBGOAL_THEN `linear (Fv':real^3->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LINEAR_FRECHET_DERIVATIVE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\w:real^3. drop((Fv:real^3->real^1) w)`; `Fv':real^3->real^1`;
                 `a:real^3`] NS_T46L411_PUT_HAS_DERIVATIVE) THEN
  ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP FRECHET_DERIVATIVE_AT th)] THEN
                       ASSUME_TAC th) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [has_derivative] o
    check (fun th -> can (find_term ((=) `ns_t46l411_put`)) (concl th))) THEN
  REWRITE_TAC[GSYM HOMOGENEOUS_LINEAR_EQUATIONS_DET] THEN
  ASM_SIMP_TAC[MATRIX_WORKS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^3` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `x + (drop((Fv':real^3->real^1) x) - x$3) % basis 3 = vec 0` THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; VEC_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_MUL_RID] THEN
  REWRITE_TAC[REAL_ARITH `x + (d - x) = d`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x = (x:real^3)$3 % basis 3` ASSUME_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `drop((Fv':real^3->real^1) x) =
                (x:real^3)$3 * drop(partial_derivative 3 (Fv:real^3->real^1) (a:real^3))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th]) THEN
    ASM_SIMP_TAC[LINEAR_CMUL; DROP_CMUL; partial_derivative];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:real^3)$3 = &0` ASSUME_TAC THENL
   [SUBGOAL_THEN `(x:real^3)$3 * drop(partial_derivative 3 (Fv:real^3->real^1) (a:real^3)) = &0`
    MP_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[REAL_ENTIRE]];
    ALL_TAC] THEN
  UNDISCH_TAC `x = (x:real^3)$3 % basis 3` THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LZERO]);;

let NS_T46L411_PUT_BASIS2 = prove
 (`!w:real^3 c. ns_t46l411_put (w + basis 3) c = ns_t46l411_put w c /\
                (w + basis 3)$3 = w$3 + &1`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`w:real^3`; `&1`; `c:real`] NS_T46L411_PUT_SHIFT) THEN
  MP_TAC(SPECL [`w:real^3`; `&1`] NS_T46L411_SHIFT_COMPONENT) THEN
  REWRITE_TAC[VECTOR_MUL_LID] THEN SIMP_TAC[]);;

(* The global smooth inverse in the third variable.                         *)
let NS_T46L411_INVERSE = prove
 (`!Fv:real^3->real^1.
     smooth_map_on (:real^3) Fv /\
     (!w. &0 < drop(partial_derivative 3 Fv w)) /\
     (!w. drop(Fv(w + basis 3)) = drop(Fv w) + &1)
     ==> ?Th:real^3->real.
           smooth_map_on (:real^3) (\w. lift(Th w)) /\
           (!w. drop(Fv(ns_t46l411_put w (Th w))) = w$3) /\
           (!w u. Th(ns_t46l411_put w (drop(Fv(ns_t46l411_put w u)))) = u) /\
           (!w. Th(w + basis 3) = Th w + &1) /\
           (!w. drop(partial_derivative 3 (\w. lift(Th w)) w) *
                drop(partial_derivative 3 Fv (ns_t46l411_put w (Th w))) = &1)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w. (Fv:real^3->real^1) differentiable at w` (LABEL_TAC "dif") THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^3 u. ((\s. drop(Fv(ns_t46l411_put w s))) has_real_derivative
                  drop(partial_derivative 3 Fv (ns_t46l411_put w u))) (atreal u)`
  (LABEL_TAC "slice") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46L411_SLICE3 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^3 u. drop(Fv(ns_t46l411_put w (u + &1))) = drop(Fv(ns_t46l411_put w u)) + &1`
  (LABEL_TAC "per") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NS_T46L411_PUT_BASIS] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^3 u v. u < v ==> drop(Fv(ns_t46l411_put w u)) < drop(Fv(ns_t46l411_put w v))`
  (LABEL_TAC "mono") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`\s. drop((Fv:real^3->real^1)(ns_t46l411_put w s))`;
                   `\u. drop(partial_derivative 3 (Fv:real^3->real^1) (ns_t46l411_put w u))`]
      NS_T46L411_STRICT_MONO) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^3 u v. drop(Fv(ns_t46l411_put w u)) = drop(Fv(ns_t46l411_put w v)) ==> u = v`
  (LABEL_TAC "uniq") THENL
   [REPEAT STRIP_TAC THEN
    REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC (SPECL [`u:real`; `v:real`] REAL_LT_TOTAL) THEN
    ASM_MESON_TAC[REAL_LT_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^3 c. ?u. drop(Fv(ns_t46l411_put w u)) = c` (LABEL_TAC "onto") THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_T46L411_ONTO THEN
    EXISTS_TAC `\u. drop(partial_derivative 3 (Fv:real^3->real^1) (ns_t46l411_put w u))` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?Th:real^3->real. !w. drop((Fv:real^3->real^1)(ns_t46l411_put w (Th w))) = w$3`
  (X_CHOOSE_THEN `Th:real^3->real` (LABEL_TAC "Thdef")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `Th:real^3->real` THEN
  SUBGOAL_THEN `!w:real^3 u. Th(ns_t46l411_put w (drop(Fv(ns_t46l411_put w u)))) = u`
  (LABEL_TAC "Thinv") THENL
   [REPEAT GEN_TAC THEN USE_THEN "uniq" MATCH_MP_TAC THEN
    EXISTS_TAC `w:real^3` THEN
    USE_THEN "Thdef" (MP_TAC o SPEC
      `ns_t46l411_put w (drop((Fv:real^3->real^1)(ns_t46l411_put w u)))`) THEN
    REWRITE_TAC[NS_T46L411_PUT_PUT; NS_T46L411_PUT_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^3. Th(w + basis 3) = Th w + &1` (LABEL_TAC "Thper") THENL
   [GEN_TAC THEN USE_THEN "uniq" MATCH_MP_TAC THEN EXISTS_TAC `w:real^3` THEN
    USE_THEN "Thdef" (MP_TAC o SPEC `w + basis 3:real^3`) THEN
    REWRITE_TAC[NS_T46L411_PUT_BASIS2] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "per" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "Thdef" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* smoothness of the inverse map *)
  ABBREV_TAC `Phi = \w:real^3. ns_t46l411_put w (drop((Fv:real^3->real^1) w))` THEN
  ABBREV_TAC `Psi = \y:real^3. ns_t46l411_put y (Th y)` THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (Phi:real^3->real^3)` ASSUME_TAC THENL
   [EXPAND_TAC "Phi" THEN MATCH_MP_TAC NS_T46L411_PUT_SMOOTH THEN
    ASM_REWRITE_TAC[OPEN_UNIV; LIFT_DROP; ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:real^3. (Phi:real^3->real^3)(Psi y) = y` ASSUME_TAC THENL
   [GEN_TAC THEN MAP_EVERY EXPAND_TAC ["Phi"; "Psi"] THEN
    REWRITE_TAC[NS_T46L411_PUT_PUT] THEN
    USE_THEN "Thdef" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[NS_T46L411_PUT_SELF]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^3. (Psi:real^3->real^3)(Phi w) = w` ASSUME_TAC THENL
   [GEN_TAC THEN MAP_EVERY EXPAND_TAC ["Phi"; "Psi"] THEN
    REWRITE_TAC[NS_T46L411_PUT_PUT] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV o
                     RAND_CONV) [GSYM NS_T46L411_PUT_SELF] THEN
    USE_THEN "Thinv" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[NS_T46L411_PUT_SELF]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (Psi:real^3->real^3)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
    X_GEN_TAC `y0:real^3` THEN
    MP_TAC(ISPECL [`Phi:real^3->real^3`; `(:real^3)`; `(Psi:real^3->real^3) y0`]
      SMOOTH_INVERSE_FUNCTION_THEOREM) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN ANTS_TAC THENL
     [EXPAND_TAC "Phi" THEN MATCH_MP_TAC NS_T46L411_PHI_DET THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    REWRITE_TAC[diffeomorphism_on] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:real^3->bool` (X_CHOOSE_THEN `u:real^3->bool`
      (X_CHOOSE_THEN `g:real^3->real^3` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`u:real^3->bool`; `g:real^3->real^3`] THEN
    ASM_REWRITE_TAC[SUBSET_UNIV] THEN
    X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(Phi:real^3->real^3)((g:real^3->real^3) y) = y` (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\w. lift((Th:real^3->real) w))` ASSUME_TAC THENL
   [SUBGOAL_THEN `!w:real^3. Th w = ((Psi:real^3->real^3) w)$3`
      (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN EXPAND_TAC "Psi" THEN REWRITE_TAC[NS_T46L411_PUT_COMPONENT];
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[OPEN_UNIV]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^3` THEN
  MP_TAC(ISPECL [`Fv:real^3->real^1`; `Th:real^3->real`; `w:real^3`]
    NS_T46L411_PD3_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `(\w. (Fv:real^3->real^1)(ns_t46l411_put w (Th w))) = (\w. lift(w$3))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM LIFT_DROP] THEN AP_TERM_TAC THEN
    USE_THEN "Thdef" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative 3 (\w:real^3. lift(w$3)) w = lift(&1)` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46L411_PD3_SLICE THEN
    REWRITE_TAC[NS_T46L411_PUT_COMPONENT; LIFT_DROP; HAS_REAL_DERIVATIVE_ID] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN
    REWRITE_TAC[OPEN_UNIV]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `drop`) THEN REWRITE_TAC[LIFT_DROP; DROP_CMUL] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f4: the shape predicate, the tilt t = ts + mu H(x, u) with H a  *)
(* sigma-mixture of g(u) and -g(u + 1/2), the phase ph(x, u), and the core *)
(* construction of Ap, Bp from smooth global data (Af, Tf, Mf, Sf) =        *)
(* (a, ts, mu, sigma): a - 2 d_phi Ap = v / (1 + t^2) and                   *)
(* -a ts + 2 d_phi Bp = -v t / (1 + t^2) at u = Th(w), v = a D.            *)
(* ========================================================================= *)

let ns_t46l411_shape = new_definition
 `ns_t46l411_shape (g:real->real) G1 G2 G3 c3 mt MG <=>
    smooth_map_on (:real^1) (lift o g o drop) /\
    smooth_map_on (:real^1) (lift o G1 o drop) /\
    smooth_map_on (:real^1) (lift o G2 o drop) /\
    smooth_map_on (:real^1) (lift o G3 o drop) /\
    (!u. (G1 has_real_derivative g u) (atreal u)) /\
    (!u. (G2 has_real_derivative g u pow 2) (atreal u)) /\
    (!u. (G3 has_real_derivative g u * g(u + &1 / &2)) (atreal u)) /\
    (!u. g(u + &1) = g u) /\
    (!u. G1(u + &1) = G1 u) /\
    (!u. G2(u + &1) = G2 u + &1) /\
    (!u. G3(u + &1) = G3 u + c3) /\
    abs c3 <= &1 / &2 /\
    (!u. --mt <= g u) /\
    (!u. abs(g u) <= MG)`;;

let NS_T46L411_SHAPE_EXISTS = prove
 (`!mt. &0 < mt /\ mt <= &1 / &2
        ==> ?g G1 G2 G3 c3 MG. ns_t46l411_shape g G1 G2 G3 c3 mt MG`,
  REWRITE_TAC[ns_t46l411_shape; NS_T46L411_SHAPE]);;

let ns_t46l411_pr = new_definition
 `ns_t46l411_pr (w:real^3) = vector[w$1; w$2]:real^2`;;

let ns_t46l411_hh = new_definition
 `ns_t46l411_hh (Sf:real^2->real) (g:real->real) x u =
    Sf x * g u - (&1 - Sf x) * g(u + &1 / &2)`;;

let ns_t46l411_k1 = new_definition
 `ns_t46l411_k1 (Sf:real^2->real) (G1:real->real) x u =
    Sf x * G1 u - (&1 - Sf x) * G1(u + &1 / &2)`;;

let ns_t46l411_k2 = new_definition
 `ns_t46l411_k2 (Sf:real^2->real) (G2:real->real) (G3:real->real) x u =
    Sf x pow 2 * G2 u + (&1 - Sf x) pow 2 * G2(u + &1 / &2) -
    (&2 * Sf x * (&1 - Sf x)) * G3 u`;;

let ns_t46l411_rr = new_definition
 `ns_t46l411_rr (Sf:real^2->real) c3 x =
    Sf x pow 2 + (&1 - Sf x) pow 2 - &2 * Sf x * (&1 - Sf x) * c3`;;

let ns_t46l411_dd = new_definition
 `ns_t46l411_dd (Tf:real^2->real) (Mf:real^2->real) Sf c3 x =
    &1 + Tf x pow 2 + Mf x pow 2 * ns_t46l411_rr Sf c3 x`;;

let ns_t46l411_tt = new_definition
 `ns_t46l411_tt (Tf:real^2->real) (Mf:real^2->real) Sf g x u =
    Tf x + Mf x * ns_t46l411_hh Sf g x u`;;

let ns_t46l411_ph = new_definition
 `ns_t46l411_ph (Tf:real^2->real) (Mf:real^2->real) Sf G1 G2 G3 c3 x u =
    ((&1 + Tf x pow 2) * u + &2 * Tf x * Mf x * ns_t46l411_k1 Sf G1 x u +
     Mf x pow 2 * ns_t46l411_k2 Sf G2 G3 x u) / ns_t46l411_dd Tf Mf Sf c3 x`;;

(* ------------------------------------------------------------------------- *)
(* Elementary facts.                                                         *)
(* ------------------------------------------------------------------------- *)

let NS_T46L411_PR_PUT = prove
 (`!w:real^3 c. ns_t46l411_pr (ns_t46l411_put w c) = ns_t46l411_pr w /\
                ns_t46l411_pr (w + basis 3) = ns_t46l411_pr w`,
  REWRITE_TAC[ns_t46l411_pr; NS_T46L411_PUT_COMPONENT] THEN
  MESON_TAC[NS_T46L411_PUT_BASIS2; NS_T46L411_PUT_COMPONENT; NS_T46L411_PUT_SELF]);;

let NS_T46L411_PR_SMOOTH = prove
 (`!(f:real^2->real).
     smooth_map_on (:real^2) (\x. lift(f x))
     ==> smooth_map_on (:real^3) (\w. lift(f(ns_t46l411_pr w)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. lift((f:real^2->real)(ns_t46l411_pr w))) =
                (\x. lift(f x)) o ns_t46l411_pr` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^2)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  MP_TAC(ISPECL [`(:real^3)`; `ns_t46l411_pr`] SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_t46l411_pr; VECTOR_2] THEN
  SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; OPEN_UNIV]);;

let NS_T46L411_RR_BOUND = prove
 (`!(Sf:real^2->real) c3 x.
     &0 <= Sf x /\ Sf x <= &1 /\ abs c3 <= &1 / &2
     ==> &1 / &4 <= ns_t46l411_rr Sf c3 x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_t46l411_rr] THEN
  SUBGOAL_THEN `&0 <= Sf (x:real^2) * (&1 - Sf x)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * Sf x * (&1 - Sf x) * c3 <= Sf (x:real^2) * (&1 - Sf x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `&2 * a * b * c = (a * b) * (&2 * c)`] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `Sf (x:real^2) - &1 / &2` REAL_LE_POW_2) THEN
  REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC);;

let NS_T46L411_DD_POS = prove
 (`!(Tf:real^2->real) Mf Sf c3 x.
     &0 <= Sf x /\ Sf x <= &1 /\ abs c3 <= &1 / &2
     ==> &1 <= ns_t46l411_dd Tf Mf Sf c3 x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_t46l411_dd] THEN
  MP_TAC(ISPECL [`Sf:real^2->real`; `c3:real`; `x:real^2`] NS_T46L411_RR_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= Mf (x:real^2) pow 2 * ns_t46l411_rr Sf c3 x` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPEC `Tf (x:real^2):real` REAL_LE_POW_2) THEN REAL_ARITH_TAC]);;

(* Slice derivatives in u.                                                    *)
let NS_T46L411_K1_DERIV = prove
 (`!(Sf:real^2->real) g G1 G2 G3 c3 mt MG x u.
     ns_t46l411_shape g G1 G2 G3 c3 mt MG
     ==> ((\s. ns_t46l411_k1 Sf G1 x s) has_real_derivative
          ns_t46l411_hh Sf g x u) (atreal u)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_t46l411_shape]) THEN
  REWRITE_TAC[ns_t46l411_k1; ns_t46l411_hh] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G1:real->real`; `g:real->real`; `&1 / &2`] NS_T46L411_DERIV_TRANSLATE) THEN
  ASM_SIMP_TAC[]);;

let NS_T46L411_K2_DERIV = prove
 (`!(Sf:real^2->real) g G1 G2 G3 c3 mt MG x u.
     ns_t46l411_shape g G1 G2 G3 c3 mt MG
     ==> ((\s. ns_t46l411_k2 Sf G2 G3 x s) has_real_derivative
          ns_t46l411_hh Sf g x u pow 2) (atreal u)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_t46l411_shape]) THEN
  SUBGOAL_THEN
   `ns_t46l411_hh Sf g x u pow 2 =
    Sf (x:real^2) pow 2 * (g:real->real) u pow 2 +
    (&1 - Sf x) pow 2 * g(u + &1 / &2) pow 2 -
    (&2 * Sf x * (&1 - Sf x)) * (g u * g(u + &1 / &2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_t46l411_hh] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  REWRITE_TAC[ns_t46l411_k2] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G2:real->real`; `\u. (g:real->real) u pow 2`; `&1 / &2`]
    NS_T46L411_DERIV_TRANSLATE) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The phase ph(x, u): derivative in u, period one, identity when mu = 0.   *)
(* ------------------------------------------------------------------------- *)

let NS_T46L411_PH_DERIV = prove
 (`!(Tf:real^2->real) Mf Sf g G1 G2 G3 c3 mt MG x u.
     ns_t46l411_shape g G1 G2 G3 c3 mt MG
     ==> ((\s. ns_t46l411_ph Tf Mf Sf G1 G2 G3 c3 x s) has_real_derivative
          (&1 + ns_t46l411_tt Tf Mf Sf g x u pow 2) / ns_t46l411_dd Tf Mf Sf c3 x)
         (atreal u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_t46l411_ph; real_div] THEN
  SUBGOAL_THEN
   `&1 + ns_t46l411_tt Tf Mf Sf g x u pow 2 =
    (&1 + Tf (x:real^2) pow 2) * &1 + &2 * Tf x * Mf x * ns_t46l411_hh Sf g x u +
    Mf x pow 2 * ns_t46l411_hh Sf g x u pow 2`
  SUBST1_TAC THENL [REWRITE_TAC[ns_t46l411_tt] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_ATREAL THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THENL
   [MATCH_MP_TAC NS_T46L411_K1_DERIV; MATCH_MP_TAC NS_T46L411_K2_DERIV] THEN
  ASM_MESON_TAC[]);;

let NS_T46L411_K1_PER = prove
 (`!(Sf:real^2->real) g G1 G2 G3 c3 mt MG x u.
     ns_t46l411_shape g G1 G2 G3 c3 mt MG
     ==> ns_t46l411_k1 Sf G1 x (u + &1) = ns_t46l411_k1 Sf G1 x u`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_t46l411_shape]) THEN
  REWRITE_TAC[ns_t46l411_k1; REAL_ARITH `(u + &1) + &1 / &2 = (u + &1 / &2) + &1`] THEN
  ASM_REWRITE_TAC[]);;

let NS_T46L411_K2_PER = prove
 (`!(Sf:real^2->real) g G1 G2 G3 c3 mt MG x u.
     ns_t46l411_shape g G1 G2 G3 c3 mt MG
     ==> ns_t46l411_k2 Sf G2 G3 x (u + &1) =
         ns_t46l411_k2 Sf G2 G3 x u + ns_t46l411_rr Sf c3 x`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_t46l411_shape]) THEN
  REWRITE_TAC[ns_t46l411_k2; ns_t46l411_rr;
              REAL_ARITH `(u + &1) + &1 / &2 = (u + &1 / &2) + &1`] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_T46L411_HH_PER = prove
 (`!(Sf:real^2->real) g G1 G2 G3 c3 mt MG x u.
     ns_t46l411_shape g G1 G2 G3 c3 mt MG
     ==> ns_t46l411_hh Sf g x (u + &1) = ns_t46l411_hh Sf g x u`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_t46l411_shape]) THEN
  REWRITE_TAC[ns_t46l411_hh; REAL_ARITH `(u + &1) + &1 / &2 = (u + &1 / &2) + &1`] THEN
  ASM_REWRITE_TAC[]);;

let NS_T46L411_PH_PER = prove
 (`!(Tf:real^2->real) Mf Sf g G1 G2 G3 c3 mt MG x u.
     ns_t46l411_shape g G1 G2 G3 c3 mt MG /\ &0 <= Sf x /\ Sf x <= &1
     ==> ns_t46l411_ph Tf Mf Sf G1 G2 G3 c3 x (u + &1) =
         ns_t46l411_ph Tf Mf Sf G1 G2 G3 c3 x u + &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= ns_t46l411_dd Tf Mf Sf c3 x` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L411_DD_POS THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_t46l411_shape g G1 G2 G3 c3 mt MG` THEN
    REWRITE_TAC[ns_t46l411_shape] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_t46l411_ph] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP NS_T46L411_K1_PER th;
                                    MATCH_MP NS_T46L411_K2_PER th]) THEN
  SUBGOAL_THEN `~(ns_t46l411_dd Tf Mf Sf c3 x = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_t46l411_dd] THEN CONV_TAC REAL_FIELD);;

let NS_T46L411_PH_ZERO = prove
 (`!(Tf:real^2->real) Mf Sf G1 G2 G3 c3 x u.
     Mf x = &0 ==> ns_t46l411_ph Tf Mf Sf G1 G2 G3 c3 x u = u`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_t46l411_ph; ns_t46l411_dd] THEN
  SUBGOAL_THEN `~(&1 + Tf (x:real^2) pow 2 = &0)` MP_TAC THENL
   [MP_TAC(SPEC `Tf (x:real^2):real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The phase as a map on real^3: smooth, increasing in w$3, unit period.     *)
(* ------------------------------------------------------------------------- *)

let NS_T46L411_PH3 = prove
 (`!(Tf:real^2->real) (Mf:real^2->real) (Sf:real^2->real) g G1 G2 G3 c3 mt MG.
     smooth_map_on (:real^2) (\x. lift(Tf x)) /\
     smooth_map_on (:real^2) (\x. lift(Mf x)) /\
     smooth_map_on (:real^2) (\x. lift(Sf x)) /\
     (!x. &0 <= Sf x /\ Sf x <= &1) /\
     ns_t46l411_shape g G1 G2 G3 c3 mt MG
     ==> smooth_map_on (:real^3)
           (\w. lift(ns_t46l411_ph Tf Mf Sf G1 G2 G3 c3 (ns_t46l411_pr w) (w$3))) /\
         (!w. partial_derivative 3
                (\w. lift(ns_t46l411_ph Tf Mf Sf G1 G2 G3 c3 (ns_t46l411_pr w) (w$3))) w =
              lift((&1 + ns_t46l411_tt Tf Mf Sf g (ns_t46l411_pr w) (w$3) pow 2) /
                   ns_t46l411_dd Tf Mf Sf c3 (ns_t46l411_pr w))) /\
         (!w. &0 < (&1 + ns_t46l411_tt Tf Mf Sf g (ns_t46l411_pr w) (w$3) pow 2) /
                   ns_t46l411_dd Tf Mf Sf c3 (ns_t46l411_pr w)) /\
         (!w. ns_t46l411_ph Tf Mf Sf G1 G2 G3 c3 (ns_t46l411_pr (w + basis 3))
                ((w + basis 3)$3) =
              ns_t46l411_ph Tf Mf Sf G1 G2 G3 c3 (ns_t46l411_pr w) (w$3) + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_t46l411_shape g G1 G2 G3 c3 mt MG` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ns_t46l411_shape] th)) THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\w. lift(Tf(ns_t46l411_pr w))) /\
                smooth_map_on (:real^3) (\w. lift(Mf(ns_t46l411_pr w))) /\
                smooth_map_on (:real^3) (\w. lift(Sf(ns_t46l411_pr w)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46L411_PR_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:real->real. smooth_map_on (:real^1) (lift o f o drop)
       ==> smooth_map_on (:real^3) (\w:real^3. lift(f(w$3))) /\
           smooth_map_on (:real^3) (\w:real^3. lift(f(w$3 + &1 / &2)))`
  (LABEL_TAC "S1") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46L411_SL_COMP1 THEN
    ASM_REWRITE_TAC[OPEN_UNIV] THEN NS_T46L411_SL_TAC; ALL_TAC] THEN
  USE_THEN "S1" (fun th -> MAP_EVERY (fun t -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME t)))
    [`smooth_map_on (:real^1) (lift o G1 o drop)`;
     `smooth_map_on (:real^1) (lift o G2 o drop)`;
     `smooth_map_on (:real^1) (lift o G3 o drop)`]) THEN
  SUBGOAL_THEN `!x. &1 <= ns_t46l411_dd Tf Mf Sf c3 x` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_T46L411_DD_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. partial_derivative 3
          (\w. lift(ns_t46l411_ph Tf Mf Sf G1 G2 G3 c3 (ns_t46l411_pr w) (w$3))) w =
        lift((&1 + ns_t46l411_tt Tf Mf Sf g (ns_t46l411_pr w) (w$3) pow 2) /
             ns_t46l411_dd Tf Mf Sf c3 (ns_t46l411_pr w))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_T46L411_PD3_SLICE THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
      REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
      REWRITE_TAC[ns_t46l411_ph] THEN MATCH_MP_TAC NS_T46L411_SL_DIV THEN
      ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; REAL_ARITH `&1 <= x ==> ~(x = &0)`] THEN
      REWRITE_TAC[ns_t46l411_k1; ns_t46l411_k2; ns_t46l411_dd; ns_t46l411_rr] THEN
      NS_T46L411_SL_TAC;
      REWRITE_TAC[LIFT_DROP; NS_T46L411_PR_PUT; NS_T46L411_PUT_COMPONENT] THEN
      MATCH_MP_TAC NS_T46L411_PH_DERIV THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_t46l411_ph] THEN MATCH_MP_TAC NS_T46L411_SL_DIV THEN
    ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; REAL_ARITH `&1 <= x ==> ~(x = &0)`] THEN
    REWRITE_TAC[ns_t46l411_k1; ns_t46l411_k2; ns_t46l411_dd; ns_t46l411_rr] THEN
    NS_T46L411_SL_TAC;
    GEN_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < &1 + x`) THEN REWRITE_TAC[REAL_LE_POW_2];
    GEN_TAC THEN REWRITE_TAC[NS_T46L411_PR_PUT; NS_T46L411_PUT_BASIS2] THEN
    MATCH_MP_TAC NS_T46L411_PH_PER THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The core construction.                                                    *)
(* ------------------------------------------------------------------------- *)

let NS_T46L411_CORE = prove
 (`!(Af:real^2->real) (Tf:real^2->real) (Mf:real^2->real) (Sf:real^2->real)
    g G1 G2 G3 c3 mt MG.
     smooth_map_on (:real^2) (\x. lift(Af x)) /\
     smooth_map_on (:real^2) (\x. lift(Tf x)) /\
     smooth_map_on (:real^2) (\x. lift(Mf x)) /\
     smooth_map_on (:real^2) (\x. lift(Sf x)) /\
     (!x. &0 <= Sf x /\ Sf x <= &1) /\
     ns_t46l411_shape g G1 G2 G3 c3 mt MG
     ==> ?Ap Bp Th.
           smooth_map_on (:real^3) Ap /\ smooth_map_on (:real^3) Bp /\
           (!w. Ap(w + basis 3) = Ap w /\ Bp(w + basis 3) = Bp w) /\
           (!w. Mf(ns_t46l411_pr w) = &0 ==> Ap w = vec 0 /\ Bp w = vec 0) /\
           (!w u. ?ph. Th(ns_t46l411_put w ph) = u) /\
           (!w. Af(ns_t46l411_pr w) - &2 * drop(partial_derivative 3 Ap w) =
                Af(ns_t46l411_pr w) * ns_t46l411_dd Tf Mf Sf c3 (ns_t46l411_pr w) /
                (&1 + ns_t46l411_tt Tf Mf Sf g (ns_t46l411_pr w) (Th w) pow 2) /\
                --(Af(ns_t46l411_pr w) * Tf(ns_t46l411_pr w)) +
                &2 * drop(partial_derivative 3 Bp w) =
                --(Af(ns_t46l411_pr w) * ns_t46l411_dd Tf Mf Sf c3 (ns_t46l411_pr w) *
                   ns_t46l411_tt Tf Mf Sf g (ns_t46l411_pr w) (Th w) /
                   (&1 + ns_t46l411_tt Tf Mf Sf g (ns_t46l411_pr w) (Th w) pow 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Tf:real^2->real`; `Mf:real^2->real`; `Sf:real^2->real`;
                 `g:real->real`; `G1:real->real`; `G2:real->real`; `G3:real->real`;
                 `c3:real`; `mt:real`; `MG:real`] NS_T46L411_PH3) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `phf = \x:real^2 u:real. ns_t46l411_ph Tf Mf Sf G1 G2 G3 c3 x u` THEN
  SUBGOAL_THEN `!x u. ns_t46l411_ph Tf Mf Sf G1 G2 G3 c3 x u = (phf:real^2->real->real) x u`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "phf" THEN REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `\w. lift((phf:real^2->real->real) (ns_t46l411_pr w) (w$3))`
    NS_T46L411_INVERSE) THEN
  ASM_REWRITE_TAC[LIFT_DROP; NS_T46L411_PR_PUT; NS_T46L411_PUT_COMPONENT] THEN
  DISCH_THEN(X_CHOOSE_THEN `Th:real^3->real` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `ns_t46l411_shape g G1 G2 G3 c3 mt MG` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ns_t46l411_shape] th)) THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\w. lift(Af(ns_t46l411_pr w))) /\
                smooth_map_on (:real^3) (\w. lift(Tf(ns_t46l411_pr w))) /\
                smooth_map_on (:real^3) (\w. lift(Mf(ns_t46l411_pr w))) /\
                smooth_map_on (:real^3) (\w. lift(Sf(ns_t46l411_pr w)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46L411_PR_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\w. lift((G1:real->real)(Th w))) /\
                smooth_map_on (:real^3) (\w. lift((G1:real->real)(Th w + &1 / &2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46L411_SL_COMP1 THEN
    ASM_REWRITE_TAC[OPEN_UNIV] THEN NS_T46L411_SL_TAC; ALL_TAC] THEN
  ABBREV_TAC `Ap = \w:real^3. lift(inv(&2) * Af(ns_t46l411_pr w) * (w$3 - Th w))` THEN
  ABBREV_TAC `Bp = \w:real^3. lift(inv(&2) * Af(ns_t46l411_pr w) *
                    (Tf(ns_t46l411_pr w) * (w$3 - Th w) -
                     Mf(ns_t46l411_pr w) * ns_t46l411_k1 Sf G1 (ns_t46l411_pr w) (Th w)))` THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (Ap:real^3->real^1) /\
                smooth_map_on (:real^3) (Bp:real^3->real^1)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Ap"; "Bp"] THEN REWRITE_TAC[ns_t46l411_k1] THEN
    NS_T46L411_SL_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`Ap:real^3->real^1`; `Bp:real^3->real^1`; `Th:real^3->real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* periodicity *)
    X_GEN_TAC `w:real^3` THEN MAP_EVERY EXPAND_TAC ["Ap"; "Bp"] THEN
    REWRITE_TAC[NS_T46L411_PR_PUT; NS_T46L411_PUT_BASIS2] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP NS_T46L411_K1_PER th]) THEN
    REWRITE_TAC[REAL_ARITH `(a + &1) - (b + &1) = a - b`];
    (* vanishing *)
    X_GEN_TAC `w:real^3` THEN DISCH_TAC THEN
    SUBGOAL_THEN `Th(w:real^3) = w$3` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`w:real^3`; `(w:real^3)$3`] o
        check (fun th -> can (term_match [] `!w u. (Th:real^3->real)
               (ns_t46l411_put w ((phf:real^2->real->real) (ns_t46l411_pr w) u)) = u`)
               (concl th))) THEN
      SUBGOAL_THEN `(phf:real^2->real->real) (ns_t46l411_pr w) (w$3) = w$3` SUBST1_TAC THENL
       [EXPAND_TAC "phf" THEN REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L411_PH_ZERO THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[NS_T46L411_PUT_SELF]];
      MAP_EVERY EXPAND_TAC ["Ap"; "Bp"] THEN
      ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_SUB_RZERO;
                      LIFT_NUM]];
    (* surjectivity *)
    MAP_EVERY X_GEN_TAC [`w:real^3`; `u:real`] THEN
    EXISTS_TAC `(phf:real^2->real->real) (ns_t46l411_pr w) u` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the derivative formulas *)
  X_GEN_TAC `w:real^3` THEN
  SUBGOAL_THEN `&1 <= ns_t46l411_dd Tf Mf Sf c3 (ns_t46l411_pr w)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L411_DD_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:real^3` o
    check (fun th -> can (term_match [] `!w. drop(partial_derivative 3
       (\w. lift((Th:real^3->real) w)) w) * (c:real^3->real) w = &1`) (concl th))) THEN
  ABBREV_TAC `x = ns_t46l411_pr w` THEN
  ABBREV_TAC `tw = (Th:real^3->real) w` THEN
  ABBREV_TAC `th' = drop(partial_derivative 3 (\w. lift((Th:real^3->real) w)) w)` THEN
  ABBREV_TAC `tt = ns_t46l411_tt Tf Mf Sf g x tw` THEN
  ABBREV_TAC `dd = ns_t46l411_dd Tf Mf Sf c3 x` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `((\s. (Th:real^3->real)(ns_t46l411_put w s)) has_real_derivative th')
                (atreal (w$3))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\w. lift((Th:real^3->real) w)`; `w:real^3`; `(w:real^3)$3`]
      NS_T46L411_SLICE3) THEN
    REWRITE_TAC[LIFT_DROP; NS_T46L411_PUT_SELF] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(partial_derivative 3 (Ap:real^3->real^1) w) =
                inv(&2) * (Af:real^2->real) (x:real^2) * (&1 - th')` SUBST1_TAC THENL
   [SUBGOAL_THEN `partial_derivative 3 (Ap:real^3->real^1) w =
                  lift(inv(&2) * (Af:real^2->real) (x:real^2) * (&1 - th'))`
      (fun th -> REWRITE_TAC[th; LIFT_DROP]) THEN
    MATCH_MP_TAC NS_T46L411_PD3_SLICE THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      EXPAND_TAC "Ap" THEN
      REWRITE_TAC[LIFT_DROP; NS_T46L411_PR_PUT; NS_T46L411_PUT_COMPONENT] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\s. ns_t46l411_k1 Sf G1 x ((Th:real^3->real)(ns_t46l411_put w s)))
                 has_real_derivative ns_t46l411_hh Sf g x tw * th') (atreal (w$3))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s. (Th:real^3->real)(ns_t46l411_put w s)`;
                   `\u. ns_t46l411_k1 Sf G1 x u`; `th':real`;
                   `ns_t46l411_hh Sf g x tw`; `(w:real^3)$3`] REAL_DIFF_CHAIN_ATREAL) THEN
    REWRITE_TAC[o_DEF; NS_T46L411_PUT_SELF] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC NS_T46L411_K1_DERIV THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(partial_derivative 3 (Bp:real^3->real^1) w) =
                inv(&2) * (Af:real^2->real) x * ((Tf:real^2->real) x * (&1 - th') -
                     (Mf:real^2->real) x * (ns_t46l411_hh Sf g x tw * th'))` SUBST1_TAC THENL
   [SUBGOAL_THEN `partial_derivative 3 (Bp:real^3->real^1) w =
                  lift(inv(&2) * (Af:real^2->real) x * ((Tf:real^2->real) x * (&1 - th') -
                       (Mf:real^2->real) x * (ns_t46l411_hh Sf g x tw * th')))`
      (fun th -> REWRITE_TAC[th; LIFT_DROP]) THEN
    MATCH_MP_TAC NS_T46L411_PD3_SLICE THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      EXPAND_TAC "Bp" THEN
      REWRITE_TAC[LIFT_DROP; NS_T46L411_PR_PUT; NS_T46L411_PUT_COMPONENT] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `tt = (Tf:real^2->real) x + (Mf:real^2->real) x * ns_t46l411_hh Sf g x tw`
  ASSUME_TAC THENL
   [EXPAND_TAC "tt" THEN REWRITE_TAC[ns_t46l411_tt]; ALL_TAC] THEN
  SUBGOAL_THEN `th' = dd / (&1 + tt pow 2)` MP_TAC THENL
   [SUBGOAL_THEN `~(dd = &0) /\ ~(&1 + tt pow 2 = &0)` MP_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `tt:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      UNDISCH_TAC `th' * (&1 + tt pow 2) / dd = &1` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&1 + tt pow 2 = &0)` MP_TAC THENL
   [MP_TAC(SPEC `tt:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `tt = (Tf:real^2->real) x + (Mf:real^2->real) x * ns_t46l411_hh Sf g x tw` THEN
  CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* Fragment f5: compactness (positive lower bounds, bounds), the closed     *)
(* strip and its collars as compact sets, a rectangle around the strip      *)
(* inside an open set, product cutoffs, smooth extension by a cutoff, and   *)
(* the speed correction root rt(v) = zeta(v) sqrt(v* - v).                 *)
(* ========================================================================= *)

let NS_T46L411_COMPACT_POS = prove
 (`!K (f:real^N->real).
     compact K /\ (\x. lift(f x)) continuous_on K /\ (!x. x IN K ==> &0 < f x)
     ==> ?c. &0 < c /\ !x. x IN K ==> c <= f x`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `K:real^N->bool = {}` THENL
   [EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; REAL_LT_01]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^N->real`; `K:real^N->bool`] CONTINUOUS_ATTAINS_INF) THEN
  ASM_REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:real^N` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(f:real^N->real) x0` THEN ASM_SIMP_TAC[]);;

let NS_T46L411_COMPACT_BOUND = prove
 (`!K (f:real^N->real).
     compact K /\ (\x. lift(f x)) continuous_on K
     ==> ?B. !x. x IN K ==> abs(f x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (\x. lift((f:real^N->real) x)) K` COMPACT_IMP_BOUNDED) THEN
  ANTS_TAC THENL [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN ASM_REWRITE_TAC[];
                  ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; NORM_LIFT] THEN MESON_TAC[]);;

(* Continuity on a subset from smoothness on an open superset.             *)
let NS_T46L411_SMOOTH_CONT_SUBSET = prove
 (`!V K (f:real^N->real).
     open V /\ K SUBSET V /\ smooth_map_on V (\x. lift(f x))
     ==> (\x. lift(f x)) continuous_on K`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `V:real^N->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON]);;

(* The closed strip and its collars are compact.                            *)
let NS_T46L411_CSTRIP_INTERVAL = prove
 (`!a b. ns_bp_cstrip a b = interval[vector[a; --(&1)], vector[b; &1]]:real^2->bool`,
  REWRITE_TAC[EXTENSION; ns_bp_cstrip; IN_ELIM_THM; IN_INTERVAL; DIMINDEX_2;
              FORALL_2; VECTOR_2] THEN REAL_ARITH_TAC);;

let NS_T46L411_CSTRIP_COMPACT = prove
 (`!a b. compact(ns_bp_cstrip a b)`,
  REWRITE_TAC[NS_T46L411_CSTRIP_INTERVAL; COMPACT_INTERVAL]);;

let NS_T46L411_COLLAR_COMPACT = prove
 (`!a b c d. compact {w:real^2 | w IN ns_bp_cstrip a b /\ (w$1 <= c \/ d <= w$1)}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{w:real^2 | w IN ns_bp_cstrip a b /\ (w$1 <= c \/ d <= w$1)} =
    (ns_bp_cstrip a b INTER {w | w$1 <= c}) UNION
    (ns_bp_cstrip a b INTER {w | w$1 >= d})` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; IN_UNION; real_ge] THEN MESON_TAC[];
    MATCH_MP_TAC COMPACT_UNION THEN CONJ_TAC THEN
    MATCH_MP_TAC COMPACT_INTER_CLOSED THEN
    REWRITE_TAC[NS_T46L411_CSTRIP_COMPACT; CLOSED_HALFSPACE_COMPONENT_LE;
                CLOSED_HALFSPACE_COMPONENT_GE]]);;

let NS_T46L411_BOX3_COMPACT = prove
 (`!a b. compact {w:real^3 | a <= w$1 /\ w$1 <= b /\ abs(w$2) <= &1 /\
                             &0 <= w$3 /\ w$3 <= &1}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{w:real^3 | a <= w$1 /\ w$1 <= b /\ abs(w$2) <= &1 /\ &0 <= w$3 /\ w$3 <= &1} =
    interval[vector[a; --(&1); &0], vector[b; &1; &1]]` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[COMPACT_INTERVAL]]);;

(* A closed rectangle around the strip inside an open superset.            *)
let NS_T46L411_RECT_IN_OPEN = prove
 (`!V a b. open V /\ a <= b /\ ns_bp_cstrip a b SUBSET V
     ==> ?r. &0 < r /\
             !w:real^2. a - r <= w$1 /\ w$1 <= b + r /\ abs(w$2) <= &1 + r ==> w IN V`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_cstrip a b`; `(:real^2) DIFF V`] SEPARATE_COMPACT_CLOSED) THEN
  ASM_SIMP_TAC[NS_T46L411_CSTRIP_COMPACT; GSYM OPEN_CLOSED] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / &3` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `vector[max a (min ((w:real^2)$1) b); max (--(&1)) (min (w$2) (&1))]:real^2 IN
    ns_bp_cstrip a b` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`vector[max a (min ((w:real^2)$1) b); max (--(&1)) (min (w$2) (&1))]:real^2`;
     `w:real^2`]) THEN
  ASM_REWRITE_TAC[REAL_NOT_LE] THEN
  REWRITE_TAC[dist] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `sum(1..dimindex(:2))
     (\i. abs((vector[max a (min ((w:real^2)$1) b);
                      max (--(&1)) (min (w$2) (&1))] - w:real^2)$i))` THEN
  REWRITE_TAC[NORM_LE_L1] THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

(* One-dimensional cutoffs: 1 on [a - r/2, b + r/2], 0 outside (a - r, b + r). *)
let ns_t46l411_cut1 = new_definition
 `ns_t46l411_cut1 a b r t =
    smooth_step((t - (a - r)) / (r / &2)) * smooth_step(((b + r) - t) / (r / &2))`;;

let NS_T46L411_CUT1_PROPS = prove
 (`!a b r t. &0 < r
     ==> &0 <= ns_t46l411_cut1 a b r t /\ ns_t46l411_cut1 a b r t <= &1 /\
         (a - r / &2 <= t /\ t <= b + r / &2 ==> ns_t46l411_cut1 a b r t = &1) /\
         (~(ns_t46l411_cut1 a b r t = &0) ==> a - r < t /\ t < b + r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_t46l411_cut1] THEN
  SUBGOAL_THEN `&0 < r / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[SMOOTH_STEP_BOUNDS];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[SMOOTH_STEP_BOUNDS];
    STRIP_TAC THEN
    SUBGOAL_THEN `smooth_step((t - (a - r)) / (r / &2)) = &1 /\
                  smooth_step(((b + r) - t) / (r / &2)) = &1`
      (fun th -> REWRITE_TAC[th; REAL_MUL_LID]) THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_STEP_1 THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[DE_MORGAN_THM; REAL_NOT_LT] THEN STRIP_TAC THENL
     [SUBGOAL_THEN `smooth_step((t - (a - r)) / (r / &2)) = &0`
        (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]);
      SUBGOAL_THEN `smooth_step(((b + r) - t) / (r / &2)) = &0`
        (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO])] THEN
    MATCH_MP_TAC SMOOTH_STEP_0 THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L411_CUT1_SMOOTH = prove
 (`!s (f:real^M->real) a b r.
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(ns_t46l411_cut1 a b r (f x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_t46l411_cut1; real_div] THEN
  NS_T46L411_SL_TAC);;

(* Smooth extension by a cutoff that vanishes off a closed subset of V.    *)
let NS_T46L411_EXTEND = prove
 (`!V C (k:real^N->real) (f:real^N->real^1).
     open V /\ closed C /\ C SUBSET V /\
     smooth_map_on (:real^N) (\x. lift(k x)) /\ smooth_map_on V f /\
     (!x. ~(k x = &0) ==> x IN C)
     ==> smooth_map_on (:real^N) (\x. lift(k x * drop(f x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; SUBSET_UNIV] THEN X_GEN_TAC `x0:real^N` THEN
  ASM_CASES_TAC `(x0:real^N) IN V` THENL
   [MAP_EVERY EXISTS_TAC [`V:real^N->bool`; `\x. lift((k:real^N->real) x * drop(f x))`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L411_SL_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^N)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]];
    MAP_EVERY EXISTS_TAC [`(:real^N) DIFF C`; `\x:real^N. vec 0:real^1`] THEN
    ASM_REWRITE_TAC[GSYM closed; SMOOTH_MAP_ON_CONST; IN_DIFF; IN_UNIV] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `y:real^N` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(k:real^N->real) y = &0` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[REAL_MUL_LZERO; LIFT_NUM]]]);;

(* ========================================================================= *)
(* Fragment f6: the speed correction (cutoff zeta and root rt), and the     *)
(* cone algebra of the loop states: for a shear v (1, t) / (1 + t^2) the    *)
(* gap vector Psi is (v / (1 + t^2), v - 2, Pc - v, 2 (Pc - v)^2 -          *)
(* (v - 2) Jc^2); its components are positive when Pc > 2 and              *)
(* 2 < v < U(Pc, Jc); and an explicit lower bound U >= 2 + d^2 / Den.      *)
(* ========================================================================= *)

(* Division by a constant (any constant: x / 0 = 0), and a tactic with it.  *)
let NS_T46L411_SL_DIVC = prove
 (`!s (f:real^M->real) c.
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(f x / c))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_ARITH `x / c = inv c * x`] THEN
  MATCH_MP_TAC NS_T46L411_SL_MUL THEN ASM_REWRITE_TAC[NS_T46L411_SL_CONST]);;

let NS_T46L411_SL_TAC2 =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_T46L411_SL_ADD ORELSE MATCH_MP_TAC NS_T46L411_SL_SUB ORELSE
          MATCH_MP_TAC NS_T46L411_SL_MUL ORELSE MATCH_MP_TAC NS_T46L411_SL_NEG ORELSE
          MATCH_MP_TAC NS_T46L411_SL_POW ORELSE MATCH_MP_TAC NS_T46L411_SL_COS ORELSE
          MATCH_MP_TAC NS_T46L411_SL_STEP ORELSE MATCH_MP_TAC NS_T46L411_SL_DIVC) THEN
         REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_T46L411_SL_CONST; NS_T46L411_SL_COORD; NS_T46L411_SL_DROPX;
               OPEN_UNIV];;

let ns_t46l411_zeta = new_definition
 `ns_t46l411_zeta dl v = &1 - smooth_step((v - (&2 + dl / &8)) / (dl / &8))`;;

let ns_t46l411_rt = new_definition
 `ns_t46l411_rt dl v = ns_t46l411_zeta dl v * sqrt((&2 + dl / &2) - v)`;;

let NS_T46L411_ZETA_PROPS = prove
 (`!dl v. &0 < dl
     ==> &0 <= ns_t46l411_zeta dl v /\ ns_t46l411_zeta dl v <= &1 /\
         (v <= &2 + dl / &8 ==> ns_t46l411_zeta dl v = &1) /\
         (&2 + dl / &4 <= v ==> ns_t46l411_zeta dl v = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_t46l411_zeta] THEN
  SUBGOAL_THEN `&0 < dl / &8` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `(v - (&2 + dl / &8)) / (dl / &8)` SMOOTH_STEP_BOUNDS) THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `smooth_step((v - (&2 + dl / &8)) / (dl / &8)) = &0`
      (fun th -> REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
    MATCH_MP_TAC SMOOTH_STEP_0 THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `smooth_step((v - (&2 + dl / &8)) / (dl / &8)) = &1`
      (fun th -> REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
    MATCH_MP_TAC SMOOTH_STEP_1 THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    ASM_REAL_ARITH_TAC]);;

let NS_T46L411_RT_PROPS = prove
 (`!dl v. &0 < dl
     ==> &0 <= ns_t46l411_rt dl v /\
         ns_t46l411_rt dl v pow 2 =
         ns_t46l411_zeta dl v pow 2 * ((&2 + dl / &2) - v) /\
         (&2 + dl / &4 <= v ==> ns_t46l411_rt dl v = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`dl:real`; `v:real`] NS_T46L411_ZETA_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ns_t46l411_rt] THEN
  ASM_CASES_TAC `&2 + dl / &4 <= v` THENL
   [ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_LE_REFL] THEN
    REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= (&2 + dl / &2) - v` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; SQRT_POS_LE; REAL_POW_MUL; SQRT_POW_2]);;

let NS_T46L411_RT_SMOOTH = prove
 (`!dl. &0 < dl ==> smooth_map_on (:real^1) (lift o ns_t46l411_rt dl o drop)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; SUBSET_UNIV] THEN X_GEN_TAC `x0:real^1` THEN
  SUBGOAL_THEN `open {x:real^1 | drop x < &2 + &3 * dl / &8} /\
                open {x:real^1 | &2 + dl / &4 < drop x}` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[drop; OPEN_HALFSPACE_COMPONENT_LT];
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
    ALL_TAC] THEN
  ASM_CASES_TAC `drop x0 < &2 + &3 * dl / &8` THENL
   [MAP_EVERY EXISTS_TAC [`{x:real^1 | drop x < &2 + &3 * dl / &8}`;
                          `lift o ns_t46l411_rt dl o drop`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[o_DEF; ns_t46l411_rt; ns_t46l411_zeta] THEN
    MATCH_MP_TAC NS_T46L411_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [NS_T46L411_SL_TAC2;
      MATCH_MP_TAC NS_T46L411_SL_SQRT THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THENL [NS_T46L411_SL_TAC2; ASM_REAL_ARITH_TAC]];
    MAP_EVERY EXISTS_TAC [`{x:real^1 | &2 + dl / &4 < drop x}`;
                          `\x:real^1. vec 0:real^1`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SMOOTH_MAP_ON_CONST; o_THM] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`dl:real`; `drop y`] NS_T46L411_RT_PROPS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ns_t46l411_rt dl (drop y) = &0` (fun th -> REWRITE_TAC[th; LIFT_NUM]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* Composition form.                                                          *)
let NS_T46L411_SL_RT = prove
 (`!s (f:real^M->real) dl.
     &0 < dl /\ open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(ns_t46l411_rt dl (f x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L411_SL_COMP1 THEN
  ASM_SIMP_TAC[NS_T46L411_RT_SMOOTH]);;

(* ------------------------------------------------------------------------- *)
(* Cone algebra of the states v (1, t) / (1 + t^2).                          *)
(* ------------------------------------------------------------------------- *)

let NS_T46L411_PSI_STATE = prove
 (`!v t p1 p2. &0 < v
     ==> ns_bp_Psi (v / (&1 + t pow 2)) (--(v * t / (&1 + t pow 2))) p1 p2 =
         vector[v / (&1 + t pow 2); v - &2; (p1 + t * p2) - v;
                &2 * ((p1 + t * p2) - v) pow 2 - (v - &2) * (p2 - t * p1) pow 2]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&1 + t pow 2 = &0)` ASSUME_TAC THENL
   [MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `v / (&1 + t pow 2) + (--(v * t / (&1 + t pow 2))) pow 2 / (v / (&1 + t pow 2)) = v /\
    --(v * t / (&1 + t pow 2)) / (v / (&1 + t pow 2)) = --t`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(&1 + t pow 2 = &0)` THEN UNDISCH_TAC `&0 < v` THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_bp_Psi] THEN
  REWRITE_TAC[REAL_ARITH `p1 - --t * p2 = p1 + t * p2`;
              REAL_ARITH `p2 + --t * p1 = p2 - t * p1`]);;

let NS_T46L411_PSI_POS = prove
 (`!v t p1 p2.
     &2 < p1 + t * p2 /\ &2 < v /\ v < ns_cone_U (p1 + t * p2) (p2 - t * p1)
     ==> !i. 1 <= i /\ i <= 4
             ==> &0 < (ns_bp_Psi (v / (&1 + t pow 2)) (--(v * t / (&1 + t pow 2)))
                                 p1 p2)$i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`v:real`; `p1 + t * p2`; `p2 - t * p1`] NS_CONE_EQUIV_CORE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_T46L411_PSI_STATE; REAL_ARITH `&2 < v ==> &0 < v`] THEN
  REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 4 <=> i = 1 \/ i = 2 \/ i = 3 \/ i = 4`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_4] THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

(* An explicit lower bound for the upper speed bound U.                      *)
let NS_T46L411_U_LOWER = prove
 (`!P J d Pm Jm.
     &0 < d /\ &2 + d <= P /\ P <= &2 + Pm /\ abs J <= Jm
     ==> &2 + d pow 2 / (Pm + Jm pow 2 / &4 + Jm * sqrt(Pm / &2 + Jm pow 2 / &16))
         <= ns_cone_U P J`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cone_U] THEN
  ABBREV_TAC `p = P - &2` THEN
  SUBGOAL_THEN `P = p + &2` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(p + &2) - &2 = p`] THEN
  SUBGOAL_THEN `&0 <= abs J /\ abs J pow 2 <= Jm pow 2 /\ d <= p /\ p <= Pm`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_POS] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
                    ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= p / &2 + J pow 2 / &16` ASSUME_TAC THENL
   [MP_TAC(SPEC `J:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt(p / &2 + J pow 2 / &16) /\
                sqrt(p / &2 + J pow 2 / &16) pow 2 = p / &2 + J pow 2 / &16 /\
                sqrt(p / &2 + J pow 2 / &16) <= sqrt(Pm / &2 + Jm pow 2 / &16)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LE; SQRT_POW_2] THEN
    MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `abs J pow 2 <= Jm pow 2` THEN REWRITE_TAC[REAL_POW2_ABS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `s = sqrt(p / &2 + J pow 2 / &16)` THEN
  ABBREV_TAC `sm = sqrt(Pm / &2 + Jm pow 2 / &16)` THEN
  SUBGOAL_THEN `&0 <= Jm /\ &0 <= sm` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  ABBREV_TAC `den = p + J pow 2 / &4 + abs J * s` THEN
  ABBREV_TAC `Den = Pm + Jm pow 2 / &4 + Jm * sm` THEN
  SUBGOAL_THEN `&0 < den /\ den <= Den` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["den"; "Den"] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `J:real` REAL_LE_POW_2) THEN
      SUBGOAL_THEN `&0 <= abs J * s` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `abs J * s <= Jm * sm` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `abs J pow 2 <= Jm pow 2` THEN REWRITE_TAC[REAL_POW2_ABS] THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p + &2) + J pow 2 / &4 - abs J * s = &2 + p pow 2 / den` SUBST1_TAC THENL
   [SUBGOAL_THEN `abs J pow 2 = J pow 2` MP_TAC THENL
     [REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
    UNDISCH_TAC `s pow 2 = p / &2 + J pow 2 / &16` THEN
    UNDISCH_TAC `p + J pow 2 / &4 + abs J * s = den` THEN
    SUBGOAL_THEN `~(den = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`abs J`, `aj:real`) THEN REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> &2 + x <= &2 + y`) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `p pow 2 / Den` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&0 < Den` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < Den` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment f7: the data.  Global smooth extensions (a, ts, p2) from the    *)
(* strip (product cutoff around the strip inside the open set where a > 0) *)
(* and the constants given by compactness of the strip and of its collars. *)
(* ========================================================================= *)

let NS_T46L411_VECTOR2_ETA = prove
 (`!w:real^2. vector[w$1; w$2] = w`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

let NS_T46L411_IN_CSTRIP = prove
 (`!a b X eta. vector[X; eta]:real^2 IN ns_bp_cstrip a b <=>
               a <= X /\ X <= b /\ abs eta <= &1`,
  REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM; VECTOR_2]);;

(* The open set where the smooth map a is positive.                          *)
let NS_T46L411_POS_OPEN = prove
 (`!V (a:real^2->real^1).
     open V /\ smooth_map_on V a ==> open {x | x IN V /\ &0 < drop(a x)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:real^2->real^1`; `V:real^2->bool`; `{y:real^1 | &0 < drop y}`]
    CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; OPEN_DROP_POSITIVE; IN_ELIM_THM]);;

let NS_T46L411_EXTENSIONS = prove
 (`!Xm Xp V (a:real^2->real^1) (bs:real^2->real^1) (p2:real^2->real^1).
     Xm <= Xp /\ open V /\ ns_bp_cstrip Xm Xp SUBSET V /\
     smooth_map_on V a /\ smooth_map_on V bs /\ smooth_map_on V p2 /\
     (!w. w IN ns_bp_cstrip Xm Xp ==> &0 < drop(a w))
     ==> ?aE tsE p2E.
           smooth_map_on (:real^2) (\x. lift(aE x)) /\
           smooth_map_on (:real^2) (\x. lift(tsE x)) /\
           smooth_map_on (:real^2) (\x. lift(p2E x)) /\
           (!x. &0 < aE x) /\
           (!x. x IN ns_bp_cstrip Xm Xp
                ==> aE x = drop(a x) /\ tsE x = --(drop(bs x)) / drop(a x) /\
                    p2E x = drop(p2 x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `V1 = {x:real^2 | x IN V /\ &0 < drop((a:real^2->real^1) x)}` THEN
  SUBGOAL_THEN `open (V1:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "V1" THEN MATCH_MP_TAC NS_T46L411_POS_OPEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_cstrip Xm Xp SUBSET (V1:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "V1" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(V1:real^2->bool) SUBSET V /\ !x. x IN V1 ==> &0 < drop((a:real^2->real^1) x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V1" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`V1:real^2->bool`; `Xm:real`; `Xp:real`] NS_T46L411_RECT_IN_OPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `kap = \w:real^2. ns_t46l411_cut1 Xm Xp r (w$1) *
                              ns_t46l411_cut1 (--(&1)) (&1) r (w$2)` THEN
  ABBREV_TAC `C = interval[vector[Xm - r; --(&1) - r], vector[Xp + r; &1 + r]]:real^2->bool` THEN
  SUBGOAL_THEN `closed (C:real^2->bool) /\ C SUBSET V1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[CLOSED_INTERVAL; SUBSET; IN_INTERVAL; DIMINDEX_2;
                                    FORALL_2; VECTOR_2] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^2) (\x. lift((kap:real^2->real) x))` ASSUME_TAC THENL
   [EXPAND_TAC "kap" THEN MATCH_MP_TAC NS_T46L411_SL_MUL THEN
    REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46L411_CUT1_SMOOTH THEN
    SIMP_TAC[OPEN_UNIV; NS_T46L411_SL_COORD];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= (kap:real^2->real) x /\ kap x <= &1 /\
                    (~(kap x = &0) ==> Xm - r <= x$1 /\ x$1 <= Xp + r /\
                                       abs(x$2) <= &1 + r) /\
                    (x IN ns_bp_cstrip Xm Xp ==> kap x = &1)` (LABEL_TAC "kp") THENL
   [X_GEN_TAC `x:real^2` THEN EXPAND_TAC "kap" THEN
    MP_TAC(MATCH_MP (SPECL [`Xm:real`; `Xp:real`; `r:real`; `(x:real^2)$1`]
      NS_T46L411_CUT1_PROPS) (ASSUME `&0 < r`)) THEN
    MP_TAC(MATCH_MP (SPECL [`--(&1)`; `&1`; `r:real`; `(x:real^2)$2`]
      NS_T46L411_CUT1_PROPS) (ASSUME `&0 < r`)) THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `~(ns_t46l411_cut1 Xm Xp r ((x:real^2)$1) *
                     ns_t46l411_cut1 (--(&1)) (&1) r (x$2) = &0)` THEN
      REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
      UNDISCH_TAC `~(ns_t46l411_cut1 Xm Xp r ((x:real^2)$1) = &0)
                   ==> Xm - r < x$1 /\ x$1 < Xp + r` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      UNDISCH_TAC `~(ns_t46l411_cut1 Xm Xp r ((x:real^2)$1) *
                     ns_t46l411_cut1 (--(&1)) (&1) r (x$2) = &0)` THEN
      REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
      UNDISCH_TAC `~(ns_t46l411_cut1 Xm Xp r ((x:real^2)$1) = &0)
                   ==> Xm - r < x$1 /\ x$1 < Xp + r` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      UNDISCH_TAC `~(ns_t46l411_cut1 Xm Xp r ((x:real^2)$1) *
                     ns_t46l411_cut1 (--(&1)) (&1) r (x$2) = &0)` THEN
      REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
      UNDISCH_TAC `~(ns_t46l411_cut1 (--(&1)) (&1) r ((x:real^2)$2) = &0)
                   ==> --(&1) - r < x$2 /\ x$2 < &1 + r` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      UNDISCH_TAC `(x:real^2) IN ns_bp_cstrip Xm Xp` THEN
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ns_t46l411_cut1 Xm Xp r ((x:real^2)$1) = &1 /\
                    ns_t46l411_cut1 (--(&1)) (&1) r (x$2) = &1`
        (fun th -> REWRITE_TAC[th; REAL_MUL_LID]) THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. ~((kap:real^2->real) x = &0) ==> x IN C` (LABEL_TAC "kC") THENL
   [X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    USE_THEN "kp" (MP_TAC o SPEC `x:real^2`) THEN
    REWRITE_TAC[ASSUME `~((kap:real^2->real) x = &0)`] THEN
    STRIP_TAC THEN EXPAND_TAC "C" THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V1 (\x. lift(--(drop((bs:real^2->real^1) x)) /
                                       drop((a:real^2->real^1) x)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L411_SL_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L411_SL_NEG THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX];
      REWRITE_TAC[LIFT_DROP; ETA_AX]] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V1 (a:real^2->real^1) /\ smooth_map_on V1 (p2:real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\x:real^2. (kap:real^2->real) x * drop((a:real^2->real^1) x) + (&1 - kap x)`;
    `\x:real^2. (kap:real^2->real) x *
                drop((\x. lift(--(drop((bs:real^2->real^1) x)) /
                                 drop((a:real^2->real^1) x))) x)`;
    `\x:real^2. (kap:real^2->real) x * drop((p2:real^2->real^1) x)`] THEN
  REWRITE_TAC[LIFT_DROP] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L411_SL_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L411_EXTEND THEN
      MAP_EVERY EXISTS_TAC [`V1:real^2->bool`; `C:real^2->bool`] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC NS_T46L411_SL_SUB THEN ASM_REWRITE_TAC[OPEN_UNIV; NS_T46L411_SL_CONST]];
    MP_TAC(ISPECL [`V1:real^2->bool`; `C:real^2->bool`; `kap:real^2->real`;
                   `\x. lift(--(drop((bs:real^2->real^1) x)) / drop((a:real^2->real^1) x))`]
      NS_T46L411_EXTEND) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    MATCH_MP_TAC NS_T46L411_EXTEND THEN
    MAP_EVERY EXISTS_TAC [`V1:real^2->bool`; `C:real^2->bool`] THEN ASM_MESON_TAC[];
    X_GEN_TAC `x:real^2` THEN
    USE_THEN "kp" (STRIP_ASSUME_TAC o SPEC `x:real^2`) THEN
    ASM_CASES_TAC `(kap:real^2->real) x = &0` THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < drop((a:real^2->real^1) x)` ASSUME_TAC THENL
     [USE_THEN "kC" (MP_TAC o SPEC `x:real^2`) THEN
      REWRITE_TAC[ASSUME `~((kap:real^2->real) x = &0)`] THEN
      ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (kap:real^2->real) x * drop((a:real^2->real^1) x)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    USE_THEN "kp" (MP_TAC o SPEC `x:real^2`) THEN
    REWRITE_TAC[ASSUME `(x:real^2) IN ns_bp_cstrip Xm Xp`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* The constants given by compactness.                                       *)
let NS_T46L411_CONSTANTS = prove
 (`!Xm Xp e0 V (a:real^2->real^1) (bs:real^2->real^1) (p1:real^2->real^1)
    (p2:real^2->real^1).
     open V /\ ns_bp_cstrip Xm Xp SUBSET V /\
     smooth_map_on V a /\ smooth_map_on V bs /\ smooth_map_on V p1 /\
     smooth_map_on V p2 /\
     (!X eta. Xm <= X /\ X <= Xp /\ abs eta <= &1
              ==> ns_relaxed_cone (ns_pv a X eta) (ns_pv bs X eta) (ns_pv p1 X eta)
                                  (ns_pv p2 X eta)) /\
     (!X eta. ((Xm <= X /\ X <= Xm + e0) \/ (Xp - e0 <= X /\ X <= Xp)) /\ abs eta <= &1
              ==> &2 < ns_pv a X eta + ns_pv bs X eta pow 2 / ns_pv a X eta)
     ==> ?a0 d0 B1 B2 Bt me.
           &0 < a0 /\ &0 < d0 /\ &0 < me /\
           !x. x IN ns_bp_cstrip Xm Xp
               ==> a0 <= drop(a x) /\
                   &2 + &2 * d0 <=
                   drop(p1 x) + (--(drop(bs x)) / drop(a x)) * drop(p2 x) /\
                   abs(drop(p1 x)) <= B1 /\ abs(drop(p2 x)) <= B2 /\
                   abs(--(drop(bs x)) / drop(a x)) <= Bt /\
                   (x$1 <= Xm + e0 \/ Xp - e0 <= x$1
                    ==> &2 + me <= drop(a x) + drop(bs x) pow 2 / drop(a x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ns_bp_cstrip Xm Xp
        ==> ns_relaxed_cone (drop((a:real^2->real^1) x)) (drop((bs:real^2->real^1) x))
                            (drop((p1:real^2->real^1) x)) (drop((p2:real^2->real^1) x))`
  (LABEL_TAC "rel") THENL
   [X_GEN_TAC `x:real^2` THEN
    ONCE_REWRITE_TAC[GSYM NS_T46L411_VECTOR2_ETA] THEN
    REWRITE_TAC[NS_T46L411_IN_CSTRIP; GSYM ns_pv] THEN
    DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ns_bp_cstrip Xm Xp /\ (x$1 <= Xm + e0 \/ Xp - e0 <= x$1)
        ==> &2 < drop((a:real^2->real^1) x) +
                 drop((bs:real^2->real^1) x) pow 2 / drop(a x)`
  (LABEL_TAC "col") THENL
   [X_GEN_TAC `x:real^2` THEN
    ONCE_REWRITE_TAC[GSYM NS_T46L411_VECTOR2_ETA] THEN
    REWRITE_TAC[NS_T46L411_IN_CSTRIP; GSYM ns_pv; VECTOR_2] THEN STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ns_bp_cstrip Xm Xp ==> &0 < drop((a:real^2->real^1) x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "rel" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^2) IN ns_bp_cstrip Xm Xp`))) THEN
    SIMP_TAC[ns_relaxed_cone]; ALL_TAC] THEN
  ABBREV_TAC `V1 = {x:real^2 | x IN V /\ &0 < drop((a:real^2->real^1) x)}` THEN
  SUBGOAL_THEN `open (V1:real^2->bool) /\ ns_bp_cstrip Xm Xp SUBSET V1 /\
                V1 SUBSET V /\ !x. x IN V1 ==> ~(drop((a:real^2->real^1) x) = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V1" THEN
    ASM_SIMP_TAC[NS_T46L411_POS_OPEN; SUBSET; IN_ELIM_THM; REAL_LT_IMP_NZ] THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V1 (\x. lift(drop((a:real^2->real^1) x))) /\
                smooth_map_on V1 (\x. lift(drop((bs:real^2->real^1) x))) /\
                smooth_map_on V1 (\x. lift(drop((p1:real^2->real^1) x))) /\
                smooth_map_on V1 (\x. lift(drop((p2:real^2->real^1) x)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_DROP; ETA_AX] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:real^2->real. smooth_map_on V1 (\x. lift(f x))
        ==> (\x. lift(f x)) continuous_on ns_bp_cstrip Xm Xp`
  (LABEL_TAC "cont") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L411_SMOOTH_CONT_SUBSET THEN
    EXISTS_TAC `V1:real^2->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on V1 (\x. lift(--(drop((bs:real^2->real^1) x)) / drop((a:real^2->real^1) x)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L411_SL_DIV THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC NS_T46L411_SL_NEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on V1 (\x. lift(drop((bs:real^2->real^1) x) pow 2 /
                               drop((a:real^2->real^1) x)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L411_SL_DIV THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC NS_T46L411_SL_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* a0 *)
  MP_TAC(ISPECL [`ns_bp_cstrip Xm Xp`; `\x. drop((a:real^2->real^1) x)`]
    NS_T46L411_COMPACT_POS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_T46L411_CSTRIP_COMPACT] THEN
    USE_THEN "cont" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:real` (STRIP_ASSUME_TAC o BETA_RULE)) THEN
  (* d0 *)
  MP_TAC(ISPECL [`ns_bp_cstrip Xm Xp`;
                 `\x. (drop((p1:real^2->real^1) x) +
                       (--(drop((bs:real^2->real^1) x)) / drop((a:real^2->real^1) x)) *
                       drop((p2:real^2->real^1) x)) - &2`]
    NS_T46L411_COMPACT_POS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_T46L411_CSTRIP_COMPACT] THEN CONJ_TAC THENL
     [USE_THEN "cont" MATCH_MP_TAC THEN NS_T46L411_SL_TAC2;
      X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
      USE_THEN "rel" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^2) IN ns_bp_cstrip Xm Xp`))) THEN
      REWRITE_TAC[ns_relaxed_cone] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (STRIP_ASSUME_TAC o BETA_RULE)) THEN
  (* bounds *)
  MP_TAC(ISPECL [`ns_bp_cstrip Xm Xp`; `\x. drop((p1:real^2->real^1) x)`]
    NS_T46L411_COMPACT_BOUND) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_T46L411_CSTRIP_COMPACT] THEN
    USE_THEN "cont" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` (ASSUME_TAC o BETA_RULE)) THEN
  MP_TAC(ISPECL [`ns_bp_cstrip Xm Xp`; `\x. drop((p2:real^2->real^1) x)`]
    NS_T46L411_COMPACT_BOUND) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_T46L411_CSTRIP_COMPACT] THEN
    USE_THEN "cont" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real` (ASSUME_TAC o BETA_RULE)) THEN
  MP_TAC(ISPECL [`ns_bp_cstrip Xm Xp`;
                 `\x. --(drop((bs:real^2->real^1) x)) / drop((a:real^2->real^1) x)`]
    NS_T46L411_COMPACT_BOUND) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_T46L411_CSTRIP_COMPACT] THEN
    USE_THEN "cont" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bt:real` (ASSUME_TAC o BETA_RULE)) THEN
  (* me *)
  MP_TAC(ISPECL [`{w:real^2 | w IN ns_bp_cstrip Xm Xp /\ (w$1 <= Xm + e0 \/ Xp - e0 <= w$1)}`;
                 `\x. (drop((a:real^2->real^1) x) +
                       drop((bs:real^2->real^1) x) pow 2 / drop(a x)) - &2`]
    NS_T46L411_COMPACT_POS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_T46L411_COLLAR_COMPACT; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `ns_bp_cstrip Xm Xp` THEN
      CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
      USE_THEN "cont" MATCH_MP_TAC THEN NS_T46L411_SL_TAC2;
      X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
      USE_THEN "col" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^2) IN ns_bp_cstrip Xm Xp /\
                 (x$1 <= Xm + e0 \/ Xp - e0 <= x$1)`))) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `me:real` (STRIP_ASSUME_TAC o BETA_RULE)) THEN
  MAP_EVERY EXISTS_TAC
   [`a0:real`; `c / &2`; `B1:real`; `B2:real`; `Bt:real`; `me:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^2` o
      check (fun th -> can (find_term ((=) `c:real`)) (concl th) &&
                       is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ASM_SIMP_TAC[];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^2` o
      check (fun th -> can (find_term ((=) `me:real`)) (concl th) &&
                       is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f8: scalar estimates for the loop states: the tilt keeps        *)
(* Pc(t) >= Pc(ts) - d0, the bounds for Pc and Jc, the bound mu <= mumax,  *)
(* and the range 2 < v <= 2 + dl/2 of the corrected speed.                  *)
(* ========================================================================= *)

let NS_T46L411_TILT = prove
 (`!p2 mu sg ga gb d0 B2 mumax mt MG eps.
     &0 <= mu /\ mu <= mumax /\ abs p2 <= B2 /\ &0 <= sg /\ sg <= &1 /\
     (eps <= p2 ==> sg = &1) /\ (p2 <= --eps ==> sg = &0) /\
     --mt <= ga /\ --mt <= gb /\ abs ga <= MG /\ abs gb <= MG /\
     &0 < eps /\ B2 * mumax * mt <= d0 /\ &2 * eps * mumax * MG <= d0 /\
     &0 <= mt /\ &0 < d0
     ==> --d0 <= p2 * (mu * (sg * ga - (&1 - sg) * gb))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= MG /\ &0 <= mumax` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `ga:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `eps <= p2` THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_SUB_RZERO; REAL_MUL_LID] THEN
    SUBGOAL_THEN `&0 <= p2 * mu` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (p2 * mu) * (ga + mt)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(p2 * mu) * mt <= (B2 * mumax) * mt` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `B2 * mumax * mt <= d0` THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `p2 <= --eps` THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_SUB_RZERO; REAL_MUL_LZERO; REAL_SUB_LZERO; REAL_MUL_LID] THEN
    SUBGOAL_THEN `&0 <= --p2 * mu` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (--p2 * mu) * (gb + mt)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(--p2 * mu) * mt <= (B2 * mumax) * mt` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `B2 * mumax * mt <= d0` THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(sg * ga - (&1 - sg) * gb) <= MG` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sg * MG + (&1 - sg) * MG` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= a /\ abs y <= b ==> abs(x - y) <= a + b`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(p2 * (mu * (sg * ga - (&1 - sg) * gb))) <= eps * (mumax * MG)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
                    ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `&2 * eps * mumax * MG <= d0` THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN REAL_ARITH_TAC);;

let NS_T46L411_PJ_BOUNDS = prove
 (`!t p1 p2 Tm B1 B2.
     abs t <= Tm /\ abs p1 <= B1 /\ abs p2 <= B2
     ==> p1 + t * p2 <= B1 + Tm * B2 /\ abs(p2 - t * p1) <= B2 + Tm * B1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(t * p2) <= Tm * B2 /\ abs(t * p1) <= Tm * B1` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ASM_REAL_ARITH_TAC]);;

let NS_T46L411_MU_BOUND = prove
 (`!chi rt A R a0.
     &0 <= chi /\ chi <= &1 /\ &0 <= rt /\ rt pow 2 <= &3 /\ &0 < a0 /\
     a0 <= A /\ &1 / &4 <= R
     ==> &0 <= chi * rt / sqrt(A * R) /\ chi * rt / sqrt(A * R) <= &1 + &12 / a0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a0 / &4 <= A * R` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `a0 * &1 / &4` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < A * R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = sqrt(A * R)` THEN
  SUBGOAL_THEN `&0 < q /\ q pow 2 = A * R` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `x = chi * rt / q` THEN
  SUBGOAL_THEN `&0 <= x` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `x pow 2 = (chi pow 2 * rt pow 2) / (A * R)` SUBST1_TAC THENL
   [EXPAND_TAC "x" THEN UNDISCH_TAC `q pow 2 = A * R` THEN
    SUBGOAL_THEN `~(q = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `chi pow 2 * rt pow 2 <= &3` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi pow 2 * rt pow 2) / (A * R) <= &12 / a0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&12 / a0 * a0 / &4` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `&12 / a0 * a0 / &4 = &3` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < a0` THEN CONV_TAC REAL_FIELD; ASM_REWRITE_TAC[]];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `x - &1 / &2` REAL_LE_POW_2) THEN
  UNDISCH_TAC `(chi pow 2 * rt pow 2) / (A * R) <= &12 / a0` THEN
  SUBGOAL_THEN `(chi pow 2 * rt pow 2) / (A * R) = x pow 2` SUBST1_TAC THENL
   [EXPAND_TAC "x" THEN UNDISCH_TAC `q pow 2 = A * R` THEN
    SUBGOAL_THEN `~(q = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC);;

let NS_T46L411_V_RANGE = prove
 (`!vs zt dl.
     &0 < dl /\ &0 <= zt /\ zt <= &1 /\ (vs <= &2 + dl / &8 ==> zt = &1) /\
     vs < &2 + dl / &4
     ==> &2 < vs + zt pow 2 * ((&2 + dl / &2) - vs) /\
         vs + zt pow 2 * ((&2 + dl / &2) - vs) <= &2 + dl / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `vs <= &2 + dl / &8` THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= zt pow 2 * ((&2 + dl / &2) - vs) /\
                zt pow 2 * ((&2 + dl / &2) - vs) <= &1 * ((&2 + dl / &2) - vs)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[]];
    ASM_REAL_ARITH_TAC]);;

(* The cone condition for the loop state at one point of the strip:        *)
(* t = T0 + M H and v = vs + CH^2 RT^2 (= a (1 + ts^2 + mu^2 R)).           *)
let NS_T46L411_CONE_AT = prove
 (`!vs T0 P1 P2 M H Z RT CH dl d0 me Pm Jm.
     &2 < P1 + T0 * P2 /\ vs < ns_cone_U (P1 + T0 * P2) (P2 - T0 * P1) /\
     &2 + &2 * d0 <= P1 + T0 * P2 /\
     (vs < &2 + me ==> CH = &1) /\
     &0 <= Z /\ Z <= &1 /\ (vs <= &2 + dl / &8 ==> Z = &1) /\
     (&2 + dl / &4 <= vs ==> Z = &0) /\
     &0 <= RT /\ RT pow 2 = Z pow 2 * ((&2 + dl / &2) - vs) /\
     (M = &0 <=> CH * RT = &0) /\
     (~(M = &0) ==> --d0 <= P2 * (M * H) /\ P1 + (T0 + M * H) * P2 <= &2 + Pm /\
                    abs(P2 - (T0 + M * H) * P1) <= Jm) /\
     &0 < d0 /\ &0 < dl /\ dl <= &4 * me /\
     dl <= d0 pow 2 / (Pm + Jm pow 2 / &4 + Jm * sqrt(Pm / &2 + Jm pow 2 / &16))
     ==> &2 < P1 + (T0 + M * H) * P2 /\ &2 < vs + CH pow 2 * RT pow 2 /\
         vs + CH pow 2 * RT pow 2 <
         ns_cone_U (P1 + (T0 + M * H) * P2) (P2 - (T0 + M * H) * P1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `M = &0` THENL
   [SUBGOAL_THEN `CH * RT = &0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `CH pow 2 * RT pow 2 = &0` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_MUL] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `CH = &1 /\ Z = &1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `CH * RT = &0` THEN ASM_REWRITE_TAC[REAL_MUL_LID] THEN
    DISCH_TAC THEN UNDISCH_TAC `RT pow 2 = Z pow 2 * ((&2 + dl / &2) - vs)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
    `~(M = &0) ==> p`) (concl th))) THEN
  REWRITE_TAC[ASSUME `~(M = &0)`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(CH * RT = &0)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(RT = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(CH * RT = &0)` THEN REWRITE_TAC[REAL_ENTIRE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `vs < &2 + dl / &4` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `Z = &0` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `RT pow 2 = Z pow 2 * ((&2 + dl / &2) - vs)` THEN
    ASM_REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_MUL_LZERO; REAL_POW_EQ_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CH = &1` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`vs:real`; `Z:real`; `dl:real`] NS_T46L411_V_RANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_POW_ONE; REAL_MUL_LID] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 + d0 <= P1 + (T0 + M * H) * P2` ASSUME_TAC THENL
   [UNDISCH_TAC `--d0 <= P2 * (M * H)` THEN
    UNDISCH_TAC `&2 + &2 * d0 <= P1 + T0 * P2` THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`P1 + (T0 + M * H) * P2`; `P2 - (T0 + M * H) * P1`;
                `d0:real`; `Pm:real`; `Jm:real`] NS_T46L411_U_LOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L411_HH_BOUND = prove
 (`!sg ga gb MG. &0 <= sg /\ sg <= &1 /\ abs ga <= MG /\ abs gb <= MG
                 ==> abs(sg * ga - (&1 - sg) * gb) <= MG`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sg * MG + (&1 - sg) * MG` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `abs x <= a /\ abs y <= b ==> abs(x - y) <= a + b`) THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC);;

let NS_T46L411_RT_SQ_LE3 = prove
 (`!dl v. &0 < dl /\ dl <= &1 /\ &0 < v ==> ns_t46l411_rt dl v pow 2 <= &3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`dl:real`; `v:real`] NS_T46L411_RT_PROPS) THEN
  MP_TAC(SPECL [`dl:real`; `v:real`] NS_T46L411_ZETA_PROPS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&2 + dl / &4 <= v` THENL
   [SUBGOAL_THEN `ns_t46l411_zeta dl v = &0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_MUL_LZERO] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * ((&2 + dl / &2) - v)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f9: the loop of Lemma 4.11 at every point of the strip.  From   *)
(* the data, the constants, the shape, the cutoffs sigma (sign of p2), chi  *)
(* (radial collars), zeta and the amplitude mu, the core construction gives *)
(* Ap, Bp, Th, and every loop state satisfies the admissible cone.          *)
(* ========================================================================= *)

(* Does a term contain a constant of the given name?                          *)
let ns_t46l411_has_const s tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm;;

let NS_T46L411_LOOP = prove
 (`!Xm Xp e0 (a:real^2->real^1) (bs:real^2->real^1) (p1:real^2->real^1)
    (p2:real^2->real^1).
     &0 < Xm /\ Xm < Xp /\ &0 < e0 /\
     (?V. open V /\ ns_bp_cstrip Xm Xp SUBSET V /\
          smooth_map_on V a /\ smooth_map_on V bs /\ smooth_map_on V p1 /\
          smooth_map_on V p2) /\
     (!X eta. Xm <= X /\ X <= Xp /\ abs eta <= &1
              ==> ns_relaxed_cone (ns_pv a X eta) (ns_pv bs X eta) (ns_pv p1 X eta)
                                  (ns_pv p2 X eta)) /\
     (!X eta. ((Xm <= X /\ X <= Xm + e0) \/ (Xp - e0 <= X /\ X <= Xp)) /\ abs eta <= &1
              ==> &2 < ns_pv a X eta + ns_pv bs X eta pow 2 / ns_pv a X eta)
     ==> ?V (Ap:real^3->real^1) (Bp:real^3->real^1) (Th:real^3->real)
            (vv:real^2->real) (tt:real^2->real->real).
           open V /\ ns_bp_cstrip Xm Xp SUBSET V /\
           smooth_map_on V p1 /\ smooth_map_on V p2 /\
           smooth_map_on (:real^3) Ap /\ smooth_map_on (:real^3) Bp /\
           smooth_map_on (:real^2) (\x. lift(vv x)) /\
           smooth_map_on (:real^3) (\w. lift(tt (ns_t46l411_pr w) (w$3))) /\
           (!w. Ap(w + basis 3) = Ap w /\ Bp(w + basis 3) = Bp w) /\
           (!w:real^3. w$1 <= Xm + e0 / &3 \/ Xp - e0 / &3 <= w$1
                       ==> Ap w = vec 0 /\ Bp w = vec 0) /\
           (!w u. ?ph. Th(ns_t46l411_put w ph) = u) /\
           (!x u k. integer k ==> tt x (u + k) = tt x u) /\
           (!w. ns_t46l411_pr w IN ns_bp_cstrip Xm Xp
                ==> drop(a(ns_t46l411_pr w)) - &2 * drop(partial_derivative 3 Ap w) =
                    vv(ns_t46l411_pr w) / (&1 + tt (ns_t46l411_pr w) (Th w) pow 2) /\
                    drop(bs(ns_t46l411_pr w)) + &2 * drop(partial_derivative 3 Bp w) =
                    --(vv(ns_t46l411_pr w) * tt (ns_t46l411_pr w) (Th w) /
                       (&1 + tt (ns_t46l411_pr w) (Th w) pow 2))) /\
           (!x u. x IN ns_bp_cstrip Xm Xp
                  ==> &2 < drop(p1 x) + tt x u * drop(p2 x) /\ &2 < vv x /\
                      vv x < ns_cone_U (drop(p1 x) + tt x u * drop(p2 x))
                                       (drop(p2 x) - tt x u * drop(p1 x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC)
      (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "col")))))) THEN
  SUBGOAL_THEN `!w. w IN ns_bp_cstrip Xm Xp ==> &0 < drop((a:real^2->real^1) w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN ONCE_REWRITE_TAC[GSYM NS_T46L411_VECTOR2_ETA] THEN
    REWRITE_TAC[NS_T46L411_IN_CSTRIP; GSYM ns_pv] THEN DISCH_TAC THEN
    USE_THEN "rel" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `Xm <= (w:real^2)$1 /\ w$1 <= Xp /\ abs(w$2) <= &1`))) THEN
    SIMP_TAC[ns_relaxed_cone];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Xm:real`; `Xp:real`; `V:real^2->bool`; `a:real^2->real^1`;
                 `bs:real^2->real^1`; `p2:real^2->real^1`] NS_T46L411_EXTENSIONS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `aE:real^2->real` (X_CHOOSE_THEN `tsE:real^2->real`
    (X_CHOOSE_THEN `p2E:real^2->real` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`Xm:real`; `Xp:real`; `e0:real`; `V:real^2->bool`; `a:real^2->real^1`;
                 `bs:real^2->real^1`; `p1:real^2->real^1`; `p2:real^2->real^1`]
    NS_T46L411_CONSTANTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:real` (X_CHOOSE_THEN `d0:real` (X_CHOOSE_THEN `B1:real`
    (X_CHOOSE_THEN `B2:real` (X_CHOOSE_THEN `Bt:real` (X_CHOOSE_THEN `me:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cst")))))))))) THEN
  (* the constants *)
  ABBREV_TAC `mumax = &1 + &12 / a0` THEN
  ABBREV_TAC `Bq = abs B2 + &1` THEN
  ABBREV_TAC `mt = min (&1 / &2) (d0 / (Bq * mumax + &1))` THEN
  SUBGOAL_THEN `&0 < mumax /\ &0 < Bq /\ &0 < mt /\ mt <= &1 / &2 /\
                Bq * mumax * mt <= d0` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < mumax /\ &0 < Bq` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["mumax"; "Bq"] THEN
      MP_TAC(SPEC `B2:real` REAL_ABS_POS) THEN
      SUBGOAL_THEN `&0 < &12 / a0` MP_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < Bq * mumax + &1` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> &0 < x + &1`) THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `&0 < mumax`; ASSUME `&0 < Bq`] THEN
    EXPAND_TAC "mt" THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(Bq * mumax) * (d0 / (Bq * mumax + &1))` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REAL_ARITH_TAC;
        SUBGOAL_THEN `(Bq * mumax) * (d0 / (Bq * mumax + &1)) =
                      d0 - d0 / (Bq * mumax + &1)` SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < Bq * mumax + &1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> d - x <= d`) THEN
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(SPEC `mt:real` NS_T46L411_SHAPE_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real->real` (X_CHOOSE_THEN `G1:real->real`
    (X_CHOOSE_THEN `G2:real->real` (X_CHOOSE_THEN `G3:real->real`
      (X_CHOOSE_THEN `c3:real` (X_CHOOSE_THEN `MG:real` (LABEL_TAC "shape"))))))) THEN
  USE_THEN "shape" (STRIP_ASSUME_TAC o REWRITE_RULE[ns_t46l411_shape]) THEN
  ABBREV_TAC `MGq = abs MG + &1` THEN
  ABBREV_TAC `eps = d0 / (&2 * MGq * mumax + &1)` THEN
  SUBGOAL_THEN `&0 < MGq /\ &0 < eps /\ &2 * eps * mumax * MGq <= d0 /\
                !u. abs((g:real->real) u) <= MGq` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < MGq /\ &0 < &2 * MGq * mumax + &1` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "MGq" THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < x + &1`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `eps * (&2 * MGq * mumax + &1) = d0` ASSUME_TAC THENL
     [EXPAND_TAC "eps" THEN UNDISCH_TAC `&0 < &2 * MGq * mumax + &1` THEN
      CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < eps` ASSUME_TAC THENL
     [EXPAND_TAC "eps" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `eps * (&2 * MGq * mumax + &1) = d0` THEN
      UNDISCH_TAC `&0 < eps` THEN REAL_ARITH_TAC;
      GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `MG:real` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "MGq" THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Tm = abs Bt + mumax * MGq` THEN
  ABBREV_TAC `Pm = abs B1 + Tm * Bq` THEN
  ABBREV_TAC `Jm = Bq + Tm * abs B1` THEN
  ABBREV_TAC `Den = Pm + Jm pow 2 / &4 + Jm * sqrt(Pm / &2 + Jm pow 2 / &16)` THEN
  ABBREV_TAC `dl = min (min (d0 pow 2 / Den) (&4 * me)) (&1)` THEN
  SUBGOAL_THEN `&0 < dl /\ dl <= d0 pow 2 / Den /\ dl <= &4 * me /\ dl <= &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < Den` ASSUME_TAC THENL
     [EXPAND_TAC "Den" THEN
      SUBGOAL_THEN `&0 <= Pm /\ &0 < Jm /\ &0 <= Tm` STRIP_ASSUME_TAC THENL
       [MAP_EVERY EXPAND_TAC ["Pm"; "Jm"; "Tm"] THEN
        SUBGOAL_THEN `&0 <= mumax * MGq` ASSUME_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `&0 <= (abs Bt + mumax * MGq) * Bq /\
                      &0 <= (abs Bt + mumax * MGq) * abs B1` MP_TAC THENL
         [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= Jm * sqrt(Pm / &2 + Jm pow 2 / &16)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC SQRT_POS_LE THEN
        MP_TAC(SPEC `Jm:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < Jm pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    EXPAND_TAC "dl" THEN REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the cutoffs and the amplitude *)
  ABBREV_TAC `sg = \x:real^2. smooth_step((p2E x + eps) / (&2 * eps))` THEN
  ABBREV_TAC `chi = \x:real^2. ns_t46l411_cut1 (Xm + e0) (Xp - e0) (&2 * e0 / &3) (x$1)` THEN
  ABBREV_TAC `vsf = \x:real^2. aE x * (&1 + tsE x pow 2)` THEN
  ABBREV_TAC `muf = \x:real^2. chi x * ns_t46l411_rt dl (vsf x) /
                               sqrt(aE x * ns_t46l411_rr sg c3 x)` THEN
  SUBGOAL_THEN `smooth_map_on (:real^2) (\x. lift((sg:real^2->real) x))` ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN NS_T46L411_SL_TAC2; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 <= (sg:real^2->real) x /\ sg x <= &1 /\
        (eps <= p2E x ==> sg x = &1) /\ (p2E x <= --eps ==> sg x = &0)`
  (LABEL_TAC "sgp") THENL
   [GEN_TAC THEN EXPAND_TAC "sg" THEN REWRITE_TAC[SMOOTH_STEP_BOUNDS] THEN
    SUBGOAL_THEN `&0 < &2 * eps` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC SMOOTH_STEP_1 THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SMOOTH_STEP_0 THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^2) (\x. lift((chi:real^2->real) x))` ASSUME_TAC THENL
   [EXPAND_TAC "chi" THEN MATCH_MP_TAC NS_T46L411_CUT1_SMOOTH THEN
    SIMP_TAC[OPEN_UNIV; NS_T46L411_SL_COORD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 <= (chi:real^2->real) x /\ chi x <= &1 /\
        (~(chi x = &0) ==> Xm + e0 / &3 < x$1 /\ x$1 < Xp - e0 / &3) /\
        (Xm + &2 * e0 / &3 <= x$1 /\ x$1 <= Xp - &2 * e0 / &3 ==> chi x = &1)`
  (LABEL_TAC "chip") THENL
   [GEN_TAC THEN EXPAND_TAC "chi" THEN
    MP_TAC(SPECL [`Xm + e0`; `Xp - e0`; `&2 * e0 / &3`; `(x:real^2)$1`]
      NS_T46L411_CUT1_PROPS) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `(Xm + e0) - &2 * e0 / &3 = Xm + e0 / &3`;
                REAL_ARITH `(Xp - e0) + &2 * e0 / &3 = Xp - e0 / &3`;
                REAL_ARITH `(Xm + e0) - (&2 * e0 / &3) / &2 = Xm + &2 * e0 / &3`;
                REAL_ARITH `(Xp - e0) + (&2 * e0 / &3) / &2 = Xp - &2 * e0 / &3`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &1 / &4 <= ns_t46l411_rr sg c3 x` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_T46L411_RR_BOUND THEN
    USE_THEN "sgp" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 < sqrt(aE x * ns_t46l411_rr sg c3 x)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SQRT_POS_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^2` o
      check (fun th -> can (term_match [] `!x. &1 / &4 <= ns_t46l411_rr s c x`)
             (concl th))) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^2) (\x. lift((vsf:real^2->real) x)) /\
                smooth_map_on (:real^2) (\x. lift((muf:real^2->real) x))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `smooth_map_on (:real^2) (\x. lift((vsf:real^2->real) x))` ASSUME_TAC
    THENL [EXPAND_TAC "vsf" THEN NS_T46L411_SL_TAC2; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "muf" THEN
    MATCH_MP_TAC NS_T46L411_SL_MUL THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC NS_T46L411_SL_DIV THEN
    ASM_SIMP_TAC[OPEN_UNIV; REAL_LT_IMP_NZ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L411_SL_RT THEN ASM_REWRITE_TAC[OPEN_UNIV];
      MATCH_MP_TAC NS_T46L411_SL_SQRT THEN ASM_SIMP_TAC[OPEN_UNIV] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ns_t46l411_rr] THEN NS_T46L411_SL_TAC2;
        GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_SIMP_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real^2` o
          check (fun th -> can (term_match [] `!x. &1 / &4 <= ns_t46l411_rr s c x`)
                 (concl th))) THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  (* the core construction *)
  MP_TAC(ISPECL [`aE:real^2->real`; `tsE:real^2->real`; `muf:real^2->real`;
                 `sg:real^2->real`; `g:real->real`; `G1:real->real`; `G2:real->real`;
                 `G3:real->real`; `c3:real`; `mt:real`; `MG:real`] NS_T46L411_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "sgp" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ap:real^3->real^1` (X_CHOOSE_THEN `Bp:real^3->real^1`
    (X_CHOOSE_THEN `Th:real^3->real` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\w. lift((tsE:real^2->real)(ns_t46l411_pr w))) /\
                smooth_map_on (:real^3) (\w. lift((muf:real^2->real)(ns_t46l411_pr w))) /\
                smooth_map_on (:real^3) (\w. lift((sg:real^2->real)(ns_t46l411_pr w))) /\
                smooth_map_on (:real^3) (\w:real^3. lift((g:real->real)(w$3))) /\
                smooth_map_on (:real^3) (\w:real^3. lift((g:real->real)(w$3 + &1 / &2)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC NS_T46L411_PR_SMOOTH THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    MATCH_MP_TAC NS_T46L411_SL_COMP1 THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN
    NS_T46L411_SL_TAC2;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`V:real^2->bool`; `Ap:real^3->real^1`; `Bp:real^3->real^1`; `Th:real^3->real`;
    `\x:real^2. aE x * ns_t46l411_dd tsE muf sg c3 x`;
    `\x:real^2 u:real. ns_t46l411_tt tsE muf sg g x u`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* smoothness of vv *)
    REWRITE_TAC[ns_t46l411_dd; ns_t46l411_rr] THEN NS_T46L411_SL_TAC2;
    (* smoothness of tt *)
    REWRITE_TAC[ns_t46l411_tt; ns_t46l411_hh] THEN NS_T46L411_SL_TAC2;
    (* the radial collars are unchanged *)
    X_GEN_TAC `w:real^3` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXPAND_TAC "muf" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(chi:real^2->real)(ns_t46l411_pr w) = &0`
      (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN
    USE_THEN "chip" (MP_TAC o SPEC `ns_t46l411_pr w`) THEN
    REWRITE_TAC[ns_t46l411_pr; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    (* the phase variable u has period one in tt *)
    MAP_EVERY X_GEN_TAC [`x:real^2`; `u:real`; `k:real`] THEN DISCH_TAC THEN
    REWRITE_TAC[ns_t46l411_tt] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPEC `\u. ns_t46l411_hh sg g (x:real^2) u` NS_T46L411_PERIODIC_INT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC NS_T46L411_HH_PER THEN
      MAP_EVERY EXISTS_TAC [`G1:real->real`; `G2:real->real`; `G3:real->real`;
                            `c3:real`; `mt:real`; `MG:real`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* the shear formulas on the strip *)
    X_GEN_TAC `w:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:real^3` o
      check (fun th -> ns_t46l411_has_const "ns_t46l411_dd" (concl th) &&
                       is_forall (concl th) &&
                       ns_t46l411_has_const "partial_derivative" (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ns_t46l411_pr w` o
      check (fun th -> can (find_term ((=) `p2E:real^2->real`)) (concl th) &&
                       is_forall (concl th) && is_imp(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(drop((a:real^2->real^1)(ns_t46l411_pr w)) = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  (* the admissible cone at every loop state *)
  MAP_EVERY X_GEN_TAC [`x:real^2`; `u:real`] THEN DISCH_TAC THEN
  USE_THEN "cst" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(x:real^2) IN ns_bp_cstrip Xm Xp`))) THEN STRIP_TAC THEN
  SUBGOAL_THEN `aE (x:real^2) = drop((a:real^2->real^1) x) /\
                tsE x = --(drop((bs:real^2->real^1) x)) / drop(a x) /\
                p2E x = drop((p2:real^2->real^1) x)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `p2E:real^2->real`)) (concl th) && is_forall (concl th) &&
      is_imp(snd(dest_forall(concl th))))) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_relaxed_cone (drop((a:real^2->real^1) x)) (drop((bs:real^2->real^1) x))
                  (drop((p1:real^2->real^1) x)) (drop((p2:real^2->real^1) x))`
  MP_TAC THENL
   [USE_THEN "rel" (MP_TAC o SPECL [`(x:real^2)$1`; `(x:real^2)$2`]) THEN
    REWRITE_TAC[ns_pv; NS_T46L411_VECTOR2_ETA] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(x:real^2) IN ns_bp_cstrip Xm Xp` THEN
    REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[ns_relaxed_cone] THEN STRIP_TAC THEN
  ABBREV_TAC `vx = aE (x:real^2) * (&1 + tsE x pow 2)` THEN
  SUBGOAL_THEN `&0 < vx` ASSUME_TAC THENL
   [EXPAND_TAC "vx" THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> &0 < &1 + y`) THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop((a:real^2->real^1) x) + drop((bs:real^2->real^1) x) pow 2 /
                drop(a x) = vx` ASSUME_TAC THENL
   [EXPAND_TAC "vx" THEN
    REWRITE_TAC[ASSUME `(aE:real^2->real) x = drop((a:real^2->real^1) x)`;
                ASSUME `(tsE:real^2->real) x =
                        --(drop((bs:real^2->real^1) x)) / drop((a:real^2->real^1) x)`] THEN
    UNDISCH_TAC `&0 < drop((a:real^2->real^1) x)` THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `(vsf:real^2->real) x = vx` ASSUME_TAC THENL
   [EXPAND_TAC "vsf" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &4 <= ns_t46l411_rr sg c3 (x:real^2)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `x:real^2` o
      check (fun th -> can (term_match [] `!x. &1 / &4 <= ns_t46l411_rr s c x`)
             (concl th))) THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (aE:real^2->real) (x:real^2) * ns_t46l411_rr sg c3 x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt((aE:real^2->real) (x:real^2) * ns_t46l411_rr sg c3 x) /\
                sqrt(aE x * ns_t46l411_rr sg c3 x) pow 2 = aE x * ns_t46l411_rr sg c3 x`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE;
             ASSUME `&0 < (aE:real^2->real) (x:real^2) * ns_t46l411_rr sg c3 x`]; ALL_TAC] THEN
  ABBREV_TAC `q = sqrt((aE:real^2->real) (x:real^2) * ns_t46l411_rr sg c3 x)` THEN
  SUBGOAL_THEN `(muf:real^2->real) x = chi x * ns_t46l411_rt dl vx / q` ASSUME_TAC THENL
   [EXPAND_TAC "muf" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(aE:real^2->real) x * ns_t46l411_dd tsE muf sg c3 x =
                vx + chi x pow 2 * ns_t46l411_rt dl vx pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[ns_t46l411_dd] THEN
    UNDISCH_TAC `(muf:real^2->real) x = chi x * ns_t46l411_rt dl vx / q` THEN
    UNDISCH_TAC `(aE:real^2->real) x * (&1 + tsE x pow 2) = vx` THEN
    UNDISCH_TAC `q pow 2 = (aE:real^2->real) x * ns_t46l411_rr sg c3 x` THEN
    SUBGOAL_THEN `~(q = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[ns_t46l411_tt] THEN
  MP_TAC(MATCH_MP (SPECL [`dl:real`; `vx:real`] NS_T46L411_ZETA_PROPS)
    (ASSUME `&0 < dl`)) THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP (SPECL [`dl:real`; `vx:real`] NS_T46L411_RT_PROPS)
    (ASSUME `&0 < dl`)) THEN STRIP_TAC THEN
  USE_THEN "chip" (STRIP_ASSUME_TAC o SPEC `x:real^2`) THEN
  USE_THEN "sgp" (STRIP_ASSUME_TAC o SPEC `x:real^2`) THEN
  SUBGOAL_THEN `&0 <= (muf:real^2->real) x /\ muf x <= mumax` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(chi:real^2->real) x`; `ns_t46l411_rt dl vx`;
                   `(aE:real^2->real) x`; `ns_t46l411_rr sg c3 (x:real^2)`; `a0:real`]
      NS_T46L411_MU_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             MATCH_MP_TAC NS_T46L411_RT_SQ_LE3 THEN ASM_REWRITE_TAC[];
             ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`vx:real`; `(tsE:real^2->real) x`; `drop((p1:real^2->real^1) x)`;
                `drop((p2:real^2->real^1) x)`; `(muf:real^2->real) x`;
                `ns_t46l411_hh sg g (x:real^2) u`;
                `ns_t46l411_zeta dl vx`; `ns_t46l411_rt dl vx`; `(chi:real^2->real) x`;
                `dl:real`; `d0:real`; `me:real`; `Pm:real`; `Jm:real`]
    NS_T46L411_CONE_AT) THEN
  ANTS_TAC THENL
   [ALL_TAC; REWRITE_TAC[]] THEN
  SUBGOAL_THEN `abs(ns_t46l411_hh sg g (x:real^2) u) <= MGq` ASSUME_TAC THENL
   [REWRITE_TAC[ns_t46l411_hh] THEN MATCH_MP_TAC NS_T46L411_HH_BOUND THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(drop((p2:real^2->real^1) x)) <= Bq /\
                abs(drop((p1:real^2->real^1) x)) <= abs B1 /\
                abs((tsE:real^2->real) x) <= abs Bt` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `(tsE:real^2->real) x =
                        --(drop((bs:real^2->real^1) x)) / drop((a:real^2->real^1) x)`] THEN
    UNDISCH_TAC `abs(drop((p2:real^2->real^1) x)) <= B2` THEN
    UNDISCH_TAC `abs(drop((p1:real^2->real^1) x)) <= B1` THEN
    UNDISCH_TAC `abs(--(drop((bs:real^2->real^1) x)) / drop((a:real^2->real^1) x)) <= Bt` THEN
    EXPAND_TAC "Bq" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `(tsE:real^2->real) x =
                      --(drop((bs:real^2->real^1) x)) / drop((a:real^2->real^1) x)`] THEN
  REWRITE_TAC[GSYM(ASSUME `(tsE:real^2->real) x =
                      --(drop((bs:real^2->real^1) x)) / drop((a:real^2->real^1) x)`)] THEN
  REPEAT CONJ_TAC THENL
   [(* Pc(ts) > 2 *)
    UNDISCH_TAC `&2 < drop((p1:real^2->real^1) x) +
                      --drop((bs:real^2->real^1) x) / drop((a:real^2->real^1) x) *
                      drop((p2:real^2->real^1) x)` THEN
    REWRITE_TAC[GSYM(ASSUME `(tsE:real^2->real) x =
                      --(drop((bs:real^2->real^1) x)) / drop((a:real^2->real^1) x)`)];
    (* the relaxed bound *)
    FIRST_ASSUM(MP_TAC o check (fun th -> ns_t46l411_has_const "ns_cone_U" (concl th) &&
                                         not(is_forall(concl th)))) THEN
    REWRITE_TAC[ASSUME `drop((a:real^2->real^1) x) + drop((bs:real^2->real^1) x) pow 2 /
                        drop(a x) = vx`] THEN
    REWRITE_TAC[GSYM(ASSUME `(tsE:real^2->real) x =
                      --(drop((bs:real^2->real^1) x)) / drop((a:real^2->real^1) x)`)];
    (* Pc(ts) >= 2 + 2 d0 *)
    UNDISCH_TAC `&2 + &2 * d0 <= drop((p1:real^2->real^1) x) +
                 (--drop((bs:real^2->real^1) x) / drop((a:real^2->real^1) x)) *
                 drop((p2:real^2->real^1) x)` THEN
    REWRITE_TAC[GSYM(ASSUME `(tsE:real^2->real) x =
                      --(drop((bs:real^2->real^1) x)) / drop((a:real^2->real^1) x)`)];
    (* chi = 1 off the collars *)
    DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_imp(concl th) && rand(concl th) = `(chi:real^2->real) x = &1`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `me:real`)) (concl th))) THEN
    REWRITE_TAC[ASSUME `drop((a:real^2->real^1) x) + drop((bs:real^2->real^1) x) pow 2 /
                        drop(a x) = vx`] THEN
    UNDISCH_TAC `vx < &2 + me` THEN UNDISCH_TAC `&0 < e0` THEN REAL_ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    (* mu = 0 iff chi rt = 0 *)
    REWRITE_TAC[ASSUME `(muf:real^2->real) x = chi x * ns_t46l411_rt dl vx / q`] THEN
    REWRITE_TAC[REAL_ENTIRE; REAL_DIV_EQ_0] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    (* the tilted state *)
    DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`drop((p2:real^2->real^1) x)`; `(muf:real^2->real) x`;
                    `(sg:real^2->real) x`; `(g:real->real) u`; `(g:real->real)(u + &1 / &2)`;
                    `d0:real`; `Bq:real`; `mumax:real`; `mt:real`; `MGq:real`; `eps:real`]
        NS_T46L411_TILT) THEN
      REWRITE_TAC[ns_t46l411_hh] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM MATCH_ACCEPT_TAC;
             REWRITE_TAC[GSYM(ASSUME `(p2E:real^2->real) x = drop((p2:real^2->real^1) x)`)]
             THEN FIRST_ASSUM ACCEPT_TAC;
             UNDISCH_TAC `&0 < mt` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`(tsE:real^2->real) x + muf x * ns_t46l411_hh sg g (x:real^2) u`;
                  `drop((p1:real^2->real^1) x)`; `drop((p2:real^2->real^1) x)`;
                  `Tm:real`; `abs B1`; `Bq:real`] NS_T46L411_PJ_BOUNDS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      EXPAND_TAC "Tm" THEN
      MATCH_MP_TAC(REAL_ARITH `abs t0 <= a /\ abs y <= b ==> abs(t0 + y) <= a + b`) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      UNDISCH_TAC `&0 <= (muf:real^2->real) x` THEN
      UNDISCH_TAC `(muf:real^2->real) x <= mumax` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ASSUME `abs B1 + Tm * Bq = Pm`; ASSUME `Bq + Tm * abs B1 = Jm`] THEN
    REAL_ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ASSUME `Pm + Jm pow 2 / &4 + Jm * sqrt(Pm / &2 + Jm pow 2 / &16) = Den`] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* Fragment f10: Lemma 4.11.  The loop of NS_T46L411_LOOP, a uniform        *)
(* positive lower bound mu for the four cone gaps by compactness of the     *)
(* strip times one period, and reduction of an arbitrary phase to it.      *)
(* ========================================================================= *)

let NS_T46L411_PR_SMOOTH_MAP = prove
 (`smooth_map_on (:real^3) ns_t46l411_pr`,
  MP_TAC(ISPECL [`(:real^3)`; `ns_t46l411_pr`] SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_t46l411_pr; VECTOR_2] THEN
  SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; OPEN_UNIV]);;

let NS_T46L411_PR_PREIMAGE = prove
 (`!V f:real^2->real^1.
     open V /\ smooth_map_on V f
     ==> open {w | ns_t46l411_pr w IN V} /\
         smooth_map_on {w | ns_t46l411_pr w IN V} (\w. f(ns_t46l411_pr w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w | ns_t46l411_pr w IN (V:real^2->bool)}` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_T46L411_PR_SMOOTH_MAP];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(\w. (f:real^2->real^1)(ns_t46l411_pr w)) = f o ns_t46l411_pr`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SET_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    REWRITE_TAC[SUBSET_UNIV; NS_T46L411_PR_SMOOTH_MAP]]);;

let NS_T46L411_VECTOR3_SHIFT = prove
 (`!X eta phi. vector[X; eta; phi + &1]:real^3 = vector[X; eta; phi] + basis 3`,
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

let NS_T46L411_PR_VECTOR3 = prove
 (`!X eta phi. ns_t46l411_pr (vector[X; eta; phi]) = vector[X; eta]`,
  REWRITE_TAC[ns_t46l411_pr; VECTOR_3]);;

let NS_LEMMA_4_11 = prove
 (`!Xm Xp e0 (a:real^2->real^1) (bs:real^2->real^1) (p1:real^2->real^1) (p2:real^2->real^1).
     &0 < Xm /\ Xm < Xp /\ &0 < e0 /\
     (?V. open V /\ ns_bp_cstrip Xm Xp SUBSET V /\
          smooth_map_on V a /\ smooth_map_on V bs /\ smooth_map_on V p1 /\ smooth_map_on V p2) /\
     (!X eta. Xm <= X /\ X <= Xp /\ abs eta <= &1
              ==> ns_relaxed_cone (ns_pv a X eta) (ns_pv bs X eta) (ns_pv p1 X eta) (ns_pv p2 X eta)) /\
     (!X eta. ((Xm <= X /\ X <= Xm + e0) \/ (Xp - e0 <= X /\ X <= Xp)) /\ abs eta <= &1
              ==> &2 < ns_pv a X eta + ns_pv bs X eta pow 2 / ns_pv a X eta)
     ==> ?del mu (Ap:real^3->real^1) (Bp:real^3->real^1).
           &0 < del /\ &0 < mu /\
           smooth_map_on (:real^3) Ap /\ smooth_map_on (:real^3) Bp /\
           (!X eta phi. Ap(vector[X; eta; phi + &1]) = Ap(vector[X; eta; phi]) /\
                        Bp(vector[X; eta; phi + &1]) = Bp(vector[X; eta; phi])) /\
           (!w:real^3. w$1 <= Xm + del \/ Xp - del <= w$1 ==> Ap w = vec 0 /\ Bp w = vec 0) /\
           (!X eta phi i.
              Xm <= X /\ X <= Xp /\ abs eta <= &1 /\ 1 <= i /\ i <= 4
              ==> mu <= (ns_bp_Psi
                           (ns_pv a X eta - &2 * drop(partial_derivative 3 Ap (vector[X; eta; phi])))
                           (ns_pv bs X eta + &2 * drop(partial_derivative 3 Bp (vector[X; eta; phi])))
                           (ns_pv p1 X eta) (ns_pv p2 X eta))$i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46L411_LOOP) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:real^2->bool` (X_CHOOSE_THEN `Ap:real^3->real^1`
    (X_CHOOSE_THEN `Bp:real^3->real^1` (X_CHOOSE_THEN `Th:real^3->real`
      (X_CHOOSE_THEN `vv:real^2->real` (X_CHOOSE_THEN `tt:real^2->real->real`
        STRIP_ASSUME_TAC)))))) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> can (term_match []
    `&0 < Xm /\ q`) (concl th))) THEN
  ABBREV_TAC `K = {w:real^3 | Xm <= w$1 /\ w$1 <= Xp /\ abs(w$2) <= &1 /\
                              &0 <= w$3 /\ w$3 <= &1}` THEN
  SUBGOAL_THEN `compact (K:real^3->bool) /\
                !w. w IN K ==> ns_t46l411_pr w IN ns_bp_cstrip Xm Xp`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[NS_T46L411_BOX3_COMPACT] THEN
    REWRITE_TAC[IN_ELIM_THM; ns_t46l411_pr; NS_T46L411_IN_CSTRIP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* smoothness on the open set W where the data are smooth *)
  ABBREV_TAC `W = {w:real^3 | ns_t46l411_pr w IN V}` THEN
  SUBGOAL_THEN `open (W:real^3->bool) /\ K SUBSET W /\
                smooth_map_on W (\w. lift(drop((p1:real^2->real^1)(ns_t46l411_pr w)))) /\
                smooth_map_on W (\w. lift(drop((p2:real^2->real^1)(ns_t46l411_pr w)))) /\
                smooth_map_on W (\w. lift((vv:real^2->real)(ns_t46l411_pr w))) /\
                smooth_map_on W (\w. lift((tt:real^2->real->real) (ns_t46l411_pr w) (w$3)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[LIFT_DROP] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `p1:real^2->real^1`] NS_T46L411_PR_PREIMAGE) THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `p2:real^2->real^1`] NS_T46L411_PR_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC NS_T46L411_PR_SMOOTH THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:real^3->real. smooth_map_on W (\w. lift(f w)) /\ (!w. w IN K ==> &0 < f w)
                     ==> ?c. &0 < c /\ !w. w IN K ==> c <= f w`
  (LABEL_TAC "kpos") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L411_COMPACT_POS THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L411_SMOOTH_CONT_SUBSET THEN
    EXISTS_TAC `W:real^3->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* positivity of the four gaps on K *)
  SUBGOAL_THEN
   `!w. w IN K
        ==> &0 < (vv:real^2->real)(ns_t46l411_pr w) /
                 (&1 + (tt:real^2->real->real) (ns_t46l411_pr w) (w$3) pow 2) /\
            &0 < vv(ns_t46l411_pr w) - &2 /\
            &0 < (drop((p1:real^2->real^1)(ns_t46l411_pr w)) +
                  tt (ns_t46l411_pr w) (w$3) * drop((p2:real^2->real^1)(ns_t46l411_pr w))) -
                 vv(ns_t46l411_pr w) /\
            &0 < &2 * ((drop(p1(ns_t46l411_pr w)) +
                        tt (ns_t46l411_pr w) (w$3) * drop(p2(ns_t46l411_pr w))) -
                       vv(ns_t46l411_pr w)) pow 2 -
                 (vv(ns_t46l411_pr w) - &2) *
                 (drop(p2(ns_t46l411_pr w)) -
                  tt (ns_t46l411_pr w) (w$3) * drop(p1(ns_t46l411_pr w))) pow 2`
  (LABEL_TAC "gpos") THENL
   [X_GEN_TAC `w:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`ns_t46l411_pr w`; `(w:real^3)$3`] o
      check (fun th -> ns_t46l411_has_const "ns_cone_U" (concl th) &&
                       is_forall (concl th))) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`(vv:real^2->real)(ns_t46l411_pr w)`;
                  `drop((p1:real^2->real^1)(ns_t46l411_pr w)) +
                   (tt:real^2->real->real) (ns_t46l411_pr w) (w$3) *
                   drop((p2:real^2->real^1)(ns_t46l411_pr w))`;
                  `drop((p2:real^2->real^1)(ns_t46l411_pr w)) -
                   (tt:real^2->real->real) (ns_t46l411_pr w) (w$3) *
                   drop((p1:real^2->real^1)(ns_t46l411_pr w))`] NS_CONE_EQUIV_CORE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> &0 < &1 + y`) THEN REWRITE_TAC[REAL_LE_POW_2];
      ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the four lower bounds *)
  USE_THEN "kpos" (MP_TAC o SPEC
    `\w. (vv:real^2->real)(ns_t46l411_pr w) /
         (&1 + (tt:real^2->real->real) (ns_t46l411_pr w) (w$3) pow 2)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L411_SL_DIV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [NS_T46L411_SL_TAC2;
        GEN_TAC THEN DISCH_TAC THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> ~(&1 + y = &0)`) THEN
        REWRITE_TAC[REAL_LE_POW_2]];
      USE_THEN "gpos" (fun th -> SIMP_TAC[th])];
    DISCH_THEN(X_CHOOSE_THEN `c1:real` (STRIP_ASSUME_TAC o BETA_RULE))] THEN
  USE_THEN "kpos" (MP_TAC o SPEC `\w. (vv:real^2->real)(ns_t46l411_pr w) - &2`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THENL
     [NS_T46L411_SL_TAC2; USE_THEN "gpos" (fun th -> SIMP_TAC[th])];
    DISCH_THEN(X_CHOOSE_THEN `c2:real` (STRIP_ASSUME_TAC o BETA_RULE))] THEN
  USE_THEN "kpos" (MP_TAC o SPEC
    `\w. (drop((p1:real^2->real^1)(ns_t46l411_pr w)) +
          (tt:real^2->real->real) (ns_t46l411_pr w) (w$3) *
          drop((p2:real^2->real^1)(ns_t46l411_pr w))) - (vv:real^2->real)(ns_t46l411_pr w)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THENL
     [NS_T46L411_SL_TAC2; USE_THEN "gpos" (fun th -> SIMP_TAC[th])];
    DISCH_THEN(X_CHOOSE_THEN `c3:real` (STRIP_ASSUME_TAC o BETA_RULE))] THEN
  USE_THEN "kpos" (MP_TAC o SPEC
    `\w. &2 * ((drop((p1:real^2->real^1)(ns_t46l411_pr w)) +
                (tt:real^2->real->real) (ns_t46l411_pr w) (w$3) *
                drop((p2:real^2->real^1)(ns_t46l411_pr w))) -
               (vv:real^2->real)(ns_t46l411_pr w)) pow 2 -
         (vv(ns_t46l411_pr w) - &2) *
         (drop(p2(ns_t46l411_pr w)) - tt (ns_t46l411_pr w) (w$3) *
          drop(p1(ns_t46l411_pr w))) pow 2`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THENL
     [NS_T46L411_SL_TAC2; USE_THEN "gpos" (fun th -> SIMP_TAC[th])];
    DISCH_THEN(X_CHOOSE_THEN `c4:real` (STRIP_ASSUME_TAC o BETA_RULE))] THEN
  MAP_EVERY EXISTS_TAC [`e0 / &3`; `min (min c1 c2) (min c3 c4)`;
                        `Ap:real^3->real^1`; `Bp:real^3->real^1`] THEN
  ASM_REWRITE_TAC[NS_T46L411_VECTOR3_SHIFT; REAL_LT_MIN] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* the gaps at an arbitrary phase *)
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`; `phi:real`; `i:num`] THEN STRIP_TAC THEN
  ABBREV_TAC `w = vector[X; eta; phi]:real^3` THEN
  SUBGOAL_THEN `ns_t46l411_pr w = vector[X; eta]` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[NS_T46L411_PR_VECTOR3]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_t46l411_pr w IN ns_bp_cstrip Xm Xp` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NS_T46L411_IN_CSTRIP]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:real^3` o
    check (fun th -> ns_t46l411_has_const "partial_derivative" (concl th) &&
                     is_forall (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pv] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `x = vector[X; eta]:real^2` THEN
  ABBREV_TAC `u0 = (Th:real^3->real) w - floor(Th w)` THEN
  SUBGOAL_THEN `(tt:real^2->real->real) x ((Th:real^3->real) w) = tt x u0` SUBST1_TAC THENL
   [SUBGOAL_THEN `(Th:real^3->real) w = u0 + floor(Th w)` SUBST1_TAC THENL
     [EXPAND_TAC "u0" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[FLOOR]; ALL_TAC] THEN
  SUBGOAL_THEN `vector[X; eta; u0]:real^3 IN K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_3] THEN
    MP_TAC(SPEC `(Th:real^3->real) w` FLOOR) THEN EXPAND_TAC "u0" THEN
    ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_t46l411_pr (vector[X; eta; u0]) = x /\ (vector[X; eta; u0]:real^3)$3 = u0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[NS_T46L411_PR_VECTOR3; VECTOR_3]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (vv:real^2->real) x` ASSUME_TAC THENL
   [USE_THEN "gpos" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `vector[X; eta; u0]:real^3 IN K`))) THEN
    REWRITE_TAC[ASSUME `ns_t46l411_pr (vector[X; eta; u0]) = x`] THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_T46L411_PSI_STATE] THEN
  MAP_EVERY (fun c -> FIRST_X_ASSUM(MP_TAC o SPEC `vector[X; eta; u0]:real^3` o
    check (fun th -> is_forall(concl th) && can (find_term ((=) c)) (concl th))))
    [`c1:real`; `c2:real`; `c3:real`; `c4:real`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4` MP_TAC THENL
   [UNDISCH_TAC `1 <= i` THEN UNDISCH_TAC `i <= 4` THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_4] THEN REAL_ARITH_TAC);;

