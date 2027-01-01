(* ========================================================================= *)
(* Unit ns_t46_asm: the assembly of Theorem 4.6 (fragments f2-f6) from six   *)
(* component statements: Lemma 4.4 (ns_t46_l44), Lemma 4.7 (ns_t46_l47),     *)
(* Lemma 4.9 (ns_t46_l49), Proposition 4.10 (ns_t46_p410), Lemma 4.11        *)
(* (ns_t46_l411) and the modulation of Step 2 (ns_t46_mod). The definitions  *)
(* (fragment f0) are in ns_t46_base.                                         *)
(* Headline: NS_BP46_THEOREM_4_6X : |- NS_THEOREM_4_6X_STATEMENT.            *)
(* ========================================================================= *)

needs "src/ns_t46_base.ml";;
needs "src/ns_t46_l44.ml";;
needs "src/ns_t46_l47.ml";;
needs "src/ns_t46_l49.ml";;
needs "src/ns_t46_p410.ml";;
needs "src/ns_t46_l411.ml";;
needs "src/ns_t46_mod.ml";;

prioritize_real();;

type_invention_error := true;;

(* Lemma 4.4 (i) and (ii), and Lemma 4.8 as a consequence of Lemma 4.9. *)
let NS_LEMMA_4_4_I = CONJUNCT1 NS_LEMMA_4_4;;

let NS_LEMMA_4_4_II = CONJUNCT2 NS_LEMMA_4_4;;

let NS_LEMMA_4_8 = prove
 (`?h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo`,
  MESON_TAC[NS_LEMMA_4_9]);;


(* ========================================================================= *)
(* Fragment f2: generic tools for the assembly: compact strips, uniform      *)
(* neighbourhoods of compact sets, bounds of continuous maps and of iterated *)
(* partials on compact sets, smooth cutoffs in one coordinate.               *)
(* ========================================================================= *)

let NS_BP_CSTRIP_INTERVAL = prove
 (`!a b. ns_bp_cstrip a b = interval[vector[a; -- &1], vector[b; &1]]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_bp_cstrip; EXTENSION; IN_ELIM_THM; IN_INTERVAL; DIMINDEX_2;
              FORALL_2; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let NS_BP_CSTRIP_COMPACT = prove
 (`!a b. compact(ns_bp_cstrip a b)`,
  REWRITE_TAC[NS_BP_CSTRIP_INTERVAL; COMPACT_INTERVAL]);;

let NS_BP_IN_CSTRIP = prove
 (`!a b X eta. vector[X; eta] IN ns_bp_cstrip a b <=>
               a <= X /\ X <= b /\ abs eta <= &1`,
  REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM; VECTOR_2]);;

(* A compact subset of an open set has a uniform neighbourhood inside it.   *)
let NS_BP_THICKEN = prove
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
let NS_BP_CONTINUOUS_BOUNDED = prove
 (`!(f:real^M->real^N) k.
     compact k /\ f continuous_on k ==> ?B. !x. x IN k ==> norm(f x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `k:real^M->bool`] COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE]);;

(* Iterated partials of a map smooth near a compact set are bounded there. *)
let NS_BP_ITERATED_PARTIAL_BOUNDED = prove
 (`!(f:real^M->real^N) v k l.
     open v /\ smooth_map_on v f /\ compact k /\ k SUBSET v
     ==> ?B. !x. x IN k ==> norm(iterated_partial l f x) <= B`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BP_CONTINUOUS_BOUNDED THEN
  ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `v:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[]);;

(* A continuous positive real function has a positive lower bound on a      *)
(* nonempty compact set; stated so that the empty case is harmless.         *)
let NS_BP_CONTINUOUS_POS_LBOUND = prove
 (`!(f:real^M->real^1) k.
     compact k /\ f continuous_on k /\ (!x. x IN k ==> &0 < drop(f x))
     ==> ?c. &0 < c /\ !x. x IN k ==> c <= drop(f x)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k:real^M->bool = {}` THENL
   [EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; REAL_LT_01]; ALL_TAC] THEN
  MP_TAC(ISPECL [`drop o (f:real^M->real^1)`; `k:real^M->bool`]
                CONTINUOUS_ATTAINS_INF) THEN
  ASM_REWRITE_TAC[o_THM; LIFT_DROP; ETA_AX] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:real^M` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `drop((f:real^M->real^1) x0)` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Smooth cutoffs in one coordinate: ns_bp_cut a b t = 1 for t <= a,        *)
(* 0 for t >= b, between 0 and 1, smooth.                                    *)
(* ------------------------------------------------------------------------- *)

(* ns_bp_cut is defined in f0. *)

let NS_BP_CUT_1 = prove
 (`!a b t. a < b /\ t <= a ==> ns_bp_cut a b t = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_cut] THEN
  MATCH_MP_TAC SMOOTH_STEP_1 THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_SUB_LT] THEN ASM_REAL_ARITH_TAC);;

let NS_BP_CUT_0 = prove
 (`!a b t. a < b /\ b <= t ==> ns_bp_cut a b t = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_cut] THEN
  MATCH_MP_TAC SMOOTH_STEP_0 THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_SUB_LT] THEN ASM_REAL_ARITH_TAC);;

let NS_BP_CUT_BOUNDS = prove
 (`!a b t. &0 <= ns_bp_cut a b t /\ ns_bp_cut a b t <= &1`,
  REWRITE_TAC[ns_bp_cut; SMOOTH_STEP_BOUNDS]);;

let NS_BP_CUT_SMOOTH = prove
 (`!a b k s. open s ==> smooth_map_on s (\x:real^M. lift(ns_bp_cut a b (x$k)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_cut] THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((b - x$k) / (b - a))`]
                SMOOTH_MAP_ON_SMOOTH_STEP_COMPOSE) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\x:real^M. lift((b - x$k) / (b - a))) =
                (\x. lift(inv(b - a) * drop((\x. lift b - lift(x$k)) x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; DROP_SUB; LIFT_DROP; real_div] THEN
    GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_CMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;
let NS_BP_ITERATED_PARTIAL_LOCAL_OPEN = prove
 (`!l (f:real^M->real^N) g s.
     open s /\ (!y. y IN s ==> f y = g y)
     ==> !x. x IN s ==> iterated_partial l f x = iterated_partial l g x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
  EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_BP_PARTIAL_LINE_CONST = prove
 (`!i (f:real^M->real^N) x d.
     f differentiable (at x) /\ &0 < d /\ (!t. abs t < d ==> f(x + t % basis i) = f x)
     ==> partial_derivative i f x = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `((\t. (f:real^M->real^N)(x + drop t % basis i)) has_derivative
     (\t. drop t % frechet_derivative f (at x) (basis i))) (at (vec 0))`
  MP_TAC THENL
   [SUBGOAL_THEN `(\t. drop t % frechet_derivative (f:real^M->real^N) (at x) (basis i)) =
                  frechet_derivative f (at x) o (\t. drop t % basis i)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [has_derivative]) THEN
      SIMP_TAC[LINEAR_CMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(\t. (f:real^M->real^N)(x + drop t % basis i)) =
                  f o (\t. x + drop t % basis i)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\t:real^1. x:real^M`; `\t:real^1. vec 0:real^M`;
                     `\t:real^1. drop t % basis i:real^M`;
                     `\t:real^1. drop t % basis i:real^M`;
                     `at (vec 0:real^1)`] HAS_DERIVATIVE_ADD) THEN
      REWRITE_TAC[HAS_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
      REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\t. (f:real^M->real^N)(x + drop t % basis i)) has_derivative (\t. vec 0)) (at (vec 0))`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_AT THEN
    EXISTS_TAC `\t:real^1. (f:real^M->real^N) x` THEN EXISTS_TAC `d:real` THEN
    ASM_REWRITE_TAC[HAS_DERIVATIVE_CONST; DIST_0; NORM_REAL; GSYM drop] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FRECHET_DERIVATIVE_UNIQUE_AT) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(MP_TAC o SPEC `vec 1:real^1`) THEN
  REWRITE_TAC[DROP_VEC; VECTOR_MUL_LID] THEN MESON_TAC[]);;
let NS_BP_PX_FTC = prove
 (`!V (f:real^2->real^1) (g:real->real) c X0 eta e.
     open V /\ smooth_map_on V f /\ vector[X0;eta] IN V /\ &0 < e /\
     g real_continuous_on real_interval[X0,X0 + e] /\
     (!X. X0 <= X /\ X <= X0 + e
          ==> ns_pv f X eta = c + real_integral (real_interval[X0,X]) g)
     ==> ns_pX f X0 eta = g X0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_REAL_DERIVATIVE_UNIQUE_WITHIN THEN
  MAP_EVERY EXISTS_TAC [`\t. ns_pv (f:real^2->real^1) t eta`;
                        `real_interval[X0,X0 + e]`; `X0:real`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`real_interval[X0,X0 + e]`; `X0:real`]
                  TRIVIAL_LIMIT_WITHIN_REALINTERVAL) THEN
    REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_REAL_INTERVAL; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `X0 + e`) THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    EXISTS_TAC `\X. c + real_integral (real_interval[X0,X]) (g:real->real)` THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_ADD_LID] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
    MP_TAC(ISPECL [`g:real->real`; `X0:real`; `X0 + e`]
                  REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC]);;
(* ------------------------------------------------------------------------- *)
(* Locality of the regular-form profile quantities of ns_profiles: if two    *)
(* triples agree on the open half-plane X < c (c > 0), all derived           *)
(* quantities agree at every X < c.                                          *)
(* ------------------------------------------------------------------------- *)

let NS_BP_HALFPLANE_OPEN = prove
 (`!c. open {w:real^2 | w$1 < c}`,
  GEN_TAC THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_BP_LOCAL_PV = prove
 (`!(f:real^2->real^1) g c x eta.
     (!w:real^2. w$1 < c ==> f w = g w) /\ x < c
     ==> ns_pv f x eta = ns_pv g x eta /\ ns_pX f x eta = ns_pX g x eta /\
         ns_peta f x eta = ns_peta g x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (f:real^2->real^1) (vector[x;eta]) =
                    partial_derivative i (g:real^2->real^1) (vector[x;eta])`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^2 | w$1 < c}` THEN
    ASM_SIMP_TAC[NS_BP_HALFPLANE_OPEN; IN_ELIM_THM; VECTOR_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_pv; ns_pX; ns_peta; VECTOR_2]);;

let NS_BP_LOCAL_AVG = prove
 (`!(U1:real^2->real^1) U2 c x eta.
     (!w:real^2. w$1 < c ==> U1 w = U2 w) /\ &0 < c /\ x < c
     ==> ns_avg U1 x eta = ns_avg U2 x eta /\
         ns_avg_eta U1 x eta = ns_avg_eta U2 x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_avg; ns_avg_eta] THEN
  SUBGOAL_THEN `!s. &0 <= s /\ s <= &1 ==> s * x < c` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 <= x` THENL
     [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&1 * x` THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ARITH `a * b <= &0 <=> &0 <= a * --b`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
  X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`; `s * x`; `eta:real`]
                NS_BP_LOCAL_PV) THEN
  ASM_SIMP_TAC[]);;

let NS_BP_LOCAL_SOURCES = prove
 (`!h (F1:real^2->real^1) U1 Pi1 F2 U2 Pi2 c x eta.
     (!w:real^2. w$1 < c ==> F1 w = F2 w /\ U1 w = U2 w /\ Pi1 w = Pi2 w) /\
     &0 < c /\ x < c
     ==> ns_profSq h F1 U1 x eta = ns_profSq h F2 U2 x eta /\
         ns_profSn h U1 Pi1 x eta = ns_profSn h U2 Pi2 x eta /\
         ns_profW h U1 x eta = ns_profW h U2 x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`F1:real^2->real^1`; `F2:real^2->real^1`; `c:real`; `x:real`; `eta:real`]
                NS_BP_LOCAL_PV) THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`; `x:real`; `eta:real`]
                NS_BP_LOCAL_PV) THEN
  MP_TAC(ISPECL [`Pi1:real^2->real^1`; `Pi2:real^2->real^1`; `c:real`; `x:real`; `eta:real`]
                NS_BP_LOCAL_PV) THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`; `x:real`; `eta:real`]
                NS_BP_LOCAL_AVG) THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_profSq; ns_profSn; ns_profW; ns_profl; ns_profHc]);;

let NS_BP_LOCAL_REGULAR = prove
 (`!h (F1:real^2->real^1) U1 Pi1 F2 U2 Pi2 c X eta.
     (!w:real^2. w$1 < c ==> F1 w = F2 w /\ U1 w = U2 w /\ Pi1 w = Pi2 w) /\
     &0 < c /\ X < c
     ==> ns_profQs h F1 U1 X eta = ns_profQs h F2 U2 X eta /\
         ns_profNs h U1 Pi1 X eta = ns_profNs h U2 Pi2 X eta /\
         ns_profa F1 X eta = ns_profa F2 X eta /\
         ns_profbs F1 U1 X eta = ns_profbs F2 U2 X eta /\
         ns_profps1 h F1 U1 X eta = ns_profps1 h F2 U2 X eta /\
         ns_profps2 h F1 U1 Pi1 X eta = ns_profps2 h F2 U2 Pi2 X eta /\
         ns_profT0th h F1 U1 X eta = ns_profT0th h F2 U2 X eta /\
         ns_profT0z h F1 U1 Pi1 X eta = ns_profT0z h F2 U2 Pi2 X eta /\
         ns_profV0X h U1 X eta = ns_profV0X h U2 X eta /\
         ns_profV0 h U1 X eta = ns_profV0 h U2 X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s. &0 <= s /\ s <= &1 ==> s * X < c` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 <= X` THENL
     [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&1 * X` THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ARITH `a * b <= &0 <=> &0 <= a * --b`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_profQs h (F1:real^2->real^1) U1 X eta = ns_profQs h F2 U2 X eta /\
    ns_profNs h (U1:real^2->real^1) Pi1 X eta = ns_profNs h U2 Pi2 X eta`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_profQs; ns_profNs] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`F1:real^2->real^1`; `F2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                    NS_BP_LOCAL_PV) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
      X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`F1:real^2->real^1`; `F2:real^2->real^1`; `c:real`; `s * X`; `eta:real`]
                    NS_BP_LOCAL_PV) THEN
      MP_TAC(ISPECL [`h:real`; `F1:real^2->real^1`; `U1:real^2->real^1`; `Pi1:real^2->real^1`;
                     `F2:real^2->real^1`; `U2:real^2->real^1`; `Pi2:real^2->real^1`;
                     `c:real`; `s * X`; `eta:real`] NS_BP_LOCAL_SOURCES) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
      X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`h:real`; `F1:real^2->real^1`; `U1:real^2->real^1`; `Pi1:real^2->real^1`;
                     `F2:real^2->real^1`; `U2:real^2->real^1`; `Pi2:real^2->real^1`;
                     `c:real`; `s * X`; `eta:real`] NS_BP_LOCAL_SOURCES) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`F1:real^2->real^1`; `F2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_BP_LOCAL_PV) THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_BP_LOCAL_PV) THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_BP_LOCAL_AVG) THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_profa; ns_profbs; ns_profps1; ns_profps2; ns_profT0th; ns_profT0z;
                  ns_profV0X; ns_profV0; ns_profE]);;
(* ------------------------------------------------------------------------- *)
(* The bridge between the regular form (ns_profiles) and the moment form    *)
(* (4.16) for profiles regular at the axis: Lemma 4.3 (NS_LEMMA_4_3 of      *)
(* ns_moment_form) plus the change of variables x = s X and the Leibniz     *)
(* rule for the cumulative integrals (ns_param_avg).                        *)
(* ------------------------------------------------------------------------- *)

(* ns_bp_star is defined in f0. *)

let NS_BP_AVG_CONT = prove
 (`!V (U:real^2->real^1) eta s.
     open V /\ smooth_map_on V U /\ ns_bp_star V /\ (!x. x IN s ==> vector[x;eta] IN V)
     ==> (\x. ns_avg U x eta) real_continuous_on s /\
         (\x. ns_avg_eta U x eta) real_continuous_on s`,
  REWRITE_TAC[ns_bp_star] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\w:real^2. lift(ns_avg U (w$1) (w$2))`;
                   `eta:real`; `s:real->bool`] NSMF_PV_CONT) THEN
    REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_AVG_SMOOTH THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[NS_AVG_ETA_EQ] THEN
    MP_TAC(ISPECL [`V:real^2->bool`;
                   `\w:real^2. lift(ns_avg (partial_derivative 2 U) (w$1) (w$2))`;
                   `eta:real`; `s:real->bool`] NSMF_PV_CONT) THEN
    REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_AVG_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[]]);;
let NS_BP_REAL_CONT_TAC =
  REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_DIV ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_POW) THEN REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; REAL_CONTINUOUS_ON_ID;
                  REAL_OF_NUM_EQ; ARITH_EQ];;

let NS_BP_SOURCES_CONT = prove
 (`!h V (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) eta s.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
     ns_bp_star V /\
     (!x. x IN s ==> vector[x;eta] IN V /\ ~(ns_pv Fp x eta = &0))
     ==> (\x. ns_profSq h Fp U x eta) real_continuous_on s /\
         (\x. ns_profSn h U Pi x eta) real_continuous_on s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN s ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN s ==> ~(ns_pv (Fp:real^2->real^1) x eta = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `eta:real`; `s:real->bool`]
                NS_BP_AVG_CONT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun g -> MP_TAC(ISPECL [`V:real^2->bool`; g; `eta:real`; `s:real->bool`]
                                     NSMF_PV_CONT) THEN
                      MP_TAC(ISPECL [`V:real^2->bool`; g; `eta:real`; `s:real->bool`]
                                     NSMF_PX_CONT) THEN
                      MP_TAC(ISPECL [`V:real^2->bool`; g; `eta:real`; `s:real->bool`]
                                     NSMF_PETA_CONT) THEN
                      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC)
   [`Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`] THEN
  REWRITE_TAC[ns_profSq; ns_profSn; ns_profW; ns_profl; ns_profHc; ns_dd] THEN
  CONJ_TAC THEN NS_BP_REAL_CONT_TAC);;
let NS_BP_QS_NS_INTEGRAL = prove
 (`!h V (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
     ns_bp_star V /\ &0 < X /\
     (!x. x IN real_interval[&0,X] ==> vector[x;eta] IN V /\ ~(ns_pv Fp x eta = &0))
     ==> ns_profQs h Fp U X eta =
         real_integral (real_interval[&0,X])
           (\x. ns_profH Fp x eta * ns_profSq h Fp U x eta) / (X * ns_profH Fp X eta) /\
         ns_profNs h U Pi X eta =
         real_integral (real_interval[&0,X]) (\x. ns_profSn h U Pi x eta) / X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pi:real^2->real^1`; `eta:real`; `real_interval[&0,X]`]
                NS_BP_SOURCES_CONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. ns_pv (Fp:real^2->real^1) x eta) real_continuous_on real_interval[&0,X]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `V:real^2->bool` THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`\x. ns_profSn h (U:real^2->real^1) Pi x eta`; `X:real`]
                  NSMF_STRETCH_01) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ns_profNs] THEN UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD] THEN
  ABBREV_TAC `B = real_integral (real_interval[&0,X])
                    (\x. x * ns_pv (Fp:real^2->real^1) x eta * ns_profSq h Fp U x eta)` THEN
  SUBGOAL_THEN
   `(\x. x * ns_pv (Fp:real^2->real^1) x eta * ns_profSq h Fp U x eta)
    real_integrable_on real_interval[&0,X]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_BP_REAL_CONT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `X * real_integral (real_interval[&0,&1])
          (\s. s * ns_pv (Fp:real^2->real^1) (s * X) eta * ns_profSq h Fp U (s * X) eta) =
    B * inv X`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\x. (x * ns_pv (Fp:real^2->real^1) x eta * ns_profSq h Fp U x eta) * inv X`;
                   `X:real`] NSMF_STRETCH_01) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN NS_BP_REAL_CONT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[] `(a:real) = a' /\ (b:real) = b' ==> a = b ==> a' = b'`) THEN CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
      UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
      EXPAND_TAC "B" THEN MATCH_MP_TAC REAL_INTEGRAL_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,X])
      (\x. ns_profH (Fp:real^2->real^1) x eta * ns_profSq h Fp U x eta) = &2 * B`
  SUBST1_TAC THENL
   [EXPAND_TAC "B" THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP REAL_INTEGRAL_LMUL th)]) THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[ns_profH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_pv (Fp:real^2->real^1) X eta = &0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `X:real`) THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_profQs; ns_profH] THEN
  UNDISCH_TAC `X * real_integral (real_interval[&0,&1])
          (\s. s * ns_pv (Fp:real^2->real^1) (s * X) eta * ns_profSq h Fp U (s * X) eta) =
    B * inv X` THEN
  UNDISCH_TAC `~(ns_pv (Fp:real^2->real^1) X eta = &0)` THEN UNDISCH_TAC `&0 < X` THEN
  CONV_TAC REAL_FIELD);;
(* Partial derivatives of products of real-valued profile maps.            *)
let NS_BP_PD_MUL = prove
 (`!V (f:real^2->real^1) (g:real^2->real^1) i w.
     open V /\ smooth_map_on V f /\ smooth_map_on V g /\ w IN V
     ==> drop(partial_derivative i (\y. lift(drop(f y) * drop(g y))) w) =
         drop(f w) * drop(partial_derivative i g w) +
         drop(partial_derivative i f w) * drop(g w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. lift(drop((f:real^2->real^1) y) * drop((g:real^2->real^1) y))) =
                (\y. drop(f y) % g y)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_CMUL; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `f:real^2->real^1`; `g:real^2->real^1`; `w:real^2`]
                PARTIAL_DERIVATIVE_MUL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DROP_ADD; DROP_CMUL] THEN REAL_ARITH_TAC);;

let NS_BP_PD_COORD = prove
 (`!i k w. 1 <= k /\ k <= 2
           ==> drop(partial_derivative i (\y:real^2. lift(y$k)) w) = (basis i:real^2)$k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `linear (\y:real^2. lift(y$k))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LIFT_DROP]);;

let NS_BP_PD_CMUL = prove
 (`!V (f:real^2->real^1) c i w.
     open V /\ smooth_map_on V f /\ w IN V
     ==> drop(partial_derivative i (\y. lift(c * drop(f y))) w) =
         c * drop(partial_derivative i f w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. lift(c * drop((f:real^2->real^1) y))) = (\y. c % f y)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_CMUL; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `c:real`; `f:real^2->real^1`; `w:real^2`]
                PARTIAL_DERIVATIVE_CMUL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DROP_CMUL]);;

let NS_BP_PD_SUB = prove
 (`!V (f:real^2->real^1) (g:real^2->real^1) i w.
     open V /\ smooth_map_on V f /\ smooth_map_on V g /\ w IN V
     ==> drop(partial_derivative i (\y. lift(drop(f y) - drop(g y))) w) =
         drop(partial_derivative i f w) - drop(partial_derivative i g w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. lift(drop((f:real^2->real^1) y) - drop((g:real^2->real^1) y))) =
                (\y. f y - g y)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_SUB; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `f:real^2->real^1`; `g:real^2->real^1`; `w:real^2`]
                PARTIAL_DERIVATIVE_SUB) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DROP_SUB]);;
let NS_BP_PETA_INTEGRANDS = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) x eta.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\ vector[x;eta] IN V
     ==> ns_peta (\y. lift(&2 * y$1 * drop(Fp y))) x eta = &2 * x * ns_peta Fp x eta /\
         ns_peta (\y. lift(drop(U y) * &2 * y$1 * drop(Fp y))) x eta =
         ns_peta U x eta * ns_profH Fp x eta + ns_pv U x eta * &2 * x * ns_peta Fp x eta /\
         ns_peta (\y. lift(drop(U y) pow 2 - y$1 * drop(Fp y) pow 2)) x eta =
         &2 * ns_pv U x eta * ns_peta U x eta - &2 * x * ns_pv Fp x eta * ns_peta Fp x eta /\
         ns_peta (\y. lift(drop(Fp y) pow 2)) x eta = &2 * ns_pv Fp x eta * ns_peta Fp x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `w:real^2 = vector[x;eta]` THEN
  SUBGOAL_THEN `w$1 = x /\ (w:real^2)$2 = eta` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y:real^2. lift(y$1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]; ALL_TAC] THEN
  SUBGOAL_THEN `drop(partial_derivative 2 (\y:real^2. lift(y$1)) w) = &0` ASSUME_TAC THENL
   [SIMP_TAC[NS_BP_PD_COORD; ARITH; BASIS_COMPONENT; DIMINDEX_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y:real^2. lift(&2 * y$1))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `&2`; `\y:real^2. lift(y$1)`] SMOOTH_MAP_ON_LIFT_CMUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `drop(partial_derivative 2 (\y:real^2. lift(&2 * y$1)) w) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`; `&2`; `2`; `w:real^2`]
                  NS_BP_PD_CMUL) THEN ASM_REWRITE_TAC[LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(&2 * y$1)`; `Fp:real^2->real^1`]
                  SMOOTH_MAP_ON_LIFT_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_peta (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))) x eta =
                &2 * x * ns_peta Fp x eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(&2 * y$1)`; `Fp:real^2->real^1`;
                   `2`; `w:real^2`] NS_BP_PD_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`;
                   `\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                   `2`; `w:real^2`] NS_BP_PD_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `ns_peta (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))) x eta =
                 &2 * x * ns_peta Fp x eta` THEN
    REWRITE_TAC[ns_peta; ns_pv; ns_profH] THEN ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN
    DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(drop((U:real^2->real^1) y) pow 2)`;
                   `\y. lift((y:real^2)$1 * drop((Fp:real^2->real^1) y) pow 2)`;
                   `2`; `w:real^2`] NS_BP_PD_SUB) THEN
    REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_POW THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`;
                       `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`] SMOOTH_MAP_ON_LIFT_MUL) THEN
        ASM_SIMP_TAC[LIFT_DROP; SMOOTH_MAP_ON_LIFT_POW]];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `!f:real^2->real^1. smooth_map_on V f
                  ==> drop(partial_derivative 2 (\y. lift(drop(f y) pow 2)) w) =
                      &2 * drop(f w) * drop(partial_derivative 2 f w)`
    (fun th -> ASM_SIMP_TAC[th]) THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POW_2] THEN
      MP_TAC(ISPECL [`V:real^2->bool`; `f:real^2->real^1`; `f:real^2->real^1`;
                     `2`; `w:real^2`] NS_BP_PD_MUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`;
                   `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`; `2`; `w:real^2`] NS_BP_PD_MUL) THEN
    ASM_SIMP_TAC[LIFT_DROP; SMOOTH_MAP_ON_LIFT_POW] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `drop(partial_derivative 2 (\y. lift(drop((Fp:real^2->real^1) y) pow 2)) w) =
                  &2 * drop(Fp w) * drop(partial_derivative 2 Fp w)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN
      MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`;
                     `2`; `w:real^2`] NS_BP_PD_MUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ns_pv] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_peta; ns_pv; REAL_POW_2] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`;
                   `2`; `w:real^2`] NS_BP_PD_MUL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;
let NS_BP_MOM_INTEGRAND_EQ = prove
 (`!(Fp:real^2->real^1) (U:real^2->real^1).
     (!X eta. ns_momM U X eta =
              real_integral (real_interval[&0,X]) (\x. ns_pv U x eta)) /\
     (!X eta. ns_momI Fp X eta =
              real_integral (real_interval[&0,X])
                (\x. ns_pv (\y. lift(&2 * y$1 * drop(Fp y))) x eta)) /\
     (!X eta. ns_momJ Fp U X eta =
              real_integral (real_interval[&0,X])
                (\x. ns_pv (\y. lift(drop(U y) * &2 * y$1 * drop(Fp y))) x eta)) /\
     (!X eta. ns_momS Fp U X eta =
              real_integral (real_interval[&0,X])
                (\x. ns_pv (\y. lift(drop(U y) pow 2 - y$1 * drop(Fp y) pow 2)) x eta)) /\
     (!X eta. ns_momCp Fp X eta =
              real_integral (real_interval[&0,X])
                (\x. ns_pv (\y. lift(drop(Fp y) pow 2)) x eta))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN
  REWRITE_TAC[IN_REAL_INTERVAL; ns_pv; ns_profH; ns_profE; VECTOR_2; LIFT_DROP] THEN
  STRIP_TAC THEN TRY REAL_ARITH_TAC THEN REWRITE_TAC[REAL_POW_MUL] THEN
  SUBGOAL_THEN `sqrt(&2 * x) pow 2 = &2 * x` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_BP_MOM_GEN = prove
 (`!V (g:real^2->real^1) (m:real->real->real).
     open V /\ smooth_map_on V g /\ ns_bp_star V /\
     (!X eta. m X eta = real_integral (real_interval[&0,X]) (\x. ns_pv g x eta))
     ==> smooth_map_on (V INTER {w:real^2 | &0 < w$1}) (ns_bp_mmap m) /\
         !X eta. vector[X;eta] IN V /\ &0 < X
                 ==> ns_bp_deta m X eta =
                     real_integral (real_interval[&0,X]) (\x. ns_peta g x eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_bp_deta] THEN
  SUBGOAL_THEN `ns_bp_mmap (m:real->real->real) =
                (\w. lift(real_integral (real_interval[&0,w$1]) (\x. ns_pv g x (w$2))))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[ns_bp_mmap; FUN_EQ_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g:real^2->real^1`] NS_MOM_SMOOTH_POS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_bp_star]) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_bp_deta] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vector[X;eta]:real^2`) THEN
  ASM_SIMP_TAC[VECTOR_2]);;

let NS_BP_SEGMENT_IN = prove
 (`!V X eta x. ns_bp_star V /\ vector[X;eta] IN V /\ &0 < X /\ &0 <= x /\ x <= X
               ==> vector[x;eta]:real^2 IN V`,
  REWRITE_TAC[ns_bp_star] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`vector[X;eta]:real^2`; `x / X`]) THEN
  ASM_SIMP_TAC[VECTOR_2; IN_REAL_INTERVAL; REAL_LE_DIV; REAL_LT_IMP_LE;
               REAL_LE_LDIV_EQ; REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_MUL_LID]);;

let NS_BP_MOM_SMOOTH_DETA = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1).
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\ ns_bp_star V
     ==> smooth_map_on (V INTER {w:real^2 | &0 < w$1}) (ns_bp_mmap (ns_momM U)) /\
         smooth_map_on (V INTER {w:real^2 | &0 < w$1}) (ns_bp_mmap (ns_momI Fp)) /\
         smooth_map_on (V INTER {w:real^2 | &0 < w$1}) (ns_bp_mmap (ns_momJ Fp U)) /\
         smooth_map_on (V INTER {w:real^2 | &0 < w$1}) (ns_bp_mmap (ns_momS Fp U)) /\
         smooth_map_on (V INTER {w:real^2 | &0 < w$1}) (ns_bp_mmap (ns_momCp Fp)) /\
         !X eta. vector[X;eta] IN V /\ &0 < X
           ==> ns_bp_deta (ns_momM U) X eta =
               real_integral (real_interval[&0,X]) (\x. ns_peta U x eta) /\
               ns_bp_deta (ns_momI Fp) X eta =
               real_integral (real_interval[&0,X]) (\x. &2 * x * ns_peta Fp x eta) /\
               ns_bp_deta (ns_momJ Fp U) X eta =
               real_integral (real_interval[&0,X])
                 (\x. ns_peta U x eta * ns_profH Fp x eta +
                      ns_pv U x eta * &2 * x * ns_peta Fp x eta) /\
               ns_bp_deta (ns_momS Fp U) X eta =
               real_integral (real_interval[&0,X])
                 (\x. &2 * ns_pv U x eta * ns_peta U x eta -
                      &2 * x * ns_pv Fp x eta * ns_peta Fp x eta) /\
               ns_bp_deta (ns_momCp Fp) X eta =
               real_integral (real_interval[&0,X])
                 (\x. &2 * ns_pv Fp x eta * ns_peta Fp x eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`]
                NS_MOM_INTEGRANDS_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Fp:real^2->real^1`; `U:real^2->real^1`] NS_BP_MOM_INTEGRAND_EQ) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `ns_momM (U:real^2->real^1)`]
                NS_BP_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                 `ns_momI (Fp:real^2->real^1)`] NS_BP_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `\y. lift(drop((U:real^2->real^1) y) * &2 * y$1 * drop((Fp:real^2->real^1) y))`;
                 `ns_momJ (Fp:real^2->real^1) (U:real^2->real^1)`] NS_BP_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `\y. lift(drop((U:real^2->real^1) y) pow 2 - y$1 * drop((Fp:real^2->real^1) y) pow 2)`;
                 `ns_momS (Fp:real^2->real^1) (U:real^2->real^1)`] NS_BP_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`;
                 `ns_momCp (Fp:real^2->real^1)`] NS_BP_MOM_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `x:real`; `eta:real`]
                NS_BP_PETA_INTEGRANDS) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_BP_SEGMENT_IN THEN
     EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[];
     SIMP_TAC[]]));;
let NS_BP_BRIDGE = prove
 (`!h V (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta.
     &0 < h /\ h < &1 / &2 /\ open V /\
     smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
     ns_bp_star V /\ &0 < X /\ abs eta < &1 /\
     {w:real^2 | &0 <= w$1 /\ w$1 <= X /\ abs(w$2) < &1} SUBSET V /\
     (!x e. &0 <= x /\ x <= X /\ abs e < &1
            ==> &0 < ns_pv Fp x e /\ ns_pX Pi x e = ns_pv Fp x e pow 2)
     ==> ns_profQs h Fp U X eta = ns_bp_Qm h Fp U X eta /\
         ns_profNs h U Pi X eta = ns_bp_Nm h Fp U Pi X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NSMF_STRIP_IN) THEN
  SUBGOAL_THEN `!x. x IN real_interval[&0,X] ==> vector[x;eta]:real^2 IN V`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `vector[X;eta]:real^2 IN V` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pi:real^2->real^1`; `X:real`; `eta:real`] NS_BP_QS_NS_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `x IN real_interval[&0,X]` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      ASM_MESON_TAC[REAL_LT_IMP_NZ]];
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  MP_TAC(ISPECL [`h:real`; `X:real`; `eta:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pi:real^2->real^1`; `V:real^2->bool`] NS_LEMMA_4_3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`]
                NS_BP_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`X:real`; `eta:real`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `X:real`; `eta:real`]
                NSMF_AVG_MOMENT) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  REWRITE_TAC[GSYM ns_momM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_bp_deta (ns_momM (U:real^2->real^1)) X eta = X * ns_avg_eta U X eta`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_profW h (U:real^2->real^1) X eta = ns_bp_Wm h U X eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_profW; ns_bp_Wm] THEN
    UNDISCH_TAC `ns_bp_deta (ns_momM (U:real^2->real^1)) X eta = X * ns_avg_eta U X eta` THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `X * ns_avg (U:real^2->real^1) X eta = ns_momM U X eta` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ns_bp_deta" with _ -> false) &&
    (try fst(dest_const(fst(strip_comb(rhs(concl th))))) = "real_integral" with _ -> false)))) THEN
  SUBGOAL_THEN `&0 < ns_pv (Fp:real^2->real^1) X eta` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      can (find_term ((=) `ns_pX (Pi:real^2->real^1)`)) (concl th))) THEN
    ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_bp_Qm; ns_bp_Nm; ns_profH] THEN
  UNDISCH_TAC `&0 < ns_pv (Fp:real^2->real^1) X eta` THEN UNDISCH_TAC `&0 < X` THEN
  CONV_TAC REAL_FIELD);;
(* ------------------------------------------------------------------------- *)
(* Boxes star-shaped toward the axis, and boxes inside open neighbourhoods  *)
(* of closed half-strips.                                                    *)
(* ------------------------------------------------------------------------- *)

(* ns_bp_box is defined in f0. *)

let NS_BP_BOX_OPEN = prove
 (`!a b e. open(ns_bp_box a b e)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_bp_box a b e =
                {w:real^2 | w$1 > a} INTER {w | w$1 < b} INTER
                {w | w$2 < e} INTER {w | w$2 > --e}` SUBST1_TAC THENL
   [REWRITE_TAC[ns_bp_box; EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

let NS_BP_SCALE_BETWEEN = prove
 (`!s x. &0 <= s /\ s <= &1 ==> min (&0) x <= s * x /\ s * x <= max (&0) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:real`; `x:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&1 - s`; `x:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`s:real`; `--x`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&1 - s`; `--x`] REAL_LE_MUL) THEN
  ASM_CASES_TAC `&0 <= x` THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let NS_BP_BOX_STAR = prove
 (`!a b e. a < &0 /\ &0 < b ==> ns_bp_star(ns_bp_box a b e)`,
  REWRITE_TAC[ns_bp_star; ns_bp_box; IN_ELIM_THM; VECTOR_2; IN_REAL_INTERVAL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:real`; `(w:real^2)$1`] NS_BP_SCALE_BETWEEN) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_BP_HALFSTRIP_BOX = prove
 (`!W a R. open W /\ ns_bp_chalf a SUBSET W /\ a < R
           ==> ?e. &0 < e /\ ns_bp_box (a - e) R (&1 + e) SUBSET W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_cstrip a R`; `W:real^2->bool`] NS_BP_THICKEN) THEN
  REWRITE_TAC[NS_BP_CSTRIP_COMPACT] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ns_bp_chalf a` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_bp_cstrip; ns_bp_chalf; SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `vector[max a (min R ((y:real^2)$1)); max (-- &1) (min (&1) (y$2))]:real^2` THEN
  REWRITE_TAC[NS_BP_IN_CSTRIP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist] THEN
  MP_TAC(ISPEC `vector[max a (min R ((y:real^2)$1));
                       max (-- &1) (min (&1) (y$2))] - y:real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;
(* ------------------------------------------------------------------------- *)
(* Cone algebra for the stress T0 = F (ps - s): (4.23) and its consequences *)
(* under the admissible cone (Lemma 4.5 (1), ns_cone).                       *)
(* ------------------------------------------------------------------------- *)

let NS_BP_ADM_T0_ALG = prove
 (`!Fv a bs p1 p2.
     &0 < Fv /\ ns_admissible_cone a bs p1 p2
     ==> Fv * (p1 - a) + (--bs / a) * (Fv * (p2 + bs)) =
         Fv * ((p1 + (--bs / a) * p2) - (a + bs pow 2 / a)) /\
         Fv * (p2 + bs) - (--bs / a) * (Fv * (p1 - a)) = Fv * (p2 - (--bs / a) * p1) /\
         &0 < Fv * (p1 - a) + (--bs / a) * (Fv * (p2 + bs)) /\
         (a + bs pow 2 / a - &2) * (Fv * (p2 + bs) - (--bs / a) * (Fv * (p1 - a))) pow 2 <
         &2 * (Fv * (p1 - a) + (--bs / a) * (Fv * (p2 + bs))) pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_CONE_ADMISSIBLE_GAP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `Fv * (p1 - a) + (--bs / a) * (Fv * (p2 + bs)) =
    Fv * ((p1 + (--bs / a) * p2) - (a + bs pow 2 / a)) /\
    Fv * (p2 + bs) - (--bs / a) * (Fv * (p1 - a)) = Fv * (p2 - (--bs / a) * p1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  SUBGOAL_THEN `&0 < Fv pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `!f v j c. f * (v * j) < f * (&2 * c)
                                     ==> v * (f * j) < &2 * (f * c)`) THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ] THEN
  UNDISCH_TAC `(a + bs pow 2 / a - &2) * (p2 - --bs / a * p1) pow 2 <
               &2 * (p1 + --bs / a * p2 - (a + bs pow 2 / a)) pow 2` THEN
  REAL_ARITH_TAC);;

let NS_BP_ADM_T0_NZ = prove
 (`!Fv a bs p1 p2.
     &0 < Fv /\ ns_admissible_cone a bs p1 p2
     ==> ~(Fv * (p1 - a) = &0 /\ Fv * (p2 + bs) = &0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_BP_ADM_T0_ALG) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REPEAT STRIP_TAC THEN UNDISCH_TAC `&0 < Fv * (p1 - a) + (--bs / a) * (Fv * (p2 + bs))` THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;
(* ------------------------------------------------------------------------- *)
(* The flat weight exp(-c / y^2) (y > 0), 0 (y <= 0) is smooth; adapted from *)
(* the proof of CUTOFF_FLAT_SMOOTH in ns_cutoff (exp(-1/t)).                 *)
(* ------------------------------------------------------------------------- *)

let NS_BP_POLY_SEQUENCE2 = prove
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

let NS_BP_HAS_DERIV_POLY_EXP2 = prove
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

let NS_BP_POLY_EXP2_BOUND = prove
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
let NS_BP_FLAT2_SEQ_DERIV = prove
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
    MP_TAC(SPECL [`(Q:num->real->real) n`; `c:real`] NS_BP_POLY_EXP2_BOUND) THEN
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
                   `x:real`] NS_BP_HAS_DERIV_POLY_EXP2) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC]);;

let NS_BP_FLATW_SMOOTH = prove
 (`!c. &0 < c ==> smooth_map_on (:real^1) (lift o ns_bp_flatw c o drop)`,
  GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_THEN `Q:num->real->real`
   (X_CHOOSE_THEN `Q':num->real->real` STRIP_ASSUME_TAC)
   (SPEC `c:real` NS_BP_POLY_SEQUENCE2) THEN
  MP_TAC(ISPECL
   [`(:real)`;
    `\n:num t:real. if t <= &0 then &0
                    else (Q:num->real->real) n (inv t) * exp(--(c * inv t pow 2))`]
   SMOOTH_MAP_ON_REAL_SEQUENCE) THEN
  REWRITE_TAC[REAL_OPEN_UNIV; IN_UNIV; IMAGE_LIFT_UNIV] THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`c:real`; `Q:num->real->real`; `Q':num->real->real`]
                 NS_BP_FLAT2_SEQ_DERIV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; ns_bp_flatw; real_div; REAL_POW_INV]);;
(* ------------------------------------------------------------------------- *)
(* Integrals over half-lines.                                               *)
(* ------------------------------------------------------------------------- *)

let NS_BP_HALFLINE_SPLIT = prove
 (`!f:real->real a b.
     a <= b /\ f real_integrable_on real_interval[a,b] /\ f real_integrable_on {x | b <= x}
     ==> f real_integrable_on {x | a <= x} /\
         real_integral {x | a <= x} f =
         real_integral (real_interval[a,b]) f + real_integral {x | b <= x} f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f has_real_integral (real_integral (real_interval[a,b]) f +
                         real_integral {x | b <= x} f)) {x | a <= x}`
  MP_TAC THENL
   [SUBGOAL_THEN `{x | a <= x} = real_interval[a,b] UNION {x | b <= x}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN
    ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{b:real}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_INTER; IN_SING; IN_ELIM_THM;
                IN_REAL_INTERVAL] THEN REAL_ARITH_TAC;
    MESON_TAC[real_integrable_on; REAL_INTEGRAL_UNIQUE]]);;

let NS_BP_HALFLINE_EQ = prove
 (`!f g:real->real b.
     (!x. b < x ==> f x = g x) /\ g real_integrable_on {x | b <= x}
     ==> f real_integrable_on {x | b <= x} /\
         real_integral {x | b <= x} f = real_integral {x | b <= x} g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] REAL_INTEGRABLE_SPIKE) THEN
    MAP_EVERY EXISTS_TAC [`g:real->real`; `{b:real}`] THEN
    ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{b:real}` THEN
    ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]);;

(* Generalize every real_integral term of the goal (alpha-variant set        *)
(* comprehensions become one variable), for the arithmetic deciders.        *)
let NS_BP_GEN_INTEGRALS_TAC (asl,w as gl) =
  let is_int t = is_comb t &&
                 (try fst(dest_const(fst(strip_comb t))) = "real_integral" with Failure _ -> false) &&
                 length(snd(strip_comb t)) = 2 in
  let ints = find_terms is_int w in
  let ints = itlist (fun t acc -> if exists (aconv t) acc then acc else t::acc) ints [] in
  let ints = filter (fun t -> frees t = intersect (frees t) (frees w)) ints in
  (MAP_EVERY (fun (t,i) -> SPEC_TAC(t, mk_var("ri_" ^ string_of_int i, `:real`)))
             (zip ints (1--length ints)) THEN REPEAT GEN_TAC) gl;;

(* The tail identity used for the canonical pressure (4.25) and for the     *)
(* renormalized angular moment (4.28): f agrees with g beyond Y1, they have *)
(* equal integrals over [0, Y1], g is integrable on [0, oo).                 *)
let NS_BP_TAIL_GEN = prove
 (`!f g:real->real Y1 P X.
     &0 <= Y1 /\ &0 <= X /\ (!x. Y1 < x ==> f x = g x) /\
     g real_integrable_on {x | &0 <= x} /\
     (!a b. &0 <= a /\ a <= b ==> f real_integrable_on real_interval[a,b] /\
                                   g real_integrable_on real_interval[a,b]) /\
     real_integral (real_interval[&0,Y1]) f = real_integral (real_interval[&0,Y1]) g /\
     P = --(real_integral {x | &0 <= x} g)
     ==> f real_integrable_on {x | X <= x} /\
         P + real_integral (real_interval[&0,X]) f = --(real_integral {x | X <= x} f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. &0 <= c ==> g real_integrable_on {x:real | c <= x}` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN
    EXISTS_TAC `{x:real | &0 <= x}` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[is_realinterval; IN_ELIM_THM] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. Y1 <= c ==> f real_integrable_on {x:real | c <= x} /\
                               real_integral {x | c <= x} f = real_integral {x | c <= x} g`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_BP_HALFLINE_EQ THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real->real`; `&0`; `Y1:real`] NS_BP_HALFLINE_SPLIT) THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `f real_integrable_on {x:real | Y1 <= x} /\
                real_integral {x | Y1 <= x} f = real_integral {x | Y1 <= x} g`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  ASM_CASES_TAC `X <= Y1` THENL
   [MP_TAC(ISPECL [`f:real->real`; `X:real`; `Y1:real`] NS_BP_HALFLINE_SPLIT) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:real->real`; `&0`; `Y1:real`; `X:real`] REAL_INTEGRAL_COMBINE) THEN
    ASM_SIMP_TAC[REAL_LE_REFL] THEN
    MATCH_ACCEPT_TAC(REAL_ARITH `!a b c d:real. a + b = c ==> --(c + d) + a = --(b + d)`);
    ALL_TAC] THEN
  SUBGOAL_THEN `Y1 <= X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `f real_integrable_on {x:real | X <= x} /\
                real_integral {x | X <= x} f = real_integral {x | X <= x} g`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`g:real->real`; `&0`; `X:real`] NS_BP_HALFLINE_SPLIT) THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN `real_integral (real_interval[Y1,X]) f = real_integral (real_interval[Y1,X]) g`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{Y1:real}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real->real`; `&0`; `X:real`; `Y1:real`] REAL_INTEGRAL_COMBINE) THEN
  MP_TAC(ISPECL [`g:real->real`; `&0`; `X:real`; `Y1:real`] REAL_INTEGRAL_COMBINE) THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN
  UNDISCH_TAC `real_integral (real_interval[&0,Y1]) f = real_integral (real_interval[&0,Y1]) g` THEN
  NS_BP_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC);;
let NS_BP_CSTRIP_BOX = prove
 (`!W a b. open W /\ ns_bp_cstrip a b SUBSET W /\ a < b
           ==> ?e. &0 < e /\ ns_bp_box (a - e) b (&1 + e) SUBSET W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_cstrip a b`; `W:real^2->bool`] NS_BP_THICKEN) THEN
  ASM_REWRITE_TAC[NS_BP_CSTRIP_COMPACT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `vector[max a (min b ((y:real^2)$1)); max (-- &1) (min (&1) (y$2))]:real^2` THEN
  REWRITE_TAC[NS_BP_IN_CSTRIP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist] THEN
  MP_TAC(ISPEC `vector[max a (min b ((y:real^2)$1));
                       max (-- &1) (min (&1) (y$2))] - y:real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

(* A map continuous on an open set: the points where it is positive form an  *)
(* open set.                                                                 *)
let NS_BP_OPEN_POSITIVE = prove
 (`!(f:real^2->real^1) W. open W /\ f continuous_on W
                          ==> open {w | w IN W /\ &0 < drop(f w)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real^1`; `W:real^2->bool`; `{y:real^1 | &0 < drop y}`]
                CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; OPEN_DROP_POSITIVE]);;
let NS_BP_SMOOTH_LOCAL = prove
 (`!s (f:real^M->real^N).
     open s /\ (!x. x IN s ==> ?t. open t /\ x IN t /\ t SUBSET s /\ smooth_map_on t f)
     ==> smooth_map_on s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[smooth_map_on]);;

let NS_BP_LIFT_COMP_SMOOTH = prove
 (`!(p:real->real) O. open O /\ smooth_map_on O (lift o p o drop)
     ==> open {w:real^2 | lift(w$2) IN O} /\
         smooth_map_on {w:real^2 | lift(w$2) IN O} (\w. lift(p(w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | lift(w$2) IN O}` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\w:real^2. lift(w$2)`; `O:real^1->bool`]
                  CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
    REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\w:real^2. lift(p(w$2))) = (lift o p o drop) o (\w. lift(w$2))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `O:real^1->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]);;
let NS_BP_INTEGRANDS_INTEGRABLE = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) X eta.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\ &0 <= X /\
     (!x. x IN real_interval[&0,X] ==> vector[x;eta] IN V)
     ==> (\x. ns_pv U x eta) real_integrable_on real_interval[&0,X] /\
         (\x. ns_profH Fp x eta) real_integrable_on real_interval[&0,X] /\
         (\x. ns_pv U x eta * ns_profH Fp x eta) real_integrable_on real_interval[&0,X] /\
         (\x. ns_pv U x eta pow 2 - ns_profE Fp x eta pow 2 / &2)
           real_integrable_on real_interval[&0,X] /\
         (\x. ns_pv Fp x eta pow 2) real_integrable_on real_interval[&0,X]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `eta:real`; `real_interval[&0,X]`]
                NSMF_PV_CONT) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `eta:real`; `real_interval[&0,X]`]
                NSMF_PV_CONT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  TRY(MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      REWRITE_TAC[ns_profH] THEN NS_BP_REAL_CONT_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
  EXISTS_TAC `\x. ns_pv (U:real^2->real^1) x eta pow 2 - x * ns_pv (Fp:real^2->real^1) x eta pow 2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[NSMF_PROFE_SQ] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_BP_REAL_CONT_TAC]);;
(* Locality of the moment-form quantities: pairs that agree on the open     *)
(* half-plane X < c have the same moment-form quantities at every X < c     *)
(* (for every eta), with the pressures built from one axis datum.           *)
let NS_BP_LOCAL_MOMENT_FORM = prove
 (`!h (F1:real^2->real^1) (U1:real^2->real^1) F2 U2 (Pax:real->real) c X eta.
     (!w:real^2. w$1 < c ==> F1 w = F2 w /\ U1 w = U2 w) /\ &0 < c /\ X < c
     ==> ns_momM U1 X eta = ns_momM U2 X eta /\
         ns_momI F1 X eta = ns_momI F2 X eta /\
         ns_momJ F1 U1 X eta = ns_momJ F2 U2 X eta /\
         ns_momS F1 U1 X eta = ns_momS F2 U2 X eta /\
         ns_momCp F1 X eta = ns_momCp F2 X eta /\
         ns_bp_V0m h U1 X eta = ns_bp_V0m h U2 X eta /\
         ns_bp_Qm h F1 U1 X eta = ns_bp_Qm h F2 U2 X eta /\
         ns_bp_Nm h F1 U1 (ns_bp_press Pax F1) X eta = ns_bp_Nm h F2 U2 (ns_bp_press Pax F2) X eta /\
         ns_bp_ps1m h F1 U1 X eta = ns_bp_ps1m h F2 U2 X eta /\
         ns_bp_ps2m h F1 U1 (ns_bp_press Pax F1) X eta =
         ns_bp_ps2m h F2 U2 (ns_bp_press Pax F2) X eta /\
         ns_profa F1 X eta = ns_profa F2 X eta /\
         ns_profbs F1 U1 X eta = ns_profbs F2 U2 X eta /\
         ns_bp_T0thm h F1 U1 X eta = ns_bp_T0thm h F2 U2 X eta /\
         ns_bp_T0zm h F1 U1 (ns_bp_press Pax F1) X eta =
         ns_bp_T0zm h F2 U2 (ns_bp_press Pax F2) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x e. x < c ==> ns_momM (U1:real^2->real^1) x e = ns_momM U2 x e /\
                    ns_momI (F1:real^2->real^1) x e = ns_momI F2 x e /\
                    ns_momJ F1 U1 x e = ns_momJ F2 U2 x e /\
                    ns_momS F1 U1 x e = ns_momS F2 U2 x e /\
                    ns_momCp F1 x e = ns_momCp F2 x e`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    (SUBGOAL_THEN `(F1:real^2->real^1) (vector[t;e]) = (F2:real^2->real^1) (vector[t;e]) /\
                   (U1:real^2->real^1) (vector[t;e]) = (U2:real^2->real^1) (vector[t;e])`
     STRIP_ASSUME_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC;
       ASM_REWRITE_TAC[ns_pv; ns_profH; ns_profE]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m1 m2:real->real->real.
      (!x e. x < c ==> m1 x e = m2 x e)
      ==> ns_bp_deta m1 X eta = ns_bp_deta m2 X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_deta] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^2 | w$1 < c}` THEN
    ASM_SIMP_TAC[NS_BP_HALFPLANE_OPEN; IN_ELIM_THM; VECTOR_2; ns_bp_mmap];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. w$1 < c ==> ns_bp_press Pax F1 w = ns_bp_press Pax F2 w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_press] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_bp_press Pax (F1:real^2->real^1)`; `ns_bp_press Pax (F2:real^2->real^1)`;
                 `c:real`; `X:real`; `eta:real`] NS_BP_LOCAL_PV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`F1:real^2->real^1`; `F2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_BP_LOCAL_PV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_BP_LOCAL_PV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ns_bp_deta (ns_momM (U1:real^2->real^1)) X eta = ns_bp_deta (ns_momM U2) X eta /\
    ns_bp_deta (ns_momI (F1:real^2->real^1)) X eta = ns_bp_deta (ns_momI F2) X eta /\
    ns_bp_deta (ns_momJ F1 U1) X eta = ns_bp_deta (ns_momJ F2 U2) X eta /\
    ns_bp_deta (ns_momS F1 U1) X eta = ns_bp_deta (ns_momS F2 U2) X eta`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_bp_V0m; ns_bp_Qm; ns_bp_Nm; ns_bp_Wm; ns_bp_ps1m; ns_bp_ps2m;
               ns_profa; ns_profbs; ns_bp_T0thm; ns_bp_T0zm; ns_profE; ns_profH]);;
let NS_BP_VECTOR2_ADD_BASIS2 = prove
 (`!X eta t. vector[X;eta] + t % basis 2 = vector[X; eta + t]:real^2`,
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
           BASIS_COMPONENT; VECTOR_2; ARITH] THEN REAL_ARITH_TAC);;

(* If a profile map vanishes on the vertical segment through (X, eta) and is *)
(* differentiable there, its eta-partial vanishes.                           *)
let NS_BP_DETA_ZERO = prove
 (`!(m:real->real->real) X eta d.
     ns_bp_mmap m differentiable (at (vector[X;eta])) /\ &0 < d /\
     (!e. abs(e - eta) < d ==> m X e = &0)
     ==> ns_bp_deta m X eta = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_deta] THEN
  MP_TAC(ISPECL [`2`; `ns_bp_mmap (m:real->real->real)`; `vector[X;eta]:real^2`; `d:real`]
                NS_BP_PARTIAL_LINE_CONST) THEN
  ASM_REWRITE_TAC[NS_BP_VECTOR2_ADD_BASIS2] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_mmap; VECTOR_2] THEN AP_TERM_TAC THEN
    MP_TAC(SPEC `eta + t` (ASSUME `!e. abs(e - eta) < d ==> (m:real->real->real) X e = &0`)) THEN
    MP_TAC(SPEC `eta:real` (ASSUME `!e. abs(e - eta) < d ==> (m:real->real->real) X e = &0`)) THEN
    REWRITE_TAC[REAL_SUB_REFL; REAL_ABS_0; REAL_ARITH `(eta + t) - eta = t`] THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[DROP_VEC]]);;
let NS_BP_CONT_LBOUND_RIGHT_END = prove
 (`!f:real->real x0 x b.
     x0 < x /\ f real_continuous_on real_interval[x0,x] /\
     (!t. x0 <= t /\ t < x ==> b <= f t)
     ==> b <= f x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `atreal x within real_interval[x0,x]` REALLIM_LBOUND) THEN
  EXISTS_TAC `f:real->real` THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `f real_continuous_on real_interval[x0,x]` THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
    DISCH_THEN(MP_TAC o SPEC `x:real`) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_CONTINUOUS_WITHINREAL];
    MP_TAC(ISPECL [`real_interval[x0,x]`; `x:real`] TRIVIAL_LIMIT_WITHIN_REALINTERVAL) THEN
    REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_REAL_INTERVAL; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `x0:real`) THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[EVENTUALLY_WITHINREAL] THEN EXISTS_TAC `&1` THEN
    REWRITE_TAC[REAL_LT_01; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;
(* ------------------------------------------------------------------------- *)
(* Closure of smoothness for lifted real expressions, in the form used by a *)
(* structural tactic: smooth_map_on s (\x. lift(f x op g x)).               *)
(* ------------------------------------------------------------------------- *)

let NS_BP_SL_ADD = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_BP_SL_SUB = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_SUB) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_BP_SL_MUL = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_BP_SL_NEG = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_BP_SL_POW = prove
 (`!s (f:real^M->real) n. open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `n:num`] SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_BP_SL_DIV = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
     (!x. x IN s ==> ~(g x = &0))
     ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_DIV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_BP_SL_EXP = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(exp(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_EXP) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_BP_SL_CONST = prove
 (`!s c. smooth_map_on s (\x:real^M. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_BP_SL_COORD = prove
 (`!s k. open s ==> smooth_map_on s (\x:real^M. lift(x$k))`,
  REWRITE_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;

let NS_BP_SL_DROP = prove
 (`!s (f:real^M->real^1). smooth_map_on s f ==> smooth_map_on s (\x. lift(drop(f x)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_BP_SMOOTH_LIFT_TAC =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_BP_SL_ADD ORELSE MATCH_MP_TAC NS_BP_SL_SUB ORELSE
          MATCH_MP_TAC NS_BP_SL_MUL ORELSE MATCH_MP_TAC NS_BP_SL_NEG ORELSE
          MATCH_MP_TAC NS_BP_SL_POW ORELSE MATCH_MP_TAC NS_BP_SL_EXP ORELSE
          MATCH_MP_TAC NS_BP_SL_DROP) THEN REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_BP_SL_CONST; NS_BP_SL_COORD];;
(* V0 / X (regular form) is smooth wherever U is smooth on a box star-shaped *)
(* toward the axis with abs eta < 2 (so that L > 0).                         *)
let NS_BP_V0X_SMOOTH = prove
 (`!h a b e (U:real^2->real^1).
     &0 < h /\ h < &1 / &100 /\ a < &0 /\ &0 < b /\ e <= &2 /\
     smooth_map_on (ns_bp_box a b e) U
     ==> smooth_map_on (ns_bp_box a b e) (\w. lift(ns_profV0X h U (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `B = ns_bp_box a b e` THEN
  SUBGOAL_THEN `open (B:real^2->bool) /\ ns_bp_star B` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_SIMP_TAC[NS_BP_BOX_OPEN; NS_BP_BOX_STAR]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on B (\w:real^2. lift(ns_avg U (w$1) (w$2))) /\
                smooth_map_on B (\w:real^2. lift(ns_avg_eta U (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_AVG_ETA_EQ] THEN CONJ_TAC THEN MATCH_MP_TAC NS_AVG_SMOOTH THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns_bp_star]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN B ==> ~(drop(lift(&1 - &2 * h * w$2 pow 2)) = &0)` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[ns_bp_box; IN_ELIM_THM; LIFT_DROP] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2)$2 pow 2 <= &4` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`2`; `abs((w:real^2)$2)`; `&2`] REAL_POW_LE2) THEN
      REWRITE_TAC[REAL_POW2_ABS] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `h * (w:real^2)$2 pow 2 <= h * &4` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w:real^2. lift(ns_profV0X h U (w$1) (w$2))) =
    (\w. lift((&2 * w$2 * drop(U w) -
               &2 * (&1 / &2 - h) * w$2 * ns_avg U (w$1) (w$2) -
               (&1 - w$2 pow 2) * ns_avg_eta U (w$1) (w$2)) /
              (&1 - &2 * h * w$2 pow 2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_profV0X; ns_pv; ns_dd; ns_Lh] THEN
    X_GEN_TAC `w:real^2` THEN
    SUBGOAL_THEN `vector[(w:real^2)$1; w$2] = w` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_BP_SL_DIV THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LIFT_DROP]) THEN ASM_REWRITE_TAC[] THEN
  NS_BP_SMOOTH_LIFT_TAC);;
let NS_BP_ANALYTIC_TRANSFER = prove
 (`!(g1:real^2->real^1) g2 c X l Om.
     (!w:real^2. w$1 < c ==> g1 w = g2 w) /\ X < c /\
     (?G. G holomorphic_on Om /\
          !eta. abs eta < &1 ==> G(Cx eta) = Cx(drop(iterated_partial l g2 (vector[X; eta]))))
     ==> ?G. G holomorphic_on Om /\
             !eta. abs eta < &1 ==> G(Cx eta) = Cx(drop(iterated_partial l g1 (vector[X; eta])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `G:complex->complex` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`l:num list`; `g1:real^2->real^1`; `g2:real^2->real^1`; `{w:real^2 | w$1 < c}`]
                NS_BP_ITERATED_PARTIAL_LOCAL_OPEN) THEN
  ASM_SIMP_TAC[NS_BP_HALFPLANE_OPEN; IN_ELIM_THM; VECTOR_2]);;
let NS_BP_SL_SQRT = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_SQRT) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_BP_VECTOR2_ETA = prove
 (`!w:real^2. vector[w$1; w$2] = w`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

let NS_BP_SMOOTH_LIFT_TAC2 =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_BP_SL_ADD ORELSE MATCH_MP_TAC NS_BP_SL_SUB ORELSE
          MATCH_MP_TAC NS_BP_SL_MUL ORELSE MATCH_MP_TAC NS_BP_SL_NEG ORELSE
          MATCH_MP_TAC NS_BP_SL_POW ORELSE MATCH_MP_TAC NS_BP_SL_EXP ORELSE
          MATCH_MP_TAC NS_BP_SL_DIV ORELSE MATCH_MP_TAC NS_BP_SL_SQRT ORELSE
          MATCH_MP_TAC NS_BP_SL_DROP) THEN REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_BP_SL_CONST; NS_BP_SL_COORD];;

(* The shear coefficients a and bs (4.11) are smooth where F > 0, X > 0.   *)
let NS_BP_SHEAR_SMOOTH = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1).
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     (!w. w IN V ==> &0 < drop(Fp w) /\ &0 < w$1)
     ==> smooth_map_on V (\w. lift(ns_profa Fp (w$1) (w$2))) /\
         smooth_map_on V (\w. lift(ns_profbs Fp U (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_profa; ns_profbs; ns_profE; ns_pX; ns_pv; NS_BP_VECTOR2_ETA] THEN
  SUBGOAL_THEN `smooth_map_on V (partial_derivative 1 (Fp:real^2->real^1)) /\
                smooth_map_on V (partial_derivative 1 (U:real^2->real^1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!w:real^2. w IN V ==> ~(drop((Fp:real^2->real^1) w) = &0)) /\
                (!w:real^2. w IN V ==> &0 < &2 * w$1) /\
                (!w:real^2. w IN V ==> ~(sqrt(&2 * w$1) * drop((Fp:real^2->real^1) w) = &0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  NS_BP_SMOOTH_LIFT_TAC2 THEN ASM_REWRITE_TAC[ETA_AX]);;
(* Uniform positive lower bounds of F, a and vs - 2 on a compact set from   *)
(* pointwise positivity, for profiles smooth on an open set with F > 0 and  *)
(* X > 0.                                                                    *)
let NS_BP_SHEAR_LBOUND = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) k.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     (!w. w IN V ==> &0 < drop(Fp w) /\ &0 < w$1) /\ compact k /\ k SUBSET V /\
     (!w. w IN k ==> &0 < ns_profa Fp (w$1) (w$2) /\
                     &2 < ns_profa Fp (w$1) (w$2) +
                          ns_profbs Fp U (w$1) (w$2) pow 2 / ns_profa Fp (w$1) (w$2))
     ==> ?c. &0 < c /\
             !w. w IN k ==> c <= drop(Fp w) /\ c <= ns_profa Fp (w$1) (w$2) /\
                            c <= ns_profa Fp (w$1) (w$2) +
                                 ns_profbs Fp U (w$1) (w$2) pow 2 / ns_profa Fp (w$1) (w$2) - &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`]
                NS_BP_SHEAR_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `W = {w:real^2 | w IN V /\ &0 < ns_profa (Fp:real^2->real^1) (w$1) (w$2)}` THEN
  SUBGOAL_THEN `open (W:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    MP_TAC(ISPECL [`\w:real^2. lift(ns_profa (Fp:real^2->real^1) (w$1) (w$2))`;
                   `V:real^2->bool`] NS_BP_OPEN_POSITIVE) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `k SUBSET (W:real^2->bool) /\ W SUBSET V` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on W (\w:real^2. lift(ns_profa (Fp:real^2->real^1) (w$1) (w$2) +
                                     ns_profbs Fp (U:real^2->real^1) (w$1) (w$2) pow 2 /
                                     ns_profa Fp (w$1) (w$2) - &2))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `smooth_map_on W (\w:real^2. lift(ns_profa (Fp:real^2->real^1) (w$1) (w$2))) /\
      smooth_map_on W (\w:real^2. lift(ns_profbs (Fp:real^2->real^1) (U:real^2->real^1)
                                                  (w$1) (w$2))) /\
      (!w:real^2. w IN W ==> ~(ns_profa Fp (w$1) (w$2) = &0))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    NS_BP_SMOOTH_LIFT_TAC2;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fp:real^2->real^1`; `k:real^2->bool`] NS_BP_CONTINUOUS_POS_LBOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
      ASM_MESON_TAC[SUBSET]];
    DISCH_THEN(X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`\w:real^2. lift(ns_profa (Fp:real^2->real^1) (w$1) (w$2))`;
                 `k:real^2->bool`] NS_BP_CONTINUOUS_POS_LBOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LIFT_DROP] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN(X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`\w:real^2. lift(ns_profa (Fp:real^2->real^1) (w$1) (w$2) +
                                  ns_profbs Fp (U:real^2->real^1) (w$1) (w$2) pow 2 /
                                  ns_profa Fp (w$1) (w$2) - &2)`;
                 `k:real^2->bool`] NS_BP_CONTINUOUS_POS_LBOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LIFT_DROP; REAL_ARITH `&0 < a + q - &2 <=> &2 < a + q`] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN(X_CHOOSE_THEN `c3:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `min c1 (min c2 c3)` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `k:real^2->bool`)) (concl th) &&
    not (can (find_term (aconv `&2`)) (concl th) && not (can (find_term (aconv `c3:real`)) (concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;
(* Continuity of a and bs along horizontal lines.                            *)
let NS_BP_SHEAR_CONT_LINE = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) eta s.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     (!w. w IN V ==> &0 < drop(Fp w) /\ &0 < w$1) /\ (!x. x IN s ==> vector[x;eta] IN V)
     ==> (\t. ns_profa Fp t eta) real_continuous_on s /\
         (\t. ns_profbs Fp U t eta) real_continuous_on s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`]
                NS_BP_SHEAR_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`;
                   `\w:real^2. lift(ns_profa (Fp:real^2->real^1) (w$1) (w$2))`;
                   `eta:real`; `s:real->bool`] NSMF_PV_CONT);
    MP_TAC(ISPECL [`V:real^2->bool`;
                   `\w:real^2. lift(ns_profbs (Fp:real^2->real^1) (U:real^2->real^1) (w$1) (w$2))`;
                   `eta:real`; `s:real->bool`] NSMF_PV_CONT)] THEN
  ASM_REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP]);;

(* A continuous function constant on [x0, x) takes the same value at x.      *)
let NS_BP_CONT_EQ_RIGHT_END = prove
 (`!f:real->real x0 x b.
     x0 < x /\ f real_continuous_on real_interval[x0,x] /\
     (!t. x0 <= t /\ t < x ==> f t = b)
     ==> f x = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `x0:real`; `x:real`; `b:real`]
                NS_BP_CONT_LBOUND_RIGHT_END) THEN
  MP_TAC(ISPECL [`\t. --((f:real->real) t)`; `x0:real`; `x:real`; `--b`]
                NS_BP_CONT_LBOUND_RIGHT_END) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; REAL_LE_NEG2; REAL_CONTINUOUS_ON_NEG] THEN
  REAL_ARITH_TAC);;
(* ------------------------------------------------------------------------- *)
(* Unit normal fields: smoothness of vector[f; g] and of r / |r|, invariance *)
(* of r / |r| under positive scaling, and a cone margin kappa on compacts.   *)
(* ------------------------------------------------------------------------- *)

let NS_BP_SMOOTH_VECTOR2 = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. vector[f x; g x]:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. vector[f x; g x]:real^2`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2]);;

let NS_BP_SMOOTH_NORMALIZE = prove
 (`!s (r:real^M->real^N).
     open s /\ smooth_map_on s r /\ (!x. x IN s ==> ~(r x = vec 0))
     ==> smooth_map_on s (\x. inv(norm(r x)) % r x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x y:real^N. drop x % y`;
                 `\x:real^M. lift(inv(norm((r:real^M->real^N) x)))`; `r:real^M->real^N`]
                SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
  REWRITE_TAC[BILINEAR_DROP_MUL; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(norm((r:real^M->real^N) x))`]
                SMOOTH_MAP_ON_LIFT_INV) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_NORM; NORM_EQ_0]);;

let NS_BP_NORMALIZE_CMUL = prove
 (`!s (v:real^N). &0 < s ==> inv(norm(s % v)) % (s % v) = inv(norm v) % v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL; VECTOR_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `abs s = s` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_REFL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_INV_MUL] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `(a * b) * c = (c * a) * b`] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_LID]);;

let NS_BP_KAPPA_ALG = prove
 (`!r1 r2 t v N.
     &0 < N /\ &0 < r1 + t * r2 /\ (v - &2) * (r2 - t * r1) pow 2 < &2 * (r1 + t * r2) pow 2
     ==> &0 < r1 / N + t * (r2 / N) /\
         &0 < &2 * (r1 / N + t * (r2 / N)) pow 2 - (v - &2) * (r2 / N - t * (r1 / N)) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `r1 / N + t * (r2 / N) = (r1 + t * r2) / N /\
                r2 / N - t * (r1 / N) = (r2 - t * r1) / N`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&0 < N` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_DIV] THEN
  SUBGOAL_THEN `&2 * (r1 + t * r2) pow 2 / N pow 2 - (v - &2) * (r2 - t * r1) pow 2 / N pow 2 =
                (&2 * (r1 + t * r2) pow 2 - (v - &2) * (r2 - t * r1) pow 2) / N pow 2`
  SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT] THEN ASM_REAL_ARITH_TAC);;

let NS_BP_KAPPA_COMPACT = prove
 (`!W k (r:real^2->real^2) (ts:real^2->real) (vs:real^2->real).
     open W /\ compact k /\ k SUBSET W /\ smooth_map_on W r /\
     smooth_map_on W (\w. lift(ts w)) /\ smooth_map_on W (\w. lift(vs w)) /\
     (!w. w IN k ==> &0 < r w$1 + ts w * r w$2 /\
                     (vs w - &2) * (r w$2 - ts w * r w$1) pow 2 <
                     &2 * (r w$1 + ts w * r w$2) pow 2)
     ==> ?kappa. &0 < kappa /\ kappa < &2 /\
                 !w. w IN k
                     ==> kappa <= r w$1 / norm(r w) + ts w * (r w$2 / norm(r w)) /\
                         (vs w - &2) * (r w$2 / norm(r w) - ts w * (r w$1 / norm(r w))) pow 2 <=
                         (&2 - kappa) * (r w$1 / norm(r w) + ts w * (r w$2 / norm(r w))) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `W' = {w:real^2 | w IN W /\ &0 < norm((r:real^2->real^2) w)}` THEN
  SUBGOAL_THEN `open (W':real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W'" THEN
    MP_TAC(ISPECL [`\w:real^2. lift(norm((r:real^2->real^2) w))`; `W:real^2->bool`]
                  NS_BP_OPEN_POSITIVE) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN k ==> &0 < norm((r:real^2->real^2) w)` ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN REWRITE_TAC[NORM_POS_LT] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2`) THEN
    ASM_REWRITE_TAC[VEC_COMPONENT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `k SUBSET (W':real^2->bool) /\ W' SUBSET W` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W'" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on W' (\w:real^2. lift((r:real^2->real^2) w$1)) /\
                smooth_map_on W' (\w:real^2. lift((r:real^2->real^2) w$2)) /\
                smooth_map_on W' (\w:real^2. lift(norm((r:real^2->real^2) w))) /\
                smooth_map_on W' (\w:real^2. lift((ts:real^2->real) w)) /\
                smooth_map_on W' (\w:real^2. lift((vs:real^2->real) w)) /\
                (!w:real^2. w IN W' ==> ~(norm((r:real^2->real^2) w) = &0))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `smooth_map_on W' (r:real^2->real^2)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_NORM THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "W'" THEN REWRITE_TAC[IN_ELIM_THM; NORM_POS_LT] THEN SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "W'" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on W' (\w:real^2. lift((r:real^2->real^2) w$1 / norm(r w) +
                                      (ts:real^2->real) w * (r w$2 / norm(r w)))) /\
    smooth_map_on W' (\w:real^2. lift(&2 * ((r:real^2->real^2) w$1 / norm(r w) +
                                            (ts:real^2->real) w * (r w$2 / norm(r w))) pow 2 -
                                      ((vs:real^2->real) w - &2) *
                                      (r w$2 / norm(r w) - ts w * (r w$1 / norm(r w))) pow 2))`
  STRIP_ASSUME_TAC THENL [NS_BP_SMOOTH_LIFT_TAC2; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN k
                 ==> &0 < (r:real^2->real^2) w$1 / norm(r w) + (ts:real^2->real) w * (r w$2 / norm(r w)) /\
                     &0 < &2 * (r w$1 / norm(r w) + ts w * (r w$2 / norm(r w))) pow 2 -
                          ((vs:real^2->real) w - &2) *
                          (r w$2 / norm(r w) - ts w * (r w$1 / norm(r w))) pow 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN MATCH_MP_TAC NS_BP_KAPPA_ALG THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\w:real^2. lift((r:real^2->real^2) w$1 / norm(r w) +
                                  (ts:real^2->real) w * (r w$2 / norm(r w)))`;
                 `k:real^2->bool`] NS_BP_CONTINUOUS_POS_LBOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LIFT_DROP] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `W':real^2->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN(X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`\w:real^2. lift(&2 * ((r:real^2->real^2) w$1 / norm(r w) +
                                        (ts:real^2->real) w * (r w$2 / norm(r w))) pow 2 -
                                  ((vs:real^2->real) w - &2) *
                                  (r w$2 / norm(r w) - ts w * (r w$1 / norm(r w))) pow 2)`;
                 `k:real^2->bool`] NS_BP_CONTINUOUS_POS_LBOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LIFT_DROP] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `W':real^2->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN(X_CHOOSE_THEN `c3:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`\w:real^2. lift((r:real^2->real^2) w$1 / norm(r w) +
                                  (ts:real^2->real) w * (r w$2 / norm(r w)))`;
                 `k:real^2->bool`] NS_BP_CONTINUOUS_BOUNDED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `W':real^2->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    REWRITE_TAC[NORM_LIFT] THEN DISCH_THEN(X_CHOOSE_TAC `B:real`)] THEN
  EXISTS_TAC `min (&1) (min c1 (c3 / (B pow 2 + &1)))` THEN
  SUBGOAL_THEN `&0 < c3 / (B pow 2 + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `B:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `B:real`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `c3:real`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `c1:real`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `g1 = (r:real^2->real^2) w$1 / norm(r w) + (ts:real^2->real) w * (r w$2 / norm(r w))` THEN
  ABBREV_TAC `gb = (r:real^2->real^2) w$2 / norm(r w) - (ts:real^2->real) w * (r w$1 / norm(r w))` THEN
  ABBREV_TAC `kap = min (&1) (min c1 (c3 / (B pow 2 + &1)))` THEN
  REPEAT DISCH_TAC THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `kap * g1 pow 2 <= c3` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c3 / (B pow 2 + &1) * g1 pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c3 / (B pow 2 + &1) * (B pow 2 + &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= y + &1`) THEN
      REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[REAL_DIV_RMUL; REAL_ARITH `&0 <= x ==> ~(x + &1 = &0)`; REAL_LE_POW_2] THEN
      REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

(* A continuous map positive at a point stays positive nearby.               *)
let NS_BP_POS_NEAR = prove
 (`!(g:real^1->real^1) W y0.
     open W /\ lift y0 IN W /\ g continuous_on W /\ &0 < drop(g(lift y0))
     ==> ?d. &0 < d /\ !y. abs(y - y0) < d ==> &0 < drop(g(lift y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^1->real^1`; `W:real^1->bool`; `{y:real^1 | &0 < drop y}`]
                CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_REWRITE_TAC[OPEN_DROP_POSITIVE; IN_ELIM_THM] THEN
  REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `lift y0`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  UNDISCH_TAC `ball(lift y0,d) SUBSET {x:real^1 | x IN W /\ &0 < drop(g x)}` THEN
  REWRITE_TAC[SUBSET; IN_BALL; IN_ELIM_THM; DIST_LIFT] THEN
  DISCH_THEN(MP_TAC o SPEC `lift y`) THEN REWRITE_TAC[DIST_LIFT] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pointwise cone condition on a stress direction r with tilt ts and     *)
(* shear vs (the kappa clause of Theorem 4.6 (iii) without margin).          *)
(* ------------------------------------------------------------------------- *)

(* ns_bp_kcond is defined in f0. *)

let NS_BP_KCOND_SCALE = prove
 (`!s ts vs (r:real^2). &0 < s ==> (ns_bp_kcond ts vs (s % r) <=> ns_bp_kcond ts vs r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_kcond; VECTOR_MUL_COMPONENT] THEN
  SUBGOAL_THEN `s * (r:real^2)$1 + ts * s * r$2 = s * (r$1 + ts * r$2) /\
                s * (r:real^2)$2 - ts * s * r$1 = s * (r$2 - ts * r$1)`
  (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  SUBGOAL_THEN `&0 < s pow 2` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_MUL_EQ] THEN
  MATCH_MP_TAC(TAUT `(b <=> c) ==> (a /\ b <=> a /\ c)`) THEN
  SUBGOAL_THEN `(vs - &2) * s pow 2 * ((r:real^2)$2 - ts * r$1) pow 2 =
                s pow 2 * ((vs - &2) * (r$2 - ts * r$1) pow 2) /\
                &2 * s pow 2 * ((r:real^2)$1 + ts * r$2) pow 2 =
                s pow 2 * (&2 * (r$1 + ts * r$2) pow 2)`
  (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ]);;

let NS_BP_KCOND_NZ = prove
 (`!ts vs (r:real^2). ns_bp_kcond ts vs r ==> ~(r = vec 0)`,
  REWRITE_TAC[ns_bp_kcond] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `&0 < (r:real^2)$1 + ts * r$2` THEN ASM_REWRITE_TAC[VEC_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_BP_KCOND_ADM = prove
 (`!Fv a bs p1 p2.
     &0 < Fv /\ ns_admissible_cone a bs p1 p2
     ==> ns_bp_kcond (--bs / a) (a + bs pow 2 / a) (vector[Fv * (p1 - a); Fv * (p2 + bs)])`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP NS_BP_ADM_T0_ALG) THEN
  REWRITE_TAC[ns_bp_kcond; VECTOR_2; REAL_ARITH `(a + b) - &2 = a + b - &2`] THEN SIMP_TAC[]);;

let NS_BP_KCOND_EDGE_A = prove
 (`!Fv a bs.
     &0 < Fv /\ &0 < a /\ &2 < a + bs pow 2 / a
     ==> ns_bp_kcond (--bs / a) (a + bs pow 2 / a) (Fv % vector[a; --bs])`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_BP_KCOND_SCALE] THEN
  REWRITE_TAC[ns_bp_kcond; VECTOR_2] THEN
  SUBGOAL_THEN `a + --bs / a * --bs = a + bs pow 2 / a /\ --bs - --bs / a * a = &0`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_MUL_RZERO] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC);;

let NS_BP_KCOND_EDGE_B = prove
 (`!vs (r:real^2). &0 < r$1 /\ r$2 = &0 ==> ns_bp_kcond (&0) vs r`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_bp_kcond; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_RID; REAL_SUB_REFL] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_MUL_RZERO] THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT; REAL_OF_NUM_LT; ARITH]);;

let NS_BP_NORMALIZE_COMPONENT = prove
 (`!(r:real^N) i. (inv(norm r) % r)$i = r$i / norm r`,
  REWRITE_TAC[VECTOR_MUL_COMPONENT; real_div] THEN REAL_ARITH_TAC);;

let NS_BP_NORM_VECTOR2 = prove
 (`!x y. norm(vector[x; y]:real^2) = sqrt(x pow 2 + y pow 2)`,
  REWRITE_TAC[vector_norm; DOT_2; VECTOR_2; REAL_POW_2]);;

let NS_BP_SL_LOG = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(log(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_LOG) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_BP_SMOOTH_LIFT_TAC3 =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_BP_SL_ADD ORELSE MATCH_MP_TAC NS_BP_SL_SUB ORELSE
          MATCH_MP_TAC NS_BP_SL_MUL ORELSE MATCH_MP_TAC NS_BP_SL_NEG ORELSE
          MATCH_MP_TAC NS_BP_SL_POW ORELSE MATCH_MP_TAC NS_BP_SL_EXP ORELSE
          MATCH_MP_TAC NS_BP_SL_DIV ORELSE MATCH_MP_TAC NS_BP_SL_SQRT ORELSE
          MATCH_MP_TAC NS_BP_SL_LOG ORELSE MATCH_MP_TAC NS_BP_SL_DROP) THEN REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_BP_SL_CONST; NS_BP_SL_COORD];;

let NS_BP_SMOOTH_UNION = prove
 (`!s t (f:real^M->real^N).
     open s /\ open t /\ smooth_map_on s f /\ smooth_map_on t f
     ==> smooth_map_on (s UNION t) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BP_SMOOTH_LOCAL THEN
  ASM_SIMP_TAC[OPEN_UNION; IN_UNION] THEN X_GEN_TAC `x:real^M` THEN STRIP_TAC THENL
   [EXISTS_TAC `s:real^M->bool`; EXISTS_TAC `t:real^M->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_UNION]);;

(* Logarithmic collar coordinates (log(X / x0), eta) and (log(x0 / X), eta). *)
let NS_BP_LOGCOORD_SMOOTH = prove
 (`!x0. &0 < x0
        ==> smooth_map_on {w:real^2 | w$1 > &0}
              (\w. vector[log(w$1 / x0); w$2]:real^2) /\
            smooth_map_on {w:real^2 | w$1 > &0}
              (\w. vector[log(x0 / w$1); w$2]:real^2)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | w$1 > &0} /\ ~(x0 = &0) /\
                (!w:real^2. w IN {w:real^2 | w$1 > &0} ==> ~(x0 = &0)) /\
                (!w:real^2. w IN {w:real^2 | w$1 > &0} ==> ~(w$1 = &0)) /\
                (!w:real^2. w IN {w:real^2 | w$1 > &0} ==> &0 < w$1 / x0) /\
                (!w:real^2. w IN {w:real^2 | w$1 > &0} ==> &0 < x0 / w$1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM; real_gt] THEN REPEAT STRIP_TAC THEN
    TRY(MATCH_MP_TAC REAL_LT_DIV) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_BP_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[] THEN
  NS_BP_SMOOTH_LIFT_TAC3);;
let NS_BP_KAPPA_MONO = prove
 (`!k k' A B. k' <= k /\ k <= A /\ B <= (&2 - k) * A pow 2
              ==> k' <= A /\ B <= (&2 - k') * A pow 2`,
  REPEAT STRIP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 - k) * A pow 2` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The explicit flat weight ns_flatw and the edge distance ns_delta.         *)
(* ------------------------------------------------------------------------- *)

let NS_BP_EXPW_MONO = prove
 (`!c y y0. &0 <= c /\ &0 < y0 /\ y0 <= y
            ==> exp(--(c / y0 pow 2)) <= exp(--(c / y pow 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]);;

let NS_BP_EXPW_LE1 = prove
 (`!c y. &0 <= c ==> exp(--(c / y pow 2)) <= &1`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[REAL_LE_POW_2]);;

let NS_BP_LOG_RATIO = prove
 (`!x y. &0 < x /\ &0 < y ==> (&0 < log(x / y) <=> y < x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[REAL_NOT_LT] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM LOG_1] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_MUL_LID];
    DISCH_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]]);;

let NS_BP_FLATW_EQ = prove
 (`!aa ab Xa Xb X.
     Xa < X /\ X < Xb
     ==> ns_flatw aa ab Xa Xb X =
         exp(--(aa / log(X / Xa) pow 2)) * exp(--(ab / log(Xb / X) pow 2))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_flatw; GSYM REAL_EXP_ADD] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_BP_FLATW_FACTOR = prove
 (`!aa ab Xa Xb X.
     &0 < Xa /\ Xa < Xb /\ &0 < X
     ==> ns_flatw aa ab Xa Xb X =
         ns_bp_flatw aa (log(X / Xa)) * ns_bp_flatw ab (log(Xb / X))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Xb` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`X:real`; `Xa:real`] NS_BP_LOG_RATIO) THEN
  MP_TAC(SPECL [`Xb:real`; `X:real`] NS_BP_LOG_RATIO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ns_flatw; ns_bp_flatw] THEN
  ASM_CASES_TAC `Xa < X /\ X < Xb` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~(log(X / Xa) <= &0) /\ ~(log(Xb / X) <= &0)` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_NOT_LE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[DE_MORGAN_THM; REAL_NOT_LT]) THENL
     [SUBGOAL_THEN `log(X / Xa) <= &0` (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN
      REWRITE_TAC[GSYM REAL_NOT_LT] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `log(Xb / X) <= &0` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
      REWRITE_TAC[GSYM REAL_NOT_LT] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]]);;

let NS_BP_FLATW_SMOOTH2 = prove
 (`!aa ab Xa Xb. &0 < aa /\ &0 < ab /\ &0 < Xa /\ Xa < Xb
                 ==> smooth_map_on (:real^1) (lift o ns_flatw aa ab Xa Xb o drop)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(:real^1) = {x | &0 < drop x} UNION {x | drop x < Xa}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_UNION; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `open {x:real^1 | &0 < drop x} /\ open {x:real^1 | drop x < Xa}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[OPEN_DROP_POSITIVE] THEN REWRITE_TAC[drop; OPEN_HALFSPACE_COMPONENT_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `(!x:real^1. x IN {x | &0 < drop x} ==> &0 < drop x / Xa) /\
                (!x:real^1. x IN {x | &0 < drop x} ==> &0 < Xb / drop x) /\
                (!x:real^1. x IN {x | &0 < drop x} ==> ~(drop x = &0)) /\ ~(Xa = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    TRY(MATCH_MP_TAC REAL_LT_DIV) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_BP_SMOOTH_UNION THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\x:real^1. lift(ns_bp_flatw aa (log(drop x / Xa)) *
                                ns_bp_flatw ab (log(Xb / drop x)))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; o_THM] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC NS_BP_FLATW_FACTOR THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_BP_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\x:real^1. lift(ns_bp_flatw aa (log(drop x / Xa)))) =
                    (lift o ns_bp_flatw aa o drop) o (\x. lift(log(drop x / Xa)))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC];
      SUBGOAL_THEN `(\x:real^1. lift(ns_bp_flatw ab (log(Xb / drop x)))) =
                    (lift o ns_bp_flatw ab o drop) o (\x. lift(log(Xb / drop x)))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC]] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
    ASM_SIMP_TAC[OPEN_UNIV; SUBSET_UNIV; NS_BP_FLATW_SMOOTH] THEN
    NS_BP_SMOOTH_LIFT_TAC3 THEN ASM_REWRITE_TAC[ETA_AX] THEN
    REWRITE_TAC[LIFT_DROP; ETA_AX; SMOOTH_MAP_ON_ID];
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\x:real^1. lift(&0)` THEN
    ASM_REWRITE_TAC[NS_BP_SL_CONST; IN_ELIM_THM; o_THM] THEN REPEAT STRIP_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[ns_flatw] THEN COND_CASES_TAC THEN
    ASM_REAL_ARITH_TAC]);;

let NS_BP_DELTA_BOUNDS = prove
 (`!Xa Xb X. &0 < Xa /\ Xa < X /\ X < Xb
             ==> &0 < ns_delta Xa Xb X /\ ns_delta Xa Xb X <= &1 /\
                 ns_delta Xa Xb X <= log(X / Xa) /\ ns_delta Xa Xb X <= log(Xb / X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:real`; `Xa:real`] NS_BP_LOG_RATIO) THEN
  MP_TAC(SPECL [`Xb:real`; `X:real`] NS_BP_LOG_RATIO) THEN
  SUBGOAL_THEN `&0 < X /\ &0 < Xb` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_delta] THEN REAL_ARITH_TAC);;

let NS_BP_RPOW_NEG_ANTI = prove
 (`!x y m. &0 < x /\ x <= y ==> y rpow (--(&m)) <= x rpow (--(&m))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_LE2 THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POS]);;

let NS_BP_RPOW_NEG_MONO = prove
 (`!x m1 m2. &0 < x /\ x <= &1 /\ m1 <= m2 ==> x rpow (--(&m1)) <= x rpow (--(&m2))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RPOW_MONO_INV THEN
  ASM_REWRITE_TAC[REAL_LE_NEG2; REAL_OF_NUM_LE]);;

let NS_BP_RPOW_NEG_GE1 = prove
 (`!x m. &0 < x /\ x <= &1 ==> &1 <= x rpow (--(&m))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`x:real`; `0`; `m:num`] NS_BP_RPOW_NEG_MONO) THEN
  ASM_REWRITE_TAC[LE_0; REAL_NEG_0; RPOW_0]);;

let NS_BP_DELTA_RPOW = prove
 (`!d m. &0 < d ==> d rpow (--(&m)) = inv(d) pow m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_INV]);;

let NS_BP_FLATW_BOUNDS = prove
 (`!aa ab Xa Xb X.
     &0 <= aa /\ &0 <= ab /\ Xa < X /\ X < Xb
     ==> &0 < ns_flatw aa ab Xa Xb X /\
         ns_flatw aa ab Xa Xb X <= exp(--(aa / log(X / Xa) pow 2)) /\
         ns_flatw aa ab Xa Xb X <= exp(--(ab / log(Xb / X) pow 2)) /\
         ns_flatw aa ab Xa Xb X <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[NS_BP_FLATW_EQ] THEN
  MP_TAC(SPECL [`aa:real`; `log(X / Xa)`] NS_BP_EXPW_LE1) THEN
  MP_TAC(SPECL [`ab:real`; `log(Xb / X)`] NS_BP_EXPW_LE1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `--(aa / log(X / Xa) pow 2)` REAL_EXP_POS_LT) THEN
  MP_TAC(SPEC `--(ab / log(Xb / X) pow 2)` REAL_EXP_POS_LT) THEN
  REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let NS_BP_FLATW_LOWER = prove
 (`!aa ab Xa Xb X ya0 yb0.
     &0 <= aa /\ &0 <= ab /\ &0 < Xa /\ Xa < X /\ X < Xb /\
     &0 < ya0 /\ ya0 <= log(X / Xa) /\ &0 < yb0 /\ yb0 <= log(Xb / X)
     ==> exp(--(aa / ya0 pow 2)) * exp(--(ab / yb0 pow 2)) <= ns_flatw aa ab Xa Xb X`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_BP_FLATW_EQ] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_BP_EXPW_MONO THEN ASM_REWRITE_TAC[]);;

let NS_BP_DELTA_POW = prove
 (`!Xa Xb X m m1.
     &0 < Xa /\ Xa < X /\ X < Xb /\ m1 <= m
     ==> &1 <= inv(ns_delta Xa Xb X) pow m /\
         log(X / Xa) rpow (--(&m1)) <= inv(ns_delta Xa Xb X) pow m /\
         log(Xb / X) rpow (--(&m1)) <= inv(ns_delta Xa Xb X) pow m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Xa:real`; `Xb:real`; `X:real`] NS_BP_DELTA_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `d = ns_delta Xa Xb X` THEN
  SUBGOAL_THEN `inv(d) pow m = d rpow (--(&m))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[NS_BP_DELTA_RPOW]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_BP_RPOW_NEG_GE1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `d rpow (--(&m1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_BP_RPOW_NEG_ANTI THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_BP_RPOW_NEG_MONO THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `d rpow (--(&m1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_BP_RPOW_NEG_ANTI THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_BP_RPOW_NEG_MONO THEN ASM_REWRITE_TAC[]]]);;

(* Elementary combinations for the weighted derivative bounds.               *)
let NS_BP_COLLAR_BOUND = prove
 (`!N C0 e r z D k.
     &0 < k /\ &0 <= e /\ &0 <= r /\ N <= C0 * e * r /\ k * e <= z /\ r <= D
     ==> N <= (abs C0 / k) * z * D`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs C0 * e * r` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C0 * e * r` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(abs C0 / k) * z * D = abs C0 * (z / k) * D` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let NS_BP_MID_BOUND = prove
 (`!N B zm z D. N <= B /\ &0 < zm /\ zm <= z /\ &1 <= D ==> N <= (abs B / zm) * z * D`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs B` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(abs B / zm) * zm * &1` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_MUL_RID; REAL_LE_REFL];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]);;

let NS_BP_SUM3_BOUND = prove
 (`!a b c z D. &0 <= a /\ &0 <= b /\ &0 <= c /\ &0 <= z /\ &0 <= D
               ==> a * z * D <= (a + b + c) * z * D /\
                   b * z * D <= (a + b + c) * z * D /\
                   c * z * D <= (a + b + c) * z * D`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LE_MUL] THEN ASM_REAL_ARITH_TAC);;

let NS_BP_LOG_DIV_MONO = prove
 (`!a x y. &0 < a /\ &0 < x /\ x <= y
           ==> log(x / a) <= log(y / a) /\ log(a / y) <= log(a / x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_DIV2_EQ] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV2]);;

(* ------------------------------------------------------------------------- *)
(* Agreement on a closed region: maps differentiable at a point of a         *)
(* nondegenerate box and equal on the box have equal partial derivatives    *)
(* there (one-sided agreement suffices: eta = +-1, X at the right end).      *)
(* ------------------------------------------------------------------------- *)

let NS_BP_PD_BOX_AGREE = prove
 (`!(f:real^M->real^N) g x a b i.
     (!k. 1 <= k /\ k <= dimindex(:M) ==> a$k < b$k) /\ x IN interval[a,b] /\
     (!y. y IN interval[a,b] ==> f y = g y) /\
     f differentiable (at x) /\ g differentiable (at x)
     ==> partial_derivative i f x = partial_derivative i g x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative] THEN AP_THM_TAC THEN
  MATCH_MP_TAC FRECHET_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL THEN
  MAP_EVERY EXISTS_TAC [`f:real^M->real^N`; `x:real^M`; `a:real^M`; `b:real^M`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`g:real^M->real^N`; `&1`] THEN
    ASM_SIMP_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]]);;

let NS_BP_IN_BOX2 = prove
 (`!a1 a2 b1 b2 (y:real^2).
     y IN interval[vector[a1;a2],vector[b1;b2]] <=>
     a1 <= y$1 /\ y$1 <= b1 /\ a2 <= y$2 /\ y$2 <= b2`,
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN CONV_TAC TAUT);;

let NS_BP_LOCAL_PV_CLOSED = prove
 (`!(f:real^2->real^1) g c x eta.
     (!w:real^2. &0 <= w$1 /\ w$1 <= c /\ abs(w$2) <= &1 ==> f w = g w) /\
     &0 < x /\ x <= c /\ abs eta <= &1 /\
     f differentiable (at (vector[x;eta])) /\ g differentiable (at (vector[x;eta]))
     ==> ns_pv f x eta = ns_pv g x eta /\ ns_pX f x eta = ns_pX g x eta /\
         ns_peta f x eta = ns_peta g x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (f:real^2->real^1) (vector[x;eta]) =
                    partial_derivative i (g:real^2->real^1) (vector[x;eta])`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_BP_PD_BOX_AGREE THEN
    MAP_EVERY EXISTS_TAC [`vector[x / &2; -- &1]:real^2`; `vector[x; &1]:real^2`] THEN
    ASM_REWRITE_TAC[NS_BP_IN_BOX2; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pv; ns_pX; ns_peta] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC);;

(* The moment form (4.16) is determined by the pair on [0, c] x [-1, 1].    *)
let NS_BP_LOCAL_MOMENT_FORM_CLOSED = prove
 (`!h (F1:real^2->real^1) (U1:real^2->real^1) F2 U2 (Pax:real->real) c X eta V.
     (!w:real^2. &0 <= w$1 /\ w$1 <= c /\ abs(w$2) <= &1 ==> F1 w = F2 w /\ U1 w = U2 w) /\
     &0 < X /\ X <= c /\ abs eta <= &1 /\ open V /\ vector[X;eta] IN V /\
     smooth_map_on V F1 /\ smooth_map_on V U1 /\ smooth_map_on V F2 /\ smooth_map_on V U2 /\
     smooth_map_on V (ns_bp_mmap (ns_momM U1)) /\ smooth_map_on V (ns_bp_mmap (ns_momI F1)) /\
     smooth_map_on V (ns_bp_mmap (ns_momJ F1 U1)) /\ smooth_map_on V (ns_bp_mmap (ns_momS F1 U1)) /\
     smooth_map_on V (ns_bp_mmap (ns_momCp F1)) /\
     smooth_map_on V (ns_bp_mmap (ns_momM U2)) /\ smooth_map_on V (ns_bp_mmap (ns_momI F2)) /\
     smooth_map_on V (ns_bp_mmap (ns_momJ F2 U2)) /\ smooth_map_on V (ns_bp_mmap (ns_momS F2 U2)) /\
     smooth_map_on V (ns_bp_mmap (ns_momCp F2)) /\
     smooth_map_on V (\w:real^2. lift(Pax(w$2)))
     ==> ns_momM U1 X eta = ns_momM U2 X eta /\
         ns_momI F1 X eta = ns_momI F2 X eta /\
         ns_momJ F1 U1 X eta = ns_momJ F2 U2 X eta /\
         ns_momS F1 U1 X eta = ns_momS F2 U2 X eta /\
         ns_momCp F1 X eta = ns_momCp F2 X eta /\
         ns_bp_V0m h U1 X eta = ns_bp_V0m h U2 X eta /\
         ns_bp_Qm h F1 U1 X eta = ns_bp_Qm h F2 U2 X eta /\
         ns_bp_Nm h F1 U1 (ns_bp_press Pax F1) X eta = ns_bp_Nm h F2 U2 (ns_bp_press Pax F2) X eta /\
         ns_bp_ps1m h F1 U1 X eta = ns_bp_ps1m h F2 U2 X eta /\
         ns_bp_ps2m h F1 U1 (ns_bp_press Pax F1) X eta =
         ns_bp_ps2m h F2 U2 (ns_bp_press Pax F2) X eta /\
         ns_profa F1 X eta = ns_profa F2 X eta /\
         ns_profbs F1 U1 X eta = ns_profbs F2 U2 X eta /\
         ns_bp_T0thm h F1 U1 X eta = ns_bp_T0thm h F2 U2 X eta /\
         ns_bp_T0zm h F1 U1 (ns_bp_press Pax F1) X eta =
         ns_bp_T0zm h F2 U2 (ns_bp_press Pax F2) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x e. &0 <= x /\ x <= c /\ abs e <= &1
          ==> ns_momM (U1:real^2->real^1) x e = ns_momM U2 x e /\
              ns_momI (F1:real^2->real^1) x e = ns_momI F2 x e /\
              ns_momJ F1 U1 x e = ns_momJ F2 U2 x e /\
              ns_momS F1 U1 x e = ns_momS F2 U2 x e /\
              ns_momCp F1 x e = ns_momCp F2 x e`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    (SUBGOAL_THEN `(F1:real^2->real^1) (vector[t;e]) = (F2:real^2->real^1) (vector[t;e]) /\
                   (U1:real^2->real^1) (vector[t;e]) = (U2:real^2->real^1) (vector[t;e])`
     STRIP_ASSUME_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC;
       ASM_REWRITE_TAC[ns_pv; ns_profH; ns_profE]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m1 m2:real->real->real.
      (!x e. &0 <= x /\ x <= c /\ abs e <= &1 ==> m1 x e = m2 x e) /\
      smooth_map_on V (ns_bp_mmap m1) /\ smooth_map_on V (ns_bp_mmap m2)
      ==> ns_bp_deta m1 X eta = ns_bp_deta m2 X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_deta] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_BP_PD_BOX_AGREE THEN
    MAP_EVERY EXISTS_TAC [`vector[X / &2; -- &1]:real^2`; `vector[X; &1]:real^2`] THEN
    ASM_REWRITE_TAC[NS_BP_IN_BOX2; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THENL
     [X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN REWRITE_TAC[ns_bp_mmap] THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (ns_bp_press Pax (F1:real^2->real^1)) /\
                smooth_map_on V (ns_bp_press Pax (F2:real^2->real^1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_press] THEN CONJ_TAC THEN MATCH_MP_TAC NS_BP_SL_ADD THEN
    ASM_REWRITE_TAC[] THENL
     [UNDISCH_TAC `smooth_map_on V (ns_bp_mmap (ns_momCp (F1:real^2->real^1)))`;
      UNDISCH_TAC `smooth_map_on V (ns_bp_mmap (ns_momCp (F2:real^2->real^1)))`] THEN
    REWRITE_TAC[ns_bp_mmap];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. &0 <= w$1 /\ w$1 <= c /\ abs(w$2) <= &1
               ==> ns_bp_press Pax F1 w = ns_bp_press Pax F2 w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_press] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!g:real^2->real^1. smooth_map_on V g ==> g differentiable (at (vector[X;eta]))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_bp_press Pax (F1:real^2->real^1)`; `ns_bp_press Pax (F2:real^2->real^1)`;
                 `c:real`; `X:real`; `eta:real`] NS_BP_LOCAL_PV_CLOSED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`F1:real^2->real^1`; `F2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_BP_LOCAL_PV_CLOSED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_BP_LOCAL_PV_CLOSED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ns_bp_deta (ns_momM (U1:real^2->real^1)) X eta = ns_bp_deta (ns_momM U2) X eta /\
    ns_bp_deta (ns_momI (F1:real^2->real^1)) X eta = ns_bp_deta (ns_momI F2) X eta /\
    ns_bp_deta (ns_momJ F1 U1) X eta = ns_bp_deta (ns_momJ F2 U2) X eta /\
    ns_bp_deta (ns_momS F1 U1) X eta = ns_bp_deta (ns_momS F2 U2) X eta`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ns_bp_V0m; ns_bp_Qm; ns_bp_Nm; ns_bp_Wm; ns_bp_ps1m; ns_bp_ps2m;
               ns_profa; ns_profbs; ns_bp_T0thm; ns_bp_T0zm; ns_profE; ns_profH]);;

(* ------------------------------------------------------------------------- *)
(* Step 1 of the proof of Theorem 4.6: joining two profile maps by a smooth  *)
(* cutoff in X (f for X <= a, g for X >= b).                                  *)
(* ------------------------------------------------------------------------- *)

(* ns_bp_join is defined in f0. *)

let NS_BP_SMOOTH_SCALE = prove
 (`!s (c:real^M->real) (f:real^M->real^N).
     open s /\ smooth_map_on s (\x. lift(c x)) /\ smooth_map_on s f
     ==> smooth_map_on s (\x. c x % f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x y:real^N. drop x % y`; `\x:real^M. lift(c x)`;
                 `f:real^M->real^N`] SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
  ASM_REWRITE_TAC[BILINEAR_DROP_MUL; LIFT_DROP; ETA_AX]);;

let NS_BP_JOIN_PROPS = prove
 (`!a b (f:real^2->real^1) g.
     a < b
     ==> (!w. w$1 <= a ==> ns_bp_join a b f g w = f w) /\
         (!w. b <= w$1 ==> ns_bp_join a b f g w = g w) /\
         (!w. f w = g w ==> ns_bp_join a b f g w = f w)`,
  REWRITE_TAC[ns_bp_join] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NS_BP_CUT_1; NS_BP_CUT_0] THEN VECTOR_ARITH_TAC);;

let NS_BP_JOIN_SMOOTH = prove
 (`!a b (f:real^2->real^1) g s.
     open s /\ smooth_map_on s f /\ smooth_map_on s g
     ==> smooth_map_on s (ns_bp_join a b f g)`,
  REWRITE_TAC[ns_bp_join] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_BP_SMOOTH_SCALE THEN ASM_SIMP_TAC[NS_BP_CUT_SMOOTH] THEN
  MATCH_MP_TAC NS_BP_SL_SUB THEN ASM_SIMP_TAC[NS_BP_CUT_SMOOTH; NS_BP_SL_CONST]);;

(* The joined map is smooth on an open set around a closed half strip       *)
(* X >= -d0, when f is smooth around [0, X3] x [-1,1] and g around          *)
(* (0, oo) x [-1, 1].                                                         *)
let NS_BP_JOIN_DOMAIN = prove
 (`!(f:real^2->real^1) g a b Vf Vg X3.
     &0 < a /\ a < b /\ b < X3 /\
     open Vf /\ ns_bp_cstrip (&0) X3 SUBSET Vf /\ smooth_map_on Vf f /\
     open Vg /\ {w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET Vg /\ smooth_map_on Vg g
     ==> ?d0 W. &0 < d0 /\ open W /\ ns_bp_chalf (--d0) SUBSET W /\
                smooth_map_on W (ns_bp_join a b f g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_cstrip (&0) X3`; `Vf:real^2->bool`] NS_BP_THICKEN) THEN
  ASM_REWRITE_TAC[NS_BP_CSTRIP_COMPACT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / &2` THEN
  EXISTS_TAC `((Vf INTER {w:real^2 | w$1 < a}) UNION (Vf INTER Vg)) UNION
              (Vg INTER {w:real^2 | w$1 > b})` THEN
  SUBGOAL_THEN `open (Vf INTER {w:real^2 | w$1 < a}) /\ open (Vf INTER (Vg:real^2->bool)) /\
                open (Vg INTER {w:real^2 | w$1 > b})` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC OPEN_INTER THEN
    ASM_REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[OPEN_UNION] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_bp_chalf; SUBSET; IN_UNION; IN_INTER; IN_ELIM_THM; real_gt] THEN
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(w:real^2)$1 < a` THENL
     [DISJ1_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `&0 <= (w:real^2)$1` THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `ns_bp_cstrip`)) (concl th) && not (is_forall(concl th)))) THEN
        REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `vector[&0; (w:real^2)$2]:real^2` THEN
        REWRITE_TAC[NS_BP_IN_CSTRIP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[dist] THEN MATCH_MP_TAC REAL_LET_TRANS THEN
        EXISTS_TAC `sum(1..dimindex(:2)) (\i. abs((vector[&0; (w:real^2)$2] - w:real^2)$i))` THEN
        REWRITE_TAC[NORM_LE_L1] THEN
        REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_CASES_TAC `(w:real^2)$1 <= b` THENL
     [DISJ1_TAC THEN DISJ2_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `ns_bp_cstrip`)) (concl th) && not (is_forall(concl th)))) THEN
        REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `Vg:real^2->bool`)) (concl th) &&
          can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th))) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC];
      DISJ2_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `Vg:real^2->bool`)) (concl th) &&
          can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th))) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    MATCH_MP_TAC NS_BP_SMOOTH_UNION THEN ASM_SIMP_TAC[OPEN_UNION] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_BP_SMOOTH_UNION THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `f:real^2->real^1` THEN
        ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
          MP_TAC(ISPECL [`a:real`; `b:real`; `f:real^2->real^1`; `g:real^2->real^1`]
                        NS_BP_JOIN_PROPS) THEN
          ASM_SIMP_TAC[REAL_LT_IMP_LE];
          MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Vf:real^2->bool` THEN
          ASM_REWRITE_TAC[INTER_SUBSET]];
        MATCH_MP_TAC NS_BP_JOIN_SMOOTH THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THENL
         [EXISTS_TAC `Vf:real^2->bool`; EXISTS_TAC `Vg:real^2->bool`] THEN
        ASM_REWRITE_TAC[INTER_SUBSET]];
      MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `g:real^2->real^1` THEN
      ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; real_gt] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL [`a:real`; `b:real`; `f:real^2->real^1`; `g:real^2->real^1`]
                      NS_BP_JOIN_PROPS) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Vg:real^2->bool` THEN
        ASM_REWRITE_TAC[INTER_SUBSET]]]]);;

(* ------------------------------------------------------------------------- *)
(* The gap map Psi (4.35): equivalence with the admissible cone and          *)
(* stability of a positive lower bound under small perturbations.            *)
(* ------------------------------------------------------------------------- *)

let NS_BP_PSI_ADM = prove
 (`!a b p1 p2.
     (!i. 1 <= i /\ i <= 4 ==> &0 < (ns_bp_Psi a b p1 p2)$i) <=> ns_admissible_cone a b p1 p2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_4; ns_bp_Psi; VECTOR_4; NS_CONE_ADMISSIBLE_GAP] THEN
  ASM_CASES_TAC `&0 < a` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p1 + --b / a * p2 = p1 - b / a * p2 /\ p2 - --b / a * p1 = p2 + b / a * p1 /\
                p1 + --b / a * p2 - (a + b pow 2 / a) = p1 - b / a * p2 - (a + b pow 2 / a)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[real_div; REAL_MUL_LNEG] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_LT; REAL_ARITH `(a + b) - &2 = a + b - &2`] THEN
  REWRITE_TAC[REAL_ARITH `&0 < &2 * x - y <=> y < &2 * x`]);;

let NS_BP_PSI_SMOOTH = prove
 (`!i. 1 <= i /\ i <= 4
       ==> smooth_map_on {x:real^4 | &0 < x$1}
             (\x. lift((ns_bp_Psi (x$1) (x$2) (x$3) (x$4))$i))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {x:real^4 | &0 < x$1} /\
                (!x:real^4. x IN {x:real^4 | &0 < x$1} ==> ~(x$1 = &0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_bp_Psi; VECTOR_4] THEN NS_BP_SMOOTH_LIFT_TAC2);;

let NS_BP_PSI_STABLE_I = prove
 (`!K mu i. compact K /\ &0 < mu /\ 1 <= i /\ i <= 4 /\
            (!x:real^4 j. x IN K /\ 1 <= j /\ j <= 4 ==> mu <= (ns_bp_Psi (x$1) (x$2) (x$3) (x$4))$j)
            ==> ?d. &0 < d /\
                    !x y:real^4. x IN K /\ norm(y - x) < d
                                 ==> mu / &2 <= (ns_bp_Psi (y$1) (y$2) (y$3) (y$4))$i`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K' = {x + y:real^4 | x IN K /\ y IN cball(vec 0, mu / &2)}` THEN
  SUBGOAL_THEN `compact (K':real^4->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "K'" THEN MATCH_MP_TAC COMPACT_SUMS THEN ASM_REWRITE_TAC[COMPACT_CBALL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:real^4. x IN K /\ norm(y - x) <= mu / &2 ==> y IN K'` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "K'" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`x:real^4`; `y - x:real^4`] THEN
    ASM_REWRITE_TAC[IN_CBALL_0] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `K' SUBSET {x:real^4 | &0 < x$1}` ASSUME_TAC THENL
   [EXPAND_TAC "K'" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `z:real^4` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real^4` (X_CHOOSE_THEN `y:real^4` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:real^4`; `1`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_bp_Psi`)) (concl th))) THEN
    ASM_REWRITE_TAC[ns_bp_Psi; VECTOR_4; ARITH] THEN
    MP_TAC(ISPECL [`y:real^4`; `1`] COMPONENT_LE_NORM) THEN
    ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^4. lift((ns_bp_Psi (x$1) (x$2) (x$3) (x$4))$i)`; `K':real^4->bool`]
                COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{x:real^4 | &0 < x$1}` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC NS_BP_PSI_SMOOTH THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[uniformly_continuous_on] THEN DISCH_THEN(MP_TAC o SPEC `mu / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `min e (mu / &2)` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:real^4) IN K' /\ (y:real^4) IN K'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
     [EXISTS_TAC `x:real^4` THEN ASM_REWRITE_TAC[VECTOR_SUB_REFL; NORM_0] THEN
      ASM_REAL_ARITH_TAC;
      EXISTS_TAC `x:real^4` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real^4`; `y:real^4`]) THEN
  ASM_REWRITE_TAC[DIST_LIFT; dist] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real^4`; `i:num`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `ns_bp_Psi`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_BP_PSI_STABLE = prove
 (`!K mu. compact K /\ &0 < mu /\
          (!x:real^4 j. x IN K /\ 1 <= j /\ j <= 4 ==> mu <= (ns_bp_Psi (x$1) (x$2) (x$3) (x$4))$j)
          ==> ?d. &0 < d /\
                  !x y:real^4. x IN K /\ norm(y - x) < d
                               ==> ns_admissible_cone (y$1) (y$2) (y$3) (y$4)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun i -> MP_TAC(SPECL [`K:real^4->bool`; `mu:real`; i] NS_BP_PSI_STABLE_I))
            [`1`; `2`; `3`; `4`] THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `d4:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d3:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (min d1 d2) (min d3 d4)` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NS_BP_PSI_ADM; FORALL_4] THEN
  REPEAT CONJ_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < mu / &2 /\ mu / &2 <= x ==> &0 < x`) THEN
  (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `x:real^4` THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Moment maps of a pair smooth around a closed half strip X >= -d0.         *)
(* ------------------------------------------------------------------------- *)

let NS_BP_HALF_BOXES = prove
 (`!(Fp:real^2->real^1) (U:real^2->real^1) W d0.
     &0 < d0 /\ open W /\ ns_bp_chalf (--d0) SUBSET W /\
     smooth_map_on W Fp /\ smooth_map_on W U /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv Fp X eta)
     ==> !R. &0 < R
             ==> ?V. open V /\ ns_bp_star V /\ ns_bp_cstrip (&0) R SUBSET V /\
                     (!w. w IN V ==> &0 < drop(Fp w)) /\
                     smooth_map_on V Fp /\ smooth_map_on V U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `R:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Fp:real^2->real^1`; `W:real^2->bool`] NS_BP_OPEN_POSITIVE) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{w | w IN W /\ &0 < drop((Fp:real^2->real^1) w)}`; `&0`; `R + &1`]
                NS_BP_CSTRIP_BOX) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        check (fun th -> can (find_term (aconv `ns_bp_chalf (--d0)`)) (concl th))) THEN
      UNDISCH_TAC `w IN ns_bp_cstrip (&0) (R + &1)` THEN
      REWRITE_TAC[ns_bp_cstrip; ns_bp_chalf; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `w IN ns_bp_cstrip (&0) (R + &1)` THEN
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o
        check (fun th -> can (find_term (aconv `&0 < ns_pv (Fp:real^2->real^1) X eta`))
                             (concl th))) THEN
      ASM_REWRITE_TAC[ns_pv; NS_BP_VECTOR2_ETA]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ns_bp_box (&0 - e) (R + &1) (&1 + e)` THEN
  REWRITE_TAC[NS_BP_BOX_OPEN] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_BP_BOX_STAR THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; ns_bp_cstrip; ns_bp_box; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    UNDISCH_TAC `ns_bp_box (&0 - e) (R + &1) (&1 + e) SUBSET
                 {w | w IN W /\ &0 < drop((Fp:real^2->real^1) w)}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_bp_box (&0 - e) (R + &1) (&1 + e) SUBSET
                 {w | w IN W /\ &0 < drop((Fp:real^2->real^1) w)}` THEN SET_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_bp_box (&0 - e) (R + &1) (&1 + e) SUBSET
                 {w | w IN W /\ &0 < drop((Fp:real^2->real^1) w)}` THEN SET_TAC[]]);;

let NS_BP_SMOOTH_ON_UNIONS = prove
 (`!(g:real^2->real^1) (VV:real->real^2->bool) TT.
     (!R. &0 < R ==> open(VV R) /\ smooth_map_on (VV R INTER {w:real^2 | &0 < w$1}) g) /\
     open TT
     ==> smooth_map_on (UNIONS {VV R INTER {w:real^2 | &0 < w$1} | &0 < R} INTER TT) g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BP_SMOOTH_LOCAL THEN
  SUBGOAL_THEN `!R. &0 < R ==> open((VV:real->real^2->bool) R INTER {w:real^2 | &0 < w$1})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC OPEN_UNIONS THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^2` THEN
  REWRITE_TAC[IN_INTER; IN_UNIONS; EXISTS_IN_GSPEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  EXISTS_TAC `((VV:real->real^2->bool) R INTER {w:real^2 | &0 < w$1}) INTER TT` THEN
  ASM_SIMP_TAC[OPEN_INTER; IN_INTER] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_UNIONS; EXISTS_IN_GSPEC] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `(VV:real->real^2->bool) R INTER {w:real^2 | &0 < w$1}` THEN
    ASM_SIMP_TAC[INTER_SUBSET]]);;

let NS_BP_MOM_SMOOTH_HALF = prove
 (`!(Fp:real^2->real^1) (U:real^2->real^1) W d0.
     &0 < d0 /\ open W /\ ns_bp_chalf (--d0) SUBSET W /\
     smooth_map_on W Fp /\ smooth_map_on W U /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv Fp X eta)
     ==> ?V. open V /\ {w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET V /\
             V SUBSET {w:real^2 | &0 < w$1} /\ (!w. w IN V ==> &0 < drop(Fp w)) /\
             smooth_map_on V Fp /\ smooth_map_on V U /\
             smooth_map_on V (ns_bp_mmap (ns_momM U)) /\
             smooth_map_on V (ns_bp_mmap (ns_momI Fp)) /\
             smooth_map_on V (ns_bp_mmap (ns_momJ Fp U)) /\
             smooth_map_on V (ns_bp_mmap (ns_momS Fp U)) /\
             smooth_map_on V (ns_bp_mmap (ns_momCp Fp))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_HALF_BOXES) THEN
  DISCH_THEN(X_CHOOSE_TAC `VV:real->real^2->bool` o
             REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  ABBREV_TAC `V = UNIONS {VV R INTER {w:real^2 | &0 < w$1} | &0 < R}` THEN
  EXISTS_TAC `V INTER (:real^2)` THEN
  SUBGOAL_THEN `open (V:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN MATCH_MP_TAC OPEN_UNIONS THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> ?R. &0 < R /\ w IN VV R /\ &0 < w$1` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC; IN_INTER; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[OPEN_INTER; OPEN_UNIV] THEN REWRITE_TAC[INTER_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    EXPAND_TAC "V" THEN REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC; IN_INTER; IN_ELIM_THM] THEN
    EXISTS_TAC `(w:real^2)$1 + &1` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(w:real^2)$1 + &1` o
      check (fun th -> can (find_term (aconv `VV:real->real^2->bool`)) (concl th) &&
                       is_forall(concl th) && not (can (find_term (aconv `V:real^2->bool`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[SET_RULE `V:real^2->bool = V INTER (:real^2)`] THEN
  EXPAND_TAC "V" THEN MATCH_MP_TAC NS_BP_SMOOTH_ON_UNIONS THEN REWRITE_TAC[OPEN_UNIV] THEN
  X_GEN_TAC `R:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `R:real` o check (fun th -> is_forall(concl th) &&
    can (find_term (aconv `VV:real->real^2->bool`)) (concl th) &&
    not (can (find_term (aconv `V:real^2->bool`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(VV:real->real^2->bool) R`; `Fp:real^2->real^1`; `U:real^2->real^1`]
                NS_BP_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(VV:real->real^2->bool) R` THEN
  ASM_REWRITE_TAC[INTER_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Stability of the moment-form ps (Lemma 4.4 (ii) with k = 0), in a form    *)
(* with the constant fixed by a reference pair.                              *)
(* ------------------------------------------------------------------------- *)

let NS_BP_REPL01 = prove
 (`!r. r <= 1 ==> REPLICATE r 2 = [] \/ REPLICATE r 2 = [2]`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `r = 0 \/ r = 1` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[REPLICATE; num_CONV `1`]);;

let NS_BP_IP_BOUND01 = prove
 (`!(g:real^2->real^1) v k.
     open v /\ smooth_map_on v g /\ compact k /\ k SUBSET v
     ==> ?B. &0 <= B /\ !r w. r <= 1 /\ w IN k ==> norm(iterated_partial (REPLICATE r 2) g w) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^2->real^1`; `v:real^2->bool`; `k:real^2->bool`; `[]:num list`]
                NS_BP_ITERATED_PARTIAL_BOUNDED) THEN
  MP_TAC(ISPECL [`g:real^2->real^1`; `v:real^2->bool`; `k:real^2->bool`; `[2]`]
                NS_BP_ITERATED_PARTIAL_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `B1:real`) THEN DISCH_THEN(X_CHOOSE_TAC `B0:real`) THEN
  EXISTS_TAC `abs B0 + abs B1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP NS_BP_REPL01) THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= b0 ==> x <= abs b0 + abs b1`) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC(REAL_ARITH `x <= b1 ==> x <= abs b0 + abs b1`) THEN ASM_SIMP_TAC[]]);;

let NS_BP_IP_SUB01 = prove
 (`!(f:real^2->real^1) g v w r.
     open v /\ smooth_map_on v f /\ smooth_map_on v g /\ w IN v /\ r <= 1
     ==> iterated_partial (REPLICATE r 2) (\x. f x - g x) w =
         iterated_partial (REPLICATE r 2) f w - iterated_partial (REPLICATE r 2) g w`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP NS_BP_REPL01) THEN
  ASM_REWRITE_TAC[iterated_partial] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `v:real^2->bool` THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* ns_bp_msmooth (pair and its five moment maps smooth on V) is in f0. *)

(* ns_bp_mclose is defined in f0. *)

let NS_BP_EMAP_SMOOTH = prove
 (`!V (Fp:real^2->real^1).
     open V /\ V SUBSET {w:real^2 | &0 < w$1} /\ smooth_map_on V Fp
     ==> smooth_map_on V (ns_bp_mmap (ns_profE Fp))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_mmap; ns_profE; ns_pv; NS_BP_VECTOR2_ETA] THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> &0 < &2 * w$1` ASSUME_TAC THENL
   [UNDISCH_TAC `V SUBSET {w:real^2 | &0 < w$1}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[REAL_ARITH `&0 < x ==> &0 < &2 * x`];
    ALL_TAC] THEN
  NS_BP_SMOOTH_LIFT_TAC2 THEN ASM_REWRITE_TAC[ETA_AX]);;

let NS_BP_MMAP_SUB = prove
 (`!(m1:real->real->real) m2.
     (\w:real^2. lift(m2 (w$1) (w$2) - m1 (w$1) (w$2))) =
     (\w. ns_bp_mmap m2 w - ns_bp_mmap m1 w)`,
  REWRITE_TAC[FUN_EQ_THM; ns_bp_mmap; LIFT_SUB]);;

(* Bounds of the 15 maps of Lemma 4.4 (ii) for a pair close to a reference. *)
let NS_BP_BOUND_CLOSE = prove
 (`!(g1:real^2->real^1) g2 V k B del.
     open V /\ smooth_map_on V g1 /\ smooth_map_on V g2 /\ k SUBSET V /\
     (!r w. r <= 1 /\ w IN k ==> norm(iterated_partial (REPLICATE r 2) g1 w) <= B) /\
     (!r w. r <= 1 /\ w IN k ==> norm(iterated_partial (REPLICATE r 2) (\w. g2 w - g1 w) w) <= del)
     ==> !r w. r <= 1 /\ w IN k ==> norm(iterated_partial (REPLICATE r 2) g2 w) <= B + del`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `iterated_partial (REPLICATE r 2) (g2:real^2->real^1) w =
                iterated_partial (REPLICATE r 2) (\w. g2 w - g1 w) w +
                iterated_partial (REPLICATE r 2) g1 w` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`g2:real^2->real^1`; `g1:real^2->real^1`; `V:real^2->bool`; `w:real^2`;
                   `r:num`] NS_BP_IP_SUB01) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SUBSET]; DISCH_THEN SUBST1_TAC] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NORM_TRIANGLE_LE THEN
  MATCH_MP_TAC(REAL_ARITH `a <= d /\ b <= B ==> a + b <= B + d`) THEN ASM_SIMP_TAC[]);;

let NS_BP_STAB = prove
 (`!h (Pax:real->real) X0 X1 (F1:real^2->real^1) (U1:real^2->real^1) V.
     &0 < h /\ h < &1 / &2 /\ &0 < X0 /\ X0 < X1 /\ open V /\ ns_bp_cstrip X0 X1 SUBSET V /\
     V SUBSET {w:real^2 | &0 < w$1} /\
     ns_bp_msmooth V F1 U1 /\ smooth_map_on V (\w:real^2. lift(Pax(w$2))) /\
     (!X eta. X0 <= X /\ X <= X1 /\ abs eta <= &1 ==> &0 < ns_profE F1 X eta)
     ==> ?C dl. &0 <= C /\ &0 < dl /\
           !(F2:real^2->real^1) (U2:real^2->real^1) V2 del.
             open V2 /\ ns_bp_cstrip X0 X1 SUBSET V2 /\ V2 SUBSET {w:real^2 | &0 < w$1} /\
             ns_bp_msmooth V2 F2 U2 /\ del <= dl /\
             ns_bp_mclose (ns_bp_cstrip X0 X1) del F1 U1 F2 U2
             ==> !X eta. X0 <= X /\ X <= X1 /\ abs eta <= &1
                         ==> abs(ns_bp_ps1m h F2 U2 X eta - ns_bp_ps1m h F1 U1 X eta) <= C * del /\
                             abs(ns_bp_ps2m h F2 U2 (ns_bp_press Pax F2) X eta -
                                 ns_bp_ps2m h F1 U1 (ns_bp_press Pax F1) X eta) <= C * del`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  SUBGOAL_THEN `compact(ns_bp_cstrip X0 X1)` ASSUME_TAC THENL
   [REWRITE_TAC[NS_BP_CSTRIP_COMPACT]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (ns_bp_mmap (ns_profE (F1:real^2->real^1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_BP_EMAP_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_bp_mmap (ns_profE (F1:real^2->real^1))`; `ns_bp_cstrip X0 X1`]
                NS_BP_CONTINUOUS_POS_LBOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM; ns_bp_mmap; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `em:real` (STRIP_ASSUME_TAC o REWRITE_RULE[ns_bp_mmap; LIFT_DROP]))] THEN
  MAP_EVERY (fun (g,b) ->
    MP_TAC(ISPECL [g; `V:real^2->bool`; `ns_bp_cstrip X0 X1`] NS_BP_IP_BOUND01) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN b STRIP_ASSUME_TAC))
   [`ns_bp_mmap (ns_profE (F1:real^2->real^1))`, `B1:real`;
    `U1:real^2->real^1`, `B2:real`;
    `ns_bp_mmap (ns_momM (U1:real^2->real^1))`, `B3:real`;
    `ns_bp_mmap (ns_momI (F1:real^2->real^1))`, `B4:real`;
    `ns_bp_mmap (ns_momJ (F1:real^2->real^1) (U1:real^2->real^1))`, `B5:real`;
    `ns_bp_mmap (ns_momS (F1:real^2->real^1) (U1:real^2->real^1))`, `B6:real`;
    `ns_bp_mmap (ns_momCp (F1:real^2->real^1))`, `B7:real`;
    `\w:real^2. lift((Pax:real->real)(w$2))`, `B8:real`] THEN
  ABBREV_TAC `Bd = B1 + B2 + B3 + B4 + B5 + B6 + B7 + B8 + &1` THEN
  MP_TAC(SPECL [`h:real`; `X0:real`; `X1:real`; `em / &2`; `Bd:real`; `0`] NS_LEMMA_4_4_II) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `min (&1) (em / &2)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`F2:real^2->real^1`; `U2:real^2->real^1`; `V2:real^2->bool`; `del:real`] THEN
  REWRITE_TAC[ns_bp_msmooth; ns_bp_mclose] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on V2 (ns_bp_mmap (ns_profE (F2:real^2->real^1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_BP_EMAP_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `VV = V INTER (V2:real^2->bool)` THEN
  SUBGOAL_THEN `open (VV:real^2->bool) /\ ns_bp_cstrip X0 X1 SUBSET VV` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "VV" THEN ASM_SIMP_TAC[OPEN_INTER; SUBSET_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN `!g:real^2->real^1. smooth_map_on V g ==> smooth_map_on VV g` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "VV" THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g:real^2->real^1. smooth_map_on V2 g ==> smooth_map_on VV g` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V2:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "VV" THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NS_BP_MMAP_SUB; ETA_AX] o check (fun th ->
    can (find_term (aconv `\w:real^2. (U2:real^2->real^1) w - (U1:real^2->real^1) w`))
        (concl th))) THEN
  MAP_EVERY (fun (g1,g2,b,b') ->
    MP_TAC(ISPECL [g1; g2; `VV:real^2->bool`; `ns_bp_cstrip X0 X1`; b; `del:real`]
                  NS_BP_BOUND_CLOSE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(LABEL_TAC b')])
   [`ns_bp_mmap (ns_profE (F1:real^2->real^1))`, `ns_bp_mmap (ns_profE (F2:real^2->real^1))`,
      `B1:real`, "c1";
    `U1:real^2->real^1`, `U2:real^2->real^1`, `B2:real`, "c2";
    `ns_bp_mmap (ns_momM (U1:real^2->real^1))`, `ns_bp_mmap (ns_momM (U2:real^2->real^1))`,
      `B3:real`, "c3";
    `ns_bp_mmap (ns_momI (F1:real^2->real^1))`, `ns_bp_mmap (ns_momI (F2:real^2->real^1))`,
      `B4:real`, "c4";
    `ns_bp_mmap (ns_momJ (F1:real^2->real^1) (U1:real^2->real^1))`,
      `ns_bp_mmap (ns_momJ (F2:real^2->real^1) (U2:real^2->real^1))`, `B5:real`, "c5";
    `ns_bp_mmap (ns_momS (F1:real^2->real^1) (U1:real^2->real^1))`,
      `ns_bp_mmap (ns_momS (F2:real^2->real^1) (U2:real^2->real^1))`, `B6:real`, "c6";
    `ns_bp_mmap (ns_momCp (F1:real^2->real^1))`, `ns_bp_mmap (ns_momCp (F2:real^2->real^1))`,
      `B7:real`, "c7"] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`F1:real^2->real^1`; `U1:real^2->real^1`; `F2:real^2->real^1`;
                                `U2:real^2->real^1`; `Pax:real->real`; `del:real`] o
    check (fun th -> is_forall(concl th) && can (find_term (aconv `ns_bp_Qm`)) (concl th))) THEN
  REWRITE_TAC[ARITH_RULE `0 + 1 = 1`; NS_BP_MMAP_SUB; ETA_AX] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `VV:real^2->bool` THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `em:real`)) (concl th))) THEN
      REWRITE_TAC[NS_BP_IN_CSTRIP; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `vector[X:real;eta]:real^2`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term (aconv `\w:real^2. (U2:real^2->real^1) w - (U1:real^2->real^1) w`))
            (concl th))) THEN
      REWRITE_TAC[LE_0; REPLICATE; iterated_partial; NS_BP_IN_CSTRIP; ns_bp_mmap; VECTOR_2;
                  GSYM LIFT_SUB; NORM_LIFT] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`r:num`; `w:real^2`] THEN STRIP_TAC THEN
      MAP_EVERY (fun b -> FIRST_X_ASSUM(MP_TAC o SPECL [`r:num`; `w:real^2`] o check (fun th ->
                   is_forall(concl th) && can (find_term (aconv b)) (concl th) &&
                   not (can (find_term (aconv `del:real`)) (concl th)))))
        [`B1:real`; `B2:real`; `B3:real`; `B4:real`; `B5:real`; `B6:real`; `B7:real`; `B8:real`] THEN
      MAP_EVERY (fun l -> REMOVE_THEN l (MP_TAC o SPECL [`r:num`; `w:real^2`]))
        ["c1"; "c2"; "c3"; "c4"; "c5"; "c6"; "c7"] THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `vector[X:real;eta]:real^2`]) THEN
  REWRITE_TAC[LE_0; REPLICATE; iterated_partial; NS_BP_IN_CSTRIP; ns_bp_mmap; VECTOR_2;
              GSYM LIFT_SUB; NORM_LIFT] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* Moment maps of a pair smooth around a closed strip [0, R] x [-1, 1].      *)
let NS_BP_MOM_SMOOTH_CSTRIP = prove
 (`!(Fp:real^2->real^1) (U:real^2->real^1) W R.
     &0 < R /\ open W /\ ns_bp_cstrip (&0) R SUBSET W /\
     smooth_map_on W Fp /\ smooth_map_on W U
     ==> ?V. open V /\ {w:real^2 | &0 < w$1 /\ w$1 <= R /\ abs(w$2) <= &1} SUBSET V /\
             V SUBSET {w:real^2 | &0 < w$1} /\ ns_bp_msmooth V Fp U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_cstrip (&0) R`; `W:real^2->bool`] NS_BP_THICKEN) THEN
  ASM_REWRITE_TAC[NS_BP_CSTRIP_COMPACT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ns_bp_cstrip (&0) (R + d / &2) SUBSET W` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:real^2` THEN
    REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(w:real^2)$1 <= R` THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        can (find_term (aconv `ns_bp_cstrip`)) (concl th) && not (is_forall(concl th)))) THEN
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `vector[R; (w:real^2)$2]:real^2` THEN
      REWRITE_TAC[NS_BP_IN_CSTRIP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[dist] THEN MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `sum(1..dimindex(:2)) (\i. abs((vector[R; (w:real^2)$2] - w:real^2)$i))` THEN
      REWRITE_TAC[NORM_LE_L1] THEN
      REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`W:real^2->bool`; `&0`; `R + d / &2`] NS_BP_CSTRIP_BOX) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ns_bp_box (&0 - e) (R + d / &2) (&1 + e)`; `Fp:real^2->real^1`;
                 `U:real^2->real^1`] NS_BP_MOM_SMOOTH_DETA) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_BP_BOX_OPEN] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_BP_BOX_STAR THEN ASM_REAL_ARITH_TAC];
    STRIP_TAC] THEN
  EXISTS_TAC `ns_bp_box (&0 - e) (R + d / &2) (&1 + e) INTER {w:real^2 | &0 < w$1}` THEN
  ASM_REWRITE_TAC[ns_bp_msmooth] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[NS_BP_BOX_OPEN; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
    REWRITE_TAC[SUBSET; ns_bp_box; IN_INTER; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    SET_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

(* Pairs with equal values on (0, X] at fixed eta have equal moments at X.  *)
let NS_BP_MOM_AGREE_OPEN0 = prove
 (`!(F1:real^2->real^1) (U1:real^2->real^1) F2 U2 X eta.
     (!x. &0 < x /\ x <= X ==> ns_pv F1 x eta = ns_pv F2 x eta /\ ns_pv U1 x eta = ns_pv U2 x eta)
     ==> ns_momM U1 X eta = ns_momM U2 X eta /\
         ns_momI F1 X eta = ns_momI F2 X eta /\
         ns_momJ F1 U1 X eta = ns_momJ F2 U2 X eta /\
         ns_momS F1 U1 X eta = ns_momS F2 U2 X eta /\
         ns_momCp F1 X eta = ns_momCp F2 X eta`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp; ns_profH; ns_profE] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_REAL_INTERVAL; IN_SING] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
  (ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]));;

(* eta-derivatives of moment maps agreeing on a closed right half strip.     *)
let NS_BP_DETA_AGREE_RIGHT = prove
 (`!(m1:real->real->real) m2 V X eta c.
     open V /\ vector[X;eta] IN V /\
     smooth_map_on V (ns_bp_mmap m1) /\ smooth_map_on V (ns_bp_mmap m2) /\
     c <= X /\ abs eta <= &1 /\ (!x e. c <= x /\ abs e <= &1 ==> m1 x e = m2 x e)
     ==> ns_bp_deta m1 X eta = ns_bp_deta m2 X eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_deta] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_BP_PD_BOX_AGREE THEN
  MAP_EVERY EXISTS_TAC [`vector[X; -- &1]:real^2`; `vector[X + &1; &1]:real^2`] THEN
  ASM_REWRITE_TAC[NS_BP_IN_BOX2; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THENL
   [X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN REWRITE_TAC[ns_bp_mmap] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* The margins of Lemma 4.8 (iii) give a positive lower bound of the gaps.  *)
let NS_BP_MARGIN_PSI = prove
 (`!mu a b p1 p2.
     &0 < mu /\ mu <= a /\ mu <= (p1 + (--b / a) * p2) - &2 /\
     mu <= ns_cone_U (p1 + (--b / a) * p2) (p2 - (--b / a) * p1) - (a + b pow 2 / a) /\
     mu <= (a + b pow 2 / a) - &2
     ==> !i. 1 <= i /\ i <= 4 ==> min mu (&2 * mu pow 2) <= (ns_bp_Psi a b p1 p2)$i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = p1 + (--b / a) * p2` THEN ABBREV_TAC `J = p2 - (--b / a) * p1` THEN
  ABBREV_TAC `v = a + b pow 2 / a` THEN
  SUBGOAL_THEN `p1 - b / a * p2 = P /\ p2 + b / a * p1 = J` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "J"] THEN REWRITE_TAC[real_div; REAL_MUL_LNEG] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 <= P` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`P:real`; `J:real`] NS_CONE_U_LE) THEN
  MP_TAC(SPECL [`P:real`; `J:real`] NS_CONE_UPPER_ROOT_GE) THEN
  MP_TAC(SPECL [`P:real`; `J:real`; `v:real`] NS_CONE_U_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[FORALL_4; ns_bp_Psi; VECTOR_4] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && can (find_term (aconv `ns_cone_U P J`)) (lhs(concl th)))) THEN
  ABBREV_TAC `Vp = P + J pow 2 / &4 + abs J * sqrt((P - &2) / &2 + J pow 2 / &16)` THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * mu pow 2` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&2 * (v - u) * (v - w) = &2 * ((u - v) * (w - v))`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC);;

(* The moment-form ps and the shear coefficients are smooth for a pair with  *)
(* smooth moment maps (F > 0, X > 0, abs eta < 2 so that L > 0).             *)
let NS_BP_PS_SMOOTH = prove
 (`!h (Pax:real->real) (Fp:real^2->real^1) (U:real^2->real^1) V.
     &0 < h /\ h < &1 / &100 /\ open V /\ V SUBSET {w:real^2 | &0 < w$1 /\ abs(w$2) < &2} /\
     (!w. w IN V ==> &0 < drop(Fp w)) /\ ns_bp_msmooth V Fp U /\
     smooth_map_on V (\w:real^2. lift(Pax(w$2)))
     ==> smooth_map_on V (\w. lift(ns_bp_ps1m h Fp U (w$1) (w$2))) /\
         smooth_map_on V (\w. lift(ns_bp_ps2m h Fp U (ns_bp_press Pax Fp) (w$1) (w$2))) /\
         smooth_map_on V (\w. lift(ns_profa Fp (w$1) (w$2))) /\
         smooth_map_on V (\w. lift(ns_profbs Fp U (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> &0 < w$1 /\ abs(w$2) < &2` ASSUME_TAC THENL
   [UNDISCH_TAC `V SUBSET {w:real^2 | &0 < w$1 /\ abs(w$2) < &2}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (ns_bp_press Pax (Fp:real^2->real^1))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_press] THEN MATCH_MP_TAC NS_BP_SL_ADD THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `smooth_map_on V (ns_bp_mmap (ns_momCp (Fp:real^2->real^1)))` THEN
    REWRITE_TAC[ns_bp_mmap];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\w:real^2. lift(ns_momM (U:real^2->real^1) (w$1) (w$2))) /\
                smooth_map_on V (\w:real^2. lift(ns_momI (Fp:real^2->real^1) (w$1) (w$2))) /\
                smooth_map_on V (\w:real^2. lift(ns_momJ (Fp:real^2->real^1) (U:real^2->real^1)
                                                         (w$1) (w$2))) /\
                smooth_map_on V (\w:real^2. lift(ns_momS (Fp:real^2->real^1) (U:real^2->real^1)
                                                         (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM(fun th ->
      MP_TAC th THEN REWRITE_TAC[ns_bp_mmap] THEN DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (partial_derivative 1 (Fp:real^2->real^1)) /\
                smooth_map_on V (partial_derivative 1 (U:real^2->real^1)) /\
                smooth_map_on V (partial_derivative 2 (ns_bp_press Pax (Fp:real^2->real^1))) /\
                smooth_map_on V (partial_derivative 2 (ns_bp_mmap (ns_momM (U:real^2->real^1)))) /\
                smooth_map_on V (partial_derivative 2 (ns_bp_mmap (ns_momI (Fp:real^2->real^1)))) /\
                smooth_map_on V (partial_derivative 2
                  (ns_bp_mmap (ns_momJ (Fp:real^2->real^1) (U:real^2->real^1)))) /\
                smooth_map_on V (partial_derivative 2
                  (ns_bp_mmap (ns_momS (Fp:real^2->real^1) (U:real^2->real^1))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> &0 < &1 - &2 * h * w$2 pow 2` ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs((w:real^2)$2) < &2` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`2`; `abs((w:real^2)$2)`; `&2`] REAL_POW_LT2) THEN
    REWRITE_TAC[REAL_POW2_ABS; REAL_ABS_POS] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL [`h:real`; `&1 / &100`; `(w:real^2)$2 pow 2`; `&2 pow 2`] REAL_LE_MUL2) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> &0 < w$1 /\ &0 < &1 - &2 * h * w$2 pow 2 /\
                                      &0 < drop((Fp:real^2->real^1) w) /\ &0 < sqrt(&2 * w$1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC SQRT_POS_LT THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> &0 < &2 * x`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!w:real^2. w IN V ==> ~(w$1 = &0)) /\
                (!w:real^2. w IN V ==> ~(&1 - &2 * h * w$2 pow 2 = &0)) /\
                (!w:real^2. w IN V ==> ~(drop((Fp:real^2->real^1) w) = &0)) /\
                (!w:real^2. w IN V ==> &0 < &2 * w$1) /\
                (!w:real^2. w IN V ==> ~(sqrt(&2 * w$1) * drop((Fp:real^2->real^1) w) = &0)) /\
                (!w:real^2. w IN V ==> ~(w$1 * &2 * w$1 * drop((Fp:real^2->real^1) w) = &0)) /\
                (!w:real^2. w IN V ==> ~((&1 - &2 * h * w$2 pow 2) * sqrt(&2 * w$1) *
                                         drop((Fp:real^2->real^1) w) = &0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
      can (find_term (aconv `sqrt(&2 * (w:real^2)$1)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    TRY(MATCH_MP_TAC REAL_LT_IMP_NZ) THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  REWRITE_TAC[ns_bp_ps1m; ns_bp_ps2m; ns_bp_Qm; ns_bp_Nm; ns_bp_Wm;
              ns_profa; ns_profbs; ns_profE; ns_profH; ns_Lh; ns_dd; ns_bp_deta; ns_pv;
              ns_pX; ns_peta; NS_BP_VECTOR2_ETA] THEN
  NS_BP_SMOOTH_LIFT_TAC2 THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ; ETA_AX]);;

let NS_BP_SMOOTH_VECTOR4 = prove
 (`!s (f1:real^M->real) f2 f3 f4.
     open s /\ smooth_map_on s (\x. lift(f1 x)) /\ smooth_map_on s (\x. lift(f2 x)) /\
     smooth_map_on s (\x. lift(f3 x)) /\ smooth_map_on s (\x. lift(f4 x))
     ==> smooth_map_on s (\x. vector[f1 x; f2 x; f3 x; f4 x]:real^4)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. vector[f1 x; f2 x; f3 x; f4 x]:real^4`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN ASM_REWRITE_TAC[]);;

(* Transfer of the admissible cone from a reference pair with margins to     *)
(* nearby pairs (closeness of moments by Lemma 4.4 (ii), of a and bs         *)
(* directly).                                                                *)
let NS_BP_CONE_TRANSFER = prove
 (`!h (Pax:real->real) X0 X1 (F1:real^2->real^1) (U1:real^2->real^1) V mu.
     &0 < h /\ h < &1 / &100 /\ &0 < X0 /\ X0 < X1 /\
     open V /\ ns_bp_cstrip X0 X1 SUBSET V /\
     V SUBSET {w:real^2 | &0 < w$1 /\ abs(w$2) < &2} /\
     (!w. w IN V ==> &0 < drop(F1 w)) /\ ns_bp_msmooth V F1 U1 /\
     smooth_map_on V (\w:real^2. lift(Pax(w$2))) /\ &0 < mu /\
     (!X eta. X0 <= X /\ X <= X1 /\ abs eta <= &1
        ==> let a = ns_profa F1 X eta and bs = ns_profbs F1 U1 X eta
            and p1 = ns_bp_ps1m h F1 U1 X eta
            and p2 = ns_bp_ps2m h F1 U1 (ns_bp_press Pax F1) X eta in
            mu <= a /\ mu <= (p1 + (--bs / a) * p2) - &2 /\
            mu <= ns_cone_U (p1 + (--bs / a) * p2) (p2 - (--bs / a) * p1) - (a + bs pow 2 / a) /\
            mu <= (a + bs pow 2 / a) - &2)
     ==> ?dl. &0 < dl /\
           !(F2:real^2->real^1) (U2:real^2->real^1) V2.
             open V2 /\ ns_bp_cstrip X0 X1 SUBSET V2 /\ V2 SUBSET {w:real^2 | &0 < w$1} /\
             ns_bp_msmooth V2 F2 U2 /\ ns_bp_mclose (ns_bp_cstrip X0 X1) dl F1 U1 F2 U2 /\
             (!X eta. X0 <= X /\ X <= X1 /\ abs eta <= &1
                ==> abs(ns_profa F2 X eta - ns_profa F1 X eta) <= dl /\
                    abs(ns_profbs F2 U2 X eta - ns_profbs F1 U1 X eta) <= dl)
             ==> !X eta. X0 <= X /\ X <= X1 /\ abs eta <= &1
                         ==> ns_bp_admm h F2 U2 (ns_bp_press Pax F2) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Pax:real->real`; `F1:real^2->real^1`; `U1:real^2->real^1`;
                 `V:real^2->bool`] NS_BP_PS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `g = \w:real^2. vector[ns_profa (F1:real^2->real^1) (w$1) (w$2);
                                    ns_profbs F1 (U1:real^2->real^1) (w$1) (w$2);
                                    ns_bp_ps1m h F1 U1 (w$1) (w$2);
                                    ns_bp_ps2m h F1 U1 (ns_bp_press Pax F1) (w$1) (w$2)]:real^4` THEN
  SUBGOAL_THEN `smooth_map_on V (g:real^2->real^4)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC NS_BP_SMOOTH_VECTOR4 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`IMAGE (g:real^2->real^4) (ns_bp_cstrip X0 X1)`; `min mu (&2 * mu pow 2)`]
                NS_BP_PSI_STABLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN REWRITE_TAC[NS_BP_CSTRIP_COMPACT] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
      REWRITE_TAC[REAL_LT_MIN] THEN ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT; REAL_OF_NUM_LT; ARITH];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN X_GEN_TAC `w:real^2` THEN
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM IMP_CONJ] THEN EXPAND_TAC "g" THEN REWRITE_TAC[VECTOR_4] THEN
      MATCH_MP_TAC NS_BP_MARGIN_PSI THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `ns_cone_U`)) (concl th))) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]];
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`h:real`; `Pax:real->real`; `X0:real`; `X1:real`; `F1:real^2->real^1`;
                 `U1:real^2->real^1`; `V:real^2->bool`] NS_BP_STAB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `V SUBSET {w:real^2 | &0 < w$1 /\ abs(w$2) < &2}` THEN SET_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[ns_profE] THEN MATCH_MP_TAC REAL_LT_MUL THEN
      CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        can (find_term (aconv `ns_bp_cstrip`)) (concl th) && not (is_forall(concl th)))) THEN
      REWRITE_TAC[NS_BP_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `dlS:real` STRIP_ASSUME_TAC))] THEN
  EXISTS_TAC `min dlS (d / (&4 + &2 * C))` THEN
  SUBGOAL_THEN `&0 < d / (&4 + &2 * C)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`F2:real^2->real^1`; `U2:real^2->real^1`; `V2:real^2->bool`] THEN
  STRIP_TAC THEN
  ABBREV_TAC `dl = min dlS (d / (&4 + &2 * C))` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`F2:real^2->real^1`; `U2:real^2->real^1`; `V2:real^2->bool`;
                                `dl:real`] o
    check (fun th -> is_forall(concl th) && can (find_term (aconv `ns_bp_mclose`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_bp_admm] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(g:real^2->real^4)(vector[X:real;eta])`;
    `vector[ns_profa (F2:real^2->real^1) X eta; ns_profbs F2 (U2:real^2->real^1) X eta;
            ns_bp_ps1m h F2 U2 X eta; ns_bp_ps2m h F2 U2 (ns_bp_press Pax F2) X eta]:real^4`] o
    check (fun th -> is_forall(concl th) && can (find_term (aconv `ns_admissible_cone`)) (concl th))) THEN
  REWRITE_TAC[VECTOR_4] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `vector[X:real;eta]:real^2` THEN
    REWRITE_TAC[NS_BP_IN_CSTRIP] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "g" THEN REWRITE_TAC[VECTOR_2] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `sum(1..dimindex(:4))
                (\i. abs((vector[ns_profa (F2:real^2->real^1) X eta;
                                ns_profbs F2 (U2:real^2->real^1) X eta;
                                ns_bp_ps1m h F2 U2 X eta;
                                ns_bp_ps2m h F2 U2 (ns_bp_press Pax F2) X eta] -
                         vector[ns_profa (F1:real^2->real^1) X eta;
                                ns_profbs F1 (U1:real^2->real^1) X eta;
                                ns_bp_ps1m h F1 U1 X eta;
                                ns_bp_ps2m h F1 U1 (ns_bp_press Pax F1) X eta]:real^4)$i))` THEN
  REWRITE_TAC[NORM_LE_L1] THEN
  REWRITE_TAC[DIMINDEX_4; SUM_4; VECTOR_SUB_COMPONENT; VECTOR_4] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `ns_bp_ps1m`)) (concl th) &&
    can (find_term (aconv `C:real`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `ns_profbs`)) (concl th) &&
    can (find_term (aconv `dl:real`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&2 + &2 * C) * dl < d` MP_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(&2 + &2 * C) * (d / (&4 + &2 * C))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `(&2 + &2 * C) * (d / (&4 + &2 * C)) = ((&2 + &2 * C) * d) / (&4 + &2 * C)`
      SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < &4 + &2 * C` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN ASM_REAL_ARITH_TAC);;

(* Closeness in the sense of Lemma 4.4 (ii) from pointwise bounds of values  *)
(* and eta-derivatives.                                                       *)
let NS_BP_MCLOSE_PW = prove
 (`!(F1:real^2->real^1) (U1:real^2->real^1) (F2:real^2->real^1) (U2:real^2->real^1) V X0 X1 del.
     open V /\ ns_bp_cstrip X0 X1 SUBSET V /\ V SUBSET {w:real^2 | &0 < w$1} /\
     ns_bp_msmooth V F1 U1 /\ ns_bp_msmooth V F2 U2 /\
     (!X eta. X0 <= X /\ X <= X1 /\ abs eta <= &1
        ==> abs(ns_profE F2 X eta - ns_profE F1 X eta) <= del /\
            abs(ns_bp_deta (ns_profE F2) X eta - ns_bp_deta (ns_profE F1) X eta) <= del /\
            abs(ns_pv U2 X eta - ns_pv U1 X eta) <= del /\
            abs(ns_peta U2 X eta - ns_peta U1 X eta) <= del /\
            abs(ns_momM U2 X eta - ns_momM U1 X eta) <= del /\
            abs(ns_momI F2 X eta - ns_momI F1 X eta) <= del /\
            abs(ns_momJ F2 U2 X eta - ns_momJ F1 U1 X eta) <= del /\
            abs(ns_momS F2 U2 X eta - ns_momS F1 U1 X eta) <= del /\
            abs(ns_momCp F2 X eta - ns_momCp F1 X eta) <= del /\
            abs(ns_bp_deta (ns_momM U2) X eta - ns_bp_deta (ns_momM U1) X eta) <= del /\
            abs(ns_bp_deta (ns_momI F2) X eta - ns_bp_deta (ns_momI F1) X eta) <= del /\
            abs(ns_bp_deta (ns_momJ F2 U2) X eta - ns_bp_deta (ns_momJ F1 U1) X eta) <= del /\
            abs(ns_bp_deta (ns_momS F2 U2) X eta - ns_bp_deta (ns_momS F1 U1) X eta) <= del /\
            abs(ns_bp_deta (ns_momCp F2) X eta - ns_bp_deta (ns_momCp F1) X eta) <= del)
     ==> ns_bp_mclose (ns_bp_cstrip X0 X1) del F1 U1 F2 U2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on V (ns_bp_mmap (ns_profE (F1:real^2->real^1))) /\
                smooth_map_on V (ns_bp_mmap (ns_profE (F2:real^2->real^1)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_BP_EMAP_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_bp_mclose; NS_BP_MMAP_SUB; ETA_AX] THEN
  MAP_EVERY X_GEN_TAC [`r:num`; `w:real^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:real^2) IN V` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `del:real`)) (concl th))) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(w:real^2) IN ns_bp_cstrip X0 X1` THEN
    REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (g2,g1) ->
    MP_TAC(ISPECL [g2; g1; `V:real^2->bool`; `w:real^2`; `r:num`] NS_BP_IP_SUB01) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC])
   [`ns_bp_mmap (ns_profE (F2:real^2->real^1))`, `ns_bp_mmap (ns_profE (F1:real^2->real^1))`;
    `U2:real^2->real^1`, `U1:real^2->real^1`;
    `ns_bp_mmap (ns_momM (U2:real^2->real^1))`, `ns_bp_mmap (ns_momM (U1:real^2->real^1))`;
    `ns_bp_mmap (ns_momI (F2:real^2->real^1))`, `ns_bp_mmap (ns_momI (F1:real^2->real^1))`;
    `ns_bp_mmap (ns_momJ (F2:real^2->real^1) (U2:real^2->real^1))`,
      `ns_bp_mmap (ns_momJ (F1:real^2->real^1) (U1:real^2->real^1))`;
    `ns_bp_mmap (ns_momS (F2:real^2->real^1) (U2:real^2->real^1))`,
      `ns_bp_mmap (ns_momS (F1:real^2->real^1) (U1:real^2->real^1))`;
    `ns_bp_mmap (ns_momCp (F2:real^2->real^1))`, `ns_bp_mmap (ns_momCp (F1:real^2->real^1))`] THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP NS_BP_REPL01) THEN
  ASM_REWRITE_TAC[iterated_partial] THEN
  REWRITE_TAC[ns_bp_mmap; ns_bp_deta; ns_pv; ns_peta; NS_BP_VECTOR2_ETA] THEN
  REWRITE_TAC[GSYM LIFT_SUB; NORM_LIFT; GSYM DROP_SUB; NORM_REAL; GSYM drop; LIFT_DROP] THEN
  SIMP_TAC[]);;


(* ========================================================================= *)
(* Fragment f3: the objects of the assembly.  The conclusion of Prop 4.10   *)
(* for one amplitude C (ns_bp_inner), the outer family at one radius XR     *)
(* (ns_bp_outerXR), the join of two profiles by a smooth cutoff in X, the   *)
(* radial modulation (4.38) through the loop primitives, the five-bump      *)
(* moment repair of Step 3, and the certificate of the final profile used   *)
(* by Step 4.                                                                *)
(* ========================================================================= *)

(* ns_bp_inner is defined in ns_t46_base.ml. *)

let NS_PROP_4_10_INNERX = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
     ==> ?Lam C0. &0 < Lam /\ &0 < C0 /\
         !C. C0 <= C
             ==> ?t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1).
                   ns_bp_inner h Pi0 Pstar Lam C t1 Xan Fi Ui Pii /\
                   ns_bp_inner_x h Xan Fi Ui Pii`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC_ALL NS_PROP_4_10) THEN
  REWRITE_TAC[ns_bp_inner; GSYM CONJ_ASSOC]);;

let NS_PROP_4_10_INNER = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
     ==> ?Lam C0. &0 < Lam /\ &0 < C0 /\
         !C. C0 <= C
             ==> ?t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1).
                   ns_bp_inner h Pi0 Pstar Lam C t1 Xan Fi Ui Pii`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PROP_4_10_INNERX) THEN MESON_TAC[]);;

(* ns_bp_outerXR is defined in f0. *)

let NS_BP_OUTER_AT = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1) XR.
     ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo /\ Rstar <= XR
     ==> ns_bp_outerXR h lam Pstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo XR`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_outer; ns_bp_outerXR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o last o CONJUNCTS) ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `XR:real`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The certificate of the final profile (Ff, Uf, Pif) produced by Steps 1-3 *)
(* and consumed by Step 4: smoothness across the axis, equality with the    *)
(* inner profile below Xm (pressure below Xq), with the outer profile       *)
(* beyond Y1, the pressure Pi0 + Cp (for X >= 0 and abs eta <= 1, and for  *)
(* every eta beyond Xm), F > 0, the five                                     *)
(* cumulative integrals of the outer profile restored at Y1, and the        *)
(* admissible cone (moment form) on the modified interval [Xm, Y1].        *)
(* ------------------------------------------------------------------------- *)

(* ns_bp_fcert is defined in f0. *)

(* ========================================================================= *)
(* Steps 1-3 of the proof of Theorem 4.6.                                    *)
(* ========================================================================= *)

(* The amplitude C >= max(C0, Rstar + 1), so that XR = 110 (C Pstar)^10 is a *)
(* radius of the family of Lemma 4.8, and the inner profile of Prop. 4.10.   *)
let NS_BP_S123_INNER = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
     ==> ?Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1).
           &0 < Lam /\ XR = &110 * (C * Pstar) pow 10 /\ Rstar <= XR /\
           ns_bp_inner h Pi0 Pstar Lam C t1 Xan Fi Ui Pii`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PROP_4_10_INNER) THEN
  DISCH_THEN(X_CHOOSE_THEN `Lam:real` (X_CHOOSE_THEN `C0:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&1 < Pstar /\ &0 < Rstar` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_bp_outer h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                   (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                   (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)` THEN
    REWRITE_TAC[ns_bp_outer] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `exp(exp Md + &10)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_EXP_LT_1 THEN
    MP_TAC(SPEC `Md:real` REAL_EXP_POS_LT) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `max C0 (Rstar + &1)`) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:real` (X_CHOOSE_THEN `Xan:real`
    (X_CHOOSE_THEN `Fi:real^2->real^1` (X_CHOOSE_THEN `Ui:real^2->real^1`
    (X_CHOOSE_THEN `Pii:real^2->real^1` ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC [`Lam:real`; `max C0 (Rstar + &1)`;
                        `&110 * (max C0 (Rstar + &1) * Pstar) pow 10`;
                        `t1:real`; `Xan:real`; `Fi:real^2->real^1`; `Ui:real^2->real^1`;
                        `Pii:real^2->real^1`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `C = max C0 (Rstar + &1)` THEN
  SUBGOAL_THEN `Rstar + &1 <= C /\ &1 <= C * Pstar` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C * Pstar` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C:real` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(C * Pstar) pow 10` THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN MATCH_MP_TAC REAL_POW_MONO THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> x <= &110 * x`) THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]]);;

(* The same, keeping the axis value and the uniform collar (ns_bp_inner_x). *)
let NS_BP_S123_INNERX = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
     ==> ?Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1).
           &0 < Lam /\ XR = &110 * (C * Pstar) pow 10 /\ Rstar <= XR /\
           ns_bp_inner h Pi0 Pstar Lam C t1 Xan Fi Ui Pii /\
           ns_bp_inner_x h Xan Fi Ui Pii`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PROP_4_10_INNERX) THEN
  DISCH_THEN(X_CHOOSE_THEN `Lam:real` (X_CHOOSE_THEN `C0:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&1 < Pstar /\ &0 < Rstar` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_bp_outer h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                   (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                   (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)` THEN
    REWRITE_TAC[ns_bp_outer] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `exp(exp Md + &10)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_EXP_LT_1 THEN
    MP_TAC(SPEC `Md:real` REAL_EXP_POS_LT) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `max C0 (Rstar + &1)`) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:real` (X_CHOOSE_THEN `Xan:real`
    (X_CHOOSE_THEN `Fi:real^2->real^1` (X_CHOOSE_THEN `Ui:real^2->real^1`
    (X_CHOOSE_THEN `Pii:real^2->real^1` ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC [`Lam:real`; `max C0 (Rstar + &1)`;
                        `&110 * (max C0 (Rstar + &1) * Pstar) pow 10`;
                        `t1:real`; `Xan:real`; `Fi:real^2->real^1`; `Ui:real^2->real^1`;
                        `Pii:real^2->real^1`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `C = max C0 (Rstar + &1)` THEN
  SUBGOAL_THEN `Rstar + &1 <= C /\ &1 <= C * Pstar` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C * Pstar` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C:real` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(C * Pstar) pow 10` THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN MATCH_MP_TAC REAL_POW_MONO THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> x <= &110 * x`) THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]]);;

let NS_BP_INNER_PARTS = prove
 (`!h (Pi0:real->real) Pstar Lam C t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1)
    (Pii:real^2->real^1).
     ns_bp_inner h Pi0 Pstar Lam C t1 Xan Fi Ui Pii
     ==> &4 / Lam < Xan /\
         Xan < (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
         (?V. open V /\
              ns_bp_cstrip (&0) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) SUBSET V /\
              smooth_map_on V Fi /\ smooth_map_on V Ui /\ smooth_map_on V Pii /\
              smooth_map_on V (\w:real^2. lift(ns_profV0X h Ui (w$1) (w$2)))) /\
         (!X eta. &0 <= X /\ X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
                  abs eta <= &1
                  ==> &0 < ns_pv Fi X eta /\
                      ns_pv Pii X eta = Pi0 eta + ns_momCp Fi X eta) /\
         (!X eta. &4 / Lam < X /\ X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
                  abs eta <= &1
                  ==> ns_bp_relm h Fi Ui (ns_bp_press Pi0 Fi) X eta) /\
         (!X eta. &4 / Lam < X /\ X <= Xan /\ abs eta <= &1
                  ==> &2 < ns_profa Fi X eta +
                           ns_profbs Fi Ui X eta pow 2 / ns_profa Fi X eta) /\
         (?eps. &0 < eps /\
                !X eta. ((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--eps) <= X /\
                        X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\ abs eta <= &1
                        ==> ns_pv Ui X eta = &4 * eta /\
                            ns_pv Fi X eta =
                            ns_pv (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) X eta) /\
         (!eta. abs eta <= &1
                ==> let XR = &110 * (C * Pstar) pow 10 in
                    let Xh = XR * exp(--(&5)) in
                    ns_momM Ui Xh eta = ns_momM ns_bp_refU Xh eta /\
                    ns_momI Fi Xh eta = ns_momI (ns_bp_refF Pstar XR) Xh eta /\
                    ns_momJ Fi Ui Xh eta = ns_momJ (ns_bp_refF Pstar XR) ns_bp_refU Xh eta /\
                    ns_momS Fi Ui Xh eta = ns_momS (ns_bp_refF Pstar XR) ns_bp_refU Xh eta /\
                    ns_momCp Fi Xh eta = ns_momCp (ns_bp_refF Pstar XR) Xh eta)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_inner] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let NS_BP_OUTER_PARAMS = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
     ==> &0 < h /\ h < &1 / &100 /\ h < lam /\ &0 < Rstar /\ &1 < Pstar /\
         &1 < xgood /\ xgood < al 1 /\
         al 1 < be 1 /\ be 1 < al 2 /\ al 2 < be 2 /\ be 2 < al 3 /\ al 3 < be 3 /\
         be 3 < al 4 /\ al 4 < be 4 /\ be 4 < xv /\ xv < xtail /\
         (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
              smooth_map_on O (lift o Pi0 o drop))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_outer] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `!j. 1 <= j /\ j <= 4 ==> (al:num->real) j < be j`) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun n -> MP_TAC(SPEC n th)) [`1`;`2`;`3`;`4`]) THEN
  MP_TAC(ASSUME `!j. 1 <= j /\ j <= 3 ==> (be:num->real) j < al (j + 1)`) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun n -> MP_TAC(SPEC n th)) [`1`;`2`;`3`]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `exp(exp Md + &10)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_EXP_LT_1 THEN
    MP_TAC(SPEC `Md:real` REAL_EXP_POS_LT) THEN REAL_ARITH_TAC;
    EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[]]);;

(* Step 1 of the proof of Theorem 4.6: the joined pair (inner up to Xc1,    *)
(* outer beyond Xc2), with the relaxed cone, the shear bounds near the ends *)
(* of the modulation interval and the outer moments beyond Xh (Lemma 4.4).   *)
let NS_BP_S123_JOIN = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1).
     ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo /\
     &0 < Lam /\ XR = &110 * (C * Pstar) pow 10 /\ Rstar <= XR /\
     ns_bp_inner h Pi0 Pstar Lam C t1 Xan Fi Ui Pii
     ==> ?Xc1 Xc2 (F0:real^2->real^1) (U0:real^2->real^1) W d0.
           Xan < Xc1 /\ Xc1 < Xc2 /\ Xc2 < XR * exp(--(&5)) /\
           (!w. w$1 <= Xc1 ==> F0 w = Fi w /\ U0 w = Ui w) /\
           (!w. Xc2 <= w$1 ==> F0 w = Fo XR w /\ U0 w = Uo XR w) /\
           &0 < d0 /\ open W /\ ns_bp_chalf (--d0) SUBSET W /\
           smooth_map_on W F0 /\ smooth_map_on W U0 /\
           (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv F0 X eta) /\
           (!X eta. &4 / Lam < X /\ X <= exp(&1 / &2) * XR * xtail /\ abs eta <= &1
                    ==> ns_bp_relm h F0 U0 (ns_bp_press Pi0 F0) X eta) /\
           (!X eta. ((&4 / Lam < X /\ X <= Xan) \/
                     (XR * xgood <= X /\ X <= exp(&1 / &2) * XR * xtail)) /\ abs eta <= &1
                    ==> &2 < ns_profa F0 X eta +
                             ns_profbs F0 U0 X eta pow 2 / ns_profa F0 X eta) /\
           (!X eta. XR * exp(--(&5)) <= X /\ abs eta <= &1
                    ==> ns_momM U0 X eta = ns_momM (Uo XR) X eta /\
                        ns_momI F0 X eta = ns_momI (Fo XR) X eta /\
                        ns_momJ F0 U0 X eta = ns_momJ (Fo XR) (Uo XR) X eta /\
                        ns_momS F0 U0 X eta = ns_momS (Fo XR) (Uo XR) X eta /\
                        ns_momCp F0 X eta = ns_momCp (Fo XR) X eta /\
                        ns_bp_deta (ns_momM U0) X eta = ns_bp_deta (ns_momM (Uo XR)) X eta /\
                        ns_bp_deta (ns_momI F0) X eta = ns_bp_deta (ns_momI (Fo XR)) X eta /\
                        ns_bp_deta (ns_momJ F0 U0) X eta =
                        ns_bp_deta (ns_momJ (Fo XR) (Uo XR)) X eta /\
                        ns_bp_deta (ns_momS F0 U0) X eta =
                        ns_bp_deta (ns_momS (Fo XR) (Uo XR)) X eta /\
                        ns_bp_deta (ns_momCp F0) X eta = ns_bp_deta (ns_momCp (Fo XR)) X eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_OUTER_PARAMS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `O:real^1->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `O:real^1->bool`] NS_BP_LIFT_COMP_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Rstar:real`; `Pi0:real->real`;
                 `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
                 `cpatch:real->real`; `cinf:real->real`; `Fo:real->real^2->real^1`;
                 `Uo:real->real^2->real^1`; `XR:real`] NS_BP_OUTER_AT) THEN
  ASM_REWRITE_TAC[ns_bp_outerXR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Vo:real^2->bool` STRIP_ASSUME_TAC) MP_TAC) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_INNER_PARTS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `XR = &110 * (C * Pstar) pow 10`)) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Vi:real^2->bool` STRIP_ASSUME_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `er:real` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  ABBREV_TAC `Xh = XR * exp(--(&5))` THEN
  SUBGOAL_THEN `&0 < XR /\ &0 < &4 / Lam` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Xh /\ Xh < XR` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Xh" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
      ASM_REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Xan /\ &0 < log(Xh / Xan)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LOG_POS_LT THEN
    SUBGOAL_THEN `&0 < Xan` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  ABBREV_TAC `d1 = min er (log(Xh / Xan))` THEN
  SUBGOAL_THEN `&0 < d1 /\ d1 <= er /\ d1 <= log(Xh / Xan)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d1" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Xh * exp(--er) <= Xh * exp(--d1) /\ Xan <= Xh * exp(--d1) /\
                Xh * exp(--d1) < Xh * exp(--(d1 / &2)) /\
                Xh * exp(--(d1 / &2)) < Xh * exp(--(d1 / &4)) /\
                Xh * exp(--(d1 / &4)) < Xh /\ &0 < Xh * exp(--er)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Xh * exp(--(log(Xh / Xan)))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_EXP_NEG; EXP_LOG; REAL_LT_DIV; REAL_INV_DIV] THEN
        ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ; REAL_LE_REFL];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE] THEN
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
      ASM_REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]];
    ALL_TAC] THEN
  ABBREV_TAC `Xc1 = Xh * exp(--(d1 / &2))` THEN
  ABBREV_TAC `Xc2 = Xh * exp(--(d1 / &4))` THEN
  SUBGOAL_THEN
   `!X eta. Xh * exp(--er) <= X /\ X <= Xh /\ abs eta <= &1
            ==> (Fi:real^2->real^1)(vector[X;eta]) = (Fo:real->real^2->real^1) XR (vector[X;eta]) /\
                (Ui:real^2->real^1)(vector[X;eta]) = (Uo:real->real^2->real^1) XR (vector[X;eta])`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `er:real`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `(X / XR) rpow (&1 / &10)`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    REWRITE_TAC[GSYM DROP_EQ] THEN
    UNDISCH_TAC `ns_pv (Fi:real^2->real^1) X eta = ns_pv (ns_bp_refF Pstar XR) X eta` THEN
    UNDISCH_TAC `ns_pv (Ui:real^2->real^1) X eta = &4 * eta` THEN
    UNDISCH_TAC `ns_profE ((Fo:real->real^2->real^1) XR) X eta =
                 Pstar * inv(&1 + eta pow 2) * (X / XR) rpow (&1 / &10)` THEN
    UNDISCH_TAC `ns_pv ((Uo:real->real^2->real^1) XR) X eta = &4 * eta` THEN
    REWRITE_TAC[ns_pv; ns_profE; ns_bp_refF; VECTOR_2; LIFT_DROP] THEN
    SUBGOAL_THEN `&0 < sqrt(&2 * X)` MP_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fi:real^2->real^1`; `(Fo:real->real^2->real^1) XR`; `Xc1:real`; `Xc2:real`;
                 `Vi:real^2->bool`; `Vo:real^2->bool`; `Xh:real`] NS_BP_JOIN_DOMAIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dF:real` (X_CHOOSE_THEN `Wf1:real^2->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`Ui:real^2->real^1`; `(Uo:real->real^2->real^1) XR`; `Xc1:real`; `Xc2:real`;
                 `Vi:real^2->bool`; `Vo:real^2->bool`; `Xh:real`] NS_BP_JOIN_DOMAIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dU:real` (X_CHOOSE_THEN `Wu1:real^2->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `Xc1 < Xc2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Xc1:real`; `Xc2:real`; `Fi:real^2->real^1`; `(Fo:real->real^2->real^1) XR`]
                NS_BP_JOIN_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Xc1:real`; `Xc2:real`; `Ui:real^2->real^1`; `(Uo:real->real^2->real^1) XR`]
                NS_BP_JOIN_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `F0 = ns_bp_join Xc1 Xc2 (Fi:real^2->real^1) ((Fo:real->real^2->real^1) XR)` THEN
  ABBREV_TAC `U0 = ns_bp_join Xc1 Xc2 (Ui:real^2->real^1) ((Uo:real->real^2->real^1) XR)` THEN
  SUBGOAL_THEN
   `!X eta. &0 <= X /\ X <= Xh /\ abs eta <= &1
            ==> (F0:real^2->real^1)(vector[X;eta]) = (Fi:real^2->real^1)(vector[X;eta]) /\
                (U0:real^2->real^1)(vector[X;eta]) = (Ui:real^2->real^1)(vector[X;eta])`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `X <= Xc1` THENL
     [CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `Xc1:real`)) (concl th) &&
        not (can (find_term (aconv `Xc2:real`)) (concl th) &&
             can (find_term (aconv `w$1 <= Xc1`)) (concl th) && false))) THEN
      REWRITE_TAC[VECTOR_2] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `er:real`)) (concl th) &&
      can (find_term (aconv `(Uo:real->real^2->real^1) XR`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. Xh * exp(--er) <= X /\ abs eta <= &1
            ==> (F0:real^2->real^1)(vector[X;eta]) =
                (Fo:real->real^2->real^1) XR (vector[X;eta]) /\
                (U0:real^2->real^1)(vector[X;eta]) =
                (Uo:real->real^2->real^1) XR (vector[X;eta])`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `Xc2 <= X` THENL [ASM_SIMP_TAC[VECTOR_2]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `er:real`)) (concl th) &&
      can (find_term (aconv `(Uo:real->real^2->real^1) XR`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv (F0:real^2->real^1) X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `X <= Xh` THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `(Fi:real^2->real^1)(vector[X;eta])`))
            (concl th) && not (can (find_term (aconv `er:real`)) (concl th)))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[ns_pv] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `&0 < ns_pv (Fi:real^2->real^1) X eta`))
            (concl th))) THEN
      ASM_REWRITE_TAC[ns_pv] THEN SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `er:real`)) (concl th) &&
        can (find_term (aconv `(F0:real^2->real^1)(vector[X;eta])`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[ns_pv] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term (aconv `&0 < ns_pv ((Fo:real->real^2->real^1) XR) X eta`)) (concl th))) THEN
      ASM_REWRITE_TAC[ns_pv] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `W = Wf1 INTER (Wu1:real^2->bool)` THEN
  ABBREV_TAC `d0 = min dF dU` THEN
  SUBGOAL_THEN `&0 < d0 /\ open (W:real^2->bool) /\ ns_bp_chalf (--d0) SUBSET W /\
                smooth_map_on W (F0:real^2->real^1) /\ smooth_map_on W (U0:real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["W"; "d0"] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[OPEN_INTER];
      REWRITE_TAC[SUBSET_INTER] THEN CONJ_TAC THEN MATCH_MP_TAC SUBSET_TRANS THENL
       [EXISTS_TAC `ns_bp_chalf (--dF)`; EXISTS_TAC `ns_bp_chalf (--dU)`] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_bp_chalf; SUBSET; IN_ELIM_THM] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Wf1:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Wu1:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`F0:real^2->real^1`; `U0:real^2->real^1`; `W:real^2->bool`; `d0:real`]
                NS_BP_MOM_SMOOTH_HALF) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `V0:real^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Fi:real^2->real^1`; `Ui:real^2->real^1`; `Vi:real^2->bool`; `Xh:real`]
                NS_BP_MOM_SMOOTH_CSTRIP) THEN ASM_REWRITE_TAC[ns_bp_msmooth] THEN
  DISCH_THEN(X_CHOOSE_THEN `V1:real^2->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `OO = {w:real^2 | lift(w$2) IN O}` THEN
  SUBGOAL_THEN
   `!X eta. &0 < X /\ X <= Xh /\ abs eta <= &1
            ==> ns_momM (U0:real^2->real^1) X eta = ns_momM Ui X eta /\
                ns_momI (F0:real^2->real^1) X eta = ns_momI Fi X eta /\
                ns_momJ F0 U0 X eta = ns_momJ Fi Ui X eta /\
                ns_momS F0 U0 X eta = ns_momS Fi Ui X eta /\
                ns_momCp F0 X eta = ns_momCp Fi X eta /\
                ns_bp_ps1m h F0 U0 X eta = ns_bp_ps1m h Fi Ui X eta /\
                ns_bp_ps2m h F0 U0 (ns_bp_press Pi0 F0) X eta =
                ns_bp_ps2m h Fi Ui (ns_bp_press Pi0 Fi) X eta /\
                ns_profa F0 X eta = ns_profa Fi X eta /\
                ns_profbs F0 U0 X eta = ns_profbs Fi Ui X eta`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `F0:real^2->real^1`; `U0:real^2->real^1`; `Fi:real^2->real^1`;
                   `Ui:real^2->real^1`; `Pi0:real->real`; `Xh:real`; `X:real`; `eta:real`;
                   `V0 INTER V1 INTER (OO:real^2->bool)`] NS_BP_LOCAL_MOMENT_FORM_CLOSED) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
      TRY(FIRST(map (fun v -> MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC v THEN
                              ASM_REWRITE_TAC[] THEN SET_TAC[] THEN NO_TAC)
                    [`V0:real^2->bool`; `V1:real^2->bool`; `OO:real^2->bool`])) THENL
       [X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
          is_forall(concl th) && can (find_term (aconv `(Fi:real^2->real^1)(vector[X;eta])`))
              (concl th) && not (can (find_term (aconv `er:real`)) (concl th)))) THEN
        ASM_REWRITE_TAC[NS_BP_VECTOR2_ETA];
        ASM_SIMP_TAC[OPEN_INTER];
        REWRITE_TAC[IN_INTER] THEN REPEAT CONJ_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
            can (find_term (aconv `V0:real^2->bool`)) (concl th) &&
            can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th)));
          FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
            can (find_term (aconv `V1:real^2->bool`)) (concl th) &&
            can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th)));
          EXPAND_TAC "OO"] THEN
        REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!eta. abs eta <= &1
          ==> ns_momM (U0:real^2->real^1) Xh eta = ns_momM ((Uo:real->real^2->real^1) XR) Xh eta /\
              ns_momI (F0:real^2->real^1) Xh eta = ns_momI ((Fo:real->real^2->real^1) XR) Xh eta /\
              ns_momJ F0 U0 Xh eta = ns_momJ (Fo XR) (Uo XR) Xh eta /\
              ns_momS F0 U0 Xh eta = ns_momS (Fo XR) (Uo XR) Xh eta /\
              ns_momCp F0 Xh eta = ns_momCp (Fo XR) Xh eta`
  ASSUME_TAC THENL
   [X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns_bp_refF Pstar XR`; `ns_bp_refU`; `(Fo:real->real^2->real^1) XR`;
                   `(Uo:real->real^2->real^1) XR`; `Xh:real`; `eta:real`] NS_BP_MOM_AGREE_OPEN0) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `(X / XR) rpow (&1 / &10)`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ns_pv; ns_profE; ns_bp_refF; ns_bp_refU; VECTOR_2; LIFT_DROP] THEN
      SUBGOAL_THEN `&0 < sqrt(&2 * x)` MP_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`Xh:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_bp_ps1m`)) (concl th) &&
      can (find_term (aconv `Fi:real^2->real^1`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_bp_refU`)) (concl th) &&
      can (find_term (aconv `Xh:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xh:real`; `F0:real^2->real^1`; `U0:real^2->real^1`;
                 `(Fo:real->real^2->real^1) XR`; `(Uo:real->real^2->real^1) XR`;
                 `Pi0:real->real`] NS_LEMMA_4_4_I) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THENL
     [EXISTS_TAC `V0 INTER Vo INTER (OO:real^2->bool)` THEN
      REPEAT CONJ_TAC THEN
      TRY(FIRST(map (fun v -> MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC v THEN
                              ASM_REWRITE_TAC[] THEN SET_TAC[] THEN NO_TAC)
                    [`V0:real^2->bool`; `Vo:real^2->bool`; `OO:real^2->bool`])) THENL
       [ASM_SIMP_TAC[OPEN_INTER];
        REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
        REPEAT CONJ_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
            can (find_term (aconv `V0:real^2->bool`)) (concl th) &&
            can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th)));
          FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
            can (find_term (aconv `Vo:real^2->bool`)) (concl th) &&
            can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th)));
          EXPAND_TAC "OO"] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
        ASM SET_TAC[]];
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`W:real^2->bool`; `F0:real^2->real^1`; `U0:real^2->real^1`; `X:real`;
                     `eta:real`] NS_BP_INTEGRANDS_INTEGRABLE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `ns_bp_chalf (--d0)`)) (concl th))) THEN
        REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `real_integrable_on`)) (concl th) &&
        can (find_term (aconv `(Uo:real->real^2->real^1) XR`)) (concl th) &&
        can (find_term (aconv `real_interval[&0,X]`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `er:real`)) (concl th) &&
        can (find_term (aconv `(F0:real^2->real^1)(vector[X;eta])`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[ns_pv]];
      ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN `Xh < XR * xgood` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `XR:real` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`Xc1:real`; `Xc2:real`; `F0:real^2->real^1`; `U0:real^2->real^1`;
                        `W:real^2->bool`; `d0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `X <= Xh` THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `ns_bp_ps1m`)) (concl th) &&
        can (find_term (aconv `Fi:real^2->real^1`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      REWRITE_TAC[ns_bp_relm] THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `ns_bp_relm`)) (concl th) &&
        can (find_term (aconv `Fi:real^2->real^1`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[ns_bp_relm]];
      FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `ns_bp_T0zm`)) (concl th) &&
        can (find_term (aconv `(Fo:real->real^2->real^1) XR`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      REWRITE_TAC[ns_bp_relm] THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `ns_cone_U`)) (concl th) &&
        can (find_term (aconv `mu:real`)) (concl th))) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      REWRITE_TAC[ns_relaxed_cone] THEN ASM_REAL_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `ns_bp_ps1m`)) (concl th) &&
        can (find_term (aconv `Fi:real^2->real^1`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `ns_bp_T0zm`)) (concl th) &&
        can (find_term (aconv `(Fo:real->real^2->real^1) XR`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `xgood:real`)) (concl th) &&
        can (find_term (aconv `mu:real`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN ASM_REAL_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_bp_T0zm`)) (concl th) &&
      can (find_term (aconv `(Fo:real->real^2->real^1) XR`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_BP_DETA_AGREE_RIGHT THEN
    MAP_EVERY EXISTS_TAC [`V0 INTER (Vo:real^2->bool)`; `Xh:real`] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    TRY(ASM_SIMP_TAC[OPEN_INTER] THEN NO_TAC) THEN
    TRY(FIRST(map (fun v -> MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC v THEN
                            ASM_REWRITE_TAC[INTER_SUBSET] THEN NO_TAC)
                  [`V0:real^2->bool`; `Vo:real^2->bool`])) THEN
    TRY(REWRITE_TAC[IN_INTER] THEN CONJ_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th) &&
          not (can (find_term (aconv `V1:real^2->bool`)) (concl th)))) THEN
        REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `e:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_bp_T0zm`)) (concl th) &&
      can (find_term (aconv `(Fo:real->real^2->real^1) XR`)) (concl th))) THEN
    ASM_SIMP_TAC[]]
);;


(* ========================================================================= *)
(* Fragment f4: Step 4 of the proof of Theorem 4.6 (verification of the six *)
(* conclusions), from the certificate of the final profile.  The context    *)
(* ns_bp_ctx collects the data: outer family (Lemmas 4.8, 4.9) at radius    *)
(* XR = 110 (C Pstar)^10, inner profile (Prop 4.10) at amplitude C, the     *)
(* modification radii Xq < Xm < Y1 and the final profile (Ff, Uf, Pif).     *)
(* ========================================================================= *)

(* ns_bp_ctx is defined in f0. *)

let NS_BP_CTX_OUTERXR = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ns_bp_outerXR h lam Pstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo XR`,
  REWRITE_TAC[ns_bp_ctx] THEN MESON_TAC[NS_BP_OUTER_AT]);;

let NS_BP_S4_PARAMS = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> &0 < h /\ h < &1 / &100 /\ h < lam /\ &0 < lam /\ &0 < Lam /\ &0 < XR /\
         &0 < &4 / Lam /\ &4 / Lam < Xq /\ Xq < Xm /\ Xm < Xan /\
         Xan < XR * exp(--(&5)) /\ XR * exp(--(&5)) < XR /\ XR < XR * xgood /\
         XR * xgood < Y1 /\ Y1 < XR * be 1 /\
         &1 < xgood /\ xgood < al 1 /\
         al 1 < be 1 /\ be 1 < al 2 /\ al 2 < be 2 /\ be 2 < al 3 /\ al 3 < be 3 /\
         be 3 < al 4 /\ al 4 < be 4 /\ be 4 < xv /\ xv < xtail /\
         &0 < cpatch XR /\ &0 < cinf XR /\ &0 < t1 /\ &0 < Xq /\ Xm < Y1 /\
         XR * xv < exp(&3) * XR * xtail /\ Y1 < XR * xv`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_CTX_OUTERXR) THEN
  REWRITE_TAC[ns_bp_outerXR] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_outer; ns_bp_inner; ns_bp_fcert] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < XR` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ASSUME `!j. 1 <= j /\ j <= 4 ==> (al:num->real) j < be j`) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun n -> MP_TAC(SPEC n th)) [`1`;`2`;`3`;`4`]) THEN
  MP_TAC(ASSUME `!j. 1 <= j /\ j <= 3 ==> (be:num->real) j < al (j + 1)`) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun n -> MP_TAC(SPEC n th)) [`1`;`2`;`3`]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> concl th = `XR = &110 * (C * Pstar) pow 10`)) THEN
  SUBGOAL_THEN `exp(--(&5)) < &1 /\ &1 < exp(&3)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `XR * exp(--(&5)) < XR /\ XR < XR * xgood /\ XR * be 1 < XR * xv /\
                XR * xv < exp(&3) * XR * xtail`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      ASM_SIMP_TAC[REAL_LT_LMUL_EQ];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      ASM_SIMP_TAC[REAL_LT_LMUL_EQ];
      ASM_SIMP_TAC[REAL_LT_LMUL_EQ] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `XR * xtail` THEN
      ASM_SIMP_TAC[REAL_LT_LMUL_EQ] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; ARITH] THEN ASM_REAL_ARITH_TAC);;

(* The final profile is smooth and positive on boxes star-shaped toward the *)
(* axis that contain any compact strip [0, R] x [-1, 1].                     *)
let NS_BP_S4_FINAL_BOX = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> !R. &0 < R
             ==> ?V. open V /\ ns_bp_star V /\ ns_bp_cstrip (&0) R SUBSET V /\
                     (!w. w IN V ==> &0 < drop(Ff w)) /\
                     smooth_map_on V Ff /\ smooth_map_on V Uf /\ smooth_map_on V Pif`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_ctx; ns_bp_fcert] THEN STRIP_TAC THEN
  X_GEN_TAC `R:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Ff:real^2->real^1`; `W:real^2->bool`] NS_BP_OPEN_POSITIVE) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{w | w IN W /\ &0 < drop((Ff:real^2->real^1) w)}`; `&0`; `R + &1`]
                NS_BP_CSTRIP_BOX) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        check (fun th -> can (find_term ((=) `ns_bp_chalf (--d0)`)) (concl th))) THEN
      UNDISCH_TAC `w IN ns_bp_cstrip (&0) (R + &1)` THEN
      REWRITE_TAC[ns_bp_cstrip; ns_bp_chalf; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `w IN ns_bp_cstrip (&0) (R + &1)` THEN
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o
        check (fun th -> can (find_term ((=) `&0 < ns_pv (Ff:real^2->real^1) X eta`)) (concl th))) THEN
      ASM_REWRITE_TAC[ns_pv; VECTOR_2] THEN
      SUBGOAL_THEN `vector[(w:real^2)$1; w$2] = w` (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ns_bp_box (&0 - e) (R + &1) (&1 + e)` THEN
  REWRITE_TAC[NS_BP_BOX_OPEN] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_BP_BOX_STAR THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; ns_bp_cstrip; ns_bp_box; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    UNDISCH_TAC `ns_bp_box (&0 - e) (R + &1) (&1 + e) SUBSET
                 {w | w IN W /\ &0 < drop((Ff:real^2->real^1) w)}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_bp_box (&0 - e) (R + &1) (&1 + e) SUBSET
               {w | w IN W /\ &0 < drop((Ff:real^2->real^1) w)}` THEN
  SET_TAC[]);;

(* The radial pressure balance Pi_X = F^2 of the final profile (4.7), on    *)
(* X >= 0, abs eta <= 1, from Pif = Pi0 + Cp.                                *)
let NS_BP_S4_PI_X = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> !X eta. &0 <= X /\ abs eta <= &1 ==> ns_pX Pif X eta = ns_pv Ff X eta pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `X + &2` o MATCH_MP NS_BP_S4_FINAL_BOX) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= X + &2 ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[NS_BP_IN_CSTRIP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. &0 <= a /\ b <= X + &2
                ==> (\x. ns_pv (Ff:real^2->real^1) x eta pow 2) real_continuous_on
                    real_interval[a,b]` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN
    MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_fcert] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_BP_PX_FTC THEN
  MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `Pi0(eta:real) + ns_momCp (Ff:real^2->real^1) X eta`;
                        `&1`] THEN
  ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_01] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_momCp; GSYM REAL_ADD_ASSOC; REAL_EQ_ADD_LCANCEL] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_BP_OPEN_POS_STRIP = prove
 (`open {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`,
  SUBGOAL_THEN `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1} =
                {w | w$1 > &0} INTER {w | w$2 < &1} INTER {w | w$2 > -- &1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

(* The final pressure equals Pi0 + Cp on the open strip X > 0, abs eta < 1. *)
let NS_BP_S4_PRESS_EQ = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> (!w. &0 <= w$1 /\ abs(w$2) <= &1 ==> Pif w = ns_bp_press Pi0 Ff w) /\
         (!X eta. &0 < X /\ abs eta < &1
                  ==> ns_pv Pif X eta = ns_pv (ns_bp_press Pi0 Ff) X eta /\
                      ns_peta Pif X eta = ns_peta (ns_bp_press Pi0 Ff) X eta)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_ctx; ns_bp_fcert] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w:real^2. &0 <= w$1 /\ abs(w$2) <= &1 ==> Pif w = ns_bp_press Pi0 Ff w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM DROP_EQ; ns_bp_press; LIFT_DROP] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o
      check (fun th -> can (find_term ((=) `ns_momCp (Ff:real^2->real^1) X eta`)) (concl th))) THEN
    ASM_REWRITE_TAC[ns_pv] THEN
    SUBGOAL_THEN `vector[(w:real^2)$1; w$2] = w` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pv] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_peta] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}` THEN
    REWRITE_TAC[NS_BP_OPEN_POS_STRIP; IN_ELIM_THM; VECTOR_2] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]);;

(* Regular form = moment form for the final profile, abs eta < 1.           *)
let NS_BP_S4_BRIDGE = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> !X eta. &0 < X /\ abs eta < &1
                 ==> ns_profQs h Ff Uf X eta = ns_bp_Qm h Ff Uf X eta /\
                     ns_profNs h Uf Pif X eta = ns_bp_Nm h Ff Uf (ns_bp_press Pi0 Ff) X eta /\
                     ns_profps1 h Ff Uf X eta = ns_bp_ps1m h Ff Uf X eta /\
                     ns_profps2 h Ff Uf Pif X eta =
                     ns_bp_ps2m h Ff Uf (ns_bp_press Pi0 Ff) X eta /\
                     ns_profT0th h Ff Uf X eta = ns_bp_T0thm h Ff Uf X eta /\
                     ns_profT0z h Ff Uf Pif X eta =
                     ns_bp_T0zm h Ff Uf (ns_bp_press Pi0 Ff) X eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `X + &1` o MATCH_MP NS_BP_S4_FINAL_BOX) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PI_X) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PRESS_EQ) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `V:real^2->bool`; `Ff:real^2->real^1`; `Uf:real^2->real^1`;
                 `Pif:real^2->real^1`; `X:real`; `eta:real`] NS_BP_BRIDGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
        `(s:real^2->bool) SUBSET V ==> (t:real^2->bool) SUBSET s ==> t SUBSET V`)) THEN
      REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
          check (fun th -> can (find_term ((=) `ns_bp_cstrip (&0) (X + &1)`)) (concl th))) THEN
        REWRITE_TAC[NS_BP_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ns_bp_Nm h (Ff:real^2->real^1) Uf Pif X eta =
                ns_bp_Nm h Ff Uf (ns_bp_press Pi0 Ff) X eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_Nm] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o
      check (fun th -> can (find_term ((=) `ns_peta (Pif:real^2->real^1) X eta`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_profps1; ns_profps2; ns_bp_ps1m; ns_bp_ps2m; ns_profT0th; ns_profT0z;
                  ns_bp_T0thm; ns_bp_T0zm]);;

(* One open set around (0,oo) x [-1,1] on which the final pair, its five    *)
(* cumulative integrals and the axis datum are smooth.                       *)
let NS_BP_S4_FINAL_MOM_SMOOTH = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ?V. open V /\ {w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET V /\
             V SUBSET {w:real^2 | &0 < w$1} /\
             (!w. w IN V ==> &0 < drop(Ff w)) /\
             smooth_map_on V Ff /\ smooth_map_on V Uf /\ smooth_map_on V Pif /\
             smooth_map_on V (ns_bp_mmap (ns_momM Uf)) /\
             smooth_map_on V (ns_bp_mmap (ns_momI Ff)) /\
             smooth_map_on V (ns_bp_mmap (ns_momJ Ff Uf)) /\
             smooth_map_on V (ns_bp_mmap (ns_momS Ff Uf)) /\
             smooth_map_on V (ns_bp_mmap (ns_momCp Ff)) /\
             smooth_map_on V (\w:real^2. lift(Pi0(w$2)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_FINAL_BOX) THEN
  DISCH_THEN(X_CHOOSE_TAC `VV:real->real^2->bool` o
             REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_outer] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `O:real^1->bool`] NS_BP_LIFT_COMP_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `U = UNIONS {VV R INTER {w:real^2 | &0 < w$1} | &0 < R}` THEN
  EXISTS_TAC `(U:real^2->bool) INTER {w:real^2 | lift(w$2) IN O}` THEN
  SUBGOAL_THEN `open (U:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN MATCH_MP_TAC OPEN_UNIONS THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. w IN U ==> ?R. &0 < R /\ w IN VV R /\ &0 < w$1`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC; IN_INTER; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[OPEN_INTER] THEN REPEAT CONJ_TAC THENL
   ([REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC; IN_INTER; IN_ELIM_THM] THEN
      EXISTS_TAC `(w:real^2)$1 + &1` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(w:real^2)$1 + &1` o
        check (fun th -> can (find_term ((=) `VV:real->real^2->bool`)) (concl th) &&
                         is_forall(concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP]];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    REWRITE_TAC[IN_INTER] THEN ASM_MESON_TAC[]] @ replicate ALL_TAC 9) THEN
  EXPAND_TAC "U" THEN
  FIRST [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
         EXISTS_TAC `{w:real^2 | lift(w$2) IN O}` THEN
         ASM_REWRITE_TAC[INTER_SUBSET] THEN NO_TAC;
         ALL_TAC] THEN
  MATCH_MP_TAC NS_BP_SMOOTH_ON_UNIONS THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `R:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `R:real` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `VV:real->real^2->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(VV:real->real^2->bool) R`; `Ff:real^2->real^1`; `Uf:real^2->real^1`]
                NS_BP_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(VV:real->real^2->bool) R` THEN
  ASM_REWRITE_TAC[INTER_SUBSET]);;

(* Lemma 4.4 (i) at Y1: beyond the modified interval the final profile has  *)
(* the cumulative integrals and all moment-form quantities of the outer     *)
(* profile.                                                                  *)
let NS_BP_S4_OUTER_AGREE = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> !X eta. Y1 <= X /\ abs eta <= &1
                 ==> ns_momM (Uo XR) X eta = ns_momM Uf X eta /\
                     ns_momI (Fo XR) X eta = ns_momI Ff X eta /\
                     ns_momJ (Fo XR) (Uo XR) X eta = ns_momJ Ff Uf X eta /\
                     ns_momS (Fo XR) (Uo XR) X eta = ns_momS Ff Uf X eta /\
                     ns_momCp (Fo XR) X eta = ns_momCp Ff X eta /\
                     ns_bp_deta (ns_momM (Uo XR)) X eta = ns_bp_deta (ns_momM Uf) X eta /\
                     ns_bp_deta (ns_momI (Fo XR)) X eta = ns_bp_deta (ns_momI Ff) X eta /\
                     ns_bp_deta (ns_momJ (Fo XR) (Uo XR)) X eta =
                     ns_bp_deta (ns_momJ Ff Uf) X eta /\
                     ns_bp_deta (ns_momS (Fo XR) (Uo XR)) X eta =
                     ns_bp_deta (ns_momS Ff Uf) X eta /\
                     ns_pv (ns_bp_press Pi0 (Fo XR)) X eta = ns_pv (ns_bp_press Pi0 Ff) X eta /\
                     ns_peta (ns_bp_press Pi0 (Fo XR)) X eta =
                     ns_peta (ns_bp_press Pi0 Ff) X eta /\
                     ns_bp_V0m h (Uo XR) X eta = ns_bp_V0m h Uf X eta /\
                     ns_bp_Qm h (Fo XR) (Uo XR) X eta = ns_bp_Qm h Ff Uf X eta /\
                     ns_bp_Nm h (Fo XR) (Uo XR) (ns_bp_press Pi0 (Fo XR)) X eta =
                     ns_bp_Nm h Ff Uf (ns_bp_press Pi0 Ff) X eta /\
                     ns_bp_ps1m h (Fo XR) (Uo XR) X eta = ns_bp_ps1m h Ff Uf X eta /\
                     ns_bp_ps2m h (Fo XR) (Uo XR) (ns_bp_press Pi0 (Fo XR)) X eta =
                     ns_bp_ps2m h Ff Uf (ns_bp_press Pi0 Ff) X eta /\
                     ns_profa (Fo XR) X eta = ns_profa Ff X eta /\
                     ns_profbs (Fo XR) (Uo XR) X eta = ns_profbs Ff Uf X eta /\
                     ns_bp_T0thm h (Fo XR) (Uo XR) X eta = ns_bp_T0thm h Ff Uf X eta /\
                     ns_bp_T0zm h (Fo XR) (Uo XR) (ns_bp_press Pi0 (Fo XR)) X eta =
                     ns_bp_T0zm h Ff Uf (ns_bp_press Pi0 Ff) X eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `Vf:real^2->bool` STRIP_ASSUME_TAC o
              MATCH_MP NS_BP_S4_FINAL_MOM_SMOOTH) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_FINAL_BOX) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_CTX_OUTERXR) THEN
  REWRITE_TAC[ns_bp_outerXR] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_fcert] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> concl th = `XR = &110 * (C * Pstar) pow 10`)) THEN
  MP_TAC(ISPECL [`h:real`; `Y1:real`; `(Fo:real->real^2->real^1) XR`;
                 `(Uo:real->real^2->real^1) XR`; `Ff:real^2->real^1`; `Uf:real^2->real^1`;
                 `Pi0:real->real`] NS_LEMMA_4_4_I) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      EXISTS_TAC `(V:real^2->bool) INTER Vf` THEN
      ASM_SIMP_TAC[OPEN_INTER; SUBSET_INTER] THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      FIRST [EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET] THEN NO_TAC;
             EXISTS_TAC `Vf:real^2->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o
          check (fun th -> can (find_term ((=) `drop((Ff:real^2->real^1) w)`)) (concl th))) THEN
        REWRITE_TAC[ns_pv] THEN DISCH_THEN MATCH_MP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
          check (fun th -> can (find_term ((=) `Vf:real^2->bool`)) (concl th) &&
                           can (find_term ((=) `abs((w:real^2)$2) <= &1`)) (concl th))) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`X + &1`] (ASSUME `!R. &0 < R
             ==> ?V. open V /\ ns_bp_star V /\ ns_bp_cstrip (&0) R SUBSET V /\
                     (!w. w IN V ==> &0 < drop((Ff:real^2->real^1) w)) /\
                     smooth_map_on V Ff /\ smooth_map_on V (Uf:real^2->real^1) /\
                     smooth_map_on V (Pif:real^2->real^1)`)) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      MP_TAC(ISPECL [`V':real^2->bool`; `Ff:real^2->real^1`; `Uf:real^2->real^1`;
                     `X:real`; `eta:real`] NS_BP_INTEGRANDS_INTEGRABLE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
          check (fun th -> can (find_term ((=) `ns_bp_cstrip (&0) (X + &1)`)) (concl th))) THEN
        REWRITE_TAC[NS_BP_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
        SIMP_TAC[]] THEN
      ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN
      ASM_SIMP_TAC[VECTOR_2];
      ASM_SIMP_TAC[]];
    SIMP_TAC[]]);;

(* The final profile inherits the moment identities (4.28) of the outer     *)
(* profile: the three limits.                                                *)
let NS_BP_S4_LIMITS = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> !eta. abs eta <= &1
               ==> ((\X. ns_momM Uf X eta) ---> &0) at_posinfinity /\
                   ((\X. ns_momJ Ff Uf X eta) ---> &0) at_posinfinity /\
                   ((\X. ns_momS Ff Uf X eta) ---> &0) at_posinfinity`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_OUTER_AGREE) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_CTX_OUTERXR) THEN
  REWRITE_TAC[ns_bp_outerXR] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
    can (find_term ((=) `at_posinfinity`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THENL
   [EXISTS_TAC `\X. ns_momM ((Uo:real->real^2->real^1) XR) X eta`;
    EXISTS_TAC `\X. ns_momJ ((Fo:real->real^2->real^1) XR) ((Uo:real->real^2->real^1) XR) X eta`;
    EXISTS_TAC `\X. ns_momS ((Fo:real->real^2->real^1) XR) ((Uo:real->real^2->real^1) XR) X eta`] THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `Y1:real` THEN
  REWRITE_TAC[real_ge] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o check (fun th ->
    can (find_term ((=) `ns_bp_T0thm`)) (concl th))) THEN
  ASM_SIMP_TAC[]);;

(* The canonical pressure (4.25) of the final profile.                       *)
let NS_BP_S4_PRESSURE = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> !X eta. &0 <= X /\ abs eta <= &1
                 ==> (\x. ns_pv Ff x eta pow 2) real_integrable_on {x | X <= x} /\
                     ns_pv Pif X eta = --(real_integral {x | X <= x} (\x. ns_pv Ff x eta pow 2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_FINAL_BOX) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_CTX_OUTERXR) THEN
  REWRITE_TAC[ns_bp_outerXR] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_fcert] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> concl th = `XR = &110 * (C * Pstar) pow 10`)) THEN
  MP_TAC(ISPECL [`\x. ns_pv (Ff:real^2->real^1) x eta pow 2`;
                 `\x. ns_pv ((Fo:real->real^2->real^1) XR) x eta pow 2`;
                 `Y1:real`; `(Pi0:real->real) eta`; `X:real`] NS_BP_TAIL_GEN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `vector[x:real;eta]:real^2` o check (fun th ->
        can (find_term (aconv `Y1 <= (w:real^2)$1`)) (concl th))) THEN
      REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
        can (find_term (aconv `(Pi0:real->real) eta`)) (concl th) &&
        can (find_term (aconv `{x:real | &0 <= x}`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `b + &1` o check (fun th ->
          can (find_term (aconv `ns_bp_star`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
        MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN
        MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `V':real^2->bool` THEN
        ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `ns_bp_cstrip (&0) (b + &1)`)) (concl th))) THEN
        REWRITE_TAC[NS_BP_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
        MAP_EVERY EXISTS_TAC [`&0`; `b:real`] THEN
        REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`b:real`; `eta:real`] o check (fun th ->
          can (find_term (aconv `ns_profH ((Fo:real->real^2->real^1) XR)`)) (concl th) &&
          can (find_term (aconv `real_interval[&0,X]`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
      FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
        can (find_term (aconv `ns_momCp (Ff:real^2->real^1) Y1 eta`)) (concl th))) THEN
      ASM_REWRITE_TAC[ns_momCp] THEN SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
        can (find_term (aconv `(Pi0:real->real) eta`)) (concl th) &&
        can (find_term (aconv `{x:real | &0 <= x}`)) (concl th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
    can (find_term (aconv `ns_pv (Pif:real^2->real^1) X eta`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `Pi0(eta:real) + real_integral (real_interval[&0,X])
                 (\x. ns_pv (Ff:real^2->real^1) x eta pow 2) =
               --real_integral {x | X <= x} (\x. ns_pv Ff x eta pow 2)` THEN
  REWRITE_TAC[ns_momCp]);;

(* The renormalized angular moment (4.28) of the final profile.              *)
let NS_BP_S4_ANGULAR = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> !eta. abs eta <= &1
               ==> (\X. ns_profH Ff X eta - sqrt(&2 * X) * cinf XR * X rpow (--(&1 / &2 + h)))
                     real_integrable_on {X | &0 <= X} /\
                   real_integral {X | &0 <= X}
                     (\X. ns_profH Ff X eta - sqrt(&2 * X) * cinf XR * X rpow (--(&1 / &2 + h))) =
                   &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_FINAL_BOX) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_CTX_OUTERXR) THEN
  REWRITE_TAC[ns_bp_outerXR] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_fcert] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> concl th = `XR = &110 * (C * Pstar) pow 10`)) THEN
  ABBREV_TAC `Hp = \X. sqrt(&2 * X) * (cinf:real->real) XR * X rpow (--(&1 / &2 + h))` THEN
  SUBGOAL_THEN `!X. sqrt(&2 * X) * (cinf:real->real) XR * X rpow (--(&1 / &2 + h)) = Hp X`
  (fun th -> REWRITE_TAC[th] THEN RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [EXPAND_TAC "Hp" THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
    can (find_term (aconv `at_posinfinity`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!b. &0 <= b ==> (\X. ns_profH ((Fo:real->real^2->real^1) XR) X eta)
                                  real_integrable_on real_interval[&0,b]` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`b:real`; `eta:real`] o check (fun th ->
      can (find_term (aconv `ns_profH ((Fo:real->real^2->real^1) XR)`)) (concl th) &&
      can (find_term (aconv `real_interval[&0,X]`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. &0 <= a /\ a <= b ==> (\X. ns_profH (Ff:real^2->real^1) X eta)
                                            real_integrable_on real_interval[a,b]` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b + &1` o check (fun th ->
      can (find_term (aconv `ns_bp_star`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN REWRITE_TAC[ns_profH] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN
    MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `V':real^2->bool` THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      can (find_term (aconv `ns_bp_cstrip (&0) (b + &1)`)) (concl th))) THEN
    REWRITE_TAC[NS_BP_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. &0 <= a /\ a <= b
                ==> (\X. ns_profH ((Fo:real->real^2->real^1) XR) X eta - Hp X)
                    real_integrable_on real_interval[a,b]` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN
    EXISTS_TAC `{X:real | &0 <= X}` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\X. ns_profH (Ff:real^2->real^1) X eta - (Hp:real->real) X`;
                 `\X. ns_profH ((Fo:real->real^2->real^1) XR) X eta - (Hp:real->real) X`;
                 `Y1:real`; `&0`; `&0`] NS_BP_TAIL_GEN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN REWRITE_TAC[ns_profH; ns_pv] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `vector[x:real;eta]:real^2` o check (fun th ->
        can (find_term (aconv `Y1 <= (w:real^2)$1`)) (concl th))) THEN
      REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `&0 <= b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(\X. ns_profH (Ff:real^2->real^1) X eta - (Hp:real->real) X) =
                    (\X. (ns_profH Ff X eta - ns_profH ((Fo:real->real^2->real^1) XR) X eta) +
                         (ns_profH (Fo XR) X eta - Hp X))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_ADD THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
      MAP_EVERY EXISTS_TAC [`&0`; `b:real`] THEN
      ASM_SIMP_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 <= Y1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`\X. ns_profH (Ff:real^2->real^1) X eta - ns_profH ((Fo:real->real^2->real^1) XR) X eta`;
                     `\X. ns_profH ((Fo:real->real^2->real^1) XR) X eta - (Hp:real->real) X`;
                     `real_interval[&0,Y1]`] REAL_INTEGRAL_ADD) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN ASM_SIMP_TAC[REAL_LE_REFL];
          ASM_SIMP_TAC[REAL_LE_REFL]];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `(a - b) + (b - c) = a - c:real`] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`\X. ns_profH (Ff:real^2->real^1) X eta`;
                     `\X. ns_profH ((Fo:real->real^2->real^1) XR) X eta`;
                     `real_interval[&0,Y1]`] REAL_INTEGRAL_SUB) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LE_REFL]; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
        can (find_term (aconv `ns_momI (Ff:real^2->real^1) Y1 eta`)) (concl th))) THEN
      ASM_REWRITE_TAC[ns_momI] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      NS_BP_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC;
      UNDISCH_TAC `real_integral {X | &0 <= X}
                     (\X. ns_profH ((Fo:real->real^2->real^1) XR) X eta - (Hp:real->real) X) = &0` THEN
      NS_BP_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_INTEGRAL_REFL] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    UNDISCH_TAC `&0 + &0 =
                 --real_integral {x | &0 <= x}
                     (\X. ns_profH (Ff:real^2->real^1) X eta - (Hp:real->real) X)` THEN
    NS_BP_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC]);;

(* Lemma 4.9 applied to the final profile.                                    *)
let NS_BP_S4_EDGE = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> (!X eta. exp(&3) * XR * xtail <= X /\ abs eta <= &1
                  ==> ns_bp_T0thm h Ff Uf X eta = &0 /\ ns_bp_T0zm h Ff Uf Pif X eta = &0) /\
         (?kappao. &0 < kappao /\
            !X eta. exp(&1 / &2) * XR * xtail <= X /\ X < exp(&3) * XR * xtail /\ abs eta <= &1
                    ==> ns_bp_admm h Ff Uf Pif X eta /\ ns_profbs Ff Uf X eta = &0 /\
                        &2 + h < ns_profa Ff X eta /\ ns_profa Ff X eta <= &2 + &2 * h /\
                        &0 < ns_bp_T0thm h Ff Uf X eta /\
                        kappao <= &2 - (ns_profa Ff X eta - &2) *
                                       (ns_bp_T0zm h Ff Uf Pif X eta / ns_bp_T0thm h Ff Uf X eta) pow 2) /\
         (?eps c (bth:real^2->real^1) (bz:real^2->real^1).
            &0 < eps /\ eps < &1 /\ &0 < c /\
            (?W. open W /\ ns_bp_cstrip (&0) eps SUBSET W /\
                 smooth_map_on W bth /\ smooth_map_on W bz) /\
            (!y eta. &0 <= y /\ y <= eps /\ abs eta <= &1 ==> c <= drop(bth(vector[y; eta]))) /\
            (!X eta. exp(&3) * XR * xtail * exp(--eps) <= X /\ X < exp(&3) * XR * xtail /\
                     abs eta <= &1
                     ==> ns_bp_T0thm h Ff Uf X eta =
                         exp(--(&4 / log(exp(&3) * XR * xtail / X) pow 2)) /
                         log(exp(&3) * XR * xtail / X) pow 3 *
                         drop(bth(vector[log(exp(&3) * XR * xtail / X); eta])) /\
                         ns_bp_T0zm h Ff Uf Pif X eta =
                         exp(--(&4 / log(exp(&3) * XR * xtail / X) pow 2)) *
                         log(exp(&3) * XR * xtail / X) pow 3 *
                         drop(bz(vector[log(exp(&3) * XR * xtail / X); eta]))) /\
            (!l. ALL (\i. 1 <= i /\ i <= 2) l
                 ==> ?C m. !X eta. exp(&3) * XR * xtail * exp(--eps) <= X /\
                                   X < exp(&3) * XR * xtail /\ abs eta < &1
                                   ==> norm(iterated_partial l (ns_bp_T0vecm h Ff Uf Pif) (vector[X; eta]))
                                       <= C * exp(--(&4 / log(exp(&3) * XR * xtail / X) pow 2)) *
                                          log(exp(&3) * XR * xtail / X) rpow (--(&m))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PI_X) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_LIMITS) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_ANGULAR) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PRESSURE) THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_fcert] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> concl th = `XR = &110 * (C * Pstar) pow 10`)) THEN
  SUBGOAL_THEN `?V. open V /\ ns_bp_chalf (&0) SUBSET V /\
                    smooth_map_on V (Ff:real^2->real^1) /\ smooth_map_on V (Uf:real^2->real^1) /\
                    smooth_map_on V (Pif:real^2->real^1)` ASSUME_TAC THENL
   [EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_chalf (--d0)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_bp_chalf; SUBSET; IN_ELIM_THM] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. XR * xtail <= X /\ abs eta <= &1
                ==> ns_pv (Ff:real^2->real^1) X eta = ns_pv ((Fo:real->real^2->real^1) XR) X eta /\
                    ns_pv (Uf:real^2->real^1) X eta = ns_pv ((Uo:real->real^2->real^1) XR) X eta`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
      can (find_term (aconv `Y1 <= (w:real^2)$1`)) (concl th))) THEN
    REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `XR * xtail` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LT_TRANS THEN
      EXISTS_TAC `XR * xv` THEN ASM_SIMP_TAC[REAL_LT_LMUL_EQ];
      SIMP_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `ns_bp_outer_edge h Rstar xtail (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_outer_edge] THEN
  DISCH_THEN(MP_TAC o SPECL [`XR:real`; `Ff:real^2->real^1`; `Uf:real^2->real^1`;
                             `Pif:real^2->real^1`]) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[]);;

(* Beyond Xm the final pressure is Pi0 + Cp for every eta, so the moment     *)
(* form with Pif is the moment form with ns_bp_press Pi0 Ff.                 *)
let NS_BP_S4_PIF_PRESS = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> (!w. Xm < w$1 ==> ns_bp_T0vecm h Ff Uf Pif w = ns_bp_T0vecm h Ff Uf (ns_bp_press Pi0 Ff) w) /\
         (!X eta. Xm < X
                  ==> ns_bp_Nm h Ff Uf Pif X eta = ns_bp_Nm h Ff Uf (ns_bp_press Pi0 Ff) X eta /\
                      ns_bp_ps2m h Ff Uf Pif X eta = ns_bp_ps2m h Ff Uf (ns_bp_press Pi0 Ff) X eta /\
                      ns_bp_T0zm h Ff Uf Pif X eta = ns_bp_T0zm h Ff Uf (ns_bp_press Pi0 Ff) X eta /\
                      (ns_bp_admm h Ff Uf Pif X eta <=>
                       ns_bp_admm h Ff Uf (ns_bp_press Pi0 Ff) X eta))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_ctx; ns_bp_fcert] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!X eta. Xm < X
                ==> ns_pv (Pif:real^2->real^1) X eta = ns_pv (ns_bp_press Pi0 Ff) X eta /\
                    ns_peta Pif X eta = ns_peta (ns_bp_press Pi0 Ff) X eta`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_pv] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ns_peta] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `{w:real^2 | w$1 > Xm}` THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM; VECTOR_2; real_gt] THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. Xm < X
                ==> ns_bp_Nm h (Ff:real^2->real^1) Uf Pif X eta =
                    ns_bp_Nm h Ff Uf (ns_bp_press Pi0 Ff) X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_Nm] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_T0vecm; ns_bp_T0zm; ns_bp_ps2m] THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[ns_bp_ps2m; ns_bp_T0zm; ns_bp_admm]]);;

(* The admissible cone (moment form) for the final profile throughout the   *)
(* open annulus Xa < X < Xb, abs eta <= 1.                                   *)
let NS_BP_S4_CONE = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> !X eta. &4 / Lam < X /\ X < exp(&3) * XR * xtail /\ abs eta <= &1
                 ==> ns_bp_admm h Ff Uf (ns_bp_press Pi0 Ff) X eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_EDGE) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PIF_PRESS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_OUTER_AGREE) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_CTX_OUTERXR) THEN
  REWRITE_TAC[ns_bp_outerXR] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_fcert; ns_bp_inner] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> concl th = `XR = &110 * (C * Pstar) pow 10`)) THEN
  ASM_CASES_TAC `X < Xm` THENL
   [MP_TAC(ISPECL [`h:real`; `Ff:real^2->real^1`; `Uf:real^2->real^1`; `Fi:real^2->real^1`;
                   `Ui:real^2->real^1`; `Pi0:real->real`; `Xm:real`; `X:real`; `eta:real`]
                  NS_BP_LOCAL_MOMENT_FORM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[ns_bp_admm; ns_admissible_cone] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        can (find_term (aconv `ns_bp_relm`)) (concl th))) THEN
      REWRITE_TAC[ns_bp_relm] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        can (find_term (aconv `Xan:real`)) (concl th) &&
        can (find_term (aconv `&2 < ns_profa (Fi:real^2->real^1) X eta +
                         ns_profbs Fi (Ui:real^2->real^1) X eta pow 2 / ns_profa Fi X eta`)) (concl th))) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `X <= Y1` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `X <= exp(&1 / &2) * XR * xtail` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      can (find_term (aconv `ns_bp_T0thm`)) (concl th) && is_forall(concl th) &&
      can (find_term (aconv `ns_profa`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    REWRITE_TAC[ns_bp_admm] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      (let l = lhs(concl th) in
       let hd = fst(strip_comb l) in
       is_const hd && mem (fst(dest_const hd)) ["ns_profa"; "ns_profbs"; "ns_bp_ps1m"; "ns_bp_ps2m"])))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      can (find_term (aconv `ns_cone_U`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      can (find_term (aconv `(XR:real) * xgood`)) (concl th) &&
      can (find_term (aconv `mu:real`)) (concl th))) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    REWRITE_TAC[ns_admissible_cone; ns_relaxed_cone] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
    can (find_term (aconv `kappao:real`)) (concl th) && is_forall(concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `Xm < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

(* Theorem 4.6 (ii): support of the stress (regular form).                   *)
let NS_BP_S4_T0_SUPPORT = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> (!X eta. &0 < X /\ abs eta < &1 /\ (X <= &4 / Lam \/ exp(&3) * XR * xtail <= X)
                  ==> ns_profT0th h Ff Uf X eta = &0 /\ ns_profT0z h Ff Uf Pif X eta = &0) /\
         (!X eta. &4 / Lam < X /\ X < exp(&3) * XR * xtail /\ abs eta < &1
                  ==> ~(ns_profT0th h Ff Uf X eta = &0 /\ ns_profT0z h Ff Uf Pif X eta = &0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_BRIDGE) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_EDGE) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PIF_PRESS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_CONE) THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_fcert; ns_bp_inner] THEN STRIP_TAC THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THENL
   [MP_TAC(ISPECL [`h:real`; `Ff:real^2->real^1`; `Uf:real^2->real^1`; `Fi:real^2->real^1`;
                   `Ui:real^2->real^1`; `Pi0:real->real`; `Xm:real`; `X:real`; `eta:real`]
                  NS_BP_LOCAL_MOMENT_FORM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      can (find_term (aconv `ns_bp_T0thm h (Fi:real^2->real^1) Ui X eta`)) (concl th) &&
      can (find_term (aconv `&4 / Lam`)) (concl th) && is_forall(concl th))) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `Xm < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      can (find_term (aconv `ns_bp_T0zm h (Ff:real^2->real^1) Uf (Pif:real^2->real^1) X eta`)) (concl th) &&
      is_forall(concl th) && can (find_term (aconv `exp(&3)`)) (concl th) &&
      not(can (find_term (aconv `kappao:real`)) (concl th)) &&
      not(can (find_term (aconv `log`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      can (find_term (aconv `Xm:real`)) (concl th) &&
      can (find_term (aconv `ns_bp_T0zm h (Ff:real^2->real^1) Uf (Pif:real^2->real^1) X eta`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `&4 / Lam` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs eta <= &1` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[ns_bp_T0thm; ns_bp_T0zm] THEN MATCH_MP_TAC NS_BP_ADM_T0_NZ THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        can (find_term (aconv `&0 < ns_pv (Ff:real^2->real^1) X eta`)) (concl th))) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[GSYM ns_bp_admm] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `exp(&3)`)) (concl th) &&
        can (find_term (aconv `ns_bp_admm`)) (concl th))) THEN
      ASM_REWRITE_TAC[]]]);;

(* Theorem 4.6 (v), (vi): beyond Xv, the heat exterior, the patches.         *)
let NS_BP_S4_EXTERIOR = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> (!X eta. XR * xv <= X /\ abs eta < &1
                  ==> ns_pv Uf X eta = &0 /\ ns_profV0 h Uf X eta = &0 /\
                      ns_momM Uf X eta = &0 /\ ns_momJ Ff Uf X eta = &0) /\
         (!X eta. exp(&3) * XR * xtail <= X /\ abs eta < &1
                  ==> ns_profE Ff X eta =
                      cinf XR * X rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / X)) /\
         (!X eta. ((XR * (&2 * al 3 + be 3) / &3 <= X /\ X <= XR * (al 3 + &2 * be 3) / &3) \/
                   (XR * (&2 * al 4 + be 4) / &3 <= X /\ X <= XR * (al 4 + &2 * be 4) / &3)) /\
                  abs eta < &1
                  ==> ns_pv Uf X eta = &0 /\
                      ns_profE Ff X eta = cpatch XR * inv(&1 + eta pow 2) * X rpow (--(&1 / &2 + lam)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_OUTER_AGREE) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_FINAL_BOX) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_CTX_OUTERXR) THEN
  REWRITE_TAC[ns_bp_outerXR] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_fcert] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> concl th = `XR = &110 * (C * Pstar) pow 10`)) THEN
  SUBGOAL_THEN `!X eta. Y1 <= X ==> ns_pv (Ff:real^2->real^1) X eta = ns_pv ((Fo:real->real^2->real^1) XR) X eta /\
                                     ns_pv (Uf:real^2->real^1) X eta = ns_pv ((Uo:real->real^2->real^1) XR) X eta /\
                                     ns_profE Ff X eta = ns_profE (Fo XR) X eta`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_pv; ns_profE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
      can (find_term (aconv `Y1 <= (w:real^2)$1`)) (concl th))) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `Y1 < exp(&3) * XR * xtail` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `XR * xv` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `Y1 <= X` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `exp(&3) * XR * xtail` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      can (find_term (aconv `ns_heat_H`)) (concl th))) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `(XR:real) * al 3 < XR * (&2 * al 3 + be 3) / &3 /\
                  XR * (al 3 + &2 * be 3) / &3 < XR * be 3 /\
                  XR * al 4 < XR * (&2 * al 4 + be 4) / &3 /\
                  XR * (al 4 + &2 * be 4) / &3 < XR * be 4 /\
                  Y1 < XR * al 3 /\ XR * al 3 < XR * al 4`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN ASM_SIMP_TAC[REAL_LT_LMUL_EQ] THEN
      REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
      MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `XR * be 1` THEN
      ASM_SIMP_TAC[REAL_LT_LMUL_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `Y1 <= X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(XR * (&2 * al 3 + be 3) / &3 <= X /\ X <= XR * (al 3 + &2 * be 3) / &3) \/
                 (XR * (&2 * al 4 + be 4) / &3 <= X /\ X <= XR * (al 4 + &2 * be 4) / &3)` THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`3`; `X:real`; `eta:real`] o check (fun th ->
        can (find_term (aconv `(cpatch:real->real) XR`)) (concl th) && is_forall(concl th))) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      FIRST_X_ASSUM(MP_TAC o SPECL [`4`; `X:real`; `eta:real`] o check (fun th ->
        can (find_term (aconv `(cpatch:real->real) XR`)) (concl th) && is_forall(concl th))) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]]]] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Y1 <= X /\ &0 < X` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
    can (find_term (aconv `ns_bp_V0m`)) (concl th) && is_forall(concl th) &&
    can (find_term (aconv `Y1:real`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
    can (find_term (aconv `(XR:real) * xv`)) (concl th) && is_forall(concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_momM (Uf:real^2->real^1) X eta = &0 /\ ns_momJ (Ff:real^2->real^1) Uf X eta = &0 /\
                ns_pv Uf X eta = &0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X + &1` o check (fun th ->
    can (find_term (aconv `ns_bp_star`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `!x. x IN real_interval[&0,X] ==> vector[x;eta]:real^2 IN V'` ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      can (find_term (aconv `ns_bp_cstrip (&0) (X + &1)`)) (concl th))) THEN
    REWRITE_TAC[NS_BP_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V':real^2->bool`; `Uf:real^2->real^1`; `X:real`; `eta:real`]
                NSMF_AVG_MOMENT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ns_momM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V':real^2->bool`; `Ff:real^2->real^1`; `Uf:real^2->real^1`]
                NS_BP_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`X:real`; `eta:real`] o last o CONJUNCTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `ns_bp_deta (ns_momM ((Uo:real->real^2->real^1) XR)) X eta = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_BP_DETA_ZERO THEN EXISTS_TAC `&1 - abs eta` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        can (find_term (aconv `{w:real^2 | &0 < w$1 /\ abs(w$2) <= &1}`)) (concl th))) THEN
      REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `e:real`] o check (fun th ->
      can (find_term (aconv `(XR:real) * xv`)) (concl th) && is_forall(concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_profV0] THEN
  SUBGOAL_THEN `ns_avg (Uf:real^2->real^1) X eta = &0 /\ ns_avg_eta Uf X eta = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(REAL_FIELD `!x a. &0 < x /\ x * a = &0 ==> a = &0`) THEN
    EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* Theorem 4.6 (i): smoothness across the axis and bounded derivatives.      *)
let NS_BP_S4_REG = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> (?d0 V. &0 < d0 /\ open V /\ {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} SUBSET V /\
                 smooth_map_on V Ff /\ smooth_map_on V Uf /\ smooth_map_on V Pif /\
                 smooth_map_on V (\w. lift(ns_profV0X h Uf (w$1) (w$2)))) /\
         (!R l. ALL (\i. 1 <= i /\ i <= 2) l
                ==> ?M. !w. w IN ns_strip (&0) R
                            ==> norm(iterated_partial l Ff w) <= M /\
                                norm(iterated_partial l Uf w) <= M /\
                                norm(iterated_partial l Pif w) <= M /\
                                norm(iterated_partial l (\w. lift(ns_profV0X h Uf (w$1) (w$2))) w) <= M)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_fcert] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!R. &0 < R ==> ?e. &0 < e /\ e <= &1 /\ ns_bp_box (--(d0 / &2) - e) R (&1 + e) SUBSET W`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`W:real^2->bool`; `--(d0 / &2)`; `R:real`] NS_BP_HALFSTRIP_BOX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_chalf (--d0)` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_bp_chalf; SUBSET; IN_ELIM_THM] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `min e (&1)` THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_box (--(d0 / &2) - e) R (&1 + e)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `ee:real->real` o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN
   `!R. &0 < R ==> open(ns_bp_box (--(d0 / &2) - ee R) R (&1 + ee R)) /\
                   smooth_map_on (ns_bp_box (--(d0 / &2) - ee R) R (&1 + ee R)) (Ff:real^2->real^1) /\
                   smooth_map_on (ns_bp_box (--(d0 / &2) - ee R) R (&1 + ee R)) (Uf:real^2->real^1) /\
                   smooth_map_on (ns_bp_box (--(d0 / &2) - ee R) R (&1 + ee R)) (Pif:real^2->real^1) /\
                   smooth_map_on (ns_bp_box (--(d0 / &2) - ee R) R (&1 + ee R))
                     (\w. lift(ns_profV0X h Uf (w$1) (w$2)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `R:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[NS_BP_BOX_OPEN] THEN
    SUBGOAL_THEN `smooth_map_on (ns_bp_box (--(d0 / &2) - ee R) R (&1 + ee R)) (Uf:real^2->real^1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_BP_V0X_SMOOTH THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `d0 / &2` THEN
    EXISTS_TAC `UNIONS {ns_bp_box (--(d0 / &2) - ee R) R (&1 + ee R) | &0 < R}` THEN
    SUBGOAL_THEN `open (UNIONS {ns_bp_box (--(d0 / &2) - ee R) R (&1 + ee R) | &0 < R})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC OPEN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC; NS_BP_BOX_OPEN]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_GSPEC; IN_ELIM_THM] THEN
      X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN EXISTS_TAC `abs((w:real^2)$1) + &1` THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `abs((w:real^2)$1) + &1` o check (fun th ->
        can (find_term (aconv `ee:real->real`)) (concl th) &&
        can (find_term (aconv `W:real^2->bool`)) (concl th))) THEN
      ANTS_TAC THENL [REAL_ARITH_TAC; STRIP_TAC] THEN
      REWRITE_TAC[ns_bp_box; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_BP_SMOOTH_LOCAL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:real^2` THEN REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ns_bp_box (--(d0 / &2) - ee R) R (&1 + ee R)` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_GSPEC] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `R1 = abs R + &1` THEN
  SUBGOAL_THEN `&0 < R1` ASSUME_TAC THENL [EXPAND_TAC "R1" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `R1:real` o check (fun th ->
    can (find_term (aconv `ns_profV0X`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_strip (&0) R SUBSET ns_bp_cstrip (&0) R /\
                ns_bp_cstrip (&0) R SUBSET ns_bp_box (--(d0 / &2) - ee R1) R1 (&1 + ee R1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; ns_strip; ns_bp_cstrip; ns_bp_box; IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `R1:real` o check (fun th ->
      can (find_term (aconv `ee:real->real`)) (concl th) &&
      can (find_term (aconv `W:real^2->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun g -> MP_TAC(ISPECL [g; `ns_bp_box (--(d0 / &2) - ee R1) R1 (&1 + ee R1)`;
                                      `ns_bp_cstrip (&0) R`; `l:num list`]
                                     NS_BP_ITERATED_PARTIAL_BOUNDED))
   [`Ff:real^2->real^1`; `Uf:real^2->real^1`; `Pif:real^2->real^1`;
    `\w:real^2. lift(ns_profV0X h Uf (w$1) (w$2))`] THEN
  ASM_REWRITE_TAC[NS_BP_CSTRIP_COMPACT] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:real` (LABEL_TAC "b1")) THEN
  DISCH_THEN(X_CHOOSE_THEN `M2:real` (LABEL_TAC "b2")) THEN
  DISCH_THEN(X_CHOOSE_THEN `M3:real` (LABEL_TAC "b3")) THEN
  DISCH_THEN(X_CHOOSE_THEN `M4:real` (LABEL_TAC "b4")) THEN
  EXISTS_TAC `max (max M1 M2) (max M3 M4)` THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `w IN ns_bp_cstrip (&0) R` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "b1" (MP_TAC o SPEC `w:real^2`) THEN REMOVE_THEN "b2" (MP_TAC o SPEC `w:real^2`) THEN
  REMOVE_THEN "b3" (MP_TAC o SPEC `w:real^2`) THEN REMOVE_THEN "b4" (MP_TAC o SPEC `w:real^2`) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* Theorem 4.6 (i): the analytic collar [0, Xan'] with Xan' = (Xa + Xq)/2. *)
let NS_BP_S4_ANALYTIC = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ?Om. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\
              !X j g. &0 <= X /\ X <= (&4 / Lam + Xq) / &2 /\
                      (g = Ff \/ g = Uf \/ g = Pif \/ g = (\w. lift(ns_profV0X h Uf (w$1) (w$2))))
                      ==> ?G. G holomorphic_on Om /\
                              !eta. abs eta < &1
                                    ==> G(Cx eta) =
                                        Cx(drop(iterated_partial (REPLICATE j 1) g (vector[X; eta])))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_fcert; ns_bp_inner] THEN STRIP_TAC THEN
  EXISTS_TAC `Om:complex->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!w:real^2. w$1 < Xq ==> (Ff:real^2->real^1) w = (Fi:real^2->real^1) w /\
                                       (Uf:real^2->real^1) w = (Ui:real^2->real^1) w /\
                                       (Pif:real^2->real^1) w = (Pii:real^2->real^1) w`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:real^2)$1 < Xm` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(Pif:real^2->real^1) w = (Pii:real^2->real^1) w` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `(Pii:real^2->real^1) w`)) (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(Ff:real^2->real^1) w = (Fi:real^2->real^1) w /\
                  (Uf:real^2->real^1) w = (Ui:real^2->real^1) w` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `(w:real^2)$1 < Xm`)) (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w$1 < Xq
                ==> (\w. lift(ns_profV0X h Uf (w$1) (w$2))) w =
                    (\w. lift(ns_profV0X h Ui (w$1) (w$2))) w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Ff:real^2->real^1`; `Uf:real^2->real^1`; `Pif:real^2->real^1`;
                   `Fi:real^2->real^1`; `Ui:real^2->real^1`; `Pii:real^2->real^1`;
                   `Xq:real`; `(w:real^2)$1`; `(w:real^2)$2`] NS_BP_LOCAL_REGULAR) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `X < Xq /\ X <= Xan` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `j:num`] o check (fun th ->
    can (find_term (aconv `holomorphic_on`)) (concl th) && is_forall(concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC NS_BP_ANALYTIC_TRANSFER THENL
   [EXISTS_TAC `Fi:real^2->real^1`; EXISTS_TAC `Ui:real^2->real^1`;
    EXISTS_TAC `Pii:real^2->real^1`;
    EXISTS_TAC `\w:real^2. lift(ns_profV0X h Ui (w$1) (w$2))`] THEN
  EXISTS_TAC `Xq:real` THEN ASM_SIMP_TAC[]);;


(* At the outer edge Xb = e^3 XR xtail: a >= 2 + h and bs = 0, by           *)
(* continuity from the collar [e^(1/2) XR xtail, Xb).                        *)
let NS_BP_S4_RIGHT_END = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> !eta. abs eta <= &1
               ==> &2 + h <= ns_profa Ff (exp(&3) * XR * xtail) eta /\
                   ns_profbs Ff Uf (exp(&3) * XR * xtail) eta = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_EDGE) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `kappao:real` (MP_TAC o CONJUNCT2)) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < XR * xtail` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < exp(&1 / &2) * XR * xtail /\
                exp(&1 / &2) * XR * xtail < exp(&3) * XR * xtail`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LT] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `exp(&3) * XR * xtail + &1` o MATCH_MP NS_BP_S4_FINAL_BOX) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Xb = exp(&3) * XR * xtail` THEN
  ABBREV_TAC `x0 = exp(&1 / &2) * XR * xtail` THEN
  MP_TAC(ISPECL [`V INTER {w:real^2 | w$1 > &0}`; `Ff:real^2->real^1`; `Uf:real^2->real^1`;
                 `eta:real`; `real_interval[x0,Xb]`] NS_BP_SHEAR_CONT_LINE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      REWRITE_TAC[IN_INTER; IN_ELIM_THM; real_gt] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_REAL_INTERVAL; IN_INTER; IN_ELIM_THM; VECTOR_2; real_gt] THEN
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `ns_bp_cstrip`)) (concl th))) THEN
        REWRITE_TAC[NS_BP_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    STRIP_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\t. ns_profa (Ff:real^2->real^1) t eta`; `x0:real`; `Xb:real`; `&2 + h`]
                  NS_BP_CONT_LBOUND_RIGHT_END);
    MP_TAC(ISPECL [`\t. ns_profbs (Ff:real^2->real^1) (Uf:real^2->real^1) t eta`;
                   `x0:real`; `Xb:real`; `&0`] NS_BP_CONT_EQ_RIGHT_END)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:real`; `eta:real`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `x0:real`)) (concl th) &&
    can (find_term (aconv `ns_bp_admm`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

(* Pointwise: a > 0 and vs > 2 on the closed annulus [Xa, Xb] x [-1, 1].     *)
let NS_BP_S4_LOWER_PT = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> !X eta. &4 / Lam <= X /\ X <= exp(&3) * XR * xtail /\ abs eta <= &1
                 ==> &0 < ns_profa Ff X eta /\
                     &2 < ns_profa Ff X eta + ns_profbs Ff Uf X eta pow 2 / ns_profa Ff X eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  ASM_CASES_TAC `X = &4 / Lam` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                   (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                   (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                   Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                   Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
    REWRITE_TAC[ns_bp_ctx; ns_bp_fcert; ns_bp_inner] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      concl th = `XR = &110 * (C * Pstar) pow 10`)) THEN
    MP_TAC(ISPECL [`h:real`; `Ff:real^2->real^1`; `Uf:real^2->real^1`; `Fi:real^2->real^1`;
                   `Ui:real^2->real^1`; `Pi0:real->real`; `Xm:real`; `&4 / Lam`; `eta:real`]
                  NS_BP_LOCAL_MOMENT_FORM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `cex:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(ASSUME `&0 < cex`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `X = exp(&3) * XR * xtail` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `eta:real` o MATCH_MP NS_BP_S4_RIGHT_END) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_POW_2; REAL_MUL_LZERO; real_div; REAL_ADD_RID] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o MATCH_MP NS_BP_S4_CONE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_bp_admm; ns_admissible_cone; ns_relaxed_cone] THEN SIMP_TAC[]);;

(* Theorem 4.6 (iii), first part: uniform positive lower bounds of F, a and  *)
(* vs - 2 on the closed annulus.                                             *)
let NS_BP_S4_LOWER = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ?c. &0 < c /\
             !X eta. &4 / Lam <= X /\ X <= exp(&3) * XR * xtail /\ abs eta < &1
                     ==> c <= ns_pv Ff X eta /\ c <= ns_profa Ff X eta /\
                         c <= ns_profa Ff X eta + ns_profbs Ff Uf X eta pow 2 / ns_profa Ff X eta - &2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < exp(&3) * XR * xtail` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `exp(&3) * XR * xtail + &1` o MATCH_MP NS_BP_S4_FINAL_BOX) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`V INTER {w:real^2 | w$1 > &0}`; `Ff:real^2->real^1`; `Uf:real^2->real^1`;
                 `ns_bp_cstrip (&4 / Lam) (exp(&3) * XR * xtail)`] NS_BP_SHEAR_LBOUND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      REWRITE_TAC[IN_INTER; IN_ELIM_THM; real_gt] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[NS_BP_CSTRIP_COMPACT];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; real_gt] THEN
      X_GEN_TAC `w:real^2` THEN REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `ns_bp_cstrip`)) (concl th))) THEN
        REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      X_GEN_TAC `w:real^2` THEN REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o
                  MATCH_MP NS_BP_S4_LOWER_PT) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `c:real`)) (concl th))) THEN
  REWRITE_TAC[NS_BP_IN_CSTRIP; VECTOR_2; ns_pv] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

(* The moment-form stress vector T0 of the final profile (pressure          *)
(* Pi0 + Cp) and the shear coefficients a, bs are smooth on an open set     *)
(* around (0, oo) x [-1, 1].                                                 *)
let NS_BP_S4_T0M_SMOOTH = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ?V. open V /\ {w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET V /\
             V SUBSET {w:real^2 | &0 < w$1} /\
             (!w. w IN V ==> &0 < drop(Ff w)) /\
             smooth_map_on V Ff /\ smooth_map_on V Uf /\
             smooth_map_on V (ns_bp_T0vecm h Ff Uf (ns_bp_press Pi0 Ff)) /\
             smooth_map_on V (\w. lift(ns_profa Ff (w$1) (w$2))) /\
             smooth_map_on V (\w. lift(ns_profbs Ff Uf (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_FINAL_MOM_SMOOTH) THEN
  DISCH_THEN(X_CHOOSE_THEN `V0:real^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `open {w:real^2 | abs(w$2) < &2}` ASSUME_TAC THENL
   [SUBGOAL_THEN `{w:real^2 | abs(w$2) < &2} = {w | w$2 < &2} INTER {w | w$2 > -- &2}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]];
    ALL_TAC] THEN
  EXISTS_TAC `V0 INTER {w:real^2 | abs(w$2) < &2}` THEN
  ABBREV_TAC `V = V0 INTER {w:real^2 | abs(w$2) < &2}` THEN
  SUBGOAL_THEN `open (V:real^2->bool) /\ V SUBSET V0 /\
                (!w:real^2. w IN V ==> w IN V0 /\ abs(w$2) < &2)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN ASM_SIMP_TAC[OPEN_INTER; INTER_SUBSET; IN_INTER; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> &0 < w$1 /\ &0 < drop((Ff:real^2->real^1) w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN V0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    UNDISCH_TAC `V0 SUBSET {w:real^2 | &0 < w$1}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (Ff:real^2->real^1) /\ smooth_map_on V (Uf:real^2->real^1) /\
                smooth_map_on V (\w:real^2. lift((Pi0:real->real)(w$2))) /\
                smooth_map_on V (ns_bp_mmap (ns_momM (Uf:real^2->real^1))) /\
                smooth_map_on V (ns_bp_mmap (ns_momI (Ff:real^2->real^1))) /\
                smooth_map_on V (ns_bp_mmap (ns_momJ (Ff:real^2->real^1) (Uf:real^2->real^1))) /\
                smooth_map_on V (ns_bp_mmap (ns_momS (Ff:real^2->real^1) (Uf:real^2->real^1))) /\
                smooth_map_on V (ns_bp_mmap (ns_momCp (Ff:real^2->real^1)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `V0:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (ns_bp_press Pi0 (Ff:real^2->real^1))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_press] THEN MATCH_MP_TAC NS_BP_SL_ADD THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `smooth_map_on V (ns_bp_mmap (ns_momCp (Ff:real^2->real^1)))` THEN
    REWRITE_TAC[ns_bp_mmap];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\w:real^2. lift(ns_momM (Uf:real^2->real^1) (w$1) (w$2))) /\
                smooth_map_on V (\w:real^2. lift(ns_momI (Ff:real^2->real^1) (w$1) (w$2))) /\
                smooth_map_on V (\w:real^2. lift(ns_momJ (Ff:real^2->real^1) (Uf:real^2->real^1)
                                                         (w$1) (w$2))) /\
                smooth_map_on V (\w:real^2. lift(ns_momS (Ff:real^2->real^1) (Uf:real^2->real^1)
                                                         (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM(fun th ->
      MP_TAC th THEN REWRITE_TAC[ns_bp_mmap] THEN DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (partial_derivative 1 (Ff:real^2->real^1)) /\
                smooth_map_on V (partial_derivative 1 (Uf:real^2->real^1)) /\
                smooth_map_on V (partial_derivative 2 (ns_bp_press Pi0 (Ff:real^2->real^1))) /\
                smooth_map_on V (partial_derivative 2 (ns_bp_mmap (ns_momM (Uf:real^2->real^1)))) /\
                smooth_map_on V (partial_derivative 2 (ns_bp_mmap (ns_momI (Ff:real^2->real^1)))) /\
                smooth_map_on V (partial_derivative 2
                  (ns_bp_mmap (ns_momJ (Ff:real^2->real^1) (Uf:real^2->real^1)))) /\
                smooth_map_on V (partial_derivative 2
                  (ns_bp_mmap (ns_momS (Ff:real^2->real^1) (Uf:real^2->real^1))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> &0 < &1 - &2 * h * w$2 pow 2` ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs((w:real^2)$2) < &2` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`2`; `abs((w:real^2)$2)`; `&2`] REAL_POW_LT2) THEN
    REWRITE_TAC[REAL_POW2_ABS; REAL_ABS_POS] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL [`h:real`; `&1 / &100`; `(w:real^2)$2 pow 2`; `&2 pow 2`] REAL_LE_MUL2) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(!w:real^2. w IN V ==> ~(w$1 = &0)) /\
                (!w:real^2. w IN V ==> ~(&1 - &2 * h * w$2 pow 2 = &0)) /\
                (!w:real^2. w IN V ==> ~(drop((Ff:real^2->real^1) w) = &0)) /\
                (!w:real^2. w IN V ==> &0 < &2 * w$1) /\
                (!w:real^2. w IN V ==> ~(sqrt(&2 * w$1) * drop((Ff:real^2->real^1) w) = &0)) /\
                (!w:real^2. w IN V ==> ~(w$1 * &2 * w$1 * drop((Ff:real^2->real^1) w) = &0)) /\
                (!w:real^2. w IN V ==> ~((&1 - &2 * h * w$2 pow 2) * sqrt(&2 * w$1) *
                                         drop((Ff:real^2->real^1) w) = &0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
      can (find_term (aconv `&1 - &2 * h * (w:real^2)$2 pow 2`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
      can (find_term (aconv `drop((Ff:real^2->real^1) w)`)) (concl th) &&
      can (find_term (aconv `(w:real^2)$1`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET V0` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    REWRITE_TAC[ns_bp_T0vecm] THEN MATCH_MP_TAC NS_BP_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_bp_T0thm; ns_bp_T0zm; ns_bp_ps1m; ns_bp_ps2m; ns_bp_Qm; ns_bp_Nm; ns_bp_Wm;
                ns_profa; ns_profbs; ns_profE; ns_profH; ns_Lh; ns_dd; ns_bp_deta; ns_pv;
                ns_pX; ns_peta; NS_BP_VECTOR2_ETA] THEN
    NS_BP_SMOOTH_LIFT_TAC2 THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ; ETA_AX];
    MP_TAC(ISPECL [`V:real^2->bool`; `Ff:real^2->real^1`; `Uf:real^2->real^1`]
                  NS_BP_SHEAR_SMOOTH) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`V:real^2->bool`; `Ff:real^2->real^1`; `Uf:real^2->real^1`]
                  NS_BP_SHEAR_SMOOTH) THEN ASM_SIMP_TAC[]]);;

(* Projections of the context.                                               *)
let NS_BP_CTX_PARTS = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ns_bp_inner h Pi0 Pstar Lam C t1 Xan Fi Ui Pii /\
         ns_bp_fcert h Pi0 Xq Xm Y1 Fi Ui Pii (Fo XR) (Uo XR) Ff Uf Pif /\
         (!w. w$1 < Xm ==> Ff w = Fi w /\ Uf w = Ui w) /\
         (!w. Y1 <= w$1 ==> Ff w = Fo XR w /\ Uf w = Uo XR w) /\
         (!w. Xm <= w$1 ==> Pif w = ns_bp_press Pi0 Ff w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_ctx] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  UNDISCH_TAC `ns_bp_fcert h (Pi0:real->real) Xq Xm Y1 (Fi:real^2->real^1)
                 (Ui:real^2->real^1) (Pii:real^2->real^1)
                 ((Fo:real->real^2->real^1) XR) ((Uo:real->real^2->real^1) XR)
                 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_fcert] THEN SIMP_TAC[]);;

let NS_BP_INNER_COLLAR = prove
 (`!h (Pi0:real->real) Pstar Lam C t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1)
    (Pii:real^2->real^1).
     ns_bp_inner h Pi0 Pstar Lam C t1 Xan Fi Ui Pii
     ==> ?eps (ga:real^1->real^1) (Ba:real^2->real^2) c.
                      &0 < eps /\ &4 / Lam * exp eps <= Xan /\ &0 < c /\
                      (?W. open W /\ (!y. &0 <= y /\ y <= eps ==> lift y IN W) /\
                           smooth_map_on W ga) /\
                      &0 < drop(ga(lift(&0))) /\
                      (?W. open W /\ ns_bp_cstrip (&0) eps SUBSET W /\ smooth_map_on W Ba) /\
                      (!eta. abs eta <= &1
                             ==> Ba(vector[&0; eta]) =
                                 ns_pv Fi (&4 / Lam) eta %
                                 vector[ns_profa Fi (&4 / Lam) eta;
                                        --(ns_profbs Fi Ui (&4 / Lam) eta)]) /\
                      (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\ abs eta <= &1
                               ==> ns_bp_T0vecm h Fi Ui (ns_bp_press Pi0 Fi) (vector[X; eta]) =
                                   (exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                                    drop(ga(lift(log(X / (&4 / Lam)))))) %
                                   Ba(vector[log(X / (&4 / Lam)); eta])) /\
                      (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\ abs eta <= &1
                               ==> c * exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) <=
                                   norm(ns_bp_T0vecm h Fi Ui (ns_bp_press Pi0 Fi) (vector[X; eta]))) /\
                      (!l. ALL (\i. 1 <= i /\ i <= 2) l
                           ==> ?C m. !X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\
                                             abs eta < &1
                                             ==> norm(iterated_partial l
                                                          (ns_bp_T0vecm h Fi Ui (ns_bp_press Pi0 Fi))
                                                                       (vector[X; eta])) <=
                                                 C * exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                                                 log(X / (&4 / Lam)) rpow (--(&m)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_inner] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* The inner collar (Prop 4.10 (4.40)) for the final profile: near Xa the   *)
(* stress is a positive multiple of a smooth vector field Ba with           *)
(* Ba(0, eta) = F (a, -bs); lower bound and derivative bounds.               *)
let NS_BP_S4_LCOLLAR = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ?eps1 (Ba:real^2->real^2) Wa c.
           &0 < eps1 /\ eps1 <= &1 /\ &4 / Lam * exp eps1 <= Xq /\ &0 < c /\
           open Wa /\ ns_bp_cstrip (&0) eps1 SUBSET Wa /\ smooth_map_on Wa Ba /\
           (!eta. abs eta <= &1
                  ==> Ba(vector[&0; eta]) =
                      ns_pv Ff (&4 / Lam) eta %
                      vector[ns_profa Ff (&4 / Lam) eta; --(ns_profbs Ff Uf (&4 / Lam) eta)]) /\
           (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps1 /\ abs eta <= &1
                    ==> ?s. &0 < s /\
                            ns_bp_T0vecm h Ff Uf (ns_bp_press Pi0 Ff) (vector[X; eta]) =
                            s % Ba(vector[log(X / (&4 / Lam)); eta])) /\
           (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps1 /\ abs eta <= &1
                    ==> c * exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) <=
                        norm(ns_bp_T0vecm h Ff Uf (ns_bp_press Pi0 Ff) (vector[X; eta]))) /\
           (!l. ALL (\i. 1 <= i /\ i <= 2) l
                ==> ?C m. !X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps1 /\ abs eta < &1
                                  ==> norm(iterated_partial l
                                             (ns_bp_T0vecm h Ff Uf (ns_bp_press Pi0 Ff))
                                             (vector[X; eta])) <=
                                      C * exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                                      log(X / (&4 / Lam)) rpow (--(&m)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_CTX_PARTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `!X eta. X < Xm ==> ns_pv (Ff:real^2->real^1) X eta = ns_pv Fi X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `Xm:real`)) (concl th) &&
      can (find_term (aconv `Fi:real^2->real^1`)) (concl th))) THEN
    ASM_SIMP_TAC[VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w$1 < Xm
                ==> ns_bp_T0vecm h (Ff:real^2->real^1) (Uf:real^2->real^1) (ns_bp_press Pi0 Ff) w =
                    ns_bp_T0vecm h (Fi:real^2->real^1) (Ui:real^2->real^1) (ns_bp_press Pi0 Fi) w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN REWRITE_TAC[ns_bp_T0vecm] THEN
    MP_TAC(ISPECL [`h:real`; `Ff:real^2->real^1`; `Uf:real^2->real^1`; `Fi:real^2->real^1`;
                   `Ui:real^2->real^1`; `Pi0:real->real`; `Xm:real`; `(w:real^2)$1`;
                   `(w:real^2)$2`] NS_BP_LOCAL_MOMENT_FORM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_INNER_COLLAR) THEN
  DISCH_THEN(X_CHOOSE_THEN `eps:real` (X_CHOOSE_THEN `ga:real^1->real^1`
    (X_CHOOSE_THEN `Ba:real^2->real^2` (X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`ga:real^1->real^1`; `W:real^1->bool`; `&0`] NS_BP_POS_NEAR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `W:real^1->bool`)) (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `&0 < log(Xq / (&4 / Lam))` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
  ABBREV_TAC `eps1 = min (min eps (d / &2)) (min (&1) (log(Xq / (&4 / Lam))))` THEN
  SUBGOAL_THEN `&0 < eps1 /\ eps1 <= eps /\ eps1 < d /\ eps1 <= &1 /\
                eps1 <= log(Xq / (&4 / Lam))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "eps1" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam * exp eps1 <= Xq` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam * exp(log(Xq / (&4 / Lam)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE];
      SUBGOAL_THEN `&0 < Xq / (&4 / Lam)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[EXP_LOG; REAL_DIV_LMUL; REAL_LT_IMP_NZ; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam * exp eps1 <= &4 / Lam * exp eps` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!X. &4 / Lam < X /\ X <= &4 / Lam * exp eps1
                    ==> &0 < log(X / (&4 / Lam)) /\ log(X / (&4 / Lam)) <= eps1 /\ X < Xm`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < X / (&4 / Lam)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
      ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN ASM_SIMP_TAC[EXP_LOG; REAL_LE_LDIV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`eps1:real`; `Ba:real^2->real^2`; `W':real^2->bool`; `c:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_cstrip (&0) eps` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_bp_cstrip; SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Ff:real^2->real^1`; `Uf:real^2->real^1`; `Fi:real^2->real^1`;
                   `Ui:real^2->real^1`; `Pi0:real->real`; `Xm:real`; `&4 / Lam`; `eta:real`]
                  NS_BP_LOCAL_MOMENT_FORM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `&4 / Lam < Xm` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `eps1:real`)) (concl th) &&
      can (find_term (aconv `log`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                drop((ga:real^1->real^1)(lift(log(X / (&4 / Lam)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_bp_T0vecm`)) (concl th) &&
      can (find_term (aconv `Xm:real`)) (concl th))) THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `eps1:real`)) (concl th) &&
      can (find_term (aconv `log`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_bp_T0vecm`)) (concl th) &&
      can (find_term (aconv `Xm:real`)) (concl th))) THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o check (fun th ->
      can (find_term (aconv `iterated_partial:(num)list->(real^2->real^2)->real^2->real^2`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `m:num` ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`C0:real`; `m:num`] THEN
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `eps1:real`)) (concl th) &&
      can (find_term (aconv `log`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:num list`;
                   `ns_bp_T0vecm h (Ff:real^2->real^1) (Uf:real^2->real^1) (ns_bp_press Pi0 Ff)`;
                   `ns_bp_T0vecm h (Fi:real^2->real^1) (Ui:real^2->real^1) (ns_bp_press Pi0 Fi)`;
                   `{w:real^2 | w$1 < Xm}`] NS_BP_ITERATED_PARTIAL_LOCAL_OPEN) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[NS_BP_HALFPLANE_OPEN; IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `vector[X:real;eta]:real^2`) THEN
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* The outer collar (from Lemma 4.9 / (A.12)) for the final profile: near   *)
(* Xb the stress is a positive multiple s >= exp(-4/L^2) of a smooth field  *)
(* rb(L, eta) = (bth, L^6 bz), L = log(Xb / X), with rb$1 >= c > 0.         *)
let NS_BP_S4_RCOLLAR = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ?epsb (rb:real^2->real^2) Wb c.
           &0 < epsb /\ epsb < &1 /\ &0 < c /\
           Y1 < (exp(&3) * XR * xtail) * exp(--epsb) /\
           open Wb /\ ns_bp_cstrip (&0) epsb SUBSET Wb /\ smooth_map_on Wb rb /\
           (!eta. abs eta <= &1 ==> rb(vector[&0; eta])$2 = &0) /\
           (!y eta. &0 <= y /\ y <= epsb /\ abs eta <= &1 ==> c <= rb(vector[y; eta])$1) /\
           (!X eta. (exp(&3) * XR * xtail) * exp(--epsb) <= X /\ X < exp(&3) * XR * xtail /\
                    abs eta <= &1
                    ==> ?s. exp(--(&4 / log((exp(&3) * XR * xtail) / X) pow 2)) <= s /\
                            ns_bp_T0vecm h Ff Uf (ns_bp_press Pi0 Ff) (vector[X; eta]) =
                            s % rb(vector[log((exp(&3) * XR * xtail) / X); eta])) /\
           (!l. ALL (\i. 1 <= i /\ i <= 2) l
                ==> ?C m. !X eta. (exp(&3) * XR * xtail) * exp(--epsb) <= X /\
                                  X < exp(&3) * XR * xtail /\ abs eta < &1
                                  ==> norm(iterated_partial l
                                             (ns_bp_T0vecm h Ff Uf (ns_bp_press Pi0 Ff))
                                             (vector[X; eta])) <=
                                      C * exp(--(&4 / log((exp(&3) * XR * xtail) / X) pow 2)) *
                                      log((exp(&3) * XR * xtail) / X) rpow (--(&m)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PIF_PRESS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_EDGE) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `eps:real` (X_CHOOSE_THEN `c:real`
    (X_CHOOSE_THEN `bth:real^2->real^1` (X_CHOOSE_THEN `bz:real^2->real^1` MP_TAC)))) THEN
  REWRITE_TAC[REAL_ARITH `a * b * c * d:real = (a * b * c) * d`;
              REAL_ARITH `a * b * c / x:real = (a * b * c) / x`] THEN STRIP_TAC THEN
  ABBREV_TAC `Xb = exp(&3) * XR * xtail` THEN
  SUBGOAL_THEN `&0 < XR * xtail` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Y1 < Xb * exp(--eps) /\ &0 < Xb` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Xb" THEN
    SUBGOAL_THEN `(exp(&3) * XR * xtail) * exp(--eps) = (XR * xtail) * exp(&3 - eps)`
    SUBST1_TAC THENL [REWRITE_TAC[real_sub; REAL_EXP_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `XR * xtail` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `XR * xv` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[];
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_EXP_LT_1 THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. Xb * exp(--eps) <= X /\ X < Xb
                    ==> &0 < log(Xb / X) /\ log(Xb / X) <= eps /\ Xm < X /\ &0 < X`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < Xb * exp(--eps)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < Xb / X` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
      ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN ASM_SIMP_TAC[EXP_LOG; REAL_LE_LDIV_EQ] THEN
      MP_TAC(ISPECL [`Xb * exp(--eps)`; `X:real`; `exp eps`] REAL_LE_RMUL) THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LE; GSYM REAL_MUL_ASSOC; REAL_EXP_NEG_MUL2; REAL_MUL_RID] THEN
      REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `eps:real` THEN
  EXISTS_TAC `\v:real^2. vector[drop((bth:real^2->real^1) v);
                                v$1 pow 6 * drop((bz:real^2->real^1) v)]:real^2` THEN
  EXISTS_TAC `W:real^2->bool` THEN EXISTS_TAC `c:real` THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_BP_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[] THEN
    NS_BP_SMOOTH_LIFT_TAC2 THEN ASM_REWRITE_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_MUL_LZERO];
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `log`)) (concl th) &&
      can (find_term (aconv `Xm:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `exp(--(&4 / log(Xb / X) pow 2)) / log(Xb / X) pow 3` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `bth:real^2->real^1`)) (concl th) &&
      can (find_term (aconv `ns_bp_T0thm`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_bp_T0zm`)) (concl th) &&
      can (find_term (aconv `Xm:real`)) (concl th) &&
      not (can (find_term (aconv `ns_bp_T0vecm`)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_bp_T0vecm; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                VECTOR_MUL_COMPONENT] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && can (find_term (aconv `ns_bp_T0zm`)) (rhs(concl th)) &&
      can (find_term (aconv `ns_bp_press`)) (rhs(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(log(Xb / X) = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o check (fun th ->
      can (find_term (aconv `iterated_partial:(num)list->(real^2->real^2)->real^2->real^2`))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `m:num` ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`C0:real`; `m:num`] THEN
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `log`)) (concl th) &&
      can (find_term (aconv `Xm:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:num list`;
                   `ns_bp_T0vecm h (Ff:real^2->real^1) (Uf:real^2->real^1) (ns_bp_press Pi0 Ff)`;
                   `ns_bp_T0vecm h (Ff:real^2->real^1) (Uf:real^2->real^1) Pif`;
                   `{w:real^2 | w$1 > Xm}`] NS_BP_ITERATED_PARTIAL_LOCAL_OPEN) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM; real_gt] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `vector[X:real;eta]:real^2`) THEN
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2; real_gt] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

let NS_BP_S4_FPOS = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> !X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv Ff X eta`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP NS_BP_CTX_PARTS) THEN
  REWRITE_TAC[ns_bp_fcert] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The cone condition for the moment-form stress of the final profile on the *)
(* open annulus, closed in eta.                                              *)
let NS_BP_S4_KCOND_T0 = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> !X eta. &4 / Lam < X /\ X < exp(&3) * XR * xtail /\ abs eta <= &1
                 ==> ns_bp_kcond (--(ns_profbs Ff Uf X eta) / ns_profa Ff X eta)
                                 (ns_profa Ff X eta + ns_profbs Ff Uf X eta pow 2 / ns_profa Ff X eta)
                                 (ns_bp_T0vecm h Ff Uf (ns_bp_press Pi0 Ff) (vector[X; eta]))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o MATCH_MP NS_BP_S4_CONE) THEN
  ASM_REWRITE_TAC[ns_bp_admm] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_bp_T0vecm; ns_bp_T0thm; ns_bp_T0zm; VECTOR_2] THEN
  MATCH_MP_TAC NS_BP_KCOND_ADM THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP NS_BP_S4_FPOS) THEN ASM_REAL_ARITH_TAC);;

(* Theorem 4.6 (iii), second part: the unit normal field nmap, smooth on an  *)
(* open set around the closed annulus, and the cone margin kappa.            *)
let NS_BP_S4_NMAP = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ?nmap kappa.
          &0 < kappa /\ kappa < &2 /\
          (?V. open V /\ ns_strip (&4 / Lam) (exp(&3) * XR * xtail) SUBSET V /\
               smooth_map_on V (nmap:real^2->real^2)) /\
          (!X eta. &4 / Lam < X /\ X < exp(&3) * XR * xtail /\ abs eta < &1
                   ==> nmap(vector[X; eta]) =
                       inv(sqrt(ns_profT0th h Ff Uf X eta pow 2 + ns_profT0z h Ff Uf Pif X eta pow 2)) %
                       vector[ns_profT0th h Ff Uf X eta; ns_profT0z h Ff Uf Pif X eta]) /\
          (!eta. abs eta < &1
                 ==> nmap(vector[&4 / Lam; eta]) =
                     inv(sqrt(&1 + (--(ns_profbs Ff Uf (&4 / Lam) eta) / ns_profa Ff (&4 / Lam) eta) pow 2)) %
                     vector[&1; --(ns_profbs Ff Uf (&4 / Lam) eta) / ns_profa Ff (&4 / Lam) eta] /\
                     nmap(vector[exp(&3) * XR * xtail; eta]) = vector[&1; &0] /\
                     ns_profbs Ff Uf (exp(&3) * XR * xtail) eta = &0) /\
          (!X eta. &4 / Lam <= X /\ X <= exp(&3) * XR * xtail /\ abs eta < &1
                   ==> let ts = --(ns_profbs Ff Uf X eta) / ns_profa Ff X eta
                       and vs = ns_profa Ff X eta + ns_profbs Ff Uf X eta pow 2 / ns_profa Ff X eta
                       and n1 = nmap(vector[X; eta])$1 and n2 = nmap(vector[X; eta])$2 in
                       kappa <= n1 + ts * n2 /\
                       (vs - &2) * (n2 - ts * n1) pow 2 <= (&2 - kappa) * (n1 + ts * n2) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_FPOS) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_RIGHT_END) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_LOWER_PT) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_KCOND_T0) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_BRIDGE) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_T0M_SMOOTH) THEN
  DISCH_THEN(X_CHOOSE_THEN `VT:real^2->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_LCOLLAR) THEN
  DISCH_THEN(X_CHOOSE_THEN `eps1:real` (X_CHOOSE_THEN `Ba:real^2->real^2`
    (X_CHOOSE_THEN `Wa:real^2->bool` (X_CHOOSE_THEN `ca:real` STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_RCOLLAR) THEN
  DISCH_THEN(X_CHOOSE_THEN `epsb:real` (X_CHOOSE_THEN `rb:real^2->real^2`
    (X_CHOOSE_THEN `Wb:real^2->bool` (X_CHOOSE_THEN `cb:real` STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC `Xb = exp(&3) * XR * xtail` THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ABBREV_TAC `Xa = &4 / Lam` THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ABBREV_TAC `TT = ns_bp_T0vecm h (Ff:real^2->real^1) (Uf:real^2->real^1) (ns_bp_press Pi0 Ff)` THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ABBREV_TAC `X1 = Xa * exp(eps1 / &2)` THEN
  ABBREV_TAC `X2 = Xb * exp(--(epsb / &2))` THEN
  SUBGOAL_THEN `Xa < X1 /\ X1 < Xa * exp eps1 /\ Xb * exp(--epsb) < X2 /\ X2 < Xb /\
                Xa * exp eps1 < Xb * exp(--epsb) /\ &0 < Xb`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X1" THEN EXPAND_TAC "X2" THEN REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_EXP_LT_1 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LT] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. Xa <= X /\ X <= Xa * exp eps1
                    ==> &0 <= log(X / Xa) /\ log(X / Xa) <= eps1`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < X / Xa /\ &1 <= X / Xa` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN ASM_SIMP_TAC[EXP_LOG; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. Xb * exp(--epsb) <= X /\ X <= Xb
                    ==> &0 <= log(Xb / X) /\ log(Xb / X) <= epsb /\ &0 < X`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < Xb * exp(--epsb)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < Xb / X /\ &1 <= Xb / X` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN ASM_SIMP_TAC[EXP_LOG; REAL_LE_LDIV_EQ] THEN
    MP_TAC(ISPECL [`Xb * exp(--epsb)`; `X:real`; `exp epsb`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE; GSYM REAL_MUL_ASSOC; REAL_EXP_NEG_MUL2; REAL_MUL_RID] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. Xa <= X /\ X <= X1 /\ abs eta <= &1
            ==> ns_bp_kcond (--(ns_profbs Ff Uf X eta) / ns_profa Ff X eta)
                            (ns_profa Ff X eta + ns_profbs Ff Uf X eta pow 2 / ns_profa Ff X eta)
                            ((Ba:real^2->real^2)(vector[log(X / Xa); eta]))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `X:real = Xa` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `log(Xa / Xa) = &0` SUBST1_TAC THENL
       [ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LT_IMP_NZ; LOG_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_BP_KCOND_EDGE_A THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`Xa:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `Xb:real`)) (concl th) &&
        can (find_term (aconv `&2 < ns_profa (Ff:real^2->real^1) X eta +
                         ns_profbs Ff (Uf:real^2->real^1) X eta pow 2 / ns_profa Ff X eta`)) (concl th))) THEN
      ASM_REWRITE_TAC[REAL_LE_REFL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `eps1:real`)) (concl th) &&
      can (find_term (aconv `Ba:real^2->real^2`)) (concl th) && 
      can (find_term (aconv `TT:real^2->real^2`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_bp_kcond`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[NS_BP_KCOND_SCALE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. X2 <= X /\ X <= Xb /\ abs eta <= &1
            ==> ns_bp_kcond (--(ns_profbs Ff Uf X eta) / ns_profa Ff X eta)
                            (ns_profa Ff X eta + ns_profbs Ff Uf X eta pow 2 / ns_profa Ff X eta)
                            ((rb:real^2->real^2)(vector[log(Xb / X); eta]))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `X:real = Xb` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `log(Xb / Xb) = &0` SUBST1_TAC THENL
       [ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LT_IMP_NZ; LOG_1]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `&2 + h`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_NEG_0; real_div; REAL_MUL_LZERO] THEN
      MATCH_MP_TAC NS_BP_KCOND_EDGE_B THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `cb:real` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `epsb:real`)) (concl th) &&
      can (find_term (aconv `rb:real^2->real^2`)) (concl th) &&
      can (find_term (aconv `TT:real^2->real^2`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `exp(--(&4 / log(Xb / X) pow 2))` THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_bp_kcond`)) (concl th) &&
      can (find_term (aconv `TT:real^2->real^2`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[NS_BP_KCOND_SCALE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. Xa < X /\ X <= Xa * exp eps1 /\ abs eta <= &1
            ==> inv(norm((TT:real^2->real^2)(vector[X; eta]))) % TT(vector[X; eta]) =
                inv(norm((Ba:real^2->real^2)(vector[log(X / Xa); eta]))) %
                Ba(vector[log(X / Xa); eta])`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `eps1:real`)) (concl th) &&
      can (find_term (aconv `Ba:real^2->real^2`)) (concl th) &&
      can (find_term (aconv `TT:real^2->real^2`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[NS_BP_NORMALIZE_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. Xb * exp(--epsb) <= X /\ X < Xb /\ abs eta <= &1
            ==> inv(norm((TT:real^2->real^2)(vector[X; eta]))) % TT(vector[X; eta]) =
                inv(norm((rb:real^2->real^2)(vector[log(Xb / X); eta]))) %
                rb(vector[log(Xb / X); eta])`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `epsb:real`)) (concl th) &&
      can (find_term (aconv `rb:real^2->real^2`)) (concl th) &&
      can (find_term (aconv `TT:real^2->real^2`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `exp(--(&4 / log(Xb / X) pow 2))` THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NS_BP_NORMALIZE_CMUL];
    ALL_TAC] THEN
  ABBREV_TAC `S1 = {w:real^2 | abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (S1:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S1" THEN
    SUBGOAL_THEN `{w:real^2 | abs(w$2) < &1} = {w | w$2 < &1} INTER {w | w$2 > -- &1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]];
    ALL_TAC] THEN
  MP_TAC(SPEC `Xa:real` NS_BP_LOGCOORD_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `Xb:real` NS_BP_LOGCOORD_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `OLs = {w:real^2 | w$1 > &0 /\ vector[log(w$1 / Xa); w$2]:real^2 IN Wa}` THEN
  ABBREV_TAC `ORs = {w:real^2 | w$1 > &0 /\ vector[log(Xb / w$1); w$2]:real^2 IN Wb}` THEN
  SUBGOAL_THEN `open (OLs:real^2->bool) /\ open (ORs:real^2->bool)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "OLs" THEN
      MP_TAC(ISPECL [`\w:real^2. vector[log(w$1 / Xa); w$2]:real^2`; `{w:real^2 | w$1 > &0}`;
                     `Wa:real^2->bool`] CONTINUOUS_OPEN_PREIMAGE);
      EXPAND_TAC "ORs" THEN
      MP_TAC(ISPECL [`\w:real^2. vector[log(Xb / w$1); w$2]:real^2`; `{w:real^2 | w$1 > &0}`;
                     `Wb:real^2->bool`] CONTINUOUS_OPEN_PREIMAGE)] THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on OLs (\w:real^2. (Ba:real^2->real^2)(vector[log(w$1 / Xa); w$2])) /\
                smooth_map_on ORs (\w:real^2. (rb:real^2->real^2)(vector[log(Xb / w$1); w$2]))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `(\w:real^2. (Ba:real^2->real^2)(vector[log(w$1 / Xa); w$2])) =
                    Ba o (\w:real^2. vector[log(w$1 / Xa); w$2]:real^2)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `Wa:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "OLs" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | w$1 > &0}` THEN
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "OLs" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        SIMP_TAC[]];
      SUBGOAL_THEN `(\w:real^2. (rb:real^2->real^2)(vector[log(Xb / w$1); w$2])) =
                    rb o (\w:real^2. vector[log(Xb / w$1); w$2]:real^2)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `Wb:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "ORs" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | w$1 > &0}` THEN
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "ORs" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        SIMP_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `OLn = {w:real^2 | w IN OLs /\
                                &0 < norm((Ba:real^2->real^2)(vector[log(w$1 / Xa); w$2]))}` THEN
  ABBREV_TAC `ORn = {w:real^2 | w IN ORs /\
                                &0 < norm((rb:real^2->real^2)(vector[log(Xb / w$1); w$2]))}` THEN
  SUBGOAL_THEN `open (OLn:real^2->bool) /\ open (ORn:real^2->bool) /\
                OLn SUBSET OLs /\ ORn SUBSET ORs` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "OLn" THEN
      MP_TAC(ISPECL [`\w:real^2. lift(norm((Ba:real^2->real^2)(vector[log(w$1 / Xa); w$2])))`;
                     `OLs:real^2->bool`] NS_BP_OPEN_POSITIVE) THEN
      REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
      EXPAND_TAC "ORn" THEN
      MP_TAC(ISPECL [`\w:real^2. lift(norm((rb:real^2->real^2)(vector[log(Xb / w$1); w$2])))`;
                     `ORs:real^2->bool`] NS_BP_OPEN_POSITIVE) THEN
      REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
      EXPAND_TAC "OLn" THEN SET_TAC[];
      EXPAND_TAC "ORn" THEN SET_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `nmap = \w:real^2.
     if w$1 <= X1
     then inv(norm((Ba:real^2->real^2)(vector[log(w$1 / Xa); w$2]))) %
          Ba(vector[log(w$1 / Xa); w$2])
     else if w$1 < X2 then inv(norm((TT:real^2->real^2) w)) % TT w
     else inv(norm((rb:real^2->real^2)(vector[log(Xb / w$1); w$2]))) %
          rb(vector[log(Xb / w$1); w$2])` THEN
  SUBGOAL_THEN
   `(!w:real^2. w$1 <= X1
                ==> nmap w = inv(norm((Ba:real^2->real^2)(vector[log(w$1 / Xa); w$2]))) %
                             Ba(vector[log(w$1 / Xa); w$2])) /\
    (!w:real^2. X1 < w$1 /\ w$1 < X2
                ==> nmap w = inv(norm((TT:real^2->real^2) w)) % TT w) /\
    (!w:real^2. X2 <= w$1
                ==> nmap w = inv(norm((rb:real^2->real^2)(vector[log(Xb / w$1); w$2]))) %
                             rb(vector[log(Xb / w$1); w$2]))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN EXPAND_TAC "nmap" THEN
    REWRITE_TAC[] THEN
    REPEAT(COND_CASES_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. Xa < X /\ X < Xb /\ abs eta <= &1
            ==> (nmap:real^2->real^2)(vector[X; eta]) =
                inv(norm((TT:real^2->real^2)(vector[X; eta]))) % TT(vector[X; eta])`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `X <= X1` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `X1:real`)) (concl th) &&
        can (find_term (aconv `Ba:real^2->real^2`)) (concl th) &&
        can (find_term (aconv `nmap:real^2->real^2`)) (concl th))) THEN
      REWRITE_TAC[VECTOR_2] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `X < X2` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `X2:real`)) (concl th) &&
        can (find_term (aconv `X1:real`)) (concl th) &&
        can (find_term (aconv `nmap:real^2->real^2`)) (concl th))) THEN
      REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `X2:real`)) (concl th) &&
      can (find_term (aconv `rb:real^2->real^2`)) (concl th) &&
      can (find_term (aconv `nmap:real^2->real^2`)) (concl th))) THEN
    REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?V. open V /\ ns_strip Xa Xb SUBSET V /\ smooth_map_on V (nmap:real^2->real^2)`
  ASSUME_TAC THENL
   [ABBREV_TAC `OL = OLn INTER {w:real^2 | w$1 < Xa * exp eps1} INTER S1` THEN
    ABBREV_TAC `OM = VT INTER {w:real^2 | w$1 > Xa} INTER {w:real^2 | w$1 < Xb} INTER S1` THEN
    ABBREV_TAC `OR = ORn INTER {w:real^2 | w$1 > Xb * exp(--epsb)} INTER S1` THEN
    SUBGOAL_THEN `open (OL:real^2->bool) /\ open (OM:real^2->bool) /\ open (OR:real^2->bool)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["OL"; "OM"; "OR"] THEN
      REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT];
      ALL_TAC] THEN
    EXISTS_TAC `(OL UNION OM) UNION (OR:real^2->bool)` THEN
    ASM_SIMP_TAC[OPEN_UNION] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_strip; SUBSET; IN_UNION; IN_ELIM_THM] THEN
      X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
      MAP_EVERY EXPAND_TAC ["OL"; "OM"; "OR"; "OLn"; "ORn"; "OLs"; "ORs"; "S1"] THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM; real_gt] THEN
      ASM_CASES_TAC `(w:real^2)$1 = Xa` THENL
       [DISJ1_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `log(Xa / Xa) = &0` SUBST1_TAC THENL
         [ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LT_IMP_NZ; LOG_1]; ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
            can (find_term (aconv `Wa:real^2->bool`)) (concl th) &&
            can (find_term (aconv `ns_bp_cstrip`)) (concl th))) THEN
          REWRITE_TAC[NS_BP_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[NORM_POS_LT] THEN MATCH_MP_TAC NS_BP_KCOND_NZ THEN
          MAP_EVERY EXISTS_TAC [`--(ns_profbs (Ff:real^2->real^1) (Uf:real^2->real^1) Xa ((w:real^2)$2)) /
                                 ns_profa Ff Xa (w$2)`;
                                `ns_profa (Ff:real^2->real^1) Xa ((w:real^2)$2) +
                                 ns_profbs Ff (Uf:real^2->real^1) Xa (w$2) pow 2 / ns_profa Ff Xa (w$2)`] THEN
          SUBGOAL_THEN `&0 = log(Xa / Xa)` SUBST1_TAC THENL
           [ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LT_IMP_NZ; LOG_1]; ALL_TAC] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `X1:real` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_CASES_TAC `(w:real^2)$1 = Xb` THENL
       [DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `log(Xb / Xb) = &0` SUBST1_TAC THENL
         [ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LT_IMP_NZ; LOG_1]; ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
            can (find_term (aconv `Wb:real^2->bool`)) (concl th) &&
            can (find_term (aconv `ns_bp_cstrip`)) (concl th))) THEN
          REWRITE_TAC[NS_BP_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[NORM_POS_LT] THEN MATCH_MP_TAC NS_BP_KCOND_NZ THEN
          MAP_EVERY EXISTS_TAC [`--(ns_profbs (Ff:real^2->real^1) (Uf:real^2->real^1) Xb ((w:real^2)$2)) /
                                 ns_profa Ff Xb (w$2)`;
                                `ns_profa (Ff:real^2->real^1) Xb ((w:real^2)$2) +
                                 ns_profbs Ff (Uf:real^2->real^1) Xb (w$2) pow 2 / ns_profa Ff Xb (w$2)`] THEN
          SUBGOAL_THEN `&0 = log(Xb / Xb)` SUBST1_TAC THENL
           [ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LT_IMP_NZ; LOG_1]; ALL_TAC] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `X2:real` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISJ1_TAC THEN DISJ2_TAC THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM] o check (fun th ->
        can (find_term (aconv `VT:real^2->bool`)) (concl th) &&
        can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on OL (nmap:real^2->real^2)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `\w:real^2. inv(norm((Ba:real^2->real^2)(vector[log(w$1 / Xa); w$2]))) %
                             Ba(vector[log(w$1 / Xa); w$2])` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:real^2` THEN EXPAND_TAC "OL" THEN EXPAND_TAC "S1" THEN
        REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN STRIP_TAC THEN
        ASM_CASES_TAC `(w:real^2)$1 <= X1` THENL
         [CONV_TAC SYM_CONV THEN
          FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) && can (find_term (aconv `X1:real`)) (concl th) &&
            can (find_term (aconv `Ba:real^2->real^2`)) (concl th) &&
            can (find_term (aconv `nmap:real^2->real^2`)) (concl th))) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `(nmap:real^2->real^2) w = inv(norm((TT:real^2->real^2) w)) % TT w`
        SUBST1_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) && can (find_term (aconv `X2:real`)) (concl th) &&
            can (find_term (aconv `X1:real`)) (concl th) &&
            can (find_term (aconv `nmap:real^2->real^2`)) (concl th))) THEN
          ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
          is_forall(concl th) && can (find_term (aconv `eps1:real`)) (concl th) &&
          can (find_term (aconv `inv:real->real`)) (concl th) &&
          can (find_term (aconv `Ba:real^2->real^2`)) (concl th))) THEN
        REWRITE_TAC[NS_BP_VECTOR2_ETA] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `OLn:real^2->bool` THEN
        CONJ_TAC THENL [EXPAND_TAC "OL" THEN SET_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC NS_BP_SMOOTH_NORMALIZE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `OLs:real^2->bool` THEN
          ASM_REWRITE_TAC[];
          EXPAND_TAC "OLn" THEN REWRITE_TAC[IN_ELIM_THM; NORM_POS_LT] THEN SIMP_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on OM (nmap:real^2->real^2)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `\w:real^2. inv(norm((TT:real^2->real^2) w)) % TT w` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:real^2` THEN EXPAND_TAC "OM" THEN EXPAND_TAC "S1" THEN
        REWRITE_TAC[IN_INTER; IN_ELIM_THM; real_gt] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
          is_forall(concl th) && can (find_term (aconv `nmap:real^2->real^2`)) (concl th) &&
          can (find_term (aconv `TT:real^2->real^2`)) (concl th) &&
          not (can (find_term (aconv `X1:real`)) (concl th)))) THEN
        REWRITE_TAC[NS_BP_VECTOR2_ETA] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        MATCH_MP_TAC NS_BP_SMOOTH_NORMALIZE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `VT:real^2->bool` THEN
          ASM_REWRITE_TAC[] THEN EXPAND_TAC "OM" THEN SET_TAC[];
          X_GEN_TAC `w:real^2` THEN EXPAND_TAC "OM" THEN EXPAND_TAC "S1" THEN
          REWRITE_TAC[IN_INTER; IN_ELIM_THM; real_gt] THEN STRIP_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
            is_forall(concl th) && can (find_term (aconv `ns_bp_kcond`)) (concl th) &&
            can (find_term (aconv `TT:real^2->real^2`)) (concl th))) THEN
          REWRITE_TAC[NS_BP_VECTOR2_ETA] THEN ANTS_TAC THENL
           [ASM_REAL_ARITH_TAC; MESON_TAC[NS_BP_KCOND_NZ]]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on OR (nmap:real^2->real^2)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `\w:real^2. inv(norm((rb:real^2->real^2)(vector[log(Xb / w$1); w$2]))) %
                             rb(vector[log(Xb / w$1); w$2])` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:real^2` THEN EXPAND_TAC "OR" THEN EXPAND_TAC "S1" THEN
        REWRITE_TAC[IN_INTER; IN_ELIM_THM; real_gt] THEN STRIP_TAC THEN
        ASM_CASES_TAC `X2 <= (w:real^2)$1` THENL
         [CONV_TAC SYM_CONV THEN
          FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) && can (find_term (aconv `X2:real`)) (concl th) &&
            can (find_term (aconv `rb:real^2->real^2`)) (concl th) &&
            can (find_term (aconv `nmap:real^2->real^2`)) (concl th))) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `(nmap:real^2->real^2) w = inv(norm((TT:real^2->real^2) w)) % TT w`
        SUBST1_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) && can (find_term (aconv `X2:real`)) (concl th) &&
            can (find_term (aconv `X1:real`)) (concl th) &&
            can (find_term (aconv `nmap:real^2->real^2`)) (concl th))) THEN
          ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
          is_forall(concl th) && can (find_term (aconv `epsb:real`)) (concl th) &&
          can (find_term (aconv `inv:real->real`)) (concl th) &&
          can (find_term (aconv `rb:real^2->real^2`)) (concl th))) THEN
        REWRITE_TAC[NS_BP_VECTOR2_ETA] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ORn:real^2->bool` THEN
        CONJ_TAC THENL [EXPAND_TAC "OR" THEN SET_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC NS_BP_SMOOTH_NORMALIZE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ORs:real^2->bool` THEN
          ASM_REWRITE_TAC[];
          EXPAND_TAC "ORn" THEN REWRITE_TAC[IN_ELIM_THM; NORM_POS_LT] THEN SIMP_TAC[]]];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_BP_SMOOTH_UNION THEN ASM_SIMP_TAC[OPEN_UNION] THEN
    MATCH_MP_TAC NS_BP_SMOOTH_UNION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Wts = {w:real^2 | w IN VT /\ &0 < ns_profa (Ff:real^2->real^1) (w$1) (w$2)}` THEN
  SUBGOAL_THEN
   `open (Wts:real^2->bool) /\ Wts SUBSET VT /\
    smooth_map_on Wts (\w:real^2. lift(--(ns_profbs (Ff:real^2->real^1) (Uf:real^2->real^1)
                                                     (w$1) (w$2)) / ns_profa Ff (w$1) (w$2))) /\
    smooth_map_on Wts (\w:real^2. lift(ns_profa (Ff:real^2->real^1) (w$1) (w$2) +
                                       ns_profbs Ff (Uf:real^2->real^1) (w$1) (w$2) pow 2 /
                                       ns_profa Ff (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `open (Wts:real^2->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "Wts" THEN
      MP_TAC(ISPECL [`\w:real^2. lift(ns_profa (Ff:real^2->real^1) (w$1) (w$2))`;
                     `VT:real^2->bool`] NS_BP_OPEN_POSITIVE) THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; LIFT_DROP];
      ALL_TAC] THEN
    SUBGOAL_THEN `Wts SUBSET (VT:real^2->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "Wts" THEN SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_map_on Wts (\w:real^2. lift(ns_profa (Ff:real^2->real^1) (w$1) (w$2))) /\
      smooth_map_on Wts (\w:real^2. lift(ns_profbs (Ff:real^2->real^1) (Uf:real^2->real^1)
                                                   (w$1) (w$2))) /\
      (!w:real^2. w IN Wts ==> ~(ns_profa Ff (w$1) (w$2) = &0))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `VT:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `VT:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        EXPAND_TAC "Wts" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[REAL_LT_IMP_NZ]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN NS_BP_SMOOTH_LIFT_TAC2;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN ns_bp_cstrip Xa Xb ==> w IN Wts` ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
    EXPAND_TAC "Wts" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM] o check (fun th ->
        can (find_term (aconv `VT:real^2->bool`)) (concl th) &&
        can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `Xb:real`)) (concl th) &&
        can (find_term (aconv `&2 < ns_profa (Ff:real^2->real^1) X eta +
                         ns_profbs Ff (Uf:real^2->real^1) X eta pow 2 / ns_profa Ff X eta`)) (concl th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`OLn INTER (Wts:real^2->bool)`; `ns_bp_cstrip Xa X1`;
                 `\w:real^2. (Ba:real^2->real^2)(vector[log(w$1 / Xa); w$2])`;
                 `\w:real^2. --(ns_profbs (Ff:real^2->real^1) (Uf:real^2->real^1) (w$1) (w$2)) /
                             ns_profa Ff (w$1) (w$2)`;
                 `\w:real^2. ns_profa (Ff:real^2->real^1) (w$1) (w$2) +
                             ns_profbs Ff (Uf:real^2->real^1) (w$1) (w$2) pow 2 /
                             ns_profa Ff (w$1) (w$2)`]
                NS_BP_KAPPA_COMPACT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[OPEN_INTER];
      REWRITE_TAC[NS_BP_CSTRIP_COMPACT];
      REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [ALL_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `(w:real^2) IN ns_bp_cstrip Xa X1` THEN
        REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC] THEN
      UNDISCH_TAC `(w:real^2) IN ns_bp_cstrip Xa X1` THEN
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
      EXPAND_TAC "OLn" THEN EXPAND_TAC "OLs" THEN REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `Wa:real^2->bool`)) (concl th) &&
          can (find_term (aconv `ns_bp_cstrip`)) (concl th))) THEN
        REWRITE_TAC[NS_BP_IN_CSTRIP] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `(w:real^2)$1` o check (fun th ->
          is_forall(concl th) && can (find_term (aconv `eps1:real`)) (concl th) &&
          can (find_term (aconv `log`)) (concl th) &&
          not (can (find_term (aconv `Ba:real^2->real^2`)) (concl th)))) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[NORM_POS_LT] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
          is_forall(concl th) && can (find_term (aconv `ns_bp_kcond`)) (concl th) &&
          can (find_term (aconv `Ba:real^2->real^2`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; MESON_TAC[NS_BP_KCOND_NZ]]];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `OLs:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Wts:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Wts:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `w:real^2` THEN REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `ns_bp_kcond`)) (concl th) &&
        can (find_term (aconv `Ba:real^2->real^2`)) (concl th))) THEN
      ASM_REWRITE_TAC[ns_bp_kcond]];
    DISCH_THEN(X_CHOOSE_THEN `kL:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`Wts:real^2->bool`; `ns_bp_cstrip X1 X2`; `TT:real^2->real^2`;
                 `\w:real^2. --(ns_profbs (Ff:real^2->real^1) (Uf:real^2->real^1) (w$1) (w$2)) /
                             ns_profa Ff (w$1) (w$2)`;
                 `\w:real^2. ns_profa (Ff:real^2->real^1) (w$1) (w$2) +
                             ns_profbs Ff (Uf:real^2->real^1) (w$1) (w$2) pow 2 /
                             ns_profa Ff (w$1) (w$2)`]
                NS_BP_KAPPA_COMPACT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[NS_BP_CSTRIP_COMPACT];
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `(w:real^2) IN ns_bp_cstrip X1 X2` THEN
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `VT:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `w:real^2` THEN REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `ns_bp_kcond`)) (concl th) &&
        can (find_term (aconv `TT:real^2->real^2`)) (concl th))) THEN
      REWRITE_TAC[NS_BP_VECTOR2_ETA; ns_bp_kcond] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `kM:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`ORn INTER (Wts:real^2->bool)`; `ns_bp_cstrip X2 Xb`;
                 `\w:real^2. (rb:real^2->real^2)(vector[log(Xb / w$1); w$2])`;
                 `\w:real^2. --(ns_profbs (Ff:real^2->real^1) (Uf:real^2->real^1) (w$1) (w$2)) /
                             ns_profa Ff (w$1) (w$2)`;
                 `\w:real^2. ns_profa (Ff:real^2->real^1) (w$1) (w$2) +
                             ns_profbs Ff (Uf:real^2->real^1) (w$1) (w$2) pow 2 /
                             ns_profa Ff (w$1) (w$2)`]
                NS_BP_KAPPA_COMPACT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[OPEN_INTER];
      REWRITE_TAC[NS_BP_CSTRIP_COMPACT];
      REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [ALL_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `(w:real^2) IN ns_bp_cstrip X2 Xb` THEN
        REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC] THEN
      UNDISCH_TAC `(w:real^2) IN ns_bp_cstrip X2 Xb` THEN
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
      EXPAND_TAC "ORn" THEN EXPAND_TAC "ORs" THEN REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(w:real^2)$1` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `epsb:real`)) (concl th) &&
        can (find_term (aconv `log`)) (concl th) &&
        not (can (find_term (aconv `rb:real^2->real^2`)) (concl th)))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `Wb:real^2->bool`)) (concl th) &&
          can (find_term (aconv `ns_bp_cstrip`)) (concl th))) THEN
        REWRITE_TAC[NS_BP_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[NORM_POS_LT] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
          is_forall(concl th) && can (find_term (aconv `ns_bp_kcond`)) (concl th) &&
          can (find_term (aconv `rb:real^2->real^2`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; MESON_TAC[NS_BP_KCOND_NZ]]];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ORs:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Wts:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Wts:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `w:real^2` THEN REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `ns_bp_kcond`)) (concl th) &&
        can (find_term (aconv `rb:real^2->real^2`)) (concl th))) THEN
      ASM_REWRITE_TAC[ns_bp_kcond]];
    DISCH_THEN(X_CHOOSE_THEN `kR:real` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC [`nmap:real^2->real^2`; `min kL (min kM kR)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `nmap:real^2->real^2`)) (concl th) &&
      can (find_term (aconv `TT:real^2->real^2`)) (concl th) &&
      not (can (find_term (aconv `X1:real`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_profT0th`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "TT" THEN REWRITE_TAC[ns_bp_T0vecm; VECTOR_2; NS_BP_NORM_VECTOR2];
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs eta <= &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `vector[Xa:real;eta]:real^2` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `X1:real`)) (concl th) &&
        can (find_term (aconv `Ba:real^2->real^2`)) (concl th) &&
        can (find_term (aconv `nmap:real^2->real^2`)) (concl th))) THEN
      REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `log(Xa / Xa) = &0` SUBST1_TAC THENL
       [ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LT_IMP_NZ; LOG_1]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `Ba:real^2->real^2`)) (concl th) &&
        can (find_term (aconv `ns_pv`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `&0 < ns_pv (Ff:real^2->real^1) Xa eta /\ &0 < ns_profa Ff Xa eta`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) && can (find_term (aconv `ns_pv`)) (concl th) &&
            not (can (find_term (aconv `Ba:real^2->real^2`)) (concl th)) &&
            not (can (find_term (aconv `ns_profa`)) (concl th)))) THEN
          ASM_REAL_ARITH_TAC;
          FIRST_X_ASSUM(MP_TAC o SPECL [`Xa:real`; `eta:real`] o check (fun th ->
            is_forall(concl th) && can (find_term (aconv `Xb:real`)) (concl th) &&
            can (find_term (aconv `&2 < ns_profa (Ff:real^2->real^1) X eta +
                             ns_profbs Ff (Uf:real^2->real^1) X eta pow 2 / ns_profa Ff X eta`))
                (concl th))) THEN
          ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[NS_BP_NORMALIZE_CMUL] THEN
      SUBGOAL_THEN `vector[ns_profa (Ff:real^2->real^1) Xa eta;
                           --(ns_profbs Ff (Uf:real^2->real^1) Xa eta)]:real^2 =
                    ns_profa Ff Xa eta % vector[&1; --(ns_profbs Ff Uf Xa eta) / ns_profa Ff Xa eta]`
      SUBST1_TAC THENL
       [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
        UNDISCH_TAC `&0 < ns_profa (Ff:real^2->real^1) Xa eta` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      ASM_SIMP_TAC[NS_BP_NORMALIZE_CMUL; NS_BP_NORM_VECTOR2; REAL_POW_ONE];
      FIRST_X_ASSUM(MP_TAC o SPEC `vector[Xb:real;eta]:real^2` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `X2:real`)) (concl th) &&
        can (find_term (aconv `rb:real^2->real^2`)) (concl th) &&
        can (find_term (aconv `nmap:real^2->real^2`)) (concl th))) THEN
      REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `log(Xb / Xb) = &0` SUBST1_TAC THENL
       [ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LT_IMP_NZ; LOG_1]; ALL_TAC] THEN
      ABBREV_TAC `r0 = (rb:real^2->real^2)(vector[&0; eta])` THEN
      SUBGOAL_THEN `(r0:real^2)$2 = &0 /\ cb <= r0$1` STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "r0" THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[REAL_LE_REFL] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(r0:real^2) = r0$1 % vector[&1; &0]` SUBST1_TAC THENL
       [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < (r0:real^2)$1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[NS_BP_NORMALIZE_CMUL; NS_BP_NORM_VECTOR2] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[SQRT_1; REAL_INV_1; VECTOR_MUL_LID];
      FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `&2 + h`)) (concl th))) THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    SUBGOAL_THEN `abs eta <= &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `X <= X1` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `X1:real`)) (concl th) &&
        can (find_term (aconv `Ba:real^2->real^2`)) (concl th) &&
        can (find_term (aconv `nmap:real^2->real^2`)) (concl th))) THEN
      REWRITE_TAC[VECTOR_2] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[NS_BP_NORMALIZE_COMPONENT] THEN
      MATCH_MP_TAC NS_BP_KAPPA_MONO THEN EXISTS_TAC `kL:real` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `kL:real`)) (concl th))) THEN
      REWRITE_TAC[NS_BP_IN_CSTRIP; VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `X < X2` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `X2:real`)) (concl th) &&
        can (find_term (aconv `X1:real`)) (concl th) &&
        can (find_term (aconv `nmap:real^2->real^2`)) (concl th))) THEN
      REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[NS_BP_NORMALIZE_COMPONENT] THEN
      MATCH_MP_TAC NS_BP_KAPPA_MONO THEN EXISTS_TAC `kM:real` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `kM:real`)) (concl th))) THEN
      REWRITE_TAC[NS_BP_IN_CSTRIP; VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `X2:real`)) (concl th) &&
      can (find_term (aconv `rb:real^2->real^2`)) (concl th) &&
      can (find_term (aconv `nmap:real^2->real^2`)) (concl th))) THEN
    REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[NS_BP_NORMALIZE_COMPONENT] THEN
    MATCH_MP_TAC NS_BP_KAPPA_MONO THEN EXISTS_TAC `kR:real` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `kR:real`)) (concl th))) THEN
    REWRITE_TAC[NS_BP_IN_CSTRIP; VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]]
);;

(* Theorem 4.6 (iv), lower bound: |T0| >= c0 zeta with the explicit weight   *)
(* zeta = ns_flatw (t1^2) 4 Xa Xb.                                           *)
let NS_BP_S4_ZETA_LOWER = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ?c0. &0 < c0 /\
              !X eta. &4 / Lam < X /\ X < exp(&3) * XR * xtail /\ abs eta < &1
                      ==> c0 * ns_flatw (t1 pow 2) (&4) (&4 / Lam) (exp(&3) * XR * xtail) X <=
                          sqrt(ns_profT0th h Ff Uf X eta pow 2 +
                               ns_profT0z h Ff Uf Pif X eta pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_KCOND_T0) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_BRIDGE) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_T0M_SMOOTH) THEN
  DISCH_THEN(X_CHOOSE_THEN `VT:real^2->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_LCOLLAR) THEN
  DISCH_THEN(X_CHOOSE_THEN `eps1:real` (X_CHOOSE_THEN `Ba:real^2->real^2`
    (X_CHOOSE_THEN `Wa:real^2->bool` (X_CHOOSE_THEN `ca:real` STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_RCOLLAR) THEN
  DISCH_THEN(X_CHOOSE_THEN `epsb:real` (X_CHOOSE_THEN `rb:real^2->real^2`
    (X_CHOOSE_THEN `Wb:real^2->bool` (X_CHOOSE_THEN `cb:real` STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC `Xb = exp(&3) * XR * xtail` THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ABBREV_TAC `Xa = &4 / Lam` THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ABBREV_TAC `TT = ns_bp_T0vecm h (Ff:real^2->real^1) (Uf:real^2->real^1) (ns_bp_press Pi0 Ff)` THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  SUBGOAL_THEN `Xa < Xa * exp eps1 /\ Xa * exp eps1 < Xb * exp(--epsb) /\
                Xb * exp(--epsb) < Xb /\ &0 < Xb`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_EXP_LT_1 THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. Xa < X /\ abs eta < &1
            ==> sqrt(ns_profT0th h Ff Uf X eta pow 2 + ns_profT0z h Ff Uf Pif X eta pow 2) =
                norm((TT:real^2->real^2)(vector[X; eta]))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_profT0th`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "TT" THEN REWRITE_TAC[ns_bp_T0vecm; VECTOR_2; NS_BP_NORM_VECTOR2];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. Xa <= X /\ X <= Xa * exp eps1
                    ==> &0 <= log(X / Xa) /\ log(X / Xa) <= eps1`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < X / Xa /\ &1 <= X / Xa` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN ASM_SIMP_TAC[EXP_LOG; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. Xb * exp(--epsb) <= X /\ X <= Xb
                    ==> &0 <= log(Xb / X) /\ log(Xb / X) <= epsb /\ &0 < X`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < Xb * exp(--epsb)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < Xb / X /\ &1 <= Xb / X` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN ASM_SIMP_TAC[EXP_LOG; REAL_LE_LDIV_EQ] THEN
    MP_TAC(ISPECL [`Xb * exp(--epsb)`; `X:real`; `exp epsb`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE; GSYM REAL_MUL_ASSOC; REAL_EXP_NEG_MUL2; REAL_MUL_RID] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\w:real^2. lift(norm((TT:real^2->real^2) w))`;
                 `ns_bp_cstrip (Xa * exp eps1) (Xb * exp(--epsb))`]
                NS_BP_CONTINUOUS_POS_LBOUND) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_BP_CSTRIP_COMPACT; LIFT_DROP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `VT:real^2->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) <= &1}` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_bp_cstrip; SUBSET; IN_ELIM_THM] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `w:real^2` THEN REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[NORM_POS_LT] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `ns_bp_kcond`)) (concl th))) THEN
      REWRITE_TAC[NS_BP_VECTOR2_ETA] THEN ANTS_TAC THENL
       [ASM_REAL_ARITH_TAC; MESON_TAC[NS_BP_KCOND_NZ]]];
    DISCH_THEN(X_CHOOSE_THEN `cm:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `min ca (min cb cm)` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `sqrt`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`t1 pow 2`; `&4`; `Xa:real`; `Xb:real`; `X:real`] NS_BP_FLATW_BOUNDS) THEN
  ANTS_TAC THENL [REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `z = ns_flatw (t1 pow 2) (&4) Xa Xb X` THEN
  ASM_CASES_TAC `X <= Xa * exp eps1` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `ca * exp(--(t1 pow 2 / log(X / Xa) pow 2))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `Xb * exp(--epsb) <= X` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `epsb:real`)) (concl th) &&
      can (find_term (aconv `rb:real^2->real^2`)) (concl th) &&
      can (find_term (aconv `TT:real^2->real^2`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `cb <= (rb:real^2->real^2)(vector[log(Xb / X); eta])$1` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `epsb:real`)) (concl th) &&
        can (find_term (aconv `log`)) (concl th) &&
        not (can (find_term (aconv `rb:real^2->real^2`)) (concl th)))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[NORM_MUL] THEN
    MP_TAC(ISPECL [`(rb:real^2->real^2)(vector[log(Xb / X); eta])`; `1`] COMPONENT_LE_NORM) THEN
    MP_TAC(SPEC `--(&4 / log(Xb / X) pow 2)` REAL_EXP_POS_LT) THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs s = s` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_REFL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `exp(--(&4 / log(Xb / X) pow 2)) * cb` THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `cm * &1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_MUL_RID] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `cm:real`)) (concl th))) THEN
    REWRITE_TAC[NS_BP_IN_CSTRIP] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[LIFT_DROP]]]);;

(* Theorem 4.6 (iv), derivative bounds with the explicit weight and the edge *)
(* distance: |d^l T0| <= C zeta delta^(-m).                                   *)
let NS_BP_S4_ZETA_DERIV = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> !l. ALL (\i. 1 <= i /\ i <= 2) l
             ==> ?C m. !X eta. &4 / Lam < X /\ X < exp(&3) * XR * xtail /\ abs eta < &1
                               ==> norm(iterated_partial l
                                          (\w:real^2. vector[ns_profT0th h Ff Uf (w$1) (w$2);
                                                             ns_profT0z h Ff Uf Pif (w$1) (w$2)]:real^2)
                                          (vector[X; eta])) <=
                                   C * ns_flatw (t1 pow 2) (&4) (&4 / Lam) (exp(&3) * XR * xtail) X *
                                   inv(ns_delta (&4 / Lam) (exp(&3) * XR * xtail) X) pow m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_KCOND_T0) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_BRIDGE) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_T0M_SMOOTH) THEN
  DISCH_THEN(X_CHOOSE_THEN `VT:real^2->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_LCOLLAR) THEN
  DISCH_THEN(X_CHOOSE_THEN `eps1:real` (X_CHOOSE_THEN `Ba:real^2->real^2`
    (X_CHOOSE_THEN `Wa:real^2->bool` (X_CHOOSE_THEN `ca:real` STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_RCOLLAR) THEN
  DISCH_THEN(X_CHOOSE_THEN `epsb:real` (X_CHOOSE_THEN `rb:real^2->real^2`
    (X_CHOOSE_THEN `Wb:real^2->bool` (X_CHOOSE_THEN `cb:real` STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC `Xb = exp(&3) * XR * xtail` THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ABBREV_TAC `Xa = &4 / Lam` THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ABBREV_TAC `TT = ns_bp_T0vecm h (Ff:real^2->real^1) (Uf:real^2->real^1) (ns_bp_press Pi0 Ff)` THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  SUBGOAL_THEN `Xa < Xa * exp eps1 /\ Xa * exp eps1 < Xb * exp(--epsb) /\
                Xb * exp(--epsb) < Xb /\ &0 < Xb`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_EXP_LT_1 THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. Xa < X /\ abs eta < &1
            ==> sqrt(ns_profT0th h Ff Uf X eta pow 2 + ns_profT0z h Ff Uf Pif X eta pow 2) =
                norm((TT:real^2->real^2)(vector[X; eta]))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_profT0th`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "TT" THEN REWRITE_TAC[ns_bp_T0vecm; VECTOR_2; NS_BP_NORM_VECTOR2];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. Xa <= X /\ X <= Xa * exp eps1
                    ==> &0 <= log(X / Xa) /\ log(X / Xa) <= eps1`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < X / Xa /\ &1 <= X / Xa` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN ASM_SIMP_TAC[EXP_LOG; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. Xb * exp(--epsb) <= X /\ X <= Xb
                    ==> &0 <= log(Xb / X) /\ log(Xb / X) <= epsb /\ &0 < X`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < Xb * exp(--epsb)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < Xb / X /\ &1 <= Xb / X` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN ASM_SIMP_TAC[EXP_LOG; REAL_LE_LDIV_EQ] THEN
    MP_TAC(ISPECL [`Xb * exp(--epsb)`; `X:real`; `exp epsb`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE; GSYM REAL_MUL_ASSOC; REAL_EXP_NEG_MUL2; REAL_MUL_RID] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!X eta. &0 < X /\ abs eta < &1
            ==> iterated_partial l
                  (\w:real^2. vector[ns_profT0th h Ff Uf (w$1) (w$2);
                                     ns_profT0z h Ff Uf Pif (w$1) (w$2)]:real^2)
                  (vector[X; eta]) =
                iterated_partial l (TT:real^2->real^2) (vector[X; eta])`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:num list`;
                   `\w:real^2. vector[ns_profT0th h Ff Uf (w$1) (w$2);
                                      ns_profT0z h Ff Uf Pif (w$1) (w$2)]:real^2`;
                   `TT:real^2->real^2`; `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`]
                  NS_BP_ITERATED_PARTIAL_LOCAL_OPEN) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[NS_BP_OPEN_POS_STRIP; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `ns_profT0th`)) (concl th) &&
        can (find_term (aconv `ns_bp_Qm`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "TT" THEN REWRITE_TAC[ns_bp_T0vecm];
      DISCH_THEN(MP_TAC o SPEC `vector[X:real;eta]:real^2`) THEN
      REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o check (fun th ->
    can (find_term (aconv `iterated_partial:(num)list->(real^2->real^2)->real^2->real^2`))
        (concl th) && can (find_term (aconv `eps1:real`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `CL:real` (X_CHOOSE_THEN `mL:num` ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o check (fun th ->
    can (find_term (aconv `iterated_partial:(num)list->(real^2->real^2)->real^2->real^2`))
        (concl th) && can (find_term (aconv `epsb:real`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `CR:real` (X_CHOOSE_THEN `mR:num` ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`TT:real^2->real^2`; `VT:real^2->bool`;
                 `ns_bp_cstrip (Xa * exp eps1) (Xb * exp(--epsb))`; `l:num list`]
                NS_BP_ITERATED_PARTIAL_BOUNDED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_BP_CSTRIP_COMPACT] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) <= &1}` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_bp_cstrip; SUBSET; IN_ELIM_THM] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_TAC `B:real`)] THEN
  ABBREV_TAC `kb = exp(--(&4 / log(Xb / (Xa * exp eps1)) pow 2))` THEN
  ABBREV_TAC `ka = exp(--(t1 pow 2 / log((Xb * exp(--epsb)) / Xa) pow 2))` THEN
  ABBREV_TAC `zm = exp(--(t1 pow 2 / log((Xa * exp eps1) / Xa) pow 2)) *
                   exp(--(&4 / log(Xb / (Xb * exp(--epsb))) pow 2))` THEN
  SUBGOAL_THEN `&0 < kb /\ &0 < ka /\ &0 < zm` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["kb"; "ka"; "zm"] THEN
    SIMP_TAC[REAL_EXP_POS_LT; REAL_LT_MUL];
    ALL_TAC] THEN
  EXISTS_TAC `abs CL / kb + abs CR / ka + abs B / zm` THEN EXISTS_TAC `mL + mR:num` THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `ns_profT0th`)) (concl th) &&
    can (find_term (aconv `iterated_partial:(num)list->(real^2->real^2)->real^2->real^2`))
        (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Xa:real`; `Xb:real`; `X:real`; `mL + mR:num`; `mL:num`] NS_BP_DELTA_POW) THEN
  MP_TAC(SPECL [`Xa:real`; `Xb:real`; `X:real`; `mL + mR:num`; `mR:num`] NS_BP_DELTA_POW) THEN
  ASM_REWRITE_TAC[ARITH_RULE `m:num <= m + n /\ n <= m + n`] THEN
  REWRITE_TAC[ARITH_RULE `mR:num <= mL + mR /\ mL:num <= mL + mR`] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t1 pow 2`; `&4`; `Xa:real`; `Xb:real`; `X:real`] NS_BP_FLATW_BOUNDS) THEN
  ANTS_TAC THENL [REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `z = ns_flatw (t1 pow 2) (&4) Xa Xb X` THEN
  ABBREV_TAC `D = inv(ns_delta Xa Xb X) pow (mL + mR:num)` THEN
  MP_TAC(SPECL [`abs CL / kb`; `abs CR / ka`; `abs B / zm`; `z:real`; `D:real`]
               NS_BP_SUM3_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < Xa * exp eps1 /\ &0 < Xb * exp(--epsb)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]; ALL_TAC] THEN
  ASM_CASES_TAC `X <= Xa * exp eps1` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs CL / kb * z * D` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_BP_COLLAR_BOUND THEN
    EXISTS_TAC `exp(--(t1 pow 2 / log(X / Xa) pow 2))` THEN
    EXISTS_TAC `log(X / Xa) rpow (--(&mL))` THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
    SUBGOAL_THEN `&0 < log(X / Xa) /\ &0 < log(Xb / (Xa * exp eps1)) /\
                  log(Xb / (Xa * exp eps1)) <= log(Xb / X)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`X:real`; `Xa:real`] NS_BP_LOG_RATIO) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`Xb:real`; `Xa * exp eps1`] NS_BP_LOG_RATIO) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN ASM_REAL_ARITH_TAC;
        MP_TAC(SPECL [`Xb:real`; `X:real`; `Xa * exp eps1`] NS_BP_LOG_DIV_MONO) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "kb" THEN EXPAND_TAC "z" THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      MATCH_MP_TAC NS_BP_FLATW_LOWER THEN ASM_REWRITE_TAC[REAL_LE_POW_2; REAL_LE_REFL] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `Xb * exp(--epsb) <= X` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs CR / ka * z * D` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_BP_COLLAR_BOUND THEN
    EXISTS_TAC `exp(--(&4 / log(Xb / X) pow 2))` THEN
    EXISTS_TAC `log(Xb / X) rpow (--(&mR))` THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
    SUBGOAL_THEN `&0 < log(Xb / X) /\ &0 < log((Xb * exp(--epsb)) / Xa) /\
                  log((Xb * exp(--epsb)) / Xa) <= log(X / Xa)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`Xb:real`; `X:real`] NS_BP_LOG_RATIO) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`Xb * exp(--epsb)`; `Xa:real`] NS_BP_LOG_RATIO) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN ASM_REAL_ARITH_TAC;
        MP_TAC(SPECL [`Xa:real`; `Xb * exp(--epsb)`; `X:real`] NS_BP_LOG_DIV_MONO) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "ka" THEN EXPAND_TAC "z" THEN
      MATCH_MP_TAC NS_BP_FLATW_LOWER THEN ASM_REWRITE_TAC[REAL_LE_POW_2; REAL_LE_REFL] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs B / zm * z * D` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_BP_MID_BOUND THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NS_BP_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log((Xa * exp eps1) / Xa) /\
                log((Xa * exp eps1) / Xa) <= log(X / Xa) /\
                &0 < log(Xb / (Xb * exp(--epsb))) /\
                log(Xb / (Xb * exp(--epsb))) <= log(Xb / X)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`Xa * exp eps1`; `Xa:real`] NS_BP_LOG_RATIO) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`Xa:real`; `Xa * exp eps1`; `X:real`] NS_BP_LOG_DIV_MONO) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MP_TAC(SPECL [`Xb:real`; `Xb * exp(--epsb)`] NS_BP_LOG_RATIO) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`Xb:real`; `X:real`; `Xb * exp(--epsb)`] NS_BP_LOG_DIV_MONO) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  EXPAND_TAC "zm" THEN EXPAND_TAC "z" THEN
  MATCH_MP_TAC NS_BP_FLATW_LOWER THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC);;

(* Theorem 4.6, the parameter clauses of ns_leading_profiles.                *)
let NS_BP_S4_ARITH = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> &0 < h /\ h < &1 / &100 /\ &0 < lam /\ &0 < cinf XR /\ &0 < cpatch XR /\
         &0 < &4 / Lam /\ &4 / Lam < (&4 / Lam + Xq) / &2 /\
         (&4 / Lam + Xq) / &2 < exp(&3) * XR * xtail /\
         &4 / Lam < XR * xv /\ XR * xv < exp(&3) * XR * xtail /\
         &4 / Lam < XR * (&2 * al 3 + be 3) / &3 /\
         XR * (&2 * al 3 + be 3) / &3 < XR * (al 3 + &2 * be 3) / &3 /\
         XR * (al 3 + &2 * be 3) / &3 < XR * (&2 * al 4 + be 4) / &3 /\
         XR * (&2 * al 4 + be 4) / &3 < XR * (al 4 + &2 * be 4) / &3 /\
         XR * (al 4 + &2 * be 4) / &3 < XR * xv`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&4 / Lam < XR * xgood` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ] THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
  MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `XR * xgood` THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ] THEN ASM_REAL_ARITH_TAC);;

(* Theorem 4.6 (i), (ii), (v): positivity, pressure, radial balance, limits *)
(* and angular budget, on the open eta range.                                *)
let NS_BP_S4_MISC = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> (!X eta. &0 <= X /\ abs eta < &1 ==> &0 < ns_pv Ff X eta) /\
         (!X eta. &0 <= X /\ abs eta < &1
                  ==> (\x. ns_pv Ff x eta pow 2) real_integrable_on {x | X <= x} /\
                      ns_pv Pif X eta = --(real_integral {x | X <= x} (\x. ns_pv Ff x eta pow 2))) /\
         (!X eta. &0 <= X /\ abs eta < &1 ==> ns_pX Pif X eta = ns_pv Ff X eta pow 2) /\
         (!eta. abs eta < &1
                ==> ((\X. ns_momM Uf X eta) ---> &0) at_posinfinity /\
                    ((\X. ns_momJ Ff Uf X eta) ---> &0) at_posinfinity /\
                    ((\X. ns_momS Ff Uf X eta) ---> &0) at_posinfinity /\
                    (\X. ns_profH Ff X eta - sqrt(&2 * X) * cinf XR * X rpow (--(&1 / &2 + h)))
                      real_integrable_on {X | &0 <= X} /\
                    real_integral {X | &0 <= X}
                      (\X. ns_profH Ff X eta - sqrt(&2 * X) * cinf XR * X rpow (--(&1 / &2 + h))) =
                    &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_FPOS) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PRESSURE) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PI_X) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_LIMITS) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_ANGULAR) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* Theorem 4.6 (iv) in the form of the statement                             *)
(* (zeta = ns_flatw (t1^2) 4 Xa Xb).                                         *)
let NS_BP_S4_ZETA_IFACE = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ?zeta c.
           &0 < c /\ smooth_map_on (:real^1) (lift o zeta o drop) /\
           (!X. &4 / Lam < X /\ X < exp(&3) * XR * xtail ==> &0 < zeta X) /\
           (!X. X <= &4 / Lam \/ exp(&3) * XR * xtail <= X ==> zeta X = &0) /\
           (!X eta. &4 / Lam < X /\ X < exp(&3) * XR * xtail /\ abs eta < &1
                    ==> c * zeta X <= sqrt(ns_profT0th h Ff Uf X eta pow 2 +
                                           ns_profT0z h Ff Uf Pif X eta pow 2)) /\
           (!l. ALL (\i. 1 <= i /\ i <= 2) l
                ==> ?C m. !X eta. &4 / Lam < X /\ X < exp(&3) * XR * xtail /\ abs eta < &1
                          ==> norm(iterated_partial l
                                     (\w:real^2. vector[ns_profT0th h Ff Uf (w$1) (w$2);
                                                        ns_profT0z h Ff Uf Pif (w$1) (w$2)]:real^2)
                                     (vector[X; eta]))
                              <= C * zeta X *
                                 min (&1) (min (log(X / (&4 / Lam)))
                                               (log((exp(&3) * XR * xtail) / X))) rpow (--(&m)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_ZETA_LOWER) THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_ZETA_DERIV) THEN DISCH_TAC THEN
  EXISTS_TAC `ns_flatw (t1 pow 2) (&4) (&4 / Lam) (exp(&3) * XR * xtail)` THEN
  EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&4 / Lam < exp(&3) * XR * xtail` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_BP_FLATW_SMOOTH2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`t1 pow 2`; `&4`; `&4 / Lam`; `exp(&3) * XR * xtail`; `X:real`]
                 NS_BP_FLATW_BOUNDS) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ANTS_TAC THENL [REAL_ARITH_TAC; SIMP_TAC[]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_flatw] THEN COND_CASES_TAC THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `m:num` ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`C1:real`; `m:num`] THEN
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`&4 / Lam`; `exp(&3) * XR * xtail`; `X:real`] NS_BP_DELTA_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM ns_delta] THEN ASM_SIMP_TAC[NS_BP_DELTA_RPOW]]);;

(* Step 4 of the proof of Theorem 4.6: the final profile satisfies all the   *)
(* clauses of ns_leading_profiles, with Xa = 4 / Lam, Xb = e^3 XR xtail,     *)
(* Xv = XR xv, the analytic collar end (Xa + Xq) / 2 and the patches I3, I4 *)
(* shrunk to their middle thirds.                                            *)
let NS_BP_STEP4 = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ?Xan'. ns_leading_profiles h lam (&4 / Lam) (exp(&3) * XR * xtail) Xan' (XR * xv)
                  (cinf XR) (cpatch XR)
                  (XR * (&2 * al 3 + be 3) / &3) (XR * (al 3 + &2 * be 3) / &3)
                  (XR * (&2 * al 4 + be 4) / &3) (XR * (al 4 + &2 * be 4) / &3) Ff Uf Pif`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `(&4 / Lam + Xq) / &2` THEN
  REWRITE_TAC[ns_leading_profiles] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   (map (fun l -> MATCH_MP l th)
        [NS_BP_S4_ARITH; NS_BP_S4_REG; NS_BP_S4_MISC; NS_BP_S4_ANALYTIC;
         NS_BP_S4_T0_SUPPORT; NS_BP_S4_LOWER; NS_BP_S4_NMAP; NS_BP_S4_ZETA_IFACE;
         NS_BP_S4_EXTERIOR])));;

(* ========================================================================= *)
(* Fragment f4r: Step 3 of the proof of Theorem 4.6, the five-moment         *)
(* repair ((4.42); Lemma 4.7 = A.1 + A.2).  Bumps on five ordered            *)
(* disjoint intervals of (Y0, Y1); weighted bump kernels; the two moment     *)
(* matrices (Lemma A.1, NS_POWER_MOMENT_DET); the five integrands and        *)
(* cumulative integrals of the repaired pair.                                *)
(* ========================================================================= *)

let NS_BP_CUTOFF_LE1 = prove
 (`!t. cutoff_flat t <= &1`,
  GEN_TAC THEN REWRITE_TAC[cutoff_flat] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_POS] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_NEG_LE0] THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC);;

let NS_BP_BUMP_PROPS = prove
 (`!a b x. &0 <= ns_bp_bump a b x /\ ns_bp_bump a b x <= &1 /\
           (x <= a \/ b <= x ==> ns_bp_bump a b x = &0) /\
           (a < x /\ x < b ==> &0 < ns_bp_bump a b x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_bump] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[CUTOFF_FLAT_POS_LE];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[CUTOFF_FLAT_POS_LE; NS_BP_CUTOFF_LE1];
    DISCH_TAC THEN REWRITE_TAC[REAL_ENTIRE] THEN
    FIRST_X_ASSUM DISJ_CASES_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
    MATCH_MP_TAC CUTOFF_FLAT_ZERO THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[CUTOFF_FLAT_POS_LT] THEN
    ASM_REAL_ARITH_TAC]);;

let NS_BP_SL_CUTOFF = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(cutoff_flat(f x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. lift(cutoff_flat(f x))) =
                (lift o cutoff_flat o drop) o (\x. lift(f x))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; CUTOFF_FLAT_SMOOTH]);;

let NS_BP_SL_BUMP = prove
 (`!s a b (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(ns_bp_bump a b (f x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_bump] THEN MATCH_MP_TAC NS_BP_SL_MUL THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NS_BP_SL_CUTOFF THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_BP_SL_SUB THEN ASM_REWRITE_TAC[NS_BP_SL_CONST]);;

let NS_BP_SL_RPOW = prove
 (`!s (f:real^M->real) p. open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(f x rpow p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `p:real`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

(* The five intervals of the repair patch. *)
let NS_BP_RLAYOUT = prove
 (`!Y0 Y1 k. Y0 < Y1 /\ 1 <= k /\ k <= 5
     ==> Y0 < ns_bp_rlo Y0 Y1 k /\ ns_bp_rlo Y0 Y1 k < ns_bp_rhi Y0 Y1 k /\
         ns_bp_rhi Y0 Y1 k < Y1 /\
         (k < 5 ==> ns_bp_rhi Y0 Y1 k < ns_bp_rlo Y0 Y1 (k + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &k /\ &k <= &5` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  REWRITE_TAC[ns_bp_rlo; ns_bp_rhi; GSYM REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `&0 < (Y1 - Y0) / &11` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> y < y + x`) THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `a < b ==> y + a < y + b`) THEN MATCH_MP_TAC REAL_LT_RMUL THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `&11 * d = Y1 - Y0 /\ a * d < &11 * d ==> Y0 + a * d < Y1`) THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_DIV_LMUL THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `a < b ==> y + a < y + b`) THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC]);;

(* Weighted bump kernels: zero outside [lo, hi], smooth on the whole line.  *)
let NS_BP_KER_ZERO = prove
 (`!Y0 Y1 c p k m x. 1 <= m /\ (x <= ns_bp_rlo Y0 Y1 k \/ ns_bp_rhi Y0 Y1 k <= x)
     ==> ns_bp_ker Y0 Y1 c p k m x = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[ns_bp_ker; ns_bp_rb] THEN
  MP_TAC(SPECL [`ns_bp_rlo Y0 Y1 k`; `ns_bp_rhi Y0 Y1 k`; `x:real`] NS_BP_BUMP_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[REAL_POW_ZERO] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC]);;

let NS_BP_KER_SMOOTH = prove
 (`!Y0 Y1 c p k m. &0 < ns_bp_rlo Y0 Y1 k /\ 1 <= m
     ==> smooth_map_on (:real^1) (\x. lift(ns_bp_ker Y0 Y1 c p k m (drop x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(:real^1) = {x:real^1 | &0 < drop x} UNION {x | drop x < ns_bp_rlo Y0 Y1 k}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_UNION; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `open {x:real^1 | &0 < drop x} /\ open {x:real^1 | drop x < ns_bp_rlo Y0 Y1 k}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[OPEN_DROP_POSITIVE] THEN
    REWRITE_TAC[drop; OPEN_HALFSPACE_COMPONENT_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_BP_SMOOTH_UNION THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_bp_ker; ns_bp_rb] THEN
    MATCH_MP_TAC NS_BP_SL_MUL THEN ASM_REWRITE_TAC[NS_BP_SL_CONST] THEN
    MATCH_MP_TAC NS_BP_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_BP_SL_RPOW THEN ASM_SIMP_TAC[IN_ELIM_THM; LIFT_DROP; ETA_AX] THEN
      REWRITE_TAC[SMOOTH_MAP_ON_ID];
      MATCH_MP_TAC NS_BP_SL_POW THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_BP_SL_BUMP THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX; SMOOTH_MAP_ON_ID]];
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\x:real^1. lift(&0)` THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_BP_KER_ZERO THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

let NS_BP_KER_RCONT = prove
 (`!Y0 Y1 c p k m s. &0 < ns_bp_rlo Y0 Y1 k /\ 1 <= m
     ==> (ns_bp_ker Y0 Y1 c p k m) real_continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  MP_TAC(SPEC_ALL NS_BP_KER_SMOOTH) THEN ASM_REWRITE_TAC[o_DEF]);;

let NS_BP_KER_BOUND = prove
 (`!Y0 Y1 c p k m. &0 < ns_bp_rlo Y0 Y1 k /\ 1 <= m
     ==> ?B. &0 < B /\ !x. abs(ns_bp_ker Y0 Y1 c p k m x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^1. lift(ns_bp_ker Y0 Y1 c p k m (drop x))`;
                 `interval[lift(ns_bp_rlo Y0 Y1 k), lift(ns_bp_rhi Y0 Y1 k)]`]
                COMPACT_CONTINUOUS_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_INTERVAL] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_SIMP_TAC[NS_BP_KER_SMOOTH];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real` THEN
  ASM_CASES_TAC `ns_bp_rlo Y0 Y1 k <= x /\ x <= ns_bp_rhi Y0 Y1 k` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `lift x`) THEN
    ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; NORM_LIFT];
    MP_TAC(SPECL [`Y0:real`; `Y1:real`; `c:real`; `p:real`; `k:num`; `m:num`; `x:real`]
                 NS_BP_KER_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

(* Integrals of a kernel over [0, X]. *)
let NS_BP_KER_INTEGRAL = prove
 (`!Y0 Y1 c p k m. &0 < ns_bp_rlo Y0 Y1 k /\ ns_bp_rlo Y0 Y1 k < ns_bp_rhi Y0 Y1 k /\ 1 <= m
     ==> (!a b. (ns_bp_ker Y0 Y1 c p k m) real_integrable_on real_interval[a,b]) /\
         (!X. ns_bp_rhi Y0 Y1 k <= X
              ==> real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 c p k m) =
                  real_integral (real_interval[ns_bp_rlo Y0 Y1 k,ns_bp_rhi Y0 Y1 k])
                                (ns_bp_ker Y0 Y1 c p k m)) /\
         (?K. !X. &0 <= X
                  ==> abs(real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 c p k m)) <= K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `g = ns_bp_ker Y0 Y1 c p k m` THEN
  ABBREV_TAC `lo = ns_bp_rlo Y0 Y1 k` THEN ABBREV_TAC `hi = ns_bp_rhi Y0 Y1 k` THEN
  SUBGOAL_THEN `!a b. (g:real->real) real_integrable_on real_interval[a,b]` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    EXPAND_TAC "g" THEN MATCH_MP_TAC NS_BP_KER_RCONT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x <= lo \/ hi <= x ==> (g:real->real) x = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN MATCH_MP_TAC NS_BP_KER_ZERO THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. (!x. x IN real_interval[a,b] ==> (g:real->real) x = &0)
                      ==> real_integral (real_interval[a,b]) g = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `real_integral (real_interval[a,b]) (\x:real. &0)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_INTEGRAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. hi <= X ==> real_integral (real_interval[&0,X]) (g:real->real) =
                                real_integral (real_interval[lo,hi]) g` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`g:real->real`; `&0`; `X:real`; `lo:real`] REAL_INTEGRAL_COMBINE) THEN
    MP_TAC(ISPECL [`g:real->real`; `lo:real`; `X:real`; `hi:real`] REAL_INTEGRAL_COMBINE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `real_integral (real_interval[&0,lo]) (g:real->real) = &0 /\
                  real_integral (real_interval[hi,X]) (g:real->real) = &0` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`Y0:real`; `Y1:real`; `c:real`; `p:real`; `k:num`; `m:num`] NS_BP_KER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B * hi` THEN X_GEN_TAC `X:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `hi <= X` THENL
   [ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B * (hi - lo)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN EXISTS_TAC `g:real->real` THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
      EXPAND_TAC "g" THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B * (X - &0)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN EXISTS_TAC `g:real->real` THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
      EXPAND_TAC "g" THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]]);;

let NS_BP_RB_KER = prove
 (`!Y0 Y1 k x. ns_bp_rb Y0 Y1 k x = ns_bp_ker Y0 Y1 (&1) (&0) k 1 x`,
  REWRITE_TAC[ns_bp_ker; RPOW_0; REAL_POW_1; REAL_MUL_LID]);;

let NS_BP_RB_FACTS = prove
 (`!Y0 Y1 k. &0 < Y0 /\ Y0 < Y1 /\ 1 <= k /\ k <= 5
     ==> (ns_bp_rb Y0 Y1 k) real_continuous_on real_interval[ns_bp_rlo Y0 Y1 k,ns_bp_rhi Y0 Y1 k] /\
         (!x. x IN real_interval[ns_bp_rlo Y0 Y1 k,ns_bp_rhi Y0 Y1 k] ==> &0 <= ns_bp_rb Y0 Y1 k x) /\
         (?x. x IN real_interval[ns_bp_rlo Y0 Y1 k,ns_bp_rhi Y0 Y1 k] /\ ~(ns_bp_rb Y0 Y1 k x = &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_BP_RLAYOUT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `ns_bp_rb Y0 Y1 k = ns_bp_ker Y0 Y1 (&1) (&0) k 1` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; NS_BP_RB_KER]; ALL_TAC] THEN
    MATCH_MP_TAC NS_BP_KER_RCONT THEN REWRITE_TAC[LE_REFL] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_bp_rb; NS_BP_BUMP_PROPS];
    EXISTS_TAC `(ns_bp_rlo Y0 Y1 k + ns_bp_rhi Y0 Y1 k) / &2` THEN
    REWRITE_TAC[IN_REAL_INTERVAL; ns_bp_rb] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MP_TAC(SPECL [`ns_bp_rlo Y0 Y1 k`; `ns_bp_rhi Y0 Y1 k`;
                  `(ns_bp_rlo Y0 Y1 k + ns_bp_rhi Y0 Y1 k) / &2`] NS_BP_BUMP_PROPS) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN ASM_REAL_ARITH_TAC]);;

(* The U block: weights x^0, x^(-lam) against the bumps 1, 2. *)
let NS_BP_RMU_DET = prove
 (`!Y0 Y1 lam. &0 < Y0 /\ Y0 < Y1 /\ &0 < lam
   ==> ~(real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
           (\x. x rpow &0 * ns_bp_rb Y0 Y1 1 x) *
         real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
           (\x. x rpow (--lam) * ns_bp_rb Y0 Y1 2 x) -
         real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
           (\x. x rpow &0 * ns_bp_rb Y0 Y1 2 x) *
         real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
           (\x. x rpow (--lam) * ns_bp_rb Y0 Y1 1 x) = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `1`] NS_BP_RLAYOUT) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `2`] NS_BP_RLAYOUT) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `1`] NS_BP_RB_FACTS) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `2`] NS_BP_RB_FACTS) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`vector[&0; --lam]:real^2`; `\j x. ns_bp_rb Y0 Y1 j x`;
                 `vector[ns_bp_rlo Y0 Y1 1; ns_bp_rlo Y0 Y1 2]:real^2`;
                 `vector[ns_bp_rhi Y0 Y1 1; ns_bp_rhi Y0 Y1 2]:real^2`] NS_POWER_MOMENT_DET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DIMINDEX_2] THEN REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
      SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC DISJ_CASES_TAC) THEN
      ASM_REWRITE_TAC[VECTOR_2; ARITH] THEN ASM_REAL_ARITH_TAC;
      GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `j = 1 \/ j = 2` DISJ_CASES_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC];
      GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `j = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[VECTOR_2; ARITH];
      GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `j = 1 \/ j = 2` DISJ_CASES_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[VECTOR_2; ETA_AX] THEN ASM_MESON_TAC[];
        ASM_REWRITE_TAC[VECTOR_2; ETA_AX] THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  SIMP_TAC[DIMINDEX_2; DET_2; LAMBDA_BETA; ARITH; VECTOR_2] THEN ASM_REWRITE_TAC[]);;

(* The E block: weights x^(1/2), x^(-1/2-lam), x^(-3/2-lam) against the     *)
(* bumps 3, 4, 5; invertible by Lemma A.1.                                   *)
let NS_BP_RME_INV = prove
 (`!Y0 Y1 lam. &0 < Y0 /\ Y0 < Y1 /\ &0 < lam ==> invertible(ns_bp_rME Y0 Y1 lam)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INVERTIBLE_DET_NZ; ns_bp_rME] THEN
  MAP_EVERY (fun k -> MP_TAC(SPECL [`Y0:real`; `Y1:real`; k] NS_BP_RLAYOUT) THEN
                      MP_TAC(SPECL [`Y0:real`; `Y1:real`; k] NS_BP_RB_FACTS))
            [`3`; `4`; `5`] THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`vector[&1 / &2; --(&1 / &2 + lam); --(&3 / &2 + lam)]:real^3`;
                 `\j x. ns_bp_rb Y0 Y1 (j + 2) x`;
                 `vector[ns_bp_rlo Y0 Y1 3; ns_bp_rlo Y0 Y1 4; ns_bp_rlo Y0 Y1 5]:real^3`;
                 `vector[ns_bp_rhi Y0 Y1 3; ns_bp_rhi Y0 Y1 4; ns_bp_rhi Y0 Y1 5]:real^3`]
                NS_POWER_MOMENT_DET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DIMINDEX_3] THEN REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
      SUBGOAL_THEN `(i = 1 \/ i = 2 \/ i = 3) /\ (j = 1 \/ j = 2 \/ j = 3)` MP_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)
                                 (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
      REWRITE_TAC[VECTOR_3; ARITH] THEN ASM_REAL_ARITH_TAC;
      GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `j = 1 \/ j = 2 \/ j = 3` MP_TAC THENL
       [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)] THEN
      REWRITE_TAC[VECTOR_3] THEN ASM_REAL_ARITH_TAC;
      GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `j = 1 \/ j = 2` MP_TAC THENL
       [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)] THEN
      REWRITE_TAC[VECTOR_3; ARITH] THEN ASM_REAL_ARITH_TAC;
      GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `j = 1 \/ j = 2 \/ j = 3` MP_TAC THENL
       [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)] THEN
      REWRITE_TAC[VECTOR_3; ARITH; ETA_AX] THEN ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[]]);;

(* Kernel algebra: products, powers of x, constants, square roots. *)
let NS_BP_RB_ZERO = prove
 (`!Y0 Y1 k x. ~(ns_bp_rlo Y0 Y1 k < x /\ x < ns_bp_rhi Y0 Y1 k) ==> ns_bp_rb Y0 Y1 k x = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_rb] THEN
  MP_TAC(SPECL [`ns_bp_rlo Y0 Y1 k`; `ns_bp_rhi Y0 Y1 k`; `x:real`] NS_BP_BUMP_PROPS) THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN ASM_REAL_ARITH_TAC);;

let NS_BP_RB_DISJ = prove
 (`!Y0 Y1 k l x. Y0 < Y1 /\ ~(k = l)
     ==> ns_bp_rb Y0 Y1 k x * ns_bp_rb Y0 Y1 l x = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (Y1 - Y0) / &11` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!k l. k < l ==> ns_bp_rhi Y0 Y1 k < ns_bp_rlo Y0 Y1 l` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_rlo; ns_bp_rhi] THEN
    MATCH_MP_TAC(REAL_ARITH `a < b ==> y + a < y + b`) THEN MATCH_MP_TAC REAL_LT_RMUL THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE `(k:num) < l ==> k + 1 <= l`)) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ENTIRE] THEN
  ASM_CASES_TAC `ns_bp_rlo Y0 Y1 k < x /\ x < ns_bp_rhi Y0 Y1 k` THENL
   [DISJ2_TAC THEN MATCH_MP_TAC NS_BP_RB_ZERO THEN
    DISJ_CASES_TAC(ARITH_RULE `(k:num) < l \/ l < k \/ k = l`) THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `l:num`]) THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(DISJ_CASES_TAC) THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `k:num`]) THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPECL [`ns_bp_rlo Y0 Y1 l`; `ns_bp_rhi Y0 Y1 l`; `x:real`] NS_BP_BUMP_PROPS) THEN
        ASM_REAL_ARITH_TAC;
        ASM_MESON_TAC[]]];
    DISJ1_TAC THEN MATCH_MP_TAC NS_BP_RB_ZERO THEN ASM_REWRITE_TAC[]]);;

let NS_BP_KER_SCAL = prove
 (`!Y0 Y1 a c p k m x. a * ns_bp_ker Y0 Y1 c p k m x = ns_bp_ker Y0 Y1 (a * c) p k m x`,
  REWRITE_TAC[ns_bp_ker; REAL_MUL_ASSOC]);;

let NS_BP_KER_NONPOS = prove
 (`!Y0 Y1 c p k m x. &0 < ns_bp_rlo Y0 Y1 k /\ 1 <= m /\ x <= &0
     ==> ns_bp_ker Y0 Y1 c p k m x = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BP_KER_ZERO THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let NS_BP_KER_MUL = prove
 (`!Y0 Y1 c1 p1 c2 p2 k m1 m2 x. &0 < ns_bp_rlo Y0 Y1 k /\ 1 <= m1 /\ 1 <= m2
     ==> ns_bp_ker Y0 Y1 c1 p1 k m1 x * ns_bp_ker Y0 Y1 c2 p2 k m2 x =
         ns_bp_ker Y0 Y1 (c1 * c2) (p1 + p2) k (m1 + m2) x`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 < x` THENL
   [ASM_SIMP_TAC[ns_bp_ker; RPOW_ADD; REAL_POW_ADD] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `x <= &0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`Y0:real`; `Y1:real`; `c1:real`; `p1:real`; `k:num`; `m1:num`; `x:real`]
                 NS_BP_KER_NONPOS) THEN
    MP_TAC(SPECL [`Y0:real`; `Y1:real`; `c1 * c2:real`; `p1 + p2:real`; `k:num`; `m1 + m2:num`;
                  `x:real`] NS_BP_KER_NONPOS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LZERO]]);;

let NS_BP_KER_DISJ = prove
 (`!Y0 Y1 c1 p1 c2 p2 k l m1 m2 x. Y0 < Y1 /\ ~(k = l) /\ 1 <= m1 /\ 1 <= m2
     ==> ns_bp_ker Y0 Y1 c1 p1 k m1 x * ns_bp_ker Y0 Y1 c2 p2 l m2 x = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`; `l:num`; `x:real`] NS_BP_RB_DISJ) THEN
  ASM_REWRITE_TAC[REAL_ENTIRE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_bp_ker; REAL_POW_ZERO; REAL_ENTIRE] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= m ==> ~(m = 0)`]);;

let NS_BP_KER_XMUL = prove
 (`!Y0 Y1 c p k m x. &0 < ns_bp_rlo Y0 Y1 k /\ 1 <= m
     ==> x * ns_bp_ker Y0 Y1 c p k m x = ns_bp_ker Y0 Y1 c (p + &1) k m x`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 < x` THENL
   [ASM_SIMP_TAC[ns_bp_ker; RPOW_ADD] THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `x <= &0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_BP_KER_NONPOS; REAL_MUL_RZERO]]);;

let NS_BP_KER_SQRT = prove
 (`!Y0 Y1 c p k m x. &0 < ns_bp_rlo Y0 Y1 k /\ 1 <= m
     ==> sqrt(&2 * x) * ns_bp_ker Y0 Y1 c p k m x =
         ns_bp_ker Y0 Y1 (sqrt(&2) * c) (p + &1 / &2) k m x`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 < x` THENL
   [ASM_SIMP_TAC[ns_bp_ker; RPOW_ADD; SQRT_MUL; REAL_LT_IMP_LE; REAL_POS; RPOW_SQRT] THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `x <= &0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_BP_KER_NONPOS; REAL_MUL_RZERO]]);;

let NS_BP_RPOW_ST = prove
 (`!x lam. &0 < x
     ==> x rpow &0 = &1 /\ x rpow (&1 / &2) = sqrt x /\
         x rpow (--(&1 / &2)) = inv(sqrt x) /\
         x rpow (--(&1 / &2 + lam)) = x rpow (--lam) * inv(sqrt x) /\
         x rpow (--(&1) - lam) = x rpow (--lam) * inv(sqrt x pow 2) /\
         x rpow (--(&3 / &2 + lam)) = x rpow (--lam) * inv(sqrt x pow 3) /\
         x rpow (--(&1)) = inv(sqrt x pow 2) /\
         x = sqrt x pow 2 /\ &0 < sqrt x /\ &0 < x rpow (--lam)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt x` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `x rpow (&1 / &2) = sqrt x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `x rpow (--(&1 / &2)) = inv(sqrt x)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN `!a b. x rpow (a + b) = x rpow a * x rpow b` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_ADD]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RPOW_0];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_ARITH `--(&1 / &2 + lam) = --lam + --(&1 / &2)`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_ARITH `--(&1) - lam = --lam + --(&1 / &2) + --(&1 / &2)`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_FIELD `&0 < s ==> t * inv s * inv s = t * inv(s pow 2)`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_ARITH `--(&3 / &2 + lam) =
                            --lam + --(&1 / &2) + --(&1 / &2) + --(&1 / &2)`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_FIELD `&0 < s ==> t * inv s * inv s * inv s = t * inv(s pow 3)`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_ARITH `--(&1) = --(&1 / &2) + --(&1 / &2)`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_FIELD `&0 < s ==> inv s * inv s = inv(s pow 2)`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RPOW_POS_LT]]);;

(* At each x at most one of the five bumps is nonzero. *)
let NS_BP_RB_CASES = prove
 (`!Y0 Y1 x. Y0 < Y1
     ==> (ns_bp_rb Y0 Y1 1 x = &0 /\ ns_bp_rb Y0 Y1 2 x = &0 /\ ns_bp_rb Y0 Y1 3 x = &0 /\
          ns_bp_rb Y0 Y1 4 x = &0 /\ ns_bp_rb Y0 Y1 5 x = &0) \/
         (Y0 < x /\ x < Y1 /\
          ns_bp_rb Y0 Y1 2 x = &0 /\ ns_bp_rb Y0 Y1 3 x = &0 /\
          ns_bp_rb Y0 Y1 4 x = &0 /\ ns_bp_rb Y0 Y1 5 x = &0) \/
         (Y0 < x /\ x < Y1 /\
          ns_bp_rb Y0 Y1 1 x = &0 /\ ns_bp_rb Y0 Y1 3 x = &0 /\
          ns_bp_rb Y0 Y1 4 x = &0 /\ ns_bp_rb Y0 Y1 5 x = &0) \/
         (Y0 < x /\ x < Y1 /\
          ns_bp_rb Y0 Y1 1 x = &0 /\ ns_bp_rb Y0 Y1 2 x = &0 /\
          ns_bp_rb Y0 Y1 4 x = &0 /\ ns_bp_rb Y0 Y1 5 x = &0) \/
         (Y0 < x /\ x < Y1 /\
          ns_bp_rb Y0 Y1 1 x = &0 /\ ns_bp_rb Y0 Y1 2 x = &0 /\
          ns_bp_rb Y0 Y1 3 x = &0 /\ ns_bp_rb Y0 Y1 5 x = &0) \/
         (Y0 < x /\ x < Y1 /\
          ns_bp_rb Y0 Y1 1 x = &0 /\ ns_bp_rb Y0 Y1 2 x = &0 /\
          ns_bp_rb Y0 Y1 3 x = &0 /\ ns_bp_rb Y0 Y1 4 x = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun k -> MP_TAC(SPECL [`Y0:real`; `Y1:real`; k] NS_BP_RLAYOUT))
            [`1`; `2`; `3`; `4`; `5`] THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. ~(ns_bp_rlo Y0 Y1 k < x /\ x < ns_bp_rhi Y0 Y1 k) ==> ns_bp_rb Y0 Y1 k x = &0`
  ASSUME_TAC THENL [REWRITE_TAC[NS_BP_RB_ZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `ns_bp_rlo Y0 Y1 1 < x /\ x < ns_bp_rhi Y0 Y1 1` THENL
   [DISJ2_TAC THEN DISJ1_TAC THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_bp_rlo Y0 Y1 2 < x /\ x < ns_bp_rhi Y0 Y1 2` THENL
   [DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN REPEAT CONJ_TAC THEN
    TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_bp_rlo Y0 Y1 3 < x /\ x < ns_bp_rhi Y0 Y1 3` THENL
   [DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN REPEAT CONJ_TAC THEN
    TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_bp_rlo Y0 Y1 4 < x /\ x < ns_bp_rhi Y0 Y1 4` THENL
   [DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN REPEAT CONJ_TAC THEN
    TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_bp_rlo Y0 Y1 5 < x /\ x < ns_bp_rhi Y0 Y1 5` THENL
   [DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN REPEAT CONJ_TAC THEN
    TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    DISJ1_TAC THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The five integrands (4.15) of the repaired pair: the old integrand plus  *)
(* bump kernels, with the patch values U = 0, E = cp f X^(-1/2-lam).        *)
let NS_BP_REP_INTEG = prove
 (`!lam cp A1 B1 Y0 Y1 (F1:real^2->real^1) (U1:real^2->real^1) a1 a2 y1 y2 y3 x eta.
     &0 < A1 /\ A1 < Y0 /\ Y0 < Y1 /\ Y1 < B1 /\ abs eta <= &1 /\
     ns_bp_rpatch lam cp A1 B1 F1 U1
     ==> ns_pv (ns_bp_repU Y0 Y1 a1 a2 U1) x eta =
           ns_pv U1 x eta + a1 eta * ns_bp_ker Y0 Y1 (&1) (&0) 1 1 x +
           a2 eta * ns_bp_ker Y0 Y1 (&1) (&0) 2 1 x /\
         ns_profH (ns_bp_repF Y0 Y1 y1 y2 y3 F1) x eta =
           ns_profH F1 x eta + inv(&1 + eta pow 2) *
             (y1 eta * ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 3 1 x +
              y2 eta * ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 4 1 x +
              y3 eta * ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 5 1 x) /\
         ns_pv (ns_bp_repU Y0 Y1 a1 a2 U1) x eta * ns_profH (ns_bp_repF Y0 Y1 y1 y2 y3 F1) x eta =
           ns_pv U1 x eta * ns_profH F1 x eta + inv(&1 + eta pow 2) *
             (a1 eta * ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 1 1 x +
              a2 eta * ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 2 1 x) /\
         ns_pv (ns_bp_repU Y0 Y1 a1 a2 U1) x eta pow 2 -
         ns_profE (ns_bp_repF Y0 Y1 y1 y2 y3 F1) x eta pow 2 / &2 =
           (ns_pv U1 x eta pow 2 - ns_profE F1 x eta pow 2 / &2) +
           (a1 eta pow 2 * ns_bp_ker Y0 Y1 (&1) (&0) 1 2 x +
            a2 eta pow 2 * ns_bp_ker Y0 Y1 (&1) (&0) 2 2 x) -
           inv(&1 + eta pow 2) pow 2 *
             (y1 eta * ns_bp_ker Y0 Y1 cp (--(&1 / &2 + lam)) 3 1 x +
              y2 eta * ns_bp_ker Y0 Y1 cp (--(&1 / &2 + lam)) 4 1 x +
              y3 eta * ns_bp_ker Y0 Y1 cp (--(&1 / &2 + lam)) 5 1 x) -
           inv(&1 + eta pow 2) pow 2 *
             (y1 eta pow 2 * ns_bp_ker Y0 Y1 (&1 / &2) (&0) 3 2 x +
              y2 eta pow 2 * ns_bp_ker Y0 Y1 (&1 / &2) (&0) 4 2 x +
              y3 eta pow 2 * ns_bp_ker Y0 Y1 (&1 / &2) (&0) 5 2 x) /\
         ns_pv (ns_bp_repF Y0 Y1 y1 y2 y3 F1) x eta pow 2 =
           ns_pv F1 x eta pow 2 +
           inv(&1 + eta pow 2) pow 2 *
             (y1 eta * ns_bp_ker Y0 Y1 cp (--(&3 / &2 + lam)) 3 1 x +
              y2 eta * ns_bp_ker Y0 Y1 cp (--(&3 / &2 + lam)) 4 1 x +
              y3 eta * ns_bp_ker Y0 Y1 cp (--(&3 / &2 + lam)) 5 1 x) +
           inv(&1 + eta pow 2) pow 2 *
             (y1 eta pow 2 * ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 3 2 x +
              y2 eta pow 2 * ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 4 2 x +
              y3 eta pow 2 * ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 5 2 x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pv; ns_profH; ns_profE; ns_bp_repU; ns_bp_repF; VECTOR_2; DROP_ADD;
              LIFT_DROP; ns_bp_ker] THEN
  ABBREV_TAC `u = drop((U1:real^2->real^1)(vector[x;eta]))` THEN
  ABBREV_TAC `f = drop((F1:real^2->real^1)(vector[x;eta]))` THEN
  ABBREV_TAC `phi = inv(&1 + eta pow 2)` THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `x:real`] NS_BP_RB_CASES) THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `A1 < x /\ x < B1` THENL
   [ALL_TAC;
    SUBGOAL_THEN `!k. 1 <= k /\ k <= 5 ==> ns_bp_rb Y0 Y1 k x = &0` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BP_RB_ZERO THEN
      MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_BP_RLAYOUT) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(K ALL_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IMP_CONJ]) THEN
    ASM_SIMP_TAC[ARITH; REAL_POW_ZERO; REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_ADD_RID] THEN
    REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `ns_bp_rpatch lam cp A1 B1 (F1:real^2->real^1) (U1:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_rpatch] THEN DISCH_THEN(MP_TAC o SPECL [`x:real`; `eta:real`]) THEN
  ASM_REWRITE_TAC[ns_pv; ns_profE] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `lam:real`] NS_BP_RPOW_ST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `sqrt(&2 * x) = sqrt(&2) * sqrt x /\ &0 < sqrt(&2) /\ sqrt(&2) pow 2 = &2`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SQRT_MUL; REAL_POS; SQRT_POS_LT; REAL_OF_NUM_LT; ARITH; SQRT_POW_2] THEN
    ASM_SIMP_TAC[SQRT_MUL; REAL_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `s = sqrt x` THEN ABBREV_TAC `t = x rpow (--lam)` THEN ABBREV_TAC `r2 = sqrt(&2)` THEN
  SUBGOAL_THEN `f = cp * phi * t * inv r2 * inv(s pow 2)` SUBST1_TAC THENL
   [UNDISCH_TAC `sqrt (&2 * x) * f = cp * phi * x rpow --(&1 / &2 + lam)` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun t -> UNDISCH_TAC t) [`&0 < s`; `&0 < r2`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MAP_EVERY (fun k -> ABBREV_TAC (mk_eq(mk_var("rr"^k,`:real`),
                                        mk_comb(`ns_bp_rb Y0 Y1`, mk_small_numeral (int_of_string k)) |> fun t -> mk_comb(t,`x:real`))))
    ["1";"2";"3";"4";"5"] THEN
  UNDISCH_TAC `x = s pow 2` THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  MAP_EVERY (fun t -> UNDISCH_TAC t) [`&0 < s`; `&0 < r2`; `r2 pow 2 = &2`] THEN
  CONV_TAC REAL_FIELD);;

let NS_BP_KER_INTEGRABLE = prove
 (`!Y0 Y1 c p k m a b. &0 < Y0 /\ Y0 < Y1 /\ 1 <= k /\ k <= 5 /\ 1 <= m
     ==> (ns_bp_ker Y0 Y1 c p k m) real_integrable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_BP_RLAYOUT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `c:real`; `p:real`; `k:num`; `m:num`] NS_BP_KER_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

(* Linearity of the integral for the five shapes of the moment increments. *)
let NS_BP_INT_SHAPE2 = prove
 (`!s (g:real->real) k1 k2 c1 c2.
     g real_integrable_on s /\ k1 real_integrable_on s /\ k2 real_integrable_on s
     ==> real_integral s (\x. g x + c1 * k1 x + c2 * k2 x) =
         real_integral s g + c1 * real_integral s k1 + c2 * real_integral s k2`,
  SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_ADD; REAL_INTEGRABLE_LMUL]);;

let NS_BP_INT_SHAPE2A = prove
 (`!s (g:real->real) k1 k2 A c1 c2.
     g real_integrable_on s /\ k1 real_integrable_on s /\ k2 real_integrable_on s
     ==> real_integral s (\x. g x + A * (c1 * k1 x + c2 * k2 x)) =
         real_integral s g + A * (c1 * real_integral s k1 + c2 * real_integral s k2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  REPEAT((MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD ORELSE MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB ORELSE
          MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL) THEN TRY CONJ_TAC) THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]);;

let NS_BP_INT_SHAPE3A = prove
 (`!s (g:real->real) k1 k2 k3 A c1 c2 c3.
     g real_integrable_on s /\ k1 real_integrable_on s /\ k2 real_integrable_on s /\
     k3 real_integrable_on s
     ==> real_integral s (\x. g x + A * (c1 * k1 x + c2 * k2 x + c3 * k3 x)) =
         real_integral s g +
         A * (c1 * real_integral s k1 + c2 * real_integral s k2 + c3 * real_integral s k3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  REPEAT((MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD ORELSE MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB ORELSE
          MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL) THEN TRY CONJ_TAC) THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]);;

let NS_BP_INT_SHAPES = prove
 (`!s (g:real->real) k1 k2 m1 m2 m3 n1 n2 n3 c1 c2 A d1 d2 d3 B e1 e2 e3.
     g real_integrable_on s /\ k1 real_integrable_on s /\ k2 real_integrable_on s /\
     m1 real_integrable_on s /\ m2 real_integrable_on s /\ m3 real_integrable_on s /\
     n1 real_integrable_on s /\ n2 real_integrable_on s /\ n3 real_integrable_on s
     ==> real_integral s (\x. g x + (c1 * k1 x + c2 * k2 x) -
                              A * (d1 * m1 x + d2 * m2 x + d3 * m3 x) -
                              B * (e1 * n1 x + e2 * n2 x + e3 * n3 x)) =
         real_integral s g + (c1 * real_integral s k1 + c2 * real_integral s k2) -
         A * (d1 * real_integral s m1 + d2 * real_integral s m2 + d3 * real_integral s m3) -
         B * (e1 * real_integral s n1 + e2 * real_integral s n2 + e3 * real_integral s n3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  REPEAT((MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD ORELSE MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB ORELSE
          MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL) THEN TRY CONJ_TAC) THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]);;

let NS_BP_INT_SHAPEC = prove
 (`!s (g:real->real) m1 m2 m3 n1 n2 n3 A d1 d2 d3 B e1 e2 e3.
     g real_integrable_on s /\
     m1 real_integrable_on s /\ m2 real_integrable_on s /\ m3 real_integrable_on s /\
     n1 real_integrable_on s /\ n2 real_integrable_on s /\ n3 real_integrable_on s
     ==> real_integral s (\x. g x + A * (d1 * m1 x + d2 * m2 x + d3 * m3 x) +
                              B * (e1 * n1 x + e2 * n2 x + e3 * n3 x)) =
         real_integral s g +
         A * (d1 * real_integral s m1 + d2 * real_integral s m2 + d3 * real_integral s m3) +
         B * (e1 * real_integral s n1 + e2 * real_integral s n2 + e3 * real_integral s n3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  REPEAT((MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD ORELSE MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB ORELSE
          MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL) THEN TRY CONJ_TAC) THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]);;

let NS_BP_REP_MOMENTS = prove
 (`!lam cp A1 B1 Y0 Y1 (F1:real^2->real^1) (U1:real^2->real^1) a1 a2 y1 y2 y3 X eta.
     &0 < A1 /\ A1 < Y0 /\ Y0 < Y1 /\ Y1 < B1 /\ abs eta <= &1 /\ &0 <= X /\
     ns_bp_rpatch lam cp A1 B1 F1 U1 /\
     (\x. ns_pv U1 x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_profH F1 x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_pv U1 x eta * ns_profH F1 x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_pv U1 x eta pow 2 - ns_profE F1 x eta pow 2 / &2) real_integrable_on
       real_interval [&0,X] /\
     (\x. ns_pv F1 x eta pow 2) real_integrable_on real_interval [&0,X]
     ==> ns_momM (ns_bp_repU Y0 Y1 a1 a2 U1) X eta =
           ns_momM U1 X eta +
           a1 eta * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1) (&0) 1 1) +
           a2 eta * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1) (&0) 2 1) /\
         ns_momI (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta =
           ns_momI F1 X eta + inv(&1 + eta pow 2) *
             (y1 eta * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 3 1) +
              y2 eta * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 4 1) +
              y3 eta * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 5 1)) /\
         ns_momJ (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1) X eta =
           ns_momJ F1 U1 X eta + inv(&1 + eta pow 2) *
             (a1 eta * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 1 1) +
              a2 eta * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 2 1)) /\
         ns_momS (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1) X eta =
           ns_momS F1 U1 X eta +
           (a1 eta pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1) (&0) 1 2) +
            a2 eta pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1) (&0) 2 2)) -
           inv(&1 + eta pow 2) pow 2 *
             (y1 eta * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 cp (--(&1 / &2 + lam)) 3 1) +
              y2 eta * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 cp (--(&1 / &2 + lam)) 4 1) +
              y3 eta * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 cp (--(&1 / &2 + lam)) 5 1)) -
           inv(&1 + eta pow 2) pow 2 *
             (y1 eta pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 3 2) +
              y2 eta pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 4 2) +
              y3 eta pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 5 2)) /\
         ns_momCp (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta =
           ns_momCp F1 X eta +
           inv(&1 + eta pow 2) pow 2 *
             (y1 eta * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 cp (--(&3 / &2 + lam)) 3 1) +
              y2 eta * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 cp (--(&3 / &2 + lam)) 4 1) +
              y3 eta * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 cp (--(&3 / &2 + lam)) 5 1)) +
           inv(&1 + eta pow 2) pow 2 *
             (y1 eta pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 3 2) +
              y2 eta pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 4 2) +
              y3 eta pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 5 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Y0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!c p k m. 1 <= k /\ k <= 5 /\ 1 <= m
                ==> (ns_bp_ker Y0 Y1 c p k m) real_integrable_on real_interval[&0,X]`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NS_BP_KER_INTEGRABLE]; ALL_TAC] THEN
  MP_TAC(GEN `x:real` (SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `Y0:real`; `Y1:real`;
                `F1:real^2->real^1`; `U1:real^2->real^1`; `a1:real->real`; `a2:real->real`;
                `y1:real->real`; `y2:real->real`; `y3:real->real`; `x:real`; `eta:real`]
                NS_BP_REP_INTEG)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_BP_INT_SHAPE2; MATCH_MP_TAC NS_BP_INT_SHAPE3A; MATCH_MP_TAC NS_BP_INT_SHAPE2A;
    MATCH_MP_TAC NS_BP_INT_SHAPES; MATCH_MP_TAC NS_BP_INT_SHAPEC] THEN
  ASM_SIMP_TAC[ARITH]);;

(* Smoothness, agreement and positivity of the repaired pair. *)
let NS_BP_SL_COEF = prove
 (`!O (a:real->real) S.
     open O /\ open S /\ smooth_map_on O (\t. lift(a(drop t))) /\
     (!w:real^2. w IN S ==> lift(w$2) IN O)
     ==> smooth_map_on S (\w:real^2. lift(a(w$2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^2. lift((a:real->real)(w$2))) =
                (\t. lift(a(drop t))) o (\w:real^2. lift(w$2))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `O:real^1->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; SUBSET; FORALL_IN_IMAGE]);;

let NS_BP_SL_KER2 = prove
 (`!S Y0 Y1 c p k m. open S /\ &0 < ns_bp_rlo Y0 Y1 k /\ 1 <= m
     ==> smooth_map_on S (\w:real^2. lift(ns_bp_ker Y0 Y1 c p k m (w$1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^2. lift(ns_bp_ker Y0 Y1 c p k m (w$1))) =
                (\x. lift(ns_bp_ker Y0 Y1 c p k m (drop x))) o (\w:real^2. lift(w$1))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; SUBSET_UNIV; OPEN_UNIV; NS_BP_KER_SMOOTH]);;

let NS_BP_SL_INV = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> ~(f x = &0))
     ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_BP_REP_SMOOTH = prove
 (`!Y0 Y1 W O (F1:real^2->real^1) (U1:real^2->real^1) a1 a2 y1 y2 y3.
     &0 < Y0 /\ Y0 < Y1 /\ open W /\ smooth_map_on W F1 /\ smooth_map_on W U1 /\ open O /\
     smooth_map_on O (\t. lift(a1(drop t))) /\ smooth_map_on O (\t. lift(a2(drop t))) /\
     smooth_map_on O (\t. lift(y1(drop t))) /\ smooth_map_on O (\t. lift(y2(drop t))) /\
     smooth_map_on O (\t. lift(y3(drop t)))
     ==> smooth_map_on (W INTER {w:real^2 | lift(w$2) IN O}) (ns_bp_repF Y0 Y1 y1 y2 y3 F1) /\
         smooth_map_on (W INTER {w:real^2 | lift(w$2) IN O}) (ns_bp_repU Y0 Y1 a1 a2 U1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = W INTER {w:real^2 | lift(w$2) IN O}` THEN
  SUBGOAL_THEN `open (S:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_LIFT_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN S ==> lift(w$2) IN O` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN SIMP_TAC[IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (F1:real^2->real^1) /\ smooth_map_on S (U1:real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bp_rlo Y0 Y1 1 /\ &0 < ns_bp_rlo Y0 Y1 2 /\ &0 < ns_bp_rlo Y0 Y1 3 /\
                &0 < ns_bp_rlo Y0 Y1 4 /\ &0 < ns_bp_rlo Y0 Y1 5` STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun k -> MP_TAC(SPECL [`Y0:real`; `Y1:real`; k] NS_BP_RLAYOUT))
              [`1`; `2`; `3`; `4`; `5`] THEN
    ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:real->real. smooth_map_on O (\t. lift(a(drop t)))
                ==> smooth_map_on S (\w:real^2. lift(a(w$2)))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BP_SL_COEF THEN EXISTS_TAC `O:real^1->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_bp_repF; ns_bp_repU; ns_bp_rb] THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
  REPEAT((MATCH_MP_TAC NS_BP_SL_ADD ORELSE MATCH_MP_TAC NS_BP_SL_MUL ORELSE
          MATCH_MP_TAC NS_BP_SL_BUMP) THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_BP_SL_KER2; NS_BP_SL_COORD; ARITH] THEN
  MATCH_MP_TAC NS_BP_SL_INV THEN ASM_SIMP_TAC[NS_BP_SL_CONST; NS_BP_SL_ADD; NS_BP_SL_POW; NS_BP_SL_COORD] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> ~(&1 + y = &0)`) THEN REWRITE_TAC[REAL_LE_POW_2]);;

let NS_BP_RPOW_NEGR_ANTI = prove
 (`!x y a. &0 < x /\ x <= y /\ &0 <= a ==> y rpow (--a) <= x rpow (--a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_LE2 THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* The repaired pair agrees with the given one off (Y0, Y1). *)
let NS_BP_REP_AGREE = prove
 (`!Y0 Y1 (F1:real^2->real^1) (U1:real^2->real^1) a1 a2 y1 y2 y3 w.
     &0 < Y0 /\ Y0 < Y1 /\ (w$1 <= Y0 \/ Y1 <= w$1)
     ==> ns_bp_repF Y0 Y1 y1 y2 y3 F1 w = F1 w /\ ns_bp_repU Y0 Y1 a1 a2 U1 w = U1 w`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `!k m c p. 1 <= k /\ k <= 5 /\ 1 <= m ==> ns_bp_ker Y0 Y1 c p k m ((w:real^2)$1) = &0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_BP_RLAYOUT) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC NS_BP_KER_ZERO THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 5 ==> ns_bp_rb Y0 Y1 k ((w:real^2)$1) = &0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_BP_RLAYOUT) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC NS_BP_RB_ZERO THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_bp_repF; ns_bp_repU; ARITH; REAL_MUL_RZERO; REAL_ADD_RID; LIFT_NUM;
               VECTOR_ADD_RID]);;

(* Pointwise values of the repaired pair (no hypothesis on the given pair). *)
let NS_BP_REP_EVAL = prove
 (`!Y0 Y1 (F1:real^2->real^1) (U1:real^2->real^1) a1 a2 y1 y2 y3 x eta.
     &0 < Y0 /\ Y0 < Y1
     ==> ns_pv (ns_bp_repU Y0 Y1 a1 a2 U1) x eta =
           ns_pv U1 x eta + a1 eta * ns_bp_rb Y0 Y1 1 x + a2 eta * ns_bp_rb Y0 Y1 2 x /\
         ns_pv (ns_bp_repF Y0 Y1 y1 y2 y3 F1) x eta =
           ns_pv F1 x eta + inv(&1 + eta pow 2) *
             (y1 eta * ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 3 1 x +
              y2 eta * ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 4 1 x +
              y3 eta * ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 5 1 x) /\
         ns_profE (ns_bp_repF Y0 Y1 y1 y2 y3 F1) x eta =
           ns_profE F1 x eta + inv(&1 + eta pow 2) *
             (y1 eta * ns_bp_rb Y0 Y1 3 x + y2 eta * ns_bp_rb Y0 Y1 4 x +
              y3 eta * ns_bp_rb Y0 Y1 5 x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pv; ns_profE; ns_bp_repU; ns_bp_repF; VECTOR_2; DROP_ADD; LIFT_DROP] THEN
  SUBGOAL_THEN `!k. 3 <= k /\ k <= 5
                ==> sqrt(&2 * x) * ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) k 1 x =
                    ns_bp_rb Y0 Y1 k x` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_BP_RLAYOUT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`Y0:real`; `Y1:real`; `inv(sqrt(&2))`; `--(&1 / &2)`; `k:num`; `1`; `x:real`]
                 NS_BP_KER_SQRT) THEN
    ANTS_TAC THENL [REWRITE_TAC[LE_REFL] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[NS_BP_RB_KER] THEN AP_THM_TAC THEN
    SUBGOAL_THEN `sqrt(&2) * inv(sqrt(&2)) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_MUL_RINV THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `--(&1 / &2) + &1 / &2 = &0`]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun k -> MP_TAC(SPEC k th)) [`3`; `4`; `5`]) THEN
  REWRITE_TAC[ARITH] THEN CONV_TAC REAL_RING);;

(* Positivity of the repaired F when the E-coefficients are small. *)
let NS_BP_REP_POS = prove
 (`!lam cp A1 B1 Y0 Y1 (F1:real^2->real^1) (U1:real^2->real^1) y1 y2 y3.
     &0 < lam /\ &0 < cp /\ &0 < A1 /\ A1 < Y0 /\ Y0 < Y1 /\ Y1 < B1 /\
     ns_bp_rpatch lam cp A1 B1 F1 U1 /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv F1 X eta) /\
     (!eta. abs eta <= &1 ==> abs(y1 eta) < cp * Y1 rpow (--(&1 / &2 + lam)) /\
                              abs(y2 eta) < cp * Y1 rpow (--(&1 / &2 + lam)) /\
                              abs(y3 eta) < cp * Y1 rpow (--(&1 / &2 + lam)))
     ==> !X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Y0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!y k. Y0 < X /\ X < Y1 /\ abs y < cp * Y1 rpow (--(&1 / &2 + lam)) /\
                      ns_profE (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta =
                      ns_profE F1 X eta + inv(&1 + eta pow 2) * (y * ns_bp_rb Y0 Y1 k X)
                ==> &0 < ns_pv (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < X /\ A1 < X /\ X < B1` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ns_bp_rpatch lam cp A1 B1 (F1:real^2->real^1) (U1:real^2->real^1)` THEN
    REWRITE_TAC[ns_bp_rpatch] THEN DISCH_THEN(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < ns_profE (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < inv(&1 + eta pow 2)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV THEN MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL [`X:real`; `Y1:real`; `&1 / &2 + lam`] NS_BP_RPOW_NEGR_ANTI) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
      MP_TAC(SPECL [`ns_bp_rlo Y0 Y1 k`; `ns_bp_rhi Y0 Y1 k`; `X:real`] NS_BP_BUMP_PROPS) THEN
      REWRITE_TAC[GSYM ns_bp_rb] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < i * (cp * a - abs y) /\ abs(i * (y * r)) <= i * abs y
                               ==> &0 < cp * i * a + i * (y * r)`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(REAL_ARITH `abs y < cp * Y1 rpow (--(&1 / &2 + lam)) /\
                                 cp * Y1 rpow (--(&1 / &2 + lam)) <= cp * a
                                 ==> &0 < cp * a - abs y`) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_ABS_MUL] THEN
        SUBGOAL_THEN `abs(inv(&1 + eta pow 2)) = inv(&1 + eta pow 2)` SUBST1_TAC THENL
         [ASM_REWRITE_TAC[REAL_ABS_REFL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[ns_profE] THEN
    SUBGOAL_THEN `&0 < sqrt(&2 * X)` MP_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MESON_TAC[REAL_LT_MUL_EQ; REAL_LT_IMP_LE; REAL_MUL_POS_LT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `F1:real^2->real^1`; `U1:real^2->real^1`;
                `y1:real->real`; `y1:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                `X:real`; `eta:real`] NS_BP_REP_EVAL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_bp_rb Y0 Y1 3 X = &0 /\ ns_bp_rb Y0 Y1 4 X = &0 /\ ns_bp_rb Y0 Y1 5 X = &0
                ==> &0 < ns_pv (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta` ASSUME_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[ns_bp_ker; REAL_POW_1; REAL_MUL_RZERO; REAL_ADD_RID] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (aconv `&0 < ns_pv (F1:real^2->real^1) X eta`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `X:real`] NS_BP_RB_CASES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (aconv `ns_bp_rb Y0 Y1 k X`)) (concl th))) THEN
    MAP_EVERY EXISTS_TAC [`y1 (eta:real):real`; `3`] THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (aconv `ns_bp_rb Y0 Y1 k X`)) (concl th))) THEN
    MAP_EVERY EXISTS_TAC [`y2 (eta:real):real`; `4`] THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_ADD_LID] THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (aconv `ns_bp_rb Y0 Y1 k X`)) (concl th))) THEN
    MAP_EVERY EXISTS_TAC [`y3 (eta:real):real`; `5`] THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_ADD_LID] THEN ASM_SIMP_TAC[]]);;

(* Cumulative integrals of two pairs that agree on [Y, X] differ there by a  *)
(* constant.                                                                 *)
let NS_BP_MOM_SHIFT = prove
 (`!(F1:real^2->real^1) (U1:real^2->real^1) (F2:real^2->real^1) (U2:real^2->real^1) Y X eta.
     &0 <= Y /\ Y <= X /\
     (!x. Y <= x /\ x <= X ==> ns_pv F1 x eta = ns_pv F2 x eta /\ ns_pv U1 x eta = ns_pv U2 x eta) /\
     (\x. ns_pv U1 x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_profH F1 x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_pv U1 x eta * ns_profH F1 x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_pv U1 x eta pow 2 - ns_profE F1 x eta pow 2 / &2) real_integrable_on
       real_interval [&0,X] /\
     (\x. ns_pv F1 x eta pow 2) real_integrable_on real_interval [&0,X] /\
     (\x. ns_pv U2 x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_profH F2 x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_pv U2 x eta * ns_profH F2 x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_pv U2 x eta pow 2 - ns_profE F2 x eta pow 2 / &2) real_integrable_on
       real_interval [&0,X] /\
     (\x. ns_pv F2 x eta pow 2) real_integrable_on real_interval [&0,X]
     ==> ns_momM U1 X eta - ns_momM U1 Y eta = ns_momM U2 X eta - ns_momM U2 Y eta /\
         ns_momI F1 X eta - ns_momI F1 Y eta = ns_momI F2 X eta - ns_momI F2 Y eta /\
         ns_momJ F1 U1 X eta - ns_momJ F1 U1 Y eta = ns_momJ F2 U2 X eta - ns_momJ F2 U2 Y eta /\
         ns_momS F1 U1 X eta - ns_momS F1 U1 Y eta = ns_momS F2 U2 X eta - ns_momS F2 U2 Y eta /\
         ns_momCp F1 X eta - ns_momCp F1 Y eta = ns_momCp F2 X eta - ns_momCp F2 Y eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f g. f real_integrable_on real_interval[&0,X] /\ g real_integrable_on real_interval[&0,X] /\
          (!x. Y <= x /\ x <= X ==> f x = g x)
          ==> real_integral (real_interval[&0,X]) f - real_integral (real_interval[&0,Y]) f =
              real_integral (real_interval[&0,X]) g - real_integral (real_interval[&0,Y]) g`
  (fun th -> REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
             REPEAT CONJ_TAC THEN MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
             REPEAT STRIP_TAC THEN
             FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th ->
               is_forall(concl th) && can (find_term (aconv `Y <= x`)) (concl th))) THEN
             ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
             ASM_REWRITE_TAC[ns_profH; ns_profE]) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `&0`; `X:real`; `Y:real`] REAL_INTEGRAL_COMBINE) THEN
  MP_TAC(ISPECL [`g:real->real`; `&0`; `X:real`; `Y:real`] REAL_INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `real_integral (real_interval[Y,X]) (f:real->real) =
                real_integral (real_interval[Y,X]) g` MP_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_SIMP_TAC[];
    ASM_REAL_ARITH_TAC]);;

(* Beyond the patch, the kernel integrals over [0, X] are the full ones. *)
let NS_BP_KER_FULL = prove
 (`!Y0 Y1 c p k m X. &0 < Y0 /\ Y0 < Y1 /\ 1 <= k /\ k <= 5 /\ 1 <= m /\ Y1 <= X
     ==> real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 c p k m) =
         real_integral (real_interval[ns_bp_rlo Y0 Y1 k,ns_bp_rhi Y0 Y1 k]) (ns_bp_ker Y0 Y1 c p k m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_BP_RLAYOUT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `c:real`; `p:real`; `k:num`; `m:num`] NS_BP_KER_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REAL_ARITH_TAC);;

(* The repaired pair has the cumulative integrals of the reference pair     *)
(* beyond Y1 once the five moment equations hold at Y1.                     *)
let NS_BP_REP_TAIL = prove
 (`!lam cp A1 B1 Y0 Y1 (Fo:real^2->real^1) (Uo:real^2->real^1) (F1:real^2->real^1)
    (U1:real^2->real^1) a1 a2 y1 y2 y3 X eta.
     &0 < A1 /\ A1 < Y0 /\ Y0 < Y1 /\ Y1 < B1 /\ abs eta <= &1 /\ Y1 <= X /\
     ns_bp_rpatch lam cp A1 B1 F1 U1 /\
     (!w:real^2. A1 < w$1 ==> F1 w = Fo w /\ U1 w = Uo w) /\
     (\x. ns_pv U1 x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_profH F1 x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_pv U1 x eta * ns_profH F1 x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_pv U1 x eta pow 2 - ns_profE F1 x eta pow 2 / &2) real_integrable_on
       real_interval [&0,X] /\
     (\x. ns_pv F1 x eta pow 2) real_integrable_on real_interval [&0,X] /\
     (\x. ns_pv Uo x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_profH Fo x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_pv Uo x eta * ns_profH Fo x eta) real_integrable_on real_interval [&0,X] /\
     (\x. ns_pv Uo x eta pow 2 - ns_profE Fo x eta pow 2 / &2) real_integrable_on
       real_interval [&0,X] /\
     (\x. ns_pv Fo x eta pow 2) real_integrable_on real_interval [&0,X] /\
     a1 eta * real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
                (ns_bp_ker Y0 Y1 (&1) (&0) 1 1) +
     a2 eta * real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
                (ns_bp_ker Y0 Y1 (&1) (&0) 2 1) =
       ns_momM Uo Y1 eta - ns_momM U1 Y1 eta /\
     inv(&1 + eta pow 2) *
       (y1 eta * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
                   (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 3 1) +
        y2 eta * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
                   (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 4 1) +
        y3 eta * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
                   (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 5 1)) =
       ns_momI Fo Y1 eta - ns_momI F1 Y1 eta /\
     inv(&1 + eta pow 2) *
       (a1 eta * real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
                   (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 1 1) +
        a2 eta * real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
                   (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 2 1)) =
       ns_momJ Fo Uo Y1 eta - ns_momJ F1 U1 Y1 eta /\
     (a1 eta pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
                       (ns_bp_ker Y0 Y1 (&1) (&0) 1 2) +
      a2 eta pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
                       (ns_bp_ker Y0 Y1 (&1) (&0) 2 2)) -
     inv(&1 + eta pow 2) pow 2 *
       (y1 eta * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
                   (ns_bp_ker Y0 Y1 cp (--(&1 / &2 + lam)) 3 1) +
        y2 eta * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
                   (ns_bp_ker Y0 Y1 cp (--(&1 / &2 + lam)) 4 1) +
        y3 eta * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
                   (ns_bp_ker Y0 Y1 cp (--(&1 / &2 + lam)) 5 1)) -
     inv(&1 + eta pow 2) pow 2 *
       (y1 eta pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
                         (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 3 2) +
        y2 eta pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
                         (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 4 2) +
        y3 eta pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
                         (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 5 2)) =
       ns_momS Fo Uo Y1 eta - ns_momS F1 U1 Y1 eta /\
     inv(&1 + eta pow 2) pow 2 *
       (y1 eta * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
                   (ns_bp_ker Y0 Y1 cp (--(&3 / &2 + lam)) 3 1) +
        y2 eta * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
                   (ns_bp_ker Y0 Y1 cp (--(&3 / &2 + lam)) 4 1) +
        y3 eta * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
                   (ns_bp_ker Y0 Y1 cp (--(&3 / &2 + lam)) 5 1)) +
     inv(&1 + eta pow 2) pow 2 *
       (y1 eta pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
                         (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 3 2) +
        y2 eta pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
                         (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 4 2) +
        y3 eta pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
                         (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 5 2)) =
       ns_momCp Fo Y1 eta - ns_momCp F1 Y1 eta
     ==> ns_momM (ns_bp_repU Y0 Y1 a1 a2 U1) X eta = ns_momM Uo X eta /\
         ns_momI (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta = ns_momI Fo X eta /\
         ns_momJ (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1) X eta =
           ns_momJ Fo Uo X eta /\
         ns_momS (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1) X eta =
           ns_momS Fo Uo X eta /\
         ns_momCp (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta = ns_momCp Fo X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Y0 /\ &0 <= X /\ &0 <= Y1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `Y0:real`; `Y1:real`;
                `F1:real^2->real^1`; `U1:real^2->real^1`; `a1:real->real`; `a2:real->real`;
                `y1:real->real`; `y2:real->real`; `y3:real->real`; `X:real`; `eta:real`]
               NS_BP_REP_MOMENTS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!c p k m. 1 <= k /\ k <= 5 /\ 1 <= m
                ==> real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 c p k m) =
                    real_integral (real_interval[ns_bp_rlo Y0 Y1 k,ns_bp_rhi Y0 Y1 k])
                                  (ns_bp_ker Y0 Y1 c p k m)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BP_KER_FULL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`F1:real^2->real^1`; `U1:real^2->real^1`; `Fo:real^2->real^1`;
                `Uo:real^2->real^1`; `Y1:real`; `X:real`; `eta:real`] NS_BP_MOM_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[x;eta]:real^2` o check (fun th ->
      can (find_term (aconv `A1 < (w:real^2)$1`)) (concl th))) THEN
    REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* Real derivatives of smooth functions on the line. *)
let NS_BP_PD1_REAL = prove
 (`!g g' t. (g has_real_derivative g') (atreal t)
            ==> partial_derivative 1 (\x:real^1. lift(g(drop x))) (lift t) = lift g'`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[HAS_REAL_FRECHET_DERIVATIVE_AT]) THEN
  REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP; DROP_BASIS] THEN
  REAL_ARITH_TAC);;

let NS_BP_SMOOTH1_DERIV = prove
 (`!f. smooth_map_on (:real^1) (\x. lift(f(drop x)))
       ==> ?f'. (!x. (f has_real_derivative f' x) (atreal x)) /\
                smooth_map_on (:real^1) (\x. lift(f'(drop x)))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\x. drop(partial_derivative 1 (\x:real^1. lift(f(drop x))) (lift x))` THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN
    SUBGOAL_THEN `f real_differentiable (atreal x)` MP_TAC THENL
     [REWRITE_TAC[REAL_DIFFERENTIABLE_AT; o_DEF] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[real_differentiable] THEN DISCH_THEN(X_CHOOSE_TAC `d:real`) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP NS_BP_PD1_REAL) THEN ASM_REWRITE_TAC[LIFT_DROP];
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[OPEN_UNIV]]);;

(* A kernel has a bounded derivative on the whole line. *)
let NS_BP_KER_DERIV = prove
 (`!Y0 Y1 c p k m. &0 < ns_bp_rlo Y0 Y1 k /\ ns_bp_rlo Y0 Y1 k < ns_bp_rhi Y0 Y1 k /\ 1 <= m
     ==> ?d K. &0 < K /\
               (!x. (ns_bp_ker Y0 Y1 c p k m has_real_derivative d x) (atreal x)) /\
               (!x. abs(d x) <= K)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `c:real`; `p:real`; `k:num`; `m:num`] NS_BP_KER_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP NS_BP_SMOOTH1_DERIV) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real->real` (STRIP_ASSUME_TAC o REWRITE_RULE[ETA_AX])) THEN
  ABBREV_TAC `lo = ns_bp_rlo Y0 Y1 k` THEN ABBREV_TAC `hi = ns_bp_rhi Y0 Y1 k` THEN
  SUBGOAL_THEN `!x. x < lo \/ hi < x ==> (d:real->real) x = &0` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`ns_bp_ker Y0 Y1 c p k m`; `x:real`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\t:real. &0`] THEN
    EXISTS_TAC `min (abs(x - lo)) (abs(x - hi))` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_BP_KER_ZERO THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^1. lift(d(drop x))`; `interval[lift(lo - &1), lift(hi + &1)]`]
                COMPACT_CONTINUOUS_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_INTERVAL] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`d:real->real`; `B:real`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real` THEN
  ASM_CASES_TAC `lo - &1 <= x /\ x <= hi + &1` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `lift x`) THEN
    ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; NORM_LIFT];
    SUBGOAL_THEN `(d:real->real) x = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

(* The eta-partial of a map smooth near (X, eta), |eta| <= 1, is the        *)
(* derivative of any function agreeing with it on the eta-segment [-1,1].   *)
let NS_BP_PETA_LINE = prove
 (`!V (G:real^2->real^1) X eta h h'.
     open V /\ smooth_map_on V G /\ vector[X;eta] IN V /\ abs eta <= &1 /\
     (!e. abs e <= &1 ==> ns_pv G X e = h e) /\ (h has_real_derivative h') (atreal eta)
     ==> ns_peta G X eta = h'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_REAL_DERIVATIVE_UNIQUE_WITHIN THEN
  MAP_EVERY EXISTS_TAC [`\e. ns_pv (G:real^2->real^1) X e`; `real_interval[--(&1),&1]`;
                        `eta:real`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`real_interval[--(&1),&1]`; `eta:real`] TRIVIAL_LIMIT_WITHIN_REALINTERVAL) THEN
    REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_REAL_INTERVAL; IN_SING] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `&1` th) THEN MP_TAC(SPEC `--(&1)` th)) THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`h:real->real`; `&1`] THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; IN_REAL_INTERVAL; REAL_LT_01] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]);;

(* The difference of two eta-derivatives of moment maps is the eta-partial  *)
(* of the difference map.                                                    *)
let NS_BP_DETA_DIFF = prove
 (`!V (m1:real->real->real) m2 X eta.
     open V /\ vector[X;eta] IN V /\
     smooth_map_on V (ns_bp_mmap m1) /\ smooth_map_on V (ns_bp_mmap m2)
     ==> ns_bp_deta m2 X eta - ns_bp_deta m1 X eta =
         ns_peta (\w. ns_bp_mmap m2 w - ns_bp_mmap m1 w) X eta /\
         smooth_map_on V (\w. ns_bp_mmap m2 w - ns_bp_mmap m1 w) /\
         (!e. ns_pv (\w. ns_bp_mmap m2 w - ns_bp_mmap m1 w) X e = m2 X e - m1 X e)`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ns_bp_deta; ns_peta; GSYM DROP_SUB] THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_SUB THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[ns_pv; ns_bp_mmap; VECTOR_2; DROP_SUB; LIFT_DROP]]);;

(* Real differentiation with extra derivative facts for function atoms: the *)
(* facts are passed as theorems ((\x. f x) has_real_derivative f') (atreal t) *)
(* and appear as hypotheses of the result.                                   *)
let NS_BP_REAL_DIFF_CONV_WITH ths tm =
  let old = !real_differentiation_theorems in
  real_differentiation_theorems := ths @ old;
  try let r = REAL_DIFF_CONV tm in
      (real_differentiation_theorems := old; r)
  with e -> (real_differentiation_theorems := old; raise e);;

(* Derivative of fn at pt, with atom facts ths; returns |- (fn has_real_derivative d) (atreal pt). *)
let NS_BP_RDERIV ths fn pt =
  let tm = mk_comb(mk_comb(mk_comb(`(has_real_derivative)`, fn), `d__:real`), mk_comb(`atreal`, pt)) in
  NS_BP_REAL_DIFF_CONV_WITH ths tm;;



let NS_BP_ABS_PROD = prove
 (`!y c ep K. abs y <= ep /\ abs c <= K ==> abs(y * c) <= ep * K`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_BP_ABS_LIN3 = prove
 (`!y1 y2 y3 c1 c2 c3 ep K.
     abs y1 <= ep /\ abs y2 <= ep /\ abs y3 <= ep /\ abs c1 <= K /\ abs c2 <= K /\ abs c3 <= K
     ==> abs(y1 * c1 + y2 * c2 + y3 * c3) <= &3 * (ep * K)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`y1:real`; `c1:real`; `ep:real`; `K:real`] NS_BP_ABS_PROD) THEN
  MP_TAC(SPECL [`y2:real`; `c2:real`; `ep:real`; `K:real`] NS_BP_ABS_PROD) THEN
  MP_TAC(SPECL [`y3:real`; `c3:real`; `ep:real`; `K:real`] NS_BP_ABS_PROD) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_BP_ABS_LIN2 = prove
 (`!y1 y2 c1 c2 ep K.
     abs y1 <= ep /\ abs y2 <= ep /\ abs c1 <= K /\ abs c2 <= K
     ==> abs(y1 * c1 + y2 * c2) <= &2 * (ep * K)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`y1:real`; `c1:real`; `ep:real`; `K:real`] NS_BP_ABS_PROD) THEN
  MP_TAC(SPECL [`y2:real`; `c2:real`; `ep:real`; `K:real`] NS_BP_ABS_PROD) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_BP_PHI_BOUNDS = prove
 (`!eta. abs eta <= &1
     ==> ~(&1 + eta pow 2 = &0) /\ &0 < inv(&1 + eta pow 2) /\ inv(&1 + eta pow 2) <= &1 /\
         abs(inv(&1 + eta pow 2)) <= &1 /\
         abs(--(&0 + &2 * eta pow (2 - 1) * &1) / (&1 + eta pow 2) pow 2) <= &2 /\
         abs(inv(&1 + eta pow 2) pow 2) <= &1`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &1 + eta pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(&1 + eta pow 2) /\ inv(&1 + eta pow 2) <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ARITH; REAL_POW_1; REAL_ADD_LID; REAL_MUL_RID; real_div; REAL_ABS_MUL;
                REAL_ABS_NEG; REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `abs(&1 + eta pow 2) = &1 + eta pow 2` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * &1) * &1` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `eta:real` REAL_ABS_POS) THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC]);;

(* Local bounds: E, its eta-derivative, U and its eta-derivative. *)
let NS_BP_REP_LOCAL = prove
 (`!Y0 Y1 V (F1:real^2->real^1) (U1:real^2->real^1) a1 a2 y1 y2 y3
    a1' a2' y1' y2' y3' X eta ep.
     &0 < Y0 /\ Y0 < Y1 /\ open V /\ vector[X;eta] IN V /\ V SUBSET {w:real^2 | &0 < w$1} /\
     smooth_map_on V F1 /\ smooth_map_on V U1 /\
     smooth_map_on V (ns_bp_repF Y0 Y1 y1 y2 y3 F1) /\
     smooth_map_on V (ns_bp_repU Y0 Y1 a1 a2 U1) /\ abs eta <= &1 /\
     (a1 has_real_derivative a1') (atreal eta) /\ (a2 has_real_derivative a2') (atreal eta) /\
     (y1 has_real_derivative y1') (atreal eta) /\ (y2 has_real_derivative y2') (atreal eta) /\
     (y3 has_real_derivative y3') (atreal eta) /\
     abs(a1 eta) <= ep /\ abs(a2 eta) <= ep /\ abs(y1 eta) <= ep /\ abs(y2 eta) <= ep /\
     abs(y3 eta) <= ep /\ abs a1' <= ep /\ abs a2' <= ep /\ abs y1' <= ep /\ abs y2' <= ep /\
     abs y3' <= ep
     ==> abs(ns_profE (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta - ns_profE F1 X eta) <= &3 * ep /\
         abs(ns_bp_deta (ns_profE (ns_bp_repF Y0 Y1 y1 y2 y3 F1)) X eta -
             ns_bp_deta (ns_profE F1) X eta) <= &9 * ep /\
         abs(ns_pv (ns_bp_repU Y0 Y1 a1 a2 U1) X eta - ns_pv U1 X eta) <= &2 * ep /\
         abs(ns_peta (ns_bp_repU Y0 Y1 a1 a2 U1) X eta - ns_peta U1 X eta) <= &2 * ep`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `((\x. (a1:real->real) x) has_real_derivative a1') (atreal eta) /\
                ((\x. (a2:real->real) x) has_real_derivative a2') (atreal eta) /\
                ((\x. (y1:real->real) x) has_real_derivative y1') (atreal eta) /\
                ((\x. (y2:real->real) x) has_real_derivative y2') (atreal eta) /\
                ((\x. (y3:real->real) x) has_real_derivative y3') (atreal eta)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  ABBREV_TAC `F2 = ns_bp_repF Y0 Y1 y1 y2 y3 (F1:real^2->real^1)` THEN
  ABBREV_TAC `U2 = ns_bp_repU Y0 Y1 a1 a2 (U1:real^2->real^1)` THEN
  MP_TAC(GEN `e:real` (SPECL [`Y0:real`; `Y1:real`; `F1:real^2->real^1`; `U1:real^2->real^1`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                `y3:real->real`; `X:real`; `e:real`] NS_BP_REP_EVAL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!k. &0 <= ns_bp_rb Y0 Y1 k X /\ abs(ns_bp_rb Y0 Y1 k X) <= &1` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_bp_rb] THEN
    MP_TAC(SPECL [`ns_bp_rlo Y0 Y1 k`; `ns_bp_rhi Y0 Y1 k`; `X:real`] NS_BP_BUMP_PROPS) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `eta:real` NS_BP_PHI_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_ADD_SUB] THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    MP_TAC(SPECL [`(y1:real->real) eta`; `(y2:real->real) eta`; `(y3:real->real) eta`;
                  `ns_bp_rb Y0 Y1 3 X`; `ns_bp_rb Y0 Y1 4 X`; `ns_bp_rb Y0 Y1 5 X`;
                  `ep:real`; `&1`] NS_BP_ABS_LIN3) THEN
    ASM_REWRITE_TAC[REAL_MUL_RID];
    MP_TAC(ISPECL [`V:real^2->bool`; `ns_profE (F1:real^2->real^1)`; `ns_profE (F2:real^2->real^1)`;
                   `X:real`; `eta:real`] NS_BP_DETA_DIFF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NS_BP_EMAP_SMOOTH THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `h = \e. inv(&1 + e pow 2) *
                        ((y1:real->real) e * ns_bp_rb Y0 Y1 3 X + (y2:real->real) e * ns_bp_rb Y0 Y1 4 X +
                         (y3:real->real) e * ns_bp_rb Y0 Y1 5 X)` THEN
    MP_TAC((NS_BP_RDERIV
            [ASSUME `((\x. (y1:real->real) x) has_real_derivative y1') (atreal eta)`;
             ASSUME `((\x. (y2:real->real) x) has_real_derivative y2') (atreal eta)`;
             ASSUME `((\x. (y3:real->real) x) has_real_derivative y3') (atreal eta)`]
            `\e. inv(&1 + e pow 2) * ((y1:real->real) e * ns_bp_rb Y0 Y1 3 X +
                 (y2:real->real) e * ns_bp_rb Y0 Y1 4 X + (y3:real->real) e * ns_bp_rb Y0 Y1 5 X)`
            `eta:real`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!h'. (h has_real_derivative h') (atreal eta)
                  ==> ns_peta (\w. ns_bp_mmap (ns_profE (F2:real^2->real^1)) w -
                                   ns_bp_mmap (ns_profE (F1:real^2->real^1)) w) X eta = h'`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BP_PETA_LINE THEN
      MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `h:real->real`] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN BETA_TAC THEN
      ASM_REWRITE_TAC[REAL_ADD_SUB];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    MATCH_MP_TAC(REAL_ARITH `abs a <= &1 * (&3 * ep) /\ abs b <= &2 * (&3 * ep)
                             ==> abs(a + b) <= &9 * ep`) THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_BP_ABS_PROD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &3 * (ep * &1) ==> x <= &3 * ep`) THEN
    MATCH_MP_TAC NS_BP_ABS_LIN3 THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `(u + a * r1 + b * r2) - u = a * r1 + b * r2`] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &2 * (ep * &1) ==> x <= &2 * ep`) THEN
    MATCH_MP_TAC NS_BP_ABS_LIN2 THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `ns_peta (U2:real^2->real^1) X eta - ns_peta (U1:real^2->real^1) X eta =
                  ns_peta (\w. U2 w - U1 w) X eta` SUBST1_TAC THENL
     [REWRITE_TAC[ns_peta; GSYM DROP_SUB] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC PARTIAL_DERIVATIVE_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(NS_BP_RDERIV
            [ASSUME `((\x. (a1:real->real) x) has_real_derivative a1') (atreal eta)`;
             ASSUME `((\x. (a2:real->real) x) has_real_derivative a2') (atreal eta)`]
            `\e. (a1:real->real) e * ns_bp_rb Y0 Y1 1 X + (a2:real->real) e * ns_bp_rb Y0 Y1 2 X`
            `eta:real`) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `!h'. ((\e. (a1:real->real) e * ns_bp_rb Y0 Y1 1 X + (a2:real->real) e * ns_bp_rb Y0 Y1 2 X)
                        has_real_derivative h') (atreal eta)
                  ==> ns_peta (\w. (U2:real^2->real^1) w - (U1:real^2->real^1) w) X eta = h'`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BP_PETA_LINE THEN
      MAP_EVERY EXISTS_TAC [`V:real^2->bool`;
        `\e. (a1:real->real) e * ns_bp_rb Y0 Y1 1 X + (a2:real->real) e * ns_bp_rb Y0 Y1 2 X`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN BETA_TAC THEN
      REWRITE_TAC[ns_pv; DROP_SUB] THEN REWRITE_TAC[GSYM ns_pv] THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &2 * (ep * &1) ==> x <= &2 * ep`) THEN
    MATCH_MP_TAC NS_BP_ABS_LIN2 THEN ASM_REWRITE_TAC[]]);;

(* Explicit bounds for the kernels and their integrals over [0, X]. *)
let NS_BP_RPOW_BETWEEN = prove
 (`!x p Y0 Y1. &0 < Y0 /\ Y0 <= x /\ x <= Y1 ==> x rpow p <= Y0 rpow p + Y1 rpow p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 < Y1` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Y0:real`; `p:real`] RPOW_POS_LT) THEN
  MP_TAC(SPECL [`Y1:real`; `p:real`] RPOW_POS_LT) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `&0 <= p \/ &0 <= --p`) THENL
   [MATCH_MP_TAC(REAL_ARITH `a <= c /\ &0 < b ==> a <= b + c`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `a <= b /\ &0 < c ==> a <= b + c`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Y0:real`; `x:real`; `--p`] NS_BP_RPOW_NEGR_ANTI) THEN
    ASM_REWRITE_TAC[REAL_NEG_NEG]]);;

let NS_BP_KER_ABS = prove
 (`!Y0 Y1 c p k m x. &0 < Y0 /\ Y0 < Y1 /\ 1 <= k /\ k <= 5 /\ 1 <= m
     ==> abs(ns_bp_ker Y0 Y1 c p k m x) <= abs c * (Y0 rpow p + Y1 rpow p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_BP_RLAYOUT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= abs c * (Y0 rpow p + Y1 rpow p)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_bp_rlo Y0 Y1 k < x /\ x < ns_bp_rhi Y0 Y1 k` THENL
   [REWRITE_TAC[ns_bp_ker; REAL_ABS_MUL; REAL_ABS_POW] THEN
    MP_TAC(SPECL [`ns_bp_rlo Y0 Y1 k`; `ns_bp_rhi Y0 Y1 k`; `x:real`] NS_BP_BUMP_PROPS) THEN
    REWRITE_TAC[GSYM ns_bp_rb] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ABS_RPOW; REAL_LT_IMP_LE] THEN
      SUBGOAL_THEN `abs x = x` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_BP_RPOW_BETWEEN THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC];
    MP_TAC(SPECL [`Y0:real`; `Y1:real`; `c:real`; `p:real`; `k:num`; `m:num`; `x:real`]
                 NS_BP_KER_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[REAL_ABS_0]]);;

let NS_BP_KER_INT_ABS = prove
 (`!Y0 Y1 c p k m X. &0 < Y0 /\ Y0 < Y1 /\ 1 <= k /\ k <= 5 /\ 1 <= m /\ &0 <= X
     ==> abs(real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 c p k m)) <=
         abs c * (Y0 rpow p + Y1 rpow p) * Y1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_BP_RLAYOUT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `B = abs c * (Y0 rpow p + Y1 rpow p)` THEN
  SUBGOAL_THEN `!x. abs(ns_bp_ker Y0 Y1 c p k m x) <= B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN GEN_TAC THEN MATCH_MP_TAC NS_BP_KER_ABS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!a b. (ns_bp_ker Y0 Y1 c p k m) real_integrable_on real_interval[a,b]`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NS_BP_KER_INTEGRABLE]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  SUBGOAL_THEN `abs c * (Y0 rpow p + Y1 rpow p) * Y1 = B * Y1` SUBST1_TAC THENL
   [EXPAND_TAC "B" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `X <= ns_bp_rhi Y0 Y1 k` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B * (X - &0)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN EXISTS_TAC `ns_bp_ker Y0 Y1 c p k m` THEN
      ASM_SIMP_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    MP_TAC(ISPECL [`ns_bp_ker Y0 Y1 c p k m`; `&0`; `X:real`; `ns_bp_rhi Y0 Y1 k`]
                  REAL_INTEGRAL_COMBINE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `real_integral (real_interval[ns_bp_rhi Y0 Y1 k,X]) (ns_bp_ker Y0 Y1 c p k m) = &0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `real_integral (real_interval[ns_bp_rhi Y0 Y1 k,X]) (\x:real. &0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BP_KER_ZERO THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_INTEGRAL_0]];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_RID] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B * (ns_bp_rhi Y0 Y1 k - &0)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN EXISTS_TAC `ns_bp_ker Y0 Y1 c p k m` THEN
      ASM_SIMP_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]]);;

(* A bound |t| <= B(t) by structural recursion over +, -, *, -- and abs of  *)
(* numerals, from a list of atom bounds |- abs a <= b.                       *)
let NS_BP_ABS_ADD_LE = prove
 (`!u v a b. abs u <= a /\ abs v <= b ==> abs(u + v) <= a + b`, REAL_ARITH_TAC);;
let NS_BP_ABS_SUB_LE = prove
 (`!u v a b. abs u <= a /\ abs v <= b ==> abs(u - v) <= a + b`, REAL_ARITH_TAC);;
let NS_BP_ABS_NEG_LE = prove
 (`!u a. abs u <= a ==> abs(--u) <= a`, REAL_ARITH_TAC);;
let NS_BP_ABS_MUL_LE = prove
 (`!u v a b. abs u <= a /\ abs v <= b ==> abs(u * v) <= a * b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_ABS_POS]);;

let rec NS_BP_ABS_BOUND bnds tm =
  try find (fun th -> aconv (rand(lhand(concl th))) tm) bnds
  with Failure _ ->
  if is_ratconst tm then SPEC (mk_comb(`abs:real->real`, tm)) REAL_LE_REFL else
  if is_comb tm && is_comb(rator tm) then
    let op = rator(rator tm) and u = rand(rator tm) and v = rand tm in
    if op = `(+):real->real->real` then
      MATCH_MP NS_BP_ABS_ADD_LE (CONJ (NS_BP_ABS_BOUND bnds u) (NS_BP_ABS_BOUND bnds v))
    else if op = `(-):real->real->real` then
      MATCH_MP NS_BP_ABS_SUB_LE (CONJ (NS_BP_ABS_BOUND bnds u) (NS_BP_ABS_BOUND bnds v))
    else if op = `(*):real->real->real` then
      MATCH_MP NS_BP_ABS_MUL_LE (CONJ (NS_BP_ABS_BOUND bnds u) (NS_BP_ABS_BOUND bnds v))
    else failwith ("NS_BP_ABS_BOUND: " ^ string_of_term tm)
  else if is_comb tm && rator tm = `(--):real->real` then
    MATCH_MP NS_BP_ABS_NEG_LE (NS_BP_ABS_BOUND bnds (rand tm))
  else failwith ("NS_BP_ABS_BOUND: " ^ string_of_term tm);;

(* For a goal abs t <= c, reduce it to B(t) <= c using the abs-bound        *)
(* assumptions.                                                              *)
let NS_BP_ABS_BOUND_TAC : tactic = fun (asl,w as gl) ->
  let isb th = try let c = concl th in
                   let l = lhand c in
                   is_binary "real_le" c && is_comb l && rator l = `abs:real->real`
               with Failure _ -> false in
  let bnds = filter isb (map snd asl) in
  let t = rand(lhand w) in
  let th = NS_BP_ABS_BOUND bnds t in
  (MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (rand(concl th)) THEN
   CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) gl;;

let NS_BP_RK_BOUND = prove
 (`!cp lam Y0 Y1 c p k m X.
     &0 < Y0 /\ Y0 < Y1 /\ 1 <= k /\ k <= 5 /\ 1 <= m /\ &0 <= X /\
     ((c = &1 /\ p = &0) \/ (c = sqrt(&2) /\ p = &1 / &2) \/ (c = sqrt(&2) * cp /\ p = --lam) \/
      (c = cp /\ p = --(&1 / &2 + lam)) \/ (c = &1 / &2 /\ p = &0) \/
      (c = cp /\ p = --(&3 / &2 + lam)) \/ (c = &1 / &2 /\ p = --(&1)))
     ==> abs(real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 c p k m)) <= ns_bp_rK cp lam Y0 Y1`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs c * (Y0 rpow p + Y1 rpow p) * Y1` THEN
  CONJ_TAC THENL [MATCH_MP_TAC NS_BP_KER_INT_ABS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!c' p'. &0 <= abs c' * (Y0 rpow p' + Y1 rpow p') * Y1` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_bp_rK] THEN
  MAP_EVERY (fun (c,p) -> MP_TAC(SPECL [c; p] (ASSUME `!c' p'. &0 <= abs c' * (Y0 rpow p' + Y1 rpow p') * Y1`)))
   [`&1`,`&0`; `sqrt(&2)`,`&1 / &2`; `sqrt(&2) * cp`,`--lam`; `cp:real`,`--(&1 / &2 + lam)`;
    `&1 / &2`,`&0`; `cp:real`,`--(&3 / &2 + lam)`; `&1 / &2`,`--(&1)`] THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN (CONJUNCTS_THEN SUBST1_TAC)) THEN REAL_ARITH_TAC);;

let NS_BP_DETA_EXPLICIT = prove
 (`!V (m1:real->real->real) m2 X eta h.
     open V /\ vector[X;eta] IN V /\
     smooth_map_on V (ns_bp_mmap m1) /\ smooth_map_on V (ns_bp_mmap m2) /\ abs eta <= &1 /\
     (!e. abs e <= &1 ==> m2 X e - m1 X e = h e)
     ==> !h'. (h has_real_derivative h') (atreal eta)
              ==> ns_bp_deta m2 X eta - ns_bp_deta m1 X eta = h'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `m1:real->real->real`; `m2:real->real->real`;
                 `X:real`; `eta:real`] NS_BP_DETA_DIFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_BP_PETA_LINE THEN
  MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `h:real->real`] THEN ASM_SIMP_TAC[]);;

let NS_BP_REP_MOMB = prove
 (`!lam cp A1 B1 Y0 Y1 V (F1:real^2->real^1) (U1:real^2->real^1) a1 a2 y1 y2 y3
    a1' a2' y1' y2' y3' X eta ep.
     &0 < A1 /\ A1 < Y0 /\ Y0 < Y1 /\ Y1 < B1 /\ abs eta <= &1 /\ &0 <= X /\
     ns_bp_rpatch lam cp A1 B1 F1 U1 /\ open V /\ vector[X;eta] IN V /\
     ns_bp_msmooth V F1 U1 /\
     ns_bp_msmooth V (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1) /\
     (!e. abs e <= &1
          ==> (\x. ns_pv U1 x e) real_integrable_on real_interval [&0,X] /\
              (\x. ns_profH F1 x e) real_integrable_on real_interval [&0,X] /\
              (\x. ns_pv U1 x e * ns_profH F1 x e) real_integrable_on real_interval [&0,X] /\
              (\x. ns_pv U1 x e pow 2 - ns_profE F1 x e pow 2 / &2) real_integrable_on
                real_interval [&0,X] /\
              (\x. ns_pv F1 x e pow 2) real_integrable_on real_interval [&0,X]) /\
     (a1 has_real_derivative a1') (atreal eta) /\ (a2 has_real_derivative a2') (atreal eta) /\
     (y1 has_real_derivative y1') (atreal eta) /\ (y2 has_real_derivative y2') (atreal eta) /\
     (y3 has_real_derivative y3') (atreal eta) /\
     abs(a1 eta) <= ep /\ abs(a2 eta) <= ep /\ abs(y1 eta) <= ep /\ abs(y2 eta) <= ep /\
     abs(y3 eta) <= ep /\ abs a1' <= ep /\ abs a2' <= ep /\ abs y1' <= ep /\ abs y2' <= ep /\
     abs y3' <= ep /\ &0 <= ep /\ ep <= &1
     ==> abs(ns_momM (ns_bp_repU Y0 Y1 a1 a2 U1) X eta - ns_momM U1 X eta) <= &50 * ns_bp_rK cp lam Y0 Y1 * ep /\
         abs(ns_momI (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta - ns_momI F1 X eta) <= &50 * ns_bp_rK cp lam Y0 Y1 * ep /\
         abs(ns_momJ (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1) X eta - ns_momJ F1 U1 X eta) <= &50 * ns_bp_rK cp lam Y0 Y1 * ep /\
         abs(ns_momS (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1) X eta - ns_momS F1 U1 X eta) <= &50 * ns_bp_rK cp lam Y0 Y1 * ep /\
         abs(ns_momCp (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta - ns_momCp F1 X eta) <= &50 * ns_bp_rK cp lam Y0 Y1 * ep /\
         abs(ns_bp_deta (ns_momM (ns_bp_repU Y0 Y1 a1 a2 U1)) X eta - ns_bp_deta (ns_momM U1) X eta) <= &50 * ns_bp_rK cp lam Y0 Y1 * ep /\
         abs(ns_bp_deta (ns_momI (ns_bp_repF Y0 Y1 y1 y2 y3 F1)) X eta - ns_bp_deta (ns_momI F1) X eta) <= &50 * ns_bp_rK cp lam Y0 Y1 * ep /\
         abs(ns_bp_deta (ns_momJ (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1)) X eta - ns_bp_deta (ns_momJ F1 U1) X eta) <= &50 * ns_bp_rK cp lam Y0 Y1 * ep /\
         abs(ns_bp_deta (ns_momS (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1)) X eta - ns_bp_deta (ns_momS F1 U1) X eta) <= &50 * ns_bp_rK cp lam Y0 Y1 * ep /\
         abs(ns_bp_deta (ns_momCp (ns_bp_repF Y0 Y1 y1 y2 y3 F1)) X eta - ns_bp_deta (ns_momCp F1) X eta) <= &50 * ns_bp_rK cp lam Y0 Y1 * ep`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Y0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((\x. (a1:real->real) x) has_real_derivative a1') (atreal eta) /\
                ((\x. (a2:real->real) x) has_real_derivative a2') (atreal eta) /\
                ((\x. (y1:real->real) x) has_real_derivative y1') (atreal eta) /\
                ((\x. (y2:real->real) x) has_real_derivative y2') (atreal eta) /\
                ((\x. (y3:real->real) x) has_real_derivative y3') (atreal eta)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[ARITH; REAL_POW_1] (SPEC `eta:real` NS_BP_PHI_BOUNDS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs((a1:real->real) eta pow 2) <= ep /\ abs((a2:real->real) eta pow 2) <= ep /\
                abs((y1:real->real) eta pow 2) <= ep /\ abs((y2:real->real) eta pow 2) <= ep /\
                abs((y3:real->real) eta pow 2) <= ep /\
                abs((a1:real->real) eta * a1') <= ep /\ abs((a2:real->real) eta * a2') <= ep /\
                abs((y1:real->real) eta * y1') <= ep /\ abs((y2:real->real) eta * y2') <= ep /\
                abs((y3:real->real) eta * y3') <= ep` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x <= ep * &1 ==> x <= ep`) THEN
    MATCH_MP_TAC NS_BP_ABS_PROD THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_bp_rK cp lam Y0 Y1 * ep` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`cp:real`; `lam:real`; `Y0:real`; `Y1:real`; `&1`; `&0`; `1`; `1`; `X:real`]
                 NS_BP_RK_BOUND) THEN
    ASM_REWRITE_TAC[ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (c,p,k,m) -> MP_TAC(SPECL [`cp:real`; `lam:real`; `Y0:real`; `Y1:real`; c; p; k; m; `X:real`] NS_BP_RK_BOUND))
   [`&1`,`&0`,`1`,`1`;
    `&1`,`&0`,`2`,`1`;
    `sqrt(&2)`,`&1 / &2`,`3`,`1`;
    `sqrt(&2)`,`&1 / &2`,`4`,`1`;
    `sqrt(&2)`,`&1 / &2`,`5`,`1`;
    `sqrt(&2) * cp`,`--lam`,`1`,`1`;
    `sqrt(&2) * cp`,`--lam`,`2`,`1`;
    `&1`,`&0`,`1`,`2`;
    `&1`,`&0`,`2`,`2`;
    `cp:real`,`--(&1 / &2 + lam)`,`3`,`1`;
    `cp:real`,`--(&1 / &2 + lam)`,`4`,`1`;
    `cp:real`,`--(&1 / &2 + lam)`,`5`,`1`;
    `&1 / &2`,`&0`,`3`,`2`;
    `&1 / &2`,`&0`,`4`,`2`;
    `&1 / &2`,`&0`,`5`,`2`;
    `cp:real`,`--(&3 / &2 + lam)`,`3`,`1`;
    `cp:real`,`--(&3 / &2 + lam)`,`4`,`1`;
    `cp:real`,`--(&3 / &2 + lam)`,`5`,`1`;
    `&1 / &2`,`--(&1)`,`3`,`2`;
    `&1 / &2`,`--(&1)`,`4`,`2`;
    `&1 / &2`,`--(&1)`,`5`,`2`] THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `Y0:real`; `Y1:real`;
                `F1:real^2->real^1`; `U1:real^2->real^1`; `a1:real->real`; `a2:real->real`;
                `y1:real->real`; `y2:real->real`; `y3:real->real`; `X:real`; `eta:real`]
               NS_BP_REP_MOMENTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  UNDISCH_TAC `ns_bp_msmooth V (F1:real^2->real^1) (U1:real^2->real^1)` THEN
  UNDISCH_TAC `ns_bp_msmooth V (ns_bp_repF Y0 Y1 y1 y2 y3 (F1:real^2->real^1))
                               (ns_bp_repU Y0 Y1 a1 a2 (U1:real^2->real^1))` THEN
  REWRITE_TAC[ns_bp_msmooth] THEN REPEAT STRIP_TAC THENL
   [
    ASM_REWRITE_TAC[REAL_ADD_SUB] THEN NS_BP_ABS_BOUND_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[REAL_ADD_SUB] THEN NS_BP_ABS_BOUND_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[REAL_ADD_SUB] THEN NS_BP_ABS_BOUND_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[REAL_ADD_SUB] THEN NS_BP_ABS_BOUND_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[REAL_ADD_SUB] THEN NS_BP_ABS_BOUND_TAC THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`V:real^2->bool`; `ns_momM U1`; `ns_momM (ns_bp_repU Y0 Y1 a1 a2 U1)`; `X:real`; `eta:real`;
                   `\e. (a1:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1) (&0) 1 1) + (a2:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1) (&0) 2 1)`] NS_BP_DETA_EXPLICIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `Y0:real`; `Y1:real`;
                    `F1:real^2->real^1`; `U1:real^2->real^1`; `a1:real->real`; `a2:real->real`;
                    `y1:real->real`; `y2:real->real`; `y3:real->real`; `X:real`; `e:real`]
                   NS_BP_REP_MOMENTS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C MATCH_MP (REWRITE_RULE[ARITH; REAL_POW_1]
      (NS_BP_RDERIV [ASSUME `((\x. (a1:real->real) x) has_real_derivative a1') (atreal eta)`;
              ASSUME `((\x. (a2:real->real) x) has_real_derivative a2') (atreal eta)`;
              ASSUME `((\x. (y1:real->real) x) has_real_derivative y1') (atreal eta)`;
              ASSUME `((\x. (y2:real->real) x) has_real_derivative y2') (atreal eta)`;
              ASSUME `((\x. (y3:real->real) x) has_real_derivative y3') (atreal eta)`]
       `\e. (a1:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1) (&0) 1 1) + (a2:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1) (&0) 2 1)` `eta:real`))) THEN
    DISCH_THEN SUBST1_TAC THEN NS_BP_ABS_BOUND_TAC THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`V:real^2->bool`; `ns_momI F1`; `ns_momI (ns_bp_repF Y0 Y1 y1 y2 y3 F1)`; `X:real`; `eta:real`;
                   `\e. inv(&1 + e pow 2) * ((y1:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 3 1) + (y2:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 4 1) + (y3:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 5 1))`] NS_BP_DETA_EXPLICIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `Y0:real`; `Y1:real`;
                    `F1:real^2->real^1`; `U1:real^2->real^1`; `a1:real->real`; `a2:real->real`;
                    `y1:real->real`; `y2:real->real`; `y3:real->real`; `X:real`; `e:real`]
                   NS_BP_REP_MOMENTS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C MATCH_MP (REWRITE_RULE[ARITH; REAL_POW_1]
      (NS_BP_RDERIV [ASSUME `((\x. (a1:real->real) x) has_real_derivative a1') (atreal eta)`;
              ASSUME `((\x. (a2:real->real) x) has_real_derivative a2') (atreal eta)`;
              ASSUME `((\x. (y1:real->real) x) has_real_derivative y1') (atreal eta)`;
              ASSUME `((\x. (y2:real->real) x) has_real_derivative y2') (atreal eta)`;
              ASSUME `((\x. (y3:real->real) x) has_real_derivative y3') (atreal eta)`]
       `\e. inv(&1 + e pow 2) * ((y1:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 3 1) + (y2:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 4 1) + (y3:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 5 1))` `eta:real`))) THEN
    DISCH_THEN SUBST1_TAC THEN NS_BP_ABS_BOUND_TAC THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`V:real^2->bool`; `ns_momJ F1 U1`; `ns_momJ (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1)`; `X:real`; `eta:real`;
                   `\e. inv(&1 + e pow 2) * ((a1:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 1 1) + (a2:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 2 1))`] NS_BP_DETA_EXPLICIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `Y0:real`; `Y1:real`;
                    `F1:real^2->real^1`; `U1:real^2->real^1`; `a1:real->real`; `a2:real->real`;
                    `y1:real->real`; `y2:real->real`; `y3:real->real`; `X:real`; `e:real`]
                   NS_BP_REP_MOMENTS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C MATCH_MP (REWRITE_RULE[ARITH; REAL_POW_1]
      (NS_BP_RDERIV [ASSUME `((\x. (a1:real->real) x) has_real_derivative a1') (atreal eta)`;
              ASSUME `((\x. (a2:real->real) x) has_real_derivative a2') (atreal eta)`;
              ASSUME `((\x. (y1:real->real) x) has_real_derivative y1') (atreal eta)`;
              ASSUME `((\x. (y2:real->real) x) has_real_derivative y2') (atreal eta)`;
              ASSUME `((\x. (y3:real->real) x) has_real_derivative y3') (atreal eta)`]
       `\e. inv(&1 + e pow 2) * ((a1:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 1 1) + (a2:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 2 1))` `eta:real`))) THEN
    DISCH_THEN SUBST1_TAC THEN NS_BP_ABS_BOUND_TAC THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`V:real^2->bool`; `ns_momS F1 U1`; `ns_momS (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1)`; `X:real`; `eta:real`;
                   `\e. ((a1:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1) (&0) 1 2) + (a2:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1) (&0) 2 2)) - inv(&1 + e pow 2) pow 2 * ((y1:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (cp) (--(&1 / &2 + lam)) 3 1) + (y2:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (cp) (--(&1 / &2 + lam)) 4 1) + (y3:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (cp) (--(&1 / &2 + lam)) 5 1)) - inv(&1 + e pow 2) pow 2 * ((y1:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 3 2) + (y2:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 4 2) + (y3:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 5 2))`] NS_BP_DETA_EXPLICIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `Y0:real`; `Y1:real`;
                    `F1:real^2->real^1`; `U1:real^2->real^1`; `a1:real->real`; `a2:real->real`;
                    `y1:real->real`; `y2:real->real`; `y3:real->real`; `X:real`; `e:real`]
                   NS_BP_REP_MOMENTS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C MATCH_MP (REWRITE_RULE[ARITH; REAL_POW_1]
      (NS_BP_RDERIV [ASSUME `((\x. (a1:real->real) x) has_real_derivative a1') (atreal eta)`;
              ASSUME `((\x. (a2:real->real) x) has_real_derivative a2') (atreal eta)`;
              ASSUME `((\x. (y1:real->real) x) has_real_derivative y1') (atreal eta)`;
              ASSUME `((\x. (y2:real->real) x) has_real_derivative y2') (atreal eta)`;
              ASSUME `((\x. (y3:real->real) x) has_real_derivative y3') (atreal eta)`]
       `\e. ((a1:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1) (&0) 1 2) + (a2:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1) (&0) 2 2)) - inv(&1 + e pow 2) pow 2 * ((y1:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (cp) (--(&1 / &2 + lam)) 3 1) + (y2:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (cp) (--(&1 / &2 + lam)) 4 1) + (y3:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (cp) (--(&1 / &2 + lam)) 5 1)) - inv(&1 + e pow 2) pow 2 * ((y1:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 3 2) + (y2:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 4 2) + (y3:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 5 2))` `eta:real`))) THEN
    DISCH_THEN SUBST1_TAC THEN NS_BP_ABS_BOUND_TAC THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`V:real^2->bool`; `ns_momCp F1`; `ns_momCp (ns_bp_repF Y0 Y1 y1 y2 y3 F1)`; `X:real`; `eta:real`;
                   `\e. inv(&1 + e pow 2) pow 2 * ((y1:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (cp) (--(&3 / &2 + lam)) 3 1) + (y2:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (cp) (--(&3 / &2 + lam)) 4 1) + (y3:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (cp) (--(&3 / &2 + lam)) 5 1)) + inv(&1 + e pow 2) pow 2 * ((y1:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 3 2) + (y2:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 4 2) + (y3:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 5 2))`] NS_BP_DETA_EXPLICIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `Y0:real`; `Y1:real`;
                    `F1:real^2->real^1`; `U1:real^2->real^1`; `a1:real->real`; `a2:real->real`;
                    `y1:real->real`; `y2:real->real`; `y3:real->real`; `X:real`; `e:real`]
                   NS_BP_REP_MOMENTS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C MATCH_MP (REWRITE_RULE[ARITH; REAL_POW_1]
      (NS_BP_RDERIV [ASSUME `((\x. (a1:real->real) x) has_real_derivative a1') (atreal eta)`;
              ASSUME `((\x. (a2:real->real) x) has_real_derivative a2') (atreal eta)`;
              ASSUME `((\x. (y1:real->real) x) has_real_derivative y1') (atreal eta)`;
              ASSUME `((\x. (y2:real->real) x) has_real_derivative y2') (atreal eta)`;
              ASSUME `((\x. (y3:real->real) x) has_real_derivative y3') (atreal eta)`]
       `\e. inv(&1 + e pow 2) pow 2 * ((y1:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (cp) (--(&3 / &2 + lam)) 3 1) + (y2:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (cp) (--(&3 / &2 + lam)) 4 1) + (y3:real->real) e * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (cp) (--(&3 / &2 + lam)) 5 1)) + inv(&1 + e pow 2) pow 2 * ((y1:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 3 2) + (y2:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 4 2) + (y3:real->real) e pow 2 * real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 5 2))` `eta:real`))) THEN
    DISCH_THEN SUBST1_TAC THEN NS_BP_ABS_BOUND_TAC THEN ASM_REAL_ARITH_TAC]);;

(* Bridges between maps real^1 -> real^N and real functions. *)
let NS_BP_R1_DERIV = prove
 (`!(c:real^1->real^N) t j.
     c differentiable (at (lift t))
     ==> ((\s. (c(lift s))$j) has_real_derivative (partial_derivative 1 c (lift t))$j) (atreal t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\s. (c:real^1->real^N)(lift s)$j) real_differentiable (atreal t)` MP_TAC THENL
   [REWRITE_TAC[REAL_DIFFERENTIABLE_AT; o_DEF; LIFT_DROP] THEN
    SUBGOAL_THEN `(\x:real^1. lift((c:real^1->real^N) x$j)) = (\y. lift(y$j)) o c`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN REWRITE_TAC[LINEAR_LIFT_COMPONENT];
    ALL_TAC] THEN
  REWRITE_TAC[real_differentiable] THEN DISCH_THEN(X_CHOOSE_TAC `g':real`) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_PD1_REAL) THEN
  BETA_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
  MP_TAC(ISPECL [`1`; `j:num`; `c:real^1->real^N`; `lift t`] PARTIAL_DERIVATIVE_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_EQ] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

let NS_BP_R1_VEC3 = prove
 (`!f1 f2 f3 d1 d2 d3 t.
     (f1 has_real_derivative d1) (atreal t) /\ (f2 has_real_derivative d2) (atreal t) /\
     (f3 has_real_derivative d3) (atreal t)
     ==> partial_derivative 1 (\x:real^1. vector[f1(drop x); f2(drop x); f3(drop x)]:real^3)
                            (lift t) = vector[d1; d2; d3]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\x:real^1. vector[f1(drop x); f2(drop x); f3(drop x)]:real^3) has_derivative
                 (\h. drop h % vector[d1; d2; d3])) (at (lift t))` MP_TAC THENL
   [ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN REWRITE_TAC[DIMINDEX_3] THEN
    SUBGOAL_THEN `!f d. (f has_real_derivative d) (atreal t)
                        ==> ((\x:real^1. lift(f(drop x))) has_derivative (\h. lift(drop h * d)))
                            (at (lift t))` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[HAS_REAL_FRECHET_DERIVATIVE_AT]) THEN
      REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[VECTOR_3; VECTOR_MUL_COMPONENT];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DROP_BASIS; VECTOR_MUL_LID]);;

let NS_BP_R1_VEC3_SMOOTH = prove
 (`!O f1 f2 f3. open O /\ smooth_map_on O (\x:real^1. lift(f1(drop x))) /\
                smooth_map_on O (\x:real^1. lift(f2(drop x))) /\
                smooth_map_on O (\x:real^1. lift(f3(drop x)))
                ==> smooth_map_on O (\x:real^1. vector[f1(drop x); f2(drop x); f3(drop x)]:real^3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`O:real^1->bool`; `\x:real^1. vector[f1(drop x); f2(drop x); f3(drop x)]:real^3`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DIMINDEX_3] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[VECTOR_3]);;

(* ------------------------------------------------------------------------- *)
(* X-partials on the patch and the bounds for the coefficients a and b*.    *)
(* ------------------------------------------------------------------------- *)

let NS_BP_DIV_ANTI = prove
 (`!a b c. &0 <= a /\ &0 < b /\ b <= c ==> a / c <= a / b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]);;

(* A quotient with a denominator bounded below. *)
let NS_BP_QUOT_BOUND = prove
 (`!x y m. &0 < m /\ m <= y ==> abs(x / y) <= abs x / m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_DIV] THEN
  SUBGOAL_THEN `abs y = y` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_BP_DIV_ANTI THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

(* A quotient perturbation bound. *)
let NS_BP_RATIO_BOUND = prove
 (`!Q Q' N D. &0 < Q /\ abs N <= Q / &2
     ==> abs((Q' + D) / (Q + N) - Q' / Q) <=
         &2 * abs D / Q + &2 * abs N * abs Q' / (Q * Q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Q + N /\ Q / &2 <= Q + N` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(Q' + D) / (Q + N) - Q' / Q = (D * Q - N * Q') / (Q * (Q + N))` SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < Q`; `&0 < Q + N`] THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * abs D / Q + &2 * abs N * abs Q' / (Q * Q) =
                (abs D * Q + abs N * abs Q') / (Q * (Q / &2))` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < Q` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Q * (Q / &2) /\ Q * (Q / &2) <= Q * (Q + N) /\ &0 < Q * (Q + N)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(abs D * Q + abs N * abs Q') / (Q * (Q + N))` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_DIV] THEN
    SUBGOAL_THEN `abs(Q * (Q + N)) = Q * (Q + N)` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `abs(a) <= x /\ abs(b) <= y ==> abs(a - b) <= x + y`) THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_LE_REFL] THEN
    SUBGOAL_THEN `abs Q = Q` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    MATCH_MP_TAC NS_BP_DIV_ANTI THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC]);;

(* The X-partial of a map smooth near (X, eta) is the derivative of any     *)
(* function agreeing with it on an X-interval around X.                     *)
let NS_BP_PX_LINE = prove
 (`!V (G:real^2->real^1) X eta h h' r.
     open V /\ smooth_map_on V G /\ vector[X;eta] IN V /\ &0 < r /\
     (!t. abs(t - X) < r ==> ns_pv G t eta = h t) /\ (h has_real_derivative h') (atreal X)
     ==> ns_pX G X eta = h'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\t. ns_pv (G:real^2->real^1) t eta`; `X:real`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`h:real->real`; `r:real`] THEN ASM_SIMP_TAC[]]);;

(* The difference of two X-partials is the derivative of the difference.    *)
let NS_BP_PX_DIFF = prove
 (`!V (G1:real^2->real^1) (G2:real^2->real^1) X eta h h'.
     open V /\ smooth_map_on V G1 /\ smooth_map_on V G2 /\ vector[X;eta] IN V /\
     (!t. ns_pv G2 t eta - ns_pv G1 t eta = h t) /\ (h has_real_derivative h') (atreal X)
     ==> ns_pX G2 X eta - ns_pX G1 X eta = h'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`h:real->real`; `X:real`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `h = (\t. ns_pv (G2:real^2->real^1) t eta - ns_pv (G1:real^2->real^1) t eta)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]);;

(* On the patch, F1 is an explicit power of X. *)
let NS_BP_PATCH_PV = prove
 (`!lam cp A1 B1 (F1:real^2->real^1) (U1:real^2->real^1) t eta.
     &0 < A1 /\ ns_bp_rpatch lam cp A1 B1 F1 U1 /\ A1 < t /\ t < B1 /\ abs eta <= &1
     ==> ns_pv F1 t eta = cp * inv(&1 + eta pow 2) * inv(sqrt(&2)) * t rpow (--(&1 + lam))`,
  REWRITE_TAC[ns_bp_rpatch] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:real`; `eta:real`]) THEN ASM_REWRITE_TAC[ns_profE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * t) = sqrt(&2) * t rpow (&1 / &2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE; SQRT_MUL; REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `t rpow (--(&1 / &2 + lam)) = t rpow (--(&1 + lam)) * t rpow (&1 / &2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2) /\ &0 < t rpow (&1 / &2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `sqrt (&2 * t) * ns_pv (F1:real^2->real^1) t eta =
               cp * inv (&1 + eta pow 2) * t rpow --(&1 / &2 + lam)` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`&0 < sqrt(&2)`; `&0 < t rpow (&1 / &2)`] THEN
  CONV_TAC REAL_FIELD);;

(* On the patch: the X-partials of F1 and U1. *)
let NS_BP_PATCH_PX = prove
 (`!lam cp A1 B1 V (F1:real^2->real^1) (U1:real^2->real^1) X eta.
     &0 < A1 /\ ns_bp_rpatch lam cp A1 B1 F1 U1 /\ A1 < X /\ X < B1 /\ abs eta <= &1 /\
     open V /\ smooth_map_on V F1 /\ smooth_map_on V U1 /\ vector[X;eta] IN V
     ==> ns_pX F1 X eta = --(&1 + lam) * ns_pv F1 X eta / X /\ ns_pX U1 X eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X /\ &0 < min (X - A1) (B1 - X)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_BP_PX_LINE THEN
    MAP_EVERY EXISTS_TAC [`V:real^2->bool`;
      `\t. (cp * inv(&1 + eta pow 2) * inv(sqrt(&2))) * t rpow (--(&1 + lam))`;
      `min (X - A1) (B1 - X)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC NS_BP_PATCH_PV THEN
      MAP_EVERY EXISTS_TAC [`A1:real`; `B1:real`; `U1:real^2->real^1`] THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `F1:real^2->real^1`;
                  `U1:real^2->real^1`; `X:real`; `eta:real`] NS_BP_PATCH_PV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `--(&1 + lam) * (cp * inv(&1 + eta pow 2) * inv(sqrt(&2)) * X rpow (--(&1 + lam))) / X =
                  (cp * inv(&1 + eta pow 2) * inv(sqrt(&2))) * (--(&1 + lam) * X rpow (--(&1 + lam) - &1))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1] THEN
      UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_RPOW];
    MATCH_MP_TAC NS_BP_PX_LINE THEN
    MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `\t:real. &0`; `min (X - A1) (B1 - X)`] THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ns_bp_rpatch lam cp A1 B1 (F1:real^2->real^1) (U1:real^2->real^1)` THEN
    REWRITE_TAC[ns_bp_rpatch] THEN DISCH_THEN(MP_TAC o SPECL [`t:real`; `eta:real`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]]);;

(* X-partials of the repaired pair minus those of the given pair. *)
let NS_BP_REP_PXDIFF = prove
 (`!Y0 Y1 V (F1:real^2->real^1) (U1:real^2->real^1) a1 a2 y1 y2 y3 X eta rd1 rd2 kd3 kd4 kd5.
     &0 < Y0 /\ Y0 < Y1 /\ open V /\ vector[X;eta] IN V /\
     smooth_map_on V F1 /\ smooth_map_on V U1 /\
     smooth_map_on V (ns_bp_repF Y0 Y1 y1 y2 y3 F1) /\
     smooth_map_on V (ns_bp_repU Y0 Y1 a1 a2 U1) /\
     (ns_bp_rb Y0 Y1 1 has_real_derivative rd1) (atreal X) /\
     (ns_bp_rb Y0 Y1 2 has_real_derivative rd2) (atreal X) /\
     (ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 3 1 has_real_derivative kd3) (atreal X) /\
     (ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 4 1 has_real_derivative kd4) (atreal X) /\
     (ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 5 1 has_real_derivative kd5) (atreal X)
     ==> ns_pX (ns_bp_repU Y0 Y1 a1 a2 U1) X eta - ns_pX U1 X eta =
           a1 eta * rd1 + a2 eta * rd2 /\
         ns_pX (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta - ns_pX F1 X eta =
           inv(&1 + eta pow 2) * (y1 eta * kd3 + y2 eta * kd4 + y3 eta * kd5)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(GEN `t:real` (SPECL [`Y0:real`; `Y1:real`; `F1:real^2->real^1`; `U1:real^2->real^1`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                `y3:real->real`; `t:real`; `eta:real`] NS_BP_REP_EVAL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_BP_PX_DIFF THENL
   [EXISTS_TAC `V:real^2->bool` THEN
    EXISTS_TAC `\t. (a1:real->real) eta * ns_bp_rb Y0 Y1 1 t + (a2:real->real) eta * ns_bp_rb Y0 Y1 2 t` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [GEN_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_REWRITE_TAC[ETA_AX];
    EXISTS_TAC `V:real^2->bool` THEN
    EXISTS_TAC `\t. inv(&1 + eta pow 2) *
                  ((y1:real->real) eta * ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 3 1 t +
                   (y2:real->real) eta * ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 4 1 t +
                   (y3:real->real) eta * ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 5 1 t)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [GEN_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    REPEAT(MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC) THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_REWRITE_TAC[ETA_AX]]);;

(* The algebraic core of the bound on the coefficient a. *)
let NS_BP_AB_CORE = prove
 (`!X Y1 lam Q Q' N D G K ep.
     &0 < X /\ X <= Y1 /\ &0 < lam /\ &0 < Q /\ &0 < G /\ G / &2 <= Q /\
     abs Q' = (&1 + lam) * Q / X /\
     abs N <= &3 * K * ep /\ abs D <= &3 * K * ep /\ &12 * K * ep <= G
     ==> abs(--(&2 * X * (Q' + D) / (Q + N)) - --(&2 * X * Q' / Q)) <=
         &24 * K * (Y1 + &1 + lam) * ep / G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs N <= Q / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Q:real`; `Q':real`; `N:real`; `D:real`] NS_BP_RATIO_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(--(&2 * X * (Q' + D) / (Q + N)) - --(&2 * X * Q' / Q)) =
                (&2 * X) * abs((Q' + D) / (Q + N) - Q' / Q)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ARITH `--(&2 * X * a) - --(&2 * X * b) = --((&2 * X) * (a - b))`] THEN
    REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `abs X = X` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&2 * X) * (&2 * abs D / Q + &2 * abs N * abs Q' / (Q * Q))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * X) * (&2 * abs D / Q + &2 * abs N * abs Q' / (Q * Q)) =
                (&4 * X * abs D + &4 * (&1 + lam) * abs N) / Q` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`&0 < Q`; `&0 < X`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&12 * K * ep * (Y1 + &1 + lam)) / (G / &2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&12 * K * ep * (Y1 + &1 + lam)) / Q` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&4 * X * (&3 * K * ep) + &4 * (&1 + lam) * (&3 * K * ep)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
        REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= K * ep` MP_TAC THENL
       [MP_TAC(SPEC `N:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `X * (K * ep) <= Y1 * (K * ep)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `N:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC NS_BP_DIV_ANTI THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      SUBGOAL_THEN `&0 <= K * ep` MP_TAC THENL
       [MP_TAC(SPEC `N:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN
      REWRITE_TAC[REAL_ARITH `&12 * K * ep * y = &12 * (K * ep) * y`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `&0 < G / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < G` THEN CONV_TAC REAL_FIELD]);;

(* The algebraic core of the bound on the coefficient b*. *)
let NS_BP_BS_CORE = prove
 (`!X Y1 E1 NE P K ep H.
     &0 < X /\ X <= Y1 /\ &0 < H /\ H / &2 <= E1 /\ abs NE <= &3 * ep /\ &12 * ep <= H /\
     abs P <= &2 * K * ep
     ==> abs(&2 * X * P / (E1 + NE) - &2 * X * &0 / E1) <= &16 * Y1 * K * ep / H`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `H / &4 <= E1 + NE /\ &0 < H / &4` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * X * &0 / E1 = &0` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO]; ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN
  SUBGOAL_THEN `&2 * X * P / (E1 + NE) = (&2 * X * P) / (E1 + NE)` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * X * P) <= &4 * Y1 * K * ep` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `abs X = X` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * Y1 * (&2 * K * ep)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs(&2 * X * P) / (H / &4)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_BP_QUOT_BOUND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&4 * Y1 * K * ep) / (H / &4)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < H` THEN CONV_TAC REAL_FIELD]);;

(* Locality of the coefficients a and b* on open sets. *)
let NS_BP_LOCAL_OPEN_AB = prove
 (`!O (F1:real^2->real^1) (U1:real^2->real^1) (F2:real^2->real^1) (U2:real^2->real^1) X eta.
     open O /\ vector[X;eta] IN O /\ (!w. w IN O ==> F2 w = F1 w /\ U2 w = U1 w)
     ==> ns_profa F2 X eta = ns_profa F1 X eta /\
         ns_profbs F2 U2 X eta = ns_profbs F1 U1 X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(F2:real^2->real^1) (vector[X;eta]) = (F1:real^2->real^1) (vector[X;eta]) /\
                (U2:real^2->real^1) (vector[X;eta]) = (U1:real^2->real^1) (vector[X;eta])` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. partial_derivative i (F2:real^2->real^1) (vector[X;eta]) =
                    partial_derivative i (F1:real^2->real^1) (vector[X;eta]) /\
                    partial_derivative i (U2:real^2->real^1) (vector[X;eta]) =
                    partial_derivative i (U1:real^2->real^1) (vector[X;eta])` ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `O:real^2->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_profa; ns_profbs; ns_profE; ns_pv; ns_pX]);;

let NS_BP_LOWER_HALF3 = prove
 (`!c s f x y. &0 <= c /\ &0 <= s /\ &1 / &2 <= f /\ &0 <= y /\ y <= x
     ==> (c * s * y) / &2 <= c * f * s * x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c * s * y) / &2 = (c * s) * (&1 / &2 * y) /\ c * f * s * x = (c * s) * (f * x)`
    (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC);;

let NS_BP_LOWER_HALF2 = prove
 (`!c f x y. &0 <= c /\ &1 / &2 <= f /\ &0 <= y /\ y <= x ==> (c * y) / &2 <= c * f * x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c * y) / &2 = c * (&1 / &2 * y)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC);;

let NS_BP_PHI_HALF = prove
 (`!eta. abs eta <= &1 ==> &1 / &2 <= inv(&1 + eta pow 2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&2)` THEN
  CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN
  MP_TAC(SPECL [`2`; `abs eta`] REAL_POW_1_LE) THEN REWRITE_TAC[REAL_POW2_ABS; REAL_ABS_POS] THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* Bounds for the coefficients a and b* of the repaired pair. *)
let NS_BP_REP_AB = prove
 (`!lam cp A1 B1 Y0 Y1 V (F1:real^2->real^1) (U1:real^2->real^1) a1 a2 y1 y2 y3
    rd1 rd2 kd3 kd4 kd5 X eta ep K.
     &0 < lam /\ &0 < cp /\ &0 < A1 /\ A1 < Y0 /\ Y0 < Y1 /\ Y1 < B1 /\
     ns_bp_rpatch lam cp A1 B1 F1 U1 /\
     open V /\ vector[X;eta] IN V /\ &0 < X /\
     smooth_map_on V F1 /\ smooth_map_on V U1 /\
     smooth_map_on V (ns_bp_repF Y0 Y1 y1 y2 y3 F1) /\
     smooth_map_on V (ns_bp_repU Y0 Y1 a1 a2 U1) /\ abs eta <= &1 /\
     (!x. (ns_bp_rb Y0 Y1 1 has_real_derivative rd1 x) (atreal x)) /\
     (!x. (ns_bp_rb Y0 Y1 2 has_real_derivative rd2 x) (atreal x)) /\
     (!x. (ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 3 1 has_real_derivative kd3 x) (atreal x)) /\
     (!x. (ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 4 1 has_real_derivative kd4 x) (atreal x)) /\
     (!x. (ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 5 1 has_real_derivative kd5 x) (atreal x)) /\
     (!x. abs(rd1 x) <= K /\ abs(rd2 x) <= K /\ abs(kd3 x) <= K /\ abs(kd4 x) <= K /\
          abs(kd5 x) <= K) /\
     (!k x. 3 <= k /\ k <= 5 ==> abs(ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) k 1 x) <= K) /\
     abs(a1 eta) <= ep /\ abs(a2 eta) <= ep /\ abs(y1 eta) <= ep /\ abs(y2 eta) <= ep /\
     abs(y3 eta) <= ep /\
     &12 * K * ep <= cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam)) /\
     &12 * ep <= cp * Y1 rpow (--(&1 / &2 + lam))
     ==> abs(ns_profa (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta - ns_profa F1 X eta) <=
           &24 * K * (Y1 + &1 + lam) * ep / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) /\
         abs(ns_profbs (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1) X eta -
             ns_profbs F1 U1 X eta) <=
           &16 * Y1 * K * ep / (cp * Y1 rpow (--(&1 / &2 + lam)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Y0 /\ &0 < Y1` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam)) /\
                &0 < cp * Y1 rpow (--(&1 / &2 + lam))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_INV_EQ; SQRT_POS_LT; REAL_ARITH `&0 < &2`];
    ALL_TAC] THEN
  ABBREV_TAC `G = cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))` THEN
  ABBREV_TAC `H = cp * Y1 rpow (--(&1 / &2 + lam))` THEN
  SUBGOAL_THEN `&0 <= ep /\ &0 <= K` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `(a1:real->real) eta` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC;
      FIRST_ASSUM(MP_TAC o SPEC `X:real` o check (fun th ->
        can (find_term (aconv `rd1:real->real`)) (concl th) &&
        not (can (find_term (aconv `atreal`)) (concl th)))) THEN
      MP_TAC(SPEC `(rd1:real->real) X` REAL_ABS_POS) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `F2 = ns_bp_repF Y0 Y1 y1 y2 y3 (F1:real^2->real^1)` THEN
  ABBREV_TAC `U2 = ns_bp_repU Y0 Y1 a1 a2 (U1:real^2->real^1)` THEN
  ASM_CASES_TAC `Y0 <= X /\ X <= Y1` THENL
   [ALL_TAC;
    SUBGOAL_THEN `ns_profa (F2:real^2->real^1) X eta = ns_profa (F1:real^2->real^1) X eta /\
                  ns_profbs F2 (U2:real^2->real^1) X eta = ns_profbs F1 (U1:real^2->real^1) X eta`
    (fun th -> REWRITE_TAC[th; REAL_SUB_REFL; REAL_ABS_0]) THENL
     [MATCH_MP_TAC NS_BP_LOCAL_OPEN_AB THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[DE_MORGAN_THM; REAL_NOT_LE]) THENL
       [EXISTS_TAC `{w:real^2 | w$1 < Y0}` THEN
        REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `{w:real^2 | w$1 > Y1}` THEN
        REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM; VECTOR_2; real_gt] THEN
        ASM_REWRITE_TAC[]] THEN
      X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["F2"; "U2"] THEN
      MATCH_MP_TAC NS_BP_REP_AGREE THEN ASM_REAL_ARITH_TAC;
      CONJ_TAC THEN
      REPEAT((MATCH_MP_TAC REAL_LE_MUL ORELSE MATCH_MP_TAC REAL_LE_DIV) THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC]] THEN
  SUBGOAL_THEN `A1 < X /\ X < B1` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `F1:real^2->real^1`; `U1:real^2->real^1`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                `X:real`; `eta:real`] NS_BP_REP_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `V:real^2->bool`; `F1:real^2->real^1`; `U1:real^2->real^1`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                `X:real`; `eta:real`; `(rd1:real->real) X`; `(rd2:real->real) X`;
                `(kd3:real->real) X`; `(kd4:real->real) X`; `(kd5:real->real) X`]
               NS_BP_REP_PXDIFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `eta:real` NS_BP_PHI_HALF) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `eta:real` NS_BP_PHI_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Y1 rpow (--(&1 + lam)) <= X rpow (--(&1 + lam)) /\
                Y1 rpow (--(&1 / &2 + lam)) <= X rpow (--(&1 / &2 + lam))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_BP_RPOW_NEGR_ANTI THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Y1 rpow (--(&1 + lam)) /\ &0 < Y1 rpow (--(&1 / &2 + lam)) /\
                &0 < inv(sqrt(&2))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_INV_EQ; SQRT_POS_LT; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv (F1:real^2->real^1) X eta /\ G / &2 <= ns_pv F1 X eta`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `F1:real^2->real^1`;
                  `U1:real^2->real^1`; `X:real`; `eta:real`] NS_BP_PATCH_PV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[RPOW_POS_LT];
      EXPAND_TAC "G" THEN MATCH_MP_TAC NS_BP_LOWER_HALF3 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_pX (F1:real^2->real^1) X eta) = (&1 + lam) * ns_pv F1 X eta / X /\
                ns_pX (U1:real^2->real^1) X eta = &0` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `V:real^2->bool`;
                  `F1:real^2->real^1`; `U1:real^2->real^1`; `X:real`; `eta:real`] NS_BP_PATCH_PX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_DIV] THEN
    SUBGOAL_THEN `abs(&1 + lam) = &1 + lam /\
                  abs(ns_pv (F1:real^2->real^1) X eta) = ns_pv F1 X eta /\ abs X = X`
      (fun th -> REWRITE_TAC[th]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `H / &2 <= ns_profE (F1:real^2->real^1) X eta` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_bp_rpatch lam cp A1 B1 (F1:real^2->real^1) (U1:real^2->real^1)` THEN
    REWRITE_TAC[ns_bp_rpatch] THEN DISCH_THEN(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    EXPAND_TAC "H" THEN MATCH_MP_TAC NS_BP_LOWER_HALF2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. abs(ns_bp_rb Y0 Y1 k X) <= &1` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_bp_rb] THEN
    MP_TAC(SPECL [`ns_bp_rlo Y0 Y1 k`; `ns_bp_rhi Y0 Y1 k`; `X:real`] NS_BP_BUMP_PROPS) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_profa] THEN
    SUBGOAL_THEN `ns_pX (F2:real^2->real^1) X eta =
                  ns_pX (F1:real^2->real^1) X eta +
                  inv(&1 + eta pow 2) * ((y1:real->real) eta * (kd3:real->real) X +
                    (y2:real->real) eta * (kd4:real->real) X + (y3:real->real) eta * (kd5:real->real) X)`
    SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_BP_AB_CORE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &1 * (&3 * (ep * K)) ==> x <= &3 * K * ep`) THEN
    MATCH_MP_TAC NS_BP_ABS_PROD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_BP_ABS_LIN3 THEN ASM_SIMP_TAC[ARITH];
    REWRITE_TAC[ns_profbs] THEN
    SUBGOAL_THEN `ns_pX (U2:real^2->real^1) X eta =
                  (a1:real->real) eta * (rd1:real->real) X + (a2:real->real) eta * (rd2:real->real) X`
    SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_BP_BS_CORE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= &1 * (&3 * (ep * &1)) ==> x <= &3 * ep`) THEN
      MATCH_MP_TAC NS_BP_ABS_PROD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_BP_ABS_LIN3 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REAL_ARITH `x <= &2 * (ep * K) ==> x <= &2 * K * ep`) THEN
      MATCH_MP_TAC NS_BP_ABS_LIN2 THEN ASM_REWRITE_TAC[]]]);;


(* ------------------------------------------------------------------------- *)
(* The repair system: slices of moment maps, the U and E blocks, and bounds *)
(* for the weighted right-hand sides.                                        *)
(* ------------------------------------------------------------------------- *)

(* The eta-line through (Y, 0) as a smooth map real^1 -> real^2. *)
let NS_BP_SLICE_SMOOTH = prove
 (`!Y. smooth_map_on (:real^1) (\t:real^1. vector[Y; drop t]:real^2)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`(:real^1)`; `\t:real^1. vector[Y; drop t]:real^2`] SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `k = 1 \/ k = 2` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[VECTOR_2; LIFT_DROP; SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_ID; ETA_AX]);;

(* A moment map restricted to the eta-line X = Y: open domain, smoothness,  *)
(* and its derivative.                                                       *)
let NS_BP_SLICE_MMAP = prove
 (`!V (m:real->real->real) Y.
     open V /\ smooth_map_on V (ns_bp_mmap m)
     ==> open {t:real^1 | vector[Y; drop t]:real^2 IN V} /\
         smooth_map_on {t:real^1 | vector[Y; drop t]:real^2 IN V} (\t. lift(m Y (drop t))) /\
         (!e. vector[Y; e]:real^2 IN V
              ==> ((\s. m Y s) has_real_derivative ns_bp_deta m Y e) (atreal e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {t:real^1 | vector[Y; drop t]:real^2 IN V}` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:real^1` THEN
    MP_TAC(SPEC `Y:real` NS_BP_SLICE_SMOOTH) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON) THEN
    SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\t:real^1. lift((m:real->real->real) Y (drop t))) =
                  ns_bp_mmap m o (\t:real^1. vector[Y; drop t]:real^2)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_bp_mmap; VECTOR_2]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[SUBSET_UNIV; NS_BP_SLICE_SMOOTH];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `ns_bp_mmap m`; `Y:real`; `e:real`] NSMF_PV_DERIV_ETA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_pv; ns_peta; ns_bp_deta; ns_bp_mmap; VECTOR_2; LIFT_DROP] THEN
    REWRITE_TAC[ETA_AX]]);;

(* A kernel integral is its coefficient times a weighted bump integral. *)
let NS_BP_KER_INT_C = prove
 (`!Y0 Y1 c p k a b. &0 < Y0 /\ Y0 < Y1 /\ 1 <= k /\ k <= 5
     ==> real_integral (real_interval[a,b]) (ns_bp_ker Y0 Y1 c p k 1) =
         c * real_integral (real_interval[a,b]) (\x. x rpow p * ns_bp_rb Y0 Y1 k x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_bp_ker Y0 Y1 c p k 1 = (\x. c * (\x. x rpow p * ns_bp_rb Y0 Y1 k x) x)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_bp_ker; REAL_POW_1]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
  SUBGOAL_THEN `(\x. x rpow p * ns_bp_rb Y0 Y1 k x) = ns_bp_ker Y0 Y1 (&1) p k 1` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_bp_ker; REAL_POW_1; REAL_MUL_LID]; ALL_TAC] THEN
  MATCH_MP_TAC NS_BP_KER_INTEGRABLE THEN ASM_REWRITE_TAC[LE_REFL]);;

(* The U block of the repair system is invertible. *)
let NS_BP_RU_DET = prove
 (`!Y0 Y1 lam cp. &0 < Y0 /\ Y0 < Y1 /\ &0 < lam /\ &0 < cp
   ==> ~(real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
           (ns_bp_ker Y0 Y1 (&1) (&0) 1 1) *
         real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
           (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 2 1) -
         real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
           (ns_bp_ker Y0 Y1 (&1) (&0) 2 1) *
         real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
           (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 1 1) = &0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `lam:real`] NS_BP_RMU_DET) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NS_BP_KER_INT_C; ARITH; REAL_MUL_LID] THEN
  REWRITE_TAC[REAL_ARITH `a * (s * d) - c * (s * b) = s * (a * d - c * b)`; REAL_ENTIRE;
              DE_MORGAN_THM] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  ASM_SIMP_TAC[SQRT_POS_LT; REAL_ARITH `&0 < &2`]);;

(* Rows of the E-block matrix applied to a vector. *)
let NS_BP_RME_MUL = prove
 (`!Y0 Y1 lam (c:real^3).
     (ns_bp_rME Y0 Y1 lam ** c)$1 =
       real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
         (\x. x rpow (&1 / &2) * ns_bp_rb Y0 Y1 3 x) * c$1 +
       real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
         (\x. x rpow (&1 / &2) * ns_bp_rb Y0 Y1 4 x) * c$2 +
       real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
         (\x. x rpow (&1 / &2) * ns_bp_rb Y0 Y1 5 x) * c$3 /\
     (ns_bp_rME Y0 Y1 lam ** c)$2 =
       real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
         (\x. x rpow (--(&1 / &2 + lam)) * ns_bp_rb Y0 Y1 3 x) * c$1 +
       real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
         (\x. x rpow (--(&1 / &2 + lam)) * ns_bp_rb Y0 Y1 4 x) * c$2 +
       real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
         (\x. x rpow (--(&1 / &2 + lam)) * ns_bp_rb Y0 Y1 5 x) * c$3 /\
     (ns_bp_rME Y0 Y1 lam ** c)$3 =
       real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
         (\x. x rpow (--(&3 / &2 + lam)) * ns_bp_rb Y0 Y1 3 x) * c$1 +
       real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
         (\x. x rpow (--(&3 / &2 + lam)) * ns_bp_rb Y0 Y1 4 x) * c$2 +
       real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
         (\x. x rpow (--(&3 / &2 + lam)) * ns_bp_rb Y0 Y1 5 x) * c$3`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_3; ARITH; DOT_3] THEN
  SIMP_TAC[ns_bp_rME; LAMBDA_BETA; DIMINDEX_3; ARITH; VECTOR_3]);;

(* The quadratic part of the E block applied to (c, c). *)
let NS_BP_RQE_FORM = prove
 (`!Y0 Y1 cp (c:real^3).
     (ns_bp_qform (ns_bp_rqE Y0 Y1 cp) c c)$1 = &0 /\
     (ns_bp_qform (ns_bp_rqE Y0 Y1 cp) c c)$2 =
       (real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
          (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 3 2) * c$1 pow 2 +
        real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
          (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 4 2) * c$2 pow 2 +
        real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
          (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 5 2) * c$3 pow 2) / cp /\
     (ns_bp_qform (ns_bp_rqE Y0 Y1 cp) c c)$3 =
       (real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
          (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 3 2) * c$1 pow 2 +
        real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
          (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 4 2) * c$2 pow 2 +
        real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
          (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 5 2) * c$3 pow 2) / cp`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[ns_bp_qform; ns_bp_rqE; LAMBDA_BETA; DIMINDEX_3; ARITH; SUM_3] THEN
  REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING);;

(* The three E-moment equations from the Lemma 4.7 form of the E block. *)
let NS_BP_RE_EQNS = prove
 (`!Y0 Y1 lam cp (c:real^3) e dI Q dS dC.
     &0 < Y0 /\ Y0 < Y1 /\ &0 < cp /\
     ns_bp_rME Y0 Y1 lam ** c + ns_bp_qform (ns_bp_rqE Y0 Y1 cp) c c =
       vector[inv(sqrt(&2)) * ((&1 + e pow 2) * dI);
              inv cp * ((&1 + e pow 2) pow 2 * (Q - dS));
              inv cp * ((&1 + e pow 2) pow 2 * dC)]
     ==> inv(&1 + e pow 2) *
           (c$1 * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
                    (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 3 1) +
            c$2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
                    (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 4 1) +
            c$3 * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
                    (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 5 1)) = dI /\
         Q - inv(&1 + e pow 2) pow 2 *
           (c$1 * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
                    (ns_bp_ker Y0 Y1 cp (--(&1 / &2 + lam)) 3 1) +
            c$2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
                    (ns_bp_ker Y0 Y1 cp (--(&1 / &2 + lam)) 4 1) +
            c$3 * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
                    (ns_bp_ker Y0 Y1 cp (--(&1 / &2 + lam)) 5 1)) -
         inv(&1 + e pow 2) pow 2 *
           (c$1 pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
                          (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 3 2) +
            c$2 pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
                          (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 4 2) +
            c$3 pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
                          (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 5 2)) = dS /\
         inv(&1 + e pow 2) pow 2 *
           (c$1 * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
                    (ns_bp_ker Y0 Y1 cp (--(&3 / &2 + lam)) 3 1) +
            c$2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
                    (ns_bp_ker Y0 Y1 cp (--(&3 / &2 + lam)) 4 1) +
            c$3 * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
                    (ns_bp_ker Y0 Y1 cp (--(&3 / &2 + lam)) 5 1)) +
         inv(&1 + e pow 2) pow 2 *
           (c$1 pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3])
                          (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 3 2) +
            c$2 pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4])
                          (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 4 2) +
            c$3 pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5])
                          (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 5 2)) = dC`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun i ->
    MP_TAC(AP_THM (AP_TERM `(\(v:real^3) (k:num). v$k)` th) i)) [`1`; `2`; `3`]) THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; NS_BP_RME_MUL; NS_BP_RQE_FORM; VECTOR_3] THEN
  ASM_SIMP_TAC[NS_BP_KER_INT_C; ARITH] THEN
  SUBGOAL_THEN `~(sqrt(&2) = &0) /\ ~(cp = &0) /\ ~(&1 + e pow 2 = &0)` MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_BP_SCALE_LE = prove
 (`!a b E. &0 <= a /\ &0 <= E /\ b <= &12 ==> a * (b * E) <= &12 * a * E`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&12 * a * E = a * (&12 * E)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[]);;

let NS_BP_EBOUNDS = prove
 (`!e. abs e <= &1 ==> abs(&1 + e pow 2) <= &2 /\ abs((&1 + e pow 2) pow 2) <= &4 /\
                       abs(&2 * e) <= &2 /\ abs(&4 * e * (&1 + e pow 2)) <= &8`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= e pow 2 /\ e pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(&1 + e pow 2) <= &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_POW] THEN
    SUBGOAL_THEN `&4 = &2 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `&8 = &4 * &1 * &2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

(* Weighted d-functions: (1 + e^2) f and (1 + e^2)^2 f with their derivatives. *)
let NS_BP_W1_BOUND = prove
 (`!k (f:real->real) f' e E.
     ((\x. f x) has_real_derivative f') (atreal e) /\ abs e <= &1 /\ abs(f e) <= E /\ abs f' <= E
     ==> ((\x. k * ((&1 + x pow 2) * f x)) has_real_derivative
          k * (&2 * e * f e + (&1 + e pow 2) * f')) (atreal e) /\
         abs(k * ((&1 + e pow 2) * f e)) <= &12 * abs k * E /\
         abs(k * (&2 * e * f e + (&1 + e pow 2) * f')) <= &12 * abs k * E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_BP_EBOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
   [MP_TAC(SPEC `f':real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(NS_BP_RDERIV [ASSUME `((\x. (f:real->real) x) has_real_derivative f') (atreal e)`]
             `\x. k * ((&1 + x pow 2) * (f:real->real) x)` `e:real`) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH; REAL_POW_1] THEN CONV_TAC REAL_RING;
    REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs k * (&2 * E)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC NS_BP_SCALE_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs k * (&4 * E)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC(REAL_ARITH `abs a <= &2 * E /\ abs b <= &2 * E ==> abs(a + b) <= &4 * E`) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_ASSOC] THEN ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
      MATCH_MP_TAC NS_BP_SCALE_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC]]);;

let NS_BP_W2_BOUND = prove
 (`!k (f:real->real) f' e E.
     ((\x. f x) has_real_derivative f') (atreal e) /\ abs e <= &1 /\ abs(f e) <= E /\ abs f' <= E
     ==> ((\x. k * ((&1 + x pow 2) pow 2 * f x)) has_real_derivative
          k * (&4 * e * (&1 + e pow 2) * f e + (&1 + e pow 2) pow 2 * f')) (atreal e) /\
         abs(k * ((&1 + e pow 2) pow 2 * f e)) <= &12 * abs k * E /\
         abs(k * (&4 * e * (&1 + e pow 2) * f e + (&1 + e pow 2) pow 2 * f')) <=
           &12 * abs k * E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_BP_EBOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
   [MP_TAC(SPEC `f':real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(NS_BP_RDERIV [ASSUME `((\x. (f:real->real) x) has_real_derivative f') (atreal e)`]
             `\x. k * ((&1 + x pow 2) pow 2 * (f:real->real) x)` `e:real`) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH; REAL_POW_1] THEN CONV_TAC REAL_RING;
    REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs k * (&4 * E)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS; GSYM REAL_ABS_POW];
      MATCH_MP_TAC NS_BP_SCALE_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs k * (&12 * E)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC(REAL_ARITH `abs a <= &8 * E /\ abs b <= &4 * E ==> abs(a + b) <= &12 * E`) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_ASSOC] THEN ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS; GSYM REAL_MUL_ASSOC];
        ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
      MATCH_MP_TAC NS_BP_SCALE_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC]]);;

(* The U-solution shape k1 f + k2 (1 + e^2) g. *)
let NS_BP_LIN_BOUND = prove
 (`!k1 k2 (f:real->real) (g:real->real) f' g' e E.
     ((\x. f x) has_real_derivative f') (atreal e) /\
     ((\x. g x) has_real_derivative g') (atreal e) /\
     abs e <= &1 /\ abs(f e) <= E /\ abs(g e) <= E /\ abs f' <= E /\ abs g' <= E
     ==> ((\x. k1 * f x + k2 * ((&1 + x pow 2) * g x)) has_real_derivative
          k1 * f' + k2 * (&2 * e * g e + (&1 + e pow 2) * g')) (atreal e) /\
         abs(k1 * f e + k2 * ((&1 + e pow 2) * g e)) <= (abs k1 + &12 * abs k2) * E /\
         abs(k1 * f' + k2 * (&2 * e * g e + (&1 + e pow 2) * g')) <= (abs k1 + &12 * abs k2) * E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k2:real`; `g:real->real`; `g':real`; `e:real`; `E:real`] NS_BP_W1_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(k1 * (f:real->real) e) <= abs k1 * E /\ abs(k1 * f') <= abs k1 * E` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[ETA_AX]);
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_BP_ABS_MUL_SMALL = prove
 (`!u v A. A <= &1 /\ abs u <= A /\ abs v <= A ==> abs(u * v) <= A`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= A` ASSUME_TAC THENL
   [MP_TAC(SPEC `u:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A * A` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[]]);;

let NS_BP_ABS_MUL_CONST = prove
 (`!u s A. abs u <= A ==> abs(u * s) <= abs s * A`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[REAL_ABS_POS]);;

(* The quadratic U part of the S equation minus dS. *)
let NS_BP_QD_BOUND = prove
 (`!(a1:real->real) (a2:real->real) (dS:real->real) a1' a2' dS' s1 s2 e A E.
     ((\x. a1 x) has_real_derivative a1') (atreal e) /\
     ((\x. a2 x) has_real_derivative a2') (atreal e) /\
     ((\x. dS x) has_real_derivative dS') (atreal e) /\
     abs(a1 e) <= A /\ abs(a2 e) <= A /\ abs a1' <= A /\ abs a2' <= A /\ A <= &1 /\
     abs(dS e) <= E /\ abs dS' <= E
     ==> ((\x. (a1 x pow 2 * s1 + a2 x pow 2 * s2) - dS x) has_real_derivative
          (&2 * a1 e * a1' * s1 + &2 * a2 e * a2' * s2) - dS') (atreal e) /\
         abs((a1 e pow 2 * s1 + a2 e pow 2 * s2) - dS e) <= &2 * (abs s1 + abs s2) * A + E /\
         abs((&2 * a1 e * a1' * s1 + &2 * a2 e * a2' * s2) - dS') <=
           &2 * (abs s1 + abs s2) * A + E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= A` ASSUME_TAC THENL
   [MP_TAC(SPEC `a1':real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs((a1:real->real) e pow 2 * s1) <= abs s1 * A /\
                abs((a2:real->real) e pow 2 * s2) <= abs s2 * A /\
                abs(((a1:real->real) e * a1') * s1) <= abs s1 * A /\
                abs(((a2:real->real) e * a2') * s2) <= abs s2 * A`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_BP_ABS_MUL_CONST THEN
    MATCH_MP_TAC NS_BP_ABS_MUL_SMALL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs s1 * A /\ &0 <= abs s2 * A` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(NS_BP_RDERIV
      [ASSUME `((\x. (a1:real->real) x) has_real_derivative a1') (atreal e)`;
       ASSUME `((\x. (a2:real->real) x) has_real_derivative a2') (atreal e)`;
       ASSUME `((\x. (dS:real->real) x) has_real_derivative dS') (atreal e)`]
      `\x. ((a1:real->real) x pow 2 * s1 + (a2:real->real) x pow 2 * s2) - (dS:real->real) x`
      `e:real`) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH; REAL_POW_1] THEN CONV_TAC REAL_RING;
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&2 * (a1:real->real) e * a1' * s1 = &2 * ((a1 e * a1') * s1) /\
                  &2 * (a2:real->real) e * a2' * s2 = &2 * ((a2 e * a2') * s2)`
      (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;


let NS_BP_CA_LE = prove
 (`!a b c d eps. &0 <= eps
     ==> (abs a + &12 * abs b) * eps <= (abs a + &12 * abs b + abs c + &12 * abs d) * eps /\
         (abs c + &12 * abs d) * eps <= (abs a + &12 * abs b + abs c + &12 * abs d) * eps`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_BP_K12_LE = prove
 (`!a E C. abs a <= &1 /\ &12 <= C /\ &0 <= E ==> &12 * abs a * E <= C * E`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&12 * E` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `&12 * a * E = &12 * (a * E)`] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]);;

let NS_BP_INV_SQRT2_LE1 = prove
 (`abs(inv(sqrt(&2))) <= &1`,
  REWRITE_TAC[REAL_ABS_INV] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
  SUBGOAL_THEN `&1 <= sqrt(&2)` MP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_BP_REPLICATE_1 = prove
 (`!x:A. REPLICATE 1 x = [x]`,
  REWRITE_TAC[num_CONV `1`; REPLICATE]);;

(* Smoothness of lifted real expressions built from smooth atoms. *)
let NS_BP_SL_TAC3 =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_BP_SL_ADD ORELSE MATCH_MP_TAC NS_BP_SL_SUB ORELSE
          MATCH_MP_TAC NS_BP_SL_MUL ORELSE MATCH_MP_TAC NS_BP_SL_NEG ORELSE
          MATCH_MP_TAC NS_BP_SL_POW ORELSE MATCH_MP_TAC NS_BP_SL_DIV) THEN REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[NS_BP_SL_CONST];;

(* The U block solved by Cramer's rule. *)
let NS_BP_U_ALG = prove
 (`!m11 m12 m21 m22 Dl dM dJ e.
     m11 * m22 - m12 * m21 = Dl /\ ~(Dl = &0)
     ==> (m22 / Dl * dM + --m12 / Dl * ((&1 + e pow 2) * dJ)) * m11 +
         (--m21 / Dl * dM + m11 / Dl * ((&1 + e pow 2) * dJ)) * m12 = dM /\
         inv(&1 + e pow 2) *
         ((m22 / Dl * dM + --m12 / Dl * ((&1 + e pow 2) * dJ)) * m21 +
          (--m21 / Dl * dM + m11 / Dl * ((&1 + e pow 2) * dJ)) * m22) = dJ`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&1 + e pow 2 = &0)` MP_TAC THENL
   [MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`m11 * m22 - m12 * m21 = Dl`; `~(Dl = &0)`] THEN
  CONV_TAC REAL_FIELD);;

let NS_BP_CE_LE = prove
 (`!CA C47 CR eps. &0 <= CA /\ &0 <= C47 /\ &0 <= CR /\ &0 <= eps
     ==> CA * eps <= (CA + C47 * CR) * eps /\ C47 * (CR * eps) <= (CA + C47 * CR) * eps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= CA * eps /\ &0 <= C47 * CR * eps` MP_TAC THENL
   [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
    REAL_ARITH_TAC]);;

(* The repair system solved: the U block by Cramer's rule, the E block by   *)
(* Lemma 4.7 (k = 1); the solutions are smooth near [-1,1], bounded with    *)
(* their derivatives by CE eps, and satisfy the five moment equations.      *)
let NS_BP_REP_SOLVE = prove
 (`!Y0 Y1 lam cp. &0 < Y0 /\ Y0 < Y1 /\ &0 < lam /\ &0 < cp
  ==> ?dl0 CE. &0 < dl0 /\ &0 <= CE /\
       !dM dI dJ dS dC dM' dI' dJ' dS' dC' O eps.
         open O /\ (!e. abs e <= &1 ==> lift e IN O) /\
         smooth_map_on O (\t. lift(dM(drop t))) /\
         smooth_map_on O (\t. lift(dI(drop t))) /\
         smooth_map_on O (\t. lift(dJ(drop t))) /\
         smooth_map_on O (\t. lift(dS(drop t))) /\
         smooth_map_on O (\t. lift(dC(drop t))) /\
         (!e. abs e <= &1
              ==> (dM has_real_derivative dM' e) (atreal e) /\
                  (dI has_real_derivative dI' e) (atreal e) /\
                  (dJ has_real_derivative dJ' e) (atreal e) /\
                  (dS has_real_derivative dS' e) (atreal e) /\
                  (dC has_real_derivative dC' e) (atreal e) /\
                  abs(dM e) <= eps /\
                  abs(dI e) <= eps /\
                  abs(dJ e) <= eps /\
                  abs(dS e) <= eps /\
                  abs(dC e) <= eps /\
                  abs(dM' e) <= eps /\
                  abs(dI' e) <= eps /\
                  abs(dJ' e) <= eps /\
                  abs(dS' e) <= eps /\
                  abs(dC' e) <= eps) /\
         &0 <= eps /\ eps <= dl0
         ==> ?a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' O2.
               open O2 /\ (!e. abs e <= &1 ==> lift e IN O2) /\
               smooth_map_on O2 (\t. lift(a1(drop t))) /\
               smooth_map_on O2 (\t. lift(a2(drop t))) /\
               smooth_map_on O2 (\t. lift(y1(drop t))) /\
               smooth_map_on O2 (\t. lift(y2(drop t))) /\
               smooth_map_on O2 (\t. lift(y3(drop t))) /\
               (!e. abs e <= &1
                    ==> (a1 has_real_derivative a1' e) (atreal e) /\
                        (a2 has_real_derivative a2' e) (atreal e) /\
                        (y1 has_real_derivative y1' e) (atreal e) /\
                        (y2 has_real_derivative y2' e) (atreal e) /\
                        (y3 has_real_derivative y3' e) (atreal e) /\
                        abs(a1 e) <= CE * eps /\
                        abs(a2 e) <= CE * eps /\
                        abs(y1 e) <= CE * eps /\
                        abs(y2 e) <= CE * eps /\
                        abs(y3 e) <= CE * eps /\
                        abs(a1' e) <= CE * eps /\
                        abs(a2' e) <= CE * eps /\
                        abs(y1' e) <= CE * eps /\
                        abs(y2' e) <= CE * eps /\
                        abs(y3' e) <= CE * eps /\
                        a1 e * real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1]) (ns_bp_ker Y0 Y1 (&1) (&0) 1 1) + a2 e * real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2]) (ns_bp_ker Y0 Y1 (&1) (&0) 2 1) = dM e /\
                        inv(&1 + e pow 2) * (y1 e * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3]) (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 3 1) + y2 e * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4]) (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 4 1) + y3 e * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5]) (ns_bp_ker Y0 Y1 (sqrt(&2)) (&1 / &2) 5 1)) = dI e /\
                        inv(&1 + e pow 2) * (a1 e * real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1]) (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 1 1) + a2 e * real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2]) (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 2 1)) = dJ e /\
                        (a1 e pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1]) (ns_bp_ker Y0 Y1 (&1) (&0) 1 2) + a2 e pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2]) (ns_bp_ker Y0 Y1 (&1) (&0) 2 2)) - inv(&1 + e pow 2) pow 2 * (y1 e * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3]) (ns_bp_ker Y0 Y1 (cp) (--(&1 / &2 + lam)) 3 1) + y2 e * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4]) (ns_bp_ker Y0 Y1 (cp) (--(&1 / &2 + lam)) 4 1) + y3 e * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5]) (ns_bp_ker Y0 Y1 (cp) (--(&1 / &2 + lam)) 5 1)) - inv(&1 + e pow 2) pow 2 * (y1 e pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3]) (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 3 2) + y2 e pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4]) (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 4 2) + y3 e pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5]) (ns_bp_ker Y0 Y1 (&1 / &2) (&0) 5 2)) = dS e /\
                        inv(&1 + e pow 2) pow 2 * (y1 e * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3]) (ns_bp_ker Y0 Y1 (cp) (--(&3 / &2 + lam)) 3 1) + y2 e * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4]) (ns_bp_ker Y0 Y1 (cp) (--(&3 / &2 + lam)) 4 1) + y3 e * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5]) (ns_bp_ker Y0 Y1 (cp) (--(&3 / &2 + lam)) 5 1)) + inv(&1 + e pow 2) pow 2 * (y1 e pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 3,ns_bp_rhi Y0 Y1 3]) (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 3 2) + y2 e pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 4,ns_bp_rhi Y0 Y1 4]) (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 4 2) + y3 e pow 2 * real_integral (real_interval[ns_bp_rlo Y0 Y1 5,ns_bp_rhi Y0 Y1 5]) (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) 5 2)) = dC e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `lam:real`; `cp:real`] NS_BP_RU_DET) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m11 = real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
                      (ns_bp_ker Y0 Y1 (&1) (&0) 1 1)` THEN
  ABBREV_TAC `m12 = real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
                      (ns_bp_ker Y0 Y1 (&1) (&0) 2 1)` THEN
  ABBREV_TAC `m21 = real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
                      (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 1 1)` THEN
  ABBREV_TAC `m22 = real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
                      (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 2 1)` THEN
  ABBREV_TAC `s1 = real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
                      (ns_bp_ker Y0 Y1 (&1) (&0) 1 2)` THEN
  ABBREV_TAC `s2 = real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
                      (ns_bp_ker Y0 Y1 (&1) (&0) 2 2)` THEN
  ABBREV_TAC `Dl = m11 * m22 - m12 * m21` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. ns_bp_rME Y0 Y1 lam`; `\t:real^1. ns_bp_rqE Y0 Y1 cp`; `1`]
                NS_LEMMA_4_7) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_MAP_ON_CONST];
      GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC NS_BP_RME_INV THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[DIMINDEX_3] THEN
  DISCH_THEN(X_CHOOSE_THEN `del47:real` (X_CHOOSE_THEN `C47:real` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `CA = abs(m22 / Dl) + &12 * abs(--m12 / Dl) + abs(--m21 / Dl) + &12 * abs(m11 / Dl)` THEN
  ABBREV_TAC `CR = &12 * (&1 + (&2 * (abs s1 + abs s2) * CA + &1) / cp)` THEN
  SUBGOAL_THEN `&0 <= CA /\ &12 <= CR` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["CA"; "CR"] THEN CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &12 <= &12 * (&1 + x)`) THEN
      MATCH_MP_TAC REAL_LE_DIV THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= x + &1`) THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= CR` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `min (del47 / (CR + &1)) (&1 / (CA + &1))` THEN
  EXISTS_TAC `CA + C47 * CR` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`dM:real->real`; `dI:real->real`; `dJ:real->real`; `dS:real->real`;
    `dC:real->real`; `dM':real->real`; `dI':real->real`; `dJ':real->real`; `dS':real->real`;
    `dC':real->real`; `O:real^1->bool`; `eps:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `CR * eps <= del47 /\ CA * eps <= &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `eps <= min (del47 / (CR + &1)) (&1 / (CA + &1))` THEN
    REWRITE_TAC[REAL_LE_MIN] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 <= x ==> &0 < x + &1`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&12 * abs(inv cp) * (&2 * (abs s1 + abs s2) * (CA * eps) + eps) <= CR * eps /\
                &12 * abs(inv(sqrt(&2))) * eps <= CR * eps /\
                eps <= (&2 * (abs s1 + abs s2) * (CA * eps) + eps)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "CR" THEN REWRITE_TAC[REAL_ABS_INV] THEN
      SUBGOAL_THEN `abs cp = cp` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ABS_REFL] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
      REWRITE_TAC[real_div] THEN MP_TAC(ASSUME `&0 <= eps`) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_BP_K12_LE THEN ASM_REWRITE_TAC[NS_BP_INV_SQRT2_LE1];
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> e <= x + e`) THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[REAL_POS] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. abs e <= &1 ==>
     ((\x. (m22 / Dl * (dM:real->real) x + --m12 / Dl * ((&1 + x pow 2) * (dJ:real->real) x))) has_real_derivative (m22 / Dl * (dM':real->real) e + --m12 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e))) (atreal e) /\
     abs (m22 / Dl * (dM:real->real) e + --m12 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) <= CA * eps /\ abs (m22 / Dl * (dM':real->real) e + --m12 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e)) <= CA * eps /\
     ((\x. (--m21 / Dl * (dM:real->real) x + m11 / Dl * ((&1 + x pow 2) * (dJ:real->real) x))) has_real_derivative (--m21 / Dl * (dM':real->real) e + m11 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e))) (atreal e) /\
     abs (--m21 / Dl * (dM:real->real) e + m11 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) <= CA * eps /\ abs (--m21 / Dl * (dM':real->real) e + m11 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e)) <= CA * eps`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `dM':real->real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m22 / Dl`; `--m12 / Dl`; `dM:real->real`; `dJ:real->real`;
                  `(dM':real->real) e`; `(dJ':real->real) e`; `e:real`; `eps:real`] NS_BP_LIN_BOUND) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`--m21 / Dl`; `m11 / Dl`; `dM:real->real`; `dJ:real->real`;
                  `(dM':real->real) e`; `(dJ':real->real) e`; `e:real`; `eps:real`] NS_BP_LIN_BOUND) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`m22 / Dl`; `--m12 / Dl`; `--m21 / Dl`; `m11 / Dl`; `eps:real`] NS_BP_CA_LE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(abs(m22 / Dl) + &12 * abs(--m12 / Dl)) * eps`;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(abs(m22 / Dl) + &12 * abs(--m12 / Dl)) * eps`;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(abs(--m21 / Dl) + &12 * abs(m11 / Dl)) * eps`;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(abs(--m21 / Dl) + &12 * abs(m11 / Dl)) * eps`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. abs e <= &1 ==>
     ((\x. (inv(sqrt(&2)) * ((&1 + x pow 2) * (dI:real->real) x))) has_real_derivative (inv(sqrt(&2)) * (&2 * e * (dI:real->real) e + (&1 + e pow 2) * (dI':real->real) e))) (atreal e) /\
     abs (inv(sqrt(&2)) * ((&1 + e pow 2) * (dI:real->real) e)) <= CR * eps /\ abs (inv(sqrt(&2)) * (&2 * e * (dI:real->real) e + (&1 + e pow 2) * (dI':real->real) e)) <= CR * eps /\
     ((\x. (inv cp * ((&1 + x pow 2) pow 2 * (((m22 / Dl * (dM:real->real) x + --m12 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) x + m11 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s2) - (dS:real->real) x)))) has_real_derivative (inv cp * (&4 * e * (&1 + e pow 2) * (((m22 / Dl * (dM:real->real) e + --m12 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) e + m11 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s2) - (dS:real->real) e) + (&1 + e pow 2) pow 2 * ((&2 * (m22 / Dl * (dM:real->real) e + --m12 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) * (m22 / Dl * (dM':real->real) e + --m12 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e)) * s1 + &2 * (--m21 / Dl * (dM:real->real) e + m11 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) * (--m21 / Dl * (dM':real->real) e + m11 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e)) * s2) - (dS':real->real) e)))) (atreal e) /\
     abs (inv cp * ((&1 + e pow 2) pow 2 * (((m22 / Dl * (dM:real->real) e + --m12 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) e + m11 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s2) - (dS:real->real) e))) <= CR * eps /\ abs (inv cp * (&4 * e * (&1 + e pow 2) * (((m22 / Dl * (dM:real->real) e + --m12 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) e + m11 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s2) - (dS:real->real) e) + (&1 + e pow 2) pow 2 * ((&2 * (m22 / Dl * (dM:real->real) e + --m12 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) * (m22 / Dl * (dM':real->real) e + --m12 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e)) * s1 + &2 * (--m21 / Dl * (dM:real->real) e + m11 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) * (--m21 / Dl * (dM':real->real) e + m11 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e)) * s2) - (dS':real->real) e))) <= CR * eps /\
     ((\x. (inv cp * ((&1 + x pow 2) pow 2 * (dC:real->real) x))) has_real_derivative (inv cp * (&4 * e * (&1 + e pow 2) * (dC:real->real) e + (&1 + e pow 2) pow 2 * (dC':real->real) e))) (atreal e) /\
     abs (inv cp * ((&1 + e pow 2) pow 2 * (dC:real->real) e)) <= CR * eps /\ abs (inv cp * (&4 * e * (&1 + e pow 2) * (dC:real->real) e + (&1 + e pow 2) pow 2 * (dC':real->real) e)) <= CR * eps`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `dM':real->real`)) (concl th) &&
      not (can (find_term (aconv `CA:real`)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `CA:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs((dC:real->real) e) <= (&2 * (abs s1 + abs s2) * (CA * eps) + eps) /\ abs((dC':real->real) e) <= (&2 * (abs s1 + abs s2) * (CA * eps) + eps)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `eps:real` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`inv(sqrt(&2))`; `dI:real->real`; `(dI':real->real) e`; `e:real`; `eps:real`]
                 NS_BP_W1_BOUND) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`inv cp`; `dC:real->real`; `(dC':real->real) e`; `e:real`; `(&2 * (abs s1 + abs s2) * (CA * eps) + eps)`]
                 NS_BP_W2_BOUND) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`(\x. (m22 / Dl * (dM:real->real) x + --m12 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)))`; `(\x. (--m21 / Dl * (dM:real->real) x + m11 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)))`; `dS:real->real`; `(m22 / Dl * (dM':real->real) e + --m12 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e))`; `(--m21 / Dl * (dM':real->real) e + m11 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e))`; `(dS':real->real) e`;
                  `s1:real`; `s2:real`; `e:real`; `CA * eps`; `eps:real`] NS_BP_QD_BOUND) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`inv cp`; `(\x. (((m22 / Dl * (dM:real->real) x + --m12 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) x + m11 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s2) - (dS:real->real) x))`; `((&2 * (m22 / Dl * (dM:real->real) e + --m12 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) * (m22 / Dl * (dM':real->real) e + --m12 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e)) * s1 + &2 * (--m21 / Dl * (dM:real->real) e + m11 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) * (--m21 / Dl * (dM':real->real) e + m11 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e)) * s2) - (dS':real->real) e)`; `e:real`; `(&2 * (abs s1 + abs s2) * (CA * eps) + eps)`] NS_BP_W2_BOUND) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&12 * abs(inv(sqrt(&2))) * eps`;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&12 * abs(inv(sqrt(&2))) * eps`;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&12 * abs(inv cp) * (&2 * (abs s1 + abs s2) * (CA * eps) + eps)`;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&12 * abs(inv cp) * (&2 * (abs s1 + abs s2) * (CA * eps) + eps)`;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&12 * abs(inv cp) * (&2 * (abs s1 + abs s2) * (CA * eps) + eps)`;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&12 * abs(inv cp) * (&2 * (abs s1 + abs s2) * (CA * eps) + eps)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on O (\t:real^1. lift(drop t))` ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `!e. abs e <= &1
                ==> (\t:real^1. vector[(\x. (inv(sqrt(&2)) * ((&1 + x pow 2) * (dI:real->real) x))) (drop t); (\x. (inv cp * ((&1 + x pow 2) pow 2 * (((m22 / Dl * (dM:real->real) x + --m12 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) x + m11 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s2) - (dS:real->real) x)))) (drop t); (\x. (inv cp * ((&1 + x pow 2) pow 2 * (dC:real->real) x))) (drop t)]:real^3) (lift e) = vector[(inv(sqrt(&2)) * ((&1 + e pow 2) * (dI:real->real) e)); (inv cp * ((&1 + e pow 2) pow 2 * (((m22 / Dl * (dM:real->real) e + --m12 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) e + m11 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s2) - (dS:real->real) e))); (inv cp * ((&1 + e pow 2) pow 2 * (dC:real->real) e))] /\
                    partial_derivative 1 (\t:real^1. vector[(\x. (inv(sqrt(&2)) * ((&1 + x pow 2) * (dI:real->real) x))) (drop t); (\x. (inv cp * ((&1 + x pow 2) pow 2 * (((m22 / Dl * (dM:real->real) x + --m12 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) x + m11 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s2) - (dS:real->real) x)))) (drop t); (\x. (inv cp * ((&1 + x pow 2) pow 2 * (dC:real->real) x))) (drop t)]:real^3) (lift e) = vector[(inv(sqrt(&2)) * (&2 * e * (dI:real->real) e + (&1 + e pow 2) * (dI':real->real) e)); (inv cp * (&4 * e * (&1 + e pow 2) * (((m22 / Dl * (dM:real->real) e + --m12 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) e + m11 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s2) - (dS:real->real) e) + (&1 + e pow 2) pow 2 * ((&2 * (m22 / Dl * (dM:real->real) e + --m12 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) * (m22 / Dl * (dM':real->real) e + --m12 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e)) * s1 + &2 * (--m21 / Dl * (dM:real->real) e + m11 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) * (--m21 / Dl * (dM':real->real) e + m11 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e)) * s2) - (dS':real->real) e))); (inv cp * (&4 * e * (&1 + e pow 2) * (dC:real->real) e + (&1 + e pow 2) pow 2 * (dC':real->real) e))]`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[LIFT_DROP];
      MATCH_MP_TAC NS_BP_R1_VEC3 THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `CR:real`)) (concl th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(\t:real^1. vector[(\x. (inv(sqrt(&2)) * ((&1 + x pow 2) * (dI:real->real) x))) (drop t); (\x. (inv cp * ((&1 + x pow 2) pow 2 * (((m22 / Dl * (dM:real->real) x + --m12 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) x + m11 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s2) - (dS:real->real) x)))) (drop t); (\x. (inv cp * ((&1 + x pow 2) pow 2 * (dC:real->real) x))) (drop t)]:real^3)`; `CR * eps`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `del47:real`)) (concl th))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_BP_R1_VEC3_SMOOTH THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN NS_BP_SL_TAC3;
      MAP_EVERY X_GEN_TAC [`r:num`; `e:real`; `i:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `partial_derivative:num->(real^1->real^3)->real^1->real^3`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `CR:real`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(r = 0 \/ r = 1) /\ (i = 1 \/ i = 2 \/ i = 3)` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`r <= 1`; `1 <= i`; `i <= 3`] THEN ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST1_TAC)
                                 (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
      ASM_REWRITE_TAC[REPLICATE; NS_BP_REPLICATE_1; iterated_partial; VECTOR_3];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real^1->real^3` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `Oc:real^1->bool` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`CA:real`; `C47:real`; `CR:real`; `eps:real`] NS_BP_CE_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`(\x. (m22 / Dl * (dM:real->real) x + --m12 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)))`; `(\x. (--m21 / Dl * (dM:real->real) x + m11 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)))`; `\s. (c:real^1->real^3)(lift s)$1`; `\s. (c:real^1->real^3)(lift s)$2`; `\s. (c:real^1->real^3)(lift s)$3`; `(\x. (m22 / Dl * (dM':real->real) x + --m12 / Dl * (&2 * x * (dJ:real->real) x + (&1 + x pow 2) * (dJ':real->real) x)))`; `(\x. (--m21 / Dl * (dM':real->real) x + m11 / Dl * (&2 * x * (dJ:real->real) x + (&1 + x pow 2) * (dJ':real->real) x)))`; `\s. (partial_derivative 1 (c:real^1->real^3) (lift s))$1`; `\s. (partial_derivative 1 (c:real^1->real^3) (lift s))$2`; `\s. (partial_derivative 1 (c:real^1->real^3) (lift s))$3`; `O INTER (Oc:real^1->bool)`] THEN
  BETA_TAC THEN
  SUBGOAL_THEN `smooth_map_on (O INTER Oc) (c:real^1->real^3)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Oc:real^1->bool` THEN
    ASM_REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `open (O INTER Oc:real^1->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[OPEN_INTER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_INTER] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `O:real^1->bool` THEN
    REWRITE_TAC[INTER_SUBSET] THEN NS_BP_SL_TAC3;
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `O:real^1->bool` THEN
    REWRITE_TAC[INTER_SUBSET] THEN NS_BP_SL_TAC3;
    REWRITE_TAC[LIFT_DROP] THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LIFT_DROP] THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LIFT_DROP] THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `CA:real`)) (concl th) &&
    not (can (find_term (aconv `CR:real`)) (concl th)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (aconv `ns_bp_qform:real^3^3^3->real^3->real^3->real^3`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (aconv `partial_derivative:num->(real^1->real^3)->real^1->real^3`)) (concl th) &&
    not (can (find_term (aconv `C47:real`)) (concl th)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun (r,i) -> MP_TAC(SPECL [r; `e:real`; i] th))
    [(`0`,`1`); (`0`,`2`); (`0`,`3`); (`1`,`1`); (`1`,`2`); (`1`,`3`)]) THEN
  REWRITE_TAC[ARITH; REPLICATE; NS_BP_REPLICATE_1; iterated_partial] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(c:real^1->real^3) differentiable (at (lift e))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `Oc:real^1->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun j -> MP_TAC(ISPECL [`c:real^1->real^3`; `e:real`; j] NS_BP_R1_DERIV))
    [`1`; `2`; `3`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`m11:real`; `m12:real`; `m21:real`; `m22:real`; `Dl:real`;
                `(dM:real->real) e`; `(dJ:real->real) e`; `e:real`] NS_BP_U_ALG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `lam:real`; `cp:real`; `(c:real^1->real^3)(lift e)`;
                `e:real`; `(dI:real->real) e`; `((m22 / Dl * (dM:real->real) e + --m12 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) e + m11 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s2)`; `(dS:real->real) e`; `(dC:real->real) e`]
               NS_BP_RE_EQNS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `CA * eps` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C47 * (CR * eps)` THEN ASM_REWRITE_TAC[] THEN
         NO_TAC]);;


(* Derivative bounds for the five repair bumps (as kernels), and sup bounds  *)
(* for the three E-bump kernels.                                              *)
let NS_BP_REP_KCONSTS = prove
 (`!Y0 Y1. &0 < Y0 /\ Y0 < Y1
   ==> ?rd1 rd2 kd3 kd4 kd5 K.
         &0 <= K /\
         (!x. (ns_bp_rb Y0 Y1 1 has_real_derivative rd1 x) (atreal x)) /\
         (!x. (ns_bp_rb Y0 Y1 2 has_real_derivative rd2 x) (atreal x)) /\
         (!x. (ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 3 1 has_real_derivative kd3 x) (atreal x)) /\
         (!x. (ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 4 1 has_real_derivative kd4 x) (atreal x)) /\
         (!x. (ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 5 1 has_real_derivative kd5 x) (atreal x)) /\
         (!x. abs(rd1 x) <= K /\ abs(rd2 x) <= K /\ abs(kd3 x) <= K /\ abs(kd4 x) <= K /\
              abs(kd5 x) <= K) /\
         (!k x. 3 <= k /\ k <= 5
                ==> abs(ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) k 1 x) <= K)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 5 ==> &0 < ns_bp_rlo Y0 Y1 k /\ ns_bp_rlo Y0 Y1 k < ns_bp_rhi Y0 Y1 k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_BP_RLAYOUT) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. ns_bp_rb Y0 Y1 k = ns_bp_ker Y0 Y1 (&1) (&0) k 1` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; NS_BP_RB_KER]; ALL_TAC] THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `&1`; `&0`; `1`; `1`] NS_BP_KER_DERIV) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `&1`; `&0`; `2`; `1`] NS_BP_KER_DERIV) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `inv(sqrt(&2))`; `--(&1 / &2)`; `3`; `1`] NS_BP_KER_DERIV) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `inv(sqrt(&2))`; `--(&1 / &2)`; `4`; `1`] NS_BP_KER_DERIV) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `inv(sqrt(&2))`; `--(&1 / &2)`; `5`; `1`] NS_BP_KER_DERIV) THEN
  ASM_SIMP_TAC[ARITH; LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `d5:real->real` (X_CHOOSE_THEN `K5:real` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `d4:real->real` (X_CHOOSE_THEN `K4:real` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `d3:real->real` (X_CHOOSE_THEN `K3:real` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real->real` (X_CHOOSE_THEN `K2:real` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real->real` (X_CHOOSE_THEN `K1:real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`d1:real->real`; `d2:real->real`; `d3:real->real`; `d4:real->real`;
                        `d5:real->real`;
                        `K1 + K2 + K3 + K4 + K5 + abs(inv(sqrt(&2))) * (Y0 rpow (--(&1 / &2)) + Y1 rpow (--(&1 / &2)))`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= abs(inv(sqrt(&2))) * (Y0 rpow (--(&1 / &2)) + Y1 rpow (--(&1 / &2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    GEN_TAC THEN
    MAP_EVERY (fun t -> FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th ->
                 is_forall(concl th) && can (find_term (aconv t)) (concl th) &&
                 not (can (find_term (aconv `atreal`)) (concl th)))))
      [`d1:real->real`; `d2:real->real`; `d3:real->real`; `d4:real->real`; `d5:real->real`] THEN
    ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Y0:real`; `Y1:real`; `inv(sqrt(&2))`; `--(&1 / &2)`; `k:num`; `1`; `x:real`]
                 NS_BP_KER_ABS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

(* The difference of two moment maps along the eta-line X = Y. *)
let NS_BP_DFUN1 = prove
 (`!V V1 (mo:real->real->real) (m1:real->real->real) Y.
     open V /\ open V1 /\ smooth_map_on V (ns_bp_mmap mo) /\ smooth_map_on V1 (ns_bp_mmap m1)
     ==> smooth_map_on ({t:real^1 | vector[Y; drop t]:real^2 IN V} INTER
                        {t:real^1 | vector[Y; drop t]:real^2 IN V1})
                       (\t. lift(mo Y (drop t) - m1 Y (drop t))) /\
         (!e. vector[Y; e]:real^2 IN V /\ vector[Y; e]:real^2 IN V1
              ==> ((\s. mo Y s - m1 Y s) has_real_derivative
                   ns_bp_deta mo Y e - ns_bp_deta m1 Y e) (atreal e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `mo:real->real->real`; `Y:real`] NS_BP_SLICE_MMAP) THEN
  MP_TAC(ISPECL [`V1:real^2->bool`; `m1:real->real->real`; `Y:real`] NS_BP_SLICE_MMAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_BP_SL_SUB THEN ASM_SIMP_TAC[OPEN_INTER] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THENL
     [EXISTS_TAC `{t:real^1 | vector[Y; drop t]:real^2 IN V}`;
      EXISTS_TAC `{t:real^1 | vector[Y; drop t]:real^2 IN V1}`] THEN
    ASM_REWRITE_TAC[INTER_SUBSET];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN ASM_SIMP_TAC[]]);;

let NS_BP_C4_LE = prove
 (`!CE eps a b c d. &0 <= CE /\ &0 <= eps /\ &0 <= a /\ &0 <= b /\ &0 <= c /\ &0 <= d
     ==> a * (CE * eps) <= (CE * (a + b + c + d)) * eps /\
         b * (CE * eps) <= (CE * (a + b + c + d)) * eps /\
         c * (CE * eps) <= (CE * (a + b + c + d)) * eps /\
         d * (CE * eps) <= (CE * (a + b + c + d)) * eps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(CE * (a + b + c + d)) * eps = (a + b + c + d) * (CE * eps) /\ &0 <= CE * eps`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_BP_MSMOOTH_SUBSET = prove
 (`!V V' (Fp:real^2->real^1) (U:real^2->real^1).
     ns_bp_msmooth V Fp U /\ V' SUBSET V ==> ns_bp_msmooth V' Fp U`,
  REWRITE_TAC[ns_bp_msmooth] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[]);;

(* All sixteen bounds for the repaired pair at one point, with the explicit *)
(* constant CE (9 + 50 rK + 24 K (Y1 + 1 + lam) / G + 16 Y1 K / H).          *)
let NS_BP_REP_BOUNDS16 = prove
 (`!lam cp A1 B1 Y0 Y1 Va Vb (F1:real^2->real^1) (U1:real^2->real^1) a1 a2 y1 y2 y3
    a1' a2' y1' y2' y3' rd1 rd2 kd3 kd4 kd5 K CE eps X eta.
     &0 < lam /\ &0 < cp /\ &0 < A1 /\ A1 < Y0 /\ Y0 < Y1 /\ Y1 < B1 /\
     ns_bp_rpatch lam cp A1 B1 F1 U1 /\ &0 < X /\ abs eta <= &1 /\
     open Va /\ vector[X;eta] IN Va /\ Va SUBSET {w:real^2 | &0 < w$1} /\
     smooth_map_on Va F1 /\ smooth_map_on Va U1 /\
     smooth_map_on Va (ns_bp_repF Y0 Y1 y1 y2 y3 F1) /\ smooth_map_on Va (ns_bp_repU Y0 Y1 a1 a2 U1) /\
     open Vb /\ vector[X;eta] IN Vb /\ ns_bp_msmooth Vb F1 U1 /\ ns_bp_msmooth Vb (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1) /\
     (!e. abs e <= &1
          ==> (\x. ns_pv U1 x e) real_integrable_on real_interval [&0,X] /\
              (\x. ns_profH F1 x e) real_integrable_on real_interval [&0,X] /\
              (\x. ns_pv U1 x e * ns_profH F1 x e) real_integrable_on real_interval [&0,X] /\
              (\x. ns_pv U1 x e pow 2 - ns_profE F1 x e pow 2 / &2) real_integrable_on
                real_interval [&0,X] /\
              (\x. ns_pv F1 x e pow 2) real_integrable_on real_interval [&0,X]) /\
     (a1 has_real_derivative a1') (atreal eta) /\
     (a2 has_real_derivative a2') (atreal eta) /\
     (y1 has_real_derivative y1') (atreal eta) /\
     (y2 has_real_derivative y2') (atreal eta) /\
     (y3 has_real_derivative y3') (atreal eta) /\
     abs(a1 eta) <= CE * eps /\ abs(a2 eta) <= CE * eps /\ abs(y1 eta) <= CE * eps /\ abs(y2 eta) <= CE * eps /\ abs(y3 eta) <= CE * eps /\ abs a1' <= CE * eps /\ abs a2' <= CE * eps /\ abs y1' <= CE * eps /\ abs y2' <= CE * eps /\ abs y3' <= CE * eps /\
     (!x. (ns_bp_rb Y0 Y1 1 has_real_derivative rd1 x) (atreal x)) /\
     (!x. (ns_bp_rb Y0 Y1 2 has_real_derivative rd2 x) (atreal x)) /\
     (!x. (ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 3 1 has_real_derivative kd3 x) (atreal x)) /\
     (!x. (ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 4 1 has_real_derivative kd4 x) (atreal x)) /\
     (!x. (ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 5 1 has_real_derivative kd5 x) (atreal x)) /\
     (!x. abs(rd1 x) <= K /\ abs(rd2 x) <= K /\ abs(kd3 x) <= K /\ abs(kd4 x) <= K /\
          abs(kd5 x) <= K) /\
     (!k x. 3 <= k /\ k <= 5 ==> abs(ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) k 1 x) <= K) /\
     &0 <= CE /\ &0 <= eps /\ CE * eps <= &1 /\
     &12 * K * (CE * eps) <= (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) /\ &12 * (CE * eps) <= (cp * Y1 rpow (--(&1 / &2 + lam)))
     ==> abs(ns_profE (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta - ns_profE F1 X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_bp_deta (ns_profE (ns_bp_repF Y0 Y1 y1 y2 y3 F1)) X eta - ns_bp_deta (ns_profE F1) X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_pv (ns_bp_repU Y0 Y1 a1 a2 U1) X eta - ns_pv U1 X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_peta (ns_bp_repU Y0 Y1 a1 a2 U1) X eta - ns_peta U1 X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_momM (ns_bp_repU Y0 Y1 a1 a2 U1) X eta - ns_momM U1 X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_momI (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta - ns_momI F1 X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_momJ (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1) X eta - ns_momJ F1 U1 X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_momS (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1) X eta - ns_momS F1 U1 X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_momCp (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta - ns_momCp F1 X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_bp_deta (ns_momM (ns_bp_repU Y0 Y1 a1 a2 U1)) X eta - ns_bp_deta (ns_momM U1) X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_bp_deta (ns_momI (ns_bp_repF Y0 Y1 y1 y2 y3 F1)) X eta - ns_bp_deta (ns_momI F1) X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_bp_deta (ns_momJ (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1)) X eta - ns_bp_deta (ns_momJ F1 U1) X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_bp_deta (ns_momS (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1)) X eta - ns_bp_deta (ns_momS F1 U1) X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_bp_deta (ns_momCp (ns_bp_repF Y0 Y1 y1 y2 y3 F1)) X eta - ns_bp_deta (ns_momCp F1) X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_profa (ns_bp_repF Y0 Y1 y1 y2 y3 F1) X eta - ns_profa F1 X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\
         abs(ns_profbs (ns_bp_repF Y0 Y1 y1 y2 y3 F1) (ns_bp_repU Y0 Y1 a1 a2 U1) X eta - ns_profbs F1 U1 X eta) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= X /\ &0 < Y0 /\ &0 < Y1 /\ &0 <= CE * eps /\ &0 <= Y1 + &1 + lam`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < Y0 /\ &0 < Y1` STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < A1`; `A1 < Y0`; `Y0 < Y1`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MAP_EVERY UNDISCH_TAC [`&0 < Y1`; `&0 < lam`] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `Va:real^2->bool`; `F1:real^2->real^1`; `U1:real^2->real^1`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                `a1':real`; `a2':real`; `y1':real`; `y2':real`; `y3':real`; `X:real`; `eta:real`;
                `CE * eps`] NS_BP_REP_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `Y0:real`; `Y1:real`; `Vb:real^2->bool`;
                `F1:real^2->real^1`; `U1:real^2->real^1`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                `a1':real`; `a2':real`; `y1':real`; `y2':real`; `y3':real`; `X:real`; `eta:real`;
                `CE * eps`] NS_BP_REP_MOMB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `Y0:real`; `Y1:real`; `Va:real^2->bool`;
                `F1:real^2->real^1`; `U1:real^2->real^1`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                `rd1:real->real`; `rd2:real->real`; `kd3:real->real`; `kd4:real->real`;
                `kd5:real->real`; `X:real`; `eta:real`; `CE * eps`; `K:real`] NS_BP_REP_AB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) /\ &0 < (cp * Y1 rpow (--(&1 / &2 + lam))) /\ &0 <= ns_bp_rK cp lam Y0 Y1 /\ &0 <= K`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_INV_EQ; SQRT_POS_LT; REAL_ARITH `&0 < &2`];
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[RPOW_POS_LT];
      MP_TAC(SPECL [`cp:real`; `lam:real`; `Y0:real`; `Y1:real`; `&1`; `&0`; `1`; `1`; `&0`]
                   NS_BP_RK_BOUND) THEN
      ASM_REWRITE_TAC[ARITH; REAL_LE_REFL] THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `&0` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `rd1:real->real`)) (concl th) &&
        not (can (find_term (aconv `atreal`)) (concl th)))) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`CE:real`; `eps:real`; `&9`; `&50 * ns_bp_rK cp lam Y0 Y1`; `&24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam)))`; `&16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam)))`] NS_BP_C4_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC REAL_LE_MUL ORELSE MATCH_MP_TAC REAL_LE_DIV) THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POS; REAL_LE_INV_EQ; SQRT_POS_LE; RPOW_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam)))) * (CE * eps) = &24 * K * (Y1 + &1 + lam) * (CE * eps) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) /\ (&16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam)))) * (CE * eps) = &16 * Y1 * K * (CE * eps) / (cp * Y1 rpow (--(&1 / &2 + lam)))`
  (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&50 * ns_bp_rK cp lam Y0 Y1 * (CE * eps) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps` ASSUME_TAC THENL
   [UNDISCH_TAC `(&50 * ns_bp_rK cp lam Y0 Y1) * (CE * eps) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps` THEN REWRITE_TAC[REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `&3 * (CE * eps) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps /\ &2 * (CE * eps) <= (CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam))))) * eps` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&9 * (CE * eps)` THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(ASSUME `&0 <= CE * eps`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun b -> MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC b THEN ASM_REWRITE_TAC[] THEN NO_TAC)
    [`&3 * (CE * eps)`; `&9 * (CE * eps)`; `&2 * (CE * eps)`; `&50 * ns_bp_rK cp lam Y0 Y1 * (CE * eps)`; `&24 * K * (Y1 + &1 + lam) * (CE * eps) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam)))`; `&16 * Y1 * K * (CE * eps) / (cp * Y1 rpow (--(&1 / &2 + lam)))`]));;


(* ------------------------------------------------------------------------- *)
(* Step 3 of the proof of Theorem 4.6 ((4.42); Lemma 4.7 with the five       *)
(* power weights X^0, X^-lam (U block) and X^(1/2), X^(-1/2-lam),            *)
(* X^(-3/2-lam) (E block); Lean: FiveRowRank.lean exists_five_row_repair,    *)
(* ModulatedCone.Repaired.profileRepair).  On an interval (A1, B1) where     *)
(* the reference pair is U = 0, E = cp f(eta) X^(-1/2-lam), there are        *)
(* Y0 < Y1 inside, a size dl and a constant C such that every smooth pair    *)
(* equal to the reference one beyond A1 whose five cumulative integrals      *)
(* (with eta-derivatives) differ from the reference ones by eps <= dl        *)
(* beyond A1 is repaired by bumps supported in (Y0, Y1): the new pair has    *)
(* the reference integrals beyond Y1, and all its profile quantities (E, U,  *)
(* the integrals, their eta-derivatives, a, bs) move by at most C eps.       *)
(* Proved from Lemma 4.7 and Lemma A.1.  The reference pair is assumed to    *)
(* have integrable integrands on every [0, X] (true for the outer profile of *)
(* Lemma 4.9); without it the cumulative integrals of the reference pair     *)
(* are not determined by the pair beyond A1.                                 *)
(* ------------------------------------------------------------------------- *)

let NS_BP_REPAIR = prove
 (`!lam cp A1 B1 (Fo:real^2->real^1) (Uo:real^2->real^1) V.
     &0 < lam /\ &0 < cp /\ &0 < A1 /\ A1 < B1 /\
     open V /\ {w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET V /\ V SUBSET {w:real^2 | &0 < w$1} /\
     ns_bp_msmooth V Fo Uo /\ (!w. w IN V ==> &0 < drop(Fo w)) /\
     (!X eta. A1 < X /\ X < B1 /\ abs eta <= &1
              ==> ns_pv Uo X eta = &0 /\
                  ns_profE Fo X eta = cp * inv(&1 + eta pow 2) * X rpow (--(&1 / &2 + lam))) /\
     (!X eta. &0 <= X /\ abs eta <= &1
              ==> (\x. ns_pv Uo x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_profH Fo x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv Uo x eta * ns_profH Fo x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv Uo x eta pow 2 - ns_profE Fo x eta pow 2 / &2)
                    real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv Fo x eta pow 2) real_integrable_on real_interval[&0,X])
     ==> ?Y0 Y1 dl C. A1 < Y0 /\ Y0 < Y1 /\ Y1 < B1 /\ &0 < dl /\ &0 <= C /\
           !(F1:real^2->real^1) (U1:real^2->real^1) W d0 eps.
             &0 < d0 /\ open W /\ ns_bp_chalf (--d0) SUBSET W /\
             smooth_map_on W F1 /\ smooth_map_on W U1 /\
             (?V1. open V1 /\ {w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET V1 /\
                   V1 SUBSET {w:real^2 | &0 < w$1} /\ ns_bp_msmooth V1 F1 U1) /\
             (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv F1 X eta) /\
             (!w. A1 < w$1 ==> F1 w = Fo w /\ U1 w = Uo w) /\
             &0 <= eps /\ eps <= dl /\
             (!X eta. A1 <= X /\ abs eta <= &1
                ==> abs(ns_momM U1 X eta - ns_momM Uo X eta) <= eps /\
                    abs(ns_momI F1 X eta - ns_momI Fo X eta) <= eps /\
                    abs(ns_momJ F1 U1 X eta - ns_momJ Fo Uo X eta) <= eps /\
                    abs(ns_momS F1 U1 X eta - ns_momS Fo Uo X eta) <= eps /\
                    abs(ns_momCp F1 X eta - ns_momCp Fo X eta) <= eps /\
                    abs(ns_bp_deta (ns_momM U1) X eta - ns_bp_deta (ns_momM Uo) X eta) <= eps /\
                    abs(ns_bp_deta (ns_momI F1) X eta - ns_bp_deta (ns_momI Fo) X eta) <= eps /\
                    abs(ns_bp_deta (ns_momJ F1 U1) X eta - ns_bp_deta (ns_momJ Fo Uo) X eta) <= eps /\
                    abs(ns_bp_deta (ns_momS F1 U1) X eta - ns_bp_deta (ns_momS Fo Uo) X eta) <= eps /\
                    abs(ns_bp_deta (ns_momCp F1) X eta - ns_bp_deta (ns_momCp Fo) X eta) <= eps)
             ==> ?(F2:real^2->real^1) (U2:real^2->real^1) W2.
                   open W2 /\ ns_bp_chalf (--d0) SUBSET W2 /\
                   smooth_map_on W2 F2 /\ smooth_map_on W2 U2 /\
                   (!w. w$1 <= Y0 \/ Y1 <= w$1 ==> F2 w = F1 w /\ U2 w = U1 w) /\
                   (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv F2 X eta) /\
                   (!X eta. Y1 <= X /\ abs eta <= &1
                      ==> ns_momM U2 X eta = ns_momM Uo X eta /\
                          ns_momI F2 X eta = ns_momI Fo X eta /\
                          ns_momJ F2 U2 X eta = ns_momJ Fo Uo X eta /\
                          ns_momS F2 U2 X eta = ns_momS Fo Uo X eta /\
                          ns_momCp F2 X eta = ns_momCp Fo X eta) /\
                   (!X eta. &0 < X /\ abs eta <= &1
                      ==> abs(ns_profE F2 X eta - ns_profE F1 X eta) <= C * eps /\
                          abs(ns_bp_deta (ns_profE F2) X eta - ns_bp_deta (ns_profE F1) X eta) <= C * eps /\
                          abs(ns_pv U2 X eta - ns_pv U1 X eta) <= C * eps /\
                          abs(ns_peta U2 X eta - ns_peta U1 X eta) <= C * eps /\
                          abs(ns_momM U2 X eta - ns_momM U1 X eta) <= C * eps /\
                          abs(ns_momI F2 X eta - ns_momI F1 X eta) <= C * eps /\
                          abs(ns_momJ F2 U2 X eta - ns_momJ F1 U1 X eta) <= C * eps /\
                          abs(ns_momS F2 U2 X eta - ns_momS F1 U1 X eta) <= C * eps /\
                          abs(ns_momCp F2 X eta - ns_momCp F1 X eta) <= C * eps /\
                          abs(ns_bp_deta (ns_momM U2) X eta - ns_bp_deta (ns_momM U1) X eta) <= C * eps /\
                          abs(ns_bp_deta (ns_momI F2) X eta - ns_bp_deta (ns_momI F1) X eta) <= C * eps /\
                          abs(ns_bp_deta (ns_momJ F2 U2) X eta - ns_bp_deta (ns_momJ F1 U1) X eta) <= C * eps /\
                          abs(ns_bp_deta (ns_momS F2 U2) X eta - ns_bp_deta (ns_momS F1 U1) X eta) <= C * eps /\
                          abs(ns_bp_deta (ns_momCp F2) X eta - ns_bp_deta (ns_momCp F1) X eta) <= C * eps /\
                          abs(ns_profa F2 X eta - ns_profa F1 X eta) <= C * eps /\
                          abs(ns_profbs F2 U2 X eta - ns_profbs F1 U1 X eta) <= C * eps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Y0 = (&2 * A1 + B1) / &3` THEN ABBREV_TAC `Y1 = (A1 + &2 * B1) / &3` THEN
  SUBGOAL_THEN `A1 < Y0 /\ Y0 < Y1 /\ Y1 < B1 /\ &0 < Y0 /\ &0 < Y1` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Y0"; "Y1"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `lam:real`; `cp:real`] NS_BP_REP_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl0:real` (X_CHOOSE_THEN `CE:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`] NS_BP_REP_KCONSTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rd1:real->real` (X_CHOOSE_THEN `rd2:real->real`
    (X_CHOOSE_THEN `kd3:real->real` (X_CHOOSE_THEN `kd4:real->real`
    (X_CHOOSE_THEN `kd5:real->real` (X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `&0 < (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) /\ &0 < (cp * Y1 rpow (--(&1 / &2 + lam))) /\ &0 <= ns_bp_rK cp lam Y0 Y1 /\ &0 <= Y1 + &1 + lam`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_INV_EQ; SQRT_POS_LT; REAL_ARITH `&0 < &2`];
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[RPOW_POS_LT];
      MP_TAC(SPECL [`cp:real`; `lam:real`; `Y0:real`; `Y1:real`; `&1`; `&0`; `1`; `1`; `&0`]
                   NS_BP_RK_BOUND) THEN
      ASM_REWRITE_TAC[ARITH; REAL_LE_REFL] THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`Y0:real`; `Y1:real`; `(min dl0 (min (&1 / (CE + &1)) (min ((cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) / (&12 * (K + &1) * (CE + &1))) ((cp * Y1 rpow (--(&1 / &2 + lam))) / (&12 * (CE + &1))))))`; `(CE * (&9 + &50 * ns_bp_rK cp lam Y0 Y1 + &24 * K * (Y1 + &1 + lam) / (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) + &16 * Y1 * K / (cp * Y1 rpow (--(&1 / &2 + lam)))))`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LT_DIV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
    REPEAT((MATCH_MP_TAC REAL_LE_MUL ORELSE MATCH_MP_TAC REAL_LE_DIV) THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POS; REAL_LE_INV_EQ; SQRT_POS_LE; RPOW_POS_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`F1:real^2->real^1`; `U1:real^2->real^1`; `W:real^2->bool`; `d0:real`;
                       `eps:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `eps <= dl0 /\ CE * eps <= &1 /\ &12 * K * (CE * eps) <= (cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) /\
                &12 * (CE * eps) <= (cp * Y1 rpow (--(&1 / &2 + lam))) /\ &0 <= CE * eps` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `eps <= (min dl0 (min (&1 / (CE + &1)) (min ((cp * inv(sqrt(&2)) * Y1 rpow (--(&1 + lam))) / (&12 * (K + &1) * (CE + &1))) ((cp * Y1 rpow (--(&1 / &2 + lam))) / (&12 * (CE + &1))))))` THEN REWRITE_TAC[REAL_LE_MIN] THEN
    SUBGOAL_THEN `&0 < CE + &1 /\ &0 < &12 * (K + &1) * (CE + &1) /\ &0 < &12 * (CE + &1)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= eps * K /\ &0 <= eps * CE /\ &0 <= eps * K * CE` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `CE * eps < (cp * Y1 rpow (--(&1 / &2 + lam)))` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_rpatch lam cp A1 B1 (F1:real^2->real^1) (U1:real^2->real^1)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_rpatch] THEN MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(F1:real^2->real^1)(vector[X;eta]) = (Fo:real^2->real^1)(vector[X;eta]) /\
                  (U1:real^2->real^1)(vector[X;eta]) = (Uo:real^2->real^1)(vector[X;eta])`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `A1 < (w:real^2)$1`)) (concl th))) THEN
      ASM_REWRITE_TAC[VECTOR_2];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `cp:real`)) (concl th) &&
      can (find_term (aconv `ns_pv (Uo:real^2->real^1)`)) (concl th))) THEN
    ASM_REWRITE_TAC[ns_pv; ns_profE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X e. &0 <= X /\ abs e <= &1
          ==> (\x. ns_pv (U1:real^2->real^1) x e) real_integrable_on real_interval [&0,X] /\
              (\x. ns_profH (F1:real^2->real^1) x e) real_integrable_on real_interval [&0,X] /\
              (\x. ns_pv U1 x e * ns_profH F1 x e) real_integrable_on real_interval [&0,X] /\
              (\x. ns_pv U1 x e pow 2 - ns_profE F1 x e pow 2 / &2) real_integrable_on
                real_interval [&0,X] /\
              (\x. ns_pv F1 x e pow 2) real_integrable_on real_interval [&0,X]`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_BP_INTEGRANDS_INTEGRABLE THEN
    EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      can (find_term (aconv `ns_bp_chalf`)) (concl th))) THEN
    REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ASSUME `ns_bp_msmooth V (Fo:real^2->real^1) (Uo:real^2->real^1)`) THEN
  REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_bp_msmooth V1 (F1:real^2->real^1) (U1:real^2->real^1)`) THEN
  REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `V1:real^2->bool`; `ns_momM (Uo:real^2->real^1)`; `ns_momM (U1:real^2->real^1)`; `Y1:real`] NS_BP_DFUN1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `V1:real^2->bool`; `ns_momI (Fo:real^2->real^1)`; `ns_momI (F1:real^2->real^1)`; `Y1:real`] NS_BP_DFUN1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `V1:real^2->bool`; `ns_momJ (Fo:real^2->real^1) (Uo:real^2->real^1)`; `ns_momJ (F1:real^2->real^1) (U1:real^2->real^1)`; `Y1:real`] NS_BP_DFUN1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `V1:real^2->bool`; `ns_momS (Fo:real^2->real^1) (Uo:real^2->real^1)`; `ns_momS (F1:real^2->real^1) (U1:real^2->real^1)`; `Y1:real`] NS_BP_DFUN1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `V1:real^2->bool`; `ns_momCp (Fo:real^2->real^1)`; `ns_momCp (F1:real^2->real^1)`; `Y1:real`] NS_BP_DFUN1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open ({t:real^1 | vector[Y1; drop t]:real^2 IN V} INTER {t:real^1 | vector[Y1; drop t]:real^2 IN V1}) /\ (!e. abs e <= &1 ==> lift e IN ({t:real^1 | vector[Y1; drop t]:real^2 IN V} INTER {t:real^1 | vector[Y1; drop t]:real^2 IN V1}))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`V:real^2->bool`; `ns_momM (Uo:real^2->real^1)`; `Y1:real`] NS_BP_SLICE_MMAP);
        MP_TAC(ISPECL [`V1:real^2->bool`; `ns_momM (U1:real^2->real^1)`; `Y1:real`] NS_BP_SLICE_MMAP)] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM; LIFT_DROP] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `V:real^2->bool`)) (concl th) &&
          can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th)));
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `V1:real^2->bool`)) (concl th) &&
          can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th)))] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`\e:real. ns_momM (Uo:real^2->real^1) Y1 e - ns_momM (U1:real^2->real^1) Y1 e`; `\e:real. ns_momI (Fo:real^2->real^1) Y1 e - ns_momI (F1:real^2->real^1) Y1 e`; `\e:real. ns_momJ (Fo:real^2->real^1) (Uo:real^2->real^1) Y1 e - ns_momJ (F1:real^2->real^1) (U1:real^2->real^1) Y1 e`; `\e:real. ns_momS (Fo:real^2->real^1) (Uo:real^2->real^1) Y1 e - ns_momS (F1:real^2->real^1) (U1:real^2->real^1) Y1 e`; `\e:real. ns_momCp (Fo:real^2->real^1) Y1 e - ns_momCp (F1:real^2->real^1) Y1 e`; `\e:real. ns_bp_deta (ns_momM (Uo:real^2->real^1)) Y1 e - ns_bp_deta (ns_momM (U1:real^2->real^1)) Y1 e`; `\e:real. ns_bp_deta (ns_momI (Fo:real^2->real^1)) Y1 e - ns_bp_deta (ns_momI (F1:real^2->real^1)) Y1 e`; `\e:real. ns_bp_deta (ns_momJ (Fo:real^2->real^1) (Uo:real^2->real^1)) Y1 e - ns_bp_deta (ns_momJ (F1:real^2->real^1) (U1:real^2->real^1)) Y1 e`; `\e:real. ns_bp_deta (ns_momS (Fo:real^2->real^1) (Uo:real^2->real^1)) Y1 e - ns_bp_deta (ns_momS (F1:real^2->real^1) (U1:real^2->real^1)) Y1 e`; `\e:real. ns_bp_deta (ns_momCp (Fo:real^2->real^1)) Y1 e - ns_bp_deta (ns_momCp (F1:real^2->real^1)) Y1 e`; `({t:real^1 | vector[Y1; drop t]:real^2 IN V} INTER {t:real^1 | vector[Y1; drop t]:real^2 IN V1})`; `eps:real`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `dl0:real`)) (concl th))) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `vector[Y1; e]:real^2 IN V /\ vector[Y1; e]:real^2 IN V1` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `lift e IN ({t:real^1 | vector[Y1; drop t]:real^2 IN V} INTER {t:real^1 | vector[Y1; drop t]:real^2 IN V1})`)) (concl th))) THEN
      ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; LIFT_DROP];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`Y1:real`; `e:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_momCp (Fo:real^2->real^1)`)) (concl th) &&
      can (find_term (aconv `eps:real`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o ONCE_REWRITE_RULE[REAL_ABS_SUB]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:real->real` (X_CHOOSE_THEN `a2:real->real`
    (X_CHOOSE_THEN `y1:real->real` (X_CHOOSE_THEN `y2:real->real` (X_CHOOSE_THEN `y3:real->real`
    (X_CHOOSE_THEN `a1':real->real` (X_CHOOSE_THEN `a2':real->real`
    (X_CHOOSE_THEN `y1':real->real` (X_CHOOSE_THEN `y2':real->real` (X_CHOOSE_THEN `y3':real->real`
    (X_CHOOSE_THEN `O2:real^1->bool` STRIP_ASSUME_TAC))))))))))) THEN
  MAP_EVERY EXISTS_TAC [`(ns_bp_repF Y0 Y1 y1 y2 y3 (F1:real^2->real^1))`; `(ns_bp_repU Y0 Y1 a1 a2 (U1:real^2->real^1))`; `(W INTER {w:real^2 | lift(w$2) IN O2})`] THEN
  SUBGOAL_THEN `open (W INTER {w:real^2 | lift(w$2) IN O2})` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_LIFT_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_chalf (--d0) SUBSET (W INTER {w:real^2 | lift(w$2) IN O2})` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        can (find_term (aconv `ns_bp_chalf`)) (concl th) &&
        can (find_term (aconv `W:real^2->bool`)) (concl th))) THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `O2:real^1->bool`)) (concl th) &&
        not (can (find_term (aconv `drop`)) (concl th)) &&
        not (can (find_term (aconv `CE:real`)) (concl th)))) THEN
      UNDISCH_TAC `(w:real^2) IN ns_bp_chalf (--d0)` THEN
      REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `W:real^2->bool`; `O2:real^1->bool`; `F1:real^2->real^1`;
                `U1:real^2->real^1`; `a1:real->real`; `a2:real->real`; `y1:real->real`;
                `y2:real->real`; `y3:real->real`] NS_BP_REP_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv (ns_bp_repF Y0 Y1 y1 y2 y3 (F1:real^2->real^1)) X eta` ASSUME_TAC THENL
   [MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `Y0:real`; `Y1:real`;
                  `F1:real^2->real^1`; `U1:real^2->real^1`; `y1:real->real`; `y2:real->real`;
                  `y3:real->real`] NS_BP_REP_POS) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `a1':real->real`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `CE * eps` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(ns_bp_repF Y0 Y1 y1 y2 y3 (F1:real^2->real^1))`; `(ns_bp_repU Y0 Y1 a1 a2 (U1:real^2->real^1))`; `(W INTER {w:real^2 | lift(w$2) IN O2})`; `d0:real`] NS_BP_MOM_SMOOTH_HALF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V2:real^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `open ((W INTER {w:real^2 | lift(w$2) IN O2}) INTER {w:real^2 | &0 < w$1}) /\ ((W INTER {w:real^2 | lift(w$2) IN O2}) INTER {w:real^2 | &0 < w$1}) SUBSET {w:real^2 | &0 < w$1} /\
                smooth_map_on ((W INTER {w:real^2 | lift(w$2) IN O2}) INTER {w:real^2 | &0 < w$1}) (F1:real^2->real^1) /\ smooth_map_on ((W INTER {w:real^2 | lift(w$2) IN O2}) INTER {w:real^2 | &0 < w$1}) (U1:real^2->real^1) /\
                smooth_map_on ((W INTER {w:real^2 | lift(w$2) IN O2}) INTER {w:real^2 | &0 < w$1}) (ns_bp_repF Y0 Y1 y1 y2 y3 (F1:real^2->real^1)) /\ smooth_map_on ((W INTER {w:real^2 | lift(w$2) IN O2}) INTER {w:real^2 | &0 < w$1}) (ns_bp_repU Y0 Y1 a1 a2 (U1:real^2->real^1)) /\
                (!X eta. &0 < X /\ abs eta <= &1 ==> vector[X;eta]:real^2 IN ((W INTER {w:real^2 | lift(w$2) IN O2}) INTER {w:real^2 | &0 < w$1}))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(W INTER {w:real^2 | lift(w$2) IN O2})` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(W INTER {w:real^2 | lift(w$2) IN O2})` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `vector[X;eta]:real^2 IN W /\ lift eta IN O2` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
            can (find_term (aconv `ns_bp_chalf`)) (concl th) &&
            not (can (find_term (aconv `O2:real^1->bool`)) (concl th)))) THEN
          REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
          FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) && can (find_term (aconv `O2:real^1->bool`)) (concl th) &&
            not (can (find_term (aconv `drop`)) (concl th)) &&
            not (can (find_term (aconv `CE:real`)) (concl th)))) THEN
          ASM_REWRITE_TAC[]];
        ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; VECTOR_2]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `open (V1 INTER V2:real^2->bool) /\ ns_bp_msmooth (V1 INTER V2:real^2->bool) (F1:real^2->real^1) (U1:real^2->real^1) /\
                ns_bp_msmooth (V1 INTER V2:real^2->bool) (ns_bp_repF Y0 Y1 y1 y2 y3 (F1:real^2->real^1)) (ns_bp_repU Y0 Y1 a1 a2 (U1:real^2->real^1)) /\
                (!X eta. &0 < X /\ abs eta <= &1 ==> vector[X;eta]:real^2 IN (V1 INTER V2:real^2->bool))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_BP_MSMOOTH_SUBSET THEN EXISTS_TAC `V1:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC NS_BP_MSMOOTH_SUBSET THEN EXISTS_TAC `V2:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET; ns_bp_msmooth];
      MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN REWRITE_TAC[IN_INTER] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th -> can (find_term (aconv `V1:real^2->bool`)) (concl th) && can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th)));
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th -> can (find_term (aconv `V2:real^2->bool`)) (concl th) && can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th)))] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
  [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_BP_REP_AGREE THEN ASM_REWRITE_TAC[];
   MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Y1:real` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `ns_profH (F1:real^2->real^1)`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `ns_profH (Fo:real^2->real^1)`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th -> is_forall(concl th) && can (find_term (aconv `a1':real->real`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `Y0:real`; `Y1:real`;
                `Fo:real^2->real^1`; `Uo:real^2->real^1`; `F1:real^2->real^1`; `U1:real^2->real^1`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                `X:real`; `eta:real`] NS_BP_REP_TAIL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
   MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[X;eta]:real^2 IN ((W INTER {w:real^2 | lift(w$2) IN O2}) INTER {w:real^2 | &0 < w$1}) /\ vector[X;eta]:real^2 IN (V1 INTER V2:real^2->bool) /\ &0 <= X`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!e. abs e <= &1 ==> (\x. ns_pv (U1:real^2->real^1) x e) real_integrable_on real_interval [&0,X] /\
              (\x. ns_profH (F1:real^2->real^1) x e) real_integrable_on real_interval [&0,X] /\
              (\x. ns_pv U1 x e * ns_profH F1 x e) real_integrable_on real_interval [&0,X] /\
              (\x. ns_pv U1 x e pow 2 - ns_profE F1 x e pow 2 / &2) real_integrable_on
                real_interval [&0,X] /\
              (\x. ns_pv F1 x e pow 2) real_integrable_on real_interval [&0,X]` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_profH (F1:real^2->real^1)`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th -> is_forall(concl th) && can (find_term (aconv `a1':real->real`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `cp:real`; `A1:real`; `B1:real`; `Y0:real`; `Y1:real`; `((W INTER {w:real^2 | lift(w$2) IN O2}) INTER {w:real^2 | &0 < w$1})`; `(V1 INTER V2:real^2->bool)`;
                `F1:real^2->real^1`; `U1:real^2->real^1`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                `(a1':real->real) eta`; `(a2':real->real) eta`; `(y1':real->real) eta`;
                `(y2':real->real) eta`; `(y3':real->real) eta`;
                `rd1:real->real`; `rd2:real->real`; `kd3:real->real`; `kd4:real->real`;
                `kd5:real->real`; `K:real`; `CE:real`; `eps:real`; `X:real`; `eta:real`]
               NS_BP_REP_BOUNDS16) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* ========================================================================= *)
(* Fragment f5: Steps 1-3 of the proof of Theorem 4.6 put together, and      *)
(* the theorem.  Step 1 (NS_BP_S123_JOIN, f3) joins the inner profile of     *)
(* Prop 4.10 and the outer profile of Lemmas 4.8, 4.9 at XR e^-5; Step 2     *)
(* (NS_BP_MODULATION, ns_t46_mod) makes the joined pair admissible on        *)
(* [Xm, Xp]; Step 3 (NS_BP_REPAIR, f4r) restores the five cumulative         *)
(* integrals on [Y0, Y1] inside the first reserved interval I1; the cone on  *)
(* [Xp, Y1] is kept by the cone stability NS_BP_CONE_TRANSFER                *)
(* (Lemma 4.4(ii) and the continuity of Psi).  Step 4 (NS_BP_STEP4, f4)      *)
(* verifies the conclusions.                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Locality, the cone on the two parts of [Xm, Y1], and the certificate.    *)
(* ------------------------------------------------------------------------- *)

let NS_BP_HALFPLANE_OPEN_GT = prove
 (`!c. open {w:real^2 | c < w$1}`,
  GEN_TAC THEN REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]);;

(* Locality on a right half-plane: the pointwise profile quantities.        *)
let NS_BP_LOCAL_RIGHT = prove
 (`!(F1:real^2->real^1) (U1:real^2->real^1) (F2:real^2->real^1) (U2:real^2->real^1) c X eta.
     (!w:real^2. c < w$1 ==> F1 w = F2 w /\ U1 w = U2 w) /\ c < X
     ==> ns_profE F1 X eta = ns_profE F2 X eta /\
         ns_bp_deta (ns_profE F1) X eta = ns_bp_deta (ns_profE F2) X eta /\
         ns_pv U1 X eta = ns_pv U2 X eta /\ ns_peta U1 X eta = ns_peta U2 X eta /\
         ns_profa F1 X eta = ns_profa F2 X eta /\
         ns_profbs F1 U1 X eta = ns_profbs F2 U2 X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(F1:real^2->real^1) (vector[X;eta]) = (F2:real^2->real^1) (vector[X;eta]) /\
                (U1:real^2->real^1) (vector[X;eta]) = (U2:real^2->real^1) (vector[X;eta])`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. partial_derivative i (F1:real^2->real^1) (vector[X;eta]) =
        partial_derivative i (F2:real^2->real^1) (vector[X;eta]) /\
        partial_derivative i (U1:real^2->real^1) (vector[X;eta]) =
        partial_derivative i (U2:real^2->real^1) (vector[X;eta]) /\
        partial_derivative i (ns_bp_mmap (ns_profE F1)) (vector[X;eta]) =
        partial_derivative i (ns_bp_mmap (ns_profE F2)) (vector[X;eta])`
  ASSUME_TAC THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^2 | c < w$1}` THEN
    REWRITE_TAC[NS_BP_HALFPLANE_OPEN_GT; IN_ELIM_THM; VECTOR_2] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ns_bp_mmap; ns_profE; ns_pv; NS_BP_VECTOR2_ETA];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_profE; ns_bp_deta; ns_pv; ns_peta; ns_profa; ns_profbs; ns_pX]);;

let NS_BP_TRI_L = prove
 (`!a b x. abs(a - b) <= x ==> !c y d. abs(b - c) <= y /\ x + y <= d ==> abs(a - c) <= d`,
  REAL_ARITH_TAC);;

(* The admissible cone transfers between pairs that agree on X <= c.         *)
let NS_BP_CONE_LEFT = prove
 (`!h (Pax:real->real) (F1:real^2->real^1) (U1:real^2->real^1) (F2:real^2->real^1)
    (U2:real^2->real^1) W1 W2 d1 d2 OO a b c.
     &0 < d1 /\ open W1 /\ ns_bp_chalf (--d1) SUBSET W1 /\
     smooth_map_on W1 F1 /\ smooth_map_on W1 U1 /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv F1 X eta) /\
     &0 < d2 /\ open W2 /\ ns_bp_chalf (--d2) SUBSET W2 /\
     smooth_map_on W2 F2 /\ smooth_map_on W2 U2 /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv F2 X eta) /\
     open OO /\ {w:real^2 | abs(w$2) <= &1} SUBSET OO /\
     smooth_map_on OO (\w:real^2. lift(Pax(w$2))) /\
     (!w:real^2. w$1 <= c ==> F2 w = F1 w /\ U2 w = U1 w) /\ &0 < a /\ b <= c /\
     (!X eta. a <= X /\ X <= b /\ abs eta <= &1
              ==> ns_bp_admm h F1 U1 (ns_bp_press Pax F1) X eta)
     ==> (!X eta. a <= X /\ X <= b /\ abs eta <= &1
                  ==> ns_bp_admm h F2 U2 (ns_bp_press Pax F2) X eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`F1:real^2->real^1`; `U1:real^2->real^1`; `W1:real^2->bool`; `d1:real`]
                NS_BP_MOM_SMOOTH_HALF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `V1:real^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`F2:real^2->real^1`; `U2:real^2->real^1`; `W2:real^2->bool`; `d2:real`]
                NS_BP_MOM_SMOOTH_HALF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `V2:real^2->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[X;eta]:real^2 IN V1 INTER V2 INTER OO` ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTER] THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `F2:real^2->real^1`; `U2:real^2->real^1`; `F1:real^2->real^1`;
                 `U1:real^2->real^1`; `Pax:real->real`; `c:real`; `X:real`; `eta:real`;
                 `V1 INTER V2 INTER OO:real^2->bool`] NS_BP_LOCAL_MOMENT_FORM_CLOSED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(ASM_SIMP_TAC[OPEN_INTER] THEN NO_TAC) THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    FIRST [EXISTS_TAC `V1:real^2->bool` THEN CONJ_TAC THENL [SET_TAC[]; FIRST_ASSUM ACCEPT_TAC];
           EXISTS_TAC `V2:real^2->bool` THEN CONJ_TAC THENL [SET_TAC[]; FIRST_ASSUM ACCEPT_TAC];
           EXISTS_TAC `OO:real^2->bool` THEN CONJ_TAC THENL [SET_TAC[]; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_bp_admm] THEN REWRITE_TAC[GSYM ns_bp_admm] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The admissible cone on [Xp, Y1] for the repaired pair, from the cone      *)
(* stability of the outer pair (NS_BP_CONE_TRANSFER) and the bounds of       *)
(* Steps 2 and 3.                                                            *)
let NS_BP_CONE_RIGHT = prove
 (`!h (Pax:real->real) (Fo:real^2->real^1) (Uo:real^2->real^1) (F1:real^2->real^1)
    (U1:real^2->real^1) (F2:real^2->real^1) (U2:real^2->real^1) VT W2 d2 Xp Y1 c eps CR dlT.
     (!(F2:real^2->real^1) (U2:real^2->real^1) V2.
         open V2 /\ ns_bp_cstrip Xp Y1 SUBSET V2 /\ V2 SUBSET {w:real^2 | &0 < w$1} /\
         ns_bp_msmooth V2 F2 U2 /\ ns_bp_mclose (ns_bp_cstrip Xp Y1) dlT Fo Uo F2 U2 /\
         (!X eta. Xp <= X /\ X <= Y1 /\ abs eta <= &1
            ==> abs(ns_profa F2 X eta - ns_profa Fo X eta) <= dlT /\
                abs(ns_profbs F2 U2 X eta - ns_profbs Fo Uo X eta) <= dlT)
         ==> !X eta. Xp <= X /\ X <= Y1 /\ abs eta <= &1
                     ==> ns_bp_admm h F2 U2 (ns_bp_press Pax F2) X eta) /\
     open VT /\ ns_bp_cstrip Xp Y1 SUBSET VT /\ VT SUBSET {w:real^2 | &0 < w$1} /\
     ns_bp_msmooth VT Fo Uo /\
     &0 < d2 /\ open W2 /\ ns_bp_chalf (--d2) SUBSET W2 /\
     smooth_map_on W2 F2 /\ smooth_map_on W2 U2 /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv F2 X eta) /\
     &0 < Xp /\ c < Xp /\ (!w:real^2. c < w$1 ==> F1 w = Fo w /\ U1 w = Uo w) /\
     CR * eps + eps <= dlT /\ CR * eps <= dlT /\
     (!X eta. Xp <= X /\ abs eta <= &1
        ==> abs(ns_momM U1 X eta - ns_momM Uo X eta) <= eps /\
            abs(ns_momI F1 X eta - ns_momI Fo X eta) <= eps /\
            abs(ns_momJ F1 U1 X eta - ns_momJ Fo Uo X eta) <= eps /\
            abs(ns_momS F1 U1 X eta - ns_momS Fo Uo X eta) <= eps /\
            abs(ns_momCp F1 X eta - ns_momCp Fo X eta) <= eps /\
            abs(ns_bp_deta (ns_momM U1) X eta - ns_bp_deta (ns_momM Uo) X eta) <= eps /\
            abs(ns_bp_deta (ns_momI F1) X eta - ns_bp_deta (ns_momI Fo) X eta) <= eps /\
            abs(ns_bp_deta (ns_momJ F1 U1) X eta - ns_bp_deta (ns_momJ Fo Uo) X eta) <= eps /\
            abs(ns_bp_deta (ns_momS F1 U1) X eta - ns_bp_deta (ns_momS Fo Uo) X eta) <= eps /\
            abs(ns_bp_deta (ns_momCp F1) X eta - ns_bp_deta (ns_momCp Fo) X eta) <= eps) /\
     (!X eta. &0 < X /\ abs eta <= &1
        ==> abs(ns_profE F2 X eta - ns_profE F1 X eta) <= CR * eps /\
            abs(ns_bp_deta (ns_profE F2) X eta - ns_bp_deta (ns_profE F1) X eta) <= CR * eps /\
            abs(ns_pv U2 X eta - ns_pv U1 X eta) <= CR * eps /\
            abs(ns_peta U2 X eta - ns_peta U1 X eta) <= CR * eps /\
            abs(ns_momM U2 X eta - ns_momM U1 X eta) <= CR * eps /\
            abs(ns_momI F2 X eta - ns_momI F1 X eta) <= CR * eps /\
            abs(ns_momJ F2 U2 X eta - ns_momJ F1 U1 X eta) <= CR * eps /\
            abs(ns_momS F2 U2 X eta - ns_momS F1 U1 X eta) <= CR * eps /\
            abs(ns_momCp F2 X eta - ns_momCp F1 X eta) <= CR * eps /\
            abs(ns_bp_deta (ns_momM U2) X eta - ns_bp_deta (ns_momM U1) X eta) <= CR * eps /\
            abs(ns_bp_deta (ns_momI F2) X eta - ns_bp_deta (ns_momI F1) X eta) <= CR * eps /\
            abs(ns_bp_deta (ns_momJ F2 U2) X eta - ns_bp_deta (ns_momJ F1 U1) X eta) <= CR * eps /\
            abs(ns_bp_deta (ns_momS F2 U2) X eta - ns_bp_deta (ns_momS F1 U1) X eta) <= CR * eps /\
            abs(ns_bp_deta (ns_momCp F2) X eta - ns_bp_deta (ns_momCp F1) X eta) <= CR * eps /\
            abs(ns_profa F2 X eta - ns_profa F1 X eta) <= CR * eps /\
            abs(ns_profbs F2 U2 X eta - ns_profbs F1 U1 X eta) <= CR * eps)
     ==> (!X eta. Xp <= X /\ X <= Y1 /\ abs eta <= &1
                  ==> ns_bp_admm h F2 U2 (ns_bp_press Pax F2) X eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`F2:real^2->real^1`; `U2:real^2->real^1`; `W2:real^2->bool`; `d2:real`]
                NS_BP_MOM_SMOOTH_HALF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `V2:real^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ns_bp_cstrip Xp Y1 SUBSET V2` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) <= &1}` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_msmooth V2 (F2:real^2->real^1) (U2:real^2->real^1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_bp_msmooth]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. Xp <= X /\ X <= Y1 /\ abs eta <= &1
     ==> ns_profE (Fo:real^2->real^1) X eta = ns_profE (F1:real^2->real^1) X eta /\
         ns_bp_deta (ns_profE Fo) X eta = ns_bp_deta (ns_profE F1) X eta /\
         ns_pv (Uo:real^2->real^1) X eta = ns_pv (U1:real^2->real^1) X eta /\
         ns_peta Uo X eta = ns_peta U1 X eta /\
         ns_profa Fo X eta = ns_profa F1 X eta /\
         ns_profbs Fo Uo X eta = ns_profbs F1 U1 X eta`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`F1:real^2->real^1`; `U1:real^2->real^1`; `Fo:real^2->real^1`;
                   `Uo:real^2->real^1`; `c:real`; `X:real`; `eta:real`] NS_BP_LOCAL_RIGHT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `V2:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_BP_MCLOSE_PW THEN EXISTS_TAC `VT INTER V2:real^2->bool` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[OPEN_INTER];
      ASM_REWRITE_TAC[SUBSET_INTER];
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `VT:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC NS_BP_MSMOOTH_SUBSET THEN EXISTS_TAC `VT:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC NS_BP_MSMOOTH_SUBSET THEN EXISTS_TAC `V2:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (aconv `ns_profE (Fo:real^2->real^1) X eta = ns_profE (F1:real^2->real^1) X eta`))
          (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `CR * eps`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (aconv `ns_momM (Uo:real^2->real^1) X eta`)) (concl th) &&
      not (can (find_term (aconv `CR * eps`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    REPEAT CONJ_TAC THEN
    FIRST [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `CR * eps` THEN
           CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP NS_BP_TRI_L th)) THEN
           EXISTS_TAC `eps:real` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (aconv `ns_profE (Fo:real^2->real^1) X eta = ns_profE (F1:real^2->real^1) X eta`))
          (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `CR * eps`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `CR * eps` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The certificate of the final profile: the pressure is the join of the   *)
(* inner pressure (X <= Xq) and the pressure of the final pair (X >= Xm).   *)
let NS_BP_S123_FCERT = prove
 (`!h (Pi0:real->real) Xq Xm Y1 Xb (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    (Fo:real^2->real^1) (Uo:real^2->real^1) (F2:real^2->real^1) (U2:real^2->real^1) d2 W2 Vi OO.
     &0 < Xq /\ Xq < Xm /\ Xm < Y1 /\ Xm < Xb /\
     &0 < d2 /\ open W2 /\ ns_bp_chalf (--d2) SUBSET W2 /\
     smooth_map_on W2 F2 /\ smooth_map_on W2 U2 /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv F2 X eta) /\
     open Vi /\ ns_bp_cstrip (&0) Xb SUBSET Vi /\ smooth_map_on Vi Pii /\
     (!X eta. &0 <= X /\ X <= Xb /\ abs eta <= &1
              ==> ns_pv Pii X eta = Pi0 eta + ns_momCp Fi X eta) /\
     open OO /\ {w:real^2 | abs(w$2) <= &1} SUBSET OO /\
     smooth_map_on OO (\w:real^2. lift(Pi0(w$2))) /\
     (!w:real^2. w$1 < Xm ==> F2 w = Fi w /\ U2 w = Ui w) /\
     (!w:real^2. Y1 <= w$1 ==> F2 w = Fo w /\ U2 w = Uo w) /\
     (!eta. abs eta <= &1
            ==> ns_momM U2 Y1 eta = ns_momM Uo Y1 eta /\
                ns_momI F2 Y1 eta = ns_momI Fo Y1 eta /\
                ns_momJ F2 U2 Y1 eta = ns_momJ Fo Uo Y1 eta /\
                ns_momS F2 U2 Y1 eta = ns_momS Fo Uo Y1 eta /\
                ns_momCp F2 Y1 eta = ns_momCp Fo Y1 eta) /\
     (!X eta. Xm <= X /\ X <= Y1 /\ abs eta <= &1
              ==> ns_bp_admm h F2 U2 (ns_bp_press Pi0 F2) X eta)
     ==> ns_bp_fcert h Pi0 Xq Xm Y1 Fi Ui Pii Fo Uo F2 U2
                     (ns_bp_join Xq Xm Pii (ns_bp_press Pi0 F2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`F2:real^2->real^1`; `U2:real^2->real^1`; `W2:real^2->bool`; `d2:real`]
                NS_BP_MOM_SMOOTH_HALF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `V2:real^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `smooth_map_on (V2 INTER OO) (ns_bp_press Pi0 (F2:real^2->real^1))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_press] THEN MATCH_MP_TAC NS_BP_SL_ADD THEN ASM_SIMP_TAC[OPEN_INTER] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THENL
     [EXISTS_TAC `OO:real^2->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET];
      EXISTS_TAC `V2:real^2->bool` THEN REWRITE_TAC[INTER_SUBSET] THEN
      UNDISCH_TAC `smooth_map_on V2 (ns_bp_mmap (ns_momCp (F2:real^2->real^1)))` THEN
      REWRITE_TAC[ns_bp_mmap]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Pii:real^2->real^1`; `ns_bp_press Pi0 (F2:real^2->real^1)`; `Xq:real`; `Xm:real`;
                 `Vi:real^2->bool`; `V2 INTER OO:real^2->bool`; `Xb:real`] NS_BP_JOIN_DOMAIN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_INTER; SUBSET_INTER] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `{w:real^2 | abs(w$2) <= &1}` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d3:real` (X_CHOOSE_THEN `W3:real^2->bool` STRIP_ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`Xq:real`; `Xm:real`; `Pii:real^2->real^1`; `ns_bp_press Pi0 (F2:real^2->real^1)`]
                NS_BP_JOIN_PROPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "j1") (CONJUNCTS_THEN2 (LABEL_TAC "j2") (LABEL_TAC "j3"))) THEN
  SUBGOAL_THEN `?d0 W. &0 < d0 /\ open W /\ ns_bp_chalf (--d0) SUBSET W /\
                       smooth_map_on W (F2:real^2->real^1) /\ smooth_map_on W (U2:real^2->real^1) /\
                       smooth_map_on W (ns_bp_join Xq Xm Pii (ns_bp_press Pi0 F2))`
  ASSUME_TAC THENL
   [EXISTS_TAC `min d2 d3` THEN EXISTS_TAC `W2 INTER W3:real^2->bool` THEN
    ASM_SIMP_TAC[OPEN_INTER; REAL_LT_MIN] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET_INTER] THEN CONJ_TAC THEN MATCH_MP_TAC SUBSET_TRANS THENL
       [EXISTS_TAC `ns_bp_chalf (--d2)`; EXISTS_TAC `ns_bp_chalf (--d3)`] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_bp_chalf; SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W2:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W2:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W3:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w$1 < Xq ==> ns_bp_join Xq Xm Pii (ns_bp_press Pi0 (F2:real^2->real^1)) w = Pii w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "j1" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. &0 <= X /\ abs eta <= &1
            ==> ns_pv (ns_bp_join Xq Xm Pii (ns_bp_press Pi0 (F2:real^2->real^1))) X eta =
                Pi0 eta + ns_momCp F2 X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ns_bp_join Xq Xm Pii (ns_bp_press Pi0 (F2:real^2->real^1)) (vector[X;eta]) =
                  ns_bp_press Pi0 F2 (vector[X;eta])`
    (fun th -> REWRITE_TAC[ns_pv; th]) THENL
     [ASM_CASES_TAC `Xm <= X` THENL
       [USE_THEN "j2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[VECTOR_2];
        ALL_TAC] THEN
      SUBGOAL_THEN `(Pii:real^2->real^1) (vector[X;eta]) = ns_bp_press Pi0 F2 (vector[X;eta])`
      ASSUME_TAC THENL
       [REWRITE_TAC[ns_bp_press; VECTOR_2] THEN
        MATCH_MP_TAC(MESON[LIFT_DROP] `drop(x:real^1) = y ==> x = lift y`) THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
          is_forall(concl th) && can (find_term (aconv `ns_pv (Pii:real^2->real^1) X eta`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[ns_pv]] THEN DISCH_THEN SUBST1_TAC THEN
        AP_TERM_TAC THEN
        MP_TAC(ISPECL [`Fi:real^2->real^1`; `Ui:real^2->real^1`; `F2:real^2->real^1`;
                       `U2:real^2->real^1`; `X:real`; `eta:real`] NS_BP_MOM_AGREE_OPEN0) THEN
        ANTS_TAC THENL
         [X_GEN_TAC `x:real` THEN STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `vector[x;eta]:real^2` o check (fun th ->
            can (find_term (aconv `(w:real^2)$1 < Xm`)) (concl th))) THEN
          REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
          SIMP_TAC[]];
        ALL_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(Pii:real^2->real^1) (vector[X;eta])` THEN
      CONJ_TAC THENL [USE_THEN "j3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[ns_bp_press; LIFT_DROP; VECTOR_2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_bp_fcert] THEN USE_THEN "j2" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Steps 1-3: from the outer data (Lemmas 4.8, 4.9) to a context ns_bp_ctx  *)
(* (inner profile at amplitude C, radii Xq < Xm < Y1 and final profile).    *)
(* ------------------------------------------------------------------------- *)

let NS_BP_STEPS123_GIVEN = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1).
     ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo /\
     ns_bp_outer_edge h Rstar xtail cinf Fo Uo /\
     &0 < Lam /\ XR = &110 * (C * Pstar) pow 10 /\ Rstar <= XR /\
     ns_bp_inner h Pi0 Pstar Lam C t1 Xan Fi Ui Pii
     ==> ?Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
           ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
                     Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_OUTER_PARAMS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `O:real^1->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `O:real^1->bool`] NS_BP_LIFT_COMP_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    concl th = `XR = &110 * (C * Pstar) pow 10`)) THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Rstar:real`; `Pi0:real->real`;
                 `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
                 `cpatch:real->real`; `cinf:real->real`; `Fo:real->real^2->real^1`;
                 `Uo:real->real^2->real^1`; `Lam:real`; `C:real`; `XR:real`; `t1:real`;
                 `Xan:real`; `Fi:real^2->real^1`; `Ui:real^2->real^1`; `Pii:real^2->real^1`]
                NS_BP_S123_JOIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Xc1:real` (X_CHOOSE_THEN `Xc2:real`
    (X_CHOOSE_THEN `F0:real^2->real^1` (X_CHOOSE_THEN `U0:real^2->real^1`
    (X_CHOOSE_THEN `W:real^2->bool` (X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Rstar:real`; `Pi0:real->real`;
                 `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
                 `cpatch:real->real`; `cinf:real->real`; `Fo:real->real^2->real^1`;
                 `Uo:real->real^2->real^1`; `XR:real`] NS_BP_OUTER_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ns_bp_outerXR]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Vo:real^2->bool` STRIP_ASSUME_TAC) MP_TAC) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_INNER_PARTS) THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th -> concl th = `&110 * (C * Pstar) pow 10 = XR`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Vi:real^2->bool` STRIP_ASSUME_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN `&0 < XR /\ &0 < &4 / Lam` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `XR * exp(--(&5)) < XR /\ XR < XR * xgood /\ XR * xgood < XR * al 1 /\
                XR * al 1 < XR * be 1 /\ XR * be 1 < exp(&1 / &2) * XR * xtail /\
                exp(--(&5)) * XR = XR * exp(--(&5))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
      ASM_REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT] THEN REAL_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `XR * xtail` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC;
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
        REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_EXP_LT_1 THEN REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Xa = &4 / Lam` THEN
  ABBREV_TAC `Xm = (Xa + Xan) / &2` THEN
  ABBREV_TAC `Xq = (Xa + Xm) / &2` THEN
  ABBREV_TAC `Xp = (XR * xgood + XR * al 1) / &2` THEN
  ABBREV_TAC `e0 = min ((Xan - Xm) / &2) ((Xp - XR * xgood) / &2)` THEN
  SUBGOAL_THEN `&0 < Xa /\ Xa < Xq /\ Xq < Xm /\ Xm < Xan /\ &0 < e0 /\ Xm + e0 <= Xan /\
                XR * xgood <= Xp - e0 /\ &2 * e0 < Xp - Xm /\ Xan < Xp /\ Xp < XR * al 1 /\
                XR * exp(--(&5)) < Xp`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Xa"; "Xm"; "Xq"; "Xp"; "e0"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `VR = {w:real^2 | w IN Vo /\ &0 < drop((Fo:real->real^2->real^1) XR w)}` THEN
  SUBGOAL_THEN `open (VR:real^2->bool) /\ VR SUBSET Vo /\
                {w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET VR /\
                VR SUBSET {w:real^2 | &0 < w$1} /\
                (!w. w IN VR ==> &0 < drop((Fo:real->real^2->real^1) XR w)) /\
                ns_bp_msmooth VR ((Fo:real->real^2->real^1) XR) ((Uo:real->real^2->real^1) XR)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `open (VR:real^2->bool) /\ VR SUBSET Vo` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "VR" THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_BP_OPEN_POSITIVE THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; ETA_AX];
        SET_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ns_bp_msmooth] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "VR" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `Vo:real^2->bool`)) (concl th) &&
          can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th))) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
          is_forall(concl th) &&
          can (find_term (aconv `&0 < ns_pv ((Fo:real->real^2->real^1) XR) X eta`)) (concl th))) THEN
        ASM_REWRITE_TAC[ns_pv; NS_BP_VECTOR2_ETA]];
      UNDISCH_TAC `VR SUBSET (Vo:real^2->bool)` THEN
      UNDISCH_TAC `Vo SUBSET {w:real^2 | &0 < w$1}` THEN SET_TAC[];
      EXPAND_TAC "VR" THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Vo:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lam:real`; `(cpatch:real->real) XR`; `XR * al 1`; `XR * be 1`;
                 `(Fo:real->real^2->real^1) XR`; `(Uo:real->real^2->real^1) XR`; `VR:real^2->bool`]
                NS_BP_REPAIR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `X:real`; `eta:real`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `cpatch:real->real`)) (concl th))) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `Y0:real` (X_CHOOSE_THEN `Y1:real` (X_CHOOSE_THEN `dlR:real`
      (X_CHOOSE_THEN `CR:real` STRIP_ASSUME_TAC))))] THEN
  ABBREV_TAC `OO = {w:real^2 | lift(w$2) IN O}` THEN
  SUBGOAL_THEN `open {w:real^2 | abs(w$2) < &2}` ASSUME_TAC THENL
   [SUBGOAL_THEN `{w:real^2 | abs(w$2) < &2} = {w | w$2 < &2} INTER {w | w$2 > -- &2}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]];
    ALL_TAC] THEN
  ABBREV_TAC `VT = VR INTER {w:real^2 | abs(w$2) < &2} INTER OO` THEN
  SUBGOAL_THEN `open (VT:real^2->bool) /\ ns_bp_cstrip Xp Y1 SUBSET VT /\
                VT SUBSET {w:real^2 | &0 < w$1 /\ abs(w$2) < &2} /\
                (!w. w IN VT ==> &0 < drop((Fo:real->real^2->real^1) XR w)) /\
                ns_bp_msmooth VT ((Fo:real->real^2->real^1) XR) ((Uo:real->real^2->real^1) XR) /\
                smooth_map_on VT (\w:real^2. lift(Pi0(w$2))) /\ VT SUBSET VR`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "VT" THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[OPEN_INTER];
      REWRITE_TAC[ns_bp_cstrip; SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          can (find_term (aconv `VR:real^2->bool`)) (concl th) &&
          can (find_term (aconv `abs((w:real^2)$2) <= &1`)) (concl th))) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC;
        EXPAND_TAC "OO" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `VR SUBSET {w:real^2 | &0 < w$1}` THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_INTER] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `VR:real^2->bool`)) (concl th) &&
        can (find_term (aconv `drop`)) (concl th))) THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_bp_msmooth] o check (fun th ->
        can (find_term (aconv `ns_bp_msmooth`)) (concl th) &&
        can (find_term (aconv `VR:real^2->bool`)) (concl th))) THEN
      REWRITE_TAC[ns_bp_msmooth] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `VR:real^2->bool` THEN
      CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `OO:real^2->bool` THEN
      CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN SET_TAC[];
      SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `Xp:real`; `Y1:real`;
                 `(Fo:real->real^2->real^1) XR`; `(Uo:real->real^2->real^1) XR`;
                 `VT:real^2->bool`; `mu:real`] NS_BP_CONE_TRANSFER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_cone_U`)) (concl th) &&
      can (find_term (aconv `mu:real`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `xgood:real`)) (concl th) &&
      can (find_term (aconv `mu:real`)) (concl th))) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `dlT:real` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC `eps = min dlR (dlT / (&3 + CR))` THEN
  SUBGOAL_THEN `&0 < eps /\ eps <= dlR /\ (&2 + CR) * eps <= dlT /\ CR * eps <= dlT`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < dlT / (&3 + CR) /\ (&3 + CR) * (dlT / (&3 + CR)) = dlT`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_DIV_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `eps <= dlT / (&3 + CR)` ASSUME_TAC THENL
     [EXPAND_TAC "eps" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "eps" THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "eps" THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&3 + CR) * eps` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        EXPAND_TAC "eps" THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&3 + CR) * (dlT / (&3 + CR))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&3 + CR) * eps` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        EXPAND_TAC "eps" THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&3 + CR) * (dlT / (&3 + CR))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]];
    ALL_TAC] THEN
  (* Step 2: the modulation of the joined pair on [Xm, Xp], at precision eps. *)
  SUBGOAL_THEN `{w:real^2 | abs(w$2) <= &1} SUBSET OO` ASSUME_TAC THENL
   [EXPAND_TAC "OO" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    MP_TAC(ASSUME `!eta. abs eta <= &1 ==> lift eta IN (O:real^1->bool)`) THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `F0:real^2->real^1`; `U0:real^2->real^1`;
                 `W:real^2->bool`; `d0:real`; `Xm:real`; `Xp:real`; `e0:real`] NS_BP_MODULATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THENL
     [EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `eps:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `F1:real^2->real^1` (X_CHOOSE_THEN `U1:real^2->real^1`
      (X_CHOOSE_THEN `del1:real` STRIP_ASSUME_TAC)))] THEN
  SUBGOAL_THEN `smooth_map_on W (F1:real^2->real^1) /\ smooth_map_on W (U1:real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv (F1:real^2->real^1) X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (aconv `drop((F1:real^2->real^1) w)`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (aconv `&0 < ns_pv (F0:real^2->real^1) X eta`)) (concl th))) THEN
    REWRITE_TAC[ns_pv] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. max (Xp - del1) Xc2 < w$1
                           ==> F1 w = (Fo:real->real^2->real^1) XR w /\
                               U1 w = (Uo:real->real^2->real^1) XR w`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `Xp - del1`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `Xc2 <= (w:real^2)$1`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `max (Xp - del1) Xc2 < Xp /\ max (Xp - del1) Xc2 < XR * al 1`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. Xp <= X /\ abs eta <= &1
     ==> abs(ns_momM (U1:real^2->real^1) X eta - ns_momM ((Uo:real->real^2->real^1) XR) X eta) <= eps /\
         abs(ns_momI (F1:real^2->real^1) X eta - ns_momI ((Fo:real->real^2->real^1) XR) X eta) <= eps /\
         abs(ns_momJ F1 U1 X eta - ns_momJ (Fo XR) (Uo XR) X eta) <= eps /\
         abs(ns_momS F1 U1 X eta - ns_momS (Fo XR) (Uo XR) X eta) <= eps /\
         abs(ns_momCp F1 X eta - ns_momCp (Fo XR) X eta) <= eps /\
         abs(ns_bp_deta (ns_momM U1) X eta - ns_bp_deta (ns_momM (Uo XR)) X eta) <= eps /\
         abs(ns_bp_deta (ns_momI F1) X eta - ns_bp_deta (ns_momI (Fo XR)) X eta) <= eps /\
         abs(ns_bp_deta (ns_momJ F1 U1) X eta - ns_bp_deta (ns_momJ (Fo XR) (Uo XR)) X eta) <= eps /\
         abs(ns_bp_deta (ns_momS F1 U1) X eta - ns_bp_deta (ns_momS (Fo XR) (Uo XR)) X eta) <= eps /\
         abs(ns_bp_deta (ns_momCp F1) X eta - ns_bp_deta (ns_momCp (Fo XR)) X eta) <= eps`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `ns_momM (U1:real^2->real^1) X eta`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (aconv `ns_momM (U0:real^2->real^1) X eta = ns_momM ((Uo:real->real^2->real^1) XR) X eta`))
          (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Step 3: the five-bump repair on [Y0, Y1]. *)
  MP_TAC(ISPECL [`F1:real^2->real^1`; `U1:real^2->real^1`; `W:real^2->bool`; `d0:real`]
                NS_BP_MOM_SMOOTH_HALF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `V1:real^2->bool` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`F1:real^2->real^1`; `U1:real^2->real^1`; `W:real^2->bool`;
                                `d0:real`; `eps:real`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `CR:real`)) (concl th) &&
    can (find_term (aconv `Y0:real`)) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `V1:real^2->bool` THEN ASM_REWRITE_TAC[ns_bp_msmooth];
      GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `F2:real^2->real^1` (X_CHOOSE_THEN `U2:real^2->real^1`
      (X_CHOOSE_THEN `W2:real^2->bool` STRIP_ASSUME_TAC)))] THEN
  SUBGOAL_THEN `!w:real^2. w$1 <= Y0 ==> (F2:real^2->real^1) w = (F1:real^2->real^1) w /\
                                         (U2:real^2->real^1) w = (U1:real^2->real^1) w` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* The admissible cone on [Xm, Y1]: on [Xm, Xp] from Step 2 (the repair   *)
  (* does not change the pair there), on [Xp, Y1] by cone stability.        *)
  SUBGOAL_THEN `!X eta. Xm <= X /\ X <= Xp /\ abs eta <= &1
                ==> ns_bp_admm h (F2:real^2->real^1) (U2:real^2->real^1) (ns_bp_press Pi0 F2) X eta`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_BP_CONE_LEFT THEN
    MAP_EVERY EXISTS_TAC [`F1:real^2->real^1`; `U1:real^2->real^1`; `W:real^2->bool`;
                          `W2:real^2->bool`; `d0:real`; `d0:real`; `OO:real^2->bool`; `Y0:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `VT SUBSET {w:real^2 | &0 < w$1} /\ CR * eps + eps <= dlT` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &2}` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. Xp <= X /\ X <= Y1 /\ abs eta <= &1
                ==> ns_bp_admm h (F2:real^2->real^1) (U2:real^2->real^1) (ns_bp_press Pi0 F2) X eta`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_BP_CONE_RIGHT THEN
    MAP_EVERY EXISTS_TAC [`(Fo:real->real^2->real^1) XR`; `(Uo:real->real^2->real^1) XR`;
                          `F1:real^2->real^1`; `U1:real^2->real^1`; `VT:real^2->bool`;
                          `W2:real^2->bool`; `d0:real`; `max (Xp - del1) Xc2`; `eps:real`;
                          `CR:real`; `dlT:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. Xm <= X /\ X <= Y1 /\ abs eta <= &1
                ==> ns_bp_admm h (F2:real^2->real^1) (U2:real^2->real^1) (ns_bp_press Pi0 F2) X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN DISJ_CASES_TAC(REAL_ARITH `X <= Xp \/ Xp <= X`) THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `X <= Xp`)) (concl th) &&
        can (find_term (aconv `ns_bp_admm h (F2:real^2->real^1)`)) (concl th)));
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `Xp <= X`)) (concl th) && can (find_term (aconv `X <= Y1`)) (concl th) &&
        can (find_term (aconv `ns_bp_admm h (F2:real^2->real^1)`)) (concl th)))] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* The final pair: inner below Xm, outer from Y1 on. *)
  SUBGOAL_THEN `!w:real^2. w$1 < Xm ==> (F2:real^2->real^1) w = (Fi:real^2->real^1) w /\
                                        (U2:real^2->real^1) w = (Ui:real^2->real^1) w`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `(w:real^2)$1 <= Y0`)) (concl th) &&
      not (can (find_term (aconv `Y1:real`)) (concl th)))) THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `Xp - del1`)) (concl th) &&
      not (can (find_term (aconv `max (Xp - del1) Xc2`)) (concl th)))) THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `(w:real^2)$1 <= Xc1`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. Y1 <= w$1 ==> (F2:real^2->real^1) w = (Fo:real->real^2->real^1) XR w /\
                                         (U2:real^2->real^1) w = (Uo:real->real^2->real^1) XR w`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (aconv `max (Xp - del1) Xc2 < (w:real^2)$1`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `Y1 <= (w:real^2)$1`)) (concl th) &&
      can (find_term (aconv `(w:real^2)$1 <= Y0`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!eta. abs eta <= &1
          ==> ns_momM (U2:real^2->real^1) Y1 eta = ns_momM ((Uo:real->real^2->real^1) XR) Y1 eta /\
              ns_momI (F2:real^2->real^1) Y1 eta = ns_momI ((Fo:real->real^2->real^1) XR) Y1 eta /\
              ns_momJ F2 U2 Y1 eta = ns_momJ (Fo XR) (Uo XR) Y1 eta /\
              ns_momS F2 U2 Y1 eta = ns_momS (Fo XR) (Uo XR) Y1 eta /\
              ns_momCp F2 Y1 eta = ns_momCp (Fo XR) Y1 eta`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`Y1:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (aconv `ns_momM (U2:real^2->real^1) X eta =
                             ns_momM ((Uo:real->real^2->real^1) XR) X eta`)) (concl th))) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. &0 <= X /\ X <= XR * exp(--(&5)) /\ abs eta <= &1
                ==> ns_pv (Pii:real^2->real^1) X eta = Pi0 eta + ns_momCp (Fi:real^2->real^1) X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (aconv `ns_pv (Pii:real^2->real^1) X eta`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  (* The witnesses. *)
  MAP_EVERY EXISTS_TAC [`Xq:real`; `Xm:real`; `Y1:real`; `F2:real^2->real^1`; `U2:real^2->real^1`;
                        `ns_bp_join Xq Xm Pii (ns_bp_press Pi0 (F2:real^2->real^1))`] THEN
  REWRITE_TAC[ns_bp_ctx] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_BP_S123_FCERT THEN
  MAP_EVERY EXISTS_TAC [`XR * exp(--(&5))`; `d0:real`; `W2:real^2->bool`; `Vi:real^2->bool`;
                        `OO:real^2->bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC
);;

let NS_BP_STEPS123 = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo /\
     ns_bp_outer_edge h Rstar xtail cinf Fo Uo
     ==> ?Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
          Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
           ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
                     Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S123_INNER) THEN
  DISCH_THEN(X_CHOOSE_THEN `Lam:real` (X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `XR:real`
    (X_CHOOSE_THEN `t1:real` (X_CHOOSE_THEN `Xan:real` (X_CHOOSE_THEN `Fi:real^2->real^1`
    (X_CHOOSE_THEN `Ui:real^2->real^1` (X_CHOOSE_THEN `Pii:real^2->real^1`
     STRIP_ASSUME_TAC)))))))) THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Rstar:real`; `Pi0:real->real`;
                 `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
                 `cpatch:real->real`; `cinf:real->real`; `Fo:real->real^2->real^1`;
                 `Uo:real->real^2->real^1`; `Lam:real`; `C:real`; `XR:real`; `t1:real`;
                 `Xan:real`; `Fi:real^2->real^1`; `Ui:real^2->real^1`; `Pii:real^2->real^1`]
                NS_BP_STEPS123_GIVEN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Xq:real` (X_CHOOSE_THEN `Xm:real` (X_CHOOSE_THEN `Y1:real`
    (X_CHOOSE_THEN `Ff:real^2->real^1` (X_CHOOSE_THEN `Uf:real^2->real^1`
    (X_CHOOSE_THEN `Pif:real^2->real^1` ASSUME_TAC)))))) THEN
  MAP_EVERY EXISTS_TAC [`Lam:real`; `C:real`; `XR:real`; `t1:real`; `Xan:real`;
                        `Fi:real^2->real^1`; `Ui:real^2->real^1`; `Pii:real^2->real^1`;
                        `Xq:real`; `Xm:real`; `Y1:real`; `Ff:real^2->real^1`; `Uf:real^2->real^1`;
                        `Pif:real^2->real^1`] THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* Theorem 4.6.                                                              *)
(* ========================================================================= *)

let NS_BP_THEOREM_4_6 = prove
 (`NS_THEOREM_4_6_STATEMENT`,
  X_CHOOSE_THEN `h:real` (X_CHOOSE_THEN `lam:real` (X_CHOOSE_THEN `Pstar:real`
   (X_CHOOSE_THEN `Md:real` (X_CHOOSE_THEN `Rstar:real`
   (X_CHOOSE_THEN `Pi0:real->real` (X_CHOOSE_THEN `xgood:real`
   (X_CHOOSE_THEN `xv:real` (X_CHOOSE_THEN `xtail:real`
   (X_CHOOSE_THEN `al:num->real` (X_CHOOSE_THEN `be:num->real`
   (X_CHOOSE_THEN `cpatch:real->real` (X_CHOOSE_THEN `cinf:real->real`
   (X_CHOOSE_THEN `Fo:real->real^2->real^1` (X_CHOOSE_THEN `Uo:real->real^2->real^1`
    STRIP_ASSUME_TAC)))))))))))))) NS_LEMMA_4_9 THEN
  MP_TAC(SPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Rstar:real`;
                `Pi0:real->real`; `xgood:real`; `xv:real`; `xtail:real`;
                `al:num->real`; `be:num->real`; `cpatch:real->real`; `cinf:real->real`;
                `Fo:real->real^2->real^1`; `Uo:real->real^2->real^1`] NS_BP_STEPS123) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_STEP4) THEN
  DISCH_THEN(X_CHOOSE_TAC `Xan':real`) THEN
  REWRITE_TAC[NS_THEOREM_4_6_STATEMENT] THEN
  MAP_EVERY EXISTS_TAC
   [`h:real`; `lam:real`; `&4 / Lam`; `exp(&3) * XR * xtail`; `Xan':real`; `XR * xv`;
    `(cinf:real->real) XR`; `(cpatch:real->real) XR`;
    `XR * (&2 * (al:num->real) 3 + (be:num->real) 3) / &3`;
    `XR * ((al:num->real) 3 + &2 * (be:num->real) 3) / &3`;
    `XR * (&2 * (al:num->real) 4 + (be:num->real) 4) / &3`;
    `XR * ((al:num->real) 4 + &2 * (be:num->real) 4) / &3`;
    `Ff:real^2->real^1`; `Uf:real^2->real^1`; `Pif:real^2->real^1`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f6: the extended statement NS_THEOREM_4_6X_STATEMENT             *)
(* (ns_iface46x.ml): Theorem 4.6 with (G1) U(0,0) <> 0, (G2) the terminal    *)
(* collar ns_p55_terminal, (G3) the uniform analytic collar                  *)
(* ns_p55_uniform_collar, and the explicit flat weight (6.23) with           *)
(* aa = t1^2, ab = 4.                                                        *)
(* ========================================================================= *)

(* Step 4 with the analytic collar end (Xa + Xq) / 2 made explicit.          *)
let NS_BP_STEP4_X = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ns_leading_profiles h lam (&4 / Lam) (exp(&3) * XR * xtail) ((&4 / Lam + Xq) / &2)
                  (XR * xv) (cinf XR) (cpatch XR)
                  (XR * (&2 * al 3 + be 3) / &3) (XR * (al 3 + &2 * be 3) / &3)
                  (XR * (&2 * al 4 + be 4) / &3) (XR * (al 4 + &2 * be 4) / &3) Ff Uf Pif`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_leading_profiles] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   (map (fun l -> MATCH_MP l th)
        [NS_BP_S4_ARITH; NS_BP_S4_REG; NS_BP_S4_MISC; NS_BP_S4_ANALYTIC;
         NS_BP_S4_T0_SUPPORT; NS_BP_S4_LOWER; NS_BP_S4_NMAP; NS_BP_S4_ZETA_IFACE;
         NS_BP_S4_EXTERIOR])));;

(* G1: the axial velocity at the axis point (0, 0) is j0 > 0.               *)
let NS_BP_S4X_AXIS = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ns_bp_inner_x h Xan Fi Ui Pii
     ==> ~(ns_pv Uf (&0) (&0) = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  REWRITE_TAC[ns_bp_inner_x] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `j0:real` STRIP_ASSUME_TAC) (K ALL_TAC)) THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_fcert] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_pv (Uf:real^2->real^1) (&0) (&0) = ns_pv (Ui:real^2->real^1) (&0) (&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pv] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[&0; &0]:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `(w:real^2)$1 < Xm`)) (concl th))) THEN
    REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&0` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `j0:real`)) (concl th))) THEN
  REWRITE_TAC[REAL_ABS_0; REAL_POS] THEN DISCH_THEN SUBST1_TAC THEN ASM_REAL_ARITH_TAC);;

(* G3: the uniform analytic collar of the final profile on [0, (Xa+Xq)/2]. *)
let NS_BP_S4X_UCOLLAR = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ns_bp_inner_x h Xan Fi Ui Pii
     ==> ns_p55_uniform_collar h ((&4 / Lam + Xq) / &2) Ff Uf Pif`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  REWRITE_TAC[ns_bp_inner_x; ns_p55_uniform_collar] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `Om:complex->bool` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                 (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                 (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                 Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                 Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
  REWRITE_TAC[ns_bp_ctx; ns_bp_fcert] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w:real^2. w$1 < Xq ==> (Ff:real^2->real^1) w = (Fi:real^2->real^1) w /\
                                       (Uf:real^2->real^1) w = (Ui:real^2->real^1) w /\
                                       (Pif:real^2->real^1) w = (Pii:real^2->real^1) w`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:real^2)$1 < Xm` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(Pif:real^2->real^1) w = (Pii:real^2->real^1) w` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `(Pii:real^2->real^1) w`)) (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(Ff:real^2->real^1) w = (Fi:real^2->real^1) w /\
                  (Uf:real^2->real^1) w = (Ui:real^2->real^1) w` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `(w:real^2)$1 < Xm`)) (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w$1 < Xq
                ==> (\w. lift(ns_profV0X h Uf (w$1) (w$2))) w =
                    (\w. lift(ns_profV0X h Ui (w$1) (w$2))) w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Ff:real^2->real^1`; `Uf:real^2->real^1`; `Pif:real^2->real^1`;
                   `Fi:real^2->real^1`; `Ui:real^2->real^1`; `Pii:real^2->real^1`;
                   `Xq:real`; `(w:real^2)$1`; `(w:real^2)$2`] NS_BP_LOCAL_REGULAR) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `Om:complex->bool` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `g:real^2->real^1`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?g':real^2->real^1.
      (g' = Fi \/ g' = Ui \/ g' = Pii \/ g' = (\w:real^2. lift(ns_profV0X h Ui (w$1) (w$2)))) /\
      (!w:real^2. w$1 < Xq ==> g w = g' w)`
  (X_CHOOSE_THEN `g':real^2->real^1` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST1_TAC (DISJ_CASES_THEN2 SUBST1_TAC
      (DISJ_CASES_THEN2 SUBST1_TAC SUBST1_TAC))) THENL
     [EXISTS_TAC `Fi:real^2->real^1` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `Ui:real^2->real^1` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `Pii:real^2->real^1` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `\w:real^2. lift(ns_profV0X h Ui (w$1) (w$2))` THEN
      CONJ_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `g':real^2->real^1`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `holomorphic_on`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:real->complex->complex` (X_CHOOSE_THEN `B:real` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`G:real->complex->complex`; `B:real`] THEN
  X_GEN_TAC `X:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `X < Xq` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `G:real->complex->complex`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `eta:real` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`REPLICATE j 1`; `g':real^2->real^1`; `g:real^2->real^1`; `{w:real^2 | w$1 < Xq}`]
                NS_BP_ITERATED_PARTIAL_LOCAL_OPEN) THEN
  ASM_SIMP_TAC[NS_BP_HALFPLANE_OPEN; IN_ELIM_THM; VECTOR_2]);;

(* G2: the terminal collar of the final profile at Xb = e^3 XR xtail.       *)
let NS_BP_S4X_TERMINAL = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
    Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1).
     ns_bp_ctx h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
               Lam C XR t1 Xan Fi Ui Pii Xq Xm Y1 Ff Uf Pif
     ==> ns_bp_outer_term h Rstar xtail cinf Fo
     ==> ns_p55_terminal h (&4 / Lam) (exp(&3) * XR * xtail) (cinf XR) Ff Uf Pif`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_ZETA_LOWER) THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `Rstar <= XR /\
                (!w:real^2. Y1 <= w$1 ==> (Ff:real^2->real^1) w = (Fo:real->real^2->real^1) XR w)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
                   (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
                   (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                   Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
                   Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1)` THEN
    REWRITE_TAC[ns_bp_ctx; ns_bp_fcert] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `XR * xv < XR * xtail` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_bp_outer_term] THEN DISCH_THEN(MP_TAC o SPEC `XR:real`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Xt:real` (X_CHOOSE_THEN `g:real->real` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[ns_p55_terminal] THEN
  MAP_EVERY EXISTS_TAC [`Xt:real`; `g:real->real`;
                        `c0 * exp(--(t1 pow 2 / log(Xt / (&4 / Lam)) pow 2))`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&4 / Lam < Xt` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&4 / Lam < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `ns_profE (Ff:real^2->real^1) X eta = ns_profE ((Fo:real->real^2->real^1) XR) X eta`
    SUBST1_TAC THENL
     [REWRITE_TAC[ns_profE; ns_pv] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `Y1 <= (w:real^2)$1`)) (concl th))) THEN
      REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `c0 * ns_flatw (t1 pow 2) (&4) (&4 / Lam) (exp(&3) * XR * xtail) X` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[NS_BP_FLATW_EQ] THEN
  REWRITE_TAC[REAL_ARITH `--(&4) / y = --(&4 / y)`; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MATCH_MP_TAC NS_BP_EXPW_MONO THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* Theorem 4.6, extended statement.                                          *)
(* ========================================================================= *)

let NS_BP46_THEOREM_4_6X = prove
 (`NS_THEOREM_4_6X_STATEMENT`,
  X_CHOOSE_THEN `h:real` (X_CHOOSE_THEN `lam:real` (X_CHOOSE_THEN `Pstar:real`
   (X_CHOOSE_THEN `Md:real` (X_CHOOSE_THEN `Rstar:real`
   (X_CHOOSE_THEN `Pi0:real->real` (X_CHOOSE_THEN `xgood:real`
   (X_CHOOSE_THEN `xv:real` (X_CHOOSE_THEN `xtail:real`
   (X_CHOOSE_THEN `al:num->real` (X_CHOOSE_THEN `be:num->real`
   (X_CHOOSE_THEN `cpatch:real->real` (X_CHOOSE_THEN `cinf:real->real`
   (X_CHOOSE_THEN `Fo:real->real^2->real^1` (X_CHOOSE_THEN `Uo:real->real^2->real^1`
    STRIP_ASSUME_TAC)))))))))))))) NS_LEMMA_4_9 THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S123_INNERX) THEN
  DISCH_THEN(X_CHOOSE_THEN `Lam:real` (X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `XR:real`
    (X_CHOOSE_THEN `t1:real` (X_CHOOSE_THEN `Xan:real` (X_CHOOSE_THEN `Fi:real^2->real^1`
    (X_CHOOSE_THEN `Ui:real^2->real^1` (X_CHOOSE_THEN `Pii:real^2->real^1`
     STRIP_ASSUME_TAC)))))))) THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Rstar:real`; `Pi0:real->real`;
                 `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
                 `cpatch:real->real`; `cinf:real->real`; `Fo:real->real^2->real^1`;
                 `Uo:real->real^2->real^1`; `Lam:real`; `C:real`; `XR:real`; `t1:real`;
                 `Xan:real`; `Fi:real^2->real^1`; `Ui:real^2->real^1`; `Pii:real^2->real^1`]
                NS_BP_STEPS123_GIVEN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Xq:real` (X_CHOOSE_THEN `Xm:real` (X_CHOOSE_THEN `Y1:real`
    (X_CHOOSE_THEN `Ff:real^2->real^1` (X_CHOOSE_THEN `Uf:real^2->real^1`
    (X_CHOOSE_THEN `Pif:real^2->real^1` ASSUME_TAC)))))) THEN
  REWRITE_TAC[NS_THEOREM_4_6X_STATEMENT] THEN
  MAP_EVERY EXISTS_TAC
   [`h:real`; `lam:real`; `&4 / Lam`; `exp(&3) * XR * xtail`; `(&4 / Lam + Xq) / &2`; `XR * xv`;
    `(cinf:real->real) XR`; `(cpatch:real->real) XR`;
    `XR * (&2 * (al:num->real) 3 + (be:num->real) 3) / &3`;
    `XR * ((al:num->real) 3 + &2 * (be:num->real) 3) / &3`;
    `XR * (&2 * (al:num->real) 4 + (be:num->real) 4) / &3`;
    `XR * ((al:num->real) 4 + &2 * (be:num->real) 4) / &3`;
    `Ff:real^2->real^1`; `Uf:real^2->real^1`; `Pif:real^2->real^1`; `t1 pow 2`; `&4`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP NS_BP_STEP4_X);
    FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4X_AXIS) THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4X_TERMINAL) THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4X_UCOLLAR) THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP NS_BP_S4_PARAMS) THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    REAL_ARITH_TAC;
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP NS_BP_S4_ZETA_LOWER);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP NS_BP_S4_ZETA_DERIV)]);;

