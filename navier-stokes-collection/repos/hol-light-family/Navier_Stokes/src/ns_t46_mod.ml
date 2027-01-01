(* ========================================================================= *)
(* File ns_t46_mod.ml: Step 2 of the proof of Theorem 4.6 (paper Section     *)
(* 4.6, Step 2, (4.38)-(4.41); = Prop C.2, the modulation part), the         *)
(* theorem NS_BP_MODULATION.                                                 *)
(*   f0: header and infrastructure copied (renamed NS_T46MOD_) from          *)
(*       ns_t46_asm.ml;                                                      *)
(*   f1-f8: the modulation.                                                  *)
(* ========================================================================= *)

needs "src/ns_t46_base.ml";;
needs "src/ns_t46_l44.ml";;
needs "src/ns_t46_l411.ml";;

prioritize_real();;

type_invention_error := true;;

(* Lemma 4.4 (ii), the stability half of Lemma 4.4 (as in ns_t46_asm.ml). *)
let NS_T46MOD_LEMMA_4_4_II = CONJUNCT2 NS_LEMMA_4_4;;

(* Copied from ns_t46_asm.ml (NS_BP_CSTRIP_INTERVAL), renamed. *)
let NS_T46MOD_CSTRIP_INTERVAL = prove
 (`!a b. ns_bp_cstrip a b = interval[vector[a; -- &1], vector[b; &1]]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_bp_cstrip; EXTENSION; IN_ELIM_THM; IN_INTERVAL; DIMINDEX_2;
              FORALL_2; VECTOR_2] THEN
  REAL_ARITH_TAC);;

(* Copied from ns_t46_asm.ml (NS_BP_CSTRIP_COMPACT), renamed. *)
let NS_T46MOD_CSTRIP_COMPACT = prove
 (`!a b. compact(ns_bp_cstrip a b)`,
  REWRITE_TAC[NS_T46MOD_CSTRIP_INTERVAL; COMPACT_INTERVAL]);;

(* Copied from ns_t46_asm.ml (NS_BP_IN_CSTRIP), renamed. *)
let NS_T46MOD_IN_CSTRIP = prove
 (`!a b X eta. vector[X; eta] IN ns_bp_cstrip a b <=>
               a <= X /\ X <= b /\ abs eta <= &1`,
  REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM; VECTOR_2]);;

(* Copied from ns_t46_asm.ml (NS_BP_THICKEN), renamed. *)
(* A compact subset of an open set has a uniform neighbourhood inside it.   *)
let NS_T46MOD_THICKEN = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_CONTINUOUS_BOUNDED), renamed. *)
(* A continuous map is bounded on a compact set.                            *)
let NS_T46MOD_CONTINUOUS_BOUNDED = prove
 (`!(f:real^M->real^N) k.
     compact k /\ f continuous_on k ==> ?B. !x. x IN k ==> norm(f x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `k:real^M->bool`] COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE]);;

(* Copied from ns_t46_asm.ml (NS_BP_ITERATED_PARTIAL_BOUNDED), renamed. *)
(* Iterated partials of a map smooth near a compact set are bounded there. *)
let NS_T46MOD_ITERATED_PARTIAL_BOUNDED = prove
 (`!(f:real^M->real^N) v k l.
     open v /\ smooth_map_on v f /\ compact k /\ k SUBSET v
     ==> ?B. !x. x IN k ==> norm(iterated_partial l f x) <= B`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46MOD_CONTINUOUS_BOUNDED THEN
  ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `v:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[]);;

(* Copied from ns_t46_asm.ml (NS_BP_CONTINUOUS_POS_LBOUND), renamed. *)
(* A continuous positive real function has a positive lower bound on a      *)
(* nonempty compact set; stated so that the empty case is harmless.         *)
let NS_T46MOD_CONTINUOUS_POS_LBOUND = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_HALFPLANE_OPEN), renamed. *)
let NS_T46MOD_HALFPLANE_OPEN = prove
 (`!c. open {w:real^2 | w$1 < c}`,
  GEN_TAC THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT]);;

(* Copied from ns_t46_asm.ml (NS_BP_REAL_CONT_TAC), renamed. *)
let NS_T46MOD_REAL_CONT_TAC =
  REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_DIV ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_POW) THEN REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; REAL_CONTINUOUS_ON_ID;
                  REAL_OF_NUM_EQ; ARITH_EQ];;

(* Copied from ns_t46_asm.ml (NS_BP_PD_MUL), renamed. *)
(* Partial derivatives of products of real-valued profile maps.            *)
let NS_T46MOD_PD_MUL = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_PD_COORD), renamed. *)
let NS_T46MOD_PD_COORD = prove
 (`!i k w. 1 <= k /\ k <= 2
           ==> drop(partial_derivative i (\y:real^2. lift(y$k)) w) = (basis i:real^2)$k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `linear (\y:real^2. lift(y$k))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_PD_CMUL), renamed. *)
let NS_T46MOD_PD_CMUL = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_PD_SUB), renamed. *)
let NS_T46MOD_PD_SUB = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_PETA_INTEGRANDS), renamed. *)
let NS_T46MOD_PETA_INTEGRANDS = prove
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
   [SIMP_TAC[NS_T46MOD_PD_COORD; ARITH; BASIS_COMPONENT; DIMINDEX_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y:real^2. lift(&2 * y$1))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `&2`; `\y:real^2. lift(y$1)`] SMOOTH_MAP_ON_LIFT_CMUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `drop(partial_derivative 2 (\y:real^2. lift(&2 * y$1)) w) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`; `&2`; `2`; `w:real^2`]
                  NS_T46MOD_PD_CMUL) THEN ASM_REWRITE_TAC[LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(&2 * y$1)`; `Fp:real^2->real^1`]
                  SMOOTH_MAP_ON_LIFT_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_peta (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))) x eta =
                &2 * x * ns_peta Fp x eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(&2 * y$1)`; `Fp:real^2->real^1`;
                   `2`; `w:real^2`] NS_T46MOD_PD_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`;
                   `\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                   `2`; `w:real^2`] NS_T46MOD_PD_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `ns_peta (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))) x eta =
                 &2 * x * ns_peta Fp x eta` THEN
    REWRITE_TAC[ns_peta; ns_pv; ns_profH] THEN ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN
    DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(drop((U:real^2->real^1) y) pow 2)`;
                   `\y. lift((y:real^2)$1 * drop((Fp:real^2->real^1) y) pow 2)`;
                   `2`; `w:real^2`] NS_T46MOD_PD_SUB) THEN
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
                     `2`; `w:real^2`] NS_T46MOD_PD_MUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`;
                   `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`; `2`; `w:real^2`] NS_T46MOD_PD_MUL) THEN
    ASM_SIMP_TAC[LIFT_DROP; SMOOTH_MAP_ON_LIFT_POW] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `drop(partial_derivative 2 (\y. lift(drop((Fp:real^2->real^1) y) pow 2)) w) =
                  &2 * drop(Fp w) * drop(partial_derivative 2 Fp w)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN
      MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`;
                     `2`; `w:real^2`] NS_T46MOD_PD_MUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ns_pv] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_peta; ns_pv; REAL_POW_2] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`;
                   `2`; `w:real^2`] NS_T46MOD_PD_MUL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* Copied from ns_t46_asm.ml (NS_BP_MOM_INTEGRAND_EQ), renamed. *)
let NS_T46MOD_MOM_INTEGRAND_EQ = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_MOM_GEN), renamed. *)
let NS_T46MOD_MOM_GEN = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_SEGMENT_IN), renamed. *)
let NS_T46MOD_SEGMENT_IN = prove
 (`!V X eta x. ns_bp_star V /\ vector[X;eta] IN V /\ &0 < X /\ &0 <= x /\ x <= X
               ==> vector[x;eta]:real^2 IN V`,
  REWRITE_TAC[ns_bp_star] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`vector[X;eta]:real^2`; `x / X`]) THEN
  ASM_SIMP_TAC[VECTOR_2; IN_REAL_INTERVAL; REAL_LE_DIV; REAL_LT_IMP_LE;
               REAL_LE_LDIV_EQ; REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_MUL_LID]);;

(* Copied from ns_t46_asm.ml (NS_BP_MOM_SMOOTH_DETA), renamed. *)
let NS_T46MOD_MOM_SMOOTH_DETA = prove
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
  MP_TAC(SPECL [`Fp:real^2->real^1`; `U:real^2->real^1`] NS_T46MOD_MOM_INTEGRAND_EQ) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `ns_momM (U:real^2->real^1)`]
                NS_T46MOD_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                 `ns_momI (Fp:real^2->real^1)`] NS_T46MOD_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `\y. lift(drop((U:real^2->real^1) y) * &2 * y$1 * drop((Fp:real^2->real^1) y))`;
                 `ns_momJ (Fp:real^2->real^1) (U:real^2->real^1)`] NS_T46MOD_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `\y. lift(drop((U:real^2->real^1) y) pow 2 - y$1 * drop((Fp:real^2->real^1) y) pow 2)`;
                 `ns_momS (Fp:real^2->real^1) (U:real^2->real^1)`] NS_T46MOD_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`;
                 `ns_momCp (Fp:real^2->real^1)`] NS_T46MOD_MOM_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `x:real`; `eta:real`]
                NS_T46MOD_PETA_INTEGRANDS) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46MOD_SEGMENT_IN THEN
     EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[];
     SIMP_TAC[]]));;

(* Copied from ns_t46_asm.ml (NS_BP_BOX_OPEN), renamed. *)
let NS_T46MOD_BOX_OPEN = prove
 (`!a b e. open(ns_bp_box a b e)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_bp_box a b e =
                {w:real^2 | w$1 > a} INTER {w | w$1 < b} INTER
                {w | w$2 < e} INTER {w | w$2 > --e}` SUBST1_TAC THENL
   [REWRITE_TAC[ns_bp_box; EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

(* Copied from ns_t46_asm.ml (NS_BP_SCALE_BETWEEN), renamed. *)
let NS_T46MOD_SCALE_BETWEEN = prove
 (`!s x. &0 <= s /\ s <= &1 ==> min (&0) x <= s * x /\ s * x <= max (&0) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:real`; `x:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&1 - s`; `x:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`s:real`; `--x`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&1 - s`; `--x`] REAL_LE_MUL) THEN
  ASM_CASES_TAC `&0 <= x` THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

(* Copied from ns_t46_asm.ml (NS_BP_BOX_STAR), renamed. *)
let NS_T46MOD_BOX_STAR = prove
 (`!a b e. a < &0 /\ &0 < b ==> ns_bp_star(ns_bp_box a b e)`,
  REWRITE_TAC[ns_bp_star; ns_bp_box; IN_ELIM_THM; VECTOR_2; IN_REAL_INTERVAL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:real`; `(w:real^2)$1`] NS_T46MOD_SCALE_BETWEEN) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* Copied from ns_t46_asm.ml (NS_BP_HALFSTRIP_BOX), renamed. *)
let NS_T46MOD_HALFSTRIP_BOX = prove
 (`!W a R. open W /\ ns_bp_chalf a SUBSET W /\ a < R
           ==> ?e. &0 < e /\ ns_bp_box (a - e) R (&1 + e) SUBSET W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_cstrip a R`; `W:real^2->bool`] NS_T46MOD_THICKEN) THEN
  REWRITE_TAC[NS_T46MOD_CSTRIP_COMPACT] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ns_bp_chalf a` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_bp_cstrip; ns_bp_chalf; SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `vector[max a (min R ((y:real^2)$1)); max (-- &1) (min (&1) (y$2))]:real^2` THEN
  REWRITE_TAC[NS_T46MOD_IN_CSTRIP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist] THEN
  MP_TAC(ISPEC `vector[max a (min R ((y:real^2)$1));
                       max (-- &1) (min (&1) (y$2))] - y:real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

(* Copied from ns_t46_asm.ml (NS_BP_CSTRIP_BOX), renamed. *)
let NS_T46MOD_CSTRIP_BOX = prove
 (`!W a b. open W /\ ns_bp_cstrip a b SUBSET W /\ a < b
           ==> ?e. &0 < e /\ ns_bp_box (a - e) b (&1 + e) SUBSET W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_cstrip a b`; `W:real^2->bool`] NS_T46MOD_THICKEN) THEN
  ASM_REWRITE_TAC[NS_T46MOD_CSTRIP_COMPACT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `vector[max a (min b ((y:real^2)$1)); max (-- &1) (min (&1) (y$2))]:real^2` THEN
  REWRITE_TAC[NS_T46MOD_IN_CSTRIP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist] THEN
  MP_TAC(ISPEC `vector[max a (min b ((y:real^2)$1));
                       max (-- &1) (min (&1) (y$2))] - y:real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

(* Copied from ns_t46_asm.ml (NS_BP_OPEN_POSITIVE), renamed. *)
(* A map continuous on an open set: the points where it is positive form an  *)
(* open set.                                                                 *)
let NS_T46MOD_OPEN_POSITIVE = prove
 (`!(f:real^2->real^1) W. open W /\ f continuous_on W
                          ==> open {w | w IN W /\ &0 < drop(f w)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real^1`; `W:real^2->bool`; `{y:real^1 | &0 < drop y}`]
                CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; OPEN_DROP_POSITIVE]);;

(* Copied from ns_t46_asm.ml (NS_BP_SMOOTH_LOCAL), renamed. *)
let NS_T46MOD_SMOOTH_LOCAL = prove
 (`!s (f:real^M->real^N).
     open s /\ (!x. x IN s ==> ?t. open t /\ x IN t /\ t SUBSET s /\ smooth_map_on t f)
     ==> smooth_map_on s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[smooth_map_on]);;

(* Copied from ns_t46_asm.ml (NS_BP_LIFT_COMP_SMOOTH), renamed. *)
let NS_T46MOD_LIFT_COMP_SMOOTH = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_INTEGRANDS_INTEGRABLE), renamed. *)
let NS_T46MOD_INTEGRANDS_INTEGRABLE = prove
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
      REWRITE_TAC[ns_profH] THEN NS_T46MOD_REAL_CONT_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
  EXISTS_TAC `\x. ns_pv (U:real^2->real^1) x eta pow 2 - x * ns_pv (Fp:real^2->real^1) x eta pow 2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[NSMF_PROFE_SQ] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_T46MOD_REAL_CONT_TAC]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_ADD), renamed. *)
let NS_T46MOD_SL_ADD = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_SUB), renamed. *)
let NS_T46MOD_SL_SUB = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_SUB) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_MUL), renamed. *)
let NS_T46MOD_SL_MUL = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_NEG), renamed. *)
let NS_T46MOD_SL_NEG = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_POW), renamed. *)
let NS_T46MOD_SL_POW = prove
 (`!s (f:real^M->real) n. open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `n:num`] SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_DIV), renamed. *)
let NS_T46MOD_SL_DIV = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
     (!x. x IN s ==> ~(g x = &0))
     ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_DIV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_EXP), renamed. *)
let NS_T46MOD_SL_EXP = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(exp(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_EXP) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_CONST), renamed. *)
let NS_T46MOD_SL_CONST = prove
 (`!s c. smooth_map_on s (\x:real^M. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_COORD), renamed. *)
let NS_T46MOD_SL_COORD = prove
 (`!s k. open s ==> smooth_map_on s (\x:real^M. lift(x$k))`,
  REWRITE_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_DROP), renamed. *)
let NS_T46MOD_SL_DROP = prove
 (`!s (f:real^M->real^1). smooth_map_on s f ==> smooth_map_on s (\x. lift(drop(f x)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_SQRT), renamed. *)
let NS_T46MOD_SL_SQRT = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_SQRT) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_VECTOR2_ETA), renamed. *)
let NS_T46MOD_VECTOR2_ETA = prove
 (`!w:real^2. vector[w$1; w$2] = w`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

(* Copied from ns_t46_asm.ml (NS_BP_SMOOTH_LIFT_TAC2), renamed. *)
let NS_T46MOD_SMOOTH_LIFT_TAC2 =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_T46MOD_SL_ADD ORELSE MATCH_MP_TAC NS_T46MOD_SL_SUB ORELSE
          MATCH_MP_TAC NS_T46MOD_SL_MUL ORELSE MATCH_MP_TAC NS_T46MOD_SL_NEG ORELSE
          MATCH_MP_TAC NS_T46MOD_SL_POW ORELSE MATCH_MP_TAC NS_T46MOD_SL_EXP ORELSE
          MATCH_MP_TAC NS_T46MOD_SL_DIV ORELSE MATCH_MP_TAC NS_T46MOD_SL_SQRT ORELSE
          MATCH_MP_TAC NS_T46MOD_SL_DROP) THEN REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_T46MOD_SL_CONST; NS_T46MOD_SL_COORD];;

(* Copied from ns_t46_asm.ml (NS_BP_SHEAR_SMOOTH), renamed. *)
(* The shear coefficients a and bs (4.11) are smooth where F > 0, X > 0.   *)
let NS_T46MOD_SHEAR_SMOOTH = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1).
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     (!w. w IN V ==> &0 < drop(Fp w) /\ &0 < w$1)
     ==> smooth_map_on V (\w. lift(ns_profa Fp (w$1) (w$2))) /\
         smooth_map_on V (\w. lift(ns_profbs Fp U (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_profa; ns_profbs; ns_profE; ns_pX; ns_pv; NS_T46MOD_VECTOR2_ETA] THEN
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
  NS_T46MOD_SMOOTH_LIFT_TAC2 THEN ASM_REWRITE_TAC[ETA_AX]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_LOG), renamed. *)
let NS_T46MOD_SL_LOG = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(log(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_LOG) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_SMOOTH_LIFT_TAC3), renamed. *)
let NS_T46MOD_SMOOTH_LIFT_TAC3 =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_T46MOD_SL_ADD ORELSE MATCH_MP_TAC NS_T46MOD_SL_SUB ORELSE
          MATCH_MP_TAC NS_T46MOD_SL_MUL ORELSE MATCH_MP_TAC NS_T46MOD_SL_NEG ORELSE
          MATCH_MP_TAC NS_T46MOD_SL_POW ORELSE MATCH_MP_TAC NS_T46MOD_SL_EXP ORELSE
          MATCH_MP_TAC NS_T46MOD_SL_DIV ORELSE MATCH_MP_TAC NS_T46MOD_SL_SQRT ORELSE
          MATCH_MP_TAC NS_T46MOD_SL_LOG ORELSE MATCH_MP_TAC NS_T46MOD_SL_DROP) THEN REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_T46MOD_SL_CONST; NS_T46MOD_SL_COORD];;

(* Copied from ns_t46_asm.ml (NS_BP_SMOOTH_UNION), renamed. *)
let NS_T46MOD_SMOOTH_UNION = prove
 (`!s t (f:real^M->real^N).
     open s /\ open t /\ smooth_map_on s f /\ smooth_map_on t f
     ==> smooth_map_on (s UNION t) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46MOD_SMOOTH_LOCAL THEN
  ASM_SIMP_TAC[OPEN_UNION; IN_UNION] THEN X_GEN_TAC `x:real^M` THEN STRIP_TAC THENL
   [EXISTS_TAC `s:real^M->bool`; EXISTS_TAC `t:real^M->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_UNION]);;

(* Copied from ns_t46_asm.ml (NS_BP_PSI_ADM), renamed. *)
let NS_T46MOD_PSI_ADM = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_PSI_SMOOTH), renamed. *)
let NS_T46MOD_PSI_SMOOTH = prove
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
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_bp_Psi; VECTOR_4] THEN NS_T46MOD_SMOOTH_LIFT_TAC2);;

(* Copied from ns_t46_asm.ml (NS_BP_PSI_STABLE_I), renamed. *)
let NS_T46MOD_PSI_STABLE_I = prove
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
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC NS_T46MOD_PSI_SMOOTH THEN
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

(* Copied from ns_t46_asm.ml (NS_BP_PSI_STABLE), renamed. *)
let NS_T46MOD_PSI_STABLE = prove
 (`!K mu. compact K /\ &0 < mu /\
          (!x:real^4 j. x IN K /\ 1 <= j /\ j <= 4 ==> mu <= (ns_bp_Psi (x$1) (x$2) (x$3) (x$4))$j)
          ==> ?d. &0 < d /\
                  !x y:real^4. x IN K /\ norm(y - x) < d
                               ==> ns_admissible_cone (y$1) (y$2) (y$3) (y$4)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun i -> MP_TAC(SPECL [`K:real^4->bool`; `mu:real`; i] NS_T46MOD_PSI_STABLE_I))
            [`1`; `2`; `3`; `4`] THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `d4:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d3:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (min d1 d2) (min d3 d4)` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NS_T46MOD_PSI_ADM; FORALL_4] THEN
  REPEAT CONJ_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < mu / &2 /\ mu / &2 <= x ==> &0 < x`) THEN
  (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `x:real^4` THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

(* Copied from ns_t46_asm.ml (NS_BP_HALF_BOXES), renamed. *)
let NS_T46MOD_HALF_BOXES = prove
 (`!(Fp:real^2->real^1) (U:real^2->real^1) W d0.
     &0 < d0 /\ open W /\ ns_bp_chalf (--d0) SUBSET W /\
     smooth_map_on W Fp /\ smooth_map_on W U /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv Fp X eta)
     ==> !R. &0 < R
             ==> ?V. open V /\ ns_bp_star V /\ ns_bp_cstrip (&0) R SUBSET V /\
                     (!w. w IN V ==> &0 < drop(Fp w)) /\
                     smooth_map_on V Fp /\ smooth_map_on V U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `R:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Fp:real^2->real^1`; `W:real^2->bool`] NS_T46MOD_OPEN_POSITIVE) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{w | w IN W /\ &0 < drop((Fp:real^2->real^1) w)}`; `&0`; `R + &1`]
                NS_T46MOD_CSTRIP_BOX) THEN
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
      ASM_REWRITE_TAC[ns_pv; NS_T46MOD_VECTOR2_ETA]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ns_bp_box (&0 - e) (R + &1) (&1 + e)` THEN
  REWRITE_TAC[NS_T46MOD_BOX_OPEN] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46MOD_BOX_STAR THEN ASM_REAL_ARITH_TAC;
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

(* Copied from ns_t46_asm.ml (NS_BP_SMOOTH_ON_UNIONS), renamed. *)
let NS_T46MOD_SMOOTH_ON_UNIONS = prove
 (`!(g:real^2->real^1) (VV:real->real^2->bool) TT.
     (!R. &0 < R ==> open(VV R) /\ smooth_map_on (VV R INTER {w:real^2 | &0 < w$1}) g) /\
     open TT
     ==> smooth_map_on (UNIONS {VV R INTER {w:real^2 | &0 < w$1} | &0 < R} INTER TT) g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46MOD_SMOOTH_LOCAL THEN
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

(* Copied from ns_t46_asm.ml (NS_BP_MOM_SMOOTH_HALF), renamed. *)
let NS_T46MOD_MOM_SMOOTH_HALF = prove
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
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46MOD_HALF_BOXES) THEN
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
  EXPAND_TAC "V" THEN MATCH_MP_TAC NS_T46MOD_SMOOTH_ON_UNIONS THEN REWRITE_TAC[OPEN_UNIV] THEN
  X_GEN_TAC `R:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `R:real` o check (fun th -> is_forall(concl th) &&
    can (find_term (aconv `VV:real->real^2->bool`)) (concl th) &&
    not (can (find_term (aconv `V:real^2->bool`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(VV:real->real^2->bool) R`; `Fp:real^2->real^1`; `U:real^2->real^1`]
                NS_T46MOD_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(VV:real->real^2->bool) R` THEN
  ASM_REWRITE_TAC[INTER_SUBSET]);;

(* Copied from ns_t46_asm.ml (NS_BP_REPL01), renamed. *)
let NS_T46MOD_REPL01 = prove
 (`!r. r <= 1 ==> REPLICATE r 2 = [] \/ REPLICATE r 2 = [2]`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `r = 0 \/ r = 1` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[REPLICATE; num_CONV `1`]);;

(* Copied from ns_t46_asm.ml (NS_BP_IP_BOUND01), renamed. *)
let NS_T46MOD_IP_BOUND01 = prove
 (`!(g:real^2->real^1) v k.
     open v /\ smooth_map_on v g /\ compact k /\ k SUBSET v
     ==> ?B. &0 <= B /\ !r w. r <= 1 /\ w IN k ==> norm(iterated_partial (REPLICATE r 2) g w) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^2->real^1`; `v:real^2->bool`; `k:real^2->bool`; `[]:num list`]
                NS_T46MOD_ITERATED_PARTIAL_BOUNDED) THEN
  MP_TAC(ISPECL [`g:real^2->real^1`; `v:real^2->bool`; `k:real^2->bool`; `[2]`]
                NS_T46MOD_ITERATED_PARTIAL_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `B1:real`) THEN DISCH_THEN(X_CHOOSE_TAC `B0:real`) THEN
  EXISTS_TAC `abs B0 + abs B1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP NS_T46MOD_REPL01) THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= b0 ==> x <= abs b0 + abs b1`) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC(REAL_ARITH `x <= b1 ==> x <= abs b0 + abs b1`) THEN ASM_SIMP_TAC[]]);;

(* Copied from ns_t46_asm.ml (NS_BP_IP_SUB01), renamed. *)
let NS_T46MOD_IP_SUB01 = prove
 (`!(f:real^2->real^1) g v w r.
     open v /\ smooth_map_on v f /\ smooth_map_on v g /\ w IN v /\ r <= 1
     ==> iterated_partial (REPLICATE r 2) (\x. f x - g x) w =
         iterated_partial (REPLICATE r 2) f w - iterated_partial (REPLICATE r 2) g w`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP NS_T46MOD_REPL01) THEN
  ASM_REWRITE_TAC[iterated_partial] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `v:real^2->bool` THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* Copied from ns_t46_asm.ml (NS_BP_EMAP_SMOOTH), renamed. *)
let NS_T46MOD_EMAP_SMOOTH = prove
 (`!V (Fp:real^2->real^1).
     open V /\ V SUBSET {w:real^2 | &0 < w$1} /\ smooth_map_on V Fp
     ==> smooth_map_on V (ns_bp_mmap (ns_profE Fp))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_mmap; ns_profE; ns_pv; NS_T46MOD_VECTOR2_ETA] THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> &0 < &2 * w$1` ASSUME_TAC THENL
   [UNDISCH_TAC `V SUBSET {w:real^2 | &0 < w$1}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[REAL_ARITH `&0 < x ==> &0 < &2 * x`];
    ALL_TAC] THEN
  NS_T46MOD_SMOOTH_LIFT_TAC2 THEN ASM_REWRITE_TAC[ETA_AX]);;

(* Copied from ns_t46_asm.ml (NS_BP_MMAP_SUB), renamed. *)
let NS_T46MOD_MMAP_SUB = prove
 (`!(m1:real->real->real) m2.
     (\w:real^2. lift(m2 (w$1) (w$2) - m1 (w$1) (w$2))) =
     (\w. ns_bp_mmap m2 w - ns_bp_mmap m1 w)`,
  REWRITE_TAC[FUN_EQ_THM; ns_bp_mmap; LIFT_SUB]);;

(* Copied from ns_t46_asm.ml (NS_BP_BOUND_CLOSE), renamed. *)
(* Bounds of the 15 maps of Lemma 4.4 (ii) for a pair close to a reference. *)
let NS_T46MOD_BOUND_CLOSE = prove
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
                   `r:num`] NS_T46MOD_IP_SUB01) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SUBSET]; DISCH_THEN SUBST1_TAC] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NORM_TRIANGLE_LE THEN
  MATCH_MP_TAC(REAL_ARITH `a <= d /\ b <= B ==> a + b <= B + d`) THEN ASM_SIMP_TAC[]);;

(* Copied from ns_t46_asm.ml (NS_BP_STAB), renamed. *)
let NS_T46MOD_STAB = prove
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
   [REWRITE_TAC[NS_T46MOD_CSTRIP_COMPACT]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (ns_bp_mmap (ns_profE (F1:real^2->real^1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46MOD_EMAP_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_bp_mmap (ns_profE (F1:real^2->real^1))`; `ns_bp_cstrip X0 X1`]
                NS_T46MOD_CONTINUOUS_POS_LBOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM; ns_bp_mmap; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `em:real` (STRIP_ASSUME_TAC o REWRITE_RULE[ns_bp_mmap; LIFT_DROP]))] THEN
  MAP_EVERY (fun (g,b) ->
    MP_TAC(ISPECL [g; `V:real^2->bool`; `ns_bp_cstrip X0 X1`] NS_T46MOD_IP_BOUND01) THEN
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
  MP_TAC(SPECL [`h:real`; `X0:real`; `X1:real`; `em / &2`; `Bd:real`; `0`] NS_T46MOD_LEMMA_4_4_II) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `min (&1) (em / &2)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`F2:real^2->real^1`; `U2:real^2->real^1`; `V2:real^2->bool`; `del:real`] THEN
  REWRITE_TAC[ns_bp_msmooth; ns_bp_mclose] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on V2 (ns_bp_mmap (ns_profE (F2:real^2->real^1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46MOD_EMAP_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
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
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NS_T46MOD_MMAP_SUB; ETA_AX] o check (fun th ->
    can (find_term (aconv `\w:real^2. (U2:real^2->real^1) w - (U1:real^2->real^1) w`))
        (concl th))) THEN
  MAP_EVERY (fun (g1,g2,b,b') ->
    MP_TAC(ISPECL [g1; g2; `VV:real^2->bool`; `ns_bp_cstrip X0 X1`; b; `del:real`]
                  NS_T46MOD_BOUND_CLOSE) THEN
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
  REWRITE_TAC[ARITH_RULE `0 + 1 = 1`; NS_T46MOD_MMAP_SUB; ETA_AX] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `VV:real^2->bool` THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `vector[X:real;eta]:real^2` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `em:real`)) (concl th))) THEN
      REWRITE_TAC[NS_T46MOD_IN_CSTRIP; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `vector[X:real;eta]:real^2`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term (aconv `\w:real^2. (U2:real^2->real^1) w - (U1:real^2->real^1) w`))
            (concl th))) THEN
      REWRITE_TAC[LE_0; REPLICATE; iterated_partial; NS_T46MOD_IN_CSTRIP; ns_bp_mmap; VECTOR_2;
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
  REWRITE_TAC[LE_0; REPLICATE; iterated_partial; NS_T46MOD_IN_CSTRIP; ns_bp_mmap; VECTOR_2;
              GSYM LIFT_SUB; NORM_LIFT] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* Copied from ns_t46_asm.ml (NS_BP_PS_SMOOTH), renamed. *)
(* The moment-form ps and the shear coefficients are smooth for a pair with  *)
(* smooth moment maps (F > 0, X > 0, abs eta < 2 so that L > 0).             *)
let NS_T46MOD_PS_SMOOTH = prove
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
   [REWRITE_TAC[ns_bp_press] THEN MATCH_MP_TAC NS_T46MOD_SL_ADD THEN ASM_REWRITE_TAC[] THEN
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
              ns_pX; ns_peta; NS_T46MOD_VECTOR2_ETA] THEN
  NS_T46MOD_SMOOTH_LIFT_TAC2 THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ; ETA_AX]);;

(* Copied from ns_t46_asm.ml (NS_BP_SMOOTH_VECTOR4), renamed. *)
let NS_T46MOD_SMOOTH_VECTOR4 = prove
 (`!s (f1:real^M->real) f2 f3 f4.
     open s /\ smooth_map_on s (\x. lift(f1 x)) /\ smooth_map_on s (\x. lift(f2 x)) /\
     smooth_map_on s (\x. lift(f3 x)) /\ smooth_map_on s (\x. lift(f4 x))
     ==> smooth_map_on s (\x. vector[f1 x; f2 x; f3 x; f4 x]:real^4)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. vector[f1 x; f2 x; f3 x; f4 x]:real^4`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN ASM_REWRITE_TAC[]);;

(* Copied from ns_t46_asm.ml (NS_BP_MCLOSE_PW), renamed. *)
(* Closeness in the sense of Lemma 4.4 (ii) from pointwise bounds of values  *)
(* and eta-derivatives.                                                       *)
let NS_T46MOD_MCLOSE_PW = prove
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
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46MOD_EMAP_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_bp_mclose; NS_T46MOD_MMAP_SUB; ETA_AX] THEN
  MAP_EVERY X_GEN_TAC [`r:num`; `w:real^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:real^2) IN V` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `del:real`)) (concl th))) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(w:real^2) IN ns_bp_cstrip X0 X1` THEN
    REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (g2,g1) ->
    MP_TAC(ISPECL [g2; g1; `V:real^2->bool`; `w:real^2`; `r:num`] NS_T46MOD_IP_SUB01) THEN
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
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP NS_T46MOD_REPL01) THEN
  ASM_REWRITE_TAC[iterated_partial] THEN
  REWRITE_TAC[ns_bp_mmap; ns_bp_deta; ns_pv; ns_peta; NS_T46MOD_VECTOR2_ETA] THEN
  REWRITE_TAC[GSYM LIFT_SUB; NORM_LIFT; GSYM DROP_SUB; NORM_REAL; GSYM drop; LIFT_DROP] THEN
  SIMP_TAC[]);;

(* Copied from ns_t46_asm.ml (NS_BP_PETA_LINE), renamed. *)
(* The eta-partial of a map smooth near (X, eta), |eta| <= 1, is the        *)
(* derivative of any function agreeing with it on the eta-segment [-1,1].   *)
let NS_T46MOD_PETA_LINE = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_DETA_DIFF), renamed. *)
(* The difference of two eta-derivatives of moment maps is the eta-partial  *)
(* of the difference map.                                                    *)
let NS_T46MOD_DETA_DIFF = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_REAL_DIFF_CONV_WITH), renamed. *)
(* Real differentiation with extra derivative facts for function atoms: the *)
(* facts are passed as theorems ((\x. f x) has_real_derivative f') (atreal t) *)
(* and appear as hypotheses of the result.                                   *)
let NS_T46MOD_REAL_DIFF_CONV_WITH ths tm =
  let old = !real_differentiation_theorems in
  real_differentiation_theorems := ths @ old;
  try let r = REAL_DIFF_CONV tm in
      (real_differentiation_theorems := old; r)
  with e -> (real_differentiation_theorems := old; raise e);;

(* Copied from ns_t46_asm.ml (NS_BP_RDERIV), renamed. *)
(* Derivative of fn at pt, with atom facts ths; returns |- (fn has_real_derivative d) (atreal pt). *)
let NS_T46MOD_RDERIV ths fn pt =
  let tm = mk_comb(mk_comb(mk_comb(`(has_real_derivative)`, fn), `d__:real`), mk_comb(`atreal`, pt)) in
  NS_T46MOD_REAL_DIFF_CONV_WITH ths tm;;

(* Copied from ns_t46_asm.ml (NS_BP_ABS_PROD), renamed. *)
let NS_T46MOD_ABS_PROD = prove
 (`!y c ep K. abs y <= ep /\ abs c <= K ==> abs(y * c) <= ep * K`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_ABS_POS]);;

(* Copied from ns_t46_asm.ml (NS_BP_DETA_EXPLICIT), renamed. *)
let NS_T46MOD_DETA_EXPLICIT = prove
 (`!V (m1:real->real->real) m2 X eta h.
     open V /\ vector[X;eta] IN V /\
     smooth_map_on V (ns_bp_mmap m1) /\ smooth_map_on V (ns_bp_mmap m2) /\ abs eta <= &1 /\
     (!e. abs e <= &1 ==> m2 X e - m1 X e = h e)
     ==> !h'. (h has_real_derivative h') (atreal eta)
              ==> ns_bp_deta m2 X eta - ns_bp_deta m1 X eta = h'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `m1:real->real->real`; `m2:real->real->real`;
                 `X:real`; `eta:real`] NS_T46MOD_DETA_DIFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46MOD_PETA_LINE THEN
  MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `h:real->real`] THEN ASM_SIMP_TAC[]);;

(* Copied from ns_t46_asm.ml (NS_BP_R1_VEC3), renamed. *)
let NS_T46MOD_R1_VEC3 = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_PX_LINE), renamed. *)
(* The X-partial of a map smooth near (X, eta) is the derivative of any     *)
(* function agreeing with it on an X-interval around X.                     *)
let NS_T46MOD_PX_LINE = prove
 (`!V (G:real^2->real^1) X eta h h' r.
     open V /\ smooth_map_on V G /\ vector[X;eta] IN V /\ &0 < r /\
     (!t. abs(t - X) < r ==> ns_pv G t eta = h t) /\ (h has_real_derivative h') (atreal X)
     ==> ns_pX G X eta = h'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\t. ns_pv (G:real^2->real^1) t eta`; `X:real`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`h:real->real`; `r:real`] THEN ASM_SIMP_TAC[]]);;

(* Copied from ns_t46_asm.ml (NS_BP_HALFPLANE_OPEN_GT), renamed. *)
let NS_T46MOD_HALFPLANE_OPEN_GT = prove
 (`!c. open {w:real^2 | c < w$1}`,
  GEN_TAC THEN REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]);;

(* ========================================================================= *)
(* Fragment f1: the open set around I x [-1,1] on which the reference pair, *)
(* its five cumulative integrals, the pressure datum and the four inputs    *)
(* a, bs, p1, p2 of Lemma 4.11 are smooth (any h in (0, 1/2)).              *)
(* ========================================================================= *)

(* ns_Lh h eta > 0 is an open condition. *)
let NS_T46MOD_LH_OPEN = prove
 (`!h. open {w:real^2 | &0 < ns_Lh h (w$2)}`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\w:real^2. lift(ns_Lh h (w$2))`; `(:real^2)`] NS_T46MOD_OPEN_POSITIVE) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; LIFT_DROP] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[ns_Lh] THEN
    MATCH_MP_TAC NS_T46MOD_SL_SUB THEN REWRITE_TAC[OPEN_UNIV; NS_T46MOD_SL_CONST] THEN
    MATCH_MP_TAC NS_T46MOD_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46MOD_SL_CONST] THEN
    MATCH_MP_TAC NS_T46MOD_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46MOD_SL_CONST] THEN
    MATCH_MP_TAC NS_T46MOD_SL_POW THEN REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC NS_T46MOD_SL_COORD THEN REWRITE_TAC[OPEN_UNIV];
    REWRITE_TAC[]]);;

(* NS_T46MOD_PS_SMOOTH (= NS_BP_PS_SMOOTH of ns_t46_asm.ml) for any h, with  *)
(* the condition L > 0 on V in place of h < 1/100, abs eta < 2.             *)
let NS_T46MOD_PS_SMOOTH2 = prove
 (`!h (Pax:real->real) (Fp:real^2->real^1) (U:real^2->real^1) V.
     open V /\ V SUBSET {w:real^2 | &0 < w$1 /\ &0 < ns_Lh h (w$2)} /\
     (!w. w IN V ==> &0 < drop(Fp w)) /\ ns_bp_msmooth V Fp U /\
     smooth_map_on V (\w:real^2. lift(Pax(w$2)))
     ==> smooth_map_on V (\w. lift(ns_bp_ps1m h Fp U (w$1) (w$2))) /\
         smooth_map_on V (\w. lift(ns_bp_ps2m h Fp U (ns_bp_press Pax Fp) (w$1) (w$2))) /\
         smooth_map_on V (\w. lift(ns_profa Fp (w$1) (w$2))) /\
         smooth_map_on V (\w. lift(ns_profbs Fp U (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> &0 < w$1 /\ &0 < &1 - &2 * h * w$2 pow 2` ASSUME_TAC THENL
   [UNDISCH_TAC `V SUBSET {w:real^2 | &0 < w$1 /\ &0 < ns_Lh h (w$2)}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_Lh] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (ns_bp_press Pax (Fp:real^2->real^1))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_press] THEN MATCH_MP_TAC NS_T46MOD_SL_ADD THEN ASM_REWRITE_TAC[] THEN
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
              ns_pX; ns_peta; NS_T46MOD_VECTOR2_ETA] THEN
  NS_T46MOD_SMOOTH_LIFT_TAC2 THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ; ETA_AX]);;

(* The open set VP around I x [-1,1] = cstrip Xm Xp.                          *)
let NS_T46MOD_SETUP_V = prove
 (`!h (Pax:real->real) (F0:real^2->real^1) (U0:real^2->real^1) W d0 Xm Xp.
     &0 < h /\ h < &1 / &2 /\ &0 < Xm /\ Xm < Xp /\
     &0 < d0 /\ open W /\ ns_bp_chalf (--d0) SUBSET W /\ smooth_map_on W F0 /\ smooth_map_on W U0 /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv F0 X eta) /\
     (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pax o drop))
     ==> ?VP. open VP /\ ns_bp_cstrip Xm Xp SUBSET VP /\
              VP SUBSET {w:real^2 | &0 < w$1 /\ &0 < ns_Lh h (w$2)} /\
              (!w. w IN VP ==> &0 < drop(F0 w)) /\ ns_bp_msmooth VP F0 U0 /\
              smooth_map_on VP (\w:real^2. lift(Pax(w$2))) /\
              smooth_map_on VP (\w. lift(ns_bp_ps1m h F0 U0 (w$1) (w$2))) /\
              smooth_map_on VP (\w. lift(ns_bp_ps2m h F0 U0 (ns_bp_press Pax F0) (w$1) (w$2))) /\
              smooth_map_on VP (\w. lift(ns_profa F0 (w$1) (w$2))) /\
              smooth_map_on VP (\w. lift(ns_profbs F0 U0 (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`F0:real^2->real^1`; `U0:real^2->real^1`; `W:real^2->bool`; `d0:real`]
                NS_T46MOD_MOM_SMOOTH_HALF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Pax:real->real`; `O:real^1->bool`] NS_T46MOD_LIFT_COMP_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `VP = (V INTER {w:real^2 | lift(w$2) IN O}) INTER {w:real^2 | &0 < ns_Lh h (w$2)}` THEN
  SUBGOAL_THEN `open (VP:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "VP" THEN MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[NS_T46MOD_LH_OPEN] THEN
    MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(VP:real^2->bool) SUBSET V /\ VP SUBSET {w:real^2 | lift(w$2) IN O}` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "VP" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `VP SUBSET {w:real^2 | &0 < w$1 /\ &0 < ns_Lh h (w$2)}` ASSUME_TAC THENL
   [EXPAND_TAC "VP" THEN UNDISCH_TAC `V SUBSET {w:real^2 | &0 < w$1}` THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_cstrip Xm Xp SUBSET VP` ASSUME_TAC THENL
   [EXPAND_TAC "VP" THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; ns_bp_cstrip] THEN
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET V` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ns_Lh] THEN
      SUBGOAL_THEN `(w:real^2)$2 pow 2 <= &1` ASSUME_TAC THENL
       [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM(REAL_RAT_REDUCE_CONV `&1 pow 2`)] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        ALL_TAC] THEN
      SUBGOAL_THEN `h * (w:real^2)$2 pow 2 <= h * &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g:real^2->real^1. smooth_map_on V g ==> smooth_map_on VP g` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_msmooth VP (F0:real^2->real^1) U0 /\ smooth_map_on VP (\w:real^2. lift(Pax(w$2)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_msmooth] THEN REPEAT CONJ_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | lift(w$2) IN O}` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN VP ==> &0 < drop(F0 w)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `VP:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46MOD_PS_SMOOTH2 THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f2: the modulated pair (4.38) at frequency N,                    *)
(*   F_N = F0 exp(Ap(X, eta, N log X) / N),                                  *)
(*   U_N = U0 + sqrt(2X) F0 Bp(X, eta, N log X) / N                          *)
(* (paper: E_N = E0 exp(A / N), U_N = U0 + B / N with B = E0 Bp), and its    *)
(* elementary properties: agreement off the support of the loop,           *)
(* smoothness on every open set where (F0, U0) is smooth, positivity.        *)
(* ========================================================================= *)

let ns_t46mod_F = new_definition
 `ns_t46mod_F (Ap:real^3->real^1) N (F0:real^2->real^1) =
    \w:real^2. lift(drop(F0 w) * exp(drop(Ap(vector[w$1; w$2; N * log(w$1)])) / N))`;;

let ns_t46mod_U = new_definition
 `ns_t46mod_U (Bp:real^3->real^1) N (F0:real^2->real^1) (U0:real^2->real^1) =
    \w:real^2. lift(drop(U0 w) +
                    sqrt(&2 * w$1) * drop(F0 w) * drop(Bp(vector[w$1; w$2; N * log(w$1)])) / N)`;;

(* The phase map (X, eta) |-> (X, eta, N log X) is smooth for X > 0. *)
let NS_T46MOD_PHASE_SMOOTH = prove
 (`!N. smooth_map_on {w:real^2 | &0 < w$1} (\w. vector[w$1; w$2; N * log(w$1)]:real^3)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`{w:real^2 | &0 < w$1}`; `\w:real^2. vector[w$1; w$2; N * log(w$1)]:real^3`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[NS_T46MOD_HALFPLANE_OPEN_GT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  SIMP_TAC[NS_T46MOD_HALFPLANE_OPEN_GT; SMOOTH_MAP_ON_LIFT_COORDINATE] THEN
  MATCH_MP_TAC NS_T46MOD_SL_MUL THEN
  REWRITE_TAC[NS_T46MOD_HALFPLANE_OPEN_GT; NS_T46MOD_SL_CONST] THEN
  MATCH_MP_TAC NS_T46MOD_SL_LOG THEN
  SIMP_TAC[NS_T46MOD_HALFPLANE_OPEN_GT; SMOOTH_MAP_ON_LIFT_COORDINATE; IN_ELIM_THM]);;

(* Gluing: a map smooth for X > 0 and constant for X < c (c > 0) is smooth. *)
let NS_T46MOD_GLUE = prove
 (`!(f:real^2->real^1) k c.
     &0 < c /\ smooth_map_on {w:real^2 | &0 < w$1} f /\ (!w:real^2. w$1 < c ==> f w = k)
     ==> smooth_map_on (:real^2) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(:real^2) = {w:real^2 | &0 < w$1} UNION {w:real^2 | w$1 < c}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_UNION; IN_ELIM_THM] THEN GEN_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46MOD_SMOOTH_UNION THEN
  ASM_REWRITE_TAC[NS_T46MOD_HALFPLANE_OPEN; NS_T46MOD_HALFPLANE_OPEN_GT] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\w:real^2. (k:real^1)` THEN
  REWRITE_TAC[NS_T46MOD_HALFPLANE_OPEN; SMOOTH_MAP_ON_CONST; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* The two phase factors are smooth on the whole plane. *)
let NS_T46MOD_FACTORS_SMOOTH = prove
 (`!(Ap:real^3->real^1) (Bp:real^3->real^1) N c.
     smooth_map_on (:real^3) Ap /\ smooth_map_on (:real^3) Bp /\ &0 < c /\ ~(N = &0) /\
     (!w:real^3. w$1 <= c ==> Ap w = vec 0 /\ Bp w = vec 0)
     ==> smooth_map_on (:real^2) (\w. lift(exp(drop(Ap(vector[w$1; w$2; N * log(w$1)])) / N))) /\
         smooth_map_on (:real^2)
           (\w. lift(sqrt(&2 * w$1) * drop(Bp(vector[w$1; w$2; N * log(w$1)])) / N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!G:real^3->real^1. smooth_map_on (:real^3) G
                ==> smooth_map_on {w:real^2 | &0 < w$1} (\w. G(vector[w$1; w$2; N * log(w$1)]))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\w:real^2. (G:real^3->real^1)(vector[w$1; w$2; N * log(w$1)])) =
                  G o (\w:real^2. vector[w$1; w$2; N * log(w$1)]:real^3)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^3)` THEN
    ASM_REWRITE_TAC[NS_T46MOD_HALFPLANE_OPEN_GT; OPEN_UNIV; SUBSET_UNIV; NS_T46MOD_PHASE_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w$1 < c ==> (Ap:real^3->real^1)(vector[w$1; w$2; N * log(w$1)]) = vec 0 /\
                                       (Bp:real^3->real^1)(vector[w$1; w$2; N * log(w$1)]) = vec 0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_T46MOD_GLUE THENL
   [EXISTS_TAC `lift(&1)`; EXISTS_TAC `vec 0:real^1`] THEN
  EXISTS_TAC `c:real` THEN ASM_SIMP_TAC[DROP_VEC; real_div; REAL_MUL_LZERO; REAL_MUL_RZERO;
                                        REAL_EXP_0; LIFT_NUM] THEN
  REWRITE_TAC[GSYM real_div] THENL
   [MATCH_MP_TAC NS_T46MOD_SL_EXP THEN REWRITE_TAC[NS_T46MOD_HALFPLANE_OPEN_GT] THEN
    MATCH_MP_TAC NS_T46MOD_SL_DIV THEN
    ASM_REWRITE_TAC[NS_T46MOD_HALFPLANE_OPEN_GT; NS_T46MOD_SL_CONST] THEN
    MATCH_MP_TAC NS_T46MOD_SL_DROP THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_T46MOD_SL_MUL THEN REWRITE_TAC[NS_T46MOD_HALFPLANE_OPEN_GT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46MOD_SL_SQRT THEN
      REWRITE_TAC[NS_T46MOD_HALFPLANE_OPEN_GT; IN_ELIM_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46MOD_SL_MUL THEN
        SIMP_TAC[NS_T46MOD_HALFPLANE_OPEN_GT; NS_T46MOD_SL_CONST; SMOOTH_MAP_ON_LIFT_COORDINATE];
        REAL_ARITH_TAC];
      MATCH_MP_TAC NS_T46MOD_SL_DIV THEN
      ASM_REWRITE_TAC[NS_T46MOD_HALFPLANE_OPEN_GT; NS_T46MOD_SL_CONST] THEN
      MATCH_MP_TAC NS_T46MOD_SL_DROP THEN ASM_SIMP_TAC[]]]);;

(* Agreement off (a, b), smoothness, positivity. *)
let NS_T46MOD_MOD_PROPS = prove
 (`!(Ap:real^3->real^1) (Bp:real^3->real^1) N (F0:real^2->real^1) (U0:real^2->real^1) a b.
     smooth_map_on (:real^3) Ap /\ smooth_map_on (:real^3) Bp /\ &0 < a /\ ~(N = &0) /\
     (!w:real^3. w$1 <= a \/ b <= w$1 ==> Ap w = vec 0 /\ Bp w = vec 0)
     ==> (!w. w$1 < a \/ b < w$1
              ==> ns_t46mod_F Ap N F0 w = F0 w /\ ns_t46mod_U Bp N F0 U0 w = U0 w) /\
         (!W'. open W' /\ smooth_map_on W' F0 /\ smooth_map_on W' U0
               ==> smooth_map_on W' (ns_t46mod_F Ap N F0) /\
                   smooth_map_on W' (ns_t46mod_U Bp N F0 U0)) /\
         (!w. &0 < drop(F0 w) ==> &0 < drop(ns_t46mod_F Ap N F0 w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(Ap:real^3->real^1)(vector[(w:real^2)$1; w$2; N * log(w$1)]) = vec 0 /\
                  (Bp:real^3->real^1)(vector[(w:real^2)$1; w$2; N * log(w$1)]) = vec 0`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_3] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ns_t46mod_F; ns_t46mod_U; DROP_VEC; real_div; REAL_MUL_LZERO; REAL_MUL_RZERO;
                    REAL_EXP_0; REAL_ADD_RID; REAL_MUL_RID; LIFT_DROP];
    X_GEN_TAC `W':real^2->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Ap:real^3->real^1`; `Bp:real^3->real^1`; `N:real`; `a:real`]
                  NS_T46MOD_FACTORS_SMOOTH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN `!f:real^2->real^1. smooth_map_on (:real^2) f ==> smooth_map_on W' f` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[ns_t46mod_F; ns_t46mod_U] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46MOD_SL_MUL THEN ASM_SIMP_TAC[LIFT_DROP; ETA_AX];
      SUBGOAL_THEN
       `(\w:real^2. lift(drop((U0:real^2->real^1) w) + sqrt(&2 * w$1) * drop((F0:real^2->real^1) w) *
                         drop((Bp:real^3->real^1)(vector[w$1; w$2; N * log(w$1)])) / N)) =
        (\w. lift(drop(U0 w) + drop(F0 w) *
                  (sqrt(&2 * w$1) * drop(Bp(vector[w$1; w$2; N * log(w$1)])) / N)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC NS_T46MOD_SL_ADD THEN ASM_SIMP_TAC[LIFT_DROP; ETA_AX] THEN
      MATCH_MP_TAC NS_T46MOD_SL_MUL THEN ASM_SIMP_TAC[LIFT_DROP; ETA_AX]];
    REWRITE_TAC[ns_t46mod_F; LIFT_DROP] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]]);;

(* ========================================================================= *)
(* Fragment f3: derivatives of the modulated pair.  A chain rule for curves *)
(* in real^3, the eta- and X-line derivatives of a phase composition, and   *)
(* the four partials (F1) d_eta F_N, (F2) d_eta U_N, (F3) d_X F_N,          *)
(* (F4) d_X U_N (the phase N log X does not depend on eta; d_X sees N / X). *)
(* ========================================================================= *)

(* Adapted from the first step of NS_BP_R1_VEC3 (ns_t46_asm.ml). *)
let NS_T46MOD_CURVE3_HAS_DERIV = prove
 (`!f1 f2 f3 d1 d2 d3 t.
     (f1 has_real_derivative d1) (atreal t) /\ (f2 has_real_derivative d2) (atreal t) /\
     (f3 has_real_derivative d3) (atreal t)
     ==> ((\x:real^1. vector[f1(drop x); f2(drop x); f3(drop x)]:real^3) has_derivative
          (\h. drop h % vector[d1; d2; d3])) (at (lift t))`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN REWRITE_TAC[DIMINDEX_3] THEN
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
  ASM_SIMP_TAC[VECTOR_3; VECTOR_MUL_COMPONENT]);;

(* Chain rule along a curve (f1, f2, f3) for g : real^3 -> real^1. *)
let NS_T46MOD_CURVE3 = prove
 (`!(g:real^3->real^1) f1 f2 f3 d1 d2 d3 t.
     (f1 has_real_derivative d1) (atreal t) /\ (f2 has_real_derivative d2) (atreal t) /\
     (f3 has_real_derivative d3) (atreal t) /\ g differentiable (at (vector[f1 t; f2 t; f3 t]))
     ==> ((\s. drop(g(vector[f1 s; f2 s; f3 s]))) has_real_derivative
          (d1 * drop(partial_derivative 1 g (vector[f1 t; f2 t; f3 t])) +
           d2 * drop(partial_derivative 2 g (vector[f1 t; f2 t; f3 t])) +
           d3 * drop(partial_derivative 3 g (vector[f1 t; f2 t; f3 t])))) (atreal t)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = vector[(f1:real->real) t; (f2:real->real) t; (f3:real->real) t]:real^3` THEN
  ABBREV_TAC `g' = frechet_derivative (g:real^3->real^1) (at P)` THEN
  SUBGOAL_THEN `((g:real^3->real^1) has_derivative g') (at P) /\ linear (g':real^3->real^1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS; LINEAR_FRECHET_DERIVATIVE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`f1:real->real`; `f2:real->real`; `f3:real->real`;
                `d1:real`; `d2:real`; `d3:real`; `t:real`] NS_T46MOD_CURVE3_HAS_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\x:real^1. vector[(f1:real->real)(drop x); (f2:real->real)(drop x);
                                     (f3:real->real)(drop x)]:real^3`;
                 `g:real^3->real^1`; `\h:real^1. drop h % vector[d1:real; d2; d3]:real^3`;
                 `g':real^3->real^1`; `lift t`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `h:real^1` THEN
  SUBGOAL_THEN `vector[d1:real; d2; d3]:real^3 =
                d1 % basis 1 + d2 % basis 2 + d3 % basis 3` SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
             VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_CMUL th; MATCH_MP LINEAR_ADD th]) THEN
  EXPAND_TAC "g'" THEN REWRITE_TAC[GSYM partial_derivative] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; DROP_ADD] THEN REAL_ARITH_TAC);;

(* The eta-line and the X-line through a phase composition. *)
let NS_T46MOD_LINE_ETA = prove
 (`!(g:real^3->real^1) X eta phi.
     g differentiable (at (vector[X; eta; phi]))
     ==> ((\e. drop(g(vector[X; e; phi]))) has_real_derivative
          drop(partial_derivative 2 g (vector[X; eta; phi]))) (atreal eta)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^3->real^1`; `\e:real. X:real`; `\e:real. e`; `\e:real. phi:real`;
                 `&0`; `&1`; `&0`; `eta:real`] NS_T46MOD_CURVE3) THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; HAS_REAL_DERIVATIVE_ID] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID; REAL_ADD_LID; REAL_ADD_RID; ETA_AX]);;

let NS_T46MOD_LINE_X = prove
 (`!(g:real^3->real^1) N X eta.
     &0 < X /\ g differentiable (at (vector[X; eta; N * log X]))
     ==> ((\x. drop(g(vector[x; eta; N * log x]))) has_real_derivative
          (drop(partial_derivative 1 g (vector[X; eta; N * log X])) +
           N * inv X * drop(partial_derivative 3 g (vector[X; eta; N * log X])))) (atreal X)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^3->real^1`; `\x:real. x`; `\x:real. eta:real`; `\x:real. N * log x`;
                 `&1`; `&0`; `N * inv X`; `X:real`] NS_T46MOD_CURVE3) THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; HAS_REAL_DERIVATIVE_ID] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LOG THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID; REAL_ADD_LID; REAL_ADD_RID; REAL_MUL_ASSOC]]);;

(* Generic one-variable derivatives of the shapes of F_N and U_N. *)
let NS_T46MOD_DERIV_FE = prove
 (`!f a f' a' N t.
     (f has_real_derivative f') (atreal t) /\ (a has_real_derivative a') (atreal t)
     ==> ((\e. f e * exp(a e / N)) has_real_derivative
          (exp(a t / N) * (f' + f t * a' / N))) (atreal t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `((\x. (f:real->real) x) has_real_derivative f') (atreal t) /\
                ((\x. (a:real->real) x) has_real_derivative a') (atreal t)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  MP_TAC(NS_T46MOD_RDERIV [ASSUME `((\x. (f:real->real) x) has_real_derivative f') (atreal t)`;
                           ASSUME `((\x. (a:real->real) x) has_real_derivative a') (atreal t)`]
           `\e. (f:real->real) e * exp((a:real->real) e / N)` `t:real`) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_T46MOD_DERIV_UB = prove
 (`!u f b u' f' b' s N t.
     (u has_real_derivative u') (atreal t) /\ (f has_real_derivative f') (atreal t) /\
     (b has_real_derivative b') (atreal t)
     ==> ((\e. u e + s * f e * b e / N) has_real_derivative
          (u' + s * (f' * b t + f t * b') / N)) (atreal t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `((\x. (u:real->real) x) has_real_derivative u') (atreal t) /\
                ((\x. (f:real->real) x) has_real_derivative f') (atreal t) /\
                ((\x. (b:real->real) x) has_real_derivative b') (atreal t)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  MP_TAC(NS_T46MOD_RDERIV [ASSUME `((\x. (u:real->real) x) has_real_derivative u') (atreal t)`;
                           ASSUME `((\x. (f:real->real) x) has_real_derivative f') (atreal t)`;
                           ASSUME `((\x. (b:real->real) x) has_real_derivative b') (atreal t)`]
           `\e. (u:real->real) e + s * (f:real->real) e * (b:real->real) e / N` `t:real`) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_T46MOD_DERIV_UBX = prove
 (`!u f b u' f' b' N t.
     &0 < t /\
     (u has_real_derivative u') (atreal t) /\ (f has_real_derivative f') (atreal t) /\
     (b has_real_derivative b') (atreal t)
     ==> ((\x. u x + sqrt(&2 * x) * f x * b x / N) has_real_derivative
          (u' + (sqrt(&2 * t) * (f' * b t + f t * b') + f t * b t / sqrt(&2 * t)) / N))
         (atreal t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `((\x. (u:real->real) x) has_real_derivative u') (atreal t) /\
                ((\x. (f:real->real) x) has_real_derivative f') (atreal t) /\
                ((\x. (b:real->real) x) has_real_derivative b') (atreal t) /\ &0 < &2 * t`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ETA_AX] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(NS_T46MOD_RDERIV [ASSUME `((\x. (u:real->real) x) has_real_derivative u') (atreal t)`;
                           ASSUME `((\x. (f:real->real) x) has_real_derivative f') (atreal t)`;
                           ASSUME `((\x. (b:real->real) x) has_real_derivative b') (atreal t)`]
           `\x. (u:real->real) x + sqrt(&2 * x) * (f:real->real) x * (b:real->real) x / N`
           `t:real`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * t)` MP_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`sqrt(&2 * t)`, `s:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_INV_MUL; real_div] THEN
  SUBGOAL_THEN `s * inv s = &1` MP_TAC THENL
   [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_RING);;

(* (F1) d_eta F_N. *)
let NS_T46MOD_PETA_F = prove
 (`!V (Ap:real^3->real^1) N (F0:real^2->real^1) X eta.
     open V /\ smooth_map_on V F0 /\ smooth_map_on V (ns_t46mod_F Ap N F0) /\
     smooth_map_on (:real^3) Ap /\ vector[X;eta] IN V /\ abs eta <= &1
     ==> ns_peta (ns_t46mod_F Ap N F0) X eta =
         exp(drop(Ap(vector[X; eta; N * log X])) / N) *
         (ns_peta F0 X eta +
          ns_pv F0 X eta * drop(partial_derivative 2 Ap (vector[X; eta; N * log X])) / N)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46MOD_PETA_LINE THEN
  MAP_EVERY EXISTS_TAC
   [`V:real^2->bool`;
    `\e. ns_pv (F0:real^2->real^1) X e * exp(drop((Ap:real^3->real^1)(vector[X; e; N * log X])) / N)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pv; ns_t46mod_F; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\e. ns_pv (F0:real^2->real^1) X e) has_real_derivative ns_peta F0 X eta) (atreal eta) /\
    ((\e. drop((Ap:real^3->real^1)(vector[X; e; N * log X]))) has_real_derivative
     drop(partial_derivative 2 Ap (vector[X; eta; N * log X]))) (atreal eta)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46MOD_LINE_ETA THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\e. ns_pv (F0:real^2->real^1) X e`;
     `\e. drop((Ap:real^3->real^1)(vector[X; e; N * log X]))`;
     `ns_peta (F0:real^2->real^1) X eta`;
     `drop(partial_derivative 2 (Ap:real^3->real^1) (vector[X; eta; N * log X]))`;
     `N:real`; `eta:real`] NS_T46MOD_DERIV_FE)) THEN
  ASM_REWRITE_TAC[]);;

(* (F2) d_eta U_N. *)
let NS_T46MOD_PETA_U = prove
 (`!V (Bp:real^3->real^1) N (F0:real^2->real^1) (U0:real^2->real^1) X eta.
     open V /\ smooth_map_on V F0 /\ smooth_map_on V U0 /\
     smooth_map_on V (ns_t46mod_U Bp N F0 U0) /\
     smooth_map_on (:real^3) Bp /\ vector[X;eta] IN V /\ abs eta <= &1
     ==> ns_peta (ns_t46mod_U Bp N F0 U0) X eta =
         ns_peta U0 X eta +
         sqrt(&2 * X) *
         (ns_peta F0 X eta * drop(Bp(vector[X; eta; N * log X])) +
          ns_pv F0 X eta * drop(partial_derivative 2 Bp (vector[X; eta; N * log X]))) / N`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46MOD_PETA_LINE THEN
  MAP_EVERY EXISTS_TAC
   [`V:real^2->bool`;
    `\e. ns_pv (U0:real^2->real^1) X e +
         sqrt(&2 * X) * ns_pv (F0:real^2->real^1) X e *
         drop((Bp:real^3->real^1)(vector[X; e; N * log X])) / N`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pv; ns_t46mod_U; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\e. ns_pv (U0:real^2->real^1) X e) has_real_derivative ns_peta U0 X eta) (atreal eta) /\
    ((\e. ns_pv (F0:real^2->real^1) X e) has_real_derivative ns_peta F0 X eta) (atreal eta) /\
    ((\e. drop((Bp:real^3->real^1)(vector[X; e; N * log X]))) has_real_derivative
     drop(partial_derivative 2 Bp (vector[X; eta; N * log X]))) (atreal eta)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46MOD_LINE_ETA THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\e. ns_pv (U0:real^2->real^1) X e`; `\e. ns_pv (F0:real^2->real^1) X e`;
     `\e. drop((Bp:real^3->real^1)(vector[X; e; N * log X]))`;
     `ns_peta (U0:real^2->real^1) X eta`; `ns_peta (F0:real^2->real^1) X eta`;
     `drop(partial_derivative 2 (Bp:real^3->real^1) (vector[X; eta; N * log X]))`;
     `sqrt(&2 * X)`; `N:real`; `eta:real`] NS_T46MOD_DERIV_UB)) THEN
  ASM_REWRITE_TAC[]);;

(* (F3) d_X F_N, for X > 0. *)
let NS_T46MOD_PX_F = prove
 (`!V (Ap:real^3->real^1) N (F0:real^2->real^1) X eta.
     open V /\ smooth_map_on V F0 /\ smooth_map_on V (ns_t46mod_F Ap N F0) /\
     smooth_map_on (:real^3) Ap /\ vector[X;eta] IN V /\ &0 < X
     ==> ns_pX (ns_t46mod_F Ap N F0) X eta =
         exp(drop(Ap(vector[X; eta; N * log X])) / N) *
         (ns_pX F0 X eta +
          ns_pv F0 X eta *
          (drop(partial_derivative 1 Ap (vector[X; eta; N * log X])) +
           N * inv X * drop(partial_derivative 3 Ap (vector[X; eta; N * log X]))) / N)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46MOD_PX_LINE THEN
  MAP_EVERY EXISTS_TAC
   [`V:real^2->bool`;
    `\x. ns_pv (F0:real^2->real^1) x eta * exp(drop((Ap:real^3->real^1)(vector[x; eta; N * log x])) / N)`;
    `&1`] THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pv; ns_t46mod_F; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. ns_pv (F0:real^2->real^1) x eta) has_real_derivative ns_pX F0 X eta) (atreal X) /\
    ((\x. drop((Ap:real^3->real^1)(vector[x; eta; N * log x]))) has_real_derivative
     (drop(partial_derivative 1 Ap (vector[X; eta; N * log X])) +
      N * inv X * drop(partial_derivative 3 Ap (vector[X; eta; N * log X])))) (atreal X)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46MOD_LINE_X THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\x. ns_pv (F0:real^2->real^1) x eta`;
     `\x. drop((Ap:real^3->real^1)(vector[x; eta; N * log x]))`;
     `ns_pX (F0:real^2->real^1) X eta`;
     `drop(partial_derivative 1 (Ap:real^3->real^1) (vector[X; eta; N * log X])) +
      N * inv X * drop(partial_derivative 3 Ap (vector[X; eta; N * log X]))`;
     `N:real`; `X:real`] NS_T46MOD_DERIV_FE)) THEN
  ASM_REWRITE_TAC[]);;

(* (F4) d_X U_N, for X > 0. *)
let NS_T46MOD_PX_U = prove
 (`!V (Bp:real^3->real^1) N (F0:real^2->real^1) (U0:real^2->real^1) X eta.
     open V /\ smooth_map_on V F0 /\ smooth_map_on V U0 /\
     smooth_map_on V (ns_t46mod_U Bp N F0 U0) /\
     smooth_map_on (:real^3) Bp /\ vector[X;eta] IN V /\ &0 < X
     ==> ns_pX (ns_t46mod_U Bp N F0 U0) X eta =
         ns_pX U0 X eta +
         (sqrt(&2 * X) *
          (ns_pX F0 X eta * drop(Bp(vector[X; eta; N * log X])) +
           ns_pv F0 X eta *
           (drop(partial_derivative 1 Bp (vector[X; eta; N * log X])) +
            N * inv X * drop(partial_derivative 3 Bp (vector[X; eta; N * log X])))) +
          ns_pv F0 X eta * drop(Bp(vector[X; eta; N * log X])) / sqrt(&2 * X)) / N`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46MOD_PX_LINE THEN
  MAP_EVERY EXISTS_TAC
   [`V:real^2->bool`;
    `\x. ns_pv (U0:real^2->real^1) x eta +
         sqrt(&2 * x) * ns_pv (F0:real^2->real^1) x eta *
         drop((Bp:real^3->real^1)(vector[x; eta; N * log x])) / N`;
    `&1`] THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pv; ns_t46mod_U; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. ns_pv (U0:real^2->real^1) x eta) has_real_derivative ns_pX U0 X eta) (atreal X) /\
    ((\x. ns_pv (F0:real^2->real^1) x eta) has_real_derivative ns_pX F0 X eta) (atreal X) /\
    ((\x. drop((Bp:real^3->real^1)(vector[x; eta; N * log x]))) has_real_derivative
     (drop(partial_derivative 1 Bp (vector[X; eta; N * log X])) +
      N * inv X * drop(partial_derivative 3 Bp (vector[X; eta; N * log X])))) (atreal X)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46MOD_LINE_X THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\x. ns_pv (U0:real^2->real^1) x eta`; `\x. ns_pv (F0:real^2->real^1) x eta`;
     `\x. drop((Bp:real^3->real^1)(vector[x; eta; N * log x]))`;
     `ns_pX (U0:real^2->real^1) X eta`; `ns_pX (F0:real^2->real^1) X eta`;
     `drop(partial_derivative 1 (Bp:real^3->real^1) (vector[X; eta; N * log X])) +
      N * inv X * drop(partial_derivative 3 Bp (vector[X; eta; N * log X]))`;
     `N:real`; `X:real`] NS_T46MOD_DERIV_UBX)) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f4: uniform bounds.  The loop (Ap, Bp and their first partials) *)
(* is periodic in phi, hence bounded on [a, b] x [-1, 1] x R; exp bounds;   *)
(* the product rule for differences and the ten integrand differences of   *)
(* the cumulative integrals (4.15) and of their eta-derivatives; the       *)
(* radial integral of a difference that vanishes beyond Xp.                 *)
(* ========================================================================= *)

let NS_T46MOD_PERIODIC_NUM = prove
 (`!(g:real^3->real^1).
     (!X eta phi. g(vector[X; eta; phi + &1]) = g(vector[X; eta; phi]))
     ==> !n X eta phi. g(vector[X; eta; phi + &n]) = g(vector[X; eta; phi])`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; GSYM REAL_OF_NUM_SUC; REAL_ADD_ASSOC]);;

let NS_T46MOD_PERIODIC_FRAC = prove
 (`!(g:real^3->real^1).
     (!X eta phi. g(vector[X; eta; phi + &1]) = g(vector[X; eta; phi]))
     ==> !X eta phi. ?p. &0 <= p /\ p <= &1 /\ g(vector[X; eta; phi]) = g(vector[X; eta; p])`,
  GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP NS_T46MOD_PERIODIC_NUM) THEN
  REPEAT GEN_TAC THEN EXISTS_TAC `phi - floor phi` THEN
  MP_TAC(SPEC `phi:real` FLOOR) THEN REWRITE_TAC[INTEGER_CASES] THEN
  STRIP_TAC THEN (REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `X:real`; `eta:real`; `phi - &n`]) THEN
    REWRITE_TAC[REAL_SUB_ADD] THEN DISCH_THEN ACCEPT_TAC;
    ASM_REWRITE_TAC[REAL_SUB_RNEG]]);;

let NS_T46MOD_PERIODIC_PARTIAL = prove
 (`!(g:real^3->real^1) i.
     smooth_map_on (:real^3) g /\
     (!X eta phi. g(vector[X; eta; phi + &1]) = g(vector[X; eta; phi]))
     ==> !X eta phi. partial_derivative i g (vector[X; eta; phi + &1]) =
                     partial_derivative i g (vector[X; eta; phi])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!z:real^3. (g:real^3->real^1)(z + basis 3) = g z` ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(z:real^3)$1`; `(z:real^3)$2`; `(z:real^3)$3`]) THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
             BASIS_COMPONENT; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `y = vector[X; eta; phi]:real^3` THEN
  SUBGOAL_THEN `vector[X; eta; phi + &1]:real^3 = y + basis 3` SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
             BASIS_COMPONENT; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((g:real^3->real^1) has_derivative frechet_derivative g (at (y + basis 3))) (at y)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`g:real^3->real^1`; `frechet_derivative (g:real^3->real^1) (at (y + basis 3))`;
                   `basis 3:real^3`; `y:real^3`] HAS_DERIVATIVE_TRANSLATION) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    DISCH_THEN(MP_TAC o SPEC `i:num` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
    REWRITE_TAC[partial_derivative] THEN MESON_TAC[]]);;

let NS_T46MOD_PERIODIC_BOUND = prove
 (`!(g:real^3->real^1) a b.
     g continuous_on (:real^3) /\
     (!X eta phi. g(vector[X; eta; phi + &1]) = g(vector[X; eta; phi]))
     ==> ?B. !X eta phi. a <= X /\ X <= b /\ abs eta <= &1
                         ==> abs(drop(g(vector[X; eta; phi]))) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^3->real^1`;
                 `interval[vector[a; --(&1); &0], vector[b; &1; &1]]:real^3->bool`]
                NS_T46MOD_CONTINUOUS_BOUNDED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_INTERVAL] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[SUBSET_UNIV];
    DISCH_THEN(X_CHOOSE_TAC `B:real`)] THEN
  EXISTS_TAC `B:real` THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`; `phi:real`] o
    MATCH_MP NS_T46MOD_PERIODIC_FRAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:real` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[GSYM NORM_1] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3] THEN ASM_REAL_ARITH_TAC);;

(* A smooth periodic map and its three first partials are bounded. *)
let NS_T46MOD_PERIODIC_BOUND4 = prove
 (`!(g:real^3->real^1) a b.
     smooth_map_on (:real^3) g /\
     (!X eta phi. g(vector[X; eta; phi + &1]) = g(vector[X; eta; phi]))
     ==> ?B. !X eta phi. a <= X /\ X <= b /\ abs eta <= &1
               ==> abs(drop(g(vector[X; eta; phi]))) <= B /\
                   abs(drop(partial_derivative 1 g (vector[X; eta; phi]))) <= B /\
                   abs(drop(partial_derivative 2 g (vector[X; eta; phi]))) <= B /\
                   abs(drop(partial_derivative 3 g (vector[X; eta; phi]))) <= B`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!f:real^3->real^1. smooth_map_on (:real^3) f ==> f continuous_on (:real^3)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. smooth_map_on (:real^3) (partial_derivative i (g:real^3->real^1))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  MAP_EVERY (fun (f,b) ->
    MP_TAC(ISPECL [f; `a:real`; `b:real`] NS_T46MOD_PERIODIC_BOUND) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN TRY(MATCH_MP_TAC NS_T46MOD_PERIODIC_PARTIAL THEN ASM_REWRITE_TAC[]);
      DISCH_THEN(X_CHOOSE_TAC b)])
   [`g:real^3->real^1`, `B0:real`;
    `partial_derivative 1 (g:real^3->real^1)`, `B1:real`;
    `partial_derivative 2 (g:real^3->real^1)`, `B2:real`;
    `partial_derivative 3 (g:real^3->real^1)`, `B3:real`] THEN
  EXISTS_TAC `abs B0 + abs B1 + abs B2 + abs B3` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`; `phi:real`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `abs eta <= &1`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* The loop bounds: one constant B >= 1 for Ap, Bp and their partials. *)
let NS_T46MOD_LOOP_BOUNDS = prove
 (`!(Ap:real^3->real^1) (Bp:real^3->real^1) a b.
     smooth_map_on (:real^3) Ap /\ smooth_map_on (:real^3) Bp /\
     (!X eta phi. Ap(vector[X; eta; phi + &1]) = Ap(vector[X; eta; phi]) /\
                  Bp(vector[X; eta; phi + &1]) = Bp(vector[X; eta; phi]))
     ==> ?B. &1 <= B /\
             !X eta phi. a <= X /\ X <= b /\ abs eta <= &1
               ==> abs(drop(Ap(vector[X; eta; phi]))) <= B /\
                   abs(drop(partial_derivative 1 Ap (vector[X; eta; phi]))) <= B /\
                   abs(drop(partial_derivative 2 Ap (vector[X; eta; phi]))) <= B /\
                   abs(drop(partial_derivative 3 Ap (vector[X; eta; phi]))) <= B /\
                   abs(drop(Bp(vector[X; eta; phi]))) <= B /\
                   abs(drop(partial_derivative 1 Bp (vector[X; eta; phi]))) <= B /\
                   abs(drop(partial_derivative 2 Bp (vector[X; eta; phi]))) <= B /\
                   abs(drop(partial_derivative 3 Bp (vector[X; eta; phi]))) <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Ap:real^3->real^1`; `a:real`; `b:real`] NS_T46MOD_PERIODIC_BOUND4) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `BA:real`) THEN
  MP_TAC(ISPECL [`Bp:real^3->real^1`; `a:real`; `b:real`] NS_T46MOD_PERIODIC_BOUND4) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `BB:real`) THEN
  EXISTS_TAC `abs BA + abs BB + &1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`; `phi:real`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`; `phi:real`]) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* exp near 0. *)
let NS_T46MOD_EXP_SUB1 = prove
 (`!x. abs x <= &1 / &2 ==> abs(exp x - &1) <= &2 * abs x /\ exp x <= &2`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:real` REAL_EXP_LE_X) THEN
  ASM_CASES_TAC `&0 <= x` THENL
   [MP_TAC(SPEC `x:real` REAL_EXP_BOUND_LEMMA) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `exp x <= &1` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

(* The product rule for small differences. *)
let NS_T46MOD_PROD_DIFF = prove
 (`!a a' b b' B d.
     abs(a' - a) <= d /\ abs(b' - b) <= d /\ abs a <= B /\ abs b <= B /\ d <= &1 /\ &1 <= B
     ==> abs(a' * b' - a * b) <= &3 * B * d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a' * b' - a * b = (a' - a) * b' + a * (b' - b)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs((a' - a) * b') <= d * (&2 * B) /\ abs(a * (b' - b)) <= B * d` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_T46MOD_XMUL = prove
 (`!x P B e. &0 <= x /\ x <= B /\ abs P <= e ==> abs(x * P) <= B * e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC);;

(* The ten integrand differences of the five cumulative integrals (4.15)    *)
(* and of their eta-derivatives, from the differences of f = F, fe = F_eta, *)
(* u = U, ue = U_eta (primed: modulated pair), at a point with 0 <= x <= B.  *)
let NS_T46MOD_ALG10 = prove
 (`!x f fe u ue f' fe' u' ue' B d.
     &0 <= x /\ x <= B /\ abs f <= B /\ abs fe <= B /\ abs u <= B /\ abs ue <= B /\
     abs(f' - f) <= d /\ abs(fe' - fe) <= d /\ abs(u' - u) <= d /\ abs(ue' - ue) <= d /\
     &0 <= d /\ d <= &1 /\ &1 <= B
     ==> abs(u' - u) <= &16 * B pow 2 * d /\
         abs(&2 * x * f' - &2 * x * f) <= &16 * B pow 2 * d /\
         abs(u' * (&2 * x * f') - u * (&2 * x * f)) <= &16 * B pow 2 * d /\
         abs((u' pow 2 - x * f' pow 2) - (u pow 2 - x * f pow 2)) <= &16 * B pow 2 * d /\
         abs(f' pow 2 - f pow 2) <= &16 * B pow 2 * d /\
         abs(ue' - ue) <= &16 * B pow 2 * d /\
         abs(&2 * x * fe' - &2 * x * fe) <= &16 * B pow 2 * d /\
         abs((ue' * (&2 * x * f') + u' * &2 * x * fe') - (ue * (&2 * x * f) + u * &2 * x * fe))
           <= &16 * B pow 2 * d /\
         abs((&2 * u' * ue' - &2 * x * f' * fe') - (&2 * u * ue - &2 * x * f * fe))
           <= &16 * B pow 2 * d /\
         abs(&2 * f' * fe' - &2 * f * fe) <= &16 * B pow 2 * d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= B pow 2 /\ B <= B pow 2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1` THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 * d <= B pow 2 * d /\ B * d <= B pow 2 * d /\ &0 <= B pow 2 * d`
  (CONJUNCTS_THEN2 (LABEL_TAC "m1") (CONJUNCTS_THEN2 (LABEL_TAC "m2") (LABEL_TAC "m3"))) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  MAP_EVERY (fun (a,a',b,b',l) ->
    MP_TAC(SPECL [a; a'; b; b'; `B:real`; `d:real`] NS_T46MOD_PROD_DIFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC l))
   [`u:real`, `u':real`, `f:real`, `f':real`, "p1";
    `u:real`, `u':real`, `u:real`, `u':real`, "p2";
    `f:real`, `f':real`, `f:real`, `f':real`, "p3";
    `ue:real`, `ue':real`, `f:real`, `f':real`, "p4";
    `u:real`, `u':real`, `fe:real`, `fe':real`, "p5";
    `u:real`, `u':real`, `ue:real`, `ue':real`, "p6";
    `f:real`, `f':real`, `fe:real`, `fe':real`, "p7"] THEN
  MAP_EVERY (fun (p,e,l) ->
    MP_TAC(SPECL [`x:real`; p; `B:real`; e] NS_T46MOD_XMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC l))
   [`f' - f:real`, `d:real`, "x1";
    `fe' - fe:real`, `d:real`, "x2";
    `u' * f' - u * f:real`, `&3 * B * d`, "x3";
    `f' * f' - f * f:real`, `&3 * B * d`, "x4";
    `ue' * f' - ue * f:real`, `&3 * B * d`, "x5";
    `u' * fe' - u * fe:real`, `&3 * B * d`, "x6";
    `f' * fe' - f * fe:real`, `&3 * B * d`, "x7"] THEN
  SUBGOAL_THEN `abs(u' - u) <= d /\ abs(ue' - ue) <= d`
  (CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b2")) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["b1"; "m1"; "m3"] THEN REAL_ARITH_TAC;
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["x1"; "m2"; "m3"] THEN REAL_ARITH_TAC;
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["x3"; "m3"] THEN REAL_ARITH_TAC;
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["p2"; "x4"; "m2"; "m3"] THEN REAL_ARITH_TAC;
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["p3"; "m2"; "m3"] THEN REAL_ARITH_TAC;
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["b2"; "m1"; "m3"] THEN REAL_ARITH_TAC;
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["x2"; "m2"; "m3"] THEN REAL_ARITH_TAC;
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["x5"; "x6"; "m3"] THEN REAL_ARITH_TAC;
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["p6"; "x7"; "m2"; "m3"] THEN REAL_ARITH_TAC;
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["p7"; "m2"; "m3"] THEN REAL_ARITH_TAC]);;

(* The radial integral of a difference that vanishes beyond Xp. *)
let NS_T46MOD_INT_DIFF_BOUND = prove
 (`!(g1:real->real) g2 X Xp B.
     &0 <= X /\ &0 <= Xp /\
     g1 real_integrable_on real_interval[&0,X] /\ g2 real_integrable_on real_interval[&0,X] /\
     (!x. &0 <= x /\ x <= X /\ x <= Xp ==> abs(g2 x - g1 x) <= B) /\
     (!x. Xp <= x /\ x <= X ==> g2 x = g1 x)
     ==> abs(real_integral (real_interval[&0,X]) g2 - real_integral (real_interval[&0,X]) g1)
         <= Xp * B`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [FIRST_X_ASSUM(K ALL_TAC) THEN FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,X]) g2 - real_integral (real_interval[&0,X]) g1 =
                real_integral (real_interval[&0,X]) (\x. (g2:real->real) x - g1 x)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x. (g2:real->real) x - g1 x) real_integrable_on real_interval[&0,X]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `X <= Xp` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B * (X - &0)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN
      EXISTS_TAC `\x. (g2:real->real) x - g1 x` THEN
      ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL; IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_SUB_RZERO] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. (g2:real->real) x - g1 x`; `&0`; `X:real`; `Xp:real`]
                REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `real_integral (real_interval[Xp,X]) (\x. (g2:real->real) x - g1 x) = &0`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `real_interval[Xp,X]` REAL_INTEGRAL_0)] THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_SUB_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RID] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B * (Xp - &0)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN
    EXISTS_TAC `\x. (g2:real->real) x - g1 x` THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
      MAP_EVERY EXISTS_TAC [`&0`; `X:real`] THEN ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
      ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[REAL_SUB_RZERO; REAL_MUL_SYM; REAL_LE_REFL]]);;

(* ========================================================================= *)
(* Fragment f5: the O(1/N) estimates (4.39) at a point: the primitive       *)
(* differences F_N - F0, d_eta (F_N - F0), U_N - U0, d_eta (U_N - U0) on    *)
(* [0, Xp] x [-1, 1], and the shears a_N - aL, bs_N - bL on [Xm, Xp]       *)
(* (aL = a0 - 2 d_phi Ap, bL = bs0 + 2 d_phi Bp at phi = N log X).           *)
(* ========================================================================= *)

(* Agreement on an open set gives agreement of values and eta-partials. *)
let NS_T46MOD_AGREE_PT = prove
 (`!(F1:real^2->real^1) (U1:real^2->real^1) (F2:real^2->real^1) (U2:real^2->real^1) s X eta.
     open s /\ vector[X;eta] IN s /\ (!w. w IN s ==> F1 w = F2 w /\ U1 w = U2 w)
     ==> ns_pv F1 X eta = ns_pv F2 X eta /\ ns_peta F1 X eta = ns_peta F2 X eta /\
         ns_pv U1 X eta = ns_pv U2 X eta /\ ns_peta U1 X eta = ns_peta U2 X eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv; ns_peta] THEN ASM_SIMP_TAC[] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
  EXISTS_TAC `s:real^2->bool` THEN ASM_SIMP_TAC[]);;

let NS_T46MOD_ABS_MUL_LE = prove
 (`!a b A B. abs a <= A /\ abs b <= B ==> abs(a * b) <= A * B`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_ABS_POS]);;

(* The algebra of the four primitive differences (q = exp(A / N)). *)
let NS_T46MOD_PRIM_ALG = prove
 (`!f fe u ue A A2 B B2 q s N Bc.
     abs f <= Bc /\ abs fe <= Bc /\ abs A <= Bc /\ abs A2 <= Bc /\ abs B <= Bc /\ abs B2 <= Bc /\
     &0 <= s /\ s <= Bc /\ &1 <= Bc /\ &0 < N /\ abs(q - &1) <= &2 * abs(A / N) /\
     &0 < q /\ q <= &2
     ==> abs(f * q - f) <= &4 * Bc pow 3 / N /\
         abs(q * (fe + f * A2 / N) - fe) <= &4 * Bc pow 3 / N /\
         abs((u + s * f * B / N) - u) <= &4 * Bc pow 3 / N /\
         abs((ue + s * (fe * B + f * B2) / N) - ue) <= &4 * Bc pow 3 / N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[real_div] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[real_div]) THEN
  SUBGOAL_THEN `&0 < inv N` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_INV]; ALL_TAC] THEN
  ABBREV_TAC `k = inv N` THEN
  SUBGOAL_THEN `!c. abs c <= Bc ==> abs(c * k) <= Bc * k` (LABEL_TAC "ck") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs k = k` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(q - &1) <= &2 * (Bc * k)` (LABEL_TAC "q1") THENL
   [UNDISCH_TAC `abs(q - &1) <= &2 * abs(A * k)` THEN
    USE_THEN "ck" (MP_TAC o SPEC `A:real`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs q <= &2` (LABEL_TAC "qa") THENL
   [UNDISCH_TAC `&0 < q` THEN UNDISCH_TAC `q <= &2` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Bc pow 2 * k /\ Bc pow 2 * k <= Bc pow 3 * k /\ &0 <= Bc pow 3 * k`
  (CONJUNCTS_THEN2 (LABEL_TAC "m0") (CONJUNCTS_THEN2 (LABEL_TAC "m1") (LABEL_TAC "m2"))) THENL
   [SUBGOAL_THEN `&1 <= Bc pow 2 /\ Bc pow 2 <= Bc pow 3` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1` THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
        REWRITE_TAC[ARITH_RULE `3 = SUC 2`; real_pow] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(f * (q - &1)) <= Bc * (&2 * (Bc * k))` (LABEL_TAC "d1") THENL
   [MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs((q - &1) * fe) <= (&2 * (Bc * k)) * Bc` (LABEL_TAC "d2a") THENL
   [MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(q * (f * (A2 * k))) <= &2 * (Bc * (Bc * k))` (LABEL_TAC "d2b") THENL
   [MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ck" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(s * (f * (B * k))) <= Bc * (Bc * (Bc * k))` (LABEL_TAC "d3") THENL
   [MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN CONJ_TAC THENL
     [UNDISCH_TAC `&0 <= s` THEN UNDISCH_TAC `s <= Bc` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ck" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(s * ((fe * B + f * B2) * k)) <= Bc * ((Bc * Bc + Bc * Bc) * k)`
  (LABEL_TAC "d4") THENL
   [MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN CONJ_TAC THENL
     [UNDISCH_TAC `&0 <= s` THEN UNDISCH_TAC `s <= Bc` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs k = k` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= a /\ abs y <= b ==> abs(x + y) <= a + b`) THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["d1"; "m0"; "m1"; "m2"] THEN REAL_ARITH_TAC;
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["d2a"; "d2b"; "m0"; "m1"; "m2"] THEN REAL_ARITH_TAC;
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["d3"; "m2"] THEN REAL_ARITH_TAC;
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["d4"; "m2"] THEN REAL_ARITH_TAC]);;

(* |A / N| <= 1/2 from |A| <= Bc and 2 Bc <= N. *)
let NS_T46MOD_ADIV_HALF = prove
 (`!A Bc N. abs A <= Bc /\ &1 <= Bc /\ &2 * Bc <= N ==> abs(A / N) <= &1 / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < N` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < N ==> abs N = N`; REAL_LE_LDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

(* The four primitive differences on [0, Xp] x [-1, 1]. *)
let NS_T46MOD_PRIM = prove
 (`!W (F0:real^2->real^1) (U0:real^2->real^1) (Ap:real^3->real^1) (Bp:real^3->real^1)
    N Xm Xp dl Bc x eta.
     open W /\ smooth_map_on W F0 /\ smooth_map_on W U0 /\ ns_bp_cstrip (&0) Xp SUBSET W /\
     smooth_map_on (:real^3) Ap /\ smooth_map_on (:real^3) Bp /\ &0 < Xm /\ &0 < dl /\
     (!w:real^3. w$1 <= Xm + dl \/ Xp - dl <= w$1 ==> Ap w = vec 0 /\ Bp w = vec 0) /\
     &1 <= Bc /\ &2 * Bc <= N /\ sqrt(&2 * Xp) <= Bc /\
     (!X eta. &0 <= X /\ X <= Xp /\ abs eta <= &1
              ==> abs(ns_pv F0 X eta) <= Bc /\ abs(ns_peta F0 X eta) <= Bc) /\
     (!X eta phi. Xm <= X /\ X <= Xp /\ abs eta <= &1
        ==> abs(drop(Ap(vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 2 Ap (vector[X; eta; phi]))) <= Bc /\
            abs(drop(Bp(vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 2 Bp (vector[X; eta; phi]))) <= Bc) /\
     &0 <= x /\ x <= Xp /\ abs eta <= &1
     ==> abs(ns_pv (ns_t46mod_F Ap N F0) x eta - ns_pv F0 x eta) <= &4 * Bc pow 3 / N /\
         abs(ns_peta (ns_t46mod_F Ap N F0) x eta - ns_peta F0 x eta) <= &4 * Bc pow 3 / N /\
         abs(ns_pv (ns_t46mod_U Bp N F0 U0) x eta - ns_pv U0 x eta) <= &4 * Bc pow 3 / N /\
         abs(ns_peta (ns_t46mod_U Bp N F0 U0) x eta - ns_peta U0 x eta) <= &4 * Bc pow 3 / N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < N /\ ~(N = &0)` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Ap:real^3->real^1`; `Bp:real^3->real^1`; `N:real`; `F0:real^2->real^1`;
                 `U0:real^2->real^1`; `Xm + dl`; `Xp - dl`] NS_T46MOD_MOD_PROPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < Xm` THEN UNDISCH_TAC `&0 < dl` THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `smooth_map_on W (ns_t46mod_F Ap N (F0:real^2->real^1)) /\
                smooth_map_on W (ns_t46mod_U Bp N (F0:real^2->real^1) U0)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `W':real^2->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &4 * Bc pow 3 / N` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `x < Xm + dl` THENL
   [MP_TAC(ISPECL [`ns_t46mod_F Ap N (F0:real^2->real^1)`; `ns_t46mod_U Bp N (F0:real^2->real^1) U0`;
                   `F0:real^2->real^1`; `U0:real^2->real^1`; `{w:real^2 | w$1 < Xm + dl}`;
                   `x:real`; `eta:real`] NS_T46MOD_AGREE_PT) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[NS_T46MOD_HALFPLANE_OPEN; IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `Xp - dl < (w:real^2)$1`)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_ABS_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `Xm <= x /\ &0 < x` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(x < Xm + dl)` THEN UNDISCH_TAC `&0 < Xm` THEN UNDISCH_TAC `&0 < dl` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[x;eta] IN (W:real^2->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_bp_cstrip (&0) Xp SUBSET W` THEN
    REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pv (ns_t46mod_F Ap N (F0:real^2->real^1)) x eta =
    ns_pv F0 x eta * exp(drop(Ap(vector[x; eta; N * log x])) / N) /\
    ns_pv (ns_t46mod_U Bp N (F0:real^2->real^1) U0) x eta =
    ns_pv U0 x eta + sqrt(&2 * x) * ns_pv F0 x eta * drop(Bp(vector[x; eta; N * log x])) / N`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[ns_pv; ns_t46mod_F; ns_t46mod_U; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`W:real^2->bool`; `Ap:real^3->real^1`; `N:real`; `F0:real^2->real^1`;
                 `x:real`; `eta:real`] NS_T46MOD_PETA_F) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`W:real^2->bool`; `Bp:real^3->real^1`; `N:real`; `F0:real^2->real^1`;
                 `U0:real^2->real^1`; `x:real`; `eta:real`] NS_T46MOD_PETA_U) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`; `N * log x`] o check (fun th ->
    can (find_term ((=) `partial_derivative 2 (Bp:real^3->real^1)`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o check (fun th ->
    can (find_term ((=) `ns_peta (F0:real^2->real^1)`)) (concl th) && is_forall(concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPEC `drop((Ap:real^3->real^1)(vector[x; eta; N * log x])) / N` NS_T46MOD_EXP_SUB1) THEN
  ANTS_TAC THENL [MATCH_MP_TAC NS_T46MOD_ADIV_HALF THEN EXISTS_TAC `Bc:real` THEN ASM_REWRITE_TAC[];
                  STRIP_TAC] THEN
  MATCH_MP_TAC NS_T46MOD_PRIM_ALG THEN
  EXISTS_TAC `drop((Ap:real^3->real^1)(vector[x; eta; N * log x]))` THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt(&2 * Xp)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC]);;

(* The exact shears of the modulated pair, (C.13), and their deviation from the loop. *)
let NS_T46MOD_SHEAR_ALG = prove
 (`!X f pXF pXU s q A1 A3 B B1 B3 N.
     &0 < X /\ &0 < f /\ &0 < s /\ s pow 2 = &2 * X /\ &0 < q /\ ~(N = &0)
     ==> --(&2 * X * (q * (pXF + f * (A1 + N * inv X * A3) / N)) / (f * q)) =
         (--(&2 * X * pXF / f) - &2 * A3) - &2 * X * A1 / N /\
         &2 * X * (pXU + (s * (pXF * B + f * (B1 + N * inv X * B3)) + f * B / s) / N) /
         (s * (f * q)) =
         (&2 * X * pXU / (s * f) + &2 * B3 + ((&1 - --(&2 * X * pXF / f)) * B + &2 * X * B1) / N) / q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(X = &0) /\ ~(f = &0) /\ ~(s = &0) /\ ~(q = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN UNDISCH_TAC `s pow 2 = &2 * X` THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let NS_T46MOD_SHEAR_BOUND = prove
 (`!a0 b0 A A1 A3 B B1 B3 X Xp N Bc q.
     abs a0 <= Bc /\ abs b0 <= Bc /\ abs A <= Bc /\ abs A1 <= Bc /\ abs B <= Bc /\
     abs B1 <= Bc /\ abs B3 <= Bc /\
     &0 < X /\ X <= Xp /\ Xp <= Bc /\ &1 <= Bc /\ &0 < N /\ &0 < q /\
     abs(inv q - &1) <= &2 * abs(A / N) /\ inv q <= &2
     ==> abs(((a0 - &2 * A3) - &2 * X * A1 / N) - (a0 - &2 * A3)) <= &16 * Bc pow 3 / N /\
         abs((b0 + &2 * B3 + ((&1 - a0) * B + &2 * X * B1) / N) / q - (b0 + &2 * B3))
           <= &16 * Bc pow 3 / N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[real_div] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[real_div]) THEN
  SUBGOAL_THEN `&0 < inv N /\ &0 < inv q` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV]; ALL_TAC] THEN
  ABBREV_TAC `k = inv N` THEN ABBREV_TAC `r = inv q` THEN
  SUBGOAL_THEN `abs(A * k) <= Bc * k /\ abs(A1 * k) <= Bc * k` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs k = k` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= Bc pow 2 /\ Bc pow 2 <= Bc pow 3` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1` THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[ARITH_RULE `3 = SUC 2`; real_pow] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Bc pow 2 * k /\ Bc pow 2 * k <= Bc pow 3 * k`
  (CONJUNCTS_THEN2 (LABEL_TAC "m0") (LABEL_TAC "m1")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(X * (A1 * k)) <= Bc * (Bc * k)` (LABEL_TAC "da") THENL
   [MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(b0 + &2 * B3) <= &3 * Bc` (LABEL_TAC "P") THENL
   [UNDISCH_TAC `abs b0 <= Bc` THEN UNDISCH_TAC `abs B3 <= Bc` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs((&1 - a0) * B) <= (&2 * Bc) * Bc /\ abs(X * B1) <= Bc * Bc`
  (CONJUNCTS_THEN2 (LABEL_TAC "D1") (LABEL_TAC "D2")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((b0 + &2 * B3) * (r - &1)) <= (&3 * Bc) * (&2 * (Bc * k))` (LABEL_TAC "e1") THENL
   [MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN USE_THEN "P" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * abs(A * k)` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(((&1 - a0) * B + &2 * X * B1) * k * r) <= (&4 * Bc pow 2) * (k * &2)`
  (LABEL_TAC "e2") THENL
   [MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN CONJ_TAC THENL
     [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["D1"; "D2"] THEN REWRITE_TAC[REAL_POW_2] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 < k` THEN REAL_ARITH_TAC;
        UNDISCH_TAC `&0 < r` THEN UNDISCH_TAC `r <= &2` THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["da"; "m0"; "m1"] THEN REWRITE_TAC[REAL_POW_2] THEN
    REAL_ARITH_TAC;
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["e1"; "e2"; "m0"; "m1"] THEN REWRITE_TAC[REAL_POW_2] THEN
    REAL_ARITH_TAC]);;

(* The shears of the modulated pair on [Xm, Xp]: a_N = aL - 2 X d_X Ap / N,  *)
(* bs_N = (bL + ((1 - a0) Bp + 2 X d_X Bp) / N) exp(-Ap / N) (C.13).       *)
let NS_T46MOD_SHEAR = prove
 (`!W (F0:real^2->real^1) (U0:real^2->real^1) (Ap:real^3->real^1) (Bp:real^3->real^1)
    N Xp Bc X eta.
     open W /\ smooth_map_on W F0 /\ smooth_map_on W U0 /\
     smooth_map_on W (ns_t46mod_F Ap N F0) /\ smooth_map_on W (ns_t46mod_U Bp N F0 U0) /\
     smooth_map_on (:real^3) Ap /\ smooth_map_on (:real^3) Bp /\
     vector[X;eta] IN W /\ &0 < X /\ X <= Xp /\ Xp <= Bc /\ &1 <= Bc /\ &2 * Bc <= N /\
     &0 < ns_pv F0 X eta /\ abs(ns_profa F0 X eta) <= Bc /\ abs(ns_profbs F0 U0 X eta) <= Bc /\
     abs(drop(Ap(vector[X; eta; N * log X]))) <= Bc /\
     abs(drop(partial_derivative 1 Ap (vector[X; eta; N * log X]))) <= Bc /\
     abs(drop(Bp(vector[X; eta; N * log X]))) <= Bc /\
     abs(drop(partial_derivative 1 Bp (vector[X; eta; N * log X]))) <= Bc /\
     abs(drop(partial_derivative 3 Bp (vector[X; eta; N * log X]))) <= Bc
     ==> abs(ns_profa (ns_t46mod_F Ap N F0) X eta -
             (ns_profa F0 X eta - &2 * drop(partial_derivative 3 Ap (vector[X; eta; N * log X]))))
         <= &16 * Bc pow 3 / N /\
         abs(ns_profbs (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0) X eta -
             (ns_profbs F0 U0 X eta + &2 * drop(partial_derivative 3 Bp (vector[X; eta; N * log X]))))
         <= &16 * Bc pow 3 / N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < N /\ ~(N = &0)` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`W:real^2->bool`; `Ap:real^3->real^1`; `N:real`; `F0:real^2->real^1`;
                 `X:real`; `eta:real`] NS_T46MOD_PX_F) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`W:real^2->bool`; `Bp:real^3->real^1`; `N:real`; `F0:real^2->real^1`;
                 `U0:real^2->real^1`; `X:real`; `eta:real`] NS_T46MOD_PX_U) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_pv (ns_t46mod_F Ap N (F0:real^2->real^1)) X eta =
                ns_pv F0 X eta * exp(drop(Ap(vector[X; eta; N * log X])) / N)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pv; ns_t46mod_F; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_profa; ns_profbs; ns_profE]) THEN
  REWRITE_TAC[ns_profa; ns_profbs; ns_profE] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `--(drop((Ap:real^3->real^1)(vector[X; eta; N * log X])) / N)` NS_T46MOD_EXP_SUB1) THEN
  REWRITE_TAC[REAL_ABS_NEG; REAL_EXP_NEG] THEN ANTS_TAC THENL
   [MATCH_MP_TAC NS_T46MOD_ADIV_HALF THEN EXISTS_TAC `Bc:real` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  ABBREV_TAC `q = exp(drop((Ap:real^3->real^1)(vector[X; eta; N * log X])) / N)` THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL [EXPAND_TAC "q" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * X) /\ sqrt(&2 * X) pow 2 = &2 * X` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:real`; `ns_pv (F0:real^2->real^1) X eta`; `ns_pX (F0:real^2->real^1) X eta`;
                `ns_pX (U0:real^2->real^1) X eta`; `sqrt(&2 * X)`; `q:real`;
                `drop(partial_derivative 1 (Ap:real^3->real^1) (vector[X; eta; N * log X]))`;
                `drop(partial_derivative 3 (Ap:real^3->real^1) (vector[X; eta; N * log X]))`;
                `drop((Bp:real^3->real^1)(vector[X; eta; N * log X]))`;
                `drop(partial_derivative 1 (Bp:real^3->real^1) (vector[X; eta; N * log X]))`;
                `drop(partial_derivative 3 (Bp:real^3->real^1) (vector[X; eta; N * log X]))`;
                `N:real`] NS_T46MOD_SHEAR_ALG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC NS_T46MOD_SHEAR_BOUND THEN
  MAP_EVERY EXISTS_TAC [`drop((Ap:real^3->real^1)(vector[X; eta; N * log X]))`; `Xp:real`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f6: the cumulative integrals (4.15) and their eta-derivatives  *)
(* change by at most Xp * 16 B^2 d at every X > 0 when the primitive      *)
(* differences are at most d on [0, Xp] x [-1, 1] and the pairs agree      *)
(* beyond Xp (the increment formulas after (4.39)).                        *)
(* ========================================================================= *)

let NS_T46MOD_DETA_INTEGRANDS_INTEGRABLE = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) X eta.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\ &0 <= X /\
     (!x. x IN real_interval[&0,X] ==> vector[x;eta] IN V)
     ==> (\x. ns_peta U x eta) real_integrable_on real_interval[&0,X] /\
         (\x. &2 * x * ns_peta Fp x eta) real_integrable_on real_interval[&0,X] /\
         (\x. ns_peta U x eta * ns_profH Fp x eta + ns_pv U x eta * &2 * x * ns_peta Fp x eta)
           real_integrable_on real_interval[&0,X] /\
         (\x. &2 * ns_pv U x eta * ns_peta U x eta - &2 * x * ns_pv Fp x eta * ns_peta Fp x eta)
           real_integrable_on real_interval[&0,X] /\
         (\x. &2 * ns_pv Fp x eta * ns_peta Fp x eta) real_integrable_on real_interval[&0,X]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `eta:real`; `real_interval[&0,X]`]
                NSMF_PV_CONT) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `eta:real`; `real_interval[&0,X]`]
                NSMF_PV_CONT) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `eta:real`; `real_interval[&0,X]`]
                NSMF_PETA_CONT) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `eta:real`; `real_interval[&0,X]`]
                NSMF_PETA_CONT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN REWRITE_TAC[ns_profH] THEN
  NS_T46MOD_REAL_CONT_TAC);;

(* E^2 / 2 = X F^2 for X >= 0. *)
let NS_T46MOD_PROFE_SQ2 = prove
 (`!(Fp:real^2->real^1) x eta.
     &0 <= x ==> ns_profE Fp x eta pow 2 / &2 = x * ns_pv Fp x eta pow 2`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NSMF_PROFE_SQ] THEN REAL_ARITH_TAC);;

let NS_T46MOD_MOM_BOUNDS = prove
 (`!W d0 (F0:real^2->real^1) (U0:real^2->real^1) (F1:real^2->real^1) (U1:real^2->real^1)
    Xp c B d X eta.
     &0 < d0 /\ open W /\ ns_bp_chalf (--d0) SUBSET W /\
     smooth_map_on W F0 /\ smooth_map_on W U0 /\ smooth_map_on W F1 /\ smooth_map_on W U1 /\
     &0 < Xp /\ c < Xp /\ (!w:real^2. c < w$1 ==> F1 w = F0 w /\ U1 w = U0 w) /\
     (!x e. &0 <= x /\ x <= Xp /\ abs e <= &1
            ==> abs(ns_pv F0 x e) <= B /\ abs(ns_peta F0 x e) <= B /\
                abs(ns_pv U0 x e) <= B /\ abs(ns_peta U0 x e) <= B) /\
     (!x e. &0 <= x /\ x <= Xp /\ abs e <= &1
            ==> abs(ns_pv F1 x e - ns_pv F0 x e) <= d /\ abs(ns_peta F1 x e - ns_peta F0 x e) <= d /\
                abs(ns_pv U1 x e - ns_pv U0 x e) <= d /\ abs(ns_peta U1 x e - ns_peta U0 x e) <= d) /\
     Xp <= B /\ &1 <= B /\ &0 <= d /\ d <= &1 /\ &0 < X /\ abs eta <= &1
     ==> abs(ns_momM U1 X eta - ns_momM U0 X eta) <= Xp * (&16 * B pow 2 * d) /\
         abs(ns_momI F1 X eta - ns_momI F0 X eta) <= Xp * (&16 * B pow 2 * d) /\
         abs(ns_momJ F1 U1 X eta - ns_momJ F0 U0 X eta) <= Xp * (&16 * B pow 2 * d) /\
         abs(ns_momS F1 U1 X eta - ns_momS F0 U0 X eta) <= Xp * (&16 * B pow 2 * d) /\
         abs(ns_momCp F1 X eta - ns_momCp F0 X eta) <= Xp * (&16 * B pow 2 * d) /\
         abs(ns_bp_deta (ns_momM U1) X eta - ns_bp_deta (ns_momM U0) X eta)
           <= Xp * (&16 * B pow 2 * d) /\
         abs(ns_bp_deta (ns_momI F1) X eta - ns_bp_deta (ns_momI F0) X eta)
           <= Xp * (&16 * B pow 2 * d) /\
         abs(ns_bp_deta (ns_momJ F1 U1) X eta - ns_bp_deta (ns_momJ F0 U0) X eta)
           <= Xp * (&16 * B pow 2 * d) /\
         abs(ns_bp_deta (ns_momS F1 U1) X eta - ns_bp_deta (ns_momS F0 U0) X eta)
           <= Xp * (&16 * B pow 2 * d) /\
         abs(ns_bp_deta (ns_momCp F1) X eta - ns_bp_deta (ns_momCp F0) X eta)
           <= Xp * (&16 * B pow 2 * d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* A star-shaped box inside W around [0, X] x [-1, 1]. *)
  MP_TAC(ISPECL [`W:real^2->bool`; `--d0`; `X + &1`] NS_T46MOD_HALFSTRIP_BOX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `B0 = ns_bp_box (--d0 - e) (X + &1) (&1 + e)` THEN
  SUBGOAL_THEN `open (B0:real^2->bool) /\ ns_bp_star B0 /\
                (!x. &0 <= x /\ x <= X ==> vector[x;eta] IN B0)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B0" THEN REWRITE_TAC[NS_T46MOD_BOX_OPEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46MOD_BOX_STAR THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g:real^2->real^1. smooth_map_on W g ==> smooth_map_on B0 g` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on B0 (F0:real^2->real^1) /\ smooth_map_on B0 (U0:real^2->real^1) /\
                smooth_map_on B0 (F1:real^2->real^1) /\ smooth_map_on B0 (U1:real^2->real^1)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN real_interval[&0,X] ==> vector[x;eta] IN (B0:real^2->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* The eta-derivatives of the cumulative integrals as radial integrals. *)
  MP_TAC(ISPECL [`B0:real^2->bool`; `F0:real^2->real^1`; `U0:real^2->real^1`]
                NS_T46MOD_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`X:real`; `eta:real`] o last o CONJUNCTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_REFL]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`B0:real^2->bool`; `F1:real^2->real^1`; `U1:real^2->real^1`]
                NS_T46MOD_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`X:real`; `eta:real`] o last o CONJUNCTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_REFL]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
  (* The ten integrand differences on [0, Xp], and agreement beyond Xp. *)
  SUBGOAL_THEN
   `!x. &0 <= x /\ x <= Xp
        ==> abs(ns_pv (U1:real^2->real^1) x eta - ns_pv (U0:real^2->real^1) x eta)
              <= &16 * B pow 2 * d /\
            abs(&2 * x * ns_pv (F1:real^2->real^1) x eta - &2 * x * ns_pv (F0:real^2->real^1) x eta)
              <= &16 * B pow 2 * d /\
            abs(ns_pv U1 x eta * (&2 * x * ns_pv F1 x eta) - ns_pv U0 x eta * (&2 * x * ns_pv F0 x eta))
              <= &16 * B pow 2 * d /\
            abs((ns_pv U1 x eta pow 2 - x * ns_pv F1 x eta pow 2) -
                (ns_pv U0 x eta pow 2 - x * ns_pv F0 x eta pow 2)) <= &16 * B pow 2 * d /\
            abs(ns_pv F1 x eta pow 2 - ns_pv F0 x eta pow 2) <= &16 * B pow 2 * d /\
            abs(ns_peta U1 x eta - ns_peta U0 x eta) <= &16 * B pow 2 * d /\
            abs(&2 * x * ns_peta F1 x eta - &2 * x * ns_peta F0 x eta) <= &16 * B pow 2 * d /\
            abs((ns_peta U1 x eta * (&2 * x * ns_pv F1 x eta) + ns_pv U1 x eta * &2 * x * ns_peta F1 x eta) -
                (ns_peta U0 x eta * (&2 * x * ns_pv F0 x eta) + ns_pv U0 x eta * &2 * x * ns_peta F0 x eta))
              <= &16 * B pow 2 * d /\
            abs((&2 * ns_pv U1 x eta * ns_peta U1 x eta - &2 * x * ns_pv F1 x eta * ns_peta F1 x eta) -
                (&2 * ns_pv U0 x eta * ns_peta U0 x eta - &2 * x * ns_pv F0 x eta * ns_peta F0 x eta))
              <= &16 * B pow 2 * d /\
            abs(&2 * ns_pv F1 x eta * ns_peta F1 x eta - &2 * ns_pv F0 x eta * ns_peta F0 x eta)
              <= &16 * B pow 2 * d`
  (LABEL_TAC "alg") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46MOD_ALG10 THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. Xp <= x ==> ns_pv (F1:real^2->real^1) x eta = ns_pv (F0:real^2->real^1) x eta /\
                    ns_peta F1 x eta = ns_peta F0 x eta /\
                    ns_pv (U1:real^2->real^1) x eta = ns_pv (U0:real^2->real^1) x eta /\
                    ns_peta U1 x eta = ns_peta U0 x eta`
  (LABEL_TAC "agr") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46MOD_AGREE_PT THEN
    EXISTS_TAC `{w:real^2 | c < w$1}` THEN
    REWRITE_TAC[NS_T46MOD_HALFPLANE_OPEN_GT; IN_ELIM_THM; VECTOR_2] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* Integrability of all twenty integrands. *)
  MP_TAC(ISPECL [`B0:real^2->bool`; `F0:real^2->real^1`; `U0:real^2->real^1`; `X:real`; `eta:real`]
                NS_T46MOD_INTEGRANDS_INTEGRABLE) THEN
  MP_TAC(ISPECL [`B0:real^2->bool`; `F1:real^2->real^1`; `U1:real^2->real^1`; `X:real`; `eta:real`]
                NS_T46MOD_INTEGRANDS_INTEGRABLE) THEN
  MP_TAC(ISPECL [`B0:real^2->bool`; `F0:real^2->real^1`; `U0:real^2->real^1`; `X:real`; `eta:real`]
                NS_T46MOD_DETA_INTEGRANDS_INTEGRABLE) THEN
  MP_TAC(ISPECL [`B0:real^2->bool`; `F1:real^2->real^1`; `U1:real^2->real^1`; `X:real`; `eta:real`]
                NS_T46MOD_DETA_INTEGRANDS_INTEGRABLE) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_T46MOD_INT_DIFF_BOUND THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; ns_profH; NS_T46MOD_PROFE_SQ2] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  USE_THEN "agr" (MP_TAC o SPEC `x:real`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_profE]);;

(* Adapted from NS_BP_MSMOOTH_SUBSET (ns_t46_asm.ml). *)
let NS_T46MOD_MSMOOTH_SUBSET = prove
 (`!V V' (Fp:real^2->real^1) (U:real^2->real^1).
     ns_bp_msmooth V Fp U /\ V' SUBSET V ==> ns_bp_msmooth V' Fp U`,
  REWRITE_TAC[ns_bp_msmooth] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[]);;

(* d_eta E = sqrt(2X) d_eta F. *)
let NS_T46MOD_DETA_PROFE = prove
 (`!V (Fp:real^2->real^1) X eta.
     open V /\ V SUBSET {w:real^2 | &0 < w$1} /\ smooth_map_on V Fp /\
     vector[X;eta] IN V /\ abs eta <= &1
     ==> ns_bp_deta (ns_profE Fp) X eta = sqrt(&2 * X) * ns_peta Fp X eta`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_bp_deta (ns_profE (Fp:real^2->real^1)) X eta =
                ns_peta (ns_bp_mmap (ns_profE Fp)) X eta` SUBST1_TAC THENL
   [REWRITE_TAC[ns_bp_deta; ns_peta]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46MOD_PETA_LINE THEN
  MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `\e. sqrt(&2 * X) * ns_pv (Fp:real^2->real^1) X e`] THEN
  ASM_SIMP_TAC[NS_T46MOD_EMAP_SMOOTH] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pv; ns_bp_mmap; ns_profE; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
  MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]);;

(* All the closeness estimates for the modulated pair at frequency N:      *)
(* d = 4 Bc^3 / N bounds the primitive differences, 16 Bc^3 d everything.  *)
let NS_T46MOD_PAIR_BOUNDS = prove
 (`!W d0 (F0:real^2->real^1) (U0:real^2->real^1) (Ap:real^3->real^1) (Bp:real^3->real^1)
    N Xm Xp dl Bc.
     &0 < d0 /\ open W /\ ns_bp_chalf (--d0) SUBSET W /\
     smooth_map_on W F0 /\ smooth_map_on W U0 /\
     smooth_map_on (:real^3) Ap /\ smooth_map_on (:real^3) Bp /\
     &0 < Xm /\ Xm < Xp /\ &0 < dl /\
     (!w:real^3. w$1 <= Xm + dl \/ Xp - dl <= w$1 ==> Ap w = vec 0 /\ Bp w = vec 0) /\
     &1 <= Bc /\ &2 * Bc <= N /\ Xp <= Bc /\ sqrt(&2 * Xp) <= Bc /\ &4 * Bc pow 3 / N <= &1 /\
     (!X eta. &0 <= X /\ X <= Xp /\ abs eta <= &1
              ==> abs(ns_pv F0 X eta) <= Bc /\ abs(ns_peta F0 X eta) <= Bc /\
                  abs(ns_pv U0 X eta) <= Bc /\ abs(ns_peta U0 X eta) <= Bc) /\
     (!X eta phi. Xm <= X /\ X <= Xp /\ abs eta <= &1
        ==> abs(drop(Ap(vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 2 Ap (vector[X; eta; phi]))) <= Bc /\
            abs(drop(Bp(vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 2 Bp (vector[X; eta; phi]))) <= Bc)
     ==> (!X eta. &0 < X /\ abs eta <= &1
            ==> abs(ns_momM (ns_t46mod_U Bp N F0 U0) X eta - ns_momM U0 X eta)
                  <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N) /\
                abs(ns_momI (ns_t46mod_F Ap N F0) X eta - ns_momI F0 X eta)
                  <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N) /\
                abs(ns_momJ (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0) X eta -
                    ns_momJ F0 U0 X eta) <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N) /\
                abs(ns_momS (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0) X eta -
                    ns_momS F0 U0 X eta) <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N) /\
                abs(ns_momCp (ns_t46mod_F Ap N F0) X eta - ns_momCp F0 X eta)
                  <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N) /\
                abs(ns_bp_deta (ns_momM (ns_t46mod_U Bp N F0 U0)) X eta -
                    ns_bp_deta (ns_momM U0) X eta) <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N) /\
                abs(ns_bp_deta (ns_momI (ns_t46mod_F Ap N F0)) X eta -
                    ns_bp_deta (ns_momI F0) X eta) <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N) /\
                abs(ns_bp_deta (ns_momJ (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0)) X eta -
                    ns_bp_deta (ns_momJ F0 U0) X eta) <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N) /\
                abs(ns_bp_deta (ns_momS (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0)) X eta -
                    ns_bp_deta (ns_momS F0 U0) X eta) <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N) /\
                abs(ns_bp_deta (ns_momCp (ns_t46mod_F Ap N F0)) X eta -
                    ns_bp_deta (ns_momCp F0) X eta) <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N)) /\
         (!X eta. Xm <= X /\ X <= Xp /\ abs eta <= &1
            ==> abs(ns_profE (ns_t46mod_F Ap N F0) X eta - ns_profE F0 X eta)
                  <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N) /\
                abs(ns_bp_deta (ns_profE (ns_t46mod_F Ap N F0)) X eta -
                    ns_bp_deta (ns_profE F0) X eta) <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N) /\
                abs(ns_pv (ns_t46mod_U Bp N F0 U0) X eta - ns_pv U0 X eta)
                  <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N) /\
                abs(ns_peta (ns_t46mod_U Bp N F0 U0) X eta - ns_peta U0 X eta)
                  <= &16 * Bc pow 3 * (&4 * Bc pow 3 / N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `d = &4 * Bc pow 3 / N` THEN
  SUBGOAL_THEN `&0 < N /\ ~(N = &0) /\ &0 <= d` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < N` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "d" THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Ap:real^3->real^1`; `Bp:real^3->real^1`; `N:real`; `F0:real^2->real^1`;
                 `U0:real^2->real^1`; `Xm + dl`; `Xp - dl`] NS_T46MOD_MOD_PROPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < Xm` THEN UNDISCH_TAC `&0 < dl` THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `smooth_map_on W (ns_t46mod_F Ap N (F0:real^2->real^1)) /\
                smooth_map_on W (ns_t46mod_U Bp N (F0:real^2->real^1) U0)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `W':real^2->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_cstrip (&0) Xp SUBSET (W:real^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_chalf (--d0)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; ns_bp_cstrip; ns_bp_chalf; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x e. &0 <= x /\ x <= Xp /\ abs e <= &1
          ==> abs(ns_pv (ns_t46mod_F Ap N (F0:real^2->real^1)) x e - ns_pv F0 x e) <= d /\
              abs(ns_peta (ns_t46mod_F Ap N F0) x e - ns_peta F0 x e) <= d /\
              abs(ns_pv (ns_t46mod_U Bp N F0 (U0:real^2->real^1)) x e - ns_pv U0 x e) <= d /\
              abs(ns_peta (ns_t46mod_U Bp N F0 U0) x e - ns_peta U0 x e) <= d`
  (LABEL_TAC "prim") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "d" THEN MATCH_MP_TAC NS_T46MOD_PRIM THEN
    MAP_EVERY EXISTS_TAC [`W:real^2->bool`; `Xm:real`; `Xp:real`; `dl:real`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. &0 < X /\ X <= Xp ==> sqrt(&2 * X) <= Bc /\ &0 <= sqrt(&2 * X)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt(&2 * Xp)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `d <= &16 * Bc pow 3 * d /\ Bc * d <= &16 * Bc pow 3 * d /\
                Xp * (&16 * Bc pow 2 * d) <= &16 * Bc pow 3 * d` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= Bc pow 2 /\ Bc <= Bc pow 2 /\ Bc pow 2 <= Bc pow 3` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_2; ARITH_RULE `3 = SUC 2`; real_pow] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1` THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_REAL_ARITH_TAC;
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= Bc pow 3` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&1 * d <= Bc3 * d /\ &0 <= Bc3 * d ==> d <= &16 * Bc3 * d`) THEN
      CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LE_RMUL) THEN TRY(MATCH_MP_TAC REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `Bc * d <= Bc3 * d /\ &0 <= Bc3 * d ==> Bc * d <= &16 * Bc3 * d`) THEN
      CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LE_RMUL) THEN TRY(MATCH_MP_TAC REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `Xp * (&16 * Bc pow 2 * d) <= Bc * (&16 * Bc pow 2 * d)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
        REWRITE_TAC[ARITH_RULE `3 = SUC 2`; real_pow] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`W:real^2->bool`; `d0:real`; `F0:real^2->real^1`; `U0:real^2->real^1`;
                   `ns_t46mod_F Ap N (F0:real^2->real^1)`; `ns_t46mod_U Bp N (F0:real^2->real^1) U0`;
                   `Xp:real`; `Xp - dl`; `Bc:real`; `d:real`; `X:real`; `eta:real`]
                  NS_T46MOD_MOM_BOUNDS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
      GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `Xp - dl < (w:real^2)$1`)) (concl th))) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `Xp * (&16 * Bc pow 2 * d)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "prim" (MP_TAC o SPECL [`X:real`; `eta:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th ->
    can (find_term ((=) `&0 <= sqrt(&2 * X)`)) (concl th) && is_forall(concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `vector[X;eta] IN W INTER {w:real^2 | &0 < w$1}` ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTER; IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_bp_cstrip (&0) Xp SUBSET (W:real^2->bool)` THEN
    REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `open (W INTER {w:real^2 | &0 < w$1}) /\
                W INTER {w:real^2 | &0 < w$1} SUBSET {w:real^2 | &0 < w$1}` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[OPEN_INTER; NS_T46MOD_HALFPLANE_OPEN_GT; INTER_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`W INTER {w:real^2 | &0 < w$1}`; `F0:real^2->real^1`; `X:real`; `eta:real`]
                NS_T46MOD_DETA_PROFE) THEN
  MP_TAC(ISPECL [`W INTER {w:real^2 | &0 < w$1}`; `ns_t46mod_F Ap N (F0:real^2->real^1)`;
                 `X:real`; `eta:real`] NS_T46MOD_DETA_PROFE) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_SUBSET; INTER_SUBSET] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[INTER_SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[INTER_SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ns_profE; GSYM REAL_SUB_LDISTRIB] THEN
  SUBGOAL_THEN
   `abs(sqrt(&2 * X) * (ns_pv (ns_t46mod_F Ap N (F0:real^2->real^1)) X eta - ns_pv F0 X eta)) <= Bc * d /\
    abs(sqrt(&2 * X) * (ns_peta (ns_t46mod_F Ap N F0) X eta - ns_peta F0 X eta)) <= Bc * d`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46MOD_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 <= sqrt(&2 * X)` THEN UNDISCH_TAC `sqrt(&2 * X) <= Bc` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
   [EXISTS_TAC `Bc * d`; EXISTS_TAC `Bc * d`; EXISTS_TAC `d:real`; EXISTS_TAC `d:real`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f7: the compact set of loop values for the margin of Psi       *)
(* (4.41), the choice of the frequency N, and small helpers.                 *)
(* ========================================================================= *)

let NS_T46MOD_PERIODIC_FLOOR = prove
 (`!(g:real^3->real^1).
     (!X eta phi. g(vector[X; eta; phi + &1]) = g(vector[X; eta; phi]))
     ==> !X eta phi. g(vector[X; eta; phi]) = g(vector[X; eta; phi - floor phi]) /\
                     &0 <= phi - floor phi /\ phi - floor phi <= &1`,
  GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP NS_T46MOD_PERIODIC_NUM) THEN
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `phi:real` FLOOR) THEN REWRITE_TAC[INTEGER_CASES] THEN
  STRIP_TAC THEN (REPEAT CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]) THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `X:real`; `eta:real`; `phi - &n`]) THEN
    REWRITE_TAC[REAL_SUB_ADD] THEN DISCH_THEN ACCEPT_TAC;
    ASM_REWRITE_TAC[REAL_SUB_RNEG]]);;

let NS_T46MOD_VECTOR3_ETA = prove
 (`!v:real^3. vector[v$1; v$2; v$3] = v`,
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3]);;

let NS_T46MOD_NORM4_BOUND = prove
 (`!x:real^4. norm x <= abs(x$1) + abs(x$2) + abs(x$3) + abs(x$4)`,
  GEN_TAC THEN MP_TAC(ISPEC `x:real^4` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_4; SUM_4]);;

(* Copied from ns_t46_asm.ml (NS_BP_SMOOTH_VECTOR2), renamed. *)
let NS_T46MOD_SMOOTH_VECTOR2 = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. vector[f x; g x]:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. vector[f x; g x]:real^2`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2]);;

(* The loop values (aL, bL, p1, p2) over I x [-1,1] x [0,1] form a compact set. *)
let NS_T46MOD_LOOPSET_COMPACT = prove
 (`!(VP:real^2->bool) (a:real^2->real^1) (bs:real^2->real^1) (p1:real^2->real^1)
    (p2:real^2->real^1) (Ap:real^3->real^1) (Bp:real^3->real^1) Xm Xp.
     open VP /\ ns_bp_cstrip Xm Xp SUBSET VP /\
     smooth_map_on VP a /\ smooth_map_on VP bs /\ smooth_map_on VP p1 /\ smooth_map_on VP p2 /\
     smooth_map_on (:real^3) Ap /\ smooth_map_on (:real^3) Bp
     ==> compact (IMAGE (\v:real^3.
                    vector[drop(a(vector[v$1; v$2])) - &2 * drop(partial_derivative 3 Ap v);
                           drop(bs(vector[v$1; v$2])) + &2 * drop(partial_derivative 3 Bp v);
                           drop(p1(vector[v$1; v$2])); drop(p2(vector[v$1; v$2]))]:real^4)
                  (interval[vector[Xm; --(&1); &0], vector[Xp; &1; &1]]))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
  REWRITE_TAC[COMPACT_INTERVAL] THEN
  ABBREV_TAC `S3 = {v:real^3 | vector[v$1; v$2]:real^2 IN VP}` THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\v:real^3. vector[v$1; v$2]:real^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46MOD_SMOOTH_VECTOR2 THEN SIMP_TAC[OPEN_UNIV; SMOOTH_MAP_ON_LIFT_COORDINATE];
    ALL_TAC] THEN
  SUBGOAL_THEN `open (S3:real^3->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S3" THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON
      (ASSUME `smooth_map_on (:real^3) (\v:real^3. vector[v$1; v$2]:real^2)`)) THEN
    SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `interval[vector[Xm; --(&1); &0], vector[Xp; &1; &1]] SUBSET (S3:real^3->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S3" THEN REWRITE_TAC[SUBSET; IN_INTERVAL; IN_ELIM_THM; DIMINDEX_3; FORALL_3;
                                     VECTOR_3] THEN
    X_GEN_TAC `v:real^3` THEN STRIP_TAC THEN
    UNDISCH_TAC `ns_bp_cstrip Xm Xp SUBSET VP` THEN
    REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `S3:real^3->bool` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!g:real^2->real^1. smooth_map_on VP g
                ==> smooth_map_on S3 (\v:real^3. lift(drop(g(vector[v$1; v$2]))))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    SUBGOAL_THEN `(\v:real^3. (g:real^2->real^1)(vector[v$1; v$2])) =
                  g o (\v:real^3. vector[v$1; v$2]:real^2)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `VP:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "S3" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. smooth_map_on S3 (\v:real^3. lift(drop(partial_derivative i (Ap:real^3->real^1) v))) /\
                    smooth_map_on S3 (\v:real^3. lift(drop(partial_derivative i (Bp:real^3->real^1) v)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
    ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46MOD_SMOOTH_VECTOR4 THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46MOD_SL_SUB; MATCH_MP_TAC NS_T46MOD_SL_ADD] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_T46MOD_SL_MUL THEN
  ASM_SIMP_TAC[NS_T46MOD_SL_CONST]);;

(* A frequency N with K <= N and K / N <= m. *)
let NS_T46MOD_CHOOSE_N = prove
 (`!K m. &0 <= K /\ &0 < m /\ m <= &1 ==> ?N. K <= N /\ &0 < N /\ K / N <= m`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `(K + &1) / m` THEN
  SUBGOAL_THEN `&0 < (K + &1) / m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K * &1` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LMUL]; ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `m * (K + &1) / m = K + &1` SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN
      SUBGOAL_THEN `m * inv m = &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC; CONV_TAC REAL_RING];
      REAL_ARITH_TAC]]);;

(* The admissible cone for the modulated pair on I x [-1,1] (4.41): the     *)
(* shears are within 16 Bc^3 / N of the loop values (Lemma 4.11 margin set  *)
(* K) and ps within C del of ps0 (Lemma 4.4(ii) through NS_T46MOD_STAB).    *)
let NS_T46MOD_CONE_GIVEN = prove
 (`!h (Pax:real->real) (F0:real^2->real^1) (U0:real^2->real^1) W d0 Xm Xp VP dl
    (Ap:real^3->real^1) (Bp:real^3->real^1) C dlS dP Bc N X eta.
     &0 < h /\ h < &1 / &2 /\ &0 < Xm /\ Xm < Xp /\
     &0 < d0 /\ open W /\ ns_bp_chalf (--d0) SUBSET W /\ smooth_map_on W F0 /\ smooth_map_on W U0 /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv F0 X eta) /\
     open VP /\ ns_bp_cstrip Xm Xp SUBSET VP /\ VP SUBSET {w:real^2 | &0 < w$1} /\
     ns_bp_msmooth VP F0 U0 /\
     &0 < dl /\ smooth_map_on (:real^3) Ap /\ smooth_map_on (:real^3) Bp /\
     (!X eta phi. Ap(vector[X; eta; phi + &1]) = Ap(vector[X; eta; phi]) /\
                  Bp(vector[X; eta; phi + &1]) = Bp(vector[X; eta; phi])) /\
     (!w:real^3. w$1 <= Xm + dl \/ Xp - dl <= w$1 ==> Ap w = vec 0 /\ Bp w = vec 0) /\
     &0 <= C /\
     (!(F2:real^2->real^1) (U2:real^2->real^1) V2 del.
        open V2 /\ ns_bp_cstrip Xm Xp SUBSET V2 /\ V2 SUBSET {w:real^2 | &0 < w$1} /\
        ns_bp_msmooth V2 F2 U2 /\ del <= dlS /\
        ns_bp_mclose (ns_bp_cstrip Xm Xp) del F0 U0 F2 U2
        ==> !X eta. Xm <= X /\ X <= Xp /\ abs eta <= &1
                    ==> abs(ns_bp_ps1m h F2 U2 X eta - ns_bp_ps1m h F0 U0 X eta) <= C * del /\
                        abs(ns_bp_ps2m h F2 U2 (ns_bp_press Pax F2) X eta -
                            ns_bp_ps2m h F0 U0 (ns_bp_press Pax F0) X eta) <= C * del) /\
     (!x y:real^4.
        x IN IMAGE (\v:real^3.
                 vector[ns_profa F0 (v$1) (v$2) - &2 * drop(partial_derivative 3 Ap v);
                        ns_profbs F0 U0 (v$1) (v$2) + &2 * drop(partial_derivative 3 Bp v);
                        ns_bp_ps1m h F0 U0 (v$1) (v$2);
                        ns_bp_ps2m h F0 U0 (ns_bp_press Pax F0) (v$1) (v$2)]:real^4)
               (interval[vector[Xm; --(&1); &0], vector[Xp; &1; &1]]) /\
        norm(y - x) < dP
        ==> ns_admissible_cone (y$1) (y$2) (y$3) (y$4)) /\
     &1 <= Bc /\ Xp <= Bc /\ sqrt(&2 * Xp) <= Bc /\
     (!X eta. &0 <= X /\ X <= Xp /\ abs eta <= &1
              ==> abs(ns_pv F0 X eta) <= Bc /\ abs(ns_peta F0 X eta) <= Bc /\
                  abs(ns_pv U0 X eta) <= Bc /\ abs(ns_peta U0 X eta) <= Bc) /\
     (!X eta. Xm <= X /\ X <= Xp /\ abs eta <= &1
              ==> abs(ns_profa F0 X eta) <= Bc /\ abs(ns_profbs F0 U0 X eta) <= Bc) /\
     (!X eta phi. Xm <= X /\ X <= Xp /\ abs eta <= &1
        ==> abs(drop(Ap(vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 1 Ap (vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 2 Ap (vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 3 Ap (vector[X; eta; phi]))) <= Bc /\
            abs(drop(Bp(vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 1 Bp (vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 2 Bp (vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 3 Bp (vector[X; eta; phi]))) <= Bc) /\
     &2 * Bc <= N /\ &4 * Bc pow 3 / N <= &1 /\
     &16 * Bc pow 3 * (&4 * Bc pow 3 / N) <= dlS /\
     &16 * Bc pow 3 / N + &16 * Bc pow 3 / N +
     C * (&16 * Bc pow 3 * (&4 * Bc pow 3 / N)) + C * (&16 * Bc pow 3 * (&4 * Bc pow 3 / N)) < dP /\
     Xm <= X /\ X <= Xp /\ abs eta <= &1
     ==> ns_bp_admm h (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0)
                      (ns_bp_press Pax (ns_t46mod_F Ap N F0)) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `del = &16 * Bc pow 3 * (&4 * Bc pow 3 / N)` THEN
  SUBGOAL_THEN `&0 < N /\ ~(N = &0) /\ &0 < X` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* The modulated pair: agreement, smoothness, positivity, closeness. *)
  MP_TAC(ISPECL [`Ap:real^3->real^1`; `Bp:real^3->real^1`; `N:real`; `F0:real^2->real^1`;
                 `U0:real^2->real^1`; `Xm + dl`; `Xp - dl`] NS_T46MOD_MOD_PROPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < Xm` THEN UNDISCH_TAC `&0 < dl` THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `smooth_map_on W (ns_t46mod_F Ap N (F0:real^2->real^1)) /\
                smooth_map_on W (ns_t46mod_U Bp N (F0:real^2->real^1) U0)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `W':real^2->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`W:real^2->bool`; `d0:real`; `F0:real^2->real^1`; `U0:real^2->real^1`;
                 `Ap:real^3->real^1`; `Bp:real^3->real^1`; `N:real`; `Xm:real`; `Xp:real`;
                 `dl:real`; `Bc:real`] NS_T46MOD_PAIR_BOUNDS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  (* A common open set with the moment maps of both pairs smooth. *)
  MP_TAC(ISPECL [`ns_t46mod_F Ap N (F0:real^2->real^1)`; `ns_t46mod_U Bp N (F0:real^2->real^1) U0`;
                 `W:real^2->bool`; `d0:real`] NS_T46MOD_MOM_SMOOTH_HALF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `&0 < drop((F0:real^2->real^1) w)`)) (concl th))) THEN
    REWRITE_TAC[GSYM ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `V2:real^2->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `ns_bp_msmooth V2 (ns_t46mod_F Ap N (F0:real^2->real^1)) (ns_t46mod_U Bp N F0 U0)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[ns_bp_msmooth]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_cstrip Xm Xp SUBSET (V2:real^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) <= &1}` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `VV = VP INTER (V2:real^2->bool)` THEN
  SUBGOAL_THEN `(VV:real^2->bool) SUBSET VP /\ VV SUBSET V2 /\ open VV` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "VV" THEN REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC OPEN_INTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_cstrip Xm Xp SUBSET VV /\ VV SUBSET {w:real^2 | &0 < w$1} /\
                ns_bp_msmooth VV F0 U0 /\
                ns_bp_msmooth VV (ns_t46mod_F Ap N (F0:real^2->real^1)) (ns_t46mod_U Bp N F0 U0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "VV" THEN REWRITE_TAC[SUBSET_INTER] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `VP:real^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46MOD_MSMOOTH_SUBSET THEN EXISTS_TAC `VP:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46MOD_MSMOOTH_SUBSET THEN EXISTS_TAC `V2:real^2->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Closeness of the pairs, hence of ps. *)
  SUBGOAL_THEN `ns_bp_mclose (ns_bp_cstrip Xm Xp) del F0 U0 (ns_t46mod_F Ap N (F0:real^2->real^1))
                             (ns_t46mod_U Bp N F0 U0)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46MOD_MCLOSE_PW THEN EXISTS_TAC `VV:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`Y:real`; `e:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < Y` ASSUME_TAC THENL
     [UNDISCH_TAC `Xm <= Y` THEN UNDISCH_TAC `&0 < Xm` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* ps closeness from Lemma 4.4 (ii). *)
  FIRST_X_ASSUM(MP_TAC o SPECL [`ns_t46mod_F Ap N (F0:real^2->real^1)`;
                                `ns_t46mod_U Bp N (F0:real^2->real^1) U0`;
                                `V2:real^2->bool`; `del:real`] o check (fun th ->
    can (find_term ((=) `dlS:real`)) (concl th) && is_forall(concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPECL [`X:real`; `eta:real`])] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ps1") (LABEL_TAC "ps2"))] THEN
  (* Shear closeness to the loop values at phi = N log X. *)
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`; `N * log X`] o check (fun th ->
    can (find_term ((=) `partial_derivative 3 (Bp:real^3->real^1)`)) (concl th) &&
    can (find_term ((=) `Bc:real`)) (concl th) && is_forall(concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
    can (find_term ((=) `ns_profbs (F0:real^2->real^1) U0`)) (concl th) && is_forall(concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`W:real^2->bool`; `F0:real^2->real^1`; `U0:real^2->real^1`; `Ap:real^3->real^1`;
                 `Bp:real^3->real^1`; `N:real`; `Xp:real`; `Bc:real`; `X:real`; `eta:real`]
                NS_T46MOD_SHEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ns_bp_chalf (--d0) SUBSET W` THEN
      REWRITE_TAC[SUBSET; ns_bp_chalf; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sh1") (LABEL_TAC "sh2"))] THEN
  (* Periodic reduction of the phase to [0, 1]. *)
  SUBGOAL_THEN
   `(!X eta phi. partial_derivative 3 (Ap:real^3->real^1) (vector[X; eta; phi + &1]) =
                 partial_derivative 3 Ap (vector[X; eta; phi])) /\
    (!X eta phi. partial_derivative 3 (Bp:real^3->real^1) (vector[X; eta; phi + &1]) =
                 partial_derivative 3 Bp (vector[X; eta; phi]))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46MOD_PERIODIC_PARTIAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:real`; `eta:real`; `N * log X`]
    (MATCH_MP NS_T46MOD_PERIODIC_FLOOR (ASSUME
      `!X eta phi. partial_derivative 3 (Ap:real^3->real^1) (vector[X; eta; phi + &1]) =
                   partial_derivative 3 Ap (vector[X; eta; phi])`))) THEN
  MP_TAC(SPECL [`X:real`; `eta:real`; `N * log X`]
    (MATCH_MP NS_T46MOD_PERIODIC_FLOOR (ASSUME
      `!X eta phi. partial_derivative 3 (Bp:real^3->real^1) (vector[X; eta; phi + &1]) =
                   partial_derivative 3 Bp (vector[X; eta; phi])`))) THEN
  ABBREV_TAC `p = N * log X - floor(N * log X)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pB") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pA") STRIP_ASSUME_TAC) THEN
  (* The margin of Psi at the loop value with phi = p. *)
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`vector[ns_profa (F0:real^2->real^1) X eta -
            &2 * drop(partial_derivative 3 (Ap:real^3->real^1) (vector[X; eta; p]));
            ns_profbs F0 (U0:real^2->real^1) X eta +
            &2 * drop(partial_derivative 3 (Bp:real^3->real^1) (vector[X; eta; p]));
            ns_bp_ps1m h F0 U0 X eta; ns_bp_ps2m h F0 U0 (ns_bp_press Pax F0) X eta]:real^4`;
    `vector[ns_profa (ns_t46mod_F Ap N (F0:real^2->real^1)) X eta;
            ns_profbs (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 (U0:real^2->real^1)) X eta;
            ns_bp_ps1m h (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0) X eta;
            ns_bp_ps2m h (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0)
                       (ns_bp_press Pax (ns_t46mod_F Ap N F0)) X eta]:real^4`] o
    check (fun th -> can (find_term ((=) `dP:real`)) (concl th))) THEN
  REWRITE_TAC[VECTOR_4; ns_bp_admm] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `vector[X; eta; p]:real^3` THEN
    REWRITE_TAC[VECTOR_3; IN_INTERVAL; DIMINDEX_3; FORALL_3] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `abs((vector[ns_profa (ns_t46mod_F Ap N (F0:real^2->real^1)) X eta;
            ns_profbs (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 (U0:real^2->real^1)) X eta;
            ns_bp_ps1m h (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0) X eta;
            ns_bp_ps2m h (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0)
                       (ns_bp_press Pax (ns_t46mod_F Ap N F0)) X eta]:real^4 -
     vector[ns_profa F0 X eta - &2 * drop(partial_derivative 3 (Ap:real^3->real^1) (vector[X; eta; p]));
            ns_profbs F0 U0 X eta + &2 * drop(partial_derivative 3 (Bp:real^3->real^1) (vector[X; eta; p]));
            ns_bp_ps1m h F0 U0 X eta; ns_bp_ps2m h F0 U0 (ns_bp_press Pax F0) X eta])$1) +
     abs((vector[ns_profa (ns_t46mod_F Ap N F0) X eta;
            ns_profbs (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0) X eta;
            ns_bp_ps1m h (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0) X eta;
            ns_bp_ps2m h (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0)
                       (ns_bp_press Pax (ns_t46mod_F Ap N F0)) X eta]:real^4 -
     vector[ns_profa F0 X eta - &2 * drop(partial_derivative 3 Ap (vector[X; eta; p]));
            ns_profbs F0 U0 X eta + &2 * drop(partial_derivative 3 Bp (vector[X; eta; p]));
            ns_bp_ps1m h F0 U0 X eta; ns_bp_ps2m h F0 U0 (ns_bp_press Pax F0) X eta])$2) +
     abs((vector[ns_profa (ns_t46mod_F Ap N F0) X eta;
            ns_profbs (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0) X eta;
            ns_bp_ps1m h (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0) X eta;
            ns_bp_ps2m h (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0)
                       (ns_bp_press Pax (ns_t46mod_F Ap N F0)) X eta]:real^4 -
     vector[ns_profa F0 X eta - &2 * drop(partial_derivative 3 Ap (vector[X; eta; p]));
            ns_profbs F0 U0 X eta + &2 * drop(partial_derivative 3 Bp (vector[X; eta; p]));
            ns_bp_ps1m h F0 U0 X eta; ns_bp_ps2m h F0 U0 (ns_bp_press Pax F0) X eta])$3) +
     abs((vector[ns_profa (ns_t46mod_F Ap N F0) X eta;
            ns_profbs (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0) X eta;
            ns_bp_ps1m h (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0) X eta;
            ns_bp_ps2m h (ns_t46mod_F Ap N F0) (ns_t46mod_U Bp N F0 U0)
                       (ns_bp_press Pax (ns_t46mod_F Ap N F0)) X eta]:real^4 -
     vector[ns_profa F0 X eta - &2 * drop(partial_derivative 3 Ap (vector[X; eta; p]));
            ns_profbs F0 U0 X eta + &2 * drop(partial_derivative 3 Bp (vector[X; eta; p]));
            ns_bp_ps1m h F0 U0 X eta; ns_bp_ps2m h F0 U0 (ns_bp_press Pax F0) X eta])$4)` THEN
  REWRITE_TAC[NS_T46MOD_NORM4_BOUND] THEN
  REWRITE_TAC[VECTOR_SUB_COMPONENT; VECTOR_4] THEN
  USE_THEN "pA" (SUBST1_TAC o SYM) THEN USE_THEN "pB" (SUBST1_TAC o SYM) THEN
  MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["sh1"; "sh2"; "ps1"; "ps2"] THEN
  UNDISCH_TAC `&16 * Bc pow 3 / N + &16 * Bc pow 3 / N + C * del + C * del < dP` THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f8: bounds of the reference pair, the choice of N, and the      *)
(* theorem NS_BP_MODULATION (Step 2 of the proof of Theorem 4.6).           *)
(* ========================================================================= *)

(* Bounds of the reference pair on [0, Xp] x [-1,1] and of two maps smooth  *)
(* around I x [-1,1].                                                         *)
let NS_T46MOD_BASE_BOUNDS = prove
 (`!W (F0:real^2->real^1) (U0:real^2->real^1) VP (a:real^2->real^1) (b:real^2->real^1) Xm Xp.
     open W /\ smooth_map_on W F0 /\ smooth_map_on W U0 /\ ns_bp_cstrip (&0) Xp SUBSET W /\
     open VP /\ ns_bp_cstrip Xm Xp SUBSET VP /\ smooth_map_on VP a /\ smooth_map_on VP b
     ==> ?B. (!X eta. &0 <= X /\ X <= Xp /\ abs eta <= &1
                      ==> abs(ns_pv F0 X eta) <= B /\ abs(ns_peta F0 X eta) <= B /\
                          abs(ns_pv U0 X eta) <= B /\ abs(ns_peta U0 X eta) <= B) /\
             (!X eta. Xm <= X /\ X <= Xp /\ abs eta <= &1
                      ==> abs(ns_pv a X eta) <= B /\ abs(ns_pv b X eta) <= B)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!g:real^2->real^1. smooth_map_on W g ==> g continuous_on ns_bp_cstrip (&0) Xp`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g:real^2->real^1. smooth_map_on VP g ==> g continuous_on ns_bp_cstrip Xm Xp`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `VP:real^2->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on W (partial_derivative 2 (F0:real^2->real^1)) /\
                smooth_map_on W (partial_derivative 2 (U0:real^2->real^1))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun (g,k,bb) ->
    MP_TAC(ISPECL [g; k] NS_T46MOD_CONTINUOUS_BOUNDED) THEN
    ANTS_TAC THENL [REWRITE_TAC[NS_T46MOD_CSTRIP_COMPACT] THEN ASM_SIMP_TAC[];
                    DISCH_THEN(X_CHOOSE_TAC bb)])
   [`F0:real^2->real^1`, `ns_bp_cstrip (&0) Xp`, `B1:real`;
    `partial_derivative 2 (F0:real^2->real^1)`, `ns_bp_cstrip (&0) Xp`, `B2:real`;
    `U0:real^2->real^1`, `ns_bp_cstrip (&0) Xp`, `B3:real`;
    `partial_derivative 2 (U0:real^2->real^1)`, `ns_bp_cstrip (&0) Xp`, `B4:real`;
    `a:real^2->real^1`, `ns_bp_cstrip Xm Xp`, `B5:real`;
    `b:real^2->real^1`, `ns_bp_cstrip Xm Xp`, `B6:real`] THEN
  EXISTS_TAC `abs B1 + abs B2 + abs B3 + abs B4 + abs B5 + abs B6` THEN
  REWRITE_TAC[ns_pv; ns_peta; GSYM NORM_1] THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `vector[X;eta]:real^2` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `norm:real^1->real`)) (concl th)))) THEN
  REWRITE_TAC[NS_T46MOD_IN_CSTRIP] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* The frequency N: large enough for all the margins. *)
let NS_T46MOD_N_CONDITIONS = prove
 (`!Bc C dlS eps dP.
     &1 <= Bc /\ &0 <= C /\ &0 < dlS /\ &0 < eps /\ &0 < dP
     ==> ?N. &2 * Bc <= N /\ &4 * Bc pow 3 / N <= &1 /\
             &16 * Bc pow 3 * (&4 * Bc pow 3 / N) <= dlS /\
             &16 * Bc pow 3 * (&4 * Bc pow 3 / N) <= eps /\
             &16 * Bc pow 3 / N + &16 * Bc pow 3 / N +
             C * (&16 * Bc pow 3 * (&4 * Bc pow 3 / N)) +
             C * (&16 * Bc pow 3 * (&4 * Bc pow 3 / N)) < dP`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `m = min (min (&1) dlS) (min eps (dP / &2))` THEN
  SUBGOAL_THEN `&0 < m /\ m <= &1 /\ m <= dlS /\ m <= eps /\ m < dP` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= Bc pow 3` ASSUME_TAC THENL
   [MP_TAC(SPECL [`3`; `&1`; `Bc:real`] REAL_POW_LE2) THEN REWRITE_TAC[REAL_POW_ONE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `P = Bc pow 3` THEN
  SUBGOAL_THEN `&0 <= C * (P * P)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Bc <= P /\ &1 <= P * P` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `3 = SUC(SUC(SUC 0))`; real_pow; REAL_MUL_RID] THEN
      SUBGOAL_THEN `&1 <= Bc * Bc` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1` THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
        DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1` THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&2 * Bc + &36 * P + &64 * (P * P) + &128 * (C * (P * P))`; `m:real`]
               NS_T46MOD_CHOOSE_N) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `N:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `N:real` THEN
  SUBGOAL_THEN `&0 < inv N` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_INV]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[real_div]) THEN REWRITE_TAC[real_div] THEN
  ABBREV_TAC `t = inv N` THEN
  SUBGOAL_THEN `!Q. Q <= &2 * Bc + &36 * P + &64 * (P * P) + &128 * (C * (P * P))
                    ==> Q * t <= m` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&2 * Bc + &36 * P + &64 * (P * P) + &128 * (C * (P * P))) * t` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `m:real` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `m:real` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&16 * P * &4 * P * t = (&64 * (P * P)) * t` SUBST1_TAC THENL
     [REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `m:real` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&16 * P * &4 * P * t = (&64 * (P * P)) * t` SUBST1_TAC THENL
     [REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `m:real` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&16 * P * t + &16 * P * t + C * &16 * P * &4 * P * t + C * &16 * P * &4 * P * t =
                  (&32 * P + &128 * (C * (P * P))) * t` SUBST1_TAC THENL
     [REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Step 2 of the proof of Theorem 4.6 ((4.38)-(4.41); the modulation half of *)
(* Prop C.2): NS_BP_MODULATION.  Witnesses: the pair (4.38)                  *)
(* ns_t46mod_F Ap N F0, ns_t46mod_U Bp N F0 U0 for the loop (Ap, Bp) of      *)
(* Lemma 4.11 and N from NS_T46MOD_N_CONDITIONS; del from Lemma 4.11.        *)
(* ------------------------------------------------------------------------- *)

let NS_BP_MODULATION = prove
 (`!h (Pax:real->real) (F0:real^2->real^1) (U0:real^2->real^1) W d0 Xm Xp e0.
     &0 < h /\ h < &1 / &2 /\ &0 < Xm /\ Xm < Xp /\ &0 < e0 /\ &2 * e0 < Xp - Xm /\
     &0 < d0 /\ open W /\ ns_bp_chalf (--d0) SUBSET W /\ smooth_map_on W F0 /\ smooth_map_on W U0 /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv F0 X eta) /\
     (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pax o drop)) /\
     (!X eta. Xm <= X /\ X <= Xp /\ abs eta <= &1 ==> ns_bp_relm h F0 U0 (ns_bp_press Pax F0) X eta) /\
     (!X eta. ((Xm <= X /\ X <= Xm + e0) \/ (Xp - e0 <= X /\ X <= Xp)) /\ abs eta <= &1
              ==> &2 < ns_profa F0 X eta + ns_profbs F0 U0 X eta pow 2 / ns_profa F0 X eta)
     ==> !eps. &0 < eps
               ==> ?(F1:real^2->real^1) (U1:real^2->real^1) del.
                     &0 < del /\
                     (!w. w$1 < Xm + del \/ Xp - del < w$1 ==> F1 w = F0 w /\ U1 w = U0 w) /\
                     (!W'. open W' /\ smooth_map_on W' F0 /\ smooth_map_on W' U0
                           ==> smooth_map_on W' F1 /\ smooth_map_on W' U1) /\
                     (!w. &0 < drop(F0 w) ==> &0 < drop(F1 w)) /\
                     (!X eta. Xm <= X /\ X <= Xp /\ abs eta <= &1
                              ==> ns_bp_admm h F1 U1 (ns_bp_press Pax F1) X eta) /\
                     (!X eta. Xp <= X /\ abs eta <= &1
                        ==> abs(ns_momM U1 X eta - ns_momM U0 X eta) <= eps /\
                            abs(ns_momI F1 X eta - ns_momI F0 X eta) <= eps /\
                            abs(ns_momJ F1 U1 X eta - ns_momJ F0 U0 X eta) <= eps /\
                            abs(ns_momS F1 U1 X eta - ns_momS F0 U0 X eta) <= eps /\
                            abs(ns_momCp F1 X eta - ns_momCp F0 X eta) <= eps /\
                            abs(ns_bp_deta (ns_momM U1) X eta - ns_bp_deta (ns_momM U0) X eta) <= eps /\
                            abs(ns_bp_deta (ns_momI F1) X eta - ns_bp_deta (ns_momI F0) X eta) <= eps /\
                            abs(ns_bp_deta (ns_momJ F1 U1) X eta - ns_bp_deta (ns_momJ F0 U0) X eta) <= eps /\
                            abs(ns_bp_deta (ns_momS F1 U1) X eta - ns_bp_deta (ns_momS F0 U0) X eta) <= eps /\
                            abs(ns_bp_deta (ns_momCp F1) X eta - ns_bp_deta (ns_momCp F0) X eta) <= eps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `eps:real` THEN DISCH_TAC THEN
  (* The open set VP around I x [-1,1]. *)
  MP_TAC(ISPECL [`h:real`; `Pax:real->real`; `F0:real^2->real^1`; `U0:real^2->real^1`;
                 `W:real^2->bool`; `d0:real`; `Xm:real`; `Xp:real`] NS_T46MOD_SETUP_V) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `VP:real^2->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `VP SUBSET {w:real^2 | &0 < w$1}` ASSUME_TAC THENL
   [UNDISCH_TAC `VP SUBSET {w:real^2 | &0 < w$1 /\ &0 < ns_Lh h (w$2)}` THEN SET_TAC[];
    ALL_TAC] THEN
  (* Lemma 4.11 on I x [-1,1]. *)
  MP_TAC(ISPECL [`Xm:real`; `Xp:real`; `e0:real`;
                 `\w:real^2. lift(ns_profa (F0:real^2->real^1) (w$1) (w$2))`;
                 `\w:real^2. lift(ns_profbs (F0:real^2->real^1) (U0:real^2->real^1) (w$1) (w$2))`;
                 `\w:real^2. lift(ns_bp_ps1m h (F0:real^2->real^1) (U0:real^2->real^1) (w$1) (w$2))`;
                 `\w:real^2. lift(ns_bp_ps2m h (F0:real^2->real^1) (U0:real^2->real^1)
                                             (ns_bp_press Pax F0) (w$1) (w$2))`] NS_LEMMA_4_11) THEN
  REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ns_bp_relm]) THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `VP:real^2->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `dl:real` (X_CHOOSE_THEN `mu:real`
      (X_CHOOSE_THEN `Ap:real^3->real^1` (X_CHOOSE_THEN `Bp:real^3->real^1` STRIP_ASSUME_TAC))))] THEN
  (* Lemma 4.4 (ii) around the reference pair. *)
  MP_TAC(ISPECL [`h:real`; `Pax:real->real`; `Xm:real`; `Xp:real`; `F0:real^2->real^1`;
                 `U0:real^2->real^1`; `VP:real^2->bool`] NS_T46MOD_STAB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ns_profE] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `&0 <= X`)) (concl th))) THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `dlS:real` STRIP_ASSUME_TAC))] THEN
  (* The margin of Psi on the compact set of loop values. *)
  MP_TAC(ISPECL [`VP:real^2->bool`;
                 `\w:real^2. lift(ns_profa (F0:real^2->real^1) (w$1) (w$2))`;
                 `\w:real^2. lift(ns_profbs (F0:real^2->real^1) (U0:real^2->real^1) (w$1) (w$2))`;
                 `\w:real^2. lift(ns_bp_ps1m h (F0:real^2->real^1) (U0:real^2->real^1) (w$1) (w$2))`;
                 `\w:real^2. lift(ns_bp_ps2m h (F0:real^2->real^1) (U0:real^2->real^1)
                                             (ns_bp_press Pax F0) (w$1) (w$2))`;
                 `Ap:real^3->real^1`; `Bp:real^3->real^1`; `Xm:real`; `Xp:real`]
                NS_T46MOD_LOOPSET_COMPACT) THEN
  ASM_REWRITE_TAC[VECTOR_2; LIFT_DROP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`IMAGE (\v:real^3.
       vector[ns_profa (F0:real^2->real^1) (v$1) (v$2) -
              &2 * drop(partial_derivative 3 (Ap:real^3->real^1) v);
              ns_profbs F0 (U0:real^2->real^1) (v$1) (v$2) +
              &2 * drop(partial_derivative 3 (Bp:real^3->real^1) v);
              ns_bp_ps1m h F0 U0 (v$1) (v$2);
              ns_bp_ps2m h F0 U0 (ns_bp_press Pax F0) (v$1) (v$2)]:real^4)
      (interval[vector[Xm; --(&1); &0], vector[Xp; &1; &1]])`; `mu:real`] NS_T46MOD_PSI_STABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:real^4`; `j:num`] THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `v:real^3` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[VECTOR_4] THEN
    UNDISCH_TAC `(v:real^3) IN interval[vector[Xm; --(&1); &0], vector[Xp; &1; &1]]` THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(v:real^3)$1`; `(v:real^3)$2`; `(v:real^3)$3`; `j:num`] o
      check (fun th -> can (find_term ((=) `mu:real`)) (concl th) && is_forall(concl th))) THEN
    REWRITE_TAC[NS_T46MOD_VECTOR3_ETA] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `dP:real` STRIP_ASSUME_TAC)] THEN
  (* Uniform bounds of the loop and of the reference pair. *)
  MP_TAC(ISPECL [`Ap:real^3->real^1`; `Bp:real^3->real^1`; `Xm:real`; `Xp:real`]
                NS_T46MOD_LOOP_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `BL:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ns_bp_cstrip (&0) Xp SUBSET (W:real^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_chalf (--d0)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; ns_bp_cstrip; ns_bp_chalf; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`W:real^2->bool`; `F0:real^2->real^1`; `U0:real^2->real^1`; `VP:real^2->bool`;
                 `\w:real^2. lift(ns_profa (F0:real^2->real^1) (w$1) (w$2))`;
                 `\w:real^2. lift(ns_profbs (F0:real^2->real^1) (U0:real^2->real^1) (w$1) (w$2))`;
                 `Xm:real`; `Xp:real`] NS_T46MOD_BASE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN REWRITE_TAC[GSYM ns_pv] THEN
  DISCH_THEN(X_CHOOSE_THEN `BF:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Bc = abs BL + abs BF + Xp + sqrt(&2 * Xp) + &1` THEN
  SUBGOAL_THEN `&0 <= sqrt(&2 * Xp)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= Bc /\ Xp <= Bc /\ sqrt(&2 * Xp) <= Bc /\ BL <= Bc /\ BF <= Bc`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "Bc" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* The frequency N. *)
  MP_TAC(SPECL [`Bc:real`; `C:real`; `dlS:real`; `eps:real`; `dP:real`] NS_T46MOD_N_CONDITIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `N:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < N /\ ~(N = &0)` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* The bounds with the single constant Bc. *)
  SUBGOAL_THEN
   `(!X eta. &0 <= X /\ X <= Xp /\ abs eta <= &1
             ==> abs(ns_pv (F0:real^2->real^1) X eta) <= Bc /\ abs(ns_peta F0 X eta) <= Bc /\
                 abs(ns_pv (U0:real^2->real^1) X eta) <= Bc /\ abs(ns_peta U0 X eta) <= Bc) /\
    (!X eta. Xm <= X /\ X <= Xp /\ abs eta <= &1
             ==> abs(ns_profa F0 X eta) <= Bc /\ abs(ns_profbs F0 U0 X eta) <= Bc) /\
    (!X eta phi. Xm <= X /\ X <= Xp /\ abs eta <= &1
        ==> abs(drop((Ap:real^3->real^1)(vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 1 Ap (vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 2 Ap (vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 3 Ap (vector[X; eta; phi]))) <= Bc /\
            abs(drop((Bp:real^3->real^1)(vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 1 Bp (vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 2 Bp (vector[X; eta; phi]))) <= Bc /\
            abs(drop(partial_derivative 3 Bp (vector[X; eta; phi]))) <= Bc)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        can (find_term ((=) `BF:real`)) (concl th) && can (find_term ((=) `ns_peta (U0:real^2->real^1)`)) (concl th)));
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
        can (find_term ((=) `BF:real`)) (concl th) && can (find_term ((=) `ns_profbs (F0:real^2->real^1) U0`)) (concl th)));
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`; `phi:real`] o check (fun th ->
        can (find_term ((=) `BL:real`)) (concl th) && is_forall(concl th)))] THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`BL <= Bc`; `BF <= Bc`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* The modulated pair. *)
  MAP_EVERY EXISTS_TAC [`ns_t46mod_F Ap N (F0:real^2->real^1)`;
                        `ns_t46mod_U Bp N (F0:real^2->real^1) U0`; `dl:real`] THEN
  MP_TAC(ISPECL [`Ap:real^3->real^1`; `Bp:real^3->real^1`; `N:real`; `F0:real^2->real^1`;
                 `U0:real^2->real^1`; `Xm + dl`; `Xp - dl`] NS_T46MOD_MOD_PROPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < Xm` THEN UNDISCH_TAC `&0 < dl` THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* The admissible cone on I x [-1,1]. *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46MOD_CONE_GIVEN THEN
    MAP_EVERY EXISTS_TAC [`W:real^2->bool`; `d0:real`; `Xm:real`; `Xp:real`; `VP:real^2->bool`;
                          `dl:real`; `C:real`; `dlS:real`; `dP:real`; `Bc:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The cumulative integrals beyond I. *)
  MP_TAC(ISPECL [`W:real^2->bool`; `d0:real`; `F0:real^2->real^1`; `U0:real^2->real^1`;
                 `Ap:real^3->real^1`; `Bp:real^3->real^1`; `N:real`; `Xm:real`; `Xp:real`;
                 `dl:real`; `Bc:real`] NS_T46MOD_PAIR_BOUNDS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&16 * Bc pow 3 * (&4 * Bc pow 3 / N) <= eps` THEN
  SPEC_TAC(`&16 * Bc pow 3 * (&4 * Bc pow 3 / N)`, `q:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `q:real` THEN ASM_REWRITE_TAC[]);;

