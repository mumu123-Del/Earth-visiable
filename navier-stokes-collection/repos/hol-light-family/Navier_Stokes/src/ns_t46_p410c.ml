(* ========================================================================= *)
(* Unit ns_t46_p410c: Prop 4.10, Group C: the transition (B.33)-(B.34) of   *)
(* Lemma B.7 and Prop B.8 of the paper, theorem NS_T46P410_B7B8.            *)
(*                                                                           *)
(* Route.  Beyond Xi = 110 the exit profile is continued by an explicit      *)
(* pair: the logarithmic transition (B.34) of F to the reference angular     *)
(* profile, the restoration of U from U(110, eta) to 4 eta at x = X / XR in  *)
(* [1/2000, 1/1000], and five moment bumps in (1/500, 1/400) (two for U,     *)
(* three for E), whose coefficients solve the normalized repair system       *)
(* (Lemma 4.7 and Lemma A.1, the solver of ns_t46_asm generalized to the     *)
(* exponent lam = -3/5) for the five discrepancies of the base pair.  The    *)
(* relaxed cone on [110, Xh] follows from one barrier identity, d/dX (X H    *)
(* Qs) = H Sq, valid in the moment form for every eta in [-1,1]: Sq stays    *)
(* above 1.3 along the whole continuation, so p1 > 2, and p1 grows linearly  *)
(* in X where the shear bs is nonzero.                                       *)
(*   f0  header;                                                             *)
(*   f1-f3  infrastructure copied (renamed NS_T46P410C_) from fragments f2  *)
(*          and f4r of the assembly unit ns_t46_asm.ml;                     *)
(*   f4-f13  the construction, its smoothness and the cone near 110;        *)
(*   f14-f16  the far region and the cone on all of [110, Xh];              *)
(*   f17-f21  reference moments, bump moments, discrepancies and bounds;    *)
(*   f22  the choice of the constants and the assembly of NS_T46P410_B7B8.  *)
(* ========================================================================= *)

needs "src/ns_t46_p410_base.ml";;
needs "src/ns_t46_l47.ml";;

prioritize_real();;

type_invention_error := true;;

(* Fragment f1: generic infrastructure copied from fragment f2 of ns_t46_asm.ml. *)

(* Copied from ns_t46_asm.ml (NS_BP_CONTINUOUS_BOUNDED), renamed. *)
let NS_T46P410C_CONTINUOUS_BOUNDED = prove
 (`!(f:real^M->real^N) k.
     compact k /\ f continuous_on k ==> ?B. !x. x IN k ==> norm(f x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `k:real^M->bool`] COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE]);;

(* Copied from ns_t46_asm.ml (NS_BP_ITERATED_PARTIAL_BOUNDED), renamed. *)
let NS_T46P410C_ITERATED_PARTIAL_BOUNDED = prove
 (`!(f:real^M->real^N) v k l.
     open v /\ smooth_map_on v f /\ compact k /\ k SUBSET v
     ==> ?B. !x. x IN k ==> norm(iterated_partial l f x) <= B`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_CONTINUOUS_BOUNDED THEN
  ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `v:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[]);;

(* Copied from ns_t46_asm.ml (NS_BP_CONTINUOUS_POS_LBOUND), renamed. *)
let NS_T46P410C_CONTINUOUS_POS_LBOUND = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_REAL_CONT_TAC), renamed. *)
let NS_T46P410C_REAL_CONT_TAC =
  REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_DIV ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_POW) THEN REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; REAL_CONTINUOUS_ON_ID;
                  REAL_OF_NUM_EQ; ARITH_EQ];;

(* Copied from ns_t46_asm.ml (NS_BP_PD_MUL), renamed. *)
let NS_T46P410C_PD_MUL = prove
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
let NS_T46P410C_PD_COORD = prove
 (`!i k w. 1 <= k /\ k <= 2
           ==> drop(partial_derivative i (\y:real^2. lift(y$k)) w) = (basis i:real^2)$k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `linear (\y:real^2. lift(y$k))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_PD_CMUL), renamed. *)
let NS_T46P410C_PD_CMUL = prove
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
let NS_T46P410C_PD_SUB = prove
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
let NS_T46P410C_PETA_INTEGRANDS = prove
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
   [SIMP_TAC[NS_T46P410C_PD_COORD; ARITH; BASIS_COMPONENT; DIMINDEX_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y:real^2. lift(&2 * y$1))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `&2`; `\y:real^2. lift(y$1)`] SMOOTH_MAP_ON_LIFT_CMUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `drop(partial_derivative 2 (\y:real^2. lift(&2 * y$1)) w) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`; `&2`; `2`; `w:real^2`]
                  NS_T46P410C_PD_CMUL) THEN ASM_REWRITE_TAC[LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(&2 * y$1)`; `Fp:real^2->real^1`]
                  SMOOTH_MAP_ON_LIFT_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_peta (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))) x eta =
                &2 * x * ns_peta Fp x eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(&2 * y$1)`; `Fp:real^2->real^1`;
                   `2`; `w:real^2`] NS_T46P410C_PD_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`;
                   `\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                   `2`; `w:real^2`] NS_T46P410C_PD_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `ns_peta (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))) x eta =
                 &2 * x * ns_peta Fp x eta` THEN
    REWRITE_TAC[ns_peta; ns_pv; ns_profH] THEN ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN
    DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(drop((U:real^2->real^1) y) pow 2)`;
                   `\y. lift((y:real^2)$1 * drop((Fp:real^2->real^1) y) pow 2)`;
                   `2`; `w:real^2`] NS_T46P410C_PD_SUB) THEN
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
                     `2`; `w:real^2`] NS_T46P410C_PD_MUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`;
                   `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`; `2`; `w:real^2`] NS_T46P410C_PD_MUL) THEN
    ASM_SIMP_TAC[LIFT_DROP; SMOOTH_MAP_ON_LIFT_POW] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `drop(partial_derivative 2 (\y. lift(drop((Fp:real^2->real^1) y) pow 2)) w) =
                  &2 * drop(Fp w) * drop(partial_derivative 2 Fp w)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN
      MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`;
                     `2`; `w:real^2`] NS_T46P410C_PD_MUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ns_pv] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_peta; ns_pv; REAL_POW_2] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`;
                   `2`; `w:real^2`] NS_T46P410C_PD_MUL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* Copied from ns_t46_asm.ml (NS_BP_MOM_INTEGRAND_EQ), renamed. *)
let NS_T46P410C_MOM_INTEGRAND_EQ = prove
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
let NS_T46P410C_MOM_GEN = prove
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
let NS_T46P410C_SEGMENT_IN = prove
 (`!V X eta x. ns_bp_star V /\ vector[X;eta] IN V /\ &0 < X /\ &0 <= x /\ x <= X
               ==> vector[x;eta]:real^2 IN V`,
  REWRITE_TAC[ns_bp_star] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`vector[X;eta]:real^2`; `x / X`]) THEN
  ASM_SIMP_TAC[VECTOR_2; IN_REAL_INTERVAL; REAL_LE_DIV; REAL_LT_IMP_LE;
               REAL_LE_LDIV_EQ; REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_MUL_LID]);;

(* Copied from ns_t46_asm.ml (NS_BP_MOM_SMOOTH_DETA), renamed. *)
let NS_T46P410C_MOM_SMOOTH_DETA = prove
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
  MP_TAC(SPECL [`Fp:real^2->real^1`; `U:real^2->real^1`] NS_T46P410C_MOM_INTEGRAND_EQ) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `ns_momM (U:real^2->real^1)`]
                NS_T46P410C_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                 `ns_momI (Fp:real^2->real^1)`] NS_T46P410C_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `\y. lift(drop((U:real^2->real^1) y) * &2 * y$1 * drop((Fp:real^2->real^1) y))`;
                 `ns_momJ (Fp:real^2->real^1) (U:real^2->real^1)`] NS_T46P410C_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `\y. lift(drop((U:real^2->real^1) y) pow 2 - y$1 * drop((Fp:real^2->real^1) y) pow 2)`;
                 `ns_momS (Fp:real^2->real^1) (U:real^2->real^1)`] NS_T46P410C_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`;
                 `ns_momCp (Fp:real^2->real^1)`] NS_T46P410C_MOM_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `x:real`; `eta:real`]
                NS_T46P410C_PETA_INTEGRANDS) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410C_SEGMENT_IN THEN
     EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[];
     SIMP_TAC[]]));;

(* Copied from ns_t46_asm.ml (NS_BP_HALFSTRIP_BOX), renamed. *)
let NS_T46P410C_HALFSTRIP_BOX = prove
 (`!W a R. open W /\ ns_bp_chalf a SUBSET W /\ a < R
           ==> ?e. &0 < e /\ ns_bp_box (a - e) R (&1 + e) SUBSET W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_cstrip a R`; `W:real^2->bool`] NS_T46P410_THICKEN) THEN
  REWRITE_TAC[NS_T46P410_CSTRIP_COMPACT] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ns_bp_chalf a` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_bp_cstrip; ns_bp_chalf; SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `vector[max a (min R ((y:real^2)$1)); max (-- &1) (min (&1) (y$2))]:real^2` THEN
  REWRITE_TAC[NS_T46P410_IN_CSTRIP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist] THEN
  MP_TAC(ISPEC `vector[max a (min R ((y:real^2)$1));
                       max (-- &1) (min (&1) (y$2))] - y:real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

(* Copied from ns_t46_asm.ml (NS_BP_OPEN_POSITIVE), renamed. *)
let NS_T46P410C_OPEN_POSITIVE = prove
 (`!(f:real^2->real^1) W. open W /\ f continuous_on W
                          ==> open {w | w IN W /\ &0 < drop(f w)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real^1`; `W:real^2->bool`; `{y:real^1 | &0 < drop y}`]
                CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; OPEN_DROP_POSITIVE]);;

(* Copied from ns_t46_asm.ml (NS_BP_SMOOTH_LOCAL), renamed. *)
let NS_T46P410C_SMOOTH_LOCAL = prove
 (`!s (f:real^M->real^N).
     open s /\ (!x. x IN s ==> ?t. open t /\ x IN t /\ t SUBSET s /\ smooth_map_on t f)
     ==> smooth_map_on s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[smooth_map_on]);;

(* Copied from ns_t46_asm.ml (NS_BP_INTEGRANDS_INTEGRABLE), renamed. *)
let NS_T46P410C_INTEGRANDS_INTEGRABLE = prove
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
      REWRITE_TAC[ns_profH] THEN NS_T46P410C_REAL_CONT_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
  EXISTS_TAC `\x. ns_pv (U:real^2->real^1) x eta pow 2 - x * ns_pv (Fp:real^2->real^1) x eta pow 2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[NSMF_PROFE_SQ] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_T46P410C_REAL_CONT_TAC]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_SQRT), renamed. *)
let NS_T46P410C_SL_SQRT = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_SQRT) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_LOG), renamed. *)
let NS_T46P410C_SL_LOG = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(log(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_LOG) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_SMOOTH_UNION), renamed. *)
let NS_T46P410C_SMOOTH_UNION = prove
 (`!s t (f:real^M->real^N).
     open s /\ open t /\ smooth_map_on s f /\ smooth_map_on t f
     ==> smooth_map_on (s UNION t) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_SMOOTH_LOCAL THEN
  ASM_SIMP_TAC[OPEN_UNION; IN_UNION] THEN X_GEN_TAC `x:real^M` THEN STRIP_TAC THENL
   [EXISTS_TAC `s:real^M->bool`; EXISTS_TAC `t:real^M->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_UNION]);;

(* Copied from ns_t46_asm.ml (NS_BP_PD_BOX_AGREE), renamed. *)
let NS_T46P410C_PD_BOX_AGREE = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_IN_BOX2), renamed. *)
let NS_T46P410C_IN_BOX2 = prove
 (`!a1 a2 b1 b2 (y:real^2).
     y IN interval[vector[a1;a2],vector[b1;b2]] <=>
     a1 <= y$1 /\ y$1 <= b1 /\ a2 <= y$2 /\ y$2 <= b2`,
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN CONV_TAC TAUT);;

(* Copied from ns_t46_asm.ml (NS_BP_LOCAL_PV_CLOSED), renamed. *)
let NS_T46P410C_LOCAL_PV_CLOSED = prove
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
   [GEN_TAC THEN MATCH_MP_TAC NS_T46P410C_PD_BOX_AGREE THEN
    MAP_EVERY EXISTS_TAC [`vector[x / &2; -- &1]:real^2`; `vector[x; &1]:real^2`] THEN
    ASM_REWRITE_TAC[NS_T46P410C_IN_BOX2; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pv; ns_pX; ns_peta] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC);;

(* Copied from ns_t46_asm.ml (NS_BP_LOCAL_MOMENT_FORM_CLOSED), renamed. *)
let NS_T46P410C_LOCAL_MOMENT_FORM_CLOSED = prove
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
    MATCH_MP_TAC NS_T46P410C_PD_BOX_AGREE THEN
    MAP_EVERY EXISTS_TAC [`vector[X / &2; -- &1]:real^2`; `vector[X; &1]:real^2`] THEN
    ASM_REWRITE_TAC[NS_T46P410C_IN_BOX2; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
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
   [REWRITE_TAC[ns_bp_press] THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46P410_SL_ADD THEN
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
                 `c:real`; `X:real`; `eta:real`] NS_T46P410C_LOCAL_PV_CLOSED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`F1:real^2->real^1`; `F2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_T46P410C_LOCAL_PV_CLOSED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_T46P410C_LOCAL_PV_CLOSED) THEN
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


(* Fragment f2: bumps and kernels copied from fragment f4r of ns_t46_asm.ml. *)

(* Copied from ns_t46_asm.ml (NS_BP_CUTOFF_LE1), renamed. *)
let NS_T46P410C_CUTOFF_LE1 = prove
 (`!t. cutoff_flat t <= &1`,
  GEN_TAC THEN REWRITE_TAC[cutoff_flat] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_POS] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_NEG_LE0] THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC);;

(* Copied from ns_t46_asm.ml (NS_BP_BUMP_PROPS), renamed. *)
let NS_T46P410C_BUMP_PROPS = prove
 (`!a b x. &0 <= ns_bp_bump a b x /\ ns_bp_bump a b x <= &1 /\
           (x <= a \/ b <= x ==> ns_bp_bump a b x = &0) /\
           (a < x /\ x < b ==> &0 < ns_bp_bump a b x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_bump] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[CUTOFF_FLAT_POS_LE];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[CUTOFF_FLAT_POS_LE; NS_T46P410C_CUTOFF_LE1];
    DISCH_TAC THEN REWRITE_TAC[REAL_ENTIRE] THEN
    FIRST_X_ASSUM DISJ_CASES_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
    MATCH_MP_TAC CUTOFF_FLAT_ZERO THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[CUTOFF_FLAT_POS_LT] THEN
    ASM_REAL_ARITH_TAC]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_CUTOFF), renamed. *)
let NS_T46P410C_SL_CUTOFF = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(cutoff_flat(f x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. lift(cutoff_flat(f x))) =
                (lift o cutoff_flat o drop) o (\x. lift(f x))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; CUTOFF_FLAT_SMOOTH]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_BUMP), renamed. *)
let NS_T46P410C_SL_BUMP = prove
 (`!s a b (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(ns_bp_bump a b (f x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_bump] THEN MATCH_MP_TAC NS_T46P410_SL_MUL THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46P410C_SL_CUTOFF THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410_SL_SUB THEN ASM_REWRITE_TAC[NS_T46P410_SL_CONST]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_RPOW), renamed. *)
let NS_T46P410C_SL_RPOW = prove
 (`!s (f:real^M->real) p. open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(f x rpow p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `p:real`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

(* Copied from ns_t46_asm.ml (NS_BP_RLAYOUT), renamed. *)
let NS_T46P410C_RLAYOUT = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_KER_ZERO), renamed. *)
let NS_T46P410C_KER_ZERO = prove
 (`!Y0 Y1 c p k m x. 1 <= m /\ (x <= ns_bp_rlo Y0 Y1 k \/ ns_bp_rhi Y0 Y1 k <= x)
     ==> ns_bp_ker Y0 Y1 c p k m x = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[ns_bp_ker; ns_bp_rb] THEN
  MP_TAC(SPECL [`ns_bp_rlo Y0 Y1 k`; `ns_bp_rhi Y0 Y1 k`; `x:real`] NS_T46P410C_BUMP_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[REAL_POW_ZERO] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC]);;

(* Copied from ns_t46_asm.ml (NS_BP_KER_SMOOTH), renamed. *)
let NS_T46P410C_KER_SMOOTH = prove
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
  MATCH_MP_TAC NS_T46P410C_SMOOTH_UNION THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_bp_ker; ns_bp_rb] THEN
    MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN
    MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410C_SL_RPOW THEN ASM_SIMP_TAC[IN_ELIM_THM; LIFT_DROP; ETA_AX] THEN
      REWRITE_TAC[SMOOTH_MAP_ON_ID];
      MATCH_MP_TAC NS_T46P410_SL_POW THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46P410C_SL_BUMP THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX; SMOOTH_MAP_ON_ID]];
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\x:real^1. lift(&0)` THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_T46P410C_KER_ZERO THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* Copied from ns_t46_asm.ml (NS_BP_KER_RCONT), renamed. *)
let NS_T46P410C_KER_RCONT = prove
 (`!Y0 Y1 c p k m s. &0 < ns_bp_rlo Y0 Y1 k /\ 1 <= m
     ==> (ns_bp_ker Y0 Y1 c p k m) real_continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  MP_TAC(SPEC_ALL NS_T46P410C_KER_SMOOTH) THEN ASM_REWRITE_TAC[o_DEF]);;

(* Copied from ns_t46_asm.ml (NS_BP_KER_BOUND), renamed. *)
let NS_T46P410C_KER_BOUND = prove
 (`!Y0 Y1 c p k m. &0 < ns_bp_rlo Y0 Y1 k /\ 1 <= m
     ==> ?B. &0 < B /\ !x. abs(ns_bp_ker Y0 Y1 c p k m x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^1. lift(ns_bp_ker Y0 Y1 c p k m (drop x))`;
                 `interval[lift(ns_bp_rlo Y0 Y1 k), lift(ns_bp_rhi Y0 Y1 k)]`]
                COMPACT_CONTINUOUS_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_INTERVAL] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_SIMP_TAC[NS_T46P410C_KER_SMOOTH];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real` THEN
  ASM_CASES_TAC `ns_bp_rlo Y0 Y1 k <= x /\ x <= ns_bp_rhi Y0 Y1 k` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `lift x`) THEN
    ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; NORM_LIFT];
    MP_TAC(SPECL [`Y0:real`; `Y1:real`; `c:real`; `p:real`; `k:num`; `m:num`; `x:real`]
                 NS_T46P410C_KER_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

(* Copied from ns_t46_asm.ml (NS_BP_KER_INTEGRAL), renamed. *)
let NS_T46P410C_KER_INTEGRAL = prove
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
    EXPAND_TAC "g" THEN MATCH_MP_TAC NS_T46P410C_KER_RCONT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x <= lo \/ hi <= x ==> (g:real->real) x = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN MATCH_MP_TAC NS_T46P410C_KER_ZERO THEN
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
  MP_TAC(ISPECL [`Y0:real`; `Y1:real`; `c:real`; `p:real`; `k:num`; `m:num`] NS_T46P410C_KER_BOUND) THEN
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

(* Copied from ns_t46_asm.ml (NS_BP_RB_KER), renamed. *)
let NS_T46P410C_RB_KER = prove
 (`!Y0 Y1 k x. ns_bp_rb Y0 Y1 k x = ns_bp_ker Y0 Y1 (&1) (&0) k 1 x`,
  REWRITE_TAC[ns_bp_ker; RPOW_0; REAL_POW_1; REAL_MUL_LID]);;

(* Copied from ns_t46_asm.ml (NS_BP_RB_FACTS), renamed. *)
let NS_T46P410C_RB_FACTS = prove
 (`!Y0 Y1 k. &0 < Y0 /\ Y0 < Y1 /\ 1 <= k /\ k <= 5
     ==> (ns_bp_rb Y0 Y1 k) real_continuous_on real_interval[ns_bp_rlo Y0 Y1 k,ns_bp_rhi Y0 Y1 k] /\
         (!x. x IN real_interval[ns_bp_rlo Y0 Y1 k,ns_bp_rhi Y0 Y1 k] ==> &0 <= ns_bp_rb Y0 Y1 k x) /\
         (?x. x IN real_interval[ns_bp_rlo Y0 Y1 k,ns_bp_rhi Y0 Y1 k] /\ ~(ns_bp_rb Y0 Y1 k x = &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_T46P410C_RLAYOUT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `ns_bp_rb Y0 Y1 k = ns_bp_ker Y0 Y1 (&1) (&0) k 1` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; NS_T46P410C_RB_KER]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410C_KER_RCONT THEN REWRITE_TAC[LE_REFL] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_bp_rb; NS_T46P410C_BUMP_PROPS];
    EXISTS_TAC `(ns_bp_rlo Y0 Y1 k + ns_bp_rhi Y0 Y1 k) / &2` THEN
    REWRITE_TAC[IN_REAL_INTERVAL; ns_bp_rb] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MP_TAC(SPECL [`ns_bp_rlo Y0 Y1 k`; `ns_bp_rhi Y0 Y1 k`;
                  `(ns_bp_rlo Y0 Y1 k + ns_bp_rhi Y0 Y1 k) / &2`] NS_T46P410C_BUMP_PROPS) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN ASM_REAL_ARITH_TAC]);;

(* Copied from ns_t46_asm.ml (NS_BP_RMU_DET), renamed. *)
let NS_T46P410C_RMU_DET = prove
 (`!Y0 Y1 lam. &0 < Y0 /\ Y0 < Y1 /\ ~(lam = &0) /\ ~(lam = --(&1)) /\ ~(lam = --(&2))
   ==> ~(real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
           (\x. x rpow &0 * ns_bp_rb Y0 Y1 1 x) *
         real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
           (\x. x rpow (--lam) * ns_bp_rb Y0 Y1 2 x) -
         real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
           (\x. x rpow &0 * ns_bp_rb Y0 Y1 2 x) *
         real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
           (\x. x rpow (--lam) * ns_bp_rb Y0 Y1 1 x) = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `1`] NS_T46P410C_RLAYOUT) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `2`] NS_T46P410C_RLAYOUT) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `1`] NS_T46P410C_RB_FACTS) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `2`] NS_T46P410C_RB_FACTS) THEN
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

(* Copied from ns_t46_asm.ml (NS_BP_RME_INV), renamed. *)
let NS_T46P410C_RME_INV = prove
 (`!Y0 Y1 lam. &0 < Y0 /\ Y0 < Y1 /\ ~(lam = &0) /\ ~(lam = --(&1)) /\ ~(lam = --(&2)) ==> invertible(ns_bp_rME Y0 Y1 lam)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INVERTIBLE_DET_NZ; ns_bp_rME] THEN
  MAP_EVERY (fun k -> MP_TAC(SPECL [`Y0:real`; `Y1:real`; k] NS_T46P410C_RLAYOUT) THEN
                      MP_TAC(SPECL [`Y0:real`; `Y1:real`; k] NS_T46P410C_RB_FACTS))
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

(* Copied from ns_t46_asm.ml (NS_BP_RB_ZERO), renamed. *)
let NS_T46P410C_RB_ZERO = prove
 (`!Y0 Y1 k x. ~(ns_bp_rlo Y0 Y1 k < x /\ x < ns_bp_rhi Y0 Y1 k) ==> ns_bp_rb Y0 Y1 k x = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_rb] THEN
  MP_TAC(SPECL [`ns_bp_rlo Y0 Y1 k`; `ns_bp_rhi Y0 Y1 k`; `x:real`] NS_T46P410C_BUMP_PROPS) THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN ASM_REAL_ARITH_TAC);;

(* Copied from ns_t46_asm.ml (NS_BP_RB_CASES), renamed. *)
let NS_T46P410C_RB_CASES = prove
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
  MAP_EVERY (fun k -> MP_TAC(SPECL [`Y0:real`; `Y1:real`; k] NS_T46P410C_RLAYOUT))
            [`1`; `2`; `3`; `4`; `5`] THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. ~(ns_bp_rlo Y0 Y1 k < x /\ x < ns_bp_rhi Y0 Y1 k) ==> ns_bp_rb Y0 Y1 k x = &0`
  ASSUME_TAC THENL [REWRITE_TAC[NS_T46P410C_RB_ZERO]; ALL_TAC] THEN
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

(* Copied from ns_t46_asm.ml (NS_BP_KER_INTEGRABLE), renamed. *)
let NS_T46P410C_KER_INTEGRABLE = prove
 (`!Y0 Y1 c p k m a b. &0 < Y0 /\ Y0 < Y1 /\ 1 <= k /\ k <= 5 /\ 1 <= m
     ==> (ns_bp_ker Y0 Y1 c p k m) real_integrable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_T46P410C_RLAYOUT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `c:real`; `p:real`; `k:num`; `m:num`] NS_T46P410C_KER_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

(* Copied from ns_t46_asm.ml (NS_BP_RPOW_NEGR_ANTI), renamed. *)
let NS_T46P410C_RPOW_NEGR_ANTI = prove
 (`!x y a. &0 < x /\ x <= y /\ &0 <= a ==> y rpow (--a) <= x rpow (--a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_LE2 THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* Copied from ns_t46_asm.ml (NS_BP_MOM_SHIFT), renamed. *)
let NS_T46P410C_MOM_SHIFT = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_KER_FULL), renamed. *)
let NS_T46P410C_KER_FULL = prove
 (`!Y0 Y1 c p k m X. &0 < Y0 /\ Y0 < Y1 /\ 1 <= k /\ k <= 5 /\ 1 <= m /\ Y1 <= X
     ==> real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 c p k m) =
         real_integral (real_interval[ns_bp_rlo Y0 Y1 k,ns_bp_rhi Y0 Y1 k]) (ns_bp_ker Y0 Y1 c p k m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_T46P410C_RLAYOUT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `c:real`; `p:real`; `k:num`; `m:num`] NS_T46P410C_KER_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REAL_ARITH_TAC);;

(* Copied from ns_t46_asm.ml (NS_BP_PD1_REAL), renamed. *)
let NS_T46P410C_PD1_REAL = prove
 (`!g g' t. (g has_real_derivative g') (atreal t)
            ==> partial_derivative 1 (\x:real^1. lift(g(drop x))) (lift t) = lift g'`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[HAS_REAL_FRECHET_DERIVATIVE_AT]) THEN
  REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP; DROP_BASIS] THEN
  REAL_ARITH_TAC);;

(* Copied from ns_t46_asm.ml (NS_BP_SMOOTH1_DERIV), renamed. *)
let NS_T46P410C_SMOOTH1_DERIV = prove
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
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP NS_T46P410C_PD1_REAL) THEN ASM_REWRITE_TAC[LIFT_DROP];
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[OPEN_UNIV]]);;

(* Copied from ns_t46_asm.ml (NS_BP_KER_DERIV), renamed. *)
let NS_T46P410C_KER_DERIV = prove
 (`!Y0 Y1 c p k m. &0 < ns_bp_rlo Y0 Y1 k /\ ns_bp_rlo Y0 Y1 k < ns_bp_rhi Y0 Y1 k /\ 1 <= m
     ==> ?d K. &0 < K /\
               (!x. (ns_bp_ker Y0 Y1 c p k m has_real_derivative d x) (atreal x)) /\
               (!x. abs(d x) <= K)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `c:real`; `p:real`; `k:num`; `m:num`] NS_T46P410C_KER_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP NS_T46P410C_SMOOTH1_DERIV) THEN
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
    BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_T46P410C_KER_ZERO THEN ASM_REWRITE_TAC[] THEN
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

(* Copied from ns_t46_asm.ml (NS_BP_PETA_LINE), renamed. *)
let NS_T46P410C_PETA_LINE = prove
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
let NS_T46P410C_DETA_DIFF = prove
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
let NS_T46P410C_REAL_DIFF_CONV_WITH ths tm =
  let old = !real_differentiation_theorems in
  real_differentiation_theorems := ths @ old;
  try let r = REAL_DIFF_CONV tm in
      (real_differentiation_theorems := old; r)
  with e -> (real_differentiation_theorems := old; raise e);;

(* Copied from ns_t46_asm.ml (NS_BP_RDERIV), renamed. *)
let NS_T46P410C_RDERIV ths fn pt =
  let tm = mk_comb(mk_comb(mk_comb(`(has_real_derivative)`, fn), `d__:real`), mk_comb(`atreal`, pt)) in
  NS_T46P410C_REAL_DIFF_CONV_WITH ths tm;;

(* Copied from ns_t46_asm.ml (NS_BP_RPOW_BETWEEN), renamed. *)
let NS_T46P410C_RPOW_BETWEEN = prove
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
    MP_TAC(SPECL [`Y0:real`; `x:real`; `--p`] NS_T46P410C_RPOW_NEGR_ANTI) THEN
    ASM_REWRITE_TAC[REAL_NEG_NEG]]);;

(* Copied from ns_t46_asm.ml (NS_BP_KER_ABS), renamed. *)
let NS_T46P410C_KER_ABS = prove
 (`!Y0 Y1 c p k m x. &0 < Y0 /\ Y0 < Y1 /\ 1 <= k /\ k <= 5 /\ 1 <= m
     ==> abs(ns_bp_ker Y0 Y1 c p k m x) <= abs c * (Y0 rpow p + Y1 rpow p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_T46P410C_RLAYOUT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= abs c * (Y0 rpow p + Y1 rpow p)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_bp_rlo Y0 Y1 k < x /\ x < ns_bp_rhi Y0 Y1 k` THENL
   [REWRITE_TAC[ns_bp_ker; REAL_ABS_MUL; REAL_ABS_POW] THEN
    MP_TAC(SPECL [`ns_bp_rlo Y0 Y1 k`; `ns_bp_rhi Y0 Y1 k`; `x:real`] NS_T46P410C_BUMP_PROPS) THEN
    REWRITE_TAC[GSYM ns_bp_rb] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ABS_RPOW; REAL_LT_IMP_LE] THEN
      SUBGOAL_THEN `abs x = x` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46P410C_RPOW_BETWEEN THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC];
    MP_TAC(SPECL [`Y0:real`; `Y1:real`; `c:real`; `p:real`; `k:num`; `m:num`; `x:real`]
                 NS_T46P410C_KER_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[REAL_ABS_0]]);;

(* Copied from ns_t46_asm.ml (NS_BP_KER_INT_ABS), renamed. *)
let NS_T46P410C_KER_INT_ABS = prove
 (`!Y0 Y1 c p k m X. &0 < Y0 /\ Y0 < Y1 /\ 1 <= k /\ k <= 5 /\ 1 <= m /\ &0 <= X
     ==> abs(real_integral (real_interval[&0,X]) (ns_bp_ker Y0 Y1 c p k m)) <=
         abs c * (Y0 rpow p + Y1 rpow p) * Y1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_T46P410C_RLAYOUT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `B = abs c * (Y0 rpow p + Y1 rpow p)` THEN
  SUBGOAL_THEN `!x. abs(ns_bp_ker Y0 Y1 c p k m x) <= B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN GEN_TAC THEN MATCH_MP_TAC NS_T46P410C_KER_ABS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!a b. (ns_bp_ker Y0 Y1 c p k m) real_integrable_on real_interval[a,b]`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NS_T46P410C_KER_INTEGRABLE]; ALL_TAC] THEN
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
        REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_KER_ZERO THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_INTEGRAL_0]];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_RID] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B * (ns_bp_rhi Y0 Y1 k - &0)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN EXISTS_TAC `ns_bp_ker Y0 Y1 c p k m` THEN
      ASM_SIMP_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]]);;

(* Copied from ns_t46_asm.ml (NS_BP_R1_DERIV), renamed. *)
let NS_T46P410C_R1_DERIV = prove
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
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46P410C_PD1_REAL) THEN
  BETA_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
  MP_TAC(ISPECL [`1`; `j:num`; `c:real^1->real^N`; `lift t`] PARTIAL_DERIVATIVE_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_EQ] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* Copied from ns_t46_asm.ml (NS_BP_R1_VEC3), renamed. *)
let NS_T46P410C_R1_VEC3 = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_R1_VEC3_SMOOTH), renamed. *)
let NS_T46P410C_R1_VEC3_SMOOTH = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_PX_LINE), renamed. *)
let NS_T46P410C_PX_LINE = prove
 (`!V (G:real^2->real^1) X eta h h' r.
     open V /\ smooth_map_on V G /\ vector[X;eta] IN V /\ &0 < r /\
     (!t. abs(t - X) < r ==> ns_pv G t eta = h t) /\ (h has_real_derivative h') (atreal X)
     ==> ns_pX G X eta = h'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\t. ns_pv (G:real^2->real^1) t eta`; `X:real`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`h:real->real`; `r:real`] THEN ASM_SIMP_TAC[]]);;

(* Copied from ns_t46_asm.ml (NS_BP_SLICE_SMOOTH), renamed. *)
let NS_T46P410C_SLICE_SMOOTH = prove
 (`!Y. smooth_map_on (:real^1) (\t:real^1. vector[Y; drop t]:real^2)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`(:real^1)`; `\t:real^1. vector[Y; drop t]:real^2`] SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `k = 1 \/ k = 2` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[VECTOR_2; LIFT_DROP; SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_ID; ETA_AX]);;

(* Copied from ns_t46_asm.ml (NS_BP_SLICE_MMAP), renamed. *)
let NS_T46P410C_SLICE_MMAP = prove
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
    MP_TAC(SPEC `Y:real` NS_T46P410C_SLICE_SMOOTH) THEN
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
    REWRITE_TAC[SUBSET_UNIV; NS_T46P410C_SLICE_SMOOTH];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `ns_bp_mmap m`; `Y:real`; `e:real`] NSMF_PV_DERIV_ETA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_pv; ns_peta; ns_bp_deta; ns_bp_mmap; VECTOR_2; LIFT_DROP] THEN
    REWRITE_TAC[ETA_AX]]);;


(* Fragment f3: the repair solver copied from fragment f4r of ns_t46_asm.ml, *)
(* with the hypothesis 0 < lam weakened to lam <> 0, -1, -2.               *)

(* Copied from ns_t46_asm.ml (NS_BP_KER_INT_C), renamed. *)
let NS_T46P410C_KER_INT_C = prove
 (`!Y0 Y1 c p k a b. &0 < Y0 /\ Y0 < Y1 /\ 1 <= k /\ k <= 5
     ==> real_integral (real_interval[a,b]) (ns_bp_ker Y0 Y1 c p k 1) =
         c * real_integral (real_interval[a,b]) (\x. x rpow p * ns_bp_rb Y0 Y1 k x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_bp_ker Y0 Y1 c p k 1 = (\x. c * (\x. x rpow p * ns_bp_rb Y0 Y1 k x) x)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_bp_ker; REAL_POW_1]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
  SUBGOAL_THEN `(\x. x rpow p * ns_bp_rb Y0 Y1 k x) = ns_bp_ker Y0 Y1 (&1) p k 1` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_bp_ker; REAL_POW_1; REAL_MUL_LID]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410C_KER_INTEGRABLE THEN ASM_REWRITE_TAC[LE_REFL]);;

(* Copied from ns_t46_asm.ml (NS_BP_RU_DET), renamed. *)
let NS_T46P410C_RU_DET = prove
 (`!Y0 Y1 lam cp. &0 < Y0 /\ Y0 < Y1 /\ ~(lam = &0) /\ ~(lam = --(&1)) /\ ~(lam = --(&2)) /\ &0 < cp
   ==> ~(real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
           (ns_bp_ker Y0 Y1 (&1) (&0) 1 1) *
         real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
           (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 2 1) -
         real_integral (real_interval[ns_bp_rlo Y0 Y1 2,ns_bp_rhi Y0 Y1 2])
           (ns_bp_ker Y0 Y1 (&1) (&0) 2 1) *
         real_integral (real_interval[ns_bp_rlo Y0 Y1 1,ns_bp_rhi Y0 Y1 1])
           (ns_bp_ker Y0 Y1 (sqrt(&2) * cp) (--lam) 1 1) = &0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `lam:real`] NS_T46P410C_RMU_DET) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NS_T46P410C_KER_INT_C; ARITH; REAL_MUL_LID] THEN
  REWRITE_TAC[REAL_ARITH `a * (s * d) - c * (s * b) = s * (a * d - c * b)`; REAL_ENTIRE;
              DE_MORGAN_THM] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  ASM_SIMP_TAC[SQRT_POS_LT; REAL_ARITH `&0 < &2`]);;

(* Copied from ns_t46_asm.ml (NS_BP_RME_MUL), renamed. *)
let NS_T46P410C_RME_MUL = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_RQE_FORM), renamed. *)
let NS_T46P410C_RQE_FORM = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_RE_EQNS), renamed. *)
let NS_T46P410C_RE_EQNS = prove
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
  REWRITE_TAC[VECTOR_ADD_COMPONENT; NS_T46P410C_RME_MUL; NS_T46P410C_RQE_FORM; VECTOR_3] THEN
  ASM_SIMP_TAC[NS_T46P410C_KER_INT_C; ARITH] THEN
  SUBGOAL_THEN `~(sqrt(&2) = &0) /\ ~(cp = &0) /\ ~(&1 + e pow 2 = &0)` MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

(* Copied from ns_t46_asm.ml (NS_BP_SCALE_LE), renamed. *)
let NS_T46P410C_SCALE_LE = prove
 (`!a b E. &0 <= a /\ &0 <= E /\ b <= &12 ==> a * (b * E) <= &12 * a * E`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&12 * a * E = a * (&12 * E)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[]);;

(* Copied from ns_t46_asm.ml (NS_BP_EBOUNDS), renamed. *)
let NS_T46P410C_EBOUNDS = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_W1_BOUND), renamed. *)
let NS_T46P410C_W1_BOUND = prove
 (`!k (f:real->real) f' e E.
     ((\x. f x) has_real_derivative f') (atreal e) /\ abs e <= &1 /\ abs(f e) <= E /\ abs f' <= E
     ==> ((\x. k * ((&1 + x pow 2) * f x)) has_real_derivative
          k * (&2 * e * f e + (&1 + e pow 2) * f')) (atreal e) /\
         abs(k * ((&1 + e pow 2) * f e)) <= &12 * abs k * E /\
         abs(k * (&2 * e * f e + (&1 + e pow 2) * f')) <= &12 * abs k * E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46P410C_EBOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
   [MP_TAC(SPEC `f':real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(NS_T46P410C_RDERIV [ASSUME `((\x. (f:real->real) x) has_real_derivative f') (atreal e)`]
             `\x. k * ((&1 + x pow 2) * (f:real->real) x)` `e:real`) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH; REAL_POW_1] THEN CONV_TAC REAL_RING;
    REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs k * (&2 * E)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC NS_T46P410C_SCALE_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs k * (&4 * E)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC(REAL_ARITH `abs a <= &2 * E /\ abs b <= &2 * E ==> abs(a + b) <= &4 * E`) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_ASSOC] THEN ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
      MATCH_MP_TAC NS_T46P410C_SCALE_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC]]);;

(* Copied from ns_t46_asm.ml (NS_BP_W2_BOUND), renamed. *)
let NS_T46P410C_W2_BOUND = prove
 (`!k (f:real->real) f' e E.
     ((\x. f x) has_real_derivative f') (atreal e) /\ abs e <= &1 /\ abs(f e) <= E /\ abs f' <= E
     ==> ((\x. k * ((&1 + x pow 2) pow 2 * f x)) has_real_derivative
          k * (&4 * e * (&1 + e pow 2) * f e + (&1 + e pow 2) pow 2 * f')) (atreal e) /\
         abs(k * ((&1 + e pow 2) pow 2 * f e)) <= &12 * abs k * E /\
         abs(k * (&4 * e * (&1 + e pow 2) * f e + (&1 + e pow 2) pow 2 * f')) <=
           &12 * abs k * E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46P410C_EBOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
   [MP_TAC(SPEC `f':real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(NS_T46P410C_RDERIV [ASSUME `((\x. (f:real->real) x) has_real_derivative f') (atreal e)`]
             `\x. k * ((&1 + x pow 2) pow 2 * (f:real->real) x)` `e:real`) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH; REAL_POW_1] THEN CONV_TAC REAL_RING;
    REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs k * (&4 * E)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS; GSYM REAL_ABS_POW];
      MATCH_MP_TAC NS_T46P410C_SCALE_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs k * (&12 * E)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC(REAL_ARITH `abs a <= &8 * E /\ abs b <= &4 * E ==> abs(a + b) <= &12 * E`) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_ASSOC] THEN ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS; GSYM REAL_MUL_ASSOC];
        ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
      MATCH_MP_TAC NS_T46P410C_SCALE_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC]]);;

(* Copied from ns_t46_asm.ml (NS_BP_LIN_BOUND), renamed. *)
let NS_T46P410C_LIN_BOUND = prove
 (`!k1 k2 (f:real->real) (g:real->real) f' g' e E.
     ((\x. f x) has_real_derivative f') (atreal e) /\
     ((\x. g x) has_real_derivative g') (atreal e) /\
     abs e <= &1 /\ abs(f e) <= E /\ abs(g e) <= E /\ abs f' <= E /\ abs g' <= E
     ==> ((\x. k1 * f x + k2 * ((&1 + x pow 2) * g x)) has_real_derivative
          k1 * f' + k2 * (&2 * e * g e + (&1 + e pow 2) * g')) (atreal e) /\
         abs(k1 * f e + k2 * ((&1 + e pow 2) * g e)) <= (abs k1 + &12 * abs k2) * E /\
         abs(k1 * f' + k2 * (&2 * e * g e + (&1 + e pow 2) * g')) <= (abs k1 + &12 * abs k2) * E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k2:real`; `g:real->real`; `g':real`; `e:real`; `E:real`] NS_T46P410C_W1_BOUND) THEN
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

(* Copied from ns_t46_asm.ml (NS_BP_ABS_MUL_SMALL), renamed. *)
let NS_T46P410C_ABS_MUL_SMALL = prove
 (`!u v A. A <= &1 /\ abs u <= A /\ abs v <= A ==> abs(u * v) <= A`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= A` ASSUME_TAC THENL
   [MP_TAC(SPEC `u:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A * A` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[]]);;

(* Copied from ns_t46_asm.ml (NS_BP_ABS_MUL_CONST), renamed. *)
let NS_T46P410C_ABS_MUL_CONST = prove
 (`!u s A. abs u <= A ==> abs(u * s) <= abs s * A`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[REAL_ABS_POS]);;

(* Copied from ns_t46_asm.ml (NS_BP_QD_BOUND), renamed. *)
let NS_T46P410C_QD_BOUND = prove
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
   [REWRITE_TAC[REAL_POW_2] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46P410C_ABS_MUL_CONST THEN
    MATCH_MP_TAC NS_T46P410C_ABS_MUL_SMALL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs s1 * A /\ &0 <= abs s2 * A` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(NS_T46P410C_RDERIV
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

(* Copied from ns_t46_asm.ml (NS_BP_CA_LE), renamed. *)
let NS_T46P410C_CA_LE = prove
 (`!a b c d eps. &0 <= eps
     ==> (abs a + &12 * abs b) * eps <= (abs a + &12 * abs b + abs c + &12 * abs d) * eps /\
         (abs c + &12 * abs d) * eps <= (abs a + &12 * abs b + abs c + &12 * abs d) * eps`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* Copied from ns_t46_asm.ml (NS_BP_K12_LE), renamed. *)
let NS_T46P410C_K12_LE = prove
 (`!a E C. abs a <= &1 /\ &12 <= C /\ &0 <= E ==> &12 * abs a * E <= C * E`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&12 * E` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `&12 * a * E = &12 * (a * E)`] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]);;

(* Copied from ns_t46_asm.ml (NS_BP_INV_SQRT2_LE1), renamed. *)
let NS_T46P410C_INV_SQRT2_LE1 = prove
 (`abs(inv(sqrt(&2))) <= &1`,
  REWRITE_TAC[REAL_ABS_INV] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
  SUBGOAL_THEN `&1 <= sqrt(&2)` MP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* Copied from ns_t46_asm.ml (NS_BP_REPLICATE_1), renamed. *)
let NS_T46P410C_REPLICATE_1 = prove
 (`!x:A. REPLICATE 1 x = [x]`,
  REWRITE_TAC[num_CONV `1`; REPLICATE]);;

(* Copied from ns_t46_asm.ml (NS_BP_SL_TAC3), renamed. *)
let NS_T46P410C_SL_TAC3 =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_T46P410_SL_ADD ORELSE MATCH_MP_TAC NS_T46P410_SL_SUB ORELSE
          MATCH_MP_TAC NS_T46P410_SL_MUL ORELSE MATCH_MP_TAC NS_T46P410_SL_NEG ORELSE
          MATCH_MP_TAC NS_T46P410_SL_POW ORELSE MATCH_MP_TAC NS_T46P410_SL_DIV) THEN REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[NS_T46P410_SL_CONST];;

(* Copied from ns_t46_asm.ml (NS_BP_U_ALG), renamed. *)
let NS_T46P410C_U_ALG = prove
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

(* Copied from ns_t46_asm.ml (NS_BP_CE_LE), renamed. *)
let NS_T46P410C_CE_LE = prove
 (`!CA C47 CR eps. &0 <= CA /\ &0 <= C47 /\ &0 <= CR /\ &0 <= eps
     ==> CA * eps <= (CA + C47 * CR) * eps /\ C47 * (CR * eps) <= (CA + C47 * CR) * eps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= CA * eps /\ &0 <= C47 * CR * eps` MP_TAC THENL
   [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
    REAL_ARITH_TAC]);;

(* Copied from ns_t46_asm.ml (NS_BP_REP_SOLVE), renamed. *)
let NS_T46P410C_REP_SOLVE = prove
 (`!Y0 Y1 lam cp. &0 < Y0 /\ Y0 < Y1 /\ ~(lam = &0) /\ ~(lam = --(&1)) /\ ~(lam = --(&2)) /\ &0 < cp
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
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `lam:real`; `cp:real`] NS_T46P410C_RU_DET) THEN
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
      GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410C_RME_INV THEN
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
      MATCH_MP_TAC NS_T46P410C_K12_LE THEN ASM_REWRITE_TAC[NS_T46P410C_INV_SQRT2_LE1];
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
                  `(dM':real->real) e`; `(dJ':real->real) e`; `e:real`; `eps:real`] NS_T46P410C_LIN_BOUND) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`--m21 / Dl`; `m11 / Dl`; `dM:real->real`; `dJ:real->real`;
                  `(dM':real->real) e`; `(dJ':real->real) e`; `e:real`; `eps:real`] NS_T46P410C_LIN_BOUND) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`m22 / Dl`; `--m12 / Dl`; `--m21 / Dl`; `m11 / Dl`; `eps:real`] NS_T46P410C_CA_LE) THEN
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
                 NS_T46P410C_W1_BOUND) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`inv cp`; `dC:real->real`; `(dC':real->real) e`; `e:real`; `(&2 * (abs s1 + abs s2) * (CA * eps) + eps)`]
                 NS_T46P410C_W2_BOUND) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`(\x. (m22 / Dl * (dM:real->real) x + --m12 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)))`; `(\x. (--m21 / Dl * (dM:real->real) x + m11 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)))`; `dS:real->real`; `(m22 / Dl * (dM':real->real) e + --m12 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e))`; `(--m21 / Dl * (dM':real->real) e + m11 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e))`; `(dS':real->real) e`;
                  `s1:real`; `s2:real`; `e:real`; `CA * eps`; `eps:real`] NS_T46P410C_QD_BOUND) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`inv cp`; `(\x. (((m22 / Dl * (dM:real->real) x + --m12 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) x + m11 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s2) - (dS:real->real) x))`; `((&2 * (m22 / Dl * (dM:real->real) e + --m12 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) * (m22 / Dl * (dM':real->real) e + --m12 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e)) * s1 + &2 * (--m21 / Dl * (dM:real->real) e + m11 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) * (--m21 / Dl * (dM':real->real) e + m11 / Dl * (&2 * e * (dJ:real->real) e + (&1 + e pow 2) * (dJ':real->real) e)) * s2) - (dS':real->real) e)`; `e:real`; `(&2 * (abs s1 + abs s2) * (CA * eps) + eps)`] NS_T46P410C_W2_BOUND) THEN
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
      MATCH_MP_TAC NS_T46P410C_R1_VEC3 THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `CR:real`)) (concl th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(\t:real^1. vector[(\x. (inv(sqrt(&2)) * ((&1 + x pow 2) * (dI:real->real) x))) (drop t); (\x. (inv cp * ((&1 + x pow 2) pow 2 * (((m22 / Dl * (dM:real->real) x + --m12 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) x + m11 / Dl * ((&1 + x pow 2) * (dJ:real->real) x)) pow 2 * s2) - (dS:real->real) x)))) (drop t); (\x. (inv cp * ((&1 + x pow 2) pow 2 * (dC:real->real) x))) (drop t)]:real^3)`; `CR * eps`] o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `del47:real`)) (concl th))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46P410C_R1_VEC3_SMOOTH THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN NS_T46P410C_SL_TAC3;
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
      ASM_REWRITE_TAC[REPLICATE; NS_T46P410C_REPLICATE_1; iterated_partial; VECTOR_3];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real^1->real^3` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `Oc:real^1->bool` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`CA:real`; `C47:real`; `CR:real`; `eps:real`] NS_T46P410C_CE_LE) THEN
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
    REWRITE_TAC[INTER_SUBSET] THEN NS_T46P410C_SL_TAC3;
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `O:real^1->bool` THEN
    REWRITE_TAC[INTER_SUBSET] THEN NS_T46P410C_SL_TAC3;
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
  REWRITE_TAC[ARITH; REPLICATE; NS_T46P410C_REPLICATE_1; iterated_partial] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(c:real^1->real^3) differentiable (at (lift e))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `Oc:real^1->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun j -> MP_TAC(ISPECL [`c:real^1->real^3`; `e:real`; j] NS_T46P410C_R1_DERIV))
    [`1`; `2`; `3`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`m11:real`; `m12:real`; `m21:real`; `m22:real`; `Dl:real`;
                `(dM:real->real) e`; `(dJ:real->real) e`; `e:real`] NS_T46P410C_U_ALG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `lam:real`; `cp:real`; `(c:real^1->real^3)(lift e)`;
                `e:real`; `(dI:real->real) e`; `((m22 / Dl * (dM:real->real) e + --m12 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s1 + (--m21 / Dl * (dM:real->real) e + m11 / Dl * ((&1 + e pow 2) * (dJ:real->real) e)) pow 2 * s2)`; `(dS:real->real) e`; `(dC:real->real) e`]
               NS_T46P410C_RE_EQNS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `CA * eps` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C47 * (CR * eps)` THEN ASM_REWRITE_TAC[] THEN
         NO_TAC]);;

(* Copied from ns_t46_asm.ml (NS_BP_REP_KCONSTS), renamed. *)
let NS_T46P410C_REP_KCONSTS = prove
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
   [REPEAT STRIP_TAC THEN MP_TAC(SPECL [`Y0:real`; `Y1:real`; `k:num`] NS_T46P410C_RLAYOUT) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. ns_bp_rb Y0 Y1 k = ns_bp_ker Y0 Y1 (&1) (&0) k 1` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; NS_T46P410C_RB_KER]; ALL_TAC] THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `&1`; `&0`; `1`; `1`] NS_T46P410C_KER_DERIV) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `&1`; `&0`; `2`; `1`] NS_T46P410C_KER_DERIV) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `inv(sqrt(&2))`; `--(&1 / &2)`; `3`; `1`] NS_T46P410C_KER_DERIV) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `inv(sqrt(&2))`; `--(&1 / &2)`; `4`; `1`] NS_T46P410C_KER_DERIV) THEN
  MP_TAC(SPECL [`Y0:real`; `Y1:real`; `inv(sqrt(&2))`; `--(&1 / &2)`; `5`; `1`] NS_T46P410C_KER_DERIV) THEN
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
                 NS_T46P410C_KER_ABS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;


(* ========================================================================= *)
(* Fragment f4: the continuation of the exit profile beyond Xi = 110.        *)
(* Normalized radius x = X / XR.  Layout (for C large):                      *)
(*   (110, 110 e^T]       the transition (B.34) of log E, U = U(110, eta);   *)
(*   [110 e^T, oo)        E is the reference E = Pstar f (X / XR)^(1/10);    *)
(*   x in [1/2000, 1/1000] the restoration of U to 4 eta (smooth step rho); *)
(*   x in (1/500, 1/400)  five moment bumps (U: 1, 2; E: 3, 4, 5).          *)
(* ========================================================================= *)

let p410c_Y0 = new_definition `p410c_Y0 = &1 / &500`;;

let p410c_Y1 = new_definition `p410c_Y1 = &1 / &400`;;

(* l(e) = log(C E(110, e)) and log f(e) = -log(1 + e^2).                     *)
let p410c_ell = new_definition
 `p410c_ell C (Fp:real^2->real^1) e = log(C * ns_profE Fp (&110) e)`;;

let p410c_lf = new_definition
 `p410c_lf e = --log(&1 + e pow 2)`;;

(* The exponent of the transition (B.34): log F = Lam - log(C sqrt(220)).    *)
let p410c_Lam = new_definition
 `p410c_Lam C Ts (Fp:real^2->real^1) X e =
    (&1 - smooth_step(log(X / &110) / Ts)) * p410c_ell C Fp e +
    smooth_step(log(X / &110) / Ts) * p410c_lf e - &2 / &5 * log(X / &110)`;;

let p410c_Ftr = new_definition
 `p410c_Ftr C Ts (Fp:real^2->real^1) =
    \w:real^2. lift(exp(p410c_Lam C Ts Fp (w$1) (w$2)) / (C * sqrt(&2 * &110)))`;;

(* The axial profile at Xi and the restoration step rho(X / XR).             *)
let p410c_G = new_definition
 `p410c_G (U:real^2->real^1) e = drop(U(vector[&110; e]))`;;

let p410c_rho = new_definition
 `p410c_rho XR X = smooth_step(&2000 * X / XR - &1)`;;

let p410c_Ur = new_definition
 `p410c_Ur XR (U:real^2->real^1) =
    \w:real^2. lift(p410c_G U (w$2) + p410c_rho XR (w$1) * (&4 * w$2 - p410c_G U (w$2)))`;;

(* The continuation before the moment bumps.                                  *)
let p410c_F1 = new_definition
 `p410c_F1 C Ts (Fp:real^2->real^1) =
    \w:real^2. if w$1 <= &110 then Fp w else p410c_Ftr C Ts Fp w`;;

let p410c_U1 = new_definition
 `p410c_U1 XR (U:real^2->real^1) =
    \w:real^2. if w$1 <= &110 then U w else p410c_Ur XR U w`;;

(* The moment bumps: E is multiplied by 1 + phi (phi = f sum y_j psi_j / E   *)
(* on the reference), U receives a1 psi_1 + a2 psi_2, psi_k = rb_k(X / XR).  *)
let p410c_phi = new_definition
 `p410c_phi Pstar XR (y1:real->real) (y2:real->real) (y3:real->real) X e =
    y1 e * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 3 1 (X / XR) +
    y2 e * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 4 1 (X / XR) +
    y3 e * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 5 1 (X / XR)`;;

let p410c_ub = new_definition
 `p410c_ub XR (a1:real->real) (a2:real->real) X e =
    a1 e * ns_bp_rb p410c_Y0 p410c_Y1 1 (X / XR) +
    a2 e * ns_bp_rb p410c_Y0 p410c_Y1 2 (X / XR)`;;

let p410c_F2 = new_definition
 `p410c_F2 C Ts Pstar XR (Fp:real^2->real^1) y1 y2 y3 =
    \w:real^2. lift(drop(p410c_F1 C Ts Fp w) *
                    (&1 + p410c_phi Pstar XR y1 y2 y3 (w$1) (w$2)))`;;

let p410c_U2 = new_definition
 `p410c_U2 XR (U:real^2->real^1) a1 a2 =
    \w:real^2. lift(drop(p410c_U1 XR U w) + p410c_ub XR a1 a2 (w$1) (w$2))`;;

(* ------------------------------------------------------------------------- *)
(* The layout of the bumps.                                                  *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410C_Y01 = prove
 (`&0 < p410c_Y0 /\ p410c_Y0 < p410c_Y1 /\ p410c_Y0 = &1 / &500 /\ p410c_Y1 = &1 / &400`,
  REWRITE_TAC[p410c_Y0; p410c_Y1] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let NS_T46P410C_LAYOUT = prove
 (`!k. 1 <= k /\ k <= 5
       ==> p410c_Y0 < ns_bp_rlo p410c_Y0 p410c_Y1 k /\
           ns_bp_rlo p410c_Y0 p410c_Y1 k < ns_bp_rhi p410c_Y0 p410c_Y1 k /\
           ns_bp_rhi p410c_Y0 p410c_Y1 k < p410c_Y1 /\
           (k < 5 ==> ns_bp_rhi p410c_Y0 p410c_Y1 k < ns_bp_rlo p410c_Y0 p410c_Y1 (k + 1))`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_RLAYOUT THEN
  ASM_REWRITE_TAC[NS_T46P410C_Y01]);;

let NS_T46P410C_Y01_POS = prove
 (`&0 < p410c_Y0 /\ p410c_Y0 < p410c_Y1`,
  REWRITE_TAC[NS_T46P410C_Y01]);;

(* ========================================================================= *)
(* Fragment f5: the barrier identity of the cone argument.  In the moment    *)
(* form, for every eta (including eta = +-1),                                *)
(*   d/dX (X H Qs) = H Sq,   Sq = -W l - h (1 - 2 eta U) - Hc F_eta / F,     *)
(* with W = 1 - (2 D eta M + d M_eta) / X (the moment form of W), so that    *)
(* L H p1 = X H Qs changes by the integral of H Sq (Lemma B.7: the barrier   *)
(* D_X p1 = X Sq / L - l p1).                                                *)
(* ========================================================================= *)

let p410c_Sqm = new_definition
 `p410c_Sqm h (Fp:real^2->real^1) (U:real^2->real^1) X eta =
    --(ns_bp_Wm h U X eta * ns_profl Fp X eta) - h * (&1 - &2 * eta * ns_pv U X eta) -
    ns_profHc h U X eta * ns_peta Fp X eta / ns_pv Fp X eta`;;

(* X H Qs in terms of the cumulative integrals.                              *)
let NS_T46P410C_KQ_FORM = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) t eta.
     ~(t = &0) /\ ~(ns_pv Fp t eta = &0)
     ==> t * ns_profH Fp t eta * ns_bp_Qm h Fp U t eta =
         --((t - (&2 * (&1 / &2 - h) * eta * ns_momM U t eta +
                  ns_dd eta * ns_bp_deta (ns_momM U) t eta)) * (&2 * t * ns_pv Fp t eta)) +
         ((&1 - h) * ns_momI Fp t eta -
          (&1 / &2 - h) * eta * ns_bp_deta (ns_momI Fp) t eta -
          ns_dd eta * ns_bp_deta (ns_momJ Fp U) t eta +
          &2 * (h - (&1 / &2 - h)) * eta * ns_momJ Fp U t eta)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_Qm; ns_bp_Wm; ns_profH] THEN
  MAP_EVERY (fun t -> ABBREV_TAC t)
   [`mM = ns_momM (U:real^2->real^1) t eta`; `mMe = ns_bp_deta (ns_momM (U:real^2->real^1)) t eta`;
    `mI = ns_momI (Fp:real^2->real^1) t eta`; `mIe = ns_bp_deta (ns_momI (Fp:real^2->real^1)) t eta`;
    `mJ = ns_momJ (Fp:real^2->real^1) (U:real^2->real^1) t eta`;
    `mJe = ns_bp_deta (ns_momJ (Fp:real^2->real^1) (U:real^2->real^1)) t eta`;
    `pF = ns_pv (Fp:real^2->real^1) t eta`] THEN
  UNDISCH_TAC `~(pF = &0)` THEN UNDISCH_TAC `~(t = &0)` THEN CONV_TAC REAL_FIELD);;

(* The algebra of the derivative, with abstract atoms.                       *)
let NS_T46P410C_BARRIER_ALG = prove
 (`!h eta x (mU:real->real) (mUe:real->real) (mH:real->real) (mHe:real->real)
    (mJ:real->real) (mJe:real->real) (pF:real->real) gU gUe pX pE.
     ((\t. mU t) has_real_derivative gU) (atreal x) /\
     ((\t. mUe t) has_real_derivative gUe) (atreal x) /\
     ((\t. mH t) has_real_derivative (&2 * x * pF x)) (atreal x) /\
     ((\t. mHe t) has_real_derivative (&2 * x * pE)) (atreal x) /\
     ((\t. mJ t) has_real_derivative (gU * (&2 * x * pF x))) (atreal x) /\
     ((\t. mJe t) has_real_derivative (gUe * (&2 * x * pF x) + gU * &2 * x * pE)) (atreal x) /\
     ((\t. pF t) has_real_derivative pX) (atreal x) /\
     ~(x = &0) /\ ~(pF x = &0)
     ==> ((\t. --((t - (&2 * (&1 / &2 - h) * eta * mU t + ns_dd eta * mUe t)) * (&2 * t * pF t)) +
               ((&1 - h) * mH t - (&1 / &2 - h) * eta * mHe t - ns_dd eta * mJe t +
                &2 * (h - (&1 / &2 - h)) * eta * mJ t))
          has_real_derivative
          ((&2 * x * pF x) *
           (--((&1 - (&2 * (&1 / &2 - h) * eta * mU x + ns_dd eta * mUe x) / x) *
               (&1 + x * pX / pF x)) -
            h * (&1 - &2 * eta * gU) -
            ((&1 / &2 - h) * eta + ns_dd eta * gU) * pE / pF x))) (atreal x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(NS_T46P410C_RDERIV
   [ASSUME `((\t. (mU:real->real) t) has_real_derivative gU) (atreal x)`;
    ASSUME `((\t. (mUe:real->real) t) has_real_derivative gUe) (atreal x)`;
    ASSUME `((\t. (mH:real->real) t) has_real_derivative (&2 * x * (pF:real->real) x)) (atreal x)`;
    ASSUME `((\t. (mHe:real->real) t) has_real_derivative (&2 * x * pE)) (atreal x)`;
    ASSUME `((\t. (mJ:real->real) t) has_real_derivative (gU * (&2 * x * (pF:real->real) x))) (atreal x)`;
    ASSUME `((\t. (mJe:real->real) t) has_real_derivative
              (gUe * (&2 * x * (pF:real->real) x) + gU * &2 * x * pE)) (atreal x)`;
    ASSUME `((\t. (pF:real->real) t) has_real_derivative pX) (atreal x)`]
   `\t. --((t - (&2 * (&1 / &2 - h) * eta * (mU:real->real) t + ns_dd eta * (mUe:real->real) t)) *
           (&2 * t * (pF:real->real) t)) +
        ((&1 - h) * (mH:real->real) t - (&1 / &2 - h) * eta * (mHe:real->real) t -
         ns_dd eta * (mJe:real->real) t + &2 * (h - (&1 / &2 - h)) * eta * (mJ:real->real) t)`
   `x:real`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) n ==> (f has_real_derivative b) n`) THEN
  UNDISCH_TAC `~((pF:real->real) x = &0)` THEN UNDISCH_TAC `~(x = &0)` THEN
  CONV_TAC REAL_FIELD);;

(* The fundamental theorem of calculus at an interior point.                 *)
let NS_T46P410C_FTC_ATREAL = prove
 (`!(g:real->real) b x. g real_continuous_on real_interval[&0,b] /\ &0 < x /\ x < b
     ==> ((\t. real_integral (real_interval[&0,t]) g) has_real_derivative g x) (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `&0`; `b:real`] REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real`) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\t. real_integral (real_interval[&0,t]) (g:real->real)`; `(g:real->real) x`;
                 `x:real`; `real_interval(&0,b)`] HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
  REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
  EXISTS_TAC `real_interval[&0,b]` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN REAL_ARITH_TAC);;

(* A point of an open set has a point of the set to its right.              *)
let NS_T46P410C_OPEN_RIGHT = prove
 (`!V b eta. open V /\ vector[b; eta]:real^2 IN V ==> ?b'. b < b' /\ vector[b'; eta]:real^2 IN V`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `vector[b; eta]:real^2` o REWRITE_RULE[open_def]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b + d / &2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[dist; NORM_LT_SQUARE; DOT_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((b + d / &2) - b) * ((b + d / &2) - b) + (eta - eta) * (eta - eta) =
                (d / &2) * (d / &2)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_REAL_ARITH_TAC);;

(* The barrier identity: X H Qs (moment form) changes by the integral of H Sq. *)
let NS_T46P410C_BARRIER = prove
 (`!h V (Fp:real^2->real^1) (U:real^2->real^1) a b eta.
     open V /\ ns_bp_star V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     &0 < a /\ a <= b /\ vector[b; eta] IN V /\
     (!x. a <= x /\ x <= b ==> &0 < ns_pv Fp x eta)
     ==> ((\x. ns_profH Fp x eta * p410c_Sqm h Fp U x eta) has_real_integral
          (b * ns_profH Fp b eta * ns_bp_Qm h Fp U b eta -
           a * ns_profH Fp a eta * ns_bp_Qm h Fp U a eta)) (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `b:real`; `eta:real`] NS_T46P410C_OPEN_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `b':real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= b' ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_SEGMENT_IN THEN EXISTS_TAC `b':real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`]
                NS_T46P410C_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!s. (!x. x IN s ==> vector[x;eta]:real^2 IN V)
                    ==> (\x. ns_pv (U:real^2->real^1) x eta) real_continuous_on s /\
                        (\x. ns_peta (U:real^2->real^1) x eta) real_continuous_on s /\
                        (\x. ns_pv (Fp:real^2->real^1) x eta) real_continuous_on s /\
                        (\x. ns_peta (Fp:real^2->real^1) x eta) real_continuous_on s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC NSMF_PV_CONT; MATCH_MP_TAC NSMF_PETA_CONT;
      MATCH_MP_TAC NSMF_PV_CONT; MATCH_MP_TAC NSMF_PETA_CONT] THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `real_interval[&0,b']`) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(\x. ns_profH (Fp:real^2->real^1) x eta) real_continuous_on real_interval[&0,b'] /\
    (\x. &2 * x * ns_peta (Fp:real^2->real^1) x eta) real_continuous_on real_interval[&0,b'] /\
    (\x. ns_pv (U:real^2->real^1) x eta * ns_profH Fp x eta) real_continuous_on real_interval[&0,b'] /\
    (\x. ns_peta (U:real^2->real^1) x eta * ns_profH Fp x eta +
         ns_pv U x eta * &2 * x * ns_peta Fp x eta) real_continuous_on real_interval[&0,b']`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_profH] THEN REPEAT CONJ_TAC THEN NS_T46P410C_REAL_CONT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
  EXISTS_TAC
   `\t. --((t - (&2 * (&1 / &2 - h) * eta *
                 real_integral (real_interval[&0,t]) (\x. ns_pv (U:real^2->real^1) x eta) +
                 ns_dd eta * real_integral (real_interval[&0,t]) (\x. ns_peta U x eta))) *
           (&2 * t * ns_pv (Fp:real^2->real^1) t eta)) +
        ((&1 - h) * real_integral (real_interval[&0,t]) (\x. ns_profH Fp x eta) -
         (&1 / &2 - h) * eta *
           real_integral (real_interval[&0,t]) (\x. &2 * x * ns_peta Fp x eta) -
         ns_dd eta * real_integral (real_interval[&0,t])
                       (\x. ns_peta U x eta * ns_profH Fp x eta +
                            ns_pv U x eta * &2 * x * ns_peta Fp x eta) +
         &2 * (h - (&1 / &2 - h)) * eta *
           real_integral (real_interval[&0,t]) (\x. ns_pv U x eta * ns_profH Fp x eta))` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; IN_REAL_INTERVAL] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `t:real`; `eta:real`]
                  NS_T46P410C_KQ_FORM) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:real`; `eta:real`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[ns_momM; ns_momI; ns_momJ];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  SUBGOAL_THEN `&0 < x /\ x < b'` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv (Fp:real^2->real^1) x eta` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `eta:real`; `x:real`;
    `\t. real_integral (real_interval[&0,t]) (\x. ns_pv (U:real^2->real^1) x eta)`;
    `\t. real_integral (real_interval[&0,t]) (\x. ns_peta (U:real^2->real^1) x eta)`;
    `\t. real_integral (real_interval[&0,t]) (\x. ns_profH (Fp:real^2->real^1) x eta)`;
    `\t. real_integral (real_interval[&0,t]) (\x. &2 * x * ns_peta (Fp:real^2->real^1) x eta)`;
    `\t. real_integral (real_interval[&0,t])
           (\x. ns_pv (U:real^2->real^1) x eta * ns_profH (Fp:real^2->real^1) x eta)`;
    `\t. real_integral (real_interval[&0,t])
           (\x. ns_peta (U:real^2->real^1) x eta * ns_profH (Fp:real^2->real^1) x eta +
                ns_pv U x eta * &2 * x * ns_peta Fp x eta)`;
    `\t. ns_pv (Fp:real^2->real^1) t eta`;
    `ns_pv (U:real^2->real^1) x eta`; `ns_peta (U:real^2->real^1) x eta`;
    `ns_pX (Fp:real^2->real^1) x eta`; `ns_peta (Fp:real^2->real^1) x eta`]
   NS_T46P410C_BARRIER_ALG) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410C_FTC_ATREAL THEN EXISTS_TAC `b':real` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410C_FTC_ATREAL THEN EXISTS_TAC `b':real` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`\x. ns_profH (Fp:real^2->real^1) x eta`; `b':real`; `x:real`]
                    NS_T46P410C_FTC_ATREAL) THEN ASM_REWRITE_TAC[ns_profH];
      MP_TAC(ISPECL [`\x. &2 * x * ns_peta (Fp:real^2->real^1) x eta`; `b':real`; `x:real`]
                    NS_T46P410C_FTC_ATREAL) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`\x. ns_pv (U:real^2->real^1) x eta * ns_profH (Fp:real^2->real^1) x eta`;
                     `b':real`; `x:real`] NS_T46P410C_FTC_ATREAL) THEN
      ASM_REWRITE_TAC[ns_profH];
      MP_TAC(ISPECL [`\x. ns_peta (U:real^2->real^1) x eta * ns_profH (Fp:real^2->real^1) x eta +
                          ns_pv U x eta * &2 * x * ns_peta Fp x eta`;
                     `b':real`; `x:real`] NS_T46P410C_FTC_ATREAL) THEN
      ASM_REWRITE_TAC[ns_profH];
      MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) n ==> (f has_real_derivative b) n`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[p410c_Sqm; ns_bp_Wm; ns_profl; ns_profHc; ns_profH; ns_momM] THEN
  REAL_ARITH_TAC);;

(* Integrals of profile values and eta-partials along a segment in V.        *)
let NS_T46P410C_LINE_INTEGRABLE = prove
 (`!V (g:real^2->real^1) a b eta.
     open V /\ smooth_map_on V g /\ (!x. a <= x /\ x <= b ==> vector[x;eta]:real^2 IN V)
     ==> (\x. ns_pv g x eta) real_integrable_on real_interval[a,b] /\
         (\x. ns_peta g x eta) real_integrable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THENL
   [MATCH_MP_TAC NSMF_PV_CONT; MATCH_MP_TAC NSMF_PETA_CONT] THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL]);;

(* The moment form of W along a segment: X W changes by the integral of     *)
(* the local value 1 - 2 D eta U - d U_eta.                                  *)
let NS_T46P410C_WM_LOCAL = prove
 (`!h V (U:real^2->real^1) a b eta.
     open V /\ ns_bp_star V /\ smooth_map_on V U /\ &0 < a /\ a <= b /\ vector[b; eta] IN V
     ==> b * ns_bp_Wm h U b eta - a * ns_bp_Wm h U a eta =
         real_integral (real_interval[a,b])
           (\x. &1 - &2 * (&1 / &2 - h) * eta * ns_pv U x eta - ns_dd eta * ns_peta U x eta)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= b ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_SEGMENT_IN THEN EXISTS_TAC `b:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `U:real^2->real^1`]
                NS_T46P410C_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `&0`; `b:real`; `eta:real`]
                NS_T46P410C_LINE_INTEGRABLE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `a:real`; `b:real`; `eta:real`]
                NS_T46P410C_LINE_INTEGRABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `vector[a;eta]:real^2 IN V /\ &0 < b` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a:real`; `eta:real`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:real`; `eta:real`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_bp_Wm; ns_momM] THEN
  MP_TAC(ISPECL [`\x. ns_pv (U:real^2->real^1) x eta`; `&0`; `b:real`; `a:real`]
                REAL_INTEGRAL_COMBINE) THEN
  MP_TAC(ISPECL [`\x. ns_peta (U:real^2->real^1) x eta`; `&0`; `b:real`; `a:real`]
                REAL_INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[a,b])
      (\x. &1 - &2 * (&1 / &2 - h) * eta * ns_pv (U:real^2->real^1) x eta -
           ns_dd eta * ns_peta U x eta) =
    (b - a) - &2 * (&1 / &2 - h) * eta * real_integral (real_interval[a,b]) (\x. ns_pv U x eta) -
    ns_dd eta * real_integral (real_interval[a,b]) (\x. ns_peta U x eta)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`a:real`; `b:real`; `&1`] HAS_REAL_INTEGRAL_CONST) THEN
        ASM_REWRITE_TAC[REAL_MUL_LID];
        REPEAT(MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL) THEN
        ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]];
      MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a = &0) /\ ~(b = &0)` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun t -> ABBREV_TAC t)
   [`p = real_integral (real_interval[&0,a]) (\x. ns_pv (U:real^2->real^1) x eta)`;
    `q = real_integral (real_interval[a,b]) (\x. ns_pv (U:real^2->real^1) x eta)`;
    `r = real_integral (real_interval[&0,a]) (\x. ns_peta (U:real^2->real^1) x eta)`;
    `s = real_integral (real_interval[a,b]) (\x. ns_peta (U:real^2->real^1) x eta)`] THEN
  UNDISCH_TAC `~(a = &0)` THEN UNDISCH_TAC `~(b = &0)` THEN CONV_TAC REAL_FIELD);;

(* The relaxed cone from 0 < a, vs <= 2 and Pc > 2 (Lemma 4.5: U > 2).       *)
let NS_T46P410C_CONE_ALG = prove
 (`!a bs p1 p2. &0 < a /\ a + bs pow 2 / a <= &2 /\ &2 < p1 + (--bs / a) * p2
                ==> ns_relaxed_cone a bs p1 p2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_relaxed_cone] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&2` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_CONE_U_GT_2 THEN ASM_REWRITE_TAC[]);;

let NS_T46P410C_LH_POS = prove
 (`!h eta. &0 < h /\ h < &1 / &2 /\ abs eta <= &1
           ==> &0 < ns_Lh h eta /\ ns_Lh h eta <= &1 /\ &1 - &2 * h <= ns_Lh h eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_Lh] THEN
  SUBGOAL_THEN `&0 <= eta pow 2 /\ eta pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `h * eta pow 2 <= h * &1 /\ &0 <= h * eta pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL; MATCH_MP_TAC REAL_LE_MUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* H = 2 X F changes by the integral of 2 F + 2 X F_X.                       *)
let NS_T46P410C_H_FTC = prove
 (`!V (Fp:real^2->real^1) a b eta.
     open V /\ smooth_map_on V Fp /\ a <= b /\
     (!x. a <= x /\ x <= b ==> vector[x;eta]:real^2 IN V)
     ==> ((\x. &2 * ns_pv Fp x eta + &2 * x * ns_pX Fp x eta) has_real_integral
          (ns_profH Fp b eta - ns_profH Fp a eta)) (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_profH] THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL [`\x. &2 * x * ns_pv (Fp:real^2->real^1) x eta`]
                               REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS)) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  SUBGOAL_THEN `((\t. ns_pv (Fp:real^2->real^1) t eta) has_real_derivative ns_pX Fp x eta) (atreal x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(NS_T46P410C_RDERIV [ASSUME `((\t. ns_pv (Fp:real^2->real^1) t eta) has_real_derivative
                                      ns_pX Fp x eta) (atreal x)`]
           `\t. &2 * t * ns_pv (Fp:real^2->real^1) t eta` `x:real`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) n ==> (f has_real_derivative b) n`) THEN
  REAL_ARITH_TAC);;

(* The last step of the barrier: from L H p1 increasing faster than 2 L H.   *)
let NS_T46P410C_BARRIER_FINISH = prove
 (`!L P R Ha Hb. &0 < Ha /\ &0 < Hb /\ &2 * L < P /\
                 &0 <= (Hb * R - Ha * P) - &2 * L * (Hb - Ha)
                 ==> &2 * L < R`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Hb * R <= Hb * (&2 * L) /\ Ha * (&2 * L) < Ha * P` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC];
    UNDISCH_TAC `&0 <= (Hb * R - Ha * P) - &2 * L * (Hb - Ha)` THEN REAL_ARITH_TAC]);;

(* The barrier: p1 > 2 propagates while Sq >= 2 L l / X (Lemma B.7, the      *)
(* barrier D_X p1 = X Sq / L - l p1 > 0 at p1 = 2).                          *)
let NS_T46P410C_PS1_STEP = prove
 (`!h V (Fp:real^2->real^1) (U:real^2->real^1) a b eta.
     &0 < h /\ h < &1 / &2 /\ abs eta <= &1 /\
     open V /\ ns_bp_star V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     &0 < a /\ a <= b /\ vector[b; eta] IN V /\
     (!x. a <= x /\ x <= b ==> &0 < ns_pv Fp x eta) /\
     &2 < ns_bp_ps1m h Fp U a eta /\
     (!x. a <= x /\ x <= b
          ==> &2 * ns_Lh h eta * ns_profl Fp x eta / x <= p410c_Sqm h Fp U x eta)
     ==> &2 < ns_bp_ps1m h Fp U b eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410C_LH_POS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ABBREV_TAC `L = ns_Lh h eta` THEN
  SUBGOAL_THEN `!x. a <= x /\ x <= b ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_SEGMENT_IN THEN EXISTS_TAC `b:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `a:real`; `b:real`; `eta:real`] NS_T46P410C_BARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `a:real`; `b:real`; `eta:real`]
                NS_T46P410C_H_FTC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 <= (b * ns_profH Fp b eta * ns_bp_Qm h Fp U b eta -
           a * ns_profH Fp a eta * ns_bp_Qm h Fp U a eta) -
          &2 * L * (ns_profH (Fp:real^2->real^1) b eta - ns_profH Fp a eta)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`\x. ns_profH (Fp:real^2->real^1) x eta * p410c_Sqm h Fp U x eta -
                              &2 * L * (&2 * ns_pv Fp x eta + &2 * x * ns_pX Fp x eta)`;
                         `real_interval[a,b]`] HAS_REAL_INTEGRAL_POS) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < ns_pv (Fp:real^2->real^1) x eta /\ &0 < x` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `p410c_Sqm`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_profl; ns_profH] THEN
    ABBREV_TAC `q = p410c_Sqm h (Fp:real^2->real^1) U x eta` THEN
    ABBREV_TAC `f = ns_pv (Fp:real^2->real^1) x eta` THEN
    ABBREV_TAC `fx = ns_pX (Fp:real^2->real^1) x eta` THEN
    SUBGOAL_THEN `(&2 * x * f) * q - &2 * L * (&2 * f + &2 * x * fx) =
                  (&2 * x * f) * (q - &2 * L * (&1 + x * fx / f) / x)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < f` THEN UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_profH (Fp:real^2->real^1) a eta /\ &0 < ns_profH Fp b eta`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_profH] THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `&2 < ns_bp_ps1m h Fp U a eta` THEN ASM_REWRITE_TAC[ns_bp_ps1m] THEN
  ABBREV_TAC `Ha = ns_profH (Fp:real^2->real^1) a eta` THEN
  ABBREV_TAC `Hb = ns_profH (Fp:real^2->real^1) b eta` THEN
  ABBREV_TAC `Qa = ns_bp_Qm h (Fp:real^2->real^1) U a eta` THEN
  ABBREV_TAC `Qb = ns_bp_Qm h (Fp:real^2->real^1) U b eta` THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`L:real`; `a * Qa`; `b * Qb`; `Ha:real`; `Hb:real`] NS_T46P410C_BARRIER_FINISH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 <= (b * Hb * Qb - a * Ha * Qa) - &2 * L * (Hb - Ha)` THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* K = X H Qs = L H p1 in terms of ps1m.                                       *)
let NS_T46P410C_K_PS1 = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) X eta.
     ~(ns_Lh h eta = &0)
     ==> X * ns_profH Fp X eta * ns_bp_Qm h Fp U X eta =
         ns_Lh h eta * ns_profH Fp X eta * ns_bp_ps1m h Fp U X eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_ps1m] THEN
  UNDISCH_TAC `~(ns_Lh h eta = &0)` THEN CONV_TAC REAL_FIELD);;

(* The quantitative barrier: L H(b) p1(b) is at least s0 times the integral *)
(* of H over [c, b] when Sq >= 0 on [a, c] and Sq >= s0 on [c, b].          *)
let NS_T46P410C_PS1_LOWER = prove
 (`!h V (Fp:real^2->real^1) (U:real^2->real^1) a c b eta s0.
     &0 < h /\ h < &1 / &2 /\ abs eta <= &1 /\
     open V /\ ns_bp_star V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     &0 < a /\ a <= c /\ c <= b /\ vector[b; eta] IN V /\ &0 <= s0 /\
     (!x. a <= x /\ x <= b ==> &0 < ns_pv Fp x eta) /\
     &0 <= ns_bp_ps1m h Fp U a eta /\
     (!x. a <= x /\ x <= c ==> &0 <= p410c_Sqm h Fp U x eta) /\
     (!x. c <= x /\ x <= b ==> s0 <= p410c_Sqm h Fp U x eta)
     ==> s0 * real_integral (real_interval[c,b]) (\x. ns_profH Fp x eta) <=
         ns_Lh h eta * ns_profH Fp b eta * ns_bp_ps1m h Fp U b eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410C_LH_POS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x. a <= x /\ x <= b ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_SEGMENT_IN THEN EXISTS_TAC `b:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `a:real`; `b:real`; `eta:real`] NS_T46P410C_BARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `!x. a <= x /\ x <= b ==> &0 < ns_profH (Fp:real^2->real^1) x eta` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_profH] THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. ns_profH (Fp:real^2->real^1) x eta) real_integrable_on real_interval[c,b]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN REWRITE_TAC[ns_profH] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN MATCH_MP_TAC NSMF_PV_CONT THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `g = \x. ns_profH (Fp:real^2->real^1) x eta * p410c_Sqm h Fp U x eta` THEN
  SUBGOAL_THEN `g real_integrable_on real_interval[a,b]` ASSUME_TAC THENL
   [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:real->real) real_integrable_on real_interval[a,c] /\
                g real_integrable_on real_interval[c,b]` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN
    EXISTS_TAC `real_interval[a,b]` THEN ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= real_integral (real_interval[a,c]) g` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN EXPAND_TAC "g" THEN BETA_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `s0 * real_integral (real_interval[c,b]) (\x. ns_profH (Fp:real^2->real^1) x eta) <=
                real_integral (real_interval[c,b]) g` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_INTEGRAL_LMUL] THEN MATCH_MP_TAC REAL_INTEGRAL_LE THEN
    ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN EXPAND_TAC "g" THEN BETA_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real->real`; `a:real`; `b:real`; `c:real`] REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE o check (fun th ->
    can (find_term (aconv `has_real_integral`)) (concl th) &&
    can (find_term (aconv `g:real->real`)) (concl th))) THEN
  ASM_SIMP_TAC[NS_T46P410C_K_PS1; REAL_LT_IMP_NZ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= ns_Lh h eta * ns_profH (Fp:real^2->real^1) a eta * ns_bp_ps1m h Fp U a eta`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f6: derivatives of the smooth one-variable atoms (smooth_step,  *)
(* the bumps and the bump kernels) as one operator p410c_rd, with bounds.   *)
(* ========================================================================= *)

let p410c_rd = new_definition
 `p410c_rd (f:real->real) x = drop(partial_derivative 1 (\t:real^1. lift(f(drop t))) (lift x))`;;

let NS_T46P410C_RD_DERIV = prove
 (`!f. smooth_map_on (:real^1) (\t. lift(f(drop t)))
       ==> !x. (f has_real_derivative p410c_rd f x) (atreal x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46P410C_SMOOTH1_DERIV) THEN
  DISCH_THEN(X_CHOOSE_THEN `f':real->real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46P410C_PD1_REAL o SPEC `x:real`) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[p410c_rd; LIFT_DROP]);;

(* A smooth function constant on (-oo, a] and on [b, oo) has a bounded       *)
(* derivative, which vanishes outside [a, b].                                *)
let NS_T46P410C_RD_BOUNDED = prove
 (`!f a b c1 c2.
     smooth_map_on (:real^1) (\t. lift(f(drop t))) /\ a <= b /\
     (!x. x <= a ==> f x = c1) /\ (!x. b <= x ==> f x = c2)
     ==> (!x. x < a \/ b < x ==> p410c_rd f x = &0) /\
         ?K. &0 < K /\ !x. abs(p410c_rd f x) <= K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_T46P410C_RD_DERIV) THEN
  SUBGOAL_THEN `!x. x < a \/ b < x ==> p410c_rd f x = &0` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`f:real->real`; `x:real`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC) THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
      MAP_EVERY EXISTS_TAC [`\t:real. c1:real`; `a - x`] THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
      MAP_EVERY EXISTS_TAC [`\t:real. c2:real`; `x - b`] THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\t. lift(p410c_rd f (drop t)))` ASSUME_TAC THENL
   [REWRITE_TAC[p410c_rd; LIFT_DROP; ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^1. lift(p410c_rd f (drop x))`; `interval[lift(a - &1), lift(b + &1)]`]
                COMPACT_CONTINUOUS_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_INTERVAL] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `K:real` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN
  ASM_CASES_TAC `a - &1 <= x /\ x <= b + &1` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `lift x`) THEN
    ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; NORM_LIFT];
    SUBGOAL_THEN `p410c_rd f x = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

(* smooth_step: derivative, bound, support.                                  *)
let NS_T46P410C_SS_SMOOTH = prove
 (`smooth_map_on (:real^1) (\t. lift(smooth_step(drop t)))`,
  MP_TAC SMOOTH_STEP_SMOOTH THEN REWRITE_TAC[o_DEF]);;

let NS_T46P410C_SS_DERIV = prove
 (`!x. (smooth_step has_real_derivative p410c_rd smooth_step x) (atreal x)`,
  MATCH_MP_TAC NS_T46P410C_RD_DERIV THEN REWRITE_TAC[NS_T46P410C_SS_SMOOTH]);;

let NS_T46P410C_SS_RD = prove
 (`(!x. x < &0 \/ &1 < x ==> p410c_rd smooth_step x = &0) /\
   ?K. &0 < K /\ !x. abs(p410c_rd smooth_step x) <= K`,
  MATCH_MP_TAC NS_T46P410C_RD_BOUNDED THEN
  MAP_EVERY EXISTS_TAC [`&0`; `&1`] THEN
  REWRITE_TAC[NS_T46P410C_SS_SMOOTH; REAL_POS; SMOOTH_STEP_0; SMOOTH_STEP_1]);;

(* The bump kernels of the layout: smooth, zero outside the bump interval,  *)
(* with a bounded derivative vanishing outside it.                          *)
let NS_T46P410C_KER_RD = prove
 (`!c p k. 1 <= k /\ k <= 5
     ==> smooth_map_on (:real^1)
           (\t. lift(ns_bp_ker p410c_Y0 p410c_Y1 c p k 1 (drop t))) /\
         (!x. (ns_bp_ker p410c_Y0 p410c_Y1 c p k 1 has_real_derivative
               p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 c p k 1) x) (atreal x)) /\
         (!x. x <= ns_bp_rlo p410c_Y0 p410c_Y1 k \/ ns_bp_rhi p410c_Y0 p410c_Y1 k <= x
              ==> ns_bp_ker p410c_Y0 p410c_Y1 c p k 1 x = &0) /\
         (!x. x < ns_bp_rlo p410c_Y0 p410c_Y1 k \/ ns_bp_rhi p410c_Y0 p410c_Y1 k < x
              ==> p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 c p k 1) x = &0) /\
         ?K. &0 < K /\
             !x. abs(ns_bp_ker p410c_Y0 p410c_Y1 c p k 1 x) <= K /\
                 abs(p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 c p k 1) x) <= K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:num` NS_T46P410C_LAYOUT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC NS_T46P410C_Y01_POS THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_bp_rlo p410c_Y0 p410c_Y1 k` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1)
                  (\t. lift(ns_bp_ker p410c_Y0 p410c_Y1 c p k 1 (drop t)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410C_KER_SMOOTH THEN ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x <= ns_bp_rlo p410c_Y0 p410c_Y1 k \/ ns_bp_rhi p410c_Y0 p410c_Y1 k <= x
                    ==> ns_bp_ker p410c_Y0 p410c_Y1 c p k 1 x = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_KER_ZERO THEN ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_bp_ker p410c_Y0 p410c_Y1 c p k 1`;
                 `ns_bp_rlo p410c_Y0 p410c_Y1 k`; `ns_bp_rhi p410c_Y0 p410c_Y1 k`;
                 `&0`; `&0`] NS_T46P410C_RD_BOUNDED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `K1:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`p410c_Y0`; `p410c_Y1`; `c:real`; `p:real`; `k:num`; `1`] NS_T46P410C_KER_BOUND) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN(X_CHOOSE_THEN `K2:real` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[NS_T46P410C_RD_DERIV] THEN
  EXISTS_TAC `max K1 K2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K2:real` THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K1:real` THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f7: smoothness of the continuation.                              *)
(* ========================================================================= *)

(* Atoms in X / XR: smooth functions of the line composed with w$1 / XR.     *)
let NS_T46P410C_XR_COMP = prove
 (`!(f:real->real) XR s.
     smooth_map_on (:real^1) (\t. lift(f(drop t))) /\ open s
     ==> smooth_map_on s (\w:real^2. lift(f(w$1 / XR)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^2. lift(f(w$1 / XR))) =
                (\t:real^1. lift(f(drop t))) o (\w:real^2. lift(w$1 * inv XR))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP; real_div]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_SIMP_TAC[NS_T46P410_SL_CONST; NS_T46P410_SL_COORD]);;

(* The eta-line through X = 110: open preimage and smooth composition.       *)
let NS_T46P410C_LINE110 = prove
 (`!V (g:real^2->real^1).
     open V /\ smooth_map_on V g
     ==> open {w:real^2 | vector[&110; w$2]:real^2 IN V} /\
         smooth_map_on {w:real^2 | vector[&110; w$2]:real^2 IN V}
                       (\w. g(vector[&110; w$2]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^2) (\w:real^2. vector[&110; w$2]:real^2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(\w:real^2. vector[&110; w$2]:real^2) =
                  (\t:real^1. vector[&110; drop t]:real^2) o (\w:real^2. lift(w$2))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_T46P410C_SLICE_SMOOTH] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `open {w:real^2 | vector[&110; w$2]:real^2 IN V}` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\w:real^2. vector[&110; w$2]:real^2`; `V:real^2->bool`]
                  CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
    MP_TAC(ISPECL [`(:real^2)`; `\w:real^2. vector[&110; w$2]:real^2`]
                  SMOOTH_MAP_ON_CONTINUOUS_ON) THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\w:real^2. (g:real^2->real^1)(vector[&110; w$2])) =
                g o (\w:real^2. vector[&110; w$2]:real^2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV]]);;

let NS_T46P410C_SL_TAC =
  REPEAT((MATCH_MP_TAC NS_T46P410_SL_ADD ORELSE MATCH_MP_TAC NS_T46P410_SL_SUB ORELSE
          MATCH_MP_TAC NS_T46P410_SL_MUL ORELSE MATCH_MP_TAC NS_T46P410_SL_NEG ORELSE
          MATCH_MP_TAC NS_T46P410_SL_EXP) THEN REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_T46P410_SL_CONST; NS_T46P410_SL_COORD];;

(* The explicit formulas of the continuation for X > 110.                    *)
let NS_T46P410C_SQRT220 = prove
 (`&0 < sqrt(&2 * &110)`,
  MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC);;

let NS_T46P410C_LAM_SMOOTH = prove
 (`!C Ts (Fp:real^2->real^1) S.
     open S /\ (!w:real^2. w IN S ==> &0 < w$1) /\ &0 < C /\
     smooth_map_on S (\w:real^2. Fp(vector[&110; w$2])) /\
     (!w:real^2. w IN S ==> &0 < drop(Fp(vector[&110; w$2])))
     ==> smooth_map_on S (\w:real^2. lift(p410c_Lam C Ts Fp (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[p410c_Lam; p410c_ell; p410c_lf; ns_profE; ns_pv] THEN
  SUBGOAL_THEN `smooth_map_on S (\w:real^2. lift(log(w$1 / &110)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410C_SL_LOG THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN NS_T46P410C_SL_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (\w:real^2. lift(smooth_step(log(w$1 / &110) / Ts)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:real^2->bool`; `\w:real^2. lift(log(w$1 / &110) / Ts)`]
                  SMOOTH_MAP_ON_SMOOTH_STEP_COMPOSE) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC NS_T46P410_SL_MUL THEN
    ASM_REWRITE_TAC[GSYM real_div; NS_T46P410_SL_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (\w:real^2. lift(log(C * sqrt(&2 * &110) *
                                                      drop((Fp:real^2->real^1)(vector[&110; w$2])))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410C_SL_LOG THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN
      MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN
      MATCH_MP_TAC NS_T46P410_SL_DROP THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[NS_T46P410C_SQRT220]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (\w:real^2. lift(log(&1 + w$2 pow 2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410C_SL_LOG THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [NS_T46P410C_SL_TAC THEN MATCH_MP_TAC NS_T46P410_SL_POW THEN ASM_SIMP_TAC[NS_T46P410_SL_COORD];
      REPEAT STRIP_TAC THEN MP_TAC(SPEC `(w:real^2)$2` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  NS_T46P410C_SL_TAC);;

let NS_T46P410C_FF_SMOOTH = prove
 (`!C Ts Pstar XR (Fp:real^2->real^1) (y1:real->real) y2 y3 S.
     open S /\ (!w:real^2. w IN S ==> &0 < w$1) /\ &0 < C /\
     smooth_map_on S (\w:real^2. Fp(vector[&110; w$2])) /\
     (!w:real^2. w IN S ==> &0 < drop(Fp(vector[&110; w$2]))) /\
     smooth_map_on S (\w:real^2. lift(y1(w$2))) /\
     smooth_map_on S (\w:real^2. lift(y2(w$2))) /\
     smooth_map_on S (\w:real^2. lift(y3(w$2)))
     ==> smooth_map_on S
           (\w:real^2. lift(exp(p410c_Lam C Ts Fp (w$1) (w$2)) / (C * sqrt(&2 * &110)) *
                            (&1 + p410c_phi Pstar XR y1 y2 y3 (w$1) (w$2))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`C:real`; `Ts:real`; `Fp:real^2->real^1`; `S:real^2->bool`]
               NS_T46P410C_LAM_SMOOTH) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 5
                    ==> smooth_map_on S (\w:real^2. lift(ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar)
                                                      (--(&1 / &10)) k 1 (w$1 / XR)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_XR_COMP THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`inv Pstar`; `--(&1 / &10)`; `k:num`] NS_T46P410C_KER_RD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[p410c_phi] THEN
  MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410_SL_DIV THEN ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410_SL_EXP THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[NS_T46P410C_SQRT220]];
    NS_T46P410C_SL_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let NS_T46P410C_UU_SMOOTH = prove
 (`!XR (U:real^2->real^1) (a1:real->real) a2 S.
     open S /\ smooth_map_on S (\w:real^2. U(vector[&110; w$2])) /\
     smooth_map_on S (\w:real^2. lift(a1(w$2))) /\
     smooth_map_on S (\w:real^2. lift(a2(w$2)))
     ==> smooth_map_on S
           (\w:real^2. lift(p410c_G U (w$2) + p410c_rho XR (w$1) * (&4 * w$2 - p410c_G U (w$2)) +
                            p410c_ub XR a1 a2 (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 5
                    ==> smooth_map_on S (\w:real^2. lift(ns_bp_rb p410c_Y0 p410c_Y1 k (w$1 / XR)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46P410C_RB_KER] THEN
    MATCH_MP_TAC NS_T46P410C_XR_COMP THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`&1`; `&0`; `k:num`] NS_T46P410C_KER_RD) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (\w:real^2. lift(p410c_rho XR (w$1)))` ASSUME_TAC THENL
   [REWRITE_TAC[p410c_rho] THEN
    MP_TAC(ISPECL [`S:real^2->bool`; `\w:real^2. lift(&2000 * w$1 / XR - &1)`]
                  SMOOTH_MAP_ON_SMOOTH_STEP_COMPOSE) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_div] THEN NS_T46P410C_SL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (\w:real^2. lift(p410c_G U (w$2)))` ASSUME_TAC THENL
   [REWRITE_TAC[p410c_G] THEN MATCH_MP_TAC NS_T46P410_SL_DROP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[p410c_ub] THEN NS_T46P410C_SL_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

(* Vanishing of the bumps below their supports.                              *)
let NS_T46P410C_PHI_ZERO = prove
 (`!Pstar XR (y1:real->real) y2 y3 X e.
     &0 < XR /\ X <= p410c_Y0 * XR ==> p410c_phi Pstar XR y1 y2 y3 X e = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410c_phi] THEN
  SUBGOAL_THEN `X / XR <= p410c_Y0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 5
                    ==> ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) k 1 (X / XR) = &0`
  (fun th -> SIMP_TAC[th; ARITH; REAL_MUL_RZERO; REAL_ADD_RID]) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`inv Pstar`; `--(&1 / &10)`; `k:num`] NS_T46P410C_KER_RD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPEC `k:num` NS_T46P410C_LAYOUT) THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410C_UB_ZERO = prove
 (`!XR (a1:real->real) a2 X e.
     &0 < XR /\ X <= p410c_Y0 * XR ==> p410c_ub XR a1 a2 X e = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410c_ub] THEN
  SUBGOAL_THEN `X / XR <= p410c_Y0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 5 ==> ns_bp_rb p410c_Y0 p410c_Y1 k (X / XR) = &0`
  (fun th -> SIMP_TAC[th; ARITH; REAL_MUL_RZERO; REAL_ADD_RID]) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_RB_ZERO THEN
  MP_TAC(SPEC `k:num` NS_T46P410C_LAYOUT) THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410C_RHO_ZERO = prove
 (`!XR X. &0 < XR /\ X <= XR / &2000 ==> p410c_rho XR X = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410c_rho] THEN MATCH_MP_TAC SMOOTH_STEP_0 THEN
  SUBGOAL_THEN `X / XR <= &1 / &2000` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let NS_T46P410C_RHO_ONE = prove
 (`!XR X. &0 < XR /\ XR / &1000 <= X ==> p410c_rho XR X = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410c_rho] THEN MATCH_MP_TAC SMOOTH_STEP_1 THEN
  SUBGOAL_THEN `&1 / &1000 <= X / XR` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let NS_T46P410C_RHO_BOUNDS = prove
 (`!XR X. &0 <= p410c_rho XR X /\ p410c_rho XR X <= &1`,
  REWRITE_TAC[p410c_rho; SMOOTH_STEP_BOUNDS]);;

(* For X <= 110 the transition is the exit power law.                        *)
let NS_T46P410C_TR_LEFT = prove
 (`!C Ts (Fp:real^2->real^1) X e.
     &0 < C /\ &0 < Ts /\ &0 < X /\ X <= &110 /\ &0 < drop(Fp(vector[&110; e]))
     ==> exp(p410c_Lam C Ts Fp X e) / (C * sqrt(&2 * &110)) =
         (X / &110) rpow (--(&2 / &5)) * drop(Fp(vector[&110; e]))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `log(X / &110) <= &0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`X / &110`; `&1`] LOG_MONO_LE) THEN REWRITE_TAC[LOG_1] THEN
    ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
                                    REAL_ARITH_TAC]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &110`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_step(log(X / &110) / Ts) = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_STEP_0 THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p410c_Lam; p410c_ell; ns_profE; ns_pv; REAL_SUB_RZERO; REAL_MUL_LID;
                  REAL_MUL_LZERO; REAL_ADD_RID] THEN
  REWRITE_TAC[real_sub; REAL_EXP_ADD] THEN
  SUBGOAL_THEN `&0 < C * sqrt(&2 * &110) * drop((Fp:real^2->real^1)(vector[&110; e]))`
  ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[NS_T46P410C_SQRT220];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EXP_LOG] THEN
  SUBGOAL_THEN `&0 < X / &110` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[rpow; GSYM REAL_MUL_LNEG; REAL_EXP_0; REAL_MUL_LID] THEN
  MP_TAC NS_T46P410C_SQRT220 THEN UNDISCH_TAC `&0 < C` THEN CONV_TAC REAL_FIELD);;

(* The continuation equals the exit profile for X <= 110 and is given by    *)
(* the explicit formulas for X > 110.                                        *)
let NS_T46P410C_F2_LEFT = prove
 (`!C Ts Pstar XR (Fp:real^2->real^1) (U:real^2->real^1) y1 y2 y3 a1 a2 w.
     &0 < XR /\ &110 <= p410c_Y0 * XR /\ w$1 <= &110
     ==> p410c_F2 C Ts Pstar XR Fp y1 y2 y3 w = Fp w /\ p410c_U2 XR U a1 a2 w = U w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:real^2)$1 <= p410c_Y0 * XR` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[p410c_F2; p410c_U2; p410c_F1; p410c_U1; NS_T46P410C_PHI_ZERO;
               NS_T46P410C_UB_ZERO; REAL_ADD_RID; REAL_MUL_RID; LIFT_DROP]);;

let NS_T46P410C_F2_RIGHT = prove
 (`!C Ts Pstar XR (Fp:real^2->real^1) (U:real^2->real^1) y1 y2 y3 a1 a2 w.
     &110 < w$1
     ==> p410c_F2 C Ts Pstar XR Fp y1 y2 y3 w =
         lift(exp(p410c_Lam C Ts Fp (w$1) (w$2)) / (C * sqrt(&2 * &110)) *
              (&1 + p410c_phi Pstar XR y1 y2 y3 (w$1) (w$2))) /\
         p410c_U2 XR U a1 a2 w =
         lift(p410c_G U (w$2) + p410c_rho XR (w$1) * (&4 * w$2 - p410c_G U (w$2)) +
              p410c_ub XR a1 a2 (w$1) (w$2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[p410c_F2; p410c_U2; p410c_F1; p410c_U1; p410c_Ftr; p410c_Ur;
                  GSYM REAL_NOT_LT; LIFT_DROP; GSYM REAL_ADD_ASSOC]);;

(* Smoothness of the continuation near [0, oo) x [-1, 1].                    *)
let NS_T46P410C_SMOOTH = prove
 (`!C Ts Pstar XR (Fp:real^2->real^1) (U:real^2->real^1) V Xe O2 y1 y2 y3 a1 a2.
     &0 < C /\ &0 < Ts /\ &0 < Pstar /\ &110 * &2000 <= XR /\
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     &0 < Xe /\ Xe < &110 /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv Fp X eta) /\
     (!w:real^2. w IN V /\ Xe <= w$1
        ==> U w = U(vector[&110; w$2]) /\
            Fp w = (w$1 / &110) rpow (--(&2 / &5)) % Fp(vector[&110; w$2])) /\
     open O2 /\ (!e. abs e <= &1 ==> lift e IN O2) /\
     smooth_map_on O2 (\t. lift(y1(drop t))) /\ smooth_map_on O2 (\t. lift(y2(drop t))) /\
     smooth_map_on O2 (\t. lift(y3(drop t))) /\ smooth_map_on O2 (\t. lift(a1(drop t))) /\
     smooth_map_on O2 (\t. lift(a2(drop t)))
     ==> ?W. open W /\ ns_bp_chalf (&0) SUBSET W /\
             smooth_map_on W (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) /\
             smooth_map_on W (p410c_U2 XR U a1 a2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < XR /\ &110 <= p410c_Y0 * XR /\ &110 <= XR / &2000` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46P410C_Y01] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`] NS_T46P410C_LINE110) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`] NS_T46P410C_LINE110) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `SV = {w:real^2 | vector[&110; w$2]:real^2 IN V}` THEN
  ABBREV_TAC `SP = {w:real^2 | w IN SV /\ &0 < drop((\w:real^2. (Fp:real^2->real^1)(vector[&110; w$2])) w)}` THEN
  SUBGOAL_THEN `open (SP:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "SP" THEN MATCH_MP_TAC NS_T46P410C_OPEN_POSITIVE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun p ->
    MP_TAC(ISPECL [p; `O2:real^1->bool`] NS_T46P410_LIFT_COMP_SMOOTH) THEN
    ASM_REWRITE_TAC[o_DEF] THEN STRIP_TAC)
   [`y1:real->real`; `y2:real->real`; `y3:real->real`; `a1:real->real`; `a2:real->real`] THEN
  ABBREV_TAC `SO = {w:real^2 | lift(w$2) IN O2}` THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1}` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
  ABBREV_TAC `Vl = (SP INTER SO) INTER {w:real^2 | &0 < w$1}` THEN
  SUBGOAL_THEN `open (Vl:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Vl" THEN REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Vl:real^2->bool) SUBSET SV /\ Vl SUBSET SO /\ Vl SUBSET SP` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Vl"; "SP"] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on Vl
      (\w:real^2. lift(exp(p410c_Lam C Ts Fp (w$1) (w$2)) / (C * sqrt(&2 * &110)) *
                       (&1 + p410c_phi Pstar XR y1 y2 y3 (w$1) (w$2)))) /\
    smooth_map_on Vl
      (\w:real^2. lift(p410c_G U (w$2) + p410c_rho XR (w$1) * (&4 * w$2 - p410c_G U (w$2)) +
                       p410c_ub XR a1 a2 (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410C_FF_SMOOTH THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [EXPAND_TAC "Vl" THEN SIMP_TAC[IN_INTER; IN_ELIM_THM];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `SV:real^2->bool` THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `(Vl:real^2->bool) SUBSET SP` THEN EXPAND_TAC "SP" THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `SO:real^2->bool` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `SO:real^2->bool` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `SO:real^2->bool` THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC NS_T46P410C_UU_SMOOTH THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `SV:real^2->bool` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `SO:real^2->bool` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `SO:real^2->bool` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `WA = V INTER {w:real^2 | w$1 < &110}` THEN
  ABBREV_TAC `WB = (V INTER Vl INTER {w:real^2 | Xe < w$1}) UNION (Vl INTER {w:real^2 | &110 < w$1})` THEN
  SUBGOAL_THEN `open (WA:real^2->bool) /\ open (WB:real^2->bool)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["WA"; "WB"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT];
      MATCH_MP_TAC OPEN_UNION THEN CONJ_TAC THEN
      REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(WB:real^2->bool) SUBSET Vl` ASSUME_TAC THENL
   [EXPAND_TAC "WB" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. w IN WB
      ==> p410c_F2 C Ts Pstar XR Fp y1 y2 y3 w =
          lift(exp(p410c_Lam C Ts Fp (w$1) (w$2)) / (C * sqrt(&2 * &110)) *
               (&1 + p410c_phi Pstar XR y1 y2 y3 (w$1) (w$2))) /\
          p410c_U2 XR U a1 a2 w =
          lift(p410c_G U (w$2) + p410c_rho XR (w$1) * (&4 * w$2 - p410c_G U (w$2)) +
               p410c_ub XR a1 a2 (w$1) (w$2))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    ASM_CASES_TAC `&110 < (w:real^2)$1` THENL
     [ASM_SIMP_TAC[NS_T46P410C_F2_RIGHT]; ALL_TAC] THEN
    SUBGOAL_THEN `(w:real^2) IN V /\ w IN Vl /\ Xe < w$1` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(w:real^2) IN WB` THEN EXPAND_TAC "WB" THEN
      REWRITE_TAC[IN_UNION; IN_INTER; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:real^2)$1 <= &110 /\ &0 < w$1` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < drop((Fp:real^2->real^1)(vector[&110; (w:real^2)$2]))` ASSUME_TAC THENL
     [UNDISCH_TAC `(Vl:real^2->bool) SUBSET SP` THEN EXPAND_TAC "SP" THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `XR:real`; `Fp:real^2->real^1`;
                  `U:real^2->real^1`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                  `a1:real->real`; `a2:real->real`; `w:real^2`] NS_T46P410C_F2_LEFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `rpow`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    SUBGOAL_THEN `(w:real^2)$1 <= p410c_Y0 * XR /\ w$1 <= XR / &2000` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46P410C_PHI_ZERO; NS_T46P410C_UB_ZERO; NS_T46P410C_RHO_ZERO;
                 NS_T46P410C_TR_LEFT; REAL_ADD_RID; REAL_MUL_RID; REAL_MUL_LZERO] THEN
    REWRITE_TAC[p410c_G; GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `WA UNION WB:real^2->bool` THEN ASM_SIMP_TAC[OPEN_UNION] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; ns_bp_chalf; IN_UNION; IN_ELIM_THM] THEN
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN V` ASSUME_TAC THENL
     [UNDISCH_TAC `ns_bp_chalf (&0) SUBSET V` THEN
      REWRITE_TAC[SUBSET; ns_bp_chalf; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(w:real^2)$1 < &110` THENL
     [DISJ1_TAC THEN EXPAND_TAC "WA" THEN ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM];
      DISJ2_TAC] THEN
    SUBGOAL_THEN `(w:real^2) IN Vl` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["Vl"; "SP"; "SO"; "SV"] THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
      SUBGOAL_THEN `vector[&110; (w:real^2)$2]:real^2 IN ns_bp_chalf (&0)` ASSUME_TAC THENL
       [REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM SET_TAC[];
        SUBGOAL_THEN `&0 < ns_pv (Fp:real^2->real^1) (&110) ((w:real^2)$2)` MP_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
          REWRITE_TAC[ns_pv]];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    EXPAND_TAC "WB" THEN REWRITE_TAC[IN_UNION; IN_INTER; IN_ELIM_THM] THEN
    ASM_CASES_TAC `&110 < (w:real^2)$1` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_T46P410C_SMOOTH_UNION THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `Fp:real^2->real^1` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "WA" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
        X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
        CONV_TAC SYM_CONV THEN MP_TAC(SPEC_ALL NS_T46P410C_F2_LEFT) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "WA" THEN SET_TAC[]];
      MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `\w:real^2. lift(exp(p410c_Lam C Ts Fp (w$1) (w$2)) / (C * sqrt(&2 * &110)) *
                                  (&1 + p410c_phi Pstar XR y1 y2 y3 (w$1) (w$2)))` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `Vl:real^2->bool` THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NS_T46P410C_SMOOTH_UNION THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `U:real^2->real^1` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "WA" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
        X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
        CONV_TAC SYM_CONV THEN MP_TAC(SPEC_ALL NS_T46P410C_F2_LEFT) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "WA" THEN SET_TAC[]];
      MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `\w:real^2. lift(p410c_G U (w$2) + p410c_rho XR (w$1) * (&4 * w$2 - p410c_G U (w$2)) +
                                  p410c_ub XR a1 a2 (w$1) (w$2))` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `Vl:real^2->bool` THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Fragment f8: the partial derivatives of the continuation for X > 110.     *)
(* ========================================================================= *)

(* Chain-rule theorems for a function atom with a global derivative, in the *)
(* form used by REAL_DIFF_CONV.                                               *)
let NS_T46P410C_CHAIN_THS th =
  let ETA_THM = prove
   (`(f has_real_derivative f') net <=> ((\x. f x) has_real_derivative f') net`,
    REWRITE_TAC[ETA_AX]) in
  let ETA_TWEAK =
    PURE_REWRITE_RULE [IMP_CONJ] o
    GEN_REWRITE_RULE (LAND_CONV o ONCE_DEPTH_CONV) [ETA_THM] o SPEC_ALL in
  map ETA_TWEAK (CONJUNCTS(REWRITE_RULE[FORALL_AND_THM]
                   (MATCH_MP HAS_REAL_DERIVATIVE_CHAIN_UNIV th)));;

let NS_T46P410C_DERIV_EQ =
  MESON[] `a = b ==> (f has_real_derivative a) n ==> (f has_real_derivative b) n`;;

(* Global derivative facts of the atoms.                                      *)
let NS_T46P410C_KER_DERIV_ALL = prove
 (`!c p k. 1 <= k /\ k <= 5
     ==> !x. (ns_bp_ker p410c_Y0 p410c_Y1 c p k 1 has_real_derivative
              p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 c p k 1) x) (atreal x)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`c:real`; `p:real`; `k:num`] NS_T46P410C_KER_RD) THEN
  ASM_SIMP_TAC[]);;

let NS_T46P410C_RB_DERIV_ALL = prove
 (`!k. 1 <= k /\ k <= 5
     ==> !x. (ns_bp_rb p410c_Y0 p410c_Y1 k has_real_derivative
              p410c_rd (ns_bp_rb p410c_Y0 p410c_Y1 k) x) (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_bp_rb p410c_Y0 p410c_Y1 k = ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) k 1`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; NS_T46P410C_RB_KER]; ALL_TAC] THEN
  MP_TAC(SPECL [`&1`; `&0`; `k:num`] NS_T46P410C_KER_DERIV_ALL) THEN ASM_SIMP_TAC[]);;

let NS_T46P410C_KDER = map (fun k ->
  REWRITE_RULE[ARITH] (SPECL [`inv Pstar`; `--(&1 / &10)`; k] NS_T46P410C_KER_DERIV_ALL))
  [`3`; `4`; `5`];;

let NS_T46P410C_RBDER = map (fun k ->
  REWRITE_RULE[ARITH] (SPEC k NS_T46P410C_RB_DERIV_ALL)) [`1`; `2`];;

(* The X-partial of F2.                                                       *)
let NS_T46P410C_F2_PX = prove
 (`!C Ts Pstar XR (Fp:real^2->real^1) y1 y2 y3 W X eta.
     &0 < C /\ &0 < XR /\ open W /\ smooth_map_on W (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) /\
     vector[X; eta] IN W /\ &110 < X
     ==> ns_pX (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) X eta =
         exp(p410c_Lam C Ts Fp X eta) / (C * sqrt(&2 * &110)) *
         (((p410c_rd smooth_step (log(X / &110) / Ts) / Ts) *
           (p410c_lf eta - p410c_ell C Fp eta) - &2 / &5) / X *
          (&1 + p410c_phi Pstar XR y1 y2 y3 X eta) +
          (y1 eta * p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 3 1) (X / XR) +
           y2 eta * p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 4 1) (X / XR) +
           y3 eta * p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 5 1) (X / XR)) /
          XR)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_PX_LINE THEN
  EXISTS_TAC `W:real^2->bool` THEN
  EXISTS_TAC `\t. exp(p410c_Lam C Ts (Fp:real^2->real^1) t eta) / (C * sqrt(&2 * &110)) *
                  (&1 + p410c_phi Pstar XR y1 y2 y3 t eta)` THEN
  EXISTS_TAC `X - &110` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_pv] THEN
    MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `XR:real`; `Fp:real^2->real^1`;
                  `U:real^2->real^1`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                  `a1:real->real`; `a2:real->real`; `vector[t; eta]:real^2`] NS_T46P410C_F2_RIGHT) THEN
    REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  REWRITE_TAC[p410c_Lam; p410c_phi] THEN
  MP_TAC(DISCH_ALL(NS_T46P410C_RDERIV
    (NS_T46P410C_CHAIN_THS NS_T46P410C_SS_DERIV @
     List.concat (map NS_T46P410C_CHAIN_THS NS_T46P410C_KDER))
    `\t. exp((&1 - smooth_step(log(t / &110) / Ts)) * p410c_ell C (Fp:real^2->real^1) eta +
             smooth_step(log(t / &110) / Ts) * p410c_lf eta - &2 / &5 * log(t / &110)) /
         (C * sqrt(&2 * &110)) *
         (&1 + (y1:real->real) eta * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 3 1 (t / XR) +
               (y2:real->real) eta * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 4 1 (t / XR) +
               (y3:real->real) eta * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 5 1 (t / XR))`
    `X:real`)) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410C_DERIV_EQ THEN
  SUBGOAL_THEN `&0 < X / &110` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC NS_T46P410C_SQRT220 THEN UNDISCH_TAC `&0 < C` THEN UNDISCH_TAC `&0 < XR` THEN
  UNDISCH_TAC `&110 < X` THEN CONV_TAC REAL_FIELD);;

(* The eta-partial of F2.                                                     *)
let NS_T46P410C_F2_PETA = prove
 (`!C Ts Pstar XR (Fp:real^2->real^1) y1 y2 y3 y1' y2' y3' V W X eta.
     &0 < C /\ open W /\ smooth_map_on W (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) /\
     vector[X; eta] IN W /\ &110 < X /\ abs eta <= &1 /\
     open V /\ smooth_map_on V Fp /\ vector[&110; eta] IN V /\ &0 < ns_pv Fp (&110) eta /\
     (y1 has_real_derivative y1') (atreal eta) /\ (y2 has_real_derivative y2') (atreal eta) /\
     (y3 has_real_derivative y3') (atreal eta)
     ==> ns_peta (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) X eta =
         exp(p410c_Lam C Ts Fp X eta) / (C * sqrt(&2 * &110)) *
         (((&1 - smooth_step(log(X / &110) / Ts)) * (ns_peta Fp (&110) eta / ns_pv Fp (&110) eta) +
           smooth_step(log(X / &110) / Ts) * (--(&2 * eta) / (&1 + eta pow 2))) *
          (&1 + p410c_phi Pstar XR y1 y2 y3 X eta) +
          (y1' * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 3 1 (X / XR) +
           y2' * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 4 1 (X / XR) +
           y3' * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 5 1 (X / XR)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_PETA_LINE THEN
  EXISTS_TAC `W:real^2->bool` THEN
  EXISTS_TAC `\e. exp(p410c_Lam C Ts (Fp:real^2->real^1) X e) / (C * sqrt(&2 * &110)) *
                  (&1 + p410c_phi Pstar XR y1 y2 y3 X e)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_pv] THEN
    MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `XR:real`; `Fp:real^2->real^1`;
                  `U:real^2->real^1`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                  `a1:real->real`; `a2:real->real`; `vector[X; e]:real^2`] NS_T46P410C_F2_RIGHT) THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\e. drop((Fp:real^2->real^1)(vector[&110; e]))) has_real_derivative
                 ns_peta Fp (&110) eta) (atreal eta)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `&110`; `eta:real`] NSMF_PV_DERIV_ETA) THEN
    ASM_REWRITE_TAC[ns_pv];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\x. (y1:real->real) x) has_real_derivative y1') (atreal eta) /\
                ((\x. (y2:real->real) x) has_real_derivative y2') (atreal eta) /\
                ((\x. (y3:real->real) x) has_real_derivative y3') (atreal eta)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[p410c_Lam; p410c_phi; p410c_ell; p410c_lf; ns_profE; ns_pv] THEN
  MP_TAC(DISCH_ALL(NS_T46P410C_RDERIV
    [ASSUME `((\e. drop((Fp:real^2->real^1)(vector[&110; e]))) has_real_derivative
              ns_peta Fp (&110) eta) (atreal eta)`;
     ASSUME `((\x. (y1:real->real) x) has_real_derivative y1') (atreal eta)`;
     ASSUME `((\x. (y2:real->real) x) has_real_derivative y2') (atreal eta)`;
     ASSUME `((\x. (y3:real->real) x) has_real_derivative y3') (atreal eta)`]
    `\e. exp((&1 - smooth_step(log(X / &110) / Ts)) *
             log(C * sqrt(&2 * &110) * drop((Fp:real^2->real^1)(vector[&110; e]))) +
             smooth_step(log(X / &110) / Ts) * --log(&1 + e pow 2) - &2 / &5 * log(X / &110)) /
         (C * sqrt(&2 * &110)) *
         (&1 + (y1:real->real) e * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 3 1 (X / XR) +
               (y2:real->real) e * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 4 1 (X / XR) +
               (y3:real->real) e * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 5 1 (X / XR))`
    `eta:real`)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < C * sqrt(&2 * &110) * drop((Fp:real^2->real^1)(vector[&110; eta])) /\
                &0 < &1 + eta pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[NS_T46P410C_SQRT220; GSYM ns_pv];
      MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46P410C_DERIV_EQ THEN
  UNDISCH_TAC `&0 < ns_pv (Fp:real^2->real^1) (&110) eta` THEN REWRITE_TAC[ns_pv] THEN
  MP_TAC NS_T46P410C_SQRT220 THEN UNDISCH_TAC `&0 < C` THEN
  UNDISCH_TAC `&0 < &1 + eta pow 2` THEN CONV_TAC REAL_FIELD);;

(* The X-partial and the eta-partial of U2.                                   *)
let NS_T46P410C_U2_PX = prove
 (`!XR (U:real^2->real^1) a1 a2 W X eta.
     &0 < XR /\ open W /\ smooth_map_on W (p410c_U2 XR U a1 a2) /\
     vector[X; eta] IN W /\ &110 < X
     ==> ns_pX (p410c_U2 XR U a1 a2) X eta =
         p410c_rd smooth_step (&2000 * X / XR - &1) * (&2000 / XR) *
         (&4 * eta - p410c_G U eta) +
         (a1 eta * p410c_rd (ns_bp_rb p410c_Y0 p410c_Y1 1) (X / XR) +
          a2 eta * p410c_rd (ns_bp_rb p410c_Y0 p410c_Y1 2) (X / XR)) / XR`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_PX_LINE THEN
  EXISTS_TAC `W:real^2->bool` THEN
  EXISTS_TAC `\t. p410c_G (U:real^2->real^1) eta + p410c_rho XR t * (&4 * eta - p410c_G U eta) +
                  p410c_ub XR a1 a2 t eta` THEN
  EXISTS_TAC `X - &110` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_pv] THEN
    MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `XR:real`; `Fp:real^2->real^1`;
                  `U:real^2->real^1`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                  `a1:real->real`; `a2:real->real`; `vector[t; eta]:real^2`] NS_T46P410C_F2_RIGHT) THEN
    REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  REWRITE_TAC[p410c_rho; p410c_ub] THEN
  MP_TAC(DISCH_ALL(NS_T46P410C_RDERIV
    (NS_T46P410C_CHAIN_THS NS_T46P410C_SS_DERIV @
     List.concat (map NS_T46P410C_CHAIN_THS NS_T46P410C_RBDER))
    `\t. p410c_G (U:real^2->real^1) eta + smooth_step(&2000 * t / XR - &1) * (&4 * eta - p410c_G U eta) +
         ((a1:real->real) eta * ns_bp_rb p410c_Y0 p410c_Y1 1 (t / XR) +
          (a2:real->real) eta * ns_bp_rb p410c_Y0 p410c_Y1 2 (t / XR))`
    `X:real`)) THEN
  MATCH_MP_TAC NS_T46P410C_DERIV_EQ THEN
  UNDISCH_TAC `&0 < XR` THEN CONV_TAC REAL_FIELD);;

let NS_T46P410C_U2_PETA = prove
 (`!XR (U:real^2->real^1) a1 a2 a1' a2' V W X eta.
     open W /\ smooth_map_on W (p410c_U2 XR U a1 a2) /\
     vector[X; eta] IN W /\ &110 < X /\ abs eta <= &1 /\
     open V /\ smooth_map_on V U /\ vector[&110; eta] IN V /\
     (a1 has_real_derivative a1') (atreal eta) /\ (a2 has_real_derivative a2') (atreal eta)
     ==> ns_peta (p410c_U2 XR U a1 a2) X eta =
         ns_peta U (&110) eta + p410c_rho XR X * (&4 - ns_peta U (&110) eta) +
         a1' * ns_bp_rb p410c_Y0 p410c_Y1 1 (X / XR) + a2' * ns_bp_rb p410c_Y0 p410c_Y1 2 (X / XR)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_PETA_LINE THEN
  EXISTS_TAC `W:real^2->bool` THEN
  EXISTS_TAC `\e. p410c_G (U:real^2->real^1) e + p410c_rho XR X * (&4 * e - p410c_G U e) +
                  p410c_ub XR a1 a2 X e` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_pv] THEN
    MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `XR:real`; `Fp:real^2->real^1`;
                  `U:real^2->real^1`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                  `a1:real->real`; `a2:real->real`; `vector[X; e]:real^2`] NS_T46P410C_F2_RIGHT) THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\e. drop((U:real^2->real^1)(vector[&110; e]))) has_real_derivative
                 ns_peta U (&110) eta) (atreal eta)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `&110`; `eta:real`] NSMF_PV_DERIV_ETA) THEN
    ASM_REWRITE_TAC[ns_pv];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\x. (a1:real->real) x) has_real_derivative a1') (atreal eta) /\
                ((\x. (a2:real->real) x) has_real_derivative a2') (atreal eta)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[p410c_G; p410c_ub] THEN
  MP_TAC(DISCH_ALL(NS_T46P410C_RDERIV
    [ASSUME `((\e. drop((U:real^2->real^1)(vector[&110; e]))) has_real_derivative
              ns_peta U (&110) eta) (atreal eta)`;
     ASSUME `((\x. (a1:real->real) x) has_real_derivative a1') (atreal eta)`;
     ASSUME `((\x. (a2:real->real) x) has_real_derivative a2') (atreal eta)`]
    `\e. drop((U:real^2->real^1)(vector[&110; e])) +
         p410c_rho XR X * (&4 * e - drop(U(vector[&110; e]))) +
         ((a1:real->real) e * ns_bp_rb p410c_Y0 p410c_Y1 1 (X / XR) +
          (a2:real->real) e * ns_bp_rb p410c_Y0 p410c_Y1 2 (X / XR))`
    `eta:real`)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410C_DERIV_EQ THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f9: splitting the cumulative integrals and their eta-derivatives *)
(* at an intermediate radius; crude bounds by the integrand.                 *)
(* ========================================================================= *)

let NS_T46P410C_INT_SPLIT = prove
 (`!(g:real->real) a X. &0 <= a /\ a <= X /\ g real_integrable_on real_interval[&0,X]
     ==> real_integral (real_interval[&0,X]) g =
         real_integral (real_interval[&0,a]) g + real_integral (real_interval[a,X]) g`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN
  ASM_REWRITE_TAC[]);;

let NS_T46P410C_MOM_SPLIT = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) a X eta.
     open V /\ ns_bp_star V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     &0 < a /\ a <= X /\ vector[X; eta] IN V
     ==> ns_momM U X eta =
           ns_momM U a eta + real_integral (real_interval[a,X]) (\x. ns_pv U x eta) /\
         ns_momI Fp X eta =
           ns_momI Fp a eta + real_integral (real_interval[a,X]) (\x. ns_profH Fp x eta) /\
         ns_momJ Fp U X eta =
           ns_momJ Fp U a eta +
           real_integral (real_interval[a,X]) (\x. ns_pv U x eta * ns_profH Fp x eta) /\
         ns_momS Fp U X eta =
           ns_momS Fp U a eta +
           real_integral (real_interval[a,X])
             (\x. ns_pv U x eta pow 2 - ns_profE Fp x eta pow 2 / &2) /\
         ns_momCp Fp X eta =
           ns_momCp Fp a eta + real_integral (real_interval[a,X]) (\x. ns_pv Fp x eta pow 2) /\
         ns_bp_deta (ns_momM U) X eta =
           ns_bp_deta (ns_momM U) a eta +
           real_integral (real_interval[a,X]) (\x. ns_peta U x eta) /\
         ns_bp_deta (ns_momI Fp) X eta =
           ns_bp_deta (ns_momI Fp) a eta +
           real_integral (real_interval[a,X]) (\x. &2 * x * ns_peta Fp x eta) /\
         ns_bp_deta (ns_momJ Fp U) X eta =
           ns_bp_deta (ns_momJ Fp U) a eta +
           real_integral (real_interval[a,X])
             (\x. ns_peta U x eta * ns_profH Fp x eta + ns_pv U x eta * &2 * x * ns_peta Fp x eta) /\
         ns_bp_deta (ns_momS Fp U) X eta =
           ns_bp_deta (ns_momS Fp U) a eta +
           real_integral (real_interval[a,X])
             (\x. &2 * ns_pv U x eta * ns_peta U x eta - &2 * x * ns_pv Fp x eta * ns_peta Fp x eta) /\
         ns_bp_deta (ns_momCp Fp) X eta =
           ns_bp_deta (ns_momCp Fp) a eta +
           real_integral (real_interval[a,X]) (\x. &2 * ns_pv Fp x eta * ns_peta Fp x eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= X ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_SEGMENT_IN THEN EXISTS_TAC `X:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`]
                NS_T46P410C_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a:real`; `eta:real`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN
  SUBGOAL_THEN `vector[a;eta]:real^2 IN V /\ &0 < X` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `X:real`; `eta:real`]
                NS_T46P410C_INTEGRANDS_INTEGRABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT CONJ_TAC THEN
    TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN ASM_MESON_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `!s. (!x. x IN s ==> vector[x;eta]:real^2 IN V)
                    ==> (\x. ns_pv (U:real^2->real^1) x eta) real_continuous_on s /\
                        (\x. ns_peta (U:real^2->real^1) x eta) real_continuous_on s /\
                        (\x. ns_pv (Fp:real^2->real^1) x eta) real_continuous_on s /\
                        (\x. ns_peta (Fp:real^2->real^1) x eta) real_continuous_on s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC NSMF_PV_CONT; MATCH_MP_TAC NSMF_PETA_CONT;
      MATCH_MP_TAC NSMF_PV_CONT; MATCH_MP_TAC NSMF_PETA_CONT] THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `real_interval[&0,X]`) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(\x. ns_peta (U:real^2->real^1) x eta) real_integrable_on real_interval[&0,X] /\
    (\x. &2 * x * ns_peta (Fp:real^2->real^1) x eta) real_integrable_on real_interval[&0,X] /\
    (\x. ns_peta U x eta * ns_profH Fp x eta + ns_pv U x eta * &2 * x * ns_peta Fp x eta)
      real_integrable_on real_interval[&0,X] /\
    (\x. &2 * ns_pv U x eta * ns_peta U x eta - &2 * x * ns_pv Fp x eta * ns_peta Fp x eta)
      real_integrable_on real_interval[&0,X] /\
    (\x. &2 * ns_pv Fp x eta * ns_peta Fp x eta) real_integrable_on real_interval[&0,X]`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    REWRITE_TAC[ns_profH] THEN NS_T46P410C_REAL_CONT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46P410C_INT_SPLIT THEN ASM_REWRITE_TAC[]);;

(* An integral over [a, X] bounded by a constant bound of the integrand.     *)
let NS_T46P410C_INT_ABS_BOUND = prove
 (`!(g:real->real) a X K.
     a <= X /\ g real_integrable_on real_interval[a,X] /\
     (!x. a <= x /\ x <= X ==> abs(g x) <= K)
     ==> abs(real_integral (real_interval[a,X]) g) <= K * (X - a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `\x:real. K:real`; `real_interval[a,X]`]
                REAL_INTEGRAL_ABS_BOUND_INTEGRAL) THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_CONST; IN_REAL_INTERVAL; REAL_INTEGRAL_CONST]);;

(* ========================================================================= *)
(* Fragment f10: the contexts of the construction (exit data, parameters,    *)
(* coefficients, bump constants) and the pointwise formulas for X > 110.     *)
(* ========================================================================= *)

(* The body of p410_exit for a fixed neighbourhood V and onset Xe.           *)
let p410c_exitV = new_definition
 `p410c_exitV h ep dl B C (Fp:real^2->real^1) (U:real^2->real^1) V Xe <=>
          open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
          &0 < Xe /\ Xe < &110 /\
          (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv Fp X eta) /\
          (!w:real^2. w IN V /\ Xe <= w$1
                      ==> U w = U(vector[&110; w$2]) /\
                          Fp w = (w$1 / &110) rpow (--(&2 / &5)) % Fp(vector[&110; w$2])) /\
          (!eta. abs eta <= &1
             ==> &2 < ns_bp_ps1m h Fp U (&110) eta /\
                 ns_bp_Wm h U (&110) eta <= --(&27 / &10) /\
                 --dl <= --(((&1 / &2 - h) * eta + ns_dd eta * ns_pv U (&110) eta) *
                            ns_peta Fp (&110) eta / ns_pv Fp (&110) eta) /\
                 abs(ns_pv U (&110) eta - &4 * eta) <= ep /\
                 abs(ns_peta U (&110) eta - &4) <= ep /\
                 abs(log(C * ns_profE Fp (&110) eta)) <= B /\
                 abs(ns_peta Fp (&110) eta / ns_pv Fp (&110) eta) <= B /\
                 abs(ns_momM U (&110) eta) <= B /\
                 abs(ns_bp_deta (ns_momM U) (&110) eta) <= B /\
                 C * abs(ns_momI Fp (&110) eta) <= B /\
                 C * abs(ns_bp_deta (ns_momI Fp) (&110) eta) <= B /\
                 C * abs(ns_momJ Fp U (&110) eta) <= B /\
                 C * abs(ns_bp_deta (ns_momJ Fp U) (&110) eta) <= B /\
                 abs(ns_momS Fp U (&110) eta) <= B /\
                 abs(ns_bp_deta (ns_momS Fp U) (&110) eta) <= B /\
                 C pow 2 * abs(ns_momCp Fp (&110) eta) <= B /\
                 C pow 2 * abs(ns_bp_deta (ns_momCp Fp) (&110) eta) <= B)`;;

let NS_T46P410C_EXIT_EQ = prove
 (`!h ep dl B C (Fp:real^2->real^1) (U:real^2->real^1).
     p410_exit h ep dl B C Fp U <=> ?V Xe. p410c_exitV h ep dl B C Fp U V Xe`,
  REWRITE_TAC[p410_exit; p410c_exitV]);;

(* The parameters: transition length Ts with the bound Ks of smooth_step'.   *)
let p410c_ctx = new_definition
 `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe <=>
   &0 < h /\ h < &1 / &100 /\ &0 < Pstar /\ &0 < ep /\ ep <= &1 / &100 /\
   &0 < dl /\ dl <= &1 / &100 /\ &0 < B /\ &1 <= C /\ &0 < Ks /\
   (!t. abs(p410c_rd smooth_step t) <= Ks) /\ &40 * Ks * (B + &1) <= Ts /\
   &110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &4000 /\
   p410c_exitV h ep dl B C Fp U V Xe`;;

(* The bump coefficients: smooth near [-1,1], with derivatives, bounded by tau. *)
let p410c_coef = new_definition
 `p410c_coef tau O2 (a1:real->real) (a2:real->real) (y1:real->real) (y2:real->real)
             (y3:real->real) (a1':real->real) (a2':real->real) (y1':real->real)
             (y2':real->real) (y3':real->real) <=>
   open O2 /\ (!e. abs e <= &1 ==> lift e IN O2) /\
   smooth_map_on O2 (\t. lift(a1(drop t))) /\ smooth_map_on O2 (\t. lift(a2(drop t))) /\
   smooth_map_on O2 (\t. lift(y1(drop t))) /\ smooth_map_on O2 (\t. lift(y2(drop t))) /\
   smooth_map_on O2 (\t. lift(y3(drop t))) /\
   (!e. abs e <= &1
        ==> (a1 has_real_derivative a1' e) (atreal e) /\
            (a2 has_real_derivative a2' e) (atreal e) /\
            (y1 has_real_derivative y1' e) (atreal e) /\
            (y2 has_real_derivative y2' e) (atreal e) /\
            (y3 has_real_derivative y3' e) (atreal e) /\
            abs(a1 e) <= tau /\ abs(a2 e) <= tau /\ abs(y1 e) <= tau /\ abs(y2 e) <= tau /\
            abs(y3 e) <= tau /\ abs(a1' e) <= tau /\ abs(a2' e) <= tau /\ abs(y1' e) <= tau /\
            abs(y2' e) <= tau /\ abs(y3' e) <= tau)`;;

(* A common bound for the bump kernels and their derivatives.                *)
let p410c_kb = new_definition
 `p410c_kb Pstar Kb <=>
   &0 < Kb /\
   !x. abs(ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 3 1 x) <= Kb /\
       abs(ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 4 1 x) <= Kb /\
       abs(ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 5 1 x) <= Kb /\
       abs(p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 3 1) x) <= Kb /\
       abs(p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 4 1) x) <= Kb /\
       abs(p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 5 1) x) <= Kb /\
       abs(p410c_rd (ns_bp_rb p410c_Y0 p410c_Y1 1) x) <= Kb /\
       abs(p410c_rd (ns_bp_rb p410c_Y0 p410c_Y1 2) x) <= Kb`;;

let NS_T46P410C_KB_EXISTS = prove
 (`!Pstar. ?Kb. p410c_kb Pstar Kb`,
  GEN_TAC THEN REWRITE_TAC[p410c_kb] THEN
  MAP_EVERY (fun k -> MP_TAC(SPECL [`inv Pstar`; `--(&1 / &10)`; k] NS_T46P410C_KER_RD))
    [`3`; `4`; `5`] THEN
  MAP_EVERY (fun k -> MP_TAC(SPECL [`&1`; `&0`; k] NS_T46P410C_KER_RD)) [`1`; `2`] THEN
  REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `K1:real` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `K2:real` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `K3:real` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `K4:real` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `K5:real` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  EXISTS_TAC `K1 + K2 + K3 + K4 + K5` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:real`)) THEN
  REWRITE_TAC[GSYM NS_T46P410C_RB_KER] THEN
  SUBGOAL_THEN `ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1 = ns_bp_rb p410c_Y0 p410c_Y1 1 /\
                ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1 = ns_bp_rb p410c_Y0 p410c_Y1 2`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; NS_T46P410C_RB_KER]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* Bounds of the bump terms.                                                  *)
let NS_T46P410C_XKER_BOUND = prove
 (`!c p k K x. 1 <= k /\ k <= 5 /\ &0 <= x /\
               abs(p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 c p k 1) x) <= K
               ==> abs(x * p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 c p k 1) x) <= K / &400`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `p:real`; `k:num`] NS_T46P410C_KER_RD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:num` NS_T46P410C_LAYOUT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC NS_T46P410C_Y01 THEN STRIP_TAC THEN
  ASM_CASES_TAC `x <= &1 / &400` THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &400) * K` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 c p k 1) x = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ABS_0] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410C_RB_01 = prove
 (`!k x. &0 <= ns_bp_rb p410c_Y0 p410c_Y1 k x /\ ns_bp_rb p410c_Y0 p410c_Y1 k x <= &1`,
  REWRITE_TAC[ns_bp_rb; NS_T46P410C_BUMP_PROPS]);;

let NS_T46P410C_LIN3_BOUND = prove
 (`!a b c x y z t K. abs a <= t /\ abs b <= t /\ abs c <= t /\
                     abs x <= K /\ abs y <= K /\ abs z <= K
                     ==> abs(a * x + b * y + c * z) <= &3 * t * K`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(a * x) <= t * K /\ abs(b * y) <= t * K /\ abs(c * z) <= t * K` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    REAL_ARITH_TAC]);;

let NS_T46P410C_LIN2_BOUND = prove
 (`!a b x y t K. abs a <= t /\ abs b <= t /\ abs x <= K /\ abs y <= K
                 ==> abs(a * x + b * y) <= &2 * t * K`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(a * x) <= t * K /\ abs(b * y) <= t * K` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    REAL_ARITH_TAC]);;

let NS_T46P410C_LIN2_ONE = prove
 (`!a b x y t. abs a <= t /\ abs b <= t /\ abs x <= &1 /\ abs y <= &1
               ==> abs(a * x + b * y) <= &2 * t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `x:real`; `y:real`; `t:real`; `&1`] NS_T46P410C_LIN2_BOUND) THEN
  ASM_REWRITE_TAC[REAL_MUL_RID]);;

let NS_T46P410C_BUMP_BOUNDS = prove
 (`!tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Pstar Kb XR X eta.
     p410c_coef tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' /\ p410c_kb Pstar Kb /\
     abs eta <= &1 /\ &0 < XR /\ &0 <= X
     ==> abs(p410c_phi Pstar XR y1 y2 y3 X eta) <= &3 * tau * Kb /\
         abs(y1' eta * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 3 1 (X / XR) +
             y2' eta * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 4 1 (X / XR) +
             y3' eta * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 5 1 (X / XR))
           <= &3 * tau * Kb /\
         abs(X * (y1 eta * p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 3 1) (X / XR) +
                  y2 eta * p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 4 1) (X / XR) +
                  y3 eta * p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 5 1) (X / XR)) /
             XR) <= &3 * tau * (Kb / &400) /\
         abs(p410c_ub XR a1 a2 X eta) <= &2 * tau /\
         abs(a1' eta * ns_bp_rb p410c_Y0 p410c_Y1 1 (X / XR) +
             a2' eta * ns_bp_rb p410c_Y0 p410c_Y1 2 (X / XR)) <= &2 * tau /\
         abs(X * (a1 eta * p410c_rd (ns_bp_rb p410c_Y0 p410c_Y1 1) (X / XR) +
                  a2 eta * p410c_rd (ns_bp_rb p410c_Y0 p410c_Y1 2) (X / XR)) / XR)
           <= &2 * tau * (Kb / &400)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410c_coef; p410c_kb] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `tau:real`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `X / XR`) THEN
  SUBGOAL_THEN `&0 <= X / XR` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!t:real. X * t / XR = (X / XR) * t` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN UNDISCH_TAC `&0 < XR` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB] THEN
  MAP_EVERY (fun k -> MP_TAC(SPECL [`inv Pstar`; `--(&1 / &10)`; k; `Kb:real`; `X / XR`]
                                   NS_T46P410C_XKER_BOUND)) [`3`; `4`; `5`] THEN
  MAP_EVERY (fun k -> MP_TAC(SPECL [`&1`; `&0`; k; `Kb:real`; `X / XR`]
                                   NS_T46P410C_XKER_BOUND)) [`1`; `2`] THEN
  REWRITE_TAC[GSYM NS_T46P410C_RB_KER; ARITH] THEN
  SUBGOAL_THEN `ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1 = ns_bp_rb p410c_Y0 p410c_Y1 1 /\
                ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1 = ns_bp_rb p410c_Y0 p410c_Y1 2`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; NS_T46P410C_RB_KER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `X / XR`] NS_T46P410C_RB_01) THEN
  MP_TAC(SPECL [`2`; `X / XR`] NS_T46P410C_RB_01) THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[p410c_phi; p410c_ub; REAL_ARITH `(x / y) * (a * b) = a * ((x / y) * b)`] THEN
  FIRST [MATCH_MP_TAC NS_T46P410C_LIN3_BOUND THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         MATCH_MP_TAC NS_T46P410C_LIN2_BOUND THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         MATCH_MP_TAC NS_T46P410C_LIN2_ONE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* The algebra of l = 1 + X F_X / F for F = E (1 + phi).                     *)
let NS_T46P410C_ALG_L = prove
 (`!E phi Lx phX X.
     &0 < E /\ &0 < X /\ abs phi <= &1 / &100 /\ abs(X * phX) <= &1 / &1000 /\
     abs(X * Lx + &2 / &5) <= &1 / &40
     ==> &11 / &20 <= &1 + X * (E * (Lx * (&1 + phi) + phX)) / (E * (&1 + phi)) /\
         &1 + X * (E * (Lx * (&1 + phi) + phX)) / (E * (&1 + phi)) <= &13 / &20`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &1 + phi` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `X * (E * (Lx * (&1 + phi) + phX)) / (E * (&1 + phi)) =
                X * Lx + (X * phX) / (&1 + phi)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < E` THEN UNDISCH_TAC `&0 < &1 + phi` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `abs((X * phX) / (&1 + phi)) <= &1 / &99` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* 2 eta Hc / (1 + eta^2) >= -ep^2 / 8 when U = 4 eta + u, abs u <= ep.     *)
let NS_T46P410C_ALG_HC = prove
 (`!D d eta u ep. &0 <= D /\ &0 <= d /\ d <= &1 /\ abs u <= ep
     ==> --(ep pow 2 / &8) <= (&2 * eta * (D * eta + d * (&4 * eta + u))) / (&1 + eta pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &1 + eta pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `--(abs eta * ep) <= eta * u` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `abs x <= y ==> --y <= x`) THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  ABBREV_TAC `t = abs eta` THEN ABBREV_TAC `p = eta * u` THEN
  SUBGOAL_THEN `eta pow 2 = t pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
  ABBREV_TAC `q = eta pow 2` THEN
  SUBGOAL_THEN `&0 <= d * (p + t * ep) /\ &0 <= d * (&2 * t - ep / &4) pow 2 /\ &0 <= D * q /\
                &0 <= ep pow 2 * q /\ &0 <= (&1 - d) * ep pow 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN TRY(EXPAND_TAC "q" THEN REWRITE_TAC[REAL_LE_POW_2]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * eta * (D * eta + d * (&4 * eta + u)) = &2 * ((D + &4 * d) * q + d * p)`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["q"; "p"] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
  UNDISCH_TAC `q = t pow 2` THEN DISCH_THEN SUBST_ALL_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f11: the pointwise properties of the continuation on (110, Xh]: *)
(* l in [11/20, 13/20] (so a in [7/10, 9/10]), U close to 4 eta in C^1,    *)
(* the gradient term -Hc F_eta / F >= -1/50, and bs = 0 below XR / 2000.     *)
(* ========================================================================= *)

let NS_T46P410C_LF_BOUNDS = prove
 (`!eta. abs eta <= &1 ==> abs(p410c_lf eta) <= &1 /\ p410c_lf eta <= &0`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p410c_lf] THEN
  SUBGOAL_THEN `&1 <= &1 + eta pow 2 /\ &1 + eta pow 2 <= &2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> &1 + x <= &2`) THEN
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(&1 + eta pow 2) /\ log(&1 + eta pow 2) <= &1` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `eta pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_LE THEN REWRITE_TAC[REAL_LE_POW_2]; ASM_REAL_ARITH_TAC]];
    REAL_ARITH_TAC]);;

(* Arithmetic pieces of the pointwise analysis.                              *)
let NS_T46P410C_U_ALG = prove
 (`!g c ep u tau r.
     abs(g - c) <= ep /\ abs u <= &2 * tau /\ &0 <= r /\ r <= &1 /\
     ep <= &1 / &100 /\ tau <= &1 / &100
     ==> abs((g + r * (c - g) + u) - c) <= &1 / &20`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs((&1 - r) * (g - c)) <= ep` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    MAP_EVERY UNDISCH_TAC [`abs u <= &2 * tau`; `ep <= &1 / &100`; `tau <= &1 / &100`] THEN
    REAL_ARITH_TAC]);;

let NS_T46P410C_A_BOUND = prove
 (`!r lf l Ks B Ts. abs r <= Ks /\ abs lf <= &1 /\ abs l <= B /\ &0 < Ks /\ &0 < B /\
                    &40 * Ks * (B + &1) <= Ts
                    ==> abs(r / Ts * (lf - l)) <= &1 / &40`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Ts` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&40 * Ks * (B + &1)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(Ks / Ts) * (B + &1)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_DIV] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ];
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ARITH `a / b * c = (a * c) / b`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410C_LX_ALG = prove
 (`!X A. ~(X = &0) /\ abs A <= &1 / &40 ==> abs(X * ((A - &2 / &5) / X) + &2 / &5) <= &1 / &40`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_DIV_LMUL] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410C_SMALL_POS = prove
 (`!x. abs x <= &1 / &1000 ==> &0 < &1 + x`,
  REAL_ARITH_TAC);;

(* The gradient term: -Hc F_eta / F >= -1/50.                                 *)
let NS_T46P410C_HC_ALG = prove
 (`!E phi phE Hc s lp lfp dl.
     &0 < E /\ abs phi <= &1 / &1000 /\ abs phE <= &1 / &1000 /\ abs Hc <= &5 /\
     &0 <= s /\ s <= &1 /\ &0 < dl /\ dl <= &1 / &100 /\
     (s < &1 ==> --dl <= --(Hc * lp)) /\ --(&1 / &3200) <= --(Hc * lfp)
     ==> --(&1 / &50) <= --(Hc * (E * (((&1 - s) * lp + s * lfp) * (&1 + phi) + phE)) /
                                 (E * (&1 + phi)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &1 + phi` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Hc * (E * (((&1 - s) * lp + s * lfp) * (&1 + phi) + phE)) / (E * (&1 + phi)) =
                (&1 - s) * (Hc * lp) + s * (Hc * lfp) + Hc * phE / (&1 + phi)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < E` THEN UNDISCH_TAC `&0 < &1 + phi` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - s) * (Hc * lp) <= (&1 - s) * dl` ASSUME_TAC THENL
   [ASM_CASES_TAC `s < &1` THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `s = &1` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `s * (Hc * lfp) <= s * (&1 / &3200)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(Hc * phE / (&1 + phi)) <= &5 * (&1 / &999)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - s) * dl <= &1 * dl` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`(&1 - s) * dl <= &1 * dl`; `(&1 - s) * (Hc * lp) <= (&1 - s) * dl`;
                         `s * (Hc * lfp) <= s * (&1 / &3200)`;
                         `abs(Hc * phE / (&1 + phi)) <= &5 * (&1 / &999)`;
                         `&0 <= s`; `s <= &1`; `dl <= &1 / &100`] THEN
  REAL_ARITH_TAC);;

let NS_T46P410C_PT_PACK = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe XR
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb W X eta.
     p410c_ctx h Pstar ep dl B C Ts Ks Fp U V Xe /\ XR = &110 * (C * Pstar) pow 10 /\
     p410c_coef tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' /\ p410c_kb Pstar Kb /\
     tau <= &1 / &100 /\ &3 * tau * Kb <= &1 / &1000 /\
     open W /\ ns_bp_chalf (&0) SUBSET W /\
     smooth_map_on W (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) /\
     smooth_map_on W (p410c_U2 XR U a1 a2) /\
     &110 < X /\ abs eta <= &1
     ==> &0 < ns_pv (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) X eta /\
         &11 / &20 <= ns_profl (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) X eta /\
         ns_profl (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) X eta <= &13 / &20 /\
         abs(ns_pv (p410c_U2 XR U a1 a2) X eta - &4 * eta) <= &1 / &20 /\
         abs(ns_peta (p410c_U2 XR U a1 a2) X eta - &4) <= &1 / &20 /\
         --(&1 / &50) <= --(ns_profHc h (p410c_U2 XR U a1 a2) X eta *
                            ns_peta (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) X eta /
                            ns_pv (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) X eta) /\
         (X < XR / &2000 ==> ns_pX (p410c_U2 XR U a1 a2) X eta = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&110 * exp Ts <= XR / &4000` ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
    ASM_REWRITE_TAC[p410c_ctx] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < XR` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &110`] THEN
    MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN
    UNDISCH_TAC `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
    REWRITE_TAC[p410c_ctx] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `XR = &110 * (C * Pstar) pow 10` THEN DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC `F2 = p410c_F2 C Ts Pstar XR (Fp:real^2->real^1) y1 y2 y3` THEN
  ABBREV_TAC `U2 = p410c_U2 XR (U:real^2->real^1) a1 a2` THEN
  UNDISCH_TAC `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
  REWRITE_TAC[p410c_ctx; p410c_exitV] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `ns_bp_ps1m`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `p410c_coef tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3'`) THEN
  REWRITE_TAC[p410c_coef] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `tau:real`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[&110; eta]:real^2 IN V /\ vector[X; eta]:real^2 IN W` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      can (find_term (aconv `ns_bp_chalf`)) (concl th))) THEN
    REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv (Fp:real^2->real^1) (&110) eta` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  (* the formulas *)
  MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `XR:real`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                `a1:real->real`; `a2:real->real`; `vector[X; eta]:real^2`] NS_T46P410C_F2_RIGHT) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `XR:real`; `Fp:real^2->real^1`;
                `y1:real->real`; `y2:real->real`; `y3:real->real`; `W:real^2->bool`;
                `X:real`; `eta:real`] NS_T46P410C_F2_PX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&1 <= C` THEN REAL_ARITH_TAC;
                  ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `XR:real`; `Fp:real^2->real^1`;
                `y1:real->real`; `y2:real->real`; `y3:real->real`;
                `(y1':real->real) eta`; `(y2':real->real) eta`; `(y3':real->real) eta`;
                `V:real^2->bool`; `W:real^2->bool`; `X:real`; `eta:real`] NS_T46P410C_F2_PETA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&1 <= C` THEN REAL_ARITH_TAC;
                  ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(SPECL [`XR:real`; `U:real^2->real^1`; `a1:real->real`; `a2:real->real`;
                `W:real^2->bool`; `X:real`; `eta:real`] NS_T46P410C_U2_PX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`XR:real`; `U:real^2->real^1`; `a1:real->real`; `a2:real->real`;
                `(a1':real->real) eta`; `(a2':real->real) eta`;
                `V:real^2->bool`; `W:real^2->bool`; `X:real`; `eta:real`] NS_T46P410C_U2_PETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`tau:real`; `O2:real^1->bool`; `a1:real->real`; `a2:real->real`;
                `y1:real->real`; `y2:real->real`; `y3:real->real`; `a1':real->real`;
                `a2':real->real`; `y1':real->real`; `y2':real->real`; `y3':real->real`;
                `Pstar:real`; `Kb:real`; `XR:real`; `X:real`; `eta:real`] NS_T46P410C_BUMP_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_pv F2 X eta = exp(p410c_Lam C Ts (Fp:real^2->real^1) X eta) /
                                 (C * sqrt(&2 * &110)) *
                                 (&1 + p410c_phi Pstar XR y1 y2 y3 X eta)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pv; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < exp(p410c_Lam C Ts (Fp:real^2->real^1) X eta) / (C * sqrt(&2 * &110))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[NS_T46P410C_SQRT220] THEN
    UNDISCH_TAC `&1 <= C` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `E = exp(p410c_Lam C Ts (Fp:real^2->real^1) X eta) / (C * sqrt(&2 * &110))` THEN
  ABBREV_TAC `phi = p410c_phi Pstar XR y1 y2 y3 X eta` THEN
  SUBGOAL_THEN `abs phi <= &1 / &1000` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * tau * Kb` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv F2 X eta` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[NS_T46P410C_SMALL_POS];
    ALL_TAC] THEN
  (* U2 close to 4 eta in C^1 *)
  SUBGOAL_THEN `abs(p410c_G (U:real^2->real^1) eta - &4 * eta) <= ep /\
                abs(ns_peta U (&110) eta - &4) <= ep` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[p410c_G; GSYM ns_pv]; ALL_TAC] THEN
  MP_TAC(SPECL [`XR:real`; `X:real`] NS_T46P410C_RHO_BOUNDS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(ns_pv U2 X eta - &4 * eta) <= &1 / &20 /\ abs(ns_peta U2 X eta - &4) <= &1 / &20`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pv; LIFT_DROP] THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46P410C_U_ALG THEN
    MAP_EVERY EXISTS_TAC [`ep:real`; `tau:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* l lower and upper bounds *)
    REWRITE_TAC[ns_profl] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`E:real`; `phi:real`;
      `(p410c_rd smooth_step (log(X / &110) / Ts) / Ts * (p410c_lf (eta:real) - p410c_ell C (Fp:real^2->real^1) eta) - &2 / &5) / X`;
      `((y1:real->real) eta * p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 3 1) (X / XR) +
        (y2:real->real) eta * p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 4 1) (X / XR) +
        (y3:real->real) eta * p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 5 1) (X / XR)) / XR`;
      `X:real`] NS_T46P410C_ALG_L) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `abs phi <= &1 / &1000` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * tau * Kb / &400` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&3 * tau * Kb <= &1 / &1000` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46P410C_LX_ALG THEN
      CONJ_TAC THENL [UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46P410C_A_BOUND THEN MAP_EVERY EXISTS_TAC [`Ks:real`; `B:real`] THEN
      ASM_SIMP_TAC[NS_T46P410C_LF_BOUNDS] THEN ASM_REWRITE_TAC[p410c_ell]];
    REWRITE_TAC[ns_profl] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`E:real`; `phi:real`;
      `(p410c_rd smooth_step (log(X / &110) / Ts) / Ts * (p410c_lf (eta:real) - p410c_ell C (Fp:real^2->real^1) eta) - &2 / &5) / X`;
      `((y1:real->real) eta * p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 3 1) (X / XR) +
        (y2:real->real) eta * p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 4 1) (X / XR) +
        (y3:real->real) eta * p410c_rd (ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 5 1) (X / XR)) / XR`;
      `X:real`] NS_T46P410C_ALG_L) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `abs phi <= &1 / &1000` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * tau * Kb / &400` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&3 * tau * Kb <= &1 / &1000` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46P410C_LX_ALG THEN
      CONJ_TAC THENL [UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46P410C_A_BOUND THEN MAP_EVERY EXISTS_TAC [`Ks:real`; `B:real`] THEN
      ASM_SIMP_TAC[NS_T46P410C_LF_BOUNDS] THEN ASM_REWRITE_TAC[p410c_ell]];
    (* the gradient term *)
    MATCH_MP_TAC NS_T46P410C_HC_ALG THEN EXISTS_TAC `dl:real` THEN
    ASM_REWRITE_TAC[SMOOTH_STEP_BOUNDS] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * tau * Kb` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ns_profHc] THEN
      MATCH_MP_TAC(REAL_ARITH `abs a <= &1 / &2 /\ abs b <= &9 / &2 ==> abs(a + b) <= &5`) THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `&1 / &2 = &1 / &2 * &1`] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
        UNDISCH_TAC `&0 < h` THEN UNDISCH_TAC `h < &1 / &100` THEN REAL_ARITH_TAC;
        GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `&9 / &2 = &1 * &9 / &2`] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
         [REWRITE_TAC[ns_dd] THEN
          SUBGOAL_THEN `eta pow 2 <= &1` MP_TAC THENL
           [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
            ASM_REWRITE_TAC[REAL_ABS_POS];
            MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
          MAP_EVERY UNDISCH_TAC [`abs(ns_pv U2 X eta - &4 * eta) <= &1 / &20`;
                                 `abs eta <= &1`] THEN REAL_ARITH_TAC]];
      (* s < 1: U2 = U(110) there *)
      DISCH_TAC THEN
      SUBGOAL_THEN `X < &110 * exp Ts` ASSUME_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `~(&110 * exp Ts <= X) ==> X < &110 * exp Ts`) THEN DISCH_TAC THEN
        UNDISCH_TAC `smooth_step(log(X / &110) / Ts) < &1` THEN REWRITE_TAC[REAL_NOT_LT] THEN
        MATCH_MP_TAC(REAL_ARITH `x = &1 ==> &1 <= x`) THEN MATCH_MP_TAC SMOOTH_STEP_1 THEN
        SUBGOAL_THEN `&0 < Ts` ASSUME_TAC THENL
         [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&40 * Ks * (B + &1)` THEN
          ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
          MAP_EVERY UNDISCH_TAC [`&0 < Ks`; `&0 < B`] THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN
        SUBGOAL_THEN `&0 < exp Ts /\ &0 < X / &110` STRIP_ASSUME_TAC THENL
         [REWRITE_TAC[REAL_EXP_POS_LT] THEN MATCH_MP_TAC REAL_LT_DIV THEN
          UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        ASM_SIMP_TAC[LOG_MONO_LE; REAL_LE_RDIV_EQ; REAL_ARITH `&0 < &110`] THEN
        UNDISCH_TAC `&110 * exp Ts <= X` THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `p410c_rho XR X = &0 /\ p410c_ub XR a1 a2 X eta = &0` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC NS_T46P410C_RHO_ZERO THEN ASM_REWRITE_TAC[] THEN
          MAP_EVERY UNDISCH_TAC [`X < &110 * exp Ts`; `&110 * exp Ts <= XR / &4000`; `&0 < XR`] THEN
          REAL_ARITH_TAC;
          MATCH_MP_TAC NS_T46P410C_UB_ZERO THEN ASM_REWRITE_TAC[NS_T46P410C_Y01] THEN
          MAP_EVERY UNDISCH_TAC [`X < &110 * exp Ts`; `&110 * exp Ts <= XR / &4000`; `&0 < XR`] THEN
          REAL_ARITH_TAC];
        ALL_TAC] THEN
      UNDISCH_TAC `--dl <= --(((&1 / &2 - h) * eta + ns_dd eta * ns_pv (U:real^2->real^1) (&110) eta) *
                               ns_peta (Fp:real^2->real^1) (&110) eta / ns_pv Fp (&110) eta)` THEN
      ASM_REWRITE_TAC[ns_profHc; ns_pv; LIFT_DROP; p410c_G; REAL_MUL_LZERO; REAL_ADD_RID] THEN
      REWRITE_TAC[REAL_MUL_ASSOC];
      (* the f-gradient part *)
      MP_TAC(SPECL [`&1 / &2 - h`; `ns_dd eta`; `eta:real`; `ns_pv U2 X eta - &4 * eta`; `&1 / &20`]
                   NS_T46P410C_ALG_HC) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[ns_dd] THEN REPEAT CONJ_TAC THENL
         [UNDISCH_TAC `h < &1 / &100` THEN REAL_ARITH_TAC;
          MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> &0 <= &1 - x`) THEN
          ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
          ASM_REWRITE_TAC[REAL_ABS_POS];
          MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `a = b /\ c = d ==> c <= a ==> d <= b`) THEN CONJ_TAC THENL
       [REWRITE_TAC[ns_profHc] THEN
        SUBGOAL_THEN `~(&1 + eta pow 2 = &0)` MP_TAC THENL
         [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
        CONV_TAC REAL_RAT_REDUCE_CONV]];
    (* bs = 0 below XR / 2000 *)
    DISCH_TAC THEN
    SUBGOAL_THEN `p410c_rd smooth_step (&2000 * X / XR - &1) = &0` SUBST1_TAC THENL
     [MP_TAC NS_T46P410C_SS_RD THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN DISJ1_TAC THEN
      SUBGOAL_THEN `X / XR < &1 / &2000` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN UNDISCH_TAC `X < XR / &2000` THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `!k. 1 <= k /\ k <= 5 ==> p410c_rd (ns_bp_rb p410c_Y0 p410c_Y1 k) (X / XR) = &0`
    (fun th -> SIMP_TAC[th; ARITH]) THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ns_bp_rb p410c_Y0 p410c_Y1 k = ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) k 1`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; NS_T46P410C_RB_KER]; ALL_TAC] THEN
      MP_TAC(SPECL [`&1`; `&0`; `k:num`] NS_T46P410C_KER_RD) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN DISJ1_TAC THEN
      MP_TAC(SPEC `k:num` NS_T46P410C_LAYOUT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `X / XR < &1 / &2000` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN UNDISCH_TAC `X < XR / &2000` THEN REAL_ARITH_TAC;
        MP_TAC NS_T46P410C_Y01 THEN UNDISCH_TAC `p410c_Y0 < ns_bp_rlo p410c_Y0 p410c_Y1 k` THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    REAL_ARITH_TAC]);;

(* F_eta / F for F = E (1 + phi) with E_eta / E = (1 - s) lp + s lfp.       *)
let NS_T46P410C_FETA_ALG = prove
 (`!E phi phE s lp lfp B.
     &0 < E /\ abs phi <= &1 / &1000 /\ abs phE <= &1 / &1000 /\ &0 <= s /\ s <= &1 /\
     abs lp <= B /\ abs lfp <= &1
     ==> abs((E * (((&1 - s) * lp + s * lfp) * (&1 + phi) + phE)) / (E * (&1 + phi))) <=
         (&1 - s) * B + s + &1 / &400`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &1 + phi` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(E * (((&1 - s) * lp + s * lfp) * (&1 + phi) + phE)) / (E * (&1 + phi)) =
                ((&1 - s) * lp + s * lfp) + phE / (&1 + phi)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < E` THEN UNDISCH_TAC `&0 < &1 + phi` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `abs((&1 - s) * lp) <= (&1 - s) * B /\ abs(s * lfp) <= s * &1 /\
                abs(phE / (&1 + phi)) <= &1 / &400` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
      ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let NS_T46P410C_PT_PACK2 = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe XR
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb W X eta.
     p410c_ctx h Pstar ep dl B C Ts Ks Fp U V Xe /\ XR = &110 * (C * Pstar) pow 10 /\
     p410c_coef tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' /\ p410c_kb Pstar Kb /\
     tau <= &1 / &100 /\ &3 * tau * Kb <= &1 / &1000 /\
     open W /\ ns_bp_chalf (&0) SUBSET W /\
     smooth_map_on W (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) /\
     smooth_map_on W (p410c_U2 XR U a1 a2) /\
     &110 < X /\ abs eta <= &1
     ==> ns_pv (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) X eta =
           exp(p410c_Lam C Ts Fp X eta) / (C * sqrt(&2 * &110)) *
           (&1 + p410c_phi Pstar XR y1 y2 y3 X eta) /\
         abs(p410c_phi Pstar XR y1 y2 y3 X eta) <= &1 / &1000 /\
         abs(ns_peta (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) X eta /
             ns_pv (p410c_F2 C Ts Pstar XR Fp y1 y2 y3) X eta) <=
           (&1 - smooth_step(log(X / &110) / Ts)) * B + smooth_step(log(X / &110) / Ts) + &1 / &400 /\
         X * abs(ns_pX (p410c_U2 XR U a1 a2) X eta) <= &2 * Ks * ep + tau * Kb / &200 /\
         abs(ns_pv (p410c_U2 XR U a1 a2) X eta) <= &41 / &10 /\
         abs(ns_peta (p410c_U2 XR U a1 a2) X eta) <= &41 / &10`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&110 * exp Ts <= XR / &4000` ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
    ASM_REWRITE_TAC[p410c_ctx] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < XR` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &110`] THEN
    MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN
    UNDISCH_TAC `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
    REWRITE_TAC[p410c_ctx] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `XR = &110 * (C * Pstar) pow 10` THEN DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC `F2 = p410c_F2 C Ts Pstar XR (Fp:real^2->real^1) y1 y2 y3` THEN
  ABBREV_TAC `U2 = p410c_U2 XR (U:real^2->real^1) a1 a2` THEN
  UNDISCH_TAC `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
  REWRITE_TAC[p410c_ctx; p410c_exitV] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `ns_bp_ps1m`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `p410c_coef tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3'`) THEN
  REWRITE_TAC[p410c_coef] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `tau:real`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[&110; eta]:real^2 IN V /\ vector[X; eta]:real^2 IN W` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      can (find_term (aconv `ns_bp_chalf`)) (concl th))) THEN
    REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv (Fp:real^2->real^1) (&110) eta` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  (* the formulas *)
  MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `XR:real`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                `a1:real->real`; `a2:real->real`; `vector[X; eta]:real^2`] NS_T46P410C_F2_RIGHT) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `XR:real`; `Fp:real^2->real^1`;
                `y1:real->real`; `y2:real->real`; `y3:real->real`; `W:real^2->bool`;
                `X:real`; `eta:real`] NS_T46P410C_F2_PX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&1 <= C` THEN REAL_ARITH_TAC;
                  ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `XR:real`; `Fp:real^2->real^1`;
                `y1:real->real`; `y2:real->real`; `y3:real->real`;
                `(y1':real->real) eta`; `(y2':real->real) eta`; `(y3':real->real) eta`;
                `V:real^2->bool`; `W:real^2->bool`; `X:real`; `eta:real`] NS_T46P410C_F2_PETA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&1 <= C` THEN REAL_ARITH_TAC;
                  ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(SPECL [`XR:real`; `U:real^2->real^1`; `a1:real->real`; `a2:real->real`;
                `W:real^2->bool`; `X:real`; `eta:real`] NS_T46P410C_U2_PX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`XR:real`; `U:real^2->real^1`; `a1:real->real`; `a2:real->real`;
                `(a1':real->real) eta`; `(a2':real->real) eta`;
                `V:real^2->bool`; `W:real^2->bool`; `X:real`; `eta:real`] NS_T46P410C_U2_PETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`tau:real`; `O2:real^1->bool`; `a1:real->real`; `a2:real->real`;
                `y1:real->real`; `y2:real->real`; `y3:real->real`; `a1':real->real`;
                `a2':real->real`; `y1':real->real`; `y2':real->real`; `y3':real->real`;
                `Pstar:real`; `Kb:real`; `XR:real`; `X:real`; `eta:real`] NS_T46P410C_BUMP_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < exp(p410c_Lam C Ts (Fp:real^2->real^1) X eta) / (C * sqrt(&2 * &110))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[NS_T46P410C_SQRT220] THEN
    UNDISCH_TAC `&1 <= C` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `E = exp(p410c_Lam C Ts (Fp:real^2->real^1) X eta) / (C * sqrt(&2 * &110))` THEN
  ABBREV_TAC `phi = p410c_phi Pstar XR y1 y2 y3 X eta` THEN
  SUBGOAL_THEN `ns_pv F2 X eta = E * (&1 + phi)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pv; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `abs phi <= &1 / &1000` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * tau * Kb` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(p410c_G (U:real^2->real^1) eta - &4 * eta) <= ep /\
                abs(ns_peta U (&110) eta - &4) <= ep` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[p410c_G; GSYM ns_pv]; ALL_TAC] THEN
  MP_TAC(SPECL [`XR:real`; `X:real`] NS_T46P410C_RHO_BOUNDS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(ns_pv U2 X eta - &4 * eta) <= &1 / &20 /\ abs(ns_peta U2 X eta - &4) <= &1 / &20`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pv; LIFT_DROP] THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46P410C_U_ALG THEN
    MAP_EVERY EXISTS_TAC [`ep:real`; `tau:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= smooth_step(log(X / &110) / Ts) /\ smooth_step(log(X / &110) / Ts) <= &1`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[SMOOTH_STEP_BOUNDS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    (* F_eta / F *)
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `s = smooth_step(log(X / &110) / Ts)` THEN
    ABBREV_TAC `phE = (y1':real->real) eta *
       ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 3 1 (X / XR) +
       (y2':real->real) eta * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 4 1 (X / XR) +
       (y3':real->real) eta * ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) 5 1 (X / XR)` THEN
    ABBREV_TAC `lp = ns_peta (Fp:real^2->real^1) (&110) eta / ns_pv Fp (&110) eta` THEN
    SUBGOAL_THEN `abs phE <= &1 / &1000 /\ abs lp <= B /\ abs(--(&2 * eta) / (&1 + eta pow 2)) <= &1`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * tau * Kb` THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "lp" THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `&0 < &1 + eta pow 2` ASSUME_TAC THENL
         [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
        REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL; REAL_ABS_NUM] THEN
        MP_TAC(SPEC `abs eta - &1` REAL_LE_POW_2) THEN MP_TAC(SPEC `eta:real` REAL_POW2_ABS) THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410C_FETA_ALG THEN ASM_REWRITE_TAC[];
    (* X U_X *)
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `abs(X * a) <= p /\ abs(X * b) <= q /\ &0 <= X ==> X * abs(a + b) <= p + q`) THEN
    REPEAT CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * tau * Kb / &400` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC] THEN
    ASM_CASES_TAC `&0 <= &2000 * X / XR - &1 /\ &2000 * X / XR - &1 <= &1` THENL
     [POP_ASSUM STRIP_ASSUME_TAC;
      SUBGOAL_THEN `p410c_rd smooth_step (&2000 * X / XR - &1) = &0` SUBST1_TAC THENL
       [MP_TAC NS_T46P410C_SS_RD THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
        UNDISCH_TAC `~(&0 <= &2000 * X / XR - &1 /\ &2000 * X / XR - &1 <= &1)` THEN REAL_ARITH_TAC;
        REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ABS_0] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
        FIRST_ASSUM ACCEPT_TAC]] THEN
    SUBGOAL_THEN `X * &2000 / XR <= &2 /\ &0 <= X * &2000 / XR` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `&2000 * X / XR - &1 <= &1` THEN
        SUBGOAL_THEN `X * &2000 / XR = &2000 * X / XR` SUBST1_TAC THENL
         [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_DIV THEN UNDISCH_TAC `&0 < XR` THEN REAL_ARITH_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(&4 * eta - p410c_G (U:real^2->real^1) eta) <= ep` ASSUME_TAC THENL
     [UNDISCH_TAC `abs(p410c_G (U:real^2->real^1) eta - &4 * eta) <= ep` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `X * r * a * b = r * (X * a) * b`] THEN
    SUBGOAL_THEN `abs X = X /\ abs(&2000 / XR) = &2000 / XR` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_REFL] THEN CONJ_TAC THENL
       [UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_DIV THEN UNDISCH_TAC `&0 < XR` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Ks * &2 * ep` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      REAL_ARITH_TAC];
    MAP_EVERY UNDISCH_TAC [`abs(ns_pv U2 X eta - &4 * eta) <= &1 / &20`; `abs eta <= &1`] THEN
    REAL_ARITH_TAC;
    UNDISCH_TAC `abs(ns_peta U2 X eta - &4) <= &1 / &20` THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f12: the exit radius Xi = 110.  The exit profile is the power   *)
(* law F ~ X^(-2/5), U = U(110) near 110, so a = 4/5, bs = 0 there; the     *)
(* continuation has the same moment form at 110 (closed-region locality).   *)
(* ========================================================================= *)

(* A ball around a point of an open set of the plane contains a horizontal   *)
(* segment through it.                                                        *)
let NS_T46P410C_OPEN_HSEG = prove
 (`!V X eta. open V /\ vector[X; eta]:real^2 IN V
             ==> ?r. &0 < r /\ !t. abs(t - X) < r ==> vector[t; eta]:real^2 IN V`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `vector[X; eta]:real^2` o REWRITE_RULE[open_def]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[dist; NORM_LT_SQUARE; DOT_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_ADD_RID; REAL_POW_2] THEN
  REWRITE_TAC[GSYM REAL_POW_2] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
  MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH; REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC);;

(* The exit profile at 110: F_X = -(2/5) F / 110 and U_X = 0.                 *)
let NS_T46P410C_EXIT_PX = prove
 (`!h ep dl B C (Fp:real^2->real^1) (U:real^2->real^1) V Xe eta.
     p410c_exitV h ep dl B C Fp U V Xe /\ abs eta <= &1
     ==> ns_pX Fp (&110) eta = --(&2 / &5) * ns_pv Fp (&110) eta / &110 /\
         ns_pX U (&110) eta = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410c_exitV] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[&110; eta]:real^2 IN V` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      can (find_term (aconv `ns_bp_chalf`)) (concl th))) THEN
    REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`V:real^2->bool`; `&110`; `eta:real`] NS_T46P410C_OPEN_HSEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!t. abs(t - &110) < min r0 (&110 - Xe)
                    ==> vector[t; eta]:real^2 IN V /\ Xe <= t /\ &0 < t` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < min r0 (&110 - Xe)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_T46P410C_PX_LINE THEN EXISTS_TAC `V:real^2->bool` THENL
   [EXISTS_TAC `\t. (t / &110) rpow (--(&2 / &5)) * ns_pv (Fp:real^2->real^1) (&110) eta`;
    EXISTS_TAC `\t:real. ns_pv (U:real^2->real^1) (&110) eta`] THEN
  EXISTS_TAC `min r0 (&110 - Xe)` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `min r0 (&110 - Xe)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[t; eta]:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `rpow`)) (concl th))) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN REWRITE_TAC[ns_pv] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[DROP_CMUL];
    ALL_TAC;
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `min r0 (&110 - Xe)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[t; eta]:real^2` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `rpow`)) (concl th))) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN REWRITE_TAC[ns_pv] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[];
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]] THEN
  MP_TAC(DISCH_ALL(NS_T46P410C_RDERIV []
    `\t. (t / &110) rpow (--(&2 / &5)) * ns_pv (Fp:real^2->real^1) (&110) eta` `&110`)) THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[RPOW_ONE] THEN
  MATCH_MP_TAC NS_T46P410C_DERIV_EQ THEN REAL_ARITH_TAC);;

(* The relaxed cone and Sq at Xi for the exit profile.                       *)
let NS_T46P410C_EXIT_AT110 = prove
 (`!h ep dl B C (Fp:real^2->real^1) (U:real^2->real^1) V Xe (Pi0:real->real) eta.
     p410c_exitV h ep dl B C Fp U V Xe /\ abs eta <= &1 /\
     &0 < h /\ h < &1 / &100 /\ ep <= &1 / &100 /\ dl <= &1 / &100
     ==> ns_bp_relm h Fp U (ns_bp_press Pi0 Fp) (&110) eta /\
         &13 / &10 <= p410c_Sqm h Fp U (&110) eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `eta:real`] NS_T46P410C_EXIT_PX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `p410c_exitV h ep dl B C (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
  REWRITE_TAC[p410c_exitV] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `ns_bp_ps1m`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_pv (Fp:real^2->real^1) (&110) eta` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_profa (Fp:real^2->real^1) (&110) eta = &4 / &5 /\
                ns_profbs Fp (U:real^2->real^1) (&110) eta = &0 /\
                ns_profl Fp (&110) eta = &3 / &5` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_profa; ns_profbs; ns_profl; REAL_MUL_RZERO; real_div; REAL_MUL_LZERO] THEN
    UNDISCH_TAC `&0 < ns_pv (Fp:real^2->real^1) (&110) eta` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_bp_relm] THEN MATCH_MP_TAC NS_T46P410C_CONE_ALG THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID];
    ALL_TAC] THEN
  REWRITE_TAC[p410c_Sqm] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_profHc] THEN
  ABBREV_TAC `g = ns_pv (U:real^2->real^1) (&110) eta` THEN
  SUBGOAL_THEN `abs(h * (&1 - &2 * eta * g)) <= &1 / &100 * (&1 + &2 * (&4 + &1 / &100))`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `abs(eta * g) <= a ==> abs(&1 - &2 * eta * g) <= &1 + &2 * a`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&27 / &10 * &3 / &5 <= --(ns_bp_Wm h U (&110) eta * &3 / &5)` MP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `w <= --(&27 / &10) ==> &27 / &10 * &3 / &5 <= --(w * &3 / &5)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`abs(h * (&1 - &2 * eta * g)) <= &1 / &100 * (&1 + &2 * (&4 + &1 / &100))`;
    `--dl <= --(((&1 / &2 - h) * eta + ns_dd eta * g) *
                 ns_peta (Fp:real^2->real^1) (&110) eta / ns_pv Fp (&110) eta)`;
    `dl <= &1 / &100`] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN REAL_ARITH_TAC);;

(* Equality of eta-derivatives of moment maps agreeing on [0, c] x [-1, 1]. *)
let NS_T46P410C_DETA_CLOSED = prove
 (`!m1 m2:real->real->real c X eta V.
     (!x e. &0 <= x /\ x <= c /\ abs e <= &1 ==> m1 x e = m2 x e) /\
     &0 < X /\ X <= c /\ abs eta <= &1 /\ open V /\ vector[X;eta] IN V /\
     smooth_map_on V (ns_bp_mmap m1) /\ smooth_map_on V (ns_bp_mmap m2)
     ==> ns_bp_deta m1 X eta = ns_bp_deta m2 X eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_deta] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_T46P410C_PD_BOX_AGREE THEN
  MAP_EVERY EXISTS_TAC [`vector[X / &2; -- &1]:real^2`; `vector[X; &1]:real^2`] THEN
  ASM_REWRITE_TAC[NS_T46P410C_IN_BOX2; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THENL
   [X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN REWRITE_TAC[ns_bp_mmap] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* The moment form at Xi = 110 is determined by the pair on X <= 110.        *)
let NS_T46P410C_TRANSFER110 = prove
 (`!h (Pi0:real->real) (F1:real^2->real^1) (U1:real^2->real^1) (F2:real^2->real^1)
    (U2:real^2->real^1) Bx eta.
     (!w:real^2. w$1 <= &110 ==> F1 w = F2 w /\ U1 w = U2 w) /\
     open Bx /\ ns_bp_star Bx /\ vector[&110; eta] IN Bx /\ abs eta <= &1 /\
     smooth_map_on Bx F1 /\ smooth_map_on Bx U1 /\ smooth_map_on Bx F2 /\ smooth_map_on Bx U2 /\
     smooth_map_on Bx (\w:real^2. lift(Pi0(w$2)))
     ==> (ns_bp_relm h F1 U1 (ns_bp_press Pi0 F1) (&110) eta <=>
          ns_bp_relm h F2 U2 (ns_bp_press Pi0 F2) (&110) eta) /\
         ns_bp_ps1m h F1 U1 (&110) eta = ns_bp_ps1m h F2 U2 (&110) eta /\
         ns_bp_Wm h U1 (&110) eta = ns_bp_Wm h U2 (&110) eta /\
         p410c_Sqm h F1 U1 (&110) eta = p410c_Sqm h F2 U2 (&110) eta /\
         ns_pv F1 (&110) eta = ns_pv F2 (&110) eta /\
         ns_profl F1 (&110) eta = ns_profl F2 (&110) eta /\
         ns_pv U1 (&110) eta = ns_pv U2 (&110) eta /\
         ns_peta U1 (&110) eta = ns_peta U2 (&110) eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `V' = Bx INTER {w:real^2 | &0 < w$1}` THEN
  SUBGOAL_THEN `open (V':real^2->bool) /\ vector[&110; eta]:real^2 IN V'` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V'" THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `F1:real^2->real^1`; `U1:real^2->real^1`]
                NS_T46P410C_MOM_SMOOTH_DETA) THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `F2:real^2->real^1`; `U2:real^2->real^1`]
                NS_T46P410C_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on V' (F1:real^2->real^1) /\ smooth_map_on V' (U1:real^2->real^1) /\
                smooth_map_on V' (F2:real^2->real^1) /\ smooth_map_on V' (U2:real^2->real^1) /\
                smooth_map_on V' (\w:real^2. lift(Pi0(w$2)))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Bx:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "V'" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. &0 <= w$1 /\ w$1 <= &110 /\ abs(w$2) <= &1
                           ==> (F1:real^2->real^1) w = F2 w /\ (U1:real^2->real^1) w = U2 w`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `F1:real^2->real^1`; `U1:real^2->real^1`; `F2:real^2->real^1`;
                 `U2:real^2->real^1`; `Pi0:real->real`; `&110`; `&110`; `eta:real`; `V':real^2->bool`]
                NS_T46P410C_LOCAL_MOMENT_FORM_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `!g:real^2->real^1. smooth_map_on V' g ==> g differentiable (at (vector[&110;eta]))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `V':real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`F1:real^2->real^1`; `F2:real^2->real^1`; `&110`; `&110`; `eta:real`]
                NS_T46P410C_LOCAL_PV_CLOSED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `&110`; `&110`; `eta:real`]
                NS_T46P410C_LOCAL_PV_CLOSED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_bp_deta (ns_momM (U1:real^2->real^1)) (&110) eta =
                ns_bp_deta (ns_momM (U2:real^2->real^1)) (&110) eta` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410C_DETA_CLOSED THEN
    MAP_EVERY EXISTS_TAC [`&110`; `V':real^2->bool`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_momM] THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    REWRITE_TAC[ns_pv] THEN AP_TERM_TAC THEN
    MP_TAC(SPEC `vector[t;e]:real^2` (ASSUME `!w:real^2. w$1 <= &110 ==> (F1:real^2->real^1) w = F2 w /\ (U1:real^2->real^1) w = U2 w`)) THEN
    REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_bp_relm; ns_bp_Wm; p410c_Sqm; ns_profl; ns_profHc]);;

(* ========================================================================= *)
(* Fragment f13: the setup of the cone argument (one star box on which every *)
(* map is smooth) and the global bounds W <= -27/10, Sq >= 13/10, p1 > 2 on *)
(* [110, R]; the relaxed cone where bs = 0 (X < XR / 2000).                  *)
(* ========================================================================= *)

let p410c_setup = new_definition
 `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
              tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R <=>
   p410c_ctx h Pstar ep dl B C Ts Ks Fp U V Xe /\
   p410c_coef tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' /\ p410c_kb Pstar Kb /\
   tau <= &1 / &100 /\ &3 * tau * Kb <= &1 / &1000 /\
   open W /\ ns_bp_chalf (&0) SUBSET W /\
   smooth_map_on W (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) /\
   smooth_map_on W (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) /\
   open Bx /\ ns_bp_star Bx /\ ns_bp_cstrip (&0) R SUBSET Bx /\ Bx SUBSET V /\ Bx SUBSET W /\
   &111 <= R /\ smooth_map_on Bx (\w:real^2. lift(Pi0(w$2)))`;;

let NS_T46P410C_SETUP_EXISTS = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) O R.
     p410c_ctx h Pstar ep dl B C Ts Ks Fp U V Xe /\
     p410c_coef tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' /\ p410c_kb Pstar Kb /\
     tau <= &1 / &100 /\ &3 * tau * Kb <= &1 / &1000 /\
     open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pi0 o drop) /\
     &111 <= R
     ==> ?W Bx. p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                            tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p410c_setup] THEN
  UNDISCH_TAC `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[p410c_ctx; p410c_exitV] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`C:real`; `Ts:real`; `Pstar:real`; `&110 * (C * Pstar) pow 10`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                 `O2:real^1->bool`; `y1:real->real`; `y2:real->real`; `y3:real->real`;
                 `a1:real->real`; `a2:real->real`] NS_T46P410C_SMOOTH) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `&0 < Ts` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&40 * Ks * (B + &1)` THEN
      ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `p410c_coef tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3'` THEN
    REWRITE_TAC[p410c_coef] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN UNDISCH_TAC `&0 < Ts` THEN
    UNDISCH_TAC `&110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &4000` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:real^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `O:real^1->bool`] NS_T46P410_LIFT_COMP_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `SO = {w:real^2 | lift(w$2) IN O}` THEN
  MP_TAC(ISPECL [`(V INTER W) INTER (SO:real^2->bool)`; `&0`; `R + &1`] NS_T46P410C_HALFSTRIP_BOX) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET_INTER] THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "SO" THEN
      REWRITE_TAC[SUBSET; ns_bp_chalf; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`W:real^2->bool`; `ns_bp_box (&0 - e) (R + &1) (&1 + e)`] THEN
  ASM_REWRITE_TAC[NS_T46P410_BOX_OPEN] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410_BOX_STAR THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; ns_bp_cstrip; ns_bp_box; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ASM SET_TAC[];
    ASM SET_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `SO:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

(* Local value of W: 1 - 2 D eta U - d U_eta <= -27/10 for U close to 4 eta. *)
let NS_T46P410C_W_ALG = prove
 (`!h eta u v. &0 < h /\ h < &1 / &100 /\ abs eta <= &1 /\
               abs(u - &4 * eta) <= &1 / &20 /\ abs(v - &4) <= &1 / &20
               ==> &1 - &2 * (&1 / &2 - h) * eta * u - ns_dd eta * v <= --(&27 / &10)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_dd] THEN
  SUBGOAL_THEN `&0 <= eta pow 2 /\ eta pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  ABBREV_TAC `p = eta * (u - &4 * eta)` THEN
  SUBGOAL_THEN `abs p <= &1 / &20` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(h * p) <= &1 / &2000 /\ h * eta pow 2 <= &1 / &100 /\
                abs((&1 - eta pow 2) * (v - &4)) <= &1 / &20` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &100) * (&1 / &20)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `h * &1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_ABS_MUL] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 - &2 * (&1 / &2 - h) * eta * u - (&1 - eta pow 2) * v =
                --(&3) + &8 * h * eta pow 2 - p + &2 * h * p - (&1 - eta pow 2) * (v - &4)`
  SUBST1_TAC THENL [EXPAND_TAC "p" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`abs p <= &1 / &20`; `abs(h * p) <= &1 / &2000`;
                         `h * eta pow 2 <= &1 / &100`;
                         `abs((&1 - eta pow 2) * (v - &4)) <= &1 / &20`] THEN
  REAL_ARITH_TAC);;

(* Sq >= 13/10 from the pointwise bounds.                                     *)
let NS_T46P410C_SQ_ALG = prove
 (`!h W l eta u g. &0 < h /\ h < &1 / &100 /\ abs eta <= &1 /\ W <= --(&27 / &10) /\
                   &11 / &20 <= l /\ abs(u - &4 * eta) <= &1 / &20 /\ --(&1 / &50) <= g
                   ==> &13 / &10 <= --(W * l) - h * (&1 - &2 * eta * u) + g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&27 / &10 * &11 / &20 <= --(W * l)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[REAL_ARITH `--(W * l) = (--W) * l`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(h * (&1 - &2 * eta * u)) <= &1 / &100 * (&1 + &2 * (&41 / &10))` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `abs(eta * u) <= a ==> abs(&1 - &2 * eta * u) <= &1 + &2 * a`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`&27 / &10 * &11 / &20 <= --(W * l)`;
                         `abs(h * (&1 - &2 * eta * u)) <= &1 / &100 * (&1 + &2 * (&41 / &10))`;
                         `--(&1 / &50) <= g`] THEN
  REAL_ARITH_TAC);;

(* The continued pair at Xi = 110.                                            *)
let NS_T46P410C_AT110_PAIR = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\ abs eta <= &1
     ==> ns_bp_relm h (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                      (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)
                      (ns_bp_press Pi0 (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3))
                      (&110) eta /\
         &2 < ns_bp_ps1m h (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                           (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) (&110) eta /\
         ns_bp_Wm h (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) (&110) eta <= --(&27 / &10) /\
         &13 / &10 <= p410c_Sqm h (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                                  (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) (&110) eta /\
         ns_profl (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) (&110) eta = &3 / &5 /\
         abs(ns_pv (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) (&110) eta - &4 * eta) <= &1 / &20 /\
         abs(ns_peta (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) (&110) eta - &4) <= &1 / &20 /\
         &0 < ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) (&110) eta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410c_setup] THEN STRIP_TAC THEN
  UNDISCH_TAC `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN REWRITE_TAC[p410c_ctx] THEN STRIP_TAC THEN
  ABBREV_TAC `XR = &110 * (C * Pstar) pow 10` THEN
  SUBGOAL_THEN `&0 < XR /\ &110 <= p410c_Y0 * XR` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN
    SUBGOAL_THEN `&0 <= Ts` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&40 * Ks * (B + &1)` THEN
      ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `&110 * exp Ts <= XR / &4000` THEN REWRITE_TAC[NS_T46P410C_Y01] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`;
                 `p410c_F2 C Ts Pstar XR (Fp:real^2->real^1) y1 y2 y3`;
                 `p410c_U2 XR (U:real^2->real^1) a1 a2`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Bx:real^2->bool`; `eta:real`] NS_T46P410C_TRANSFER110) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46P410C_F2_LEFT THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        can (find_term (aconv `ns_bp_cstrip`)) (concl th))) THEN
      REWRITE_TAC[NS_T46P410_IN_CSTRIP] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&111 <= R` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `p410c_exitV h ep dl B C (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
      REWRITE_TAC[p410c_exitV] THEN SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `p410c_exitV h ep dl B C (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
      REWRITE_TAC[p410c_exitV] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th] THEN STRIP_ASSUME_TAC th) THEN
  MP_TAC(SPECL [`h:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `Pi0:real->real`; `eta:real`]
               NS_T46P410C_EXIT_AT110) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `eta:real`] NS_T46P410C_EXIT_PX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `p410c_exitV h ep dl B C (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
  REWRITE_TAC[p410c_exitV] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `ns_bp_ps1m`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_pv (Fp:real^2->real^1) (&110) eta` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_profl] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `&0 < ns_pv (Fp:real^2->real^1) (&110) eta` THEN CONV_TAC REAL_FIELD;
    MAP_EVERY UNDISCH_TAC [`abs(ns_pv (U:real^2->real^1) (&110) eta - &4 * eta) <= ep`;
                           `ep <= &1 / &100`] THEN REAL_ARITH_TAC;
    MAP_EVERY UNDISCH_TAC [`abs(ns_peta (U:real^2->real^1) (&110) eta - &4) <= ep`;
                           `ep <= &1 / &100`] THEN REAL_ARITH_TAC]);;

(* Pointwise bounds on [110, R].                                              *)
let NS_T46P410C_GLOBAL_PT = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R X eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &110 <= X /\ abs eta <= &1
     ==> &0 < ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) X eta /\
         &11 / &20 <= ns_profl (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) X eta /\
         ns_profl (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) X eta <= &13 / &20 /\
         abs(ns_pv (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) X eta - &4 * eta) <= &1 / &20 /\
         abs(ns_peta (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) X eta - &4) <= &1 / &20`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `X = &110` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPEC_ALL NS_T46P410C_AT110_PAIR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
  REWRITE_TAC[p410c_setup] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `&110 * (C * Pstar) pow 10`; `tau:real`; `O2:real^1->bool`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                `y2':real->real`; `y3':real->real`; `Kb:real`; `W:real^2->bool`;
                `X:real`; `eta:real`] NS_T46P410C_PT_PACK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

(* W <= -27/10 on [110, R].                                                   *)
let NS_T46P410C_WM_ALL = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R X eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &110 <= X /\ X <= R /\ abs eta <= &1
     ==> ns_bp_Wm h (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) X eta <= --(&27 / &10)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_T46P410C_GLOBAL_PT) THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `tau:real`; `O2:real^1->bool`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`;
                `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `eta:real`] NS_T46P410C_AT110_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[p410c_setup; p410c_ctx] THEN STRIP_TAC THEN
  ABBREV_TAC `U2 = p410c_U2 (&110 * (C * Pstar) pow 10) (U:real^2->real^1) a1 a2` THEN
  SUBGOAL_THEN `smooth_map_on Bx (U2:real^2->real^1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= R ==> vector[x; eta]:real^2 IN Bx` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      can (find_term (aconv `ns_bp_cstrip`)) (concl th))) THEN
    REWRITE_TAC[NS_T46P410_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Bx:real^2->bool`; `U2:real^2->real^1`; `&110`; `X:real`; `eta:real`]
                NS_T46P410C_WM_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `U2:real^2->real^1`; `&110`; `X:real`; `eta:real`]
                NS_T46P410C_LINE_INTEGRABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&110,X])
      (\x. &1 - &2 * (&1 / &2 - h) * eta * ns_pv (U2:real^2->real^1) x eta -
           ns_dd eta * ns_peta U2 x eta) <=
    real_integral (real_interval[&110,X]) (\x. --(&27 / &10))` MP_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_LE THEN REWRITE_TAC[REAL_INTEGRABLE_CONST; IN_REAL_INTERVAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN REWRITE_TAC[REAL_INTEGRABLE_CONST] THEN
        REPEAT(MATCH_MP_TAC REAL_INTEGRABLE_LMUL) THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_W_ALG THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                  `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                  `tau:real`; `O2:real^1->bool`;
                  `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                  `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                  `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`;
                  `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `x:real`; `eta:real`]
                 NS_T46P410C_GLOBAL_PT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `X * ns_bp_Wm h (U2:real^2->real^1) X eta <= X * --(&27 / &10)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`X * ns_bp_Wm h (U2:real^2->real^1) X eta - &110 * ns_bp_Wm h U2 (&110) eta =
       real_integral (real_interval[&110,X])
        (\x. &1 - &2 * (&1 / &2 - h) * eta * ns_pv U2 x eta - ns_dd eta * ns_peta U2 x eta)`;
      `real_integral (real_interval[&110,X])
        (\x. &1 - &2 * (&1 / &2 - h) * eta * ns_pv (U2:real^2->real^1) x eta -
             ns_dd eta * ns_peta U2 x eta) <= --(&27 / &10) * (X - &110)`;
      `ns_bp_Wm h (U2:real^2->real^1) (&110) eta <= --(&27 / &10)`] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ]]);;

let NS_T46P410C_SQ_ALG2 = prove
 (`!h W l eta u hc. &0 < h /\ h < &1 / &100 /\ abs eta <= &1 /\ W <= --(&27 / &10) /\
                    &11 / &20 <= l /\ abs(u - &4 * eta) <= &1 / &20 /\ --(&1 / &50) <= --hc
                    ==> &13 / &10 <= --(W * l) - h * (&1 - &2 * eta * u) - hc`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `W:real`; `l:real`; `eta:real`; `u:real`; `--hc`] NS_T46P410C_SQ_ALG) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* Sq >= 13/10 on [110, R].                                                   *)
let NS_T46P410C_SQ_ALL = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R X eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &110 <= X /\ X <= R /\ abs eta <= &1
     ==> &13 / &10 <= p410c_Sqm h (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                                  (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `X = &110` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                  `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                  `tau:real`; `O2:real^1->bool`;
                  `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                  `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                  `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`;
                  `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `eta:real`] NS_T46P410C_AT110_PAIR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_T46P410C_WM_ALL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL NS_T46P410C_GLOBAL_PT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
  REWRITE_TAC[p410c_setup] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `&110 * (C * Pstar) pow 10`; `tau:real`; `O2:real^1->bool`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                `y2':real->real`; `y3':real->real`; `Kb:real`; `W:real^2->bool`;
                `X:real`; `eta:real`] NS_T46P410C_PT_PACK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[p410c_Sqm] THEN
  MATCH_MP_TAC NS_T46P410C_SQ_ALG2 THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
  REWRITE_TAC[p410c_ctx] THEN SIMP_TAC[]);;

let NS_T46P410C_LLX_ALG = prove
 (`!L l x. &0 <= L /\ L <= &1 /\ &0 <= l /\ l <= &13 / &20 /\ &110 <= x
           ==> &2 * L * l / x <= &13 / &10`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `l / x <= &13 / &20 / &110` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `l / &110` THEN CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_ARITH `&0 < &110`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= l / x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `L * l / x <= &1 * &13 / &20 / &110` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]; CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REAL_ARITH_TAC]);;

(* p1 > 2 on [110, R].                                                         *)
let NS_T46P410C_PS1_ALL = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R X eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &110 <= X /\ X <= R /\ abs eta <= &1
     ==> &2 < ns_bp_ps1m h (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                           (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `tau:real`; `O2:real^1->bool`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`;
                `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `eta:real`] NS_T46P410C_AT110_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[p410c_setup; p410c_ctx] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410C_PS1_STEP THEN
  MAP_EVERY EXISTS_TAC [`Bx:real^2->bool`; `&110`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
    REAL_ARITH_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      can (find_term (aconv `ns_bp_cstrip`)) (concl th))) THEN
    REWRITE_TAC[NS_T46P410_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                  `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                  `tau:real`; `O2:real^1->bool`;
                  `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                  `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                  `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`;
                  `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `x:real`; `eta:real`]
                 NS_T46P410C_GLOBAL_PT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                  `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                  `tau:real`; `O2:real^1->bool`;
                  `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                  `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                  `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`;
                  `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `x:real`; `eta:real`]
                 NS_T46P410C_GLOBAL_PT) THEN
    MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                  `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                  `tau:real`; `O2:real^1->bool`;
                  `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                  `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                  `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`;
                  `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `x:real`; `eta:real`]
                 NS_T46P410C_SQ_ALL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410C_LH_POS) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&13 / &10` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46P410C_LLX_ALG THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410C_PROFA_L = prove
 (`!(Ff:real^2->real^1) X eta. ns_profa Ff X eta = &2 - &2 * ns_profl Ff X eta`,
  REWRITE_TAC[ns_profa; ns_profl] THEN REAL_ARITH_TAC);;

(* The relaxed cone on [110, XR / 2000): bs = 0 there.                        *)
let NS_T46P410C_CONE_R1 = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R X eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &110 <= X /\ X <= R /\ X < (&110 * (C * Pstar) pow 10) / &2000 /\ abs eta <= &1
     ==> ns_bp_relm h (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                      (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)
                      (ns_bp_press Pi0 (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3))
                      X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `X = &110` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                  `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                  `tau:real`; `O2:real^1->bool`;
                  `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                  `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                  `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`;
                  `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `eta:real`] NS_T46P410C_AT110_PAIR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_T46P410C_PS1_ALL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
  REWRITE_TAC[p410c_setup] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `&110 * (C * Pstar) pow 10`; `tau:real`; `O2:real^1->bool`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                `y2':real->real`; `y3':real->real`; `Kb:real`; `W:real^2->bool`;
                `X:real`; `eta:real`] NS_T46P410C_PT_PACK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_bp_relm] THEN MATCH_MP_TAC NS_T46P410C_CONE_ALG THEN
  ASM_REWRITE_TAC[NS_T46P410C_PROFA_L; ns_profbs; REAL_MUL_LZERO; REAL_MUL_RZERO; real_div;
                  REAL_NEG_0; REAL_ADD_RID; REAL_POW_2] THEN
  ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f14: the far region X >= 110 e^Ts, where the angular profile is  *)
(* the reference one: E = Pstar f (X / XR)^(1/10) (1 + phi).  Explicit forms *)
(* with exp and log: 2 X (e^Lam / (C sqrt 220))^2 = e^(2 lf) e^(L / 5) / C^2,*)
(* L = log(X / 110).                                                          *)
(* ========================================================================= *)

let NS_T46P410C_SS_ONE = prove
 (`!Ts X. &0 < Ts /\ &110 * exp Ts <= X ==> smooth_step(log(X / &110) / Ts) = &1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_STEP_1 THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
  SUBGOAL_THEN `exp Ts <= X / &110` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < &110`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X / &110` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN MP_TAC(SPEC `Ts:real` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN
  ASM_SIMP_TAC[LOG_MONO_LE; REAL_EXP_POS_LT]);;

let NS_T46P410C_LAM_FAR = prove
 (`!C Ts (Fp:real^2->real^1) X e.
     &0 < Ts /\ &110 * exp Ts <= X
     ==> p410c_Lam C Ts Fp X e = p410c_lf e - &2 / &5 * log(X / &110)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410c_Lam] THEN
  ASM_SIMP_TAC[NS_T46P410C_SS_ONE] THEN REAL_ARITH_TAC);;

(* 2 X E^2 = e^(2 lf) e^(L / 5) / C^2 in the far region.                       *)
let NS_T46P410C_ESQ_FAR = prove
 (`!C Ts (Fp:real^2->real^1) X e.
     &0 < C /\ &0 < Ts /\ &110 * exp Ts <= X
     ==> &2 * X * (exp(p410c_Lam C Ts Fp X e) / (C * sqrt(&2 * &110))) pow 2 =
         exp(&2 * p410c_lf e) * exp(&1 / &5 * log(X / &110)) / C pow 2`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_T46P410C_LAM_FAR] THEN
  SUBGOAL_THEN `&0 < X / &110` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN MP_TAC(SPEC `Ts:real` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `X = &110 * exp(log(X / &110))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_LOG] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `L = log(X / &110)` THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [th]) THEN
  REWRITE_TAC[REAL_POW_DIV; REAL_POW_MUL] THEN
  SUBGOAL_THEN `sqrt(&2 * &110) pow 2 = &2 * &110` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_EXP_N] THEN
  SUBGOAL_THEN `exp(&2 * (p410c_lf e - &2 / &5 * L)) =
                exp(&2 * p410c_lf e) * exp(&1 / &5 * L) * inv(exp L)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_NEG; GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `L:real` REAL_EXP_POS_LT) THEN UNDISCH_TAC `&0 < C` THEN
  CONV_TAC REAL_FIELD);;

(* The bounds 1/4 <= e^(2 lf) <= 1 and the size of e^(L / 5) between XR / 3125 *)
(* and XR, XR = 110 (C Pstar)^10.                                            *)
let NS_T46P410C_EXP2LF = prove
 (`!e. abs e <= &1 ==> &1 / &4 <= exp(&2 * p410c_lf e) /\ exp(&2 * p410c_lf e) <= &1`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p410c_lf] THEN
  SUBGOAL_THEN `&1 <= &1 + e pow 2 /\ &1 + e pow 2 <= &2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> &1 + x <= &2`) THEN
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(&2 * --log(&1 + e pow 2)) = inv((&1 + e pow 2) pow 2)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ARITH `&2 * --x = --(&2 * x)`; REAL_EXP_NEG; REAL_EXP_N] THEN
    ASM_SIMP_TAC[EXP_LOG; REAL_ARITH `&1 <= x ==> &0 < x`; REAL_POW_INV];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `&1 / &4 = inv(&2 pow 2)`] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]]);;

let NS_T46P410C_EXPL5 = prove
 (`!C Pstar X. &0 < C /\ &0 < Pstar /\ &0 < X
     ==> (X <= &110 * (C * Pstar) pow 10 ==> exp(&1 / &5 * log(X / &110)) <= (C * Pstar) pow 2) /\
         ((&110 * (C * Pstar) pow 10) / &3125 <= X
          ==> (C * Pstar) pow 2 / &5 <= exp(&1 / &5 * log(X / &110)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < C * Pstar` ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X / &110` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(C * Pstar) pow 2 = exp(&1 / &5 * log((C * Pstar) pow 10))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[LOG_POW] THEN
    REWRITE_TAC[REAL_ARITH `&1 / &5 * (&10 * l) = &2 * l`; REAL_EXP_N] THEN
    ASM_SIMP_TAC[EXP_LOG];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (C * Pstar) pow 10` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MONO_LE] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &110`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(&1 / &5 * log((C * Pstar) pow 10)) / &5 =
                exp(&1 / &5 * log((C * Pstar) pow 10 / &3125))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[LOG_DIV; REAL_ARITH `&0 < &3125`] THEN
    REWRITE_TAC[REAL_ARITH `&1 / &5 * (a - b) = &1 / &5 * a + --(&1 / &5 * b)`;
                REAL_EXP_ADD; REAL_EXP_NEG] THEN
    SUBGOAL_THEN `exp(&1 / &5 * log(&3125)) = &5` (fun th -> REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
    SUBGOAL_THEN `&3125 = &5 pow 5` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[LOG_POW; REAL_ARITH `&0 < &5`] THEN
    REWRITE_TAC[REAL_ARITH `&1 / &5 * (&5 * l) = l`] THEN
    MATCH_MP_TAC EXP_LOG THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (C * Pstar) pow 10 / &3125` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MONO_LE] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &110`; REAL_ARITH `&0 < &3125`] THEN
  UNDISCH_TAC `(&110 * (C * Pstar) pow 10) / &3125 <= X` THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &3125`] THEN REAL_ARITH_TAC);;

(* The continued pair in the far region: E^2, F^2 and H.                     *)
let NS_T46P410C_FAR_PT = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R X eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &110 * exp Ts <= X /\ X <= &110 * (C * Pstar) pow 10 /\ abs eta <= &1
     ==> ns_profE (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) X eta pow 2
           <= &101 / &100 * Pstar pow 2 /\
         ((&110 * (C * Pstar) pow 10) / &3125 <= X
          ==> Pstar pow 2 / &21 <=
              ns_profE (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) X eta pow 2) /\
         ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) X eta pow 2 <=
           &101 / &100 * exp(--(&4 / &5) * log(X / &110)) / (&220 * C pow 2) /\
         ns_profH (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) X eta =
           &2 * X * exp(p410c_lf eta - &2 / &5 * log(X / &110)) / (C * sqrt(&2 * &110)) *
           (&1 + p410c_phi Pstar (&110 * (C * Pstar) pow 10) y1 y2 y3 X eta) /\
         abs(p410c_phi Pstar (&110 * (C * Pstar) pow 10) y1 y2 y3 X eta) <= &1 / &1000`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[p410c_setup] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe`) THEN
  REWRITE_TAC[p410c_ctx] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Ts` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&40 * Ks * (B + &1)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < Ks`; `&0 < B`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&110 < X` ASSUME_TAC THENL
   [MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < Ts`; `&110 * exp Ts <= X`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `&110 * (C * Pstar) pow 10`; `tau:real`; `O2:real^1->bool`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                `y2':real->real`; `y3':real->real`; `Kb:real`; `W:real^2->bool`;
                `X:real`; `eta:real`] NS_T46P410C_PT_PACK2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `phi = p410c_phi Pstar (&110 * (C * Pstar) pow 10) y1 y2 y3 X eta` THEN
  SUBGOAL_THEN `&0 < C /\ &0 < C * Pstar` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_LT_MUL] THEN
    MAP_EVERY UNDISCH_TAC [`&1 <= C`; `&0 < Pstar`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `E = exp(p410c_Lam C Ts (Fp:real^2->real^1) X eta) / (C * sqrt(&2 * &110))` THEN
  SUBGOAL_THEN `ns_profE (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) X eta pow 2 =
                (&2 * X * E pow 2) * (&1 + phi) pow 2` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_profE; REAL_POW_MUL] THEN
    SUBGOAL_THEN `sqrt(&2 * X) pow 2 = &2 * X` SUBST1_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`C:real`; `Ts:real`; `Fp:real^2->real^1`; `X:real`; `eta:real`] NS_T46P410C_ESQ_FAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `eta:real` NS_T46P410C_EXP2LF) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:real`; `Pstar:real`; `X:real`] NS_T46P410C_EXPL5) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&110 < X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = exp(&1 / &5 * log(X / &110))` THEN
  ABBREV_TAC `f2 = exp(&2 * p410c_lf eta)` THEN
  SUBGOAL_THEN `&0 < q /\ &999 / &1000 <= &1 + phi /\ &1 + phi <= &1001 / &1000`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    UNDISCH_TAC `abs phi <= &1 / &1000` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + phi) pow 2 <= &101 / &100 /\ &99 / &100 <= (&1 + phi) pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1001 / &1000) pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; CONV_TAC REAL_RAT_REDUCE_CONV];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&999 / &1000) pow 2` THEN CONJ_TAC THENL
       [CONV_TAC REAL_RAT_REDUCE_CONV; MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* E^2 upper bound *)
    SUBGOAL_THEN `f2 * q / C pow 2 <= Pstar pow 2` ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 < C pow 2` ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `f2 * q <= (C * Pstar) pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * (C * Pstar) pow 2` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
          MAP_EVERY UNDISCH_TAC [`&1 / &4 <= f2`; `&0 < q`] THEN REAL_ARITH_TAC;
          REAL_ARITH_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Pstar pow 2 * &101 / &100` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&1 / &4 <= f2` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        UNDISCH_TAC `&0 < q` THEN REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    (* E^2 lower bound *)
    DISCH_TAC THEN
    UNDISCH_TAC `(&110 * (C * Pstar) pow 10) / &3125 <= X ==> (C * Pstar) pow 2 / &5 <= q` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `Pstar pow 2 / &20 <= f2 * q / C pow 2` ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 < C pow 2` ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(C * Pstar) pow 2 / &20 <= f2 * q` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 / &4 * (C * Pstar) pow 2 / &5` THEN CONJ_TAC THENL
         [REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(SPEC `C * Pstar:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Pstar pow 2 / &20 * &99 / &100` THEN CONJ_TAC THENL
     [MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    (* F^2 *)
    REWRITE_TAC[REAL_POW_MUL] THEN
    ABBREV_TAC `g = exp(--(&4 / &5) * log(X / &110))` THEN
    SUBGOAL_THEN `E pow 2 = f2 * g / (&220 * C pow 2)` SUBST1_TAC THENL
     [EXPAND_TAC "E" THEN EXPAND_TAC "f2" THEN EXPAND_TAC "g" THEN
      MP_TAC(SPECL [`C:real`; `Ts:real`; `Fp:real^2->real^1`; `X:real`; `eta:real`] NS_T46P410C_LAM_FAR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[REAL_POW_DIV; REAL_POW_MUL; GSYM REAL_EXP_N] THEN
      SUBGOAL_THEN `sqrt(&2 * &110) pow 2 = &220` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ARITH `&220 = &2 * &110`] THEN MATCH_MP_TAC SQRT_POW_2 THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `&2 * (a - &2 / &5 * l) = &2 * a + --(&4 / &5) * l`; REAL_EXP_ADD] THEN
      REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= g / (&220 * C pow 2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
       [EXPAND_TAC "g" THEN REWRITE_TAC[REAL_EXP_POS_LE];
        MP_TAC(SPEC `C:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SPEC_TAC(`g / (&220 * C pow 2)`, `t:real`) THEN GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `f2 * (&1 + phi) pow 2 <= &101 / &100` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &101 / &100` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
        UNDISCH_TAC `&1 / &4 <= f2` THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `t * f2 * (&1 + phi) pow 2` THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `t * &101 / &100` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    (* H *)
    ASM_REWRITE_TAC[ns_profH] THEN EXPAND_TAC "E" THEN
    MP_TAC(SPECL [`C:real`; `Ts:real`; `Fp:real^2->real^1`; `X:real`; `eta:real`] NS_T46P410C_LAM_FAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f15: the relaxed cone on the far part [XR / 2000, R] of the      *)
(* continuation, given a bound N0 of the moment form of Ns there: by the     *)
(* barrier identity ps1 >= (13/50) X / L, while bs is of size ep + tau and   *)
(* E^2 >= Pstar^2 / 21.                                                      *)
(* ========================================================================= *)

(* The standard argument list of the setup lemmas.                           *)
let p410c_SV = [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `tau:real`; `O2:real^1->bool`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`;
                `W:real^2->bool`; `Bx:real^2->bool`; `R:real`];;

let NS_T46P410C_SETUP_FACTS = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R
     ==> &0 < h /\ h < &1 / &100 /\ &0 < Pstar /\ &0 < ep /\ ep <= &1 / &100 /\
         &0 < B /\ &1 <= C /\ &0 < C /\ &0 < Ks /\ &0 < Ts /\ &0 < Kb /\
         &0 <= tau /\ tau <= &1 / &100 /\ &3 * tau * Kb <= &1 / &1000 /\
         &110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &4000 /\
         &110 * &4000 <= &110 * (C * Pstar) pow 10 /\
         &111 <= R /\ open Bx /\ ns_bp_star Bx /\
         smooth_map_on Bx (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) /\
         smooth_map_on Bx (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) /\
         smooth_map_on Bx (\w:real^2. lift(Pi0(w$2))) /\
         (!X eta. &0 <= X /\ X <= R /\ abs eta <= &1 ==> vector[X; eta]:real^2 IN Bx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410c_setup; p410c_ctx] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Ts` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&40 * Ks * (B + &1)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < Ks`; `&0 < B`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Kb` ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_kb Pstar Kb` THEN SIMP_TAC[p410c_kb]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= tau` ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_coef tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3'` THEN
    REWRITE_TAC[p410c_coef] THEN
    DISCH_THEN(MP_TAC o SPEC `&0` o last o CONJUNCTS) THEN
    REWRITE_TAC[REAL_ABS_0; REAL_POS] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((a1:real->real)(&0))` THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&110 * &4000 <= &110 * (C * Pstar) pow 10` ASSUME_TAC THENL
   [MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < Ts`; `&110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &4000`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < C` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 <= C` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN UNDISCH_TAC `ns_bp_cstrip (&0) R SUBSET (Bx:real^2->bool)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[NS_T46P410_IN_CSTRIP]]);;

(* In the far region H(x) >= (2/5) H(X) for X / 2 <= x <= X.                 *)
let NS_T46P410C_HRATIO = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R x X eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &110 * exp Ts <= x /\ x <= X /\ X <= &2 * x /\ X <= &110 * (C * Pstar) pow 10 /\
     abs eta <= &1
     ==> &2 / &5 * ns_profH (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) X eta <=
         ns_profH (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SV NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (p410c_SV @ [`x:real`; `eta:real`]) NS_T46P410C_FAR_PT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`x <= X`; `X <= &110 * (C * Pstar) pow 10`] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(SPECL (p410c_SV @ [`X:real`; `eta:real`]) NS_T46P410C_FAR_PT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`&110 * exp Ts <= x`; `x <= X`] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `K = C * sqrt(&2 * &110)` THEN
  ABBREV_TAC `ex = exp(p410c_lf eta - &2 / &5 * log(x / &110))` THEN
  ABBREV_TAC `eX = exp(p410c_lf eta - &2 / &5 * log(X / &110))` THEN
  ABBREV_TAC `px = p410c_phi Pstar (&110 * (C * Pstar) pow 10) y1 y2 y3 x eta` THEN
  ABBREV_TAC `pX = p410c_phi Pstar (&110 * (C * Pstar) pow 10) y1 y2 y3 X eta` THEN
  SUBGOAL_THEN `&0 < K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [MP_TAC(SPEC `Ts:real` REAL_EXP_POS_LT) THEN UNDISCH_TAC `&110 * exp Ts <= x` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < eX /\ eX <= ex` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["eX"; "ex"] THEN REWRITE_TAC[REAL_EXP_POS_LT; REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> l - &2 / &5 * b <= l - &2 / &5 * a`) THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LT_DIV; REAL_ARITH `&0 < &110`];
    ALL_TAC] THEN
  ABBREV_TAC `t = eX / K` THEN ABBREV_TAC `s = ex / K` THEN
  SUBGOAL_THEN `&0 < t /\ t <= s` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "s"] THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_DIV2_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= X * t` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    MAP_EVERY UNDISCH_TAC [`&0 < x`; `x <= X`; `&0 < t`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(X * t) * (&999 / &1000) <= ((&2 * x) * s) * (&1 + px)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN
      MAP_EVERY UNDISCH_TAC [`&0 < x`; `x <= X`; `X <= &2 * x`; `&0 < t`; `t <= s`] THEN
      REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      UNDISCH_TAC `abs px <= &1 / &1000` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(X * t) * pX <= (X * t) * (&1 / &1000)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `abs pX <= &1 / &1000` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`&0 <= X * t`; `(X * t) * (&999 / &1000) <= ((&2 * x) * s) * (&1 + px)`;
                         `(X * t) * pX <= (X * t) * (&1 / &1000)`] THEN
  REAL_ARITH_TAC);;

(* The barrier on [110, X] with Sq >= 13/10 on [X/2, X]: ps1 >= (13/50) X / L. *)
let NS_T46P410C_PS1_FAR = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R X eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) / &2000 <= X /\ X <= R /\ X <= &110 * (C * Pstar) pow 10 /\
     abs eta <= &1
     ==> &13 / &50 * X <=
         ns_Lh h eta * ns_bp_ps1m h (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                                    (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SV NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&110 * exp Ts <= X / &2 /\ &110 <= X / &2` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < Ts`; `&110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &4000`;
                           `(&110 * (C * Pstar) pow 10) / &2000 <= X`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `F2 = p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3` THEN
  ABBREV_TAC `U2 = p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2` THEN
  SUBGOAL_THEN `!x. &110 <= x /\ x <= X ==> &0 < ns_pv (F2:real^2->real^1) x eta /\
                                           &13 / &10 <= p410c_Sqm h F2 U2 x eta`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL (p410c_SV @ [`x:real`; `eta:real`]) NS_T46P410C_GLOBAL_PT) THEN
    MP_TAC(SPECL (p410c_SV @ [`x:real`; `eta:real`]) NS_T46P410C_SQ_ALL) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x <= R` (fun th -> REWRITE_TAC[th]) THENL
     [MAP_EVERY UNDISCH_TAC [`x <= X`; `X <= R`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL (p410c_SV @ [`eta:real`]) NS_T46P410C_AT110_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Bx:real^2->bool`; `F2:real^2->real^1`; `U2:real^2->real^1`;
                 `&110`; `X / &2`; `X:real`; `eta:real`; `&13 / &10`] NS_T46P410C_PS1_LOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `h < &1 / &100` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      UNDISCH_TAC `&110 <= X / &2` THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&110 <= X / &2` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN USE_THEN "pt" (MP_TAC o SPEC `x:real`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      UNDISCH_TAC `&2 < ns_bp_ps1m h F2 U2 (&110) eta` THEN REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN USE_THEN "pt" (MP_TAC o SPEC `x:real`) THEN
      ANTS_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`x <= X / &2`; `&110 <= x`; `&110 <= X / &2`] THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN USE_THEN "pt" (MP_TAC o SPEC `x:real`) THEN
      ANTS_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`X / &2 <= x`; `&110 <= X / &2`; `x <= X`] THEN REAL_ARITH_TAC;
        SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(\x. ns_profH (F2:real^2->real^1) x eta) real_integrable_on real_interval[X / &2,X]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
    MAP_EVERY EXISTS_TAC [`&0`; `X:real`] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`Bx:real^2->bool`; `F2:real^2->real^1`; `U2:real^2->real^1`; `X:real`; `eta:real`]
                    NS_T46P410C_INTEGRANDS_INTEGRABLE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN CONJ_TAC THENL
         [UNDISCH_TAC `&110 <= X / &2` THEN REAL_ARITH_TAC;
          REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          MAP_EVERY UNDISCH_TAC [`x <= X`; `X <= R`] THEN REAL_ARITH_TAC];
        SIMP_TAC[]];
      REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN UNDISCH_TAC `&110 <= X / &2` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `X / &2 * (&2 / &5 * ns_profH (F2:real^2->real^1) X eta) <=
                real_integral (real_interval[X / &2,X]) (\x. ns_profH F2 x eta)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\x:real. &2 / &5 * ns_profH (F2:real^2->real^1) X eta`;
                   `\x. ns_profH (F2:real^2->real^1) x eta`; `real_interval[X / &2,X]`]
                  REAL_INTEGRAL_LE) THEN
    ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST] THEN
    SUBGOAL_THEN `X / &2 <= X` ASSUME_TAC THENL
     [UNDISCH_TAC `&110 <= X / &2` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THEN ANTS_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MP_TAC(SPECL (p410c_SV @ [`x:real`; `X:real`; `eta:real`]) NS_T46P410C_HRATIO) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`X / &2 <= x`; `&110 * exp Ts <= X / &2`] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_profH (F2:real^2->real^1) X eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_profH] THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [UNDISCH_TAC `&110 <= X / &2` THEN REAL_ARITH_TAC;
      USE_THEN "pt" (MP_TAC o SPEC `X:real`) THEN
      ANTS_TAC THENL [UNDISCH_TAC `&110 <= X / &2` THEN REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_LMUL_EQ th)]) THEN
  MAP_EVERY UNDISCH_TAC
   [`X / &2 * (&2 / &5 * ns_profH (F2:real^2->real^1) X eta) <=
     real_integral (real_interval[X / &2,X]) (\x. ns_profH F2 x eta)`;
    `&13 / &10 * real_integral (real_interval[X / &2,X]) (\x. ns_profH (F2:real^2->real^1) x eta) <=
     ns_Lh h eta * ns_profH F2 X eta * ns_bp_ps1m h F2 U2 X eta`] THEN
  REAL_ARITH_TAC);;

(* The cone algebra on the far part: p1 >= (13/50) X / L dominates the       *)
(* cross term, |bs| E <= 2 e1 with e1 small against Pstar and N0.            *)
let NS_T46P410C_R2_ALG = prove
 (`!L p1 a bs E Nm X N0 e1 P.
     &0 < L /\ L <= &1 /\ &13 / &50 * X <= L * p1 /\ &220 <= X /\
     &7 / &10 <= a /\ a <= &9 / &10 /\ &0 < E /\ &0 < P /\ P pow 2 / &21 <= E pow 2 /\
     abs bs * E <= &2 * e1 /\ abs Nm <= N0 /\ &500 * e1 * N0 <= P pow 2 /\ &10 * e1 <= P
     ==> &0 < a /\ a + bs pow 2 / a <= &2 /\ &2 < p1 + (--bs / a) * (X * Nm / (L * E))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL
   [UNDISCH_TAC `&7 / &10 <= a` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= e1 /\ &0 <= N0 /\ &0 < P pow 2` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `bs:real` REAL_ABS_POS) THEN
      MAP_EVERY UNDISCH_TAC [`&0 < E`; `abs bs * E <= &2 * e1`] THEN
      SIMP_TAC[GSYM REAL_ABS_POS; REAL_LE_MUL; REAL_LT_IMP_LE] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= abs bs * E` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE]; ALL_TAC] THEN
      UNDISCH_TAC `abs bs * E <= &2 * e1` THEN REAL_ARITH_TAC;
      MP_TAC(SPEC `Nm:real` REAL_ABS_POS) THEN UNDISCH_TAC `abs Nm <= N0` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* bs^2 <= 84/100 *)
  SUBGOAL_THEN `bs pow 2 <= &84 / &100` ASSUME_TAC THENL
   [SUBGOAL_THEN `(abs bs * E) pow 2 <= (&2 * e1) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&10 * e1) pow 2 <= P pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 <= e1` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `bs pow 2 * P pow 2 <= bs pow 2 * (&21 * E pow 2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      UNDISCH_TAC `P pow 2 / &21 <= E pow 2` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL; REAL_POW2_ABS] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `bs pow 2 * P pow 2 <= &84 / &100 * P pow 2` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`bs pow 2 * P pow 2 <= bs pow 2 * &21 * E pow 2`;
                             `bs pow 2 * E pow 2 <= &2 pow 2 * e1 pow 2`;
                             `&10 pow 2 * e1 pow 2 <= P pow 2`] THEN
      REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_RMUL_EQ]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &2 - a ==> a + x <= &2`) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `&0 <= (a - &7 / &10) * (&13 / &10 - a)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      MAP_EVERY UNDISCH_TAC [`&7 / &10 <= a`; `a <= &9 / &10`] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `bs pow 2 <= &84 / &100` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* |bs / E| P^2 <= 42 e1 *)
  SUBGOAL_THEN `abs(bs / E) * P pow 2 <= &42 * e1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < E ==> abs E = E`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs bs / E * (&21 * E pow 2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE] THEN
      UNDISCH_TAC `P pow 2 / &21 <= E pow 2` THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `abs bs / E * (&21 * E pow 2) = &21 * (abs bs * E)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < E` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      UNDISCH_TAC `abs bs * E <= &2 * e1` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* |(bs / E) Nm / a| <= 3/25 *)
  SUBGOAL_THEN `abs(bs / E * Nm / a) <= &3 / &25` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(bs / E) * N0 <= &42 / &500` ASSUME_TAC THENL
     [SUBGOAL_THEN `(abs(bs / E) * P pow 2) * N0 <= (&42 * e1) * N0` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(abs(bs / E) * N0) * P pow 2 <= &42 / &500 * P pow 2` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`(abs(bs / E) * P pow 2) * N0 <= (&42 * e1) * N0`;
                               `&500 * e1 * N0 <= P pow 2`] THEN
        REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_LE_RMUL_EQ]];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(bs / E) * abs Nm <= abs(bs / E) * N0` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs(Nm / a) = abs Nm / a` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < a ==> abs a = a`]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `x * y / a = (x * y) / a`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MAP_EVERY UNDISCH_TAC [`abs(bs / E) * abs Nm <= abs(bs / E) * N0`;
                           `abs(bs / E) * N0 <= &42 / &500`; `&7 / &10 <= a`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(--bs / a) * (X * Nm / (L * E)) = --(X / L) * (bs / E * Nm / a)` SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < a`; `&0 < L`; `&0 < E`] THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ABBREV_TAC `w = bs / E * Nm / a` THEN
  SUBGOAL_THEN `X <= X / L /\ &13 / &50 * (X / L) <= p1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= X * (&1 - L) ==> X * L <= X`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      MAP_EVERY UNDISCH_TAC [`&220 <= X`; `L <= &1`] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `a * (x / L) = (a * x) / L`] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      UNDISCH_TAC `&13 / &50 * X <= L * p1` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(X / L) * w <= (X / L) * (&3 / &25)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`X <= X / L`; `&220 <= X`] THEN REAL_ARITH_TAC;
      UNDISCH_TAC `abs w <= &3 / &25` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`(X / L) * w <= (X / L) * (&3 / &25)`; `X <= X / L`;
                         `&13 / &50 * (X / L) <= p1`; `&220 <= X`] THEN
  REAL_ARITH_TAC);;

(* The relaxed cone on [XR / 2000, min(R, XR)] given |Ns| <= N0 there.        *)
let NS_T46P410C_CONE_R2 = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R X eta N0.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) / &2000 <= X /\ X <= R /\ X <= &110 * (C * Pstar) pow 10 /\
     abs eta <= &1 /\
     abs(ns_bp_Nm h (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                    (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)
                    (ns_bp_press Pi0 (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3))
                    X eta) <= N0 /\
     &500 * (&2 * Ks * ep + tau * Kb / &200) * N0 <= Pstar pow 2 /\
     &10 * (&2 * Ks * ep + tau * Kb / &200) <= Pstar
     ==> ns_bp_relm h (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                      (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)
                      (ns_bp_press Pi0 (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3))
                      X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SV NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&220 <= X /\ (&110 * (C * Pstar) pow 10) / &3125 <= X` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(&110 * (C * Pstar) pow 10) / &2000 <= X`;
                           `&110 * &4000 <= &110 * (C * Pstar) pow 10`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&110 * exp Ts <= X` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(&110 * (C * Pstar) pow 10) / &2000 <= X`;
                           `&110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &4000`;
                           `&110 * &4000 <= &110 * (C * Pstar) pow 10`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL (p410c_SV @ [`X:real`; `eta:real`]) NS_T46P410C_GLOBAL_PT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&220 <= X` THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL (p410c_SV @ [`X:real`; `eta:real`]) NS_T46P410C_FAR_PT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (p410c_SV @ [`X:real`; `eta:real`]) NS_T46P410C_PS1_FAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
  REWRITE_TAC[p410c_setup] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `&110 * (C * Pstar) pow 10`; `tau:real`; `O2:real^1->bool`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                `y2':real->real`; `y3':real->real`; `Kb:real`; `W:real^2->bool`;
                `X:real`; `eta:real`] NS_T46P410C_PT_PACK2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&220 <= X` THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410C_LH_POS) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `h < &1 / &100` THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `F2 = p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3` THEN
  ABBREV_TAC `U2 = p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2` THEN
  SUBGOAL_THEN `&0 < ns_profE (F2:real^2->real^1) X eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_profE] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LT THEN UNDISCH_TAC `&220 <= X` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_profbs (F2:real^2->real^1) U2 X eta) * ns_profE F2 X eta =
                &2 * X * abs(ns_pX (U2:real^2->real^1) X eta)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_profbs; REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `abs X = X /\ abs(ns_profE (F2:real^2->real^1) X eta) = ns_profE F2 X eta`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> abs x = x`) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&220 <= X` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `&0 < ns_profE (F2:real^2->real^1) X eta` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[ns_bp_relm] THEN MATCH_MP_TAC NS_T46P410C_CONE_ALG THEN
  REWRITE_TAC[ns_bp_ps2m] THEN
  MATCH_MP_TAC(TAUT `(p /\ q /\ r) ==> (p /\ q /\ r)`) THEN
  MATCH_MP_TAC NS_T46P410C_R2_ALG THEN
  MAP_EVERY EXISTS_TAC [`N0:real`; `&2 * Ks * ep + tau * Kb / &200`; `Pstar:real`] THEN
  ASM_REWRITE_TAC[NS_T46P410C_PROFA_L] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ns_profl (F2:real^2->real^1) X eta <= &13 / &20` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `&11 / &20 <= ns_profl (F2:real^2->real^1) X eta` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `X * abs(ns_pX (U2:real^2->real^1) X eta) <= &2 * Ks * ep + tau * Kb / &200` THEN
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f16: a bound N0 of the moment form of Ns on the far part         *)
(* [XR / 2000, min(R, XR)], independent of B and C (for C large given B):    *)
(* crude bounds of the cumulative integrals from the exit data at 110, the   *)
(* transition being small and the far part explicit.                          *)
(* ========================================================================= *)

(* Bounds of the axis pressure and of its derivative on [-1, 1].             *)
let NS_T46P410C_PI0_BOUNDS = prove
 (`!(Pi0:real->real) O.
     open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pi0 o drop)
     ==> ?P0 Pi0'. &0 <= P0 /\
           !eta. abs eta <= &1
                 ==> (Pi0 has_real_derivative Pi0' eta) (atreal eta) /\
                     abs(Pi0 eta) <= P0 /\ abs(Pi0' eta) <= P0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `interval[lift(--(&1)), lift(&1)] SUBSET (O:real^1->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_LIFT; IN_INTERVAL_1; LIFT_DROP] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `--(&1) <= t /\ t <= &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lift o (Pi0:real->real) o drop`; `O:real^1->bool`;
                 `interval[lift(--(&1)), lift(&1)]`; `[]:num list`]
                NS_T46P410C_ITERATED_PARTIAL_BOUNDED) THEN
  ASM_REWRITE_TAC[COMPACT_INTERVAL; CONJUNCT1 iterated_partial] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` (LABEL_TAC "b1")) THEN
  MP_TAC(ISPECL [`lift o (Pi0:real->real) o drop`; `O:real^1->bool`;
                 `interval[lift(--(&1)), lift(&1)]`; `[1]`]
                NS_T46P410C_ITERATED_PARTIAL_BOUNDED) THEN
  ASM_REWRITE_TAC[COMPACT_INTERVAL; iterated_partial] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real` (LABEL_TAC "b2")) THEN
  MAP_EVERY EXISTS_TAC
   [`abs B1 + abs B2`; `\eta. drop(partial_derivative 1 (lift o (Pi0:real->real) o drop) (lift eta))`] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `eta:real` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `lift eta IN interval[lift(--(&1)), lift(&1)]` ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN UNDISCH_TAC `abs eta <= &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`lift o (Pi0:real->real) o drop`; `eta:real`; `1`] NS_T46P410C_R1_DERIV) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `O:real^1->bool` THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[o_THM; LIFT_DROP; LIFT_COMPONENT; ETA_AX; GSYM drop]];
    USE_THEN "b1" (MP_TAC o SPEC `lift eta`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[o_THM; LIFT_DROP; NORM_LIFT] THEN REAL_ARITH_TAC;
    USE_THEN "b2" (MP_TAC o SPEC `lift eta`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM ABS_DROP] THEN REAL_ARITH_TAC]);;

(* The pressure Pi = Pi0(eta) + Cp(X, eta) and its eta-derivative.           *)
let NS_T46P410C_PRESS_PETA = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) (Pi0:real->real) d X eta.
     open V /\ ns_bp_star V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     smooth_map_on V (\w:real^2. lift(Pi0(w$2))) /\
     vector[X; eta] IN V /\ &0 < X /\ abs eta <= &1 /\
     (Pi0 has_real_derivative d) (atreal eta)
     ==> ns_pv (ns_bp_press Pi0 Fp) X eta = Pi0 eta + ns_momCp Fp X eta /\
         ns_peta (ns_bp_press Pi0 Fp) X eta = d + ns_bp_deta (ns_momCp Fp) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [REWRITE_TAC[ns_pv; ns_bp_press; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `open (V INTER {w:real^2 | &0 < w$1}) /\ vector[X; eta] IN V INTER {w:real^2 | &0 < w$1} /\
                V INTER {w:real^2 | &0 < w$1} SUBSET V` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; VECTOR_2; INTER_SUBSET] THEN
    MATCH_MP_TAC OPEN_INTER THEN
    ASM_REWRITE_TAC[REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT];
    ALL_TAC] THEN
  ABBREV_TAC `V1 = V INTER {w:real^2 | &0 < w$1}` THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`]
                NS_T46P410C_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V1:real^2->bool`; `ns_momCp (Fp:real^2->real^1)`; `X:real`]
                NS_T46P410C_SLICE_MMAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410C_PETA_LINE THEN
  MAP_EVERY EXISTS_TAC [`V1:real^2->bool`;
                        `\e. (Pi0:real->real) e + ns_momCp (Fp:real^2->real^1) X e`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_bp_press] THEN MATCH_MP_TAC NS_T46P410_SL_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `smooth_map_on V1 (ns_bp_mmap (ns_momCp (Fp:real^2->real^1)))` THEN
      REWRITE_TAC[ns_bp_mmap]];
    REWRITE_TAC[ns_pv; ns_bp_press; VECTOR_2; LIFT_DROP];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The exit data at 110 as a list of facts.                                   *)
let NS_T46P410C_EXIT_AT = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe eta.
     p410c_ctx h Pstar ep dl B C Ts Ks Fp U V Xe /\ abs eta <= &1
     ==> &0 < ns_pv Fp (&110) eta /\
         abs(log(C * ns_profE Fp (&110) eta)) <= B /\
         abs(ns_peta Fp (&110) eta / ns_pv Fp (&110) eta) <= B /\
         abs(ns_pv U (&110) eta - &4 * eta) <= ep /\
         abs(ns_peta U (&110) eta - &4) <= ep /\
         abs(ns_momM U (&110) eta) <= B /\
         abs(ns_bp_deta (ns_momM U) (&110) eta) <= B /\
         C * abs(ns_momI Fp (&110) eta) <= B /\
         C * abs(ns_bp_deta (ns_momI Fp) (&110) eta) <= B /\
         C * abs(ns_momJ Fp U (&110) eta) <= B /\
         C * abs(ns_bp_deta (ns_momJ Fp U) (&110) eta) <= B /\
         abs(ns_momS Fp U (&110) eta) <= B /\
         abs(ns_bp_deta (ns_momS Fp U) (&110) eta) <= B /\
         C pow 2 * abs(ns_momCp Fp (&110) eta) <= B /\
         C pow 2 * abs(ns_bp_deta (ns_momCp Fp) (&110) eta) <= B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410c_ctx; p410c_exitV] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real`) THEN ASM_SIMP_TAC[]);;

(* The transition [110, 110 e^Ts]: E^2 <= 2 x e^(2B) / C^2, |F_eta / F| <= B+2. *)
let NS_T46P410C_TR_PT = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R x eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &110 <= x /\ x <= &110 * exp Ts /\ abs eta <= &1
     ==> ns_profE (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta pow 2
           <= &2 * x * exp(&2 * B) / C pow 2 /\
         abs(ns_peta (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta /
             ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta) <= B + &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SV NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe`
  ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
    SIMP_TAC[p410c_setup];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `eta:real`] NS_T46P410C_EXIT_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < exp(&2 * B) / C pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `x = &110` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ABBREV_TAC `F2 = p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3` THEN
    SUBGOAL_THEN `!w:real^2. &0 <= w$1 /\ w$1 <= &110 /\ abs(w$2) <= &1 ==> (Fp:real^2->real^1) w = (F2:real^2->real^1) w`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "F2" THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`C:real`; `Ts:real`; `Pstar:real`; `&110 * (C * Pstar) pow 10`;
                     `Fp:real^2->real^1`; `U:real^2->real^1`; `y1:real->real`; `y2:real->real`;
                     `y3:real->real`; `a1:real->real`; `a2:real->real`; `w:real^2`]
                    NS_T46P410C_F2_LEFT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[p410c_Y0] THEN
        UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
        SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Fp:real^2->real^1`; `F2:real^2->real^1`; `&110`; `&110`; `eta:real`]
                  NS_T46P410C_LOCAL_PV_CLOSED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `vector[&110; eta]:real^2 IN V /\ vector[&110; eta]:real^2 IN Bx`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
          REWRITE_TAC[p410c_ctx; p410c_exitV; SUBSET; ns_bp_chalf] THEN STRIP_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN
          ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `&111 <= R` THEN REAL_ARITH_TAC];
        ALL_TAC] THEN
      CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THENL
       [EXISTS_TAC `V:real^2->bool` THEN
        UNDISCH_TAC `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
        REWRITE_TAC[p410c_ctx; p410c_exitV] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `Bx:real^2->bool` THEN EXPAND_TAC "F2" THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ns_profE (F2:real^2->real^1) (&110) eta = ns_profE Fp (&110) eta` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[ns_profE]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(K ALL_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
     [ALL_TAC; UNDISCH_TAC `abs(ns_peta Fp (&110) eta / ns_pv Fp (&110) eta) <= B` THEN REAL_ARITH_TAC] THEN
    SUBGOAL_THEN `&0 < ns_profE Fp (&110) eta` ASSUME_TAC THENL
     [REWRITE_TAC[ns_profE] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `C * ns_profE Fp (&110) eta <= exp B` ASSUME_TAC THENL
     [MP_TAC(SPEC `C * ns_profE Fp (&110) eta` EXP_LOG) THEN ANTS_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      UNDISCH_TAC `abs(log(C * ns_profE Fp (&110) eta)) <= B` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(C * ns_profE Fp (&110) eta) pow 2 <= exp B pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_profE Fp (&110) eta pow 2 <= exp(&2 * B) / C pow 2` MP_TAC THENL
     [SUBGOAL_THEN `&0 < C pow 2` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      UNDISCH_TAC `C pow 2 * ns_profE Fp (&110) eta pow 2 <= exp(&2 * B)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `&0 < exp(&2 * B) / C pow 2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&110 < x` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&110 <= x`; `~(x = &110)`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
  REWRITE_TAC[p410c_setup] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `&110 * (C * Pstar) pow 10`; `tau:real`; `O2:real^1->bool`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                `y2':real->real`; `y3':real->real`; `Kb:real`; `W:real^2->bool`;
                `x:real`; `eta:real`] NS_T46P410C_PT_PACK2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(SPEC `log(x / &110) / Ts` SMOOTH_STEP_BOUNDS) THEN
    UNDISCH_TAC `&0 < B` THEN
    UNDISCH_TAC `abs(ns_peta (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta /
                     ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta) <=
                 (&1 - smooth_step(log(x / &110) / Ts)) * B + smooth_step(log(x / &110) / Ts) +
                 &1 / &400` THEN
    ABBREV_TAC `s = smooth_step(log(x / &110) / Ts)` THEN
    ABBREV_TAC `r = abs(ns_peta (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta /
                        ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta)` THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(&1 - s) * B <= B` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= s * B ==> (&1 - s) * B <= B`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < B` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`r <= (&1 - s) * B + s + &1 / &400`; `&0 <= s /\ s <= &1`] THEN
    REAL_ARITH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p410c_phi Pstar (&110 * (C * Pstar) pow 10) y1 y2 y3 x eta = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410C_PHI_ZERO THEN REWRITE_TAC[p410c_Y0] THEN
    MAP_EVERY UNDISCH_TAC [`x <= &110 * exp Ts`;
                           `&110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &4000`;
                           `&110 * &4000 <= &110 * (C * Pstar) pow 10`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3`;
                 `x:real`; `eta:real`] NSMF_PROFE_SQ) THEN
  ANTS_TAC THENL [UNDISCH_TAC `&110 < x` THEN REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; REAL_MUL_RID] THEN
  SUBGOAL_THEN `p410c_Lam C Ts (Fp:real^2->real^1) x eta <= B` ASSUME_TAC THENL
   [REWRITE_TAC[p410c_Lam; p410c_ell; p410c_lf] THEN
    MP_TAC(SPEC `log(x / &110) / Ts` SMOOTH_STEP_BOUNDS) THEN
    ABBREV_TAC `s = smooth_step(log(x / &110) / Ts)` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= log(&1 + eta pow 2) /\ &0 <= log(x / &110)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC LOG_POS THENL
       [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < &110`] THEN
        UNDISCH_TAC `&110 < x` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&1 - s) * log(C * ns_profE Fp (&110) eta) <= (&1 - s) * B /\
                  &0 <= s * log(&1 + eta pow 2) /\ (&1 - s) * B <= B`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [UNDISCH_TAC `s <= &1` THEN REAL_ARITH_TAC;
          UNDISCH_TAC `abs(log(C * ns_profE Fp (&110) eta)) <= B` THEN REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(REAL_ARITH `&0 <= s * B ==> (&1 - s) * B <= B`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `&0 < B` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`(&1 - s) * log(C * ns_profE Fp (&110) eta) <= (&1 - s) * B`;
                           `&0 <= s * log(&1 + eta pow 2)`; `(&1 - s) * B <= B`;
                           `&0 <= log(x / &110)`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `La = p410c_Lam C Ts (Fp:real^2->real^1) x eta` THEN
  SUBGOAL_THEN `(exp La / (C * sqrt(&2 * &110))) pow 2 = exp(&2 * La) / (&220 * C pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_DIV; REAL_POW_MUL; GSYM REAL_EXP_N] THEN
    SUBGOAL_THEN `sqrt(&2 * &110) pow 2 = &220` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ARITH `&220 = &2 * &110`] THEN MATCH_MP_TAC SQRT_POW_2 THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(&2 * La) <= exp(&2 * B)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN UNDISCH_TAC `La <= B` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < C pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC; REAL_INV_MUL] THEN
  SUBGOAL_THEN `&0 <= inv((C:real) pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * x) * exp(&2 * La) * inv((C:real) pow 2) <=
                (&2 * x) * exp(&2 * B) * inv((C:real) pow 2) /\
                &0 <= (&2 * x) * exp(&2 * La) * inv((C:real) pow 2)` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&110 < x` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&110 < x` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]]];
    REAL_ARITH_TAC]);;

(* The cumulative integrals only depend on the pair on [0, X].               *)
let NS_T46P410C_MOM_AGREE = prove
 (`!(F1:real^2->real^1) (U1:real^2->real^1) F2 U2 c x e.
     (!w:real^2. w$1 <= c ==> F1 w = F2 w /\ U1 w = U2 w) /\ x <= c
     ==> ns_momM U1 x e = ns_momM U2 x e /\
         ns_momI F1 x e = ns_momI F2 x e /\
         ns_momJ F1 U1 x e = ns_momJ F2 U2 x e /\
         ns_momS F1 U1 x e = ns_momS F2 U2 x e /\
         ns_momCp F1 x e = ns_momCp F2 x e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. t IN real_interval[&0,x]
                    ==> ns_pv (F1:real^2->real^1) t e = ns_pv (F2:real^2->real^1) t e /\
                        ns_pv (U1:real^2->real^1) t e = ns_pv (U2:real^2->real^1) t e`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL; ns_pv] THEN REPEAT STRIP_TAC THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `vector[t:real;e]:real^2`) THEN
    REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
  ASM_SIMP_TAC[ns_profH; ns_profE]);;

(* The cumulative integrals of the continuation at 110 are those of the exit. *)
let NS_T46P410C_MOM110 = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\ abs eta <= &1
     ==> ns_momM (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) (&110) eta = ns_momM U (&110) eta /\
         ns_momI (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) (&110) eta =
           ns_momI Fp (&110) eta /\
         ns_momJ (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                 (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) (&110) eta = ns_momJ Fp U (&110) eta /\
         ns_momS (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                 (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) (&110) eta = ns_momS Fp U (&110) eta /\
         ns_momCp (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) (&110) eta =
           ns_momCp Fp (&110) eta /\
         ns_bp_deta (ns_momM (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)) (&110) eta =
           ns_bp_deta (ns_momM U) (&110) eta /\
         ns_bp_deta (ns_momI (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)) (&110) eta =
           ns_bp_deta (ns_momI Fp) (&110) eta /\
         ns_bp_deta (ns_momJ (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                             (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)) (&110) eta =
           ns_bp_deta (ns_momJ Fp U) (&110) eta /\
         ns_bp_deta (ns_momS (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                             (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)) (&110) eta =
           ns_bp_deta (ns_momS Fp U) (&110) eta /\
         ns_bp_deta (ns_momCp (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)) (&110) eta =
           ns_bp_deta (ns_momCp Fp) (&110) eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SV NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `F2 = p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3` THEN
  ABBREV_TAC `U2 = p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2` THEN
  SUBGOAL_THEN `!w:real^2. w$1 <= &110 ==> (Fp:real^2->real^1) w = F2 w /\ (U:real^2->real^1) w = U2 w`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["F2"; "U2"] THEN
    MP_TAC(ISPECL [`C:real`; `Ts:real`; `Pstar:real`; `&110 * (C * Pstar) pow 10`;
                   `Fp:real^2->real^1`; `U:real^2->real^1`; `y1:real->real`; `y2:real->real`;
                   `y3:real->real`; `a1:real->real`; `a2:real->real`; `w:real^2`]
                  NS_T46P410C_F2_LEFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[p410c_Y0] THEN
      UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x e. &0 <= x /\ x <= &110 /\ abs e <= &1
                ==> ns_momM (U:real^2->real^1) x e = ns_momM U2 x e /\
                    ns_momI (Fp:real^2->real^1) x e = ns_momI F2 x e /\
                    ns_momJ Fp U x e = ns_momJ F2 U2 x e /\
                    ns_momS Fp U x e = ns_momS F2 U2 x e /\
                    ns_momCp Fp x e = ns_momCp F2 x e`
  (LABEL_TAC "agree") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_MOM_AGREE THEN
    EXISTS_TAC `&110` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "agree" (MP_TAC o SPECL [`&110`; `eta:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN `smooth_map_on Bx (Fp:real^2->real^1) /\ smooth_map_on Bx (U:real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
    REWRITE_TAC[p410c_setup; p410c_ctx; p410c_exitV] THEN STRIP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`]
                NS_T46P410C_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IMP_CONJ]) THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `F2:real^2->real^1`; `U2:real^2->real^1`]
                NS_T46P410C_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IMP_CONJ]) THEN
  SUBGOAL_THEN `open (Bx INTER {w:real^2 | &0 < w$1}) /\ vector[&110; eta] IN Bx INTER {w:real^2 | &0 < w$1}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN
      ASM_REWRITE_TAC[REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT];
      REWRITE_TAC[IN_INTER; IN_ELIM_THM; VECTOR_2] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `&111 <= R` THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46P410C_DETA_CLOSED THEN
  MAP_EVERY EXISTS_TAC [`&110`; `Bx INTER {w:real^2 | &0 < w$1}`] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ARITH `&0 < &110`] THEN
  REPEAT STRIP_TAC THEN USE_THEN "agree" (MP_TAC o SPECL [`x:real`; `e:real`]) THEN
  ASM_SIMP_TAC[]);;

(* int_a^b (x / 110)^(-4/5) dx = 550 ((b / 110)^(1/5) - (a / 110)^(1/5)).        *)
let NS_T46P410C_POW45_INT = prove
 (`!a b. &0 < a /\ a <= b
     ==> ((\x. exp(--(&4 / &5) * log(x / &110))) has_real_integral
          (&550 * exp(&1 / &5 * log(b / &110)) - &550 * exp(&1 / &5 * log(a / &110))))
         (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. &550 * exp(&1 / &5 * log(x / &110))`;
                 `\x. exp(--(&4 / &5) * log(x / &110))`; `a:real`; `b:real`]
                REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  SUBGOAL_THEN `&0 < x / &110` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN UNDISCH_TAC `&0 < a` THEN UNDISCH_TAC `a <= x` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(DISCH_ALL(NS_T46P410C_RDERIV [] `\x. &550 * exp(&1 / &5 * log(x / &110))` `x:real`)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410C_DERIV_EQ THEN
  SUBGOAL_THEN `exp(--(&4 / &5) * log(x / &110)) =
                exp(&1 / &5 * log(x / &110)) * inv(exp(log(x / &110)))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_NEG; GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[EXP_LOG] THEN UNDISCH_TAC `&0 < x / &110` THEN CONV_TAC REAL_FIELD);;

(* Pointwise bounds on [110, XR], given the transition is small:              *)
(* 2 (B + 2) 110 e^Ts e^(2B) <= C^2.                                          *)
let NS_T46P410C_PB = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R x eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &2 * (B + &2) * (&110 * exp Ts) * exp(&2 * B) <= C pow 2 /\
     &110 <= x /\ x <= &110 * (C * Pstar) pow 10 /\ abs eta <= &1
     ==> &0 < ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta /\
         abs(ns_pv (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) x eta) <= &41 / &10 /\
         abs(ns_peta (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) x eta) <= &41 / &10 /\
         ns_profE (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta pow 2 <=
           &1 + &101 / &100 * Pstar pow 2 /\
         ns_profE (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta pow 2 *
         abs(ns_peta (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta /
             ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta) <=
           &1 + &102 / &100 * Pstar pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SV NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (p410c_SV @ [`x:real`; `eta:real`]) NS_T46P410C_GLOBAL_PT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `abs(ns_pv (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) x eta - &4 * eta) <= &1 / &20` THEN
    UNDISCH_TAC `abs eta <= &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `abs(ns_peta (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) x eta - &4) <= &1 / &20` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `F2 = p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3` THEN
  ABBREV_TAC `E2 = ns_profE (F2:real^2->real^1) x eta pow 2` THEN
  ABBREV_TAC `r = abs(ns_peta (F2:real^2->real^1) x eta / ns_pv F2 x eta)` THEN
  SUBGOAL_THEN `&0 <= E2 /\ &0 <= r` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["E2"; "r"] THEN REWRITE_TAC[REAL_LE_POW_2; REAL_ABS_POS]; ALL_TAC] THEN
  ASM_CASES_TAC `x <= &110 * exp Ts` THENL
   [MP_TAC(SPECL (p410c_SV @ [`x:real`; `eta:real`]) NS_T46P410C_TR_PT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(B + &2) * (&2 * x * exp(&2 * B) / C pow 2) <= &1` ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 < C pow 2` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `b * (&2 * x * e / c) = (&2 * b * x * e) / c`] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&2 * (B + &2) * (&110 * exp Ts) * exp(&2 * B)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ARITH `&0 <= &2`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 < B` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      ALL_TAC] THEN
    ABBREV_TAC `q = &2 * x * exp(&2 * B) / C pow 2` THEN
    SUBGOAL_THEN `E2 * r <= q * (B + &2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= Pstar pow 2` ASSUME_TAC THENL [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= B * q` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 < B` THEN REAL_ARITH_TAC;
        MAP_EVERY UNDISCH_TAC [`&0 <= E2`; `E2 <= q`] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`E2 * r <= q * (B + &2)`; `(B + &2) * q <= &1`; `E2 <= q`;
                           `&0 <= B * q`; `&0 <= Pstar pow 2`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&110 * exp Ts <= x` ASSUME_TAC THENL
   [UNDISCH_TAC `~(x <= &110 * exp Ts)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL (p410c_SV @ [`x:real`; `eta:real`]) NS_T46P410C_FAR_PT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
  REWRITE_TAC[p410c_setup] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `&110 * (C * Pstar) pow 10`; `tau:real`; `O2:real^1->bool`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                `y2':real->real`; `y3':real->real`; `Kb:real`; `W:real^2->bool`;
                `x:real`; `eta:real`] NS_T46P410C_PT_PACK2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN
    MAP_EVERY UNDISCH_TAC [`&110 * exp Ts <= x`; `&0 < Ts`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_T46P410C_SS_ONE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `E2 * r <= (&101 / &100 * Pstar pow 2) * (&1 + &1 / &400)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `r <= (&1 - &1) * B + &1 + &1 / &400` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Pstar pow 2` ASSUME_TAC THENL [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`E2 * r <= (&101 / &100 * Pstar pow 2) * (&1 + &1 / &400)`;
                         `E2 <= &101 / &100 * Pstar pow 2`; `&0 <= Pstar pow 2`] THEN
  REAL_ARITH_TAC);;

(* Continuity of the profile values along an X-segment in the open set.        *)
let NS_T46P410C_CONT4 = prove
 (`!V (Fq:real^2->real^1) (U:real^2->real^1) eta s.
     open V /\ smooth_map_on V Fq /\ smooth_map_on V U /\ (!x. x IN s ==> vector[x;eta] IN V)
     ==> (\x. ns_pv U x eta) real_continuous_on s /\ (\x. ns_peta U x eta) real_continuous_on s /\
         (\x. ns_pv Fq x eta) real_continuous_on s /\ (\x. ns_peta Fq x eta) real_continuous_on s`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NSMF_PV_CONT; MATCH_MP_TAC NSMF_PETA_CONT;
    MATCH_MP_TAC NSMF_PV_CONT; MATCH_MP_TAC NSMF_PETA_CONT] THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]);;

(* Crude bounds of M, M_eta, S, S_eta on [110, min(R, XR)].                    *)
let NS_T46P410C_MOMB = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R X eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &2 * (B + &2) * (&110 * exp Ts) * exp(&2 * B) <= C pow 2 /\
     &110 <= X /\ X <= R /\ X <= &110 * (C * Pstar) pow 10 /\ abs eta <= &1
     ==> abs(ns_momM (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) X eta) <= B + &41 / &10 * X /\
         abs(ns_bp_deta (ns_momM (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)) X eta) <=
           B + &41 / &10 * X /\
         abs(ns_momS (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                     (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) X eta) <=
           B + (&18 + Pstar pow 2) * X /\
         abs(ns_bp_deta (ns_momS (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                                 (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)) X eta) <=
           B + (&35 + &2 * Pstar pow 2) * X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SV NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe`
  ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
    SIMP_TAC[p410c_setup];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `eta:real`] NS_T46P410C_EXIT_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (p410c_SV @ [`eta:real`]) NS_T46P410C_MOM110) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL (p410c_SV @ [`X:real`; `eta:real`]) NS_T46P410C_PB) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `!x. &110 <= x /\ x <= X
        ==> &0 < ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta /\
            abs(ns_pv (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) x eta) <= &41 / &10 /\
            abs(ns_peta (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) x eta) <= &41 / &10 /\
            ns_profE (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta pow 2 <=
              &1 + &101 / &100 * Pstar pow 2 /\
            ns_profE (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta pow 2 *
            abs(ns_peta (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta /
                ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta) <=
              &1 + &102 / &100 * Pstar pow 2`
  (LABEL_TAC "pb") THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL (p410c_SV @ [`x:real`; `eta:real`]) NS_T46P410C_PB) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`x <= X`; `X <= &110 * (C * Pstar) pow 10`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `F2 = p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3` THEN
  ABBREV_TAC `U2 = p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2` THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `F2:real^2->real^1`; `U2:real^2->real^1`; `&110`; `X:real`;
                 `eta:real`] NS_T46P410C_MOM_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_ARITH `&0 < &110`] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&110 <= X` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x. x IN real_interval[&110,X] ==> vector[x;eta]:real^2 IN Bx` ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`&110 <= x`; `x <= X`; `X <= R`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `F2:real^2->real^1`; `U2:real^2->real^1`; `eta:real`;
                 `real_interval[&110,X]`] NS_T46P410C_CONT4) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN real_interval[&110,X]
                    ==> ns_profE (F2:real^2->real^1) x eta pow 2 = &2 * x * ns_pv F2 x eta pow 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NSMF_PROFE_SQ THEN
    UNDISCH_TAC `&110 <= x` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `abs a <= B /\ abs i <= K * (X - &110) /\ &0 <= K
                             ==> abs(a + i) <= B + K * X`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_T46P410C_INT_ABS_BOUND THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "pb" (MP_TAC o SPEC `x:real`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    MATCH_MP_TAC(REAL_ARITH `abs a <= B /\ abs i <= K * (X - &110) /\ &0 <= K
                             ==> abs(a + i) <= B + K * X`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_T46P410C_INT_ABS_BOUND THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "pb" (MP_TAC o SPEC `x:real`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    MATCH_MP_TAC(REAL_ARITH `abs a <= B /\ abs i <= K * (X - &110) /\ &0 <= K
                             ==> abs(a + i) <= B + K * X`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC; MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_T46P410C_INT_ABS_BOUND THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
      EXISTS_TAC `\x. ns_pv (U2:real^2->real^1) x eta pow 2 - (&2 * x * ns_pv (F2:real^2->real^1) x eta pow 2) / &2` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_T46P410C_REAL_CONT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "pb" (MP_TAC o SPEC `x:real`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ns_pv (U2:real^2->real^1) x eta pow 2 <= (&41 / &10) pow 2` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN
        UNDISCH_TAC `abs(ns_pv (U2:real^2->real^1) x eta) <= &41 / &10` THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPEC `ns_pv (U2:real^2->real^1) x eta` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `ns_profE (F2:real^2->real^1) x eta` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN
      UNDISCH_TAC `ns_profE (F2:real^2->real^1) x eta pow 2 <= &1 + &101 / &100 * Pstar pow 2` THEN
      REAL_ARITH_TAC];
    MATCH_MP_TAC(REAL_ARITH `abs a <= B /\ abs i <= K * (X - &110) /\ &0 <= K
                             ==> abs(a + i) <= B + K * X`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC; MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_T46P410C_INT_ABS_BOUND THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_T46P410C_REAL_CONT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "pb" (MP_TAC o SPEC `x:real`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      SUBGOAL_THEN `x IN real_interval[&110,X]` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[IN_REAL_INTERVAL]; ALL_TAC] THEN
      SUBGOAL_THEN `abs(&2 * x * ns_pv (F2:real^2->real^1) x eta * ns_peta F2 x eta) =
                    ns_profE F2 x eta pow 2 * abs(ns_peta F2 x eta / ns_pv F2 x eta)` ASSUME_TAC THENL
       [FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `x IN real_interval[&110,X]`)]) THEN
        REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NUM; REAL_ABS_POW] THEN
        SUBGOAL_THEN `abs x = x /\ abs(ns_pv (F2:real^2->real^1) x eta) = ns_pv F2 x eta`
        (fun th -> REWRITE_TAC[th]) THENL
         [CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < y ==> abs y = y`) THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `x IN real_interval[&110,X]` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
          REAL_ARITH_TAC;
          ALL_TAC] THEN
        UNDISCH_TAC `&0 < ns_pv (F2:real^2->real^1) x eta` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      SUBGOAL_THEN `abs(&2 * ns_pv (U2:real^2->real^1) x eta * ns_peta U2 x eta) <= &2 * (&41 / &10) * (&41 / &10)`
      MP_TAC THENL
       [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        REWRITE_TAC[REAL_ARITH `&0 <= &2`] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_REWRITE_TAC[REAL_ABS_POS];
        ALL_TAC] THEN
      MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN
      UNDISCH_TAC `ns_profE (F2:real^2->real^1) x eta pow 2 *
                   abs(ns_peta F2 x eta / ns_pv F2 x eta) <= &1 + &102 / &100 * Pstar pow 2` THEN
      UNDISCH_TAC `abs(&2 * x * ns_pv (F2:real^2->real^1) x eta * ns_peta F2 x eta) =
                   ns_profE F2 x eta pow 2 * abs(ns_peta F2 x eta / ns_pv F2 x eta)` THEN
      REAL_ARITH_TAC]]);;

(* Integrals over far subintervals of [110 e^Ts, XR] of functions dominated by  *)
(* K F^2: at most K (101/40) Pstar^2.                                          *)
let NS_T46P410C_FAR_INT = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R (g:real->real) K a b eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &110 * exp Ts <= a /\ a <= b /\ b <= &110 * (C * Pstar) pow 10 /\ abs eta <= &1 /\
     &0 <= K /\ g real_integrable_on real_interval[a,b] /\
     (!x. a <= x /\ x <= b
          ==> abs(g x) <= K * ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta pow 2)
     ==> abs(real_integral (real_interval[a,b]) g) <= K * &101 / &40 * Pstar pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SV NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL
   [MP_TAC(SPEC `Ts:real` REAL_EXP_POS_LT) THEN UNDISCH_TAC `&110 * exp Ts <= a` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `k = K * (&101 / &100) / (&220 * C pow 2)` THEN
  SUBGOAL_THEN `&0 <= k` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_ARITH `&0 <= &101 / &100`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ARITH `&0 <= &220`; REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `b:real`] NS_T46P410C_POW45_INT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o BETA_RULE o SPEC `k:real` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  MP_TAC(ISPECL [`g:real->real`; `\x. k * exp(--(&4 / &5) * log(x / &110))`; `real_interval[a,b]`]
                REAL_INTEGRAL_ABS_BOUND_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[real_integrable_on] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `K * ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta pow 2` THEN
    CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL (p410c_SV @ [`x:real`; `eta:real`]) NS_T46P410C_FAR_PT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`&110 * exp Ts <= a`; `a <= x`; `x <= b`;
                             `b <= &110 * (C * Pstar) pow 10`] THEN REAL_ARITH_TAC;
      STRIP_TAC] THEN
    EXPAND_TAC "k" THEN
    REWRITE_TAC[REAL_ARITH `(K * c / d) * e = K * (c * e / d)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MP_TAC(SPECL [`C:real`; `Pstar:real`; `b:real`] NS_T46P410C_EXPL5) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`&0 < a`; `a <= b`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MP_TAC(SPEC `&1 / &5 * log(a / &110)` REAL_EXP_POS_LE) THEN DISCH_TAC THEN
  SUBGOAL_THEN `k * (&550 * exp(&1 / &5 * log(b / &110)) - &550 * exp(&1 / &5 * log(a / &110))) <=
                k * (&550 * (C * Pstar) pow 2)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`exp(&1 / &5 * log(b / &110)) <= (C * Pstar) pow 2`;
                           `&0 <= exp(&1 / &5 * log(a / &110))`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y = z ==> x <= y ==> x <= z`) THEN
  EXPAND_TAC "k" THEN REWRITE_TAC[REAL_POW_MUL] THEN
  SUBGOAL_THEN `&0 < C pow 2` MP_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

(* |F_eta / F| <= 1 + 1/400 in the far region.                                 *)
let NS_T46P410C_FETA_FAR = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R x eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &110 * exp Ts <= x /\ abs eta <= &1
     ==> abs(ns_peta (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta /
             ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta) <=
         &1 + &1 / &400`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SV NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
  REWRITE_TAC[p410c_setup] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `&110 * (C * Pstar) pow 10`; `tau:real`; `O2:real^1->bool`;
                `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`;
                `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`;
                `y2':real->real`; `y3':real->real`; `Kb:real`; `W:real^2->bool`;
                `x:real`; `eta:real`] NS_T46P410C_PT_PACK2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN
    MAP_EVERY UNDISCH_TAC [`&110 * exp Ts <= x`; `&0 < Ts`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
  ASM_SIMP_TAC[NS_T46P410C_SS_ONE] THEN REAL_ARITH_TAC);;

(* Crude bounds of Cp and Cp_eta on [110 e^Ts, min(R, XR)].                    *)
let NS_T46P410C_MOMB_C = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R X eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &2 * (B + &2) * (&110 * exp Ts) * exp(&2 * B) <= C pow 2 /\
     &110 * exp Ts <= X /\ X <= R /\ X <= &110 * (C * Pstar) pow 10 /\ abs eta <= &1
     ==> abs(ns_momCp (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) X eta) <=
           &2 + &3 * Pstar pow 2 /\
         abs(ns_bp_deta (ns_momCp (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)) X eta) <=
           &2 + &6 * Pstar pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SV NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe`
  ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
    SIMP_TAC[p410c_setup];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `eta:real`] NS_T46P410C_EXIT_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (p410c_SV @ [`eta:real`]) NS_T46P410C_MOM110) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= C pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `B <= C pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&2 * (B + &2) * (&110 * exp Ts) * exp(&2 * B)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&1 <= exp(&2 * B) /\ &110 <= &110 * exp Ts` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPEC `&2 * B` REAL_EXP_LE_X) THEN UNDISCH_TAC `&0 < B` THEN REAL_ARITH_TAC;
        MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN UNDISCH_TAC `&0 < Ts` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&110 * &1 <= (&110 * exp Ts) * exp(&2 * B)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (B + &2) * ((&110 * exp Ts) * exp(&2 * B) - &110)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 < B` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `&110 * &1 <= x ==> &0 <= x - &110`) THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    UNDISCH_TAC `&0 < B` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_momCp (Fp:real^2->real^1) (&110) eta) <= &1 /\
                abs(ns_bp_deta (ns_momCp (Fp:real^2->real^1)) (&110) eta) <= &1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < C pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THEN
    ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_LMUL_EQ (ASSUME `&0 < (C:real) pow 2`))] THEN
    UNDISCH_TAC `B <= (C:real) pow 2` THEN
    MAP_EVERY UNDISCH_TAC [`C pow 2 * abs(ns_momCp (Fp:real^2->real^1) (&110) eta) <= B`;
                           `C pow 2 * abs(ns_bp_deta (ns_momCp (Fp:real^2->real^1)) (&110) eta) <= B`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Xt = &110 * exp Ts` THEN
  SUBGOAL_THEN `&110 <= Xt` ASSUME_TAC THENL
   [EXPAND_TAC "Xt" THEN MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN
    UNDISCH_TAC `&0 < Ts` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &110 <= x /\ x <= Xt
                    ==> ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta pow 2 <=
                          exp(&2 * B) / C pow 2 /\
                        abs(ns_peta (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta /
                            ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta) <=
                          B + &2 /\
                        &0 < ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta`
  (LABEL_TAC "tr") THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL (p410c_SV @ [`x:real`; `eta:real`]) NS_T46P410C_TR_PT) THEN
    MP_TAC(SPECL (p410c_SV @ [`x:real`; `eta:real`]) NS_T46P410C_GLOBAL_PT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3`;
                   `x:real`; `eta:real`] NSMF_PROFE_SQ) THEN
    ANTS_TAC THENL [UNDISCH_TAC `&110 <= x` THEN REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&2 * x * ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta pow 2 <=
                 &2 * x * exp(&2 * B) / C pow 2` THEN
    SUBGOAL_THEN `&0 < &2 * x` MP_TAC THENL
     [UNDISCH_TAC `&110 <= x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&2 * x * a = (&2 * x) * a`] THEN
    SIMP_TAC[REAL_LE_LMUL_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. Xt <= x /\ x <= X
                    ==> abs(ns_peta (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta /
                            ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta) <=
                          &1 + &1 / &400 /\
                        &0 < ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x eta`
  (LABEL_TAC "far") THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL (p410c_SV @ [`x:real`; `eta:real`]) NS_T46P410C_FETA_FAR) THEN
    MP_TAC(SPECL (p410c_SV @ [`x:real`; `eta:real`]) NS_T46P410C_GLOBAL_PT) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&110 <= x` (fun th -> REWRITE_TAC[th]) THENL
     [MAP_EVERY UNDISCH_TAC [`&110 <= Xt`; `Xt <= x`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(B + &2) * (exp(&2 * B) / C pow 2) * Xt <= &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < C pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `b * (e / c) * x = (b * x * e) / c`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
    UNDISCH_TAC `&2 * (B + &2) * Xt * exp(&2 * B) <= C pow 2` THEN
    MP_TAC(SPEC `&2 * B` REAL_EXP_POS_LE) THEN
    SUBGOAL_THEN `&0 <= (B + &2) * Xt * exp(&2 * B)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 < B` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        UNDISCH_TAC `&110 <= Xt` THEN REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= exp(&2 * B) / C pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_POW_2]; ALL_TAC] THEN
  ABBREV_TAC `F2 = p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3` THEN
  ABBREV_TAC `U2 = p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2` THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `F2:real^2->real^1`; `U2:real^2->real^1`; `&110`; `X:real`;
                 `eta:real`] NS_T46P410C_MOM_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_ARITH `&0 < &110`] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&110 <= Xt`; `Xt <= X`] THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`&110 <= Xt`; `Xt <= X`] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `F2:real^2->real^1`; `U2:real^2->real^1`; `eta:real`;
                 `real_interval[&110,X]`] NS_T46P410C_CONT4) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`&110 <= x`; `x <= X`; `X <= R`] THEN
    REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `(\x. ns_pv (F2:real^2->real^1) x eta pow 2) real_integrable_on real_interval[&110,X] /\
                (\x. &2 * ns_pv (F2:real^2->real^1) x eta * ns_peta F2 x eta)
                  real_integrable_on real_interval[&110,X]` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_T46P410C_REAL_CONT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!g. g real_integrable_on real_interval[&110,X]
                    ==> real_integral (real_interval[&110,X]) g =
                        real_integral (real_interval[&110,Xt]) g +
                        real_integral (real_interval[Xt,X]) g /\
                        g real_integrable_on real_interval[&110,Xt] /\
                        g real_integrable_on real_interval[Xt,X]`
  (LABEL_TAC "split") THENL
   [REPEAT STRIP_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN MAP_EVERY EXISTS_TAC [`&110`; `X:real`] THEN
      ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
      MAP_EVERY UNDISCH_TAC [`&110 <= Xt`; `Xt <= X`] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN MAP_EVERY EXISTS_TAC [`&110`; `X:real`] THEN
      ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
      MAP_EVERY UNDISCH_TAC [`&110 <= Xt`; `Xt <= X`] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "split" (fun th -> MP_TAC(MATCH_MP th (ASSUME
      `(\x. ns_pv (F2:real^2->real^1) x eta pow 2) real_integrable_on real_interval[&110,X]`))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abs(real_integral (real_interval[&110,Xt]) (\x. ns_pv (F2:real^2->real^1) x eta pow 2)) <=
                  exp(&2 * B) / C pow 2 * (Xt - &110)` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46P410C_INT_ABS_BOUND THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN USE_THEN "tr" (MP_TAC o SPEC `x:real`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[REAL_ABS_POW; REAL_POW2_ABS] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL (p410c_SV @ [`\x. ns_pv (F2:real^2->real^1) x eta pow 2`; `&1`; `Xt:real`; `X:real`;
                              `eta:real`]) NS_T46P410C_FAR_INT) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_POS] THEN ANTS_TAC THENL
     [REWRITE_TAC[REAL_MUL_LID; REAL_ABS_POW; REAL_POW2_ABS; REAL_LE_REFL]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `exp(&2 * B) / C pow 2 * (Xt - &110) <= &1` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(B + &2) * (exp(&2 * B) / C pow 2) * Xt` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= e * x /\ &0 <= (B + &1) * e * x /\ &0 <= e * &110
                               ==> e * (x - &110) <= (B + &2) * e * x`) THEN
      REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`&110 <= Xt`; `&0 < B`] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`abs(ns_momCp (Fp:real^2->real^1) (&110) eta) <= &1`;
      `abs(real_integral (real_interval[&110,Xt]) (\x. ns_pv (F2:real^2->real^1) x eta pow 2)) <=
       exp(&2 * B) / C pow 2 * (Xt - &110)`;
      `abs(real_integral (real_interval[Xt,X]) (\x. ns_pv (F2:real^2->real^1) x eta pow 2)) <=
       &1 * &101 / &40 * Pstar pow 2`;
      `exp(&2 * B) / C pow 2 * (Xt - &110) <= &1`] THEN
    MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "split" (fun th -> MP_TAC(MATCH_MP th (ASSUME
    `(\x. &2 * ns_pv (F2:real^2->real^1) x eta * ns_peta F2 x eta)
       real_integrable_on real_interval[&110,X]`))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs(real_integral (real_interval[&110,Xt])
                     (\x. &2 * ns_pv (F2:real^2->real^1) x eta * ns_peta F2 x eta)) <=
                (&2 * (B + &2) * (exp(&2 * B) / C pow 2)) * (Xt - &110)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410C_INT_ABS_BOUND THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "tr" (MP_TAC o SPEC `x:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs(&2 * ns_pv (F2:real^2->real^1) x eta * ns_peta F2 x eta) =
                  &2 * ns_pv F2 x eta pow 2 * abs(ns_peta F2 x eta / ns_pv F2 x eta)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NUM] THEN
      SUBGOAL_THEN `abs(ns_pv (F2:real^2->real^1) x eta) = ns_pv F2 x eta` SUBST1_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 < y ==> abs y = y`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `&0 < ns_pv (F2:real^2->real^1) x eta` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `(&2 * a * r <= &2 * b * e) <=> a * r <= e * b`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2; REAL_ABS_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL (p410c_SV @ [`\x. &2 * ns_pv (F2:real^2->real^1) x eta * ns_peta F2 x eta`;
                            `&2 * (&1 + &1 / &400)`; `Xt:real`; `X:real`; `eta:real`])
               NS_T46P410C_FAR_INT) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN USE_THEN "far" (MP_TAC o SPEC `x:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs(&2 * ns_pv (F2:real^2->real^1) x eta * ns_peta F2 x eta) =
                  &2 * ns_pv F2 x eta pow 2 * abs(ns_peta F2 x eta / ns_pv F2 x eta)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NUM] THEN
      SUBGOAL_THEN `abs(ns_pv (F2:real^2->real^1) x eta) = ns_pv F2 x eta` SUBST1_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 < y ==> abs y = y`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `&0 < ns_pv (F2:real^2->real^1) x eta` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `(&2 * a * r <= (&2 * k) * a') <=> a * r <= a' * k`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(&2 * (B + &2) * (exp(&2 * B) / C pow 2)) * (Xt - &110) <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * ((B + &2) * (exp(&2 * B) / C pow 2) * Xt)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= b * e * &110 ==> (&2 * b * e) * (x - &110) <= &2 * (b * e * x)`) THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < B` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(B + &2) * (exp(&2 * B) / C pow 2) * Xt <= &1 / &2` MP_TAC THENL
     [SUBGOAL_THEN `&0 < C pow 2` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `b * (e / c) * x = (b * x * e) / c`] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      UNDISCH_TAC `&2 * (B + &2) * Xt * exp(&2 * B) <= C pow 2` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`abs(ns_bp_deta (ns_momCp (Fp:real^2->real^1)) (&110) eta) <= &1`;
    `abs(real_integral (real_interval[&110,Xt])
          (\x. &2 * ns_pv (F2:real^2->real^1) x eta * ns_peta F2 x eta)) <=
     (&2 * (B + &2) * (exp(&2 * B) / C pow 2)) * (Xt - &110)`;
    `abs(real_integral (real_interval[Xt,X])
          (\x. &2 * ns_pv (F2:real^2->real^1) x eta * ns_peta F2 x eta)) <=
     (&2 * (&1 + &1 / &400)) * &101 / &40 * Pstar pow 2`;
    `(&2 * (B + &2) * (exp(&2 * B) / C pow 2)) * (Xt - &110) <= &1`] THEN
  MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* The algebra of the bound N0 = 100 + 4 P0 + 20 Pstar^2 of the moment form    *)
(* of Ns, from bounds of M, M_eta, S, S_eta (relative to X), U and the pressure. *)
let NS_T46P410C_NM_ALG = prove
 (`!h e u M Me S Se X Pv Pe P0 P2.
     &0 < h /\ h < &1 / &100 /\ abs e <= &1 /\ &0 < X /\
     abs u <= &41 / &10 /\
     abs M <= &46 / &10 * X /\ abs Me <= &46 / &10 * X /\
     abs S <= (&37 / &2 + P2) * X /\ abs Se <= (&71 / &2 + &2 * P2) * X /\
     abs Pv <= P0 + &2 + &3 * P2 /\ abs Pe <= P0 + &2 + &6 * P2 /\ &0 <= P0 /\ &0 <= P2
     ==> abs(--((&1 - (&2 * (&1 / &2 - h) * e * M + (&1 - e pow 2) * Me) / X) * u) +
             ((&1 / &2 - h) * (M - e * Me) + &4 * h * e * S - (&1 - e pow 2) * Se) / X +
             &4 * (&1 / &2 + h) * e * Pv - (&1 - e pow 2) * Pe)
         <= &100 + &4 * P0 + &20 * P2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(M / X) <= &46 / &10 /\ abs(Me / X) <= &46 / &10 /\
                abs(S / X) <= &37 / &2 + P2 /\ abs(Se / X) <= &71 / &2 + &2 * P2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < X ==> abs X = X`; REAL_LE_LDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `--((&1 - (&2 * (&1 / &2 - h) * e * M + (&1 - e pow 2) * Me) / X) * u) +
    ((&1 / &2 - h) * (M - e * Me) + &4 * h * e * S - (&1 - e pow 2) * Se) / X +
    &4 * (&1 / &2 + h) * e * Pv - (&1 - e pow 2) * Pe =
    --((&1 - (&2 * (&1 / &2 - h) * (e * (M / X)) + (&1 - e pow 2) * (Me / X))) * u) +
    ((&1 / &2 - h) * (M / X - e * (Me / X)) + &4 * h * (e * (S / X)) - (&1 - e pow 2) * (Se / X)) +
    &4 * (&1 / &2 + h) * (e * Pv) - (&1 - e pow 2) * Pe`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ABBREV_TAC `m = M / X` THEN ABBREV_TAC `me = Me / X` THEN
  ABBREV_TAC `s = S / X` THEN ABBREV_TAC `se = Se / X` THEN
  SUBGOAL_THEN `&0 <= &1 - e pow 2 /\ &1 - e pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `abs e`] REAL_POW_1_LE) THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_POW2_ABS] THEN
    MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = &1 - e pow 2` THEN
  (* products with |e| <= 1 and 0 <= d <= 1 *)
  SUBGOAL_THEN `!x c. abs x <= c ==> abs(e * x) <= c /\ abs(d * x) <= c` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * abs x` THEN
    (CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS]; ASM_REAL_ARITH_TAC]) THEN
    UNDISCH_TAC `&0 <= d` THEN UNDISCH_TAC `d <= &1` THEN UNDISCH_TAC `abs e <= &1` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(e * m) <= &46 / &10 /\ abs(d * me) <= &46 / &10 /\ abs(e * me) <= &46 / &10 /\
                abs(e * s) <= &37 / &2 + P2 /\ abs(d * se) <= &71 / &2 + &2 * P2 /\
                abs(e * Pv) <= P0 + &2 + &3 * P2 /\ abs(d * Pe) <= P0 + &2 + &6 * P2`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the factors D = 1/2 - h, h, A = 1/2 + h *)
  SUBGOAL_THEN `!x c. abs x <= c ==> abs((&1 / &2 - h) * x) <= &1 / &2 * c /\
                                      abs(h * x) <= &1 / &100 * c /\
                                      abs((&1 / &2 + h) * x) <= &51 / &100 * c`
  (LABEL_TAC "Dh") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs(&1 / &2 - h) <= &1 / &2 /\ abs h <= &1 / &100 /\ abs(&1 / &2 + h) <= &51 / &100`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < h`; `h < &1 / &100`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  ABBREV_TAC `W = &1 - (&2 * (&1 / &2 - h) * (e * m) + d * me)` THEN
  SUBGOAL_THEN `abs W <= &102 / &10` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    USE_THEN "Dh" (fun th -> MP_TAC(CONJUNCT1(MATCH_MP th (ASSUME `abs(e * m) <= &46 / &10`)))) THEN
    MAP_EVERY UNDISCH_TAC [`abs(d * me) <= &46 / &10`] THEN
    REWRITE_TAC[REAL_ABS_BOUNDS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(W * u) <= &102 / &10 * &41 / &10` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(m - e * me) <= &92 / &10` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`abs m <= &46 / &10`; `abs(e * me) <= &46 / &10`] THEN
    REWRITE_TAC[REAL_ABS_BOUNDS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "Dh" (fun th -> MP_TAC(CONJUNCT1(MATCH_MP th (ASSUME `abs(m - e * me) <= &92 / &10`)))) THEN
  USE_THEN "Dh" (fun th -> MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP th
    (ASSUME `abs(e * s) <= &37 / &2 + P2`))))) THEN
  USE_THEN "Dh" (fun th -> MP_TAC(CONJUNCT2(CONJUNCT2(MATCH_MP th
    (ASSUME `abs(e * Pv) <= P0 + &2 + &3 * P2`))))) THEN
  REPEAT DISCH_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`abs(W * u) <= &102 / &10 * &41 / &10`;
    `abs((&1 / &2 - h) * (m - e * me)) <= &1 / &2 * &92 / &10`;
    `abs(h * (e * s)) <= &1 / &100 * (&37 / &2 + P2)`;
    `abs(d * se) <= &71 / &2 + &2 * P2`;
    `abs((&1 / &2 + h) * (e * Pv)) <= &51 / &100 * (P0 + &2 + &3 * P2)`;
    `abs(d * Pe) <= P0 + &2 + &6 * P2`; `&0 <= P0`; `&0 <= P2`] THEN
  REWRITE_TAC[REAL_ABS_BOUNDS] THEN REAL_ARITH_TAC);;

(* |Ns| <= N0 = 100 + 4 P0 + 20 Pstar^2 on [XR / 2000, min(R, XR)].             *)
let NS_T46P410C_NM_BOUND = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R X eta P0 d.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &2 * (B + &2) * (&110 * exp Ts) * exp(&2 * B) <= C pow 2 /\
     &2 * B <= (&110 * (C * Pstar) pow 10) / &2000 /\
     (&110 * (C * Pstar) pow 10) / &2000 <= X /\ X <= R /\ X <= &110 * (C * Pstar) pow 10 /\
     abs eta <= &1 /\
     (Pi0 has_real_derivative d) (atreal eta) /\ abs(Pi0 eta) <= P0 /\ abs d <= P0
     ==> abs(ns_bp_Nm h (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                        (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)
                        (ns_bp_press Pi0 (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3))
                        X eta) <= &100 + &4 * P0 + &20 * Pstar pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SV NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&110 * exp Ts <= X /\ &110 <= X /\ &2 * B <= X /\ &0 < X` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN
    MAP_EVERY UNDISCH_TAC [`(&110 * (C * Pstar) pow 10) / &2000 <= X`;
                           `&110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &4000`;
                           `&110 * &4000 <= &110 * (C * Pstar) pow 10`;
                           `&2 * B <= (&110 * (C * Pstar) pow 10) / &2000`; `&0 < Ts`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL (p410c_SV @ [`X:real`; `eta:real`]) NS_T46P410C_MOMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (p410c_SV @ [`X:real`; `eta:real`]) NS_T46P410C_MOMB_C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (p410c_SV @ [`X:real`; `eta:real`]) NS_T46P410C_GLOBAL_PT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`;
                 `p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3`;
                 `p410c_U2 (&110 * (C * Pstar) pow 10) (U:real^2->real^1) a1 a2`;
                 `Pi0:real->real`; `d:real`; `X:real`; `eta:real`] NS_T46P410C_PRESS_PETA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < X` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  REWRITE_TAC[ns_bp_Nm; ns_bp_Wm; ns_dd] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46P410C_NM_ALG THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `abs(ns_pv (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) X eta - &4 * eta) <= &1 / &20` THEN
    UNDISCH_TAC `abs eta <= &1` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `abs(ns_momM (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) X eta) <= B + &41 / &10 * X` THEN
    UNDISCH_TAC `&2 * B <= X` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `abs(ns_bp_deta (ns_momM (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)) X eta) <=
                 B + &41 / &10 * X` THEN
    UNDISCH_TAC `&2 * B <= X` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `abs(ns_momS (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                             (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) X eta) <=
                 B + (&18 + Pstar pow 2) * X` THEN
    UNDISCH_TAC `&2 * B <= X` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `abs(ns_bp_deta (ns_momS (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                                         (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)) X eta) <=
                 B + (&35 + &2 * Pstar pow 2) * X` THEN
    UNDISCH_TAC `&2 * B <= X` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `abs(ns_momCp (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) X eta) <=
                 &2 + &3 * Pstar pow 2` THEN
    UNDISCH_TAC `abs((Pi0:real->real) eta) <= P0` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `abs(ns_bp_deta (ns_momCp (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)) X eta) <=
                 &2 + &6 * Pstar pow 2` THEN
    UNDISCH_TAC `abs(d:real) <= P0` THEN REAL_ARITH_TAC;
    MP_TAC(SPEC `(Pi0:real->real) eta` REAL_ABS_POS) THEN
    UNDISCH_TAC `abs((Pi0:real->real) eta) <= P0` THEN REAL_ARITH_TAC]);;

(* The relaxed cone on all of [110, R], R <= XR.                                *)
let NS_T46P410C_CONE_ALL = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R P0 Pi0' X eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\
     &2 * (B + &2) * (&110 * exp Ts) * exp(&2 * B) <= C pow 2 /\
     &2 * B <= (&110 * (C * Pstar) pow 10) / &2000 /\ R <= &110 * (C * Pstar) pow 10 /\
     (!e. abs e <= &1
          ==> (Pi0 has_real_derivative Pi0' e) (atreal e) /\ abs(Pi0 e) <= P0 /\ abs(Pi0' e) <= P0) /\
     &500 * (&2 * Ks * ep + tau * Kb / &200) * (&100 + &4 * P0 + &20 * Pstar pow 2) <= Pstar pow 2 /\
     &10 * (&2 * Ks * ep + tau * Kb / &200) <= Pstar /\
     &110 <= X /\ X <= R /\ abs eta <= &1
     ==> ns_bp_relm h (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                      (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)
                      (ns_bp_press Pi0 (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3))
                      X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `X < (&110 * (C * Pstar) pow 10) / &2000` THENL
   [MP_TAC(SPECL (p410c_SV @ [`X:real`; `eta:real`]) NS_T46P410C_CONE_R1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410C_CONE_R2 THEN
  MAP_EVERY EXISTS_TAC [`ep:real`; `dl:real`; `B:real`; `Ks:real`; `V:real^2->bool`; `Xe:real`;
                        `tau:real`; `O2:real^1->bool`; `a1':real->real`; `a2':real->real`;
                        `y1':real->real`; `y2':real->real`; `y3':real->real`; `Kb:real`;
                        `W:real^2->bool`; `Bx:real^2->bool`; `R:real`;
                        `&100 + &4 * P0 + &20 * Pstar pow 2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `~(X < (&110 * (C * Pstar) pow 10) / &2000)` THEN REAL_ARITH_TAC;
    MAP_EVERY UNDISCH_TAC [`X <= R`; `R <= &110 * (C * Pstar) pow 10`] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_T46P410C_NM_BOUND THEN
    MAP_EVERY EXISTS_TAC [`ep:real`; `dl:real`; `B:real`; `Ks:real`; `V:real^2->bool`; `Xe:real`;
                          `tau:real`; `O2:real^1->bool`; `a1':real->real`; `a2':real->real`;
                          `y1':real->real`; `y2':real->real`; `y3':real->real`; `Kb:real`;
                          `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `(Pi0':real->real) eta`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`~(X < (&110 * (C * Pstar) pow 10) / &2000)`; `X <= R`;
                           `R <= &110 * (C * Pstar) pow 10`] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f17: the reference pair.  In the far region the transition       *)
(* profile is the reference F = Pstar f (X / XR)^(1/10) / sqrt(2 X) exactly   *)
(* (XR = 110 (C Pstar)^10); near Xh the continuation is the reference pair;  *)
(* the five cumulative integrals of the reference pair in closed form.       *)
(* ========================================================================= *)

let NS_T46P410C_REF_F = prove
 (`!C Pstar Ts (Fp:real^2->real^1) x e.
     &0 < C /\ &0 < Pstar /\ &0 < Ts /\ &110 * exp Ts <= x
     ==> exp(p410c_Lam C Ts Fp x e) / (C * sqrt(&2 * &110)) =
         ns_pv (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) x e`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_T46P410C_LAM_FAR] THEN
  REWRITE_TAC[ns_pv; ns_bp_refF; VECTOR_2; LIFT_DROP; p410c_lf] THEN
  SUBGOAL_THEN `&0 < x / &110` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN MP_TAC(SPEC `Ts:real` REAL_EXP_POS_LT) THEN
    UNDISCH_TAC `&110 * exp Ts <= x` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < C * Pstar` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `x / (&110 * (C * Pstar) pow 10) = (x / &110) / (C * Pstar) pow 10` SUBST1_TAC THENL
   [SUBGOAL_THEN `&0 < (C * Pstar) pow 10` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[RPOW_DIV] THEN
  SUBGOAL_THEN `((C * Pstar) pow 10) rpow (&1 / &10) = C * Pstar` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * x) = sqrt(&2 * &110) * (x / &110) rpow (&1 / &2)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE; GSYM SQRT_MUL] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--log(&1 + e pow 2) - &2 / &5 * log(x / &110)) =
                inv(&1 + e pow 2) * ((x / &110) rpow (&1 / &10) / (x / &110) rpow (&1 / &2))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_SUB] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
    ASM_REWRITE_TAC[rpow] THEN
    SUBGOAL_THEN `exp(--log(&1 + e pow 2)) = inv(&1 + e pow 2)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_EXP_NEG] THEN AP_TERM_TAC THEN MATCH_MP_TAC EXP_LOG THEN
      MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[real_sub; REAL_EXP_ADD] THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (x / &110) rpow (&1 / &2) /\ &0 < sqrt(&2 * &110)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`&0 < (x / &110) rpow (&1 / &2)`; `&0 < sqrt(&2 * &110)`;
                         `&0 < C`; `&0 < Pstar`] THEN
  CONV_TAC REAL_FIELD);;

(* A numerical bound: e^(5 + 1/10) <= 400 (so XR / 400 <= Xh e^(-1/10)).      *)
let NS_T46P410C_EXP5_NUM = prove
 (`exp(&5 + &1 / &10) <= &400`,
  SUBGOAL_THEN `exp(&1) <= &3` ASSUME_TAC THENL
   [MP_TAC E_APPROX_32 THEN CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN
  SUBGOAL_THEN `exp(&5) <= &3 pow 5` ASSUME_TAC THENL
   [MP_TAC(SPECL [`5`; `&1`] REAL_EXP_N) THEN REWRITE_TAC[REAL_MUL_RID] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC `&1 / &10` REAL_EXP_BOUND_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&243 * &6 / &5` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    UNDISCH_TAC `exp(&5) <= &3 pow 5` THEN CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

(* Above Y1 XR there are no bumps.                                               *)
let NS_T46P410C_PHI_ZERO1 = prove
 (`!Pstar XR (y1:real->real) y2 y3 X e.
     &0 < XR /\ p410c_Y1 * XR <= X ==> p410c_phi Pstar XR y1 y2 y3 X e = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410c_phi] THEN
  SUBGOAL_THEN `p410c_Y1 <= X / XR` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 5
                    ==> ns_bp_ker p410c_Y0 p410c_Y1 (inv Pstar) (--(&1 / &10)) k 1 (X / XR) = &0`
  (fun th -> SIMP_TAC[th; ARITH; REAL_MUL_RZERO; REAL_ADD_RID]) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_KER_ZERO THEN REWRITE_TAC[LE_REFL] THEN
  DISJ2_TAC THEN MP_TAC(SPEC `k:num` NS_T46P410C_LAYOUT) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `p410c_Y1 <= X / XR` THEN REAL_ARITH_TAC);;

let NS_T46P410C_UB_ZERO1 = prove
 (`!XR (a1:real->real) a2 X e.
     &0 < XR /\ p410c_Y1 * XR <= X ==> p410c_ub XR a1 a2 X e = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410c_ub] THEN
  SUBGOAL_THEN `p410c_Y1 <= X / XR` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 5 ==> ns_bp_rb p410c_Y0 p410c_Y1 k (X / XR) = &0`
  (fun th -> SIMP_TAC[th; ARITH; REAL_MUL_RZERO; REAL_ADD_RID]) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_RB_ZERO THEN
  MP_TAC(SPEC `k:num` NS_T46P410C_LAYOUT) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `p410c_Y1 <= X / XR` THEN REAL_ARITH_TAC);;

(* Beyond XR / 400 the continuation is the reference pair.                      *)
let NS_T46P410C_REF_NEAR = prove
 (`!C Ts Pstar (Fp:real^2->real^1) (U:real^2->real^1) y1 y2 y3 a1 a2 X eta.
     &0 < C /\ &0 < Pstar /\ &0 < Ts /\ &110 * exp Ts <= X /\
     (&110 * (C * Pstar) pow 10) / &400 <= X
     ==> ns_pv (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) X eta = &4 * eta /\
         ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) X eta =
         ns_pv (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &110 * (C * Pstar) pow 10` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &110`] THEN
    MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&110 < X` ASSUME_TAC THENL
   [MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < Ts`; `&110 * exp Ts <= X`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`C:real`; `Ts:real`; `Pstar:real`; `&110 * (C * Pstar) pow 10`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `y1:real->real`; `y2:real->real`;
                 `y3:real->real`; `a1:real->real`; `a2:real->real`; `vector[X; eta]:real^2`]
                NS_T46P410C_F2_RIGHT) THEN
  REWRITE_TAC[VECTOR_2] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_pv; LIFT_DROP] THEN
  SUBGOAL_THEN `p410c_Y1 * (&110 * (C * Pstar) pow 10) <= X` ASSUME_TAC THENL
   [REWRITE_TAC[p410c_Y1] THEN UNDISCH_TAC `(&110 * (C * Pstar) pow 10) / &400 <= X` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_T46P410C_PHI_ZERO1; NS_T46P410C_UB_ZERO1] THEN
  SUBGOAL_THEN `p410c_rho (&110 * (C * Pstar) pow 10) X = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46P410C_RHO_ONE THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`(&110 * (C * Pstar) pow 10) / &400 <= X`;
                           `&0 < &110 * (C * Pstar) pow 10`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_MUL_RID; REAL_MUL_LID] THEN CONJ_TAC THENL
   [REAL_ARITH_TAC;
    REWRITE_TAC[GSYM ns_pv] THEN MATCH_MP_TAC NS_T46P410C_REF_F THEN ASM_REWRITE_TAC[]]);;

(* Copied from ns_force_limits.ml (NS_FL_INTEGRAL_RPOW) via ns_t46_a4a.ml     *)
(* (NS_T46A4A_INTEGRAL_RPOW, NS_T46A4A_POWER_INTEGRAL), renamed.              *)
let NS_T46P410C_INTEGRAL_RPOW = prove
 (`!a z. &0 < a /\ &0 <= z
         ==> ((\w. w rpow (a - &1)) has_real_integral (z rpow a / a)) (real_interval[&0,z])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\w. w rpow a / a`; `\w. w rpow (a - &1)`; `&0`; `z:real`]
                REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR) THEN
  REWRITE_TAC[RPOW_ZERO] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; real_div; REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `w:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`w:real`; `a:real`] HAS_REAL_DERIVATIVE_RPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `inv a:real` o MATCH_MP HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(REAL_FIELD `~(a = &0) ==> (a * x) * inv a = x`) THEN
    ASM_REAL_ARITH_TAC]);;

let NS_T46P410C_POWER_INTEGRAL = prove
 (`!c a x. -- &1 < a /\ &0 <= x
           ==> ((\t. c * t rpow a) has_real_integral (c * x rpow (a + &1) / (a + &1)))
               (real_interval[&0,x])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a + &1`; `x:real`] NS_T46P410C_INTEGRAL_RPOW) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(a + &1) - &1 = a`] THEN
  DISCH_THEN(MP_TAC o SPEC `c:real` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC]);;

(* Powers x^(n/10) through s = x^(1/10).                                         *)
let NS_T46P410C_RPOW10 = prove
 (`!x n. &0 <= x ==> x rpow (&1 / &10 * &n) = (x rpow (&1 / &10)) pow n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RPOW_RPOW; RPOW_POW]);;

(* The reference pair pointwise: H, E^2 and F^2 are powers of x.                 *)
let NS_T46P410C_REF_PT = prove
 (`!Pstar XR x e. &0 < XR /\ &0 <= x
     ==> ns_profH (ns_bp_refF Pstar XR) x e =
           (sqrt(&2) * Pstar * inv(&1 + e pow 2) * XR rpow (--(&1 / &10))) * x rpow (&3 / &5) /\
         ns_profE (ns_bp_refF Pstar XR) x e pow 2 =
           ((Pstar * inv(&1 + e pow 2)) pow 2 * XR rpow (--(&1 / &5))) * x rpow (&1 / &5) /\
         ns_pv (ns_bp_refF Pstar XR) x e pow 2 =
           ((Pstar * inv(&1 + e pow 2)) pow 2 * XR rpow (--(&1 / &5)) / &2) * x rpow (--(&4 / &5))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_profH; ns_profE; ns_pv; ns_bp_refF; VECTOR_2; LIFT_DROP] THEN
  ASM_CASES_TAC `x = &0` THENL
   [ASM_REWRITE_TAC[RPOW_ZERO; REAL_MUL_LZERO; REAL_MUL_RZERO; SQRT_0; real_div;
                    REAL_INV_0] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[REAL_MUL_RZERO] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 <= x`; `~(x = &0)`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RPOW_DIV] THEN
  SUBGOAL_THEN `x rpow (&3 / &5) = (x rpow (&1 / &10)) pow 6 /\
                x rpow (&1 / &5) = (x rpow (&1 / &10)) pow 2 /\
                x rpow (--(&4 / &5)) = inv((x rpow (&1 / &10)) pow 8) /\
                x = (x rpow (&1 / &10)) pow 10 /\
                sqrt x = (x rpow (&1 / &10)) pow 5`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM NS_T46P410C_RPOW10; REAL_LT_IMP_LE; GSYM RPOW_SQRT; RPOW_NEG] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `XR rpow (--(&1 / &10)) = inv(XR rpow (&1 / &10)) /\
                XR rpow (--(&1 / &5)) = inv((XR rpow (&1 / &10)) pow 2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_NEG; GSYM NS_T46P410C_RPOW10; REAL_LT_IMP_LE] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * x) = sqrt(&2) * sqrt x` SUBST1_TAC THENL
   [REWRITE_TAC[SQRT_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `s = x rpow (&1 / &10)` THEN ABBREV_TAC `q = XR rpow (&1 / &10)` THEN
  SUBGOAL_THEN `&0 < s /\ &0 < q /\ &0 < sqrt(&2) /\ sqrt(&2) pow 2 = &2 /\ &0 < &1 + e pow 2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "q"] THEN ASM_SIMP_TAC[RPOW_POS_LT] THEN
    SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_ARITH `&0 < &2 /\ &0 <= &2`] THEN
    MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  MAP_EVERY UNDISCH_TAC [`&0 < s`; `&0 < q`; `&0 < sqrt(&2)`; `sqrt(&2) pow 2 = &2`;
                         `&0 < &1 + e pow 2`; `x = s pow 10`] THEN
  CONV_TAC REAL_FIELD);;

(* The integrands of the reference pair on [0, X] and the closed forms of its  *)
(* five cumulative integrals.                                                   *)
let NS_T46P410C_REF_HAS = prove
 (`!Pstar XR X e. &0 < XR /\ &0 <= X
     ==> ((\x. ns_profH (ns_bp_refF Pstar XR) x e) has_real_integral
          (sqrt(&2) * Pstar * inv(&1 + e pow 2) * XR rpow (--(&1 / &10))) *
          X rpow (&8 / &5) / (&8 / &5)) (real_interval[&0,X]) /\
         ((\x. ns_profE (ns_bp_refF Pstar XR) x e pow 2) has_real_integral
          ((Pstar * inv(&1 + e pow 2)) pow 2 * XR rpow (--(&1 / &5))) *
          X rpow (&6 / &5) / (&6 / &5)) (real_interval[&0,X]) /\
         ((\x. ns_pv (ns_bp_refF Pstar XR) x e pow 2) has_real_integral
          ((Pstar * inv(&1 + e pow 2)) pow 2 * XR rpow (--(&1 / &5)) / &2) *
          X rpow (&1 / &5) / (&1 / &5)) (real_interval[&0,X])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THENL
   [EXISTS_TAC `\x. (sqrt(&2) * Pstar * inv(&1 + e pow 2) * XR rpow (--(&1 / &10))) * x rpow (&3 / &5)`;
    EXISTS_TAC `\x. ((Pstar * inv(&1 + e pow 2)) pow 2 * XR rpow (--(&1 / &5))) * x rpow (&1 / &5)`;
    EXISTS_TAC `\x. ((Pstar * inv(&1 + e pow 2)) pow 2 * XR rpow (--(&1 / &5)) / &2) * x rpow (--(&4 / &5))`] THEN
  ASM_SIMP_TAC[IN_REAL_INTERVAL; NS_T46P410C_REF_PT] THENL
   [MP_TAC(ISPECL [`sqrt(&2) * Pstar * inv(&1 + e pow 2) * XR rpow (--(&1 / &10))`; `&3 / &5`; `X:real`]
                  NS_T46P410C_POWER_INTEGRAL);
    MP_TAC(ISPECL [`(Pstar * inv(&1 + e pow 2)) pow 2 * XR rpow (--(&1 / &5))`; `&1 / &5`; `X:real`]
                  NS_T46P410C_POWER_INTEGRAL);
    MP_TAC(ISPECL [`(Pstar * inv(&1 + e pow 2)) pow 2 * XR rpow (--(&1 / &5)) / &2`; `--(&4 / &5)`;
                   `X:real`] NS_T46P410C_POWER_INTEGRAL)] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN SIMP_TAC[]);;

let NS_T46P410C_HAS_INT_DIV = prove
 (`!f k s c. (f has_real_integral k) s ==> ((\x. f x / c) has_real_integral k / c) s`,
  REWRITE_TAC[real_div; HAS_REAL_INTEGRAL_RMUL]);;

let NS_T46P410C_REFMOM = prove
 (`!Pstar XR X e. &0 < XR /\ &0 <= X
     ==> ns_momM ns_bp_refU X e = &4 * e * X /\
         ns_momI (ns_bp_refF Pstar XR) X e =
           (sqrt(&2) * Pstar * inv(&1 + e pow 2) * XR rpow (--(&1 / &10))) *
           X rpow (&8 / &5) / (&8 / &5) /\
         ns_momJ (ns_bp_refF Pstar XR) ns_bp_refU X e =
           &4 * e * ((sqrt(&2) * Pstar * inv(&1 + e pow 2) * XR rpow (--(&1 / &10))) *
                     X rpow (&8 / &5) / (&8 / &5)) /\
         ns_momS (ns_bp_refF Pstar XR) ns_bp_refU X e =
           &16 * e pow 2 * X -
           (((Pstar * inv(&1 + e pow 2)) pow 2 * XR rpow (--(&1 / &5))) *
            X rpow (&6 / &5) / (&6 / &5)) / &2 /\
         ns_momCp (ns_bp_refF Pstar XR) X e =
           ((Pstar * inv(&1 + e pow 2)) pow 2 * XR rpow (--(&1 / &5)) / &2) *
           X rpow (&1 / &5) / (&1 / &5)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Pstar:real`; `XR:real`; `X:real`; `e:real`] NS_T46P410C_REF_HAS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. ns_pv ns_bp_refU x e = &4 * e` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pv; ns_bp_refU; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
  REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    ONCE_REWRITE_TAC[REAL_ARITH `&4 * e * Y = (&4 * e) * Y`] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    SUBGOAL_THEN `&16 * e pow 2 * X = (&4 * e) pow 2 * (X - &0)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN ASM_SIMP_TAC[HAS_REAL_INTEGRAL_CONST] THEN
    MATCH_MP_TAC NS_T46P410C_HAS_INT_DIV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment f18: the moments of the bumped pair.  Pointwise, (F2, U2) is     *)
(* (F0, U0) plus the bump terms in the kernel form of the repair solver      *)
(* (lam = -3/5, cp = Pstar) at x / XR; by the change of variables x = XR y   *)
(* their integrals over [0, X] are XR^p times the kernel integrals.          *)
(* ========================================================================= *)

let NS_T46P410C_BUMP_INTEG = prove
 (`!Pstar XR (F0:real^2->real^1) (U0:real^2->real^1) (F2:real^2->real^1) (U2:real^2->real^1)
    y1 y2 y3 a1 a2 x eta.
     &0 < Pstar /\ &0 < XR /\ &0 <= x /\
     ns_pv F2 x eta = ns_pv F0 x eta * (&1 + p410c_phi Pstar XR y1 y2 y3 x eta) /\
     ns_pv U2 x eta = ns_pv U0 x eta + p410c_ub XR a1 a2 x eta /\
     (p410c_Y0 * XR < x /\ x < p410c_Y1 * XR
      ==> ns_pv U0 x eta = &4 * eta /\
          ns_pv F0 x eta = Pstar * inv(&1 + eta pow 2) * (x / XR) rpow (&1 / &10) / sqrt(&2 * x))
     ==> ns_pv U2 x eta =
           ns_pv U0 x eta + a1 eta * ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1 (x / XR) +
           a2 eta * ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1 (x / XR) /\
         ns_profH F2 x eta =
           ns_profH F0 x eta + inv(&1 + eta pow 2) * sqrt XR *
             (y1 eta * ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 3 1 (x / XR) +
              y2 eta * ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 4 1 (x / XR) +
              y3 eta * ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 5 1 (x / XR)) /\
         ns_pv U2 x eta * ns_profH F2 x eta =
           ns_pv U0 x eta * ns_profH F0 x eta + &4 * eta * (ns_profH F2 x eta - ns_profH F0 x eta) +
           inv(&1 + eta pow 2) * sqrt XR *
             (a1 eta * ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 1 1 (x / XR) +
              a2 eta * ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 2 1 (x / XR)) /\
         ns_pv U2 x eta pow 2 - ns_profE F2 x eta pow 2 / &2 =
           (ns_pv U0 x eta pow 2 - ns_profE F0 x eta pow 2 / &2) +
           &8 * eta * (a1 eta * ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1 (x / XR) +
                       a2 eta * ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1 (x / XR)) +
           (a1 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 2 (x / XR) +
            a2 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 2 (x / XR)) -
           inv(&1 + eta pow 2) pow 2 *
             (y1 eta * ns_bp_ker p410c_Y0 p410c_Y1 Pstar (&1 / &10) 3 1 (x / XR) +
              y2 eta * ns_bp_ker p410c_Y0 p410c_Y1 Pstar (&1 / &10) 4 1 (x / XR) +
              y3 eta * ns_bp_ker p410c_Y0 p410c_Y1 Pstar (&1 / &10) 5 1 (x / XR)) -
           inv(&1 + eta pow 2) pow 2 *
             (y1 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 3 2 (x / XR) +
              y2 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 4 2 (x / XR) +
              y3 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 5 2 (x / XR)) /\
         ns_pv F2 x eta pow 2 =
           ns_pv F0 x eta pow 2 +
           inv XR * (inv(&1 + eta pow 2) pow 2 *
             (y1 eta * ns_bp_ker p410c_Y0 p410c_Y1 Pstar (--(&9 / &10)) 3 1 (x / XR) +
              y2 eta * ns_bp_ker p410c_Y0 p410c_Y1 Pstar (--(&9 / &10)) 4 1 (x / XR) +
              y3 eta * ns_bp_ker p410c_Y0 p410c_Y1 Pstar (--(&9 / &10)) 5 1 (x / XR)) +
           inv(&1 + eta pow 2) pow 2 *
             (y1 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 3 2 (x / XR) +
              y2 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 4 2 (x / XR) +
              y3 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 5 2 (x / XR)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_profH; ns_profE] THEN
  ASM_REWRITE_TAC[p410c_phi; p410c_ub; ns_bp_ker] THEN
  ABBREV_TAC `y = x / XR` THEN
  MP_TAC(SPECL [`p410c_Y0`; `p410c_Y1`; `y:real`] NS_T46P410C_RB_CASES) THEN
  REWRITE_TAC[NS_T46P410C_Y01_POS] THEN
  ASM_CASES_TAC `p410c_Y0 < y /\ y < p410c_Y1` THENL
   [ALL_TAC;
    SUBGOAL_THEN `!k. 1 <= k /\ k <= 5 ==> ns_bp_rb p410c_Y0 p410c_Y1 k y = &0` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410C_RB_ZERO THEN
      MP_TAC(SPEC `k:num` NS_T46P410C_LAYOUT) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(p410c_Y0 < y /\ y < p410c_Y1)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(K ALL_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IMP_CONJ]) THEN
    ASM_SIMP_TAC[ARITH; REAL_POW_ZERO; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_RID] THEN
    REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `p410c_Y0 * XR < x /\ x < p410c_Y1 * XR /\ &0 < y /\ &0 < x` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_Y0 < y /\ y < p410c_Y1` THEN EXPAND_TAC "y" THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ; REAL_MUL_LZERO] THEN
    REWRITE_TAC[NS_T46P410C_Y01] THEN UNDISCH_TAC `&0 < XR` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `x = XR * y` SUBST_ALL_TAC THENL
   [EXPAND_TAC "y" THEN UNDISCH_TAC `&0 < XR` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `(XR * y) / XR = y` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&0 < XR` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ABBREV_TAC `t = y rpow (&1 / &10)` THEN
  SUBGOAL_THEN `y rpow (--(&1 / &10)) = inv t /\ y rpow (&1 / &2) = t pow 5 /\
                y rpow (&3 / &5) = t pow 6 /\ y rpow (--(&9 / &10)) = inv(t pow 9) /\
                y rpow (--(&1)) = inv(t pow 10) /\ y rpow (&0) = &1 /\ y = t pow 10`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    ASM_SIMP_TAC[RPOW_NEG; GSYM NS_T46P410C_RPOW10; REAL_LT_IMP_LE; RPOW_0] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * XR * y) = sqrt(&2) * sqrt XR * t pow 5` SUBST_ALL_TAC THENL
   [REWRITE_TAC[SQRT_MUL] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < t /\ &0 < sqrt(&2) /\ sqrt(&2) pow 2 = &2 /\ &0 < sqrt XR /\
                sqrt XR pow 2 = XR /\ &0 < &1 + eta pow 2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[RPOW_POS_LT; SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE] THEN
    SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_ARITH `&0 < &2 /\ &0 <= &2`] THEN
    MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC [`r1 = ns_bp_rb p410c_Y0 p410c_Y1 1 y`; `r2 = ns_bp_rb p410c_Y0 p410c_Y1 2 y`;
                        `r3 = ns_bp_rb p410c_Y0 p410c_Y1 3 y`; `r4 = ns_bp_rb p410c_Y0 p410c_Y1 4 y`;
                        `r5 = ns_bp_rb p410c_Y0 p410c_Y1 5 y`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  MAP_EVERY (fun t -> UNDISCH_TAC t) [`&0 < t`; `&0 < sqrt(&2)`; `sqrt(&2) pow 2 = &2`;
                                      `&0 < sqrt XR`; `sqrt XR pow 2 = XR`; `&0 < &1 + eta pow 2`;
                                      `&0 < Pstar`; `y = t pow 10`] THEN
  CONV_TAC REAL_FIELD);;

(* The change of variables x = XR y for the kernels.                             *)
let NS_T46P410C_KSCALE = prove
 (`!c p k m XR X. 1 <= k /\ k <= 5 /\ 1 <= m /\ &0 < XR /\ p410c_Y1 * XR <= X
     ==> ((\x. ns_bp_ker p410c_Y0 p410c_Y1 c p k m (x / XR)) has_real_integral
          (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 k,
                                             ns_bp_rhi p410c_Y0 p410c_Y1 k])
                              (ns_bp_ker p410c_Y0 p410c_Y1 c p k m)))
         (real_interval[&0,X])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p410c_Y1 <= X / XR` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= X / XR` ASSUME_TAC THENL
   [MP_TAC NS_T46P410C_Y01 THEN UNDISCH_TAC `p410c_Y1 <= X / XR` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_bp_ker p410c_Y0 p410c_Y1 c p k m`;
                 `real_integral (real_interval[&0, X / XR]) (ns_bp_ker p410c_Y0 p410c_Y1 c p k m)`;
                 `&0`; `X / XR`; `inv XR`] HAS_REAL_INTEGRAL_STRETCH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ; GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC NS_T46P410C_KER_INTEGRABLE THEN ASM_REWRITE_TAC[NS_T46P410C_Y01_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IMAGE_STRETCH_REAL_INTERVAL; REAL_INV_INV; REAL_LE_INV_EQ; REAL_LT_IMP_LE;
               REAL_ABS_INV; REAL_ARITH `&0 < XR ==> abs XR = XR`] THEN
  SUBGOAL_THEN `~(real_interval[&0,X / XR] = {})` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[REAL_INTERVAL_NE_EMPTY] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `XR * &0 = &0 /\ XR * X / XR = X` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&0 < XR` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MP_TAC(ISPECL [`p410c_Y0`; `p410c_Y1`; `c:real`; `p:real`; `k:num`; `m:num`; `X / XR`]
                NS_T46P410C_KER_FULL) THEN
  ASM_REWRITE_TAC[NS_T46P410C_Y01_POS] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; real_div] THEN GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* The five cumulative integrals of the bumped pair at X >= Y1 XR.              *)
let p410c_LIN_INT_TAC =
  REPEAT((MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD ORELSE MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB ORELSE
          MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL) THEN TRY CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_T46P410C_KSCALE; ARITH];;

let NS_T46P410C_BUMP_MOM = prove
 (`!Pstar XR (F0:real^2->real^1) (U0:real^2->real^1) (F2:real^2->real^1) (U2:real^2->real^1)
    y1 y2 y3 a1 a2 X eta.
     &0 < Pstar /\ &0 < XR /\ p410c_Y1 * XR <= X /\
     (!x. &0 <= x /\ x <= X
          ==> ns_pv F2 x eta = ns_pv F0 x eta * (&1 + p410c_phi Pstar XR y1 y2 y3 x eta) /\
              ns_pv U2 x eta = ns_pv U0 x eta + p410c_ub XR a1 a2 x eta /\
              (p410c_Y0 * XR < x /\ x < p410c_Y1 * XR
               ==> ns_pv U0 x eta = &4 * eta /\
                   ns_pv F0 x eta =
                   Pstar * inv(&1 + eta pow 2) * (x / XR) rpow (&1 / &10) / sqrt(&2 * x))) /\
     (\x. ns_pv U0 x eta) real_integrable_on real_interval[&0,X] /\
     (\x. ns_profH F0 x eta) real_integrable_on real_interval[&0,X] /\
     (\x. ns_pv U0 x eta * ns_profH F0 x eta) real_integrable_on real_interval[&0,X] /\
     (\x. ns_pv U0 x eta pow 2 - ns_profE F0 x eta pow 2 / &2) real_integrable_on real_interval[&0,X] /\
     (\x. ns_pv F0 x eta pow 2) real_integrable_on real_interval[&0,X]
     ==> ns_momM U2 X eta = ns_momM U0 X eta + a1 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1)) + a2 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1)) /\
         ns_momI F2 X eta = ns_momI F0 X eta + inv(&1 + eta pow 2) * sqrt XR * (y1 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 3 1)) + y2 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 4 1)) + y3 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 5 1))) /\
         ns_momJ F2 U2 X eta = ns_momJ F0 U0 X eta + &4 * eta * (ns_momI F2 X eta - ns_momI F0 X eta) + inv(&1 + eta pow 2) * sqrt XR * (a1 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 1 1)) + a2 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 2 1))) /\
         ns_momS F2 U2 X eta = ns_momS F0 U0 X eta + &8 * eta * (a1 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1)) + a2 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1))) + (a1 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 2)) + a2 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 2))) - inv(&1 + eta pow 2) pow 2 * (y1 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 3 1)) + y2 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 4 1)) + y3 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 5 1))) - inv(&1 + eta pow 2) pow 2 * (y1 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 3 2)) + y2 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 4 2)) + y3 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 5 2))) /\
         ns_momCp F2 X eta = ns_momCp F0 X eta + inv XR * (inv(&1 + eta pow 2) pow 2 * (y1 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 3 1)) + y2 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 4 1)) + y3 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 5 1))) + inv(&1 + eta pow 2) pow 2 * (y1 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 3 2)) + y2 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 4 2)) + y3 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 5 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `p410c_Y1 * XR` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN MP_TAC NS_T46P410C_Y01 THEN UNDISCH_TAC `&0 < XR` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((\x. ns_pv U0 x eta) has_real_integral ns_momM U0 X eta) (real_interval[&0,X])` ASSUME_TAC THENL
   [REWRITE_TAC[ns_momM] THEN ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]; ALL_TAC] THEN
  SUBGOAL_THEN `((\x. ns_profH F0 x eta) has_real_integral ns_momI F0 X eta) (real_interval[&0,X])` ASSUME_TAC THENL
   [REWRITE_TAC[ns_momI] THEN ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]; ALL_TAC] THEN
  SUBGOAL_THEN `((\x. ns_pv U0 x eta * ns_profH F0 x eta) has_real_integral ns_momJ F0 U0 X eta) (real_interval[&0,X])` ASSUME_TAC THENL
   [REWRITE_TAC[ns_momJ] THEN ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]; ALL_TAC] THEN
  SUBGOAL_THEN `((\x. ns_pv U0 x eta pow 2 - ns_profE F0 x eta pow 2 / &2) has_real_integral ns_momS F0 U0 X eta) (real_interval[&0,X])` ASSUME_TAC THENL
   [REWRITE_TAC[ns_momS] THEN ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]; ALL_TAC] THEN
  SUBGOAL_THEN `((\x. ns_pv F0 x eta pow 2) has_real_integral ns_momCp F0 X eta) (real_interval[&0,X])` ASSUME_TAC THENL
   [REWRITE_TAC[ns_momCp] THEN ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]; ALL_TAC] THEN
  SUBGOAL_THEN `((\x. ns_pv U2 x eta) has_real_integral (ns_momM U0 X eta + a1 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1)) + a2 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1)))) (real_interval[&0,X])` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `\x. ns_pv U0 x eta + a1 eta * ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1 (x / XR) + a2 eta * ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1 (x / XR)` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`Pstar:real`; `XR:real`; `F0:real^2->real^1`; `U0:real^2->real^1`;
                    `F2:real^2->real^1`; `U2:real^2->real^1`; `y1:real->real`; `y2:real->real`;
                    `y3:real->real`; `a1:real->real`; `a2:real->real`; `x:real`; `eta:real`]
                   NS_T46P410C_BUMP_INTEG) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> BETA_TAC THEN REWRITE_TAC[el 0 (CONJUNCTS th)]);
      p410c_LIN_INT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\x. ns_profH F2 x eta) has_real_integral (ns_momI F0 X eta + inv(&1 + eta pow 2) * sqrt XR * (y1 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 3 1)) + y2 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 4 1)) + y3 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 5 1))))) (real_interval[&0,X])` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `\x. ns_profH F0 x eta + inv(&1 + eta pow 2) * sqrt XR * (y1 eta * ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 3 1 (x / XR) + y2 eta * ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 4 1 (x / XR) + y3 eta * ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 5 1 (x / XR))` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`Pstar:real`; `XR:real`; `F0:real^2->real^1`; `U0:real^2->real^1`;
                    `F2:real^2->real^1`; `U2:real^2->real^1`; `y1:real->real`; `y2:real->real`;
                    `y3:real->real`; `a1:real->real`; `a2:real->real`; `x:real`; `eta:real`]
                   NS_T46P410C_BUMP_INTEG) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> BETA_TAC THEN REWRITE_TAC[el 1 (CONJUNCTS th)]);
      p410c_LIN_INT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\x. ns_profH F2 x eta) has_real_integral ns_momI F2 X eta) (real_interval[&0,X])`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_momI; GSYM HAS_REAL_INTEGRAL_INTEGRAL; real_integrable_on] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\x. ns_pv U2 x eta * ns_profH F2 x eta) has_real_integral (ns_momJ F0 U0 X eta + &4 * eta * (ns_momI F2 X eta - ns_momI F0 X eta) + inv(&1 + eta pow 2) * sqrt XR * (a1 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 1 1)) + a2 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 2 1))))) (real_interval[&0,X])` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `\x. ns_pv U0 x eta * ns_profH F0 x eta + &4 * eta * (ns_profH F2 x eta - ns_profH F0 x eta) + inv(&1 + eta pow 2) * sqrt XR * (a1 eta * ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 1 1 (x / XR) + a2 eta * ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 2 1 (x / XR))` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`Pstar:real`; `XR:real`; `F0:real^2->real^1`; `U0:real^2->real^1`;
                    `F2:real^2->real^1`; `U2:real^2->real^1`; `y1:real->real`; `y2:real->real`;
                    `y3:real->real`; `a1:real->real`; `a2:real->real`; `x:real`; `eta:real`]
                   NS_T46P410C_BUMP_INTEG) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> BETA_TAC THEN REWRITE_TAC[el 2 (CONJUNCTS th)]);
      p410c_LIN_INT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\x. ns_pv U2 x eta pow 2 - ns_profE F2 x eta pow 2 / &2) has_real_integral (ns_momS F0 U0 X eta + &8 * eta * (a1 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1)) + a2 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1))) + (a1 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 2)) + a2 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 2))) - inv(&1 + eta pow 2) pow 2 * (y1 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 3 1)) + y2 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 4 1)) + y3 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 5 1))) - inv(&1 + eta pow 2) pow 2 * (y1 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 3 2)) + y2 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 4 2)) + y3 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 5 2))))) (real_interval[&0,X])` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `\x. (ns_pv U0 x eta pow 2 - ns_profE F0 x eta pow 2 / &2) + &8 * eta * (a1 eta * ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1 (x / XR) + a2 eta * ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1 (x / XR)) + (a1 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 2 (x / XR) + a2 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 2 (x / XR)) - inv(&1 + eta pow 2) pow 2 * (y1 eta * ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 3 1 (x / XR) + y2 eta * ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 4 1 (x / XR) + y3 eta * ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 5 1 (x / XR)) - inv(&1 + eta pow 2) pow 2 * (y1 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 3 2 (x / XR) + y2 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 4 2 (x / XR) + y3 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 5 2 (x / XR))` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`Pstar:real`; `XR:real`; `F0:real^2->real^1`; `U0:real^2->real^1`;
                    `F2:real^2->real^1`; `U2:real^2->real^1`; `y1:real->real`; `y2:real->real`;
                    `y3:real->real`; `a1:real->real`; `a2:real->real`; `x:real`; `eta:real`]
                   NS_T46P410C_BUMP_INTEG) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> BETA_TAC THEN REWRITE_TAC[el 3 (CONJUNCTS th)]);
      p410c_LIN_INT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\x. ns_pv F2 x eta pow 2) has_real_integral (ns_momCp F0 X eta + inv XR * (inv(&1 + eta pow 2) pow 2 * (y1 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 3 1)) + y2 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 4 1)) + y3 eta * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 5 1))) + inv(&1 + eta pow 2) pow 2 * (y1 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 3 2)) + y2 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 4 2)) + y3 eta pow 2 * (XR * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 5 2)))))) (real_interval[&0,X])` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `\x. ns_pv F0 x eta pow 2 + inv XR * (inv(&1 + eta pow 2) pow 2 * (y1 eta * ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 3 1 (x / XR) + y2 eta * ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 4 1 (x / XR) + y3 eta * ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 5 1 (x / XR)) + inv(&1 + eta pow 2) pow 2 * (y1 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 3 2 (x / XR) + y2 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 4 2 (x / XR) + y3 eta pow 2 * ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 5 2 (x / XR)))` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`Pstar:real`; `XR:real`; `F0:real^2->real^1`; `U0:real^2->real^1`;
                    `F2:real^2->real^1`; `U2:real^2->real^1`; `y1:real->real`; `y2:real->real`;
                    `y3:real->real`; `a1:real->real`; `a2:real->real`; `x:real`; `eta:real`]
                   NS_T46P410C_BUMP_INTEG) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> BETA_TAC THEN REWRITE_TAC[el 4 (CONJUNCTS th)]);
      p410c_LIN_INT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST_ASSUM(fun th -> ACCEPT_TAC(REWRITE_RULE[GSYM ns_momM; GSYM ns_momI; GSYM ns_momJ;
                                                GSYM ns_momS; GSYM ns_momCp]
                                               (MATCH_MP REAL_INTEGRAL_UNIQUE th))));;

(* ========================================================================= *)
(* Fragment f19: the base pair (F0, U0) (all bump coefficients zero), whose  *)
(* moments define the discrepancies solved by the repair: pointwise facts,   *)
(* the reduction of the moment discrepancies at Xh to Xt and X1 = XR / 1000. *)
(* ========================================================================= *)

let NS_T46P410C_ZERO_COEF = prove
 (`p410c_coef (&0) (:real^1) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0)
              (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0)`,
  REWRITE_TAC[p410c_coef; OPEN_UNIV; IN_UNIV; HAS_REAL_DERIVATIVE_CONST; REAL_ABS_0;
              REAL_LE_REFL; SMOOTH_MAP_ON_CONST]);;

(* The continuation at 110 has the values and eta-derivatives of the exit.     *)
let NS_T46P410C_AT110_EQ = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx R /\ abs eta <= &1
     ==> ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) (&110) eta =
           ns_pv Fp (&110) eta /\
         ns_peta (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) (&110) eta =
           ns_peta Fp (&110) eta /\
         ns_pv (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) (&110) eta = ns_pv U (&110) eta /\
         ns_peta (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) (&110) eta = ns_peta U (&110) eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SV NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on Bx (Fp:real^2->real^1) /\ smooth_map_on Bx (U:real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
    REWRITE_TAC[p410c_setup; p410c_ctx; p410c_exitV] THEN STRIP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[&110; eta]:real^2 IN Bx` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&111 <= R` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. &0 <= w$1 /\ w$1 <= &110 /\ abs(w$2) <= &1
                ==> (Fp:real^2->real^1) w = p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3 w /\
                    (U:real^2->real^1) w = p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2 w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`C:real`; `Ts:real`; `Pstar:real`; `&110 * (C * Pstar) pow 10`;
                   `Fp:real^2->real^1`; `U:real^2->real^1`; `y1:real->real`; `y2:real->real`;
                   `y3:real->real`; `a1:real->real`; `a2:real->real`; `w:real^2`]
                  NS_T46P410C_F2_LEFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[p410c_Y0] THEN
      UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fp:real^2->real^1`;
                 `p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3`;
                 `&110`; `&110`; `eta:real`] NS_T46P410C_LOCAL_PV_CLOSED) THEN
  MP_TAC(ISPECL [`U:real^2->real^1`;
                 `p410c_U2 (&110 * (C * Pstar) pow 10) (U:real^2->real^1) a1 a2`;
                 `&110`; `&110`; `eta:real`] NS_T46P410C_LOCAL_PV_CLOSED) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; REAL_ARITH `&0 < &110`] THEN
  ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]);;

(* F0 is the reference F in the far region.                                     *)
let NS_T46P410C_F0_REF = prove
 (`!C Ts Pstar (Fp:real^2->real^1) x e.
     &0 < C /\ &0 < Pstar /\ &0 < Ts /\ &110 * exp Ts <= x
     ==> ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp (\e. &0) (\e. &0) (\e. &0)) x e =
         ns_pv (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) x e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&110 < x` ASSUME_TAC THENL
   [MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < Ts`; `&110 * exp Ts <= x`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`C:real`; `Ts:real`; `Pstar:real`; `&110 * (C * Pstar) pow 10`;
                 `Fp:real^2->real^1`; `Fp:real^2->real^1`; `\e:real. &0`; `\e:real. &0`;
                 `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `vector[x; e]:real^2`]
                NS_T46P410C_F2_RIGHT) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[p410c_phi; REAL_MUL_LZERO; REAL_ADD_RID; REAL_MUL_RID] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[ns_pv; LIFT_DROP] THEN
  REWRITE_TAC[GSYM ns_pv] THEN MATCH_MP_TAC NS_T46P410C_REF_F THEN ASM_REWRITE_TAC[]);;

(* U0 is ep-close to 4 eta in C^1 on [110, R] and equals 4 eta beyond XR / 1000. *)
let NS_T46P410C_U0_PT = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 y1 y2 y3 y1' y2' y3' Kb (Pi0:real->real) W Bx R x eta.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 (\e. &0) (\e. &0) y1 y2 y3 (\e. &0) (\e. &0) y1' y2' y3' Kb Pi0 W Bx R /\
     &110 <= x /\ x <= R /\ abs eta <= &1
     ==> abs(ns_pv (p410c_U2 (&110 * (C * Pstar) pow 10) U (\e. &0) (\e. &0)) x eta - &4 * eta)
           <= ep /\
         abs(ns_peta (p410c_U2 (&110 * (C * Pstar) pow 10) U (\e. &0) (\e. &0)) x eta - &4) <= ep /\
         ((&110 * (C * Pstar) pow 10) / &1000 <= x
          ==> ns_pv (p410c_U2 (&110 * (C * Pstar) pow 10) U (\e. &0) (\e. &0)) x eta = &4 * eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                 `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                 `tau:real`; `O2:real^1->bool`; `\e:real. &0`; `\e:real. &0`; `y1:real->real`;
                 `y2:real->real`; `y3:real->real`; `\e:real. &0`; `\e:real. &0`; `y1':real->real`;
                 `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`;
                 `W:real^2->bool`; `Bx:real^2->bool`; `R:real`] NS_T46P410C_SETUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe`
  ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 (\e. &0) (\e. &0) y1 y2 y3 (\e. &0) (\e. &0) y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
    SIMP_TAC[p410c_setup];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `eta:real`] NS_T46P410C_EXIT_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `x = &110` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                   `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                   `tau:real`; `O2:real^1->bool`; `\e:real. &0`; `\e:real. &0`; `y1:real->real`;
                   `y2:real->real`; `y3:real->real`; `\e:real. &0`; `\e:real. &0`; `y1':real->real`;
                   `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`;
                   `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `eta:real`] NS_T46P410C_AT110_EQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&110 < x` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&110 <= x`; `~(x = &110)`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 (\e. &0) (\e. &0) y1 y2 y3 (\e. &0) (\e. &0) y1' y2' y3' Kb (Pi0:real->real) W Bx R` THEN
  REWRITE_TAC[p410c_setup] THEN STRIP_TAC THEN
  UNDISCH_TAC `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe` THEN
  REWRITE_TAC[p410c_ctx; p410c_exitV] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[x; eta]:real^2 IN W /\ vector[&110; eta]:real^2 IN V` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(Bx:real^2->bool) SUBSET W` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&110 < x` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `ns_bp_chalf (&0) SUBSET (V:real^2->bool)` THEN
      REWRITE_TAC[SUBSET; ns_bp_chalf; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[VECTOR_2] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&110 * (C * Pstar) pow 10`; `U:real^2->real^1`; `\e:real. &0`; `\e:real. &0`;
                 `&0`; `&0`; `V:real^2->bool`; `W:real^2->bool`; `x:real`; `eta:real`]
                NS_T46P410C_U2_PETA) THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_MUL_LZERO; REAL_ADD_RID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`C:real`; `Ts:real`; `Pstar:real`; `&110 * (C * Pstar) pow 10`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `y1:real->real`; `y2:real->real`;
                 `y3:real->real`; `\e:real. &0`; `\e:real. &0`; `vector[x; eta]:real^2`]
                NS_T46P410C_F2_RIGHT) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[p410c_ub; REAL_MUL_LZERO; REAL_ADD_RID] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ns_pv; LIFT_DROP] THEN REWRITE_TAC[GSYM ns_pv; p410c_G] THEN
  MP_TAC(SPECL [`&110 * (C * Pstar) pow 10`; `x:real`] NS_T46P410C_RHO_BOUNDS) THEN
  REWRITE_TAC[GSYM ns_pv] THEN
  ABBREV_TAC `rh = p410c_rho (&110 * (C * Pstar) pow 10) x` THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `abs((&1 - rh) * (ns_pv U (&110) eta - &4 * eta)) <= &1 * ep` MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
      MAP_EVERY UNDISCH_TAC [`&0 <= rh`; `rh <= &1`] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    SUBGOAL_THEN `abs((&1 - rh) * (ns_peta U (&110) eta - &4)) <= &1 * ep` MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
      MAP_EVERY UNDISCH_TAC [`&0 <= rh`; `rh <= &1`] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `rh = &1` SUBST1_TAC THENL
     [EXPAND_TAC "rh" THEN MATCH_MP_TAC NS_T46P410C_RHO_ONE THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

(* Xh = XR e^-5: XR / 400 <= Xh e^(-1/10) and Xh <= XR.                         *)
let NS_T46P410C_XH_FACTS = prove
 (`!XR. &0 < XR
        ==> XR / &400 <= (XR * exp(--(&5))) * exp(--(&1 / &10)) /\ XR * exp(--(&5)) <= XR`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(XR * exp(--(&5))) * exp(--(&1 / &10)) = XR * inv(exp(&5 + &1 / &10))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD; GSYM REAL_EXP_NEG] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `inv(&400) <= inv(exp(&5 + &1 / &10))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC[REAL_EXP_POS_LT; NS_T46P410C_EXP5_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `XR / &400 = XR * inv(&400)` SUBST1_TAC THENL [REWRITE_TAC[real_div]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < XR` THEN REAL_ARITH_TAC;
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [UNDISCH_TAC `&0 < XR` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    REAL_ARITH_TAC]);;

(* The base pair and its setup.                                                  *)
let p410c_F0 = new_definition
 `p410c_F0 C Ts Pstar (Fp:real^2->real^1) =
    p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp (\e. &0) (\e. &0) (\e. &0)`;;

let p410c_U0 = new_definition
 `p410c_U0 C Pstar (U:real^2->real^1) = p410c_U2 (&110 * (C * Pstar) pow 10) U (\e. &0) (\e. &0)`;;

let p410c_setup0 = new_definition
 `p410c_setup0 h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb
               (Pi0:real->real) W Bx R <=>
    p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe (&0) (:real^1)
                (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0)
                Kb Pi0 W Bx R`;;

let p410c_SVZ = [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                 `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                 `&0`; `(:real^1)`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`;
                 `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`;
                 `\e:real. &0`; `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`;
                 `R:real`];;

(* Reduction of the M and J discrepancies from Xh to X1 = XR / 1000.             *)
let NS_T46P410C_DISC_ID_MJ = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R eta.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R /\ abs eta <= &1
     ==> ns_momM (p410c_U0 C Pstar U) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) eta -
         &4 * eta * ((&110 * (C * Pstar) pow 10) * exp(--(&5))) =
         ns_momM (p410c_U0 C Pstar U) ((&110 * (C * Pstar) pow 10) / &1000) eta -
         &4 * eta * ((&110 * (C * Pstar) pow 10) / &1000) /\
         ns_momJ (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U)
                 ((&110 * (C * Pstar) pow 10) * exp(--(&5))) eta -
         &4 * eta * ns_momI (p410c_F0 C Ts Pstar Fp) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) eta =
         ns_momJ (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U)
                 ((&110 * (C * Pstar) pow 10) / &1000) eta -
         &4 * eta * ns_momI (p410c_F0 C Ts Pstar Fp) ((&110 * (C * Pstar) pow 10) / &1000) eta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410c_setup0] THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SVZ NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `&110 * (C * Pstar) pow 10` NS_T46P410C_XH_FACTS) THEN
  ANTS_TAC THENL [UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
                  STRIP_TAC] THEN
  ABBREV_TAC `Xh = (&110 * (C * Pstar) pow 10) * exp(--(&5))` THEN
  ABBREV_TAC `X1 = (&110 * (C * Pstar) pow 10) / &1000` THEN
  SUBGOAL_THEN `&110 < X1 /\ X1 <= Xh /\ &0 < Xh` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X1"] THEN
    MP_TAC(SPEC `--(&1 / &10)` REAL_EXP_POS_LT) THEN
    MP_TAC(SPECL [`(&110 * (C * Pstar) pow 10) / &400`; `Xh:real`; `exp(--(&1 / &10))`]
                 REAL_LE_RMUL) THEN
    SUBGOAL_THEN `exp(--(&1 / &10)) <= &1` ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `Xh * exp(--(&1 / &10)) <= Xh` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "Xh" THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_EXP_POS_LE] THEN
      UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`(&110 * (C * Pstar) pow 10) / &400 <= Xh * exp(--(&1 / &10))`;
                           `&110 * &4000 <= &110 * (C * Pstar) pow 10`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. X1 <= x /\ x <= Xh ==> ns_pv (p410c_U0 C Pstar U) x eta = &4 * eta` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p410c_U0] THEN
    MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                  `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                  `&0`; `(:real^1)`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`;
                  `\e:real. &0`; `\e:real. &0`; `Kb:real`; `Pi0:real->real`; `W:real^2->bool`;
                  `Bx:real^2->bool`; `R:real`; `x:real`; `eta:real`] NS_T46P410C_U0_PT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&110 < X1`; `X1 <= x`; `x <= Xh`; `Xh <= R`] THEN REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[Xh; eta]:real^2 IN Bx` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < Xh` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`; `X1:real`; `Xh:real`; `eta:real`]
                NS_T46P410C_MOM_SPLIT) THEN
  ASM_REWRITE_TAC[p410c_F0; p410c_U0] THEN ANTS_TAC THENL
   [UNDISCH_TAC `&110 < X1` THEN REAL_ARITH_TAC; REWRITE_TAC[GSYM p410c_F0; GSYM p410c_U0]] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`; `eta:real`; `real_interval[X1,Xh]`]
                NS_T46P410C_CONT4) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[p410c_F0; p410c_U0; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`&110 < X1`; `X1 <= x`; `x <= Xh`; `Xh <= R`] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[X1,Xh]) (\x. ns_pv (p410c_U0 C Pstar U) x eta) =
                real_integral (real_interval[X1,Xh]) (\x. &4 * eta) /\
                real_integral (real_interval[X1,Xh])
                  (\x. ns_pv (p410c_U0 C Pstar U) x eta * ns_profH (p410c_F0 C Ts Pstar Fp) x eta) =
                real_integral (real_interval[X1,Xh])
                  (\x. (&4 * eta) * ns_profH (p410c_F0 C Ts Pstar Fp) x eta)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\x. ns_profH (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) x eta)
                  real_integrable_on real_interval[X1,Xh]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN REWRITE_TAC[ns_profH] THEN
    NS_T46P410C_REAL_CONT_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_CONST; REAL_INTEGRAL_LMUL] THEN REAL_ARITH_TAC);;

(* Reduction of the I and Cp discrepancies from Xh to Xt = 110 e^Ts.             *)
let NS_T46P410C_DISC_ID_IC = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R eta.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R /\ abs eta <= &1
     ==> ns_momI (p410c_F0 C Ts Pstar Fp) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) eta -
         ns_momI (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10))
                 ((&110 * (C * Pstar) pow 10) * exp(--(&5))) eta =
         ns_momI (p410c_F0 C Ts Pstar Fp) (&110 * exp Ts) eta -
         ns_momI (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) (&110 * exp Ts) eta /\
         ns_momCp (p410c_F0 C Ts Pstar Fp) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) eta -
         ns_momCp (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10))
                  ((&110 * (C * Pstar) pow 10) * exp(--(&5))) eta =
         ns_momCp (p410c_F0 C Ts Pstar Fp) (&110 * exp Ts) eta -
         ns_momCp (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) (&110 * exp Ts) eta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410c_setup0] THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SVZ NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `&110 * (C * Pstar) pow 10` NS_T46P410C_XH_FACTS) THEN
  ANTS_TAC THENL [UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
                  STRIP_TAC] THEN
  ABBREV_TAC `Xh = (&110 * (C * Pstar) pow 10) * exp(--(&5))` THEN
  ABBREV_TAC `Xt = &110 * exp Ts` THEN
  SUBGOAL_THEN `&110 < Xt /\ Xt <= Xh /\ &0 < Xh` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(--(&1 / &10)) <= &1` ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= Xh` ASSUME_TAC THENL
     [EXPAND_TAC "Xh" THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `Xh * exp(--(&1 / &10)) <= Xh` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN
    MAP_EVERY UNDISCH_TAC [`(&110 * (C * Pstar) pow 10) / &400 <= Xh * exp(--(&1 / &10))`;
                           `&110 * &4000 <= &110 * (C * Pstar) pow 10`; `&0 < Ts`;
                           `Xt <= (&110 * (C * Pstar) pow 10) / &4000`; `&110 * exp Ts = Xt`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[Xh; eta]:real^2 IN Bx` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < Xh` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`; `Xt:real`; `Xh:real`; `eta:real`]
                NS_T46P410C_MOM_SPLIT) THEN
  ASM_REWRITE_TAC[p410c_F0; p410c_U0] THEN ANTS_TAC THENL
   [UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC; REWRITE_TAC[GSYM p410c_F0; GSYM p410c_U0]] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Pstar:real`; `&110 * (C * Pstar) pow 10`; `Xh:real`; `eta:real`]
               NS_T46P410C_REF_HAS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < Xh` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM real_integrable_on] THEN
  REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> a ==> b ==> c ==> d`] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o MATCH_MP HAS_REAL_INTEGRAL_INTEGRABLE)) THEN
  REWRITE_TAC[ns_momI; ns_momCp] THEN
  MP_TAC(ISPECL [`\x. ns_profH (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) x eta`; `Xt:real`;
                 `Xh:real`] NS_T46P410C_INT_SPLIT) THEN
  MP_TAC(ISPECL [`\x. ns_pv (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) x eta pow 2`; `Xt:real`;
                 `Xh:real`] NS_T46P410C_INT_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= Xt` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN `real_integral (real_interval[Xt,Xh]) (\x. ns_profH (p410c_F0 C Ts Pstar Fp) x eta) =
                real_integral (real_interval[Xt,Xh])
                  (\x. ns_profH (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) x eta) /\
                real_integral (real_interval[Xt,Xh]) (\x. ns_pv (p410c_F0 C Ts Pstar Fp) x eta pow 2) =
                real_integral (real_interval[Xt,Xh])
                  (\x. ns_pv (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) x eta pow 2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_profH; p410c_F0] THEN
    MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `Fp:real^2->real^1`; `x:real`; `eta:real`]
                 NS_T46P410C_F0_REF) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Xt" THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* Reduction of the S discrepancy from Xh to Xt: the U-part beyond Xt is         *)
(* (G - 4 eta)^2 int_Xt^Xh (1 - rho)^2, G = U(110, eta).                          *)
let NS_T46P410C_SS_RCONT = prove
 (`!s. smooth_step real_continuous_on s`,
  GEN_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[SMOOTH_STEP_SMOOTH]);;

let NS_T46P410C_DISC_ID_S = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R eta.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R /\ abs eta <= &1
     ==> ns_momS (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U)
                 ((&110 * (C * Pstar) pow 10) * exp(--(&5))) eta -
         ns_momS (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ns_bp_refU
                 ((&110 * (C * Pstar) pow 10) * exp(--(&5))) eta -
         &8 * eta * (ns_momM (p410c_U0 C Pstar U) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) eta -
                     &4 * eta * ((&110 * (C * Pstar) pow 10) * exp(--(&5)))) =
         ns_momS (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U) (&110 * exp Ts) eta -
         ns_momS (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ns_bp_refU (&110 * exp Ts) eta -
         &8 * eta * (ns_momM (p410c_U0 C Pstar U) (&110 * exp Ts) eta - &4 * eta * (&110 * exp Ts)) +
         (ns_pv U (&110) eta - &4 * eta) pow 2 *
         real_integral (real_interval[&110 * exp Ts,(&110 * (C * Pstar) pow 10) * exp(--(&5))])
                       (\x. (&1 - p410c_rho (&110 * (C * Pstar) pow 10) x) pow 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410c_setup0] THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SVZ NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `&110 * (C * Pstar) pow 10` NS_T46P410C_XH_FACTS) THEN
  ANTS_TAC THENL [UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
                  STRIP_TAC] THEN
  ABBREV_TAC `Xh = (&110 * (C * Pstar) pow 10) * exp(--(&5))` THEN
  ABBREV_TAC `Xt = &110 * exp Ts` THEN
  SUBGOAL_THEN `&110 < Xt /\ Xt <= Xh /\ &0 < Xh` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(--(&1 / &10)) <= &1` ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= Xh` ASSUME_TAC THENL
     [EXPAND_TAC "Xh" THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `Xh * exp(--(&1 / &10)) <= Xh` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN
    MAP_EVERY UNDISCH_TAC [`(&110 * (C * Pstar) pow 10) / &400 <= Xh * exp(--(&1 / &10))`;
                           `&110 * &4000 <= &110 * (C * Pstar) pow 10`; `&0 < Ts`;
                           `Xt <= (&110 * (C * Pstar) pow 10) / &4000`; `&110 * exp Ts = Xt`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[Xh; eta]:real^2 IN Bx` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < Xh` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`; `Xt:real`; `Xh:real`; `eta:real`]
                NS_T46P410C_MOM_SPLIT) THEN
  ASM_REWRITE_TAC[p410c_F0; p410c_U0] THEN ANTS_TAC THENL
   [UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC; REWRITE_TAC[GSYM p410c_F0; GSYM p410c_U0]] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  (* the reference S on [0, Xh] split at Xt *)
  MP_TAC(SPECL [`Pstar:real`; `&110 * (C * Pstar) pow 10`; `Xh:real`; `eta:real`]
               NS_T46P410C_REF_HAS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < Xh` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\x. ns_pv ns_bp_refU x eta pow 2 -
                     ns_profE (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) x eta pow 2 / &2)
                real_integrable_on real_interval[&0,Xh]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_pv; ns_bp_refU; VECTOR_2; LIFT_DROP; REAL_INTEGRABLE_CONST];
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_INTEGRABLE_RMUL THEN
      REWRITE_TAC[real_integrable_on] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_momS] THEN
  MP_TAC(ISPECL [`\x. ns_pv ns_bp_refU x eta pow 2 -
                      ns_profE (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) x eta pow 2 / &2`;
                 `Xt:real`; `Xh:real`] NS_T46P410C_INT_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= Xt` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM ns_momS] THEN
  (* continuity on [Xt, Xh] *)
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`; `eta:real`; `real_interval[Xt,Xh]`]
                NS_T46P410C_CONT4) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[p410c_F0; p410c_U0; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`&110 < Xt`; `Xt <= x`; `x <= Xh`; `Xh <= R`] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  ABBREV_TAC `s0 = \x. ns_pv (p410c_U0 C Pstar U) x eta pow 2 -
                       ns_profE (p410c_F0 C Ts Pstar Fp) x eta pow 2 / &2` THEN
  ABBREV_TAC `sr = \x. ns_pv ns_bp_refU x eta pow 2 -
                       ns_profE (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) x eta pow 2 / &2` THEN
  SUBGOAL_THEN `(s0:real->real) real_integrable_on real_interval[Xt,Xh] /\
                (sr:real->real) real_integrable_on real_interval[Xt,Xh] /\
                (\x. ns_pv (p410c_U0 C Pstar U) x eta) real_integrable_on real_interval[Xt,Xh]`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "s0" THEN MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
      EXISTS_TAC `\x. ns_pv (p410c_U0 C Pstar U) x eta pow 2 -
                      (&2 * x * ns_pv (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) x eta pow 2) / &2` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`p410c_F0 C Ts Pstar (Fp:real^2->real^1)`; `x:real`; `eta:real`]
                      NSMF_PROFE_SQ) THEN
        ANTS_TAC THENL [MAP_EVERY UNDISCH_TAC [`&110 < Xt`; `Xt <= x`] THEN REAL_ARITH_TAC;
                        SIMP_TAC[]];
        MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_T46P410C_REAL_CONT_TAC];
      EXPAND_TAC "sr" THEN MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
      MAP_EVERY EXISTS_TAC [`&0`; `Xh:real`] THEN ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
      UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the pointwise identity on [Xt, Xh] *)
  SUBGOAL_THEN
   `real_integral (real_interval[Xt,Xh])
      (\x. (ns_pv U (&110) eta - &4 * eta) pow 2 *
           (&1 - p410c_rho (&110 * (C * Pstar) pow 10) x) pow 2) =
    real_integral (real_interval[Xt,Xh])
      (\x. ((s0 x - sr x) - (&8 * eta) * ns_pv (p410c_U0 C Pstar U) x eta) + &32 * eta pow 2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["s0"; "sr"] THEN BETA_TAC THEN
    SUBGOAL_THEN `ns_profE (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) x eta =
                  ns_profE (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) x eta` SUBST1_TAC THENL
     [REWRITE_TAC[ns_profE; p410c_F0] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC NS_T46P410C_F0_REF THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "Xt" THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&110 < x` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&110 < Xt`; `Xt <= x`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`C:real`; `Ts:real`; `Pstar:real`; `&110 * (C * Pstar) pow 10`;
                   `Fp:real^2->real^1`; `U:real^2->real^1`; `\e:real. &0`; `\e:real. &0`;
                   `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `vector[x; eta]:real^2`]
                  NS_T46P410C_F2_RIGHT) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[p410c_ub; REAL_MUL_LZERO; REAL_ADD_RID; GSYM p410c_U0] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[ns_pv; LIFT_DROP; ns_bp_refU; VECTOR_2; p410c_G] THEN
    REWRITE_TAC[GSYM ns_pv] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[Xt,Xh])
      (\x. ((s0 x - sr x) - (&8 * eta) * ns_pv (p410c_U0 C Pstar U) x eta) + &32 * eta pow 2) =
    ((real_integral (real_interval[Xt,Xh]) s0 - real_integral (real_interval[Xt,Xh]) sr) -
     (&8 * eta) * real_integral (real_interval[Xt,Xh]) (\x. ns_pv (p410c_U0 C Pstar U) x eta)) +
    &32 * eta pow 2 * (Xh - Xt)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRAL_SUB; REAL_INTEGRAL_LMUL; REAL_INTEGRAL_CONST;
                 REAL_INTEGRABLE_SUB; REAL_INTEGRABLE_LMUL; REAL_INTEGRABLE_CONST; ETA_AX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[Xt,Xh])
      (\x. (ns_pv U (&110) eta - &4 * eta) pow 2 *
           (&1 - p410c_rho (&110 * (C * Pstar) pow 10) x) pow 2) =
    (ns_pv U (&110) eta - &4 * eta) pow 2 *
    real_integral (real_interval[Xt,Xh]) (\x. (&1 - p410c_rho (&110 * (C * Pstar) pow 10) x) pow 2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; p410c_rho] THEN
    SUBGOAL_THEN `(\x. smooth_step(&2000 * x / (&110 * (C * Pstar) pow 10) - &1)) =
                  smooth_step o (\x. &2000 * x / (&110 * (C * Pstar) pow 10) - &1)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC[NS_T46P410C_SS_RCONT] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`real_integral (real_interval[Xt,Xh])
      (\x. (ns_pv U (&110) eta - &4 * eta) pow 2 *
           (&1 - p410c_rho (&110 * (C * Pstar) pow 10) x) pow 2) =
    real_integral (real_interval[Xt,Xh])
      (\x. ((s0 x - sr x) - (&8 * eta) * ns_pv (p410c_U0 C Pstar U) x eta) + &32 * eta pow 2)`;
    `real_integral (real_interval[Xt,Xh])
      (\x. ((s0 x - sr x) - (&8 * eta) * ns_pv (p410c_U0 C Pstar U) x eta) + &32 * eta pow 2) =
    ((real_integral (real_interval[Xt,Xh]) s0 - real_integral (real_interval[Xt,Xh]) sr) -
     (&8 * eta) * real_integral (real_interval[Xt,Xh]) (\x. ns_pv (p410c_U0 C Pstar U) x eta)) +
    &32 * eta pow 2 * (Xh - Xt)`;
    `real_integral (real_interval[Xt,Xh])
      (\x. (ns_pv U (&110) eta - &4 * eta) pow 2 *
           (&1 - p410c_rho (&110 * (C * Pstar) pow 10) x) pow 2) =
    (ns_pv U (&110) eta - &4 * eta) pow 2 *
    real_integral (real_interval[Xt,Xh]) (\x. (&1 - p410c_rho (&110 * (C * Pstar) pow 10) x) pow 2)`] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f20: smoothness in eta and eta-derivatives of the discrepancies:  *)
(* the slices of the moment maps of the base pair, the closed forms of the    *)
(* reference, and the derivative combinators.                                 *)
(* ========================================================================= *)

let NS_T46P410C_SLICE0 = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R Y.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\ &0 < Y /\ Y <= R
     ==> open {t:real^1 | vector[Y; drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} /\
         (!e. abs e <= &1 ==> lift e IN {t:real^1 | vector[Y; drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) /\
         smooth_map_on {t:real^1 | vector[Y; drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} (\t. lift(ns_momM (p410c_U0 C Pstar U) Y (drop t))) /\
         (!e. abs e <= &1 ==> ((\s. ns_momM (p410c_U0 C Pstar U) Y s) has_real_derivative ns_bp_deta (ns_momM (p410c_U0 C Pstar U)) Y e) (atreal e)) /\
         smooth_map_on {t:real^1 | vector[Y; drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} (\t. lift(ns_momI (p410c_F0 C Ts Pstar Fp) Y (drop t))) /\
         (!e. abs e <= &1 ==> ((\s. ns_momI (p410c_F0 C Ts Pstar Fp) Y s) has_real_derivative ns_bp_deta (ns_momI (p410c_F0 C Ts Pstar Fp)) Y e) (atreal e)) /\
         smooth_map_on {t:real^1 | vector[Y; drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} (\t. lift(ns_momJ (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U) Y (drop t))) /\
         (!e. abs e <= &1 ==> ((\s. ns_momJ (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U) Y s) has_real_derivative ns_bp_deta (ns_momJ (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U)) Y e) (atreal e)) /\
         smooth_map_on {t:real^1 | vector[Y; drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} (\t. lift(ns_momS (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U) Y (drop t))) /\
         (!e. abs e <= &1 ==> ((\s. ns_momS (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U) Y s) has_real_derivative ns_bp_deta (ns_momS (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U)) Y e) (atreal e)) /\
         smooth_map_on {t:real^1 | vector[Y; drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} (\t. lift(ns_momCp (p410c_F0 C Ts Pstar Fp) Y (drop t))) /\
         (!e. abs e <= &1 ==> ((\s. ns_momCp (p410c_F0 C Ts Pstar Fp) Y s) has_real_derivative ns_bp_deta (ns_momCp (p410c_F0 C Ts Pstar Fp)) Y e) (atreal e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410c_setup0] THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SVZ NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM p410c_F0; GSYM p410c_U0] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`] NS_T46P410C_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (Bx INTER {w:real^2 | &0 < w$1})` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN
    ASM_REWRITE_TAC[REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. abs e <= &1 ==> vector[Y; e]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM; VECTOR_2] THEN
    CONJ_TAC THENL [ALL_TAC; UNDISCH_TAC `&0 < Y` THEN REAL_ARITH_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < Y` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun m -> MP_TAC(ISPECL [`Bx INTER {w:real^2 | &0 < w$1}`; m; `Y:real`]
                                    NS_T46P410C_SLICE_MMAP)) [`ns_momM (p410c_U0 C Pstar (U:real^2->real^1))`; `ns_momI (p410c_F0 C Ts Pstar (Fp:real^2->real^1))`; `ns_momJ (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (p410c_U0 C Pstar (U:real^2->real^1))`; `ns_momS (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (p410c_U0 C Pstar (U:real^2->real^1))`; `ns_momCp (p410c_F0 C Ts Pstar (Fp:real^2->real^1))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IN_ELIM_THM; LIFT_DROP]);;

(* The constants of the reference moments at Xt, and the five discrepancies    *)
(* (of the base pair against the reference) with their eta-derivatives.       *)
let p410c_kap = new_definition
 `p410c_kap C Ts Pstar = real_integral (real_interval[(&110 * exp Ts),((&110 * (C * Pstar) pow 10) * exp(--(&5)))]) (\x. (&1 - p410c_rho (&110 * (C * Pstar) pow 10) x) pow 2)`;;

let p410c_cI = new_definition
 `p410c_cI C Ts Pstar = (sqrt(&2) * Pstar * (&110 * (C * Pstar) pow 10) rpow (--(&1 / &10)) * (&110 * exp Ts) rpow (&8 / &5) / (&8 / &5))`;;

let p410c_cS = new_definition
 `p410c_cS C Ts Pstar = ((Pstar pow 2 * (&110 * (C * Pstar) pow 10) rpow (--(&1 / &5))) * (&110 * exp Ts) rpow (&6 / &5) / (&6 / &5) / &2)`;;

let p410c_cC = new_definition
 `p410c_cC C Ts Pstar = (Pstar pow 2 * (&110 * (C * Pstar) pow 10) rpow (--(&1 / &5)) / &2 * (&110 * exp Ts) rpow (&1 / &5) / (&1 / &5))`;;

let p410c_dM = new_definition
 `p410c_dM C Pstar (U:real^2->real^1) = \e. --(ns_momM (p410c_U0 C Pstar U) ((&110 * (C * Pstar) pow 10) / &1000) e - &4 * e * ((&110 * (C * Pstar) pow 10) / &1000)) * inv (&110 * (C * Pstar) pow 10)`;;

let p410c_dMp = new_definition
 `p410c_dMp C Pstar (U:real^2->real^1) e = --(ns_bp_deta (ns_momM (p410c_U0 C Pstar U)) ((&110 * (C * Pstar) pow 10) / &1000) e - &4 * ((&110 * (C * Pstar) pow 10) / &1000)) * inv (&110 * (C * Pstar) pow 10)`;;

let p410c_dI = new_definition
 `p410c_dI C Ts Pstar (Fp:real^2->real^1) = \e. --(ns_momI (p410c_F0 C Ts Pstar Fp) (&110 * exp Ts) e - p410c_cI C Ts Pstar * inv(&1 + e pow 2)) * inv((&110 * (C * Pstar) pow 10) * sqrt (&110 * (C * Pstar) pow 10))`;;

let p410c_dIp = new_definition
 `p410c_dIp C Ts Pstar (Fp:real^2->real^1) e = --(ns_bp_deta (ns_momI (p410c_F0 C Ts Pstar Fp)) (&110 * exp Ts) e - p410c_cI C Ts Pstar * (--(&2 * e) * inv(&1 + e pow 2) pow 2)) * inv((&110 * (C * Pstar) pow 10) * sqrt (&110 * (C * Pstar) pow 10))`;;

let p410c_dJ = new_definition
 `p410c_dJ C Ts Pstar (Fp:real^2->real^1) (U:real^2->real^1) = \e. --(ns_momJ (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U) ((&110 * (C * Pstar) pow 10) / &1000) e - &4 * e * ns_momI (p410c_F0 C Ts Pstar Fp) ((&110 * (C * Pstar) pow 10) / &1000) e) * inv((&110 * (C * Pstar) pow 10) * sqrt (&110 * (C * Pstar) pow 10))`;;

let p410c_dJp = new_definition
 `p410c_dJp C Ts Pstar (Fp:real^2->real^1) (U:real^2->real^1) e = --(ns_bp_deta (ns_momJ (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U)) ((&110 * (C * Pstar) pow 10) / &1000) e - (&4 * ns_momI (p410c_F0 C Ts Pstar Fp) ((&110 * (C * Pstar) pow 10) / &1000) e + &4 * e * ns_bp_deta (ns_momI (p410c_F0 C Ts Pstar Fp)) ((&110 * (C * Pstar) pow 10) / &1000) e)) * inv((&110 * (C * Pstar) pow 10) * sqrt (&110 * (C * Pstar) pow 10))`;;

let p410c_dS = new_definition
 `p410c_dS C Ts Pstar (Fp:real^2->real^1) (U:real^2->real^1) = \e. --((ns_momS (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U) (&110 * exp Ts) e - (&16 * e pow 2 * (&110 * exp Ts) - p410c_cS C Ts Pstar * inv(&1 + e pow 2) pow 2) - &8 * e * (ns_momM (p410c_U0 C Pstar U) (&110 * exp Ts) e - &4 * e * (&110 * exp Ts))) + (ns_pv U (&110) e - &4 * e) pow 2 * p410c_kap C Ts Pstar) * inv (&110 * (C * Pstar) pow 10)`;;

let p410c_dSp = new_definition
 `p410c_dSp C Ts Pstar (Fp:real^2->real^1) (U:real^2->real^1) e = --((ns_bp_deta (ns_momS (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U)) (&110 * exp Ts) e - (&32 * e * (&110 * exp Ts) - p410c_cS C Ts Pstar * (--(&4 * e) * inv(&1 + e pow 2) pow 3)) - &8 * (ns_momM (p410c_U0 C Pstar U) (&110 * exp Ts) e - &4 * e * (&110 * exp Ts)) - &8 * e * (ns_bp_deta (ns_momM (p410c_U0 C Pstar U)) (&110 * exp Ts) e - &4 * (&110 * exp Ts))) + &2 * (ns_pv U (&110) e - &4 * e) * (ns_peta U (&110) e - &4) * p410c_kap C Ts Pstar) * inv (&110 * (C * Pstar) pow 10)`;;

let p410c_dC = new_definition
 `p410c_dC C Ts Pstar (Fp:real^2->real^1) = \e. --(ns_momCp (p410c_F0 C Ts Pstar Fp) (&110 * exp Ts) e - p410c_cC C Ts Pstar * inv(&1 + e pow 2) pow 2)`;;

let p410c_dCp = new_definition
 `p410c_dCp C Ts Pstar (Fp:real^2->real^1) e = --(ns_bp_deta (ns_momCp (p410c_F0 C Ts Pstar Fp)) (&110 * exp Ts) e - p410c_cC C Ts Pstar * (--(&4 * e) * inv(&1 + e pow 2) pow 3))`;;


(* Database entries for REAL_DIFF_CONV from a derivative valid on |x| <= 1.      *)
let NS_T46P410C_CHAIN_COND th =
  let ETA_THM = prove
   (`(f has_real_derivative f') net <=> ((\x. f x) has_real_derivative f') net`,
    REWRITE_TAC[ETA_AX]) in
  let ETA_TWEAK =
    PURE_REWRITE_RULE [IMP_CONJ] o
    GEN_REWRITE_RULE (LAND_CONV o ONCE_DEPTH_CONV) [ETA_THM] o SPEC_ALL in
  map ETA_TWEAK (CONJUNCTS(REWRITE_RULE[FORALL_AND_THM]
                   (MATCH_MP HAS_REAL_DERIVATIVE_CHAIN th)));;

(* The eta-derivative of the axial value G = U(110, eta).                        *)
let NS_T46P410C_G_DERIV = prove
 (`!V (U:real^2->real^1).
     open V /\ smooth_map_on V U /\ (!e. abs e <= &1 ==> vector[&110; e]:real^2 IN V)
     ==> !e. abs e <= &1 ==> ((\s. ns_pv U (&110) s) has_real_derivative ns_peta U (&110) e) (atreal e)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[]);;

(* The eta-derivatives of the five discrepancies.                                 *)
let NS_T46P410C_DISC_DERIV = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R e.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R /\ abs e <= &1
     ==> (p410c_dM C Pstar U has_real_derivative p410c_dMp C Pstar U e) (atreal e) /\
         (p410c_dI C Ts Pstar Fp has_real_derivative p410c_dIp C Ts Pstar Fp e) (atreal e) /\
         (p410c_dJ C Ts Pstar Fp U has_real_derivative p410c_dJp C Ts Pstar Fp U e) (atreal e) /\
         (p410c_dS C Ts Pstar Fp U has_real_derivative p410c_dSp C Ts Pstar Fp U e) (atreal e) /\
         (p410c_dC C Ts Pstar Fp has_real_derivative p410c_dCp C Ts Pstar Fp e) (atreal e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                (&0) (:real^1) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0)
                (\e. &0) (\e. &0) (\e. &0) Kb (Pi0:real->real) W Bx R` ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup0 h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                   Kb (Pi0:real->real) W Bx R` THEN REWRITE_TAC[p410c_setup0];
    ALL_TAC] THEN
  MP_TAC(SPECL p410c_SVZ NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `&110 * (C * Pstar) pow 10` NS_T46P410C_XH_FACTS) THEN
  ANTS_TAC THENL [UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
                  STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < &110 * exp Ts /\ &110 * exp Ts <= R /\
                &0 < (&110 * (C * Pstar) pow 10) / &1000 /\
                (&110 * (C * Pstar) pow 10) / &1000 <= R` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(--(&1 / &10)) <= &1 /\ &0 <= (&110 * (C * Pstar) pow 10) * exp(--(&5))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--(&1 / &10)) <=
                  (&110 * (C * Pstar) pow 10) * exp(--(&5))` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `Ts:real` REAL_EXP_POS_LT) THEN
    MAP_EVERY UNDISCH_TAC
     [`(&110 * (C * Pstar) pow 10) / &400 <=
       ((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--(&1 / &10))`;
      `&110 * &4000 <= &110 * (C * Pstar) pow 10`;
      `&110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &4000`;
      `(&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `R:real`;
                `&110 * exp Ts`] NS_T46P410C_SLICE0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `R:real`;
                `(&110 * (C * Pstar) pow 10) / &1000`] NS_T46P410C_SLICE0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!e. abs e <= &1 ==> ((\s. ns_pv U (&110) s) has_real_derivative ns_peta U (&110) e) (atreal e)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410C_G_DERIV THEN EXISTS_TAC `V:real^2->bool` THEN
    UNDISCH_TAC `p410c_setup0 h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb
                   (Pi0:real->real) W Bx R` THEN
    REWRITE_TAC[p410c_setup0; p410c_setup; p410c_ctx; p410c_exitV] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ns_bp_chalf (&0) SUBSET (V:real^2->bool)` THEN
    REWRITE_TAC[SUBSET; ns_bp_chalf; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&1 + e pow 2 = &0) /\ &0 < &1 + e pow 2` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
  REWRITE_TAC[p410c_dM; p410c_dMp; p410c_dI; p410c_dIp; p410c_dJ; p410c_dJp; p410c_dS; p410c_dSp;
              p410c_dC; p410c_dCp] THEN
  REPEAT CONJ_TAC THEN
  W(fun (asl,w) ->
    let fn = rand(rator(rator w)) in
    let db = List.concat (map (fun (_,th) -> try NS_T46P410C_CHAIN_COND th with Failure _ -> []) asl) in
    MP_TAC(DISCH_ALL(NS_T46P410C_RDERIV db fn `e:real`))) THEN
  REPEAT(ANTS_TAC THENL
          [FIRST_ASSUM ACCEPT_TAC ORELSE (REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
           ASM_REWRITE_TAC[];
           ALL_TAC]) THEN
  MATCH_MP_TAC NS_T46P410C_DERIV_EQ THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  UNDISCH_TAC `&0 < &1 + e pow 2` THEN CONV_TAC REAL_FIELD);;

let NS_T46P410C_SL_INV = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> ~(f x = &0))
     ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. &1`; `f:real^M->real`] NS_T46P410_SL_DIV) THEN
  ASM_REWRITE_TAC[NS_T46P410_SL_CONST; real_div; REAL_MUL_LID]);;

let NS_T46P410C_SL_ID1 = prove
 (`!s. smooth_map_on s (\t:real^1. lift(drop t))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN GEN_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
  REWRITE_TAC[SUBSET_UNIV; GSYM I_DEF; SMOOTH_MAP_ON_ID]);;

let p410c_SMOOTH1_TAC =
  REPEAT(FIRST [MATCH_ACCEPT_TAC NS_T46P410_SL_CONST; MATCH_ACCEPT_TAC NS_T46P410C_SL_ID1;
                FIRST_ASSUM MATCH_ACCEPT_TAC;
                MATCH_MP_TAC NS_T46P410_SL_ADD THEN REPEAT CONJ_TAC;
                MATCH_MP_TAC NS_T46P410_SL_SUB THEN REPEAT CONJ_TAC;
                MATCH_MP_TAC NS_T46P410_SL_MUL THEN REPEAT CONJ_TAC;
                MATCH_MP_TAC NS_T46P410_SL_NEG THEN REPEAT CONJ_TAC;
                MATCH_MP_TAC NS_T46P410_SL_POW THEN REPEAT CONJ_TAC;
                MATCH_MP_TAC NS_T46P410C_SL_INV THEN REPEAT CONJ_TAC]);;

(* The five discrepancies are smooth near [-1, 1].                                 *)
let NS_T46P410C_DISC_SMOOTH = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real) W Bx R.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R
     ==> ?O. open O /\ (!e. abs e <= &1 ==> lift e IN O) /\
             smooth_map_on O (\t. lift(p410c_dM C Pstar U (drop t))) /\
             smooth_map_on O (\t. lift(p410c_dI C Ts Pstar Fp (drop t))) /\
             smooth_map_on O (\t. lift(p410c_dJ C Ts Pstar Fp U (drop t))) /\
             smooth_map_on O (\t. lift(p410c_dS C Ts Pstar Fp U (drop t))) /\
             smooth_map_on O (\t. lift(p410c_dC C Ts Pstar Fp (drop t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                (&0) (:real^1) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0)
                (\e. &0) (\e. &0) (\e. &0) Kb (Pi0:real->real) W Bx R` ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup0 h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                   Kb (Pi0:real->real) W Bx R` THEN REWRITE_TAC[p410c_setup0];
    ALL_TAC] THEN
  MP_TAC(SPECL p410c_SVZ NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `&110 * (C * Pstar) pow 10` NS_T46P410C_XH_FACTS) THEN
  ANTS_TAC THENL [UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
                  STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < &110 * exp Ts /\ &110 * exp Ts <= R /\
                &0 < (&110 * (C * Pstar) pow 10) / &1000 /\
                (&110 * (C * Pstar) pow 10) / &1000 <= R` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(--(&1 / &10)) <= &1 /\ &0 <= (&110 * (C * Pstar) pow 10) * exp(--(&5))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--(&1 / &10)) <=
                  (&110 * (C * Pstar) pow 10) * exp(--(&5))` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `Ts:real` REAL_EXP_POS_LT) THEN
    MAP_EVERY UNDISCH_TAC
     [`(&110 * (C * Pstar) pow 10) / &400 <=
       ((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--(&1 / &10))`;
      `&110 * &4000 <= &110 * (C * Pstar) pow 10`;
      `&110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &4000`;
      `(&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `R:real`;
                `&110 * exp Ts`] NS_T46P410C_SLICE0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `R:real`;
                `(&110 * (C * Pstar) pow 10) / &1000`] NS_T46P410C_SLICE0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (V:real^2->bool) /\ smooth_map_on V (U:real^2->real^1) /\
                (!e. abs e <= &1 ==> vector[&110; e]:real^2 IN V)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup0 h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                   Kb (Pi0:real->real) W Bx R` THEN
    REWRITE_TAC[p410c_setup0; p410c_setup; p410c_ctx; p410c_exitV] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ns_bp_chalf (&0) SUBSET (V:real^2->bool)` THEN
    REWRITE_TAC[SUBSET; ns_bp_chalf; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\X e. ns_pv (U:real^2->real^1) X e`; `&110`]
                NS_T46P410C_SLICE_MMAP) THEN
  SUBGOAL_THEN `ns_bp_mmap (\X e. ns_pv (U:real^2->real^1) X e) = U` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_bp_mmap; ns_pv; NS_T46P410_VECTOR2_ETA; LIFT_DROP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V}` THEN
  SUBGOAL_THEN `open (({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V}) /\ (!e. abs e <= &1 ==> lift e IN ({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V})` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_INTER; IN_ELIM_THM; LIFT_DROP; VECTOR_2] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V}) (\t. lift(ns_momM (p410c_U0 C Pstar (U:real^2->real^1)) (&110 * exp Ts) (drop t))) /\
                smooth_map_on (({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V}) (\t. lift(ns_momI (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (&110 * exp Ts) (drop t))) /\
                smooth_map_on (({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V}) (\t. lift(ns_momJ (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (p410c_U0 C Pstar (U:real^2->real^1)) (&110 * exp Ts) (drop t))) /\
                smooth_map_on (({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V}) (\t. lift(ns_momS (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (p410c_U0 C Pstar (U:real^2->real^1)) (&110 * exp Ts) (drop t))) /\
                smooth_map_on (({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V}) (\t. lift(ns_momCp (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (&110 * exp Ts) (drop t))) /\
                smooth_map_on (({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V}) (\t. lift(ns_momM (p410c_U0 C Pstar (U:real^2->real^1)) ((&110 * (C * Pstar) pow 10) / &1000) (drop t))) /\
                smooth_map_on (({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V}) (\t. lift(ns_momI (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) ((&110 * (C * Pstar) pow 10) / &1000) (drop t))) /\
                smooth_map_on (({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V}) (\t. lift(ns_momJ (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (p410c_U0 C Pstar (U:real^2->real^1)) ((&110 * (C * Pstar) pow 10) / &1000) (drop t))) /\
                smooth_map_on (({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V}) (\t. lift(ns_momS (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (p410c_U0 C Pstar (U:real^2->real^1)) ((&110 * (C * Pstar) pow 10) / &1000) (drop t))) /\
                smooth_map_on (({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V}) (\t. lift(ns_momCp (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) ((&110 * (C * Pstar) pow 10) / &1000) (drop t))) /\
                smooth_map_on (({t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}} INTER {t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}) INTER {t:real^1 | vector[&110; drop t]:real^2 IN V}) (\t. lift(ns_pv (U:real^2->real^1) (&110) (drop t)))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    FIRST [EXISTS_TAC `{t:real^1 | vector[(&110 * exp Ts); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}` THEN CONJ_TAC THENL [SET_TAC[]; ASM_REWRITE_TAC[]] THEN NO_TAC;
           EXISTS_TAC `{t:real^1 | vector[((&110 * (C * Pstar) pow 10) / &1000); drop t]:real^2 IN Bx INTER {w:real^2 | &0 < w$1}}` THEN CONJ_TAC THENL [SET_TAC[]; ASM_REWRITE_TAC[]] THEN NO_TAC;
           EXISTS_TAC `{t:real^1 | vector[&110; drop t]:real^2 IN V}` THEN CONJ_TAC THENL [SET_TAC[]; ASM_REWRITE_TAC[ns_pv]] THEN NO_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p410c_dM; p410c_dI; p410c_dJ; p410c_dS; p410c_dC] THEN
  REPEAT CONJ_TAC THEN p410c_SMOOTH1_TAC THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  MP_TAC(SPEC `drop t` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f21: bounds of the five discrepancies and of their derivatives:  *)
(* |d|, |d'| <= (2 + Pstar) ep under largeness conditions on C (given B, Ts). *)
(* ========================================================================= *)

(* The preamble of the bound lemmas: the base setup, the layout of the radii, *)
(* the exit data at 110 and the base moments at 110.                          *)
let p410c_PRE0_TAC =
  SUBGOAL_THEN `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                (&0) (:real^1) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0)
                (\e. &0) (\e. &0) (\e. &0) Kb (Pi0:real->real) W Bx R` ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup0 h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                   Kb (Pi0:real->real) W Bx R` THEN REWRITE_TAC[p410c_setup0];
    ALL_TAC] THEN
  MP_TAC(SPECL p410c_SVZ NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM p410c_F0; GSYM p410c_U0] THEN STRIP_TAC THEN
  MP_TAC(SPEC `&110 * (C * Pstar) pow 10` NS_T46P410C_XH_FACTS) THEN
  ANTS_TAC THENL [UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
                  STRIP_TAC] THEN
  SUBGOAL_THEN `&110 < &110 * exp Ts /\ &110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &1000 /\
                &110 < (&110 * (C * Pstar) pow 10) / &1000 /\
                (&110 * (C * Pstar) pow 10) / &1000 <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
                (&110 * (C * Pstar) pow 10) / &1000 <= R /\ &110 * exp Ts <= R /\
                (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= &110 * (C * Pstar) pow 10 /\
                &0 < &110 * (C * Pstar) pow 10 /\ &1 <= &110 * (C * Pstar) pow 10`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(--(&1 / &10)) <= &1 /\ &0 <= (&110 * (C * Pstar) pow 10) * exp(--(&5))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--(&1 / &10)) <=
                  (&110 * (C * Pstar) pow 10) * exp(--(&5))` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN
    MAP_EVERY UNDISCH_TAC
     [`(&110 * (C * Pstar) pow 10) / &400 <=
       ((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--(&1 / &10))`;
      `&110 * &4000 <= &110 * (C * Pstar) pow 10`; `&0 < Ts`;
      `&110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &4000`;
      `(&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R`;
      `(&110 * (C * Pstar) pow 10) * exp(--(&5)) <= &110 * (C * Pstar) pow 10`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p410c_ctx h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe`
  ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                (&0) (:real^1) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0)
                (\e. &0) (\e. &0) (\e. &0) Kb (Pi0:real->real) W Bx R` THEN
    SIMP_TAC[p410c_setup];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                `e:real`] NS_T46P410C_EXIT_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (p410c_SVZ @ [`e:real`]) NS_T46P410C_MOM110) THEN
  ASM_REWRITE_TAC[GSYM p410c_F0; GSYM p410c_U0] THEN STRIP_TAC;;

(* The M discrepancy: |dM|, |dM'| <= ep / 500.                                   *)
let NS_T46P410C_DB_M = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R e.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R /\ abs e <= &1 /\
     &1000 * (B + &440) <= ep * (&110 * (C * Pstar) pow 10)
     ==> abs(p410c_dM C Pstar U e) <= ep / &500 /\ abs(p410c_dMp C Pstar U e) <= ep / &500`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN p410c_PRE0_TAC THEN
  ABBREV_TAC `X1 = (&110 * (C * Pstar) pow 10) / &1000` THEN
  SUBGOAL_THEN `vector[X1; e]:real^2 IN Bx` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&110 < X1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`; `&110`; `X1:real`; `e:real`]
                NS_T46P410C_MOM_SPLIT) THEN
  ASM_REWRITE_TAC[p410c_F0; p410c_U0] THEN ANTS_TAC THENL
   [UNDISCH_TAC `&110 < X1` THEN REAL_ARITH_TAC; REWRITE_TAC[GSYM p410c_F0; GSYM p410c_U0]] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`; `e:real`; `real_interval[&110,X1]`]
                NS_T46P410C_CONT4) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[p410c_F0; p410c_U0; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`x <= X1`; `X1 <= R`; `&110 <= x`] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `!x. &110 <= x /\ x <= X1
                    ==> abs(ns_pv (p410c_U0 C Pstar U) x e - &4 * e) <= ep /\
                        abs(ns_peta (p410c_U0 C Pstar U) x e - &4) <= ep` ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p410c_U0] THEN
    MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                  `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                  `&0`; `(:real^1)`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`;
                  `\e:real. &0`; `\e:real. &0`; `Kb:real`; `Pi0:real->real`; `W:real^2->bool`;
                  `Bx:real^2->bool`; `R:real`; `x:real`; `e:real`] NS_T46P410C_U0_PT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`x <= X1`; `X1 <= R`] THEN REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(real_integral (real_interval[&110,X1]) (\x. ns_pv (p410c_U0 C Pstar U) x e - &4 * e)) <=
    ep * (X1 - &110) /\
    abs(real_integral (real_interval[&110,X1]) (\x. ns_peta (p410c_U0 C Pstar U) x e - &4)) <=
    ep * (X1 - &110)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46P410C_INT_ABS_BOUND THEN
    (CONJ_TAC THENL [UNDISCH_TAC `&110 < X1` THEN REAL_ARITH_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_T46P410C_REAL_CONT_TAC; ALL_TAC]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&110,X1]) (\x. ns_pv (p410c_U0 C Pstar U) x e - &4 * e) =
    real_integral (real_interval[&110,X1]) (\x. ns_pv (p410c_U0 C Pstar U) x e) - &4 * e * (X1 - &110) /\
    real_integral (real_interval[&110,X1]) (\x. ns_peta (p410c_U0 C Pstar U) x e - &4) =
    real_integral (real_interval[&110,X1]) (\x. ns_peta (p410c_U0 C Pstar U) x e) - &4 * (X1 - &110)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&110 <= X1` ASSUME_TAC THENL
     [UNDISCH_TAC `&110 < X1` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INTEGRAL_SUB; REAL_INTEGRAL_CONST; REAL_INTEGRABLE_CONST;
                 REAL_INTEGRABLE_CONTINUOUS; ETA_AX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p410c_dM; p410c_dMp] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < (&110 * (C * Pstar) pow 10)` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!D. abs D <= ep * (&110 * (C * Pstar) pow 10) / &500
                    ==> abs(--D * inv (&110 * (C * Pstar) pow 10)) <= ep / &500` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < &110 * (C * Pstar) pow 10` THEN
    SPEC_TAC(`&110 * (C * Pstar) pow 10`, `XR:real`) THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < XR ==> abs XR = XR`; GSYM real_div; REAL_LE_LDIV_EQ] THEN
    UNDISCH_TAC `abs D <= ep * XR / &500` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ep * (&110 * (C * Pstar) pow 10) = &1000 * (ep * X1)` ASSUME_TAC THENL
   [EXPAND_TAC "X1" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `ep * (&110 * (C * Pstar) pow 10) = &1000 * (ep * X1)` THEN
  MAP_EVERY UNDISCH_TAC
   [`abs(real_integral (real_interval[&110,X1]) (\x. ns_pv (p410c_U0 C Pstar U) x e - &4 * e)) <=
     ep * (X1 - &110)`;
    `abs(real_integral (real_interval[&110,X1]) (\x. ns_peta (p410c_U0 C Pstar U) x e - &4)) <=
     ep * (X1 - &110)`;
    `real_integral (real_interval[&110,X1]) (\x. ns_pv (p410c_U0 C Pstar U) x e - &4 * e) =
     real_integral (real_interval[&110,X1]) (\x. ns_pv (p410c_U0 C Pstar U) x e) - &4 * e * (X1 - &110)`;
    `real_integral (real_interval[&110,X1]) (\x. ns_peta (p410c_U0 C Pstar U) x e - &4) =
     real_integral (real_interval[&110,X1]) (\x. ns_peta (p410c_U0 C Pstar U) x e) - &4 * (X1 - &110)`;
    `abs(ns_momM U (&110) e) <= B`; `abs(ns_bp_deta (ns_momM U) (&110) e) <= B`;
    `&1000 * (B + &440) <= ep * (&110 * (C * Pstar) pow 10)`; `(&110 * (C * Pstar) pow 10) / &1000 = X1`; `abs e <= &1`; `&0 < ep`] THEN
  REAL_ARITH_TAC);;

(* Pointwise bounds of the base pair on [110, min(R, XR)]: H0 <= sqrt(2x(1 +     *)
(* 1.01 Pstar^2)) and |2 x F0_eta| <= 2 (B + 2) Xt e^B / C + (1 + 1/400) H0.     *)
let NS_T46P410C_PB0 = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R x e.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     &2 * (B + &2) * (&110 * exp Ts) * exp(&2 * B) <= C pow 2 /\
     &110 <= x /\ x <= &110 * (C * Pstar) pow 10 /\ abs e <= &1
     ==> &0 < ns_pv (p410c_F0 C Ts Pstar Fp) x e /\
         &0 <= ns_profH (p410c_F0 C Ts Pstar Fp) x e /\
         ns_profH (p410c_F0 C Ts Pstar Fp) x e <= sqrt(&2 * x * (&1 + &101 / &100 * Pstar pow 2)) /\
         abs(&2 * x * ns_peta (p410c_F0 C Ts Pstar Fp) x e) <=
           &2 * (B + &2) * (&110 * exp Ts) * exp B / C +
           (&1 + &1 / &400) * ns_profH (p410c_F0 C Ts Pstar Fp) x e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                (&0) (:real^1) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0)
                (\e. &0) (\e. &0) (\e. &0) Kb (Pi0:real->real) W Bx R` ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup0 h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                   Kb (Pi0:real->real) W Bx R` THEN REWRITE_TAC[p410c_setup0];
    ALL_TAC] THEN
  MP_TAC(SPECL p410c_SVZ NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (p410c_SVZ @ [`x:real`; `e:real`]) NS_T46P410C_PB) THEN
  ASM_REWRITE_TAC[GSYM p410c_F0; GSYM p410c_U0] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_profH (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) x e pow 2 =
                &2 * x * ns_profE (p410c_F0 C Ts Pstar Fp) x e pow 2 /\
                &0 <= ns_profH (p410c_F0 C Ts Pstar Fp) x e /\
                &2 * x * ns_peta (p410c_F0 C Ts Pstar Fp) x e =
                ns_profH (p410c_F0 C Ts Pstar Fp) x e *
                (ns_peta (p410c_F0 C Ts Pstar Fp) x e / ns_pv (p410c_F0 C Ts Pstar Fp) x e)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `sqrt(&2 * x) pow 2 = &2 * x` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN UNDISCH_TAC `&110 <= x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_profH; ns_profE] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_MUL] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      UNDISCH_TAC `&110 <= x` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < ns_pv (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) x e` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `H0 = ns_profH (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) x e` THEN
  ABBREV_TAC `E2 = ns_profE (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) x e pow 2` THEN
  ABBREV_TAC `r = ns_peta (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) x e /
                  ns_pv (p410c_F0 C Ts Pstar Fp) x e` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
            [UNDISCH_TAC `&110 <= x` THEN REAL_ARITH_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs H0 = H0` SUBST1_TAC THENL [ASM_REWRITE_TAC[REAL_ABS_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 * (B + &2) * (&110 * exp Ts) * exp B / C` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ARITH `&0 <= &2`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [UNDISCH_TAC `&0 < B` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MP_TAC(SPEC `Ts:real` REAL_EXP_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    UNDISCH_TAC `&0 < C` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `x <= &110 * exp Ts` THENL
   [MP_TAC(SPECL (p410c_SVZ @ [`x:real`; `e:real`]) NS_T46P410C_TR_PT) THEN
    ASM_REWRITE_TAC[GSYM p410c_F0] THEN STRIP_TAC THEN
    SUBGOAL_THEN `H0 <= &2 * x * exp B / C` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN REWRITE_TAC[ARITH] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [UNDISCH_TAC `&110 <= x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        UNDISCH_TAC `&0 < C` THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(&2 * x * exp B / C) pow 2 = &2 * x * (&2 * x * exp(&2 * B) / C pow 2)`
      SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ARITH `&2 * B = B + B`; REAL_EXP_ADD] THEN
        UNDISCH_TAC `&0 < C` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
              [UNDISCH_TAC `&110 <= x` THEN REAL_ARITH_TAC; ALL_TAC]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `H0 * abs r <= (&2 * x * exp B / C) * (B + &2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= &2 * (B + &2) * (&110 * exp Ts - x) * exp B / C` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ARITH `&0 <= &2`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 < B` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `x <= &110 * exp Ts` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      UNDISCH_TAC `&0 < C` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (&1 + &1 / &400) * H0` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`H0 * abs r <= (&2 * x * exp B / C) * (B + &2)`;
                           `&0 <= &2 * (B + &2) * (&110 * exp Ts - x) * exp B / C`;
                           `&0 <= (&1 + &1 / &400) * H0`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL (p410c_SVZ @ [`x:real`; `e:real`]) NS_T46P410C_FETA_FAR) THEN
  ASM_REWRITE_TAC[GSYM p410c_F0] THEN ANTS_TAC THENL
   [UNDISCH_TAC `~(x <= &110 * exp Ts)` THEN REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `H0 * abs r <= H0 * (&1 + &1 / &400)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `&0 <= &2 * (B + &2) * (&110 * exp Ts) * exp B / C` THEN REAL_ARITH_TAC);;

(* X1 sqrt(2 X1 (1 + 1.01 P^2)) <= XR^(3/2) (1 + P) / 10^4, X1 = XR / 1000.      *)
let NS_T46P410C_HMAX1 = prove
 (`!XR P. &0 <= XR /\ &0 <= P
     ==> (XR / &1000) * sqrt(&2 * (XR / &1000) * (&1 + &101 / &100 * P pow 2)) <=
         XR * sqrt XR * (&1 + P) / &10000`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 * (XR / &1000) * (&1 + &101 / &100 * P pow 2) =
                XR * (&2 / &1000 * (&1 + &101 / &100 * P pow 2))` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[SQRT_MUL] THEN
  SUBGOAL_THEN `sqrt(&2 / &1000 * (&1 + &101 / &100 * P pow 2)) <= (&1 + P) / &10` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LSQRT THEN CONJ_TAC THENL
     [UNDISCH_TAC `&0 <= P` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= P pow 2` MP_TAC THENL [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    UNDISCH_TAC `&0 <= P` THEN REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (XR / &1000) * sqrt XR` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[SQRT_POS_LE] THEN
    UNDISCH_TAC `&0 <= XR` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `((XR / &1000) * sqrt XR) * (&1 + P) / &10` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `a * b * c = (a * b) * c:real`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    REAL_ARITH_TAC]);;

(* The J discrepancy: |dJ|, |dJ'| <= (2 + Pstar) ep.                               *)
let NS_T46P410C_DB_J = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R e.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R /\ abs e <= &1 /\
     &2 * (B + &2) * (&110 * exp Ts) * exp(&2 * B) <= C pow 2 /\
     &9 * B <= ep * C /\ &2 * (B + &2) * (&110 * exp Ts) * exp B <= C
     ==> abs(p410c_dJ C Ts Pstar Fp U e) <= (&2 + Pstar) * ep /\
         abs(p410c_dJp C Ts Pstar Fp U e) <= (&2 + Pstar) * ep`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN p410c_PRE0_TAC THEN
  ABBREV_TAC `X1 = (&110 * (C * Pstar) pow 10) / &1000` THEN
  SUBGOAL_THEN `vector[X1; e]:real^2 IN Bx` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&110 < X1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`; `&110`; `X1:real`; `e:real`]
                NS_T46P410C_MOM_SPLIT) THEN
  ASM_REWRITE_TAC[p410c_F0; p410c_U0] THEN ANTS_TAC THENL
   [UNDISCH_TAC `&110 < X1` THEN REAL_ARITH_TAC; REWRITE_TAC[GSYM p410c_F0; GSYM p410c_U0]] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`; `e:real`; `real_interval[&110,X1]`]
                NS_T46P410C_CONT4) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[p410c_F0; p410c_U0; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`x <= X1`; `X1 <= R`; `&110 <= x`] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  ABBREV_TAC `F0 = p410c_F0 C Ts Pstar (Fp:real^2->real^1)` THEN
  ABBREV_TAC `U0 = p410c_U0 C Pstar (U:real^2->real^1)` THEN
  ABBREV_TAC `Hm = sqrt(&2 * X1 * (&1 + &101 / &100 * Pstar pow 2))` THEN
  ABBREV_TAC `dd = &2 * (B + &2) * (&110 * exp Ts) * exp B / C` THEN
  SUBGOAL_THEN `!x. &110 <= x /\ x <= X1
                    ==> abs(ns_pv U0 x e - &4 * e) <= ep /\ abs(ns_peta U0 x e - &4) <= ep /\
                        &0 <= ns_profH F0 x e /\ ns_profH F0 x e <= Hm /\
                        abs(&2 * x * ns_peta F0 x e) <= dd + (&1 + &1 / &400) * ns_profH F0 x e`
  (LABEL_TAC "pt") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                  `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                  `&0`; `(:real^1)`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`;
                  `\e:real. &0`; `\e:real. &0`; `Kb:real`; `Pi0:real->real`; `W:real^2->bool`;
                  `Bx:real^2->bool`; `R:real`; `x:real`; `e:real`] NS_T46P410C_U0_PT) THEN
    MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                  `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                  `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `R:real`;
                  `x:real`; `e:real`] NS_T46P410C_PB0) THEN
    ASM_REWRITE_TAC[GSYM p410c_U0] THEN
    SUBGOAL_THEN `x <= &110 * (C * Pstar) pow 10 /\ x <= R` (fun th -> REWRITE_TAC[th]) THENL
     [MAP_EVERY UNDISCH_TAC [`x <= X1`; `X1 <= R`; `&110 * &4000 <= &110 * (C * Pstar) pow 10`;
                             `(&110 * (C * Pstar) pow 10) / &1000 = X1`] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt(&2 * x * (&1 + &101 / &100 * Pstar pow 2))` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "Hm" THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [UNDISCH_TAC `x <= X1` THEN REAL_ARITH_TAC;
      MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* integrability on [110, X1] *)
  SUBGOAL_THEN
   `(\x. ns_profH F0 x e) real_integrable_on real_interval[&110,X1] /\
    (\x. ns_pv U0 x e * ns_profH F0 x e) real_integrable_on real_interval[&110,X1] /\
    (\x. &2 * x * ns_peta F0 x e) real_integrable_on real_interval[&110,X1] /\
    (\x. ns_peta U0 x e * ns_profH F0 x e + ns_pv U0 x e * &2 * x * ns_peta F0 x e)
      real_integrable_on real_interval[&110,X1] /\
    (\x. (ns_pv U0 x e - &4 * e) * ns_profH F0 x e) real_integrable_on real_interval[&110,X1] /\
    (\x. (ns_peta U0 x e - &4) * ns_profH F0 x e + (ns_pv U0 x e - &4 * e) * (&2 * x * ns_peta F0 x e))
      real_integrable_on real_interval[&110,X1]`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN REWRITE_TAC[ns_profH] THEN
    NS_T46P410C_REAL_CONT_TAC;
    ALL_TAC] THEN
  (* the two integrals of the discrepancy integrands *)
  SUBGOAL_THEN
   `real_integral (real_interval[&110,X1]) (\x. ns_pv U0 x e * ns_profH F0 x e) -
    &4 * e * real_integral (real_interval[&110,X1]) (\x. ns_profH F0 x e) =
    real_integral (real_interval[&110,X1]) (\x. (ns_pv U0 x e - &4 * e) * ns_profH F0 x e) /\
    real_integral (real_interval[&110,X1])
      (\x. ns_peta U0 x e * ns_profH F0 x e + ns_pv U0 x e * &2 * x * ns_peta F0 x e) -
    &4 * real_integral (real_interval[&110,X1]) (\x. ns_profH F0 x e) -
    &4 * e * real_integral (real_interval[&110,X1]) (\x. &2 * x * ns_peta F0 x e) =
    real_integral (real_interval[&110,X1])
      (\x. (ns_peta U0 x e - &4) * ns_profH F0 x e + (ns_pv U0 x e - &4 * e) * (&2 * x * ns_peta F0 x e))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `real_integral (real_interval[&110,X1])
                    (\x. ns_pv U0 x e * ns_profH F0 x e - (&4 * e) * ns_profH F0 x e)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_INTEGRAL_SUB; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_LMUL] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[] THEN REAL_ARITH_TAC];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `real_integral (real_interval[&110,X1])
                    (\x. ((ns_peta U0 x e * ns_profH F0 x e + ns_pv U0 x e * &2 * x * ns_peta F0 x e) -
                          &4 * ns_profH F0 x e) - (&4 * e) * (&2 * x * ns_peta F0 x e))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_INTEGRAL_SUB; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_LMUL;
                     REAL_INTEGRABLE_SUB] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  (* their bounds *)
  SUBGOAL_THEN `&110 <= X1` ASSUME_TAC THENL
   [UNDISCH_TAC `&110 < X1` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(real_integral (real_interval[&110,X1]) (\x. (ns_pv U0 x e - &4 * e) * ns_profH F0 x e)) <=
    (ep * Hm) * (X1 - &110)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410C_INT_ABS_BOUND THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN USE_THEN "pt" (MP_TAC o SPEC `x:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `abs(ns_profH F0 x e) = ns_profH F0 x e` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_ABS_REFL]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(real_integral (real_interval[&110,X1])
      (\x. (ns_peta U0 x e - &4) * ns_profH F0 x e + (ns_pv U0 x e - &4 * e) * (&2 * x * ns_peta F0 x e))) <=
    (ep * Hm + ep * (dd + (&1 + &1 / &400) * Hm)) * (X1 - &110)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410C_INT_ABS_BOUND THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN USE_THEN "pt" (MP_TAC o SPEC `x:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `abs(ns_profH F0 x e) = ns_profH F0 x e` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_ABS_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `abs a <= x /\ abs b <= y ==> abs(a + b) <= x + y`) THEN
    CONJ_TAC THEN ONCE_REWRITE_TAC[REAL_ABS_MUL] THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `dd + (&1 + &1 / &400) * ns_profH F0 x e` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> d + a <= d + b`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the exit data at 110 *)
  SUBGOAL_THEN `abs(ns_momJ Fp U (&110) e) + &4 * abs(ns_momI Fp (&110) e) <= ep /\
                abs(ns_bp_deta (ns_momJ Fp U) (&110) e) + &4 * abs(ns_momI Fp (&110) e) +
                &4 * abs(ns_bp_deta (ns_momI Fp) (&110) e) <= ep` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_LMUL_EQ (ASSUME `&0 < C`))] THEN
    MAP_EVERY UNDISCH_TAC
     [`C * abs(ns_momJ Fp U (&110) e) <= B`; `C * abs(ns_momI Fp (&110) e) <= B`;
      `C * abs(ns_bp_deta (ns_momJ Fp U) (&110) e) <= B`;
      `C * abs(ns_bp_deta (ns_momI Fp) (&110) e) <= B`; `&9 * B <= ep * C`; `&0 < B`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* scales *)
  ABBREV_TAC `D = (&110 * (C * Pstar) pow 10) * sqrt(&110 * (C * Pstar) pow 10)` THEN
  SUBGOAL_THEN `&1 <= D /\ X1 <= D / &1000 /\ X1 * Hm <= D * (&1 + Pstar) / &10000 /\ dd <= &1 /\
                &0 <= dd /\ &0 <= Hm`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= sqrt(&110 * (C * Pstar) pow 10)` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "D" THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `&1 = &1 * &1`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `D / &1000 = X1 * sqrt(&110 * (C * Pstar) pow 10)` SUBST1_TAC THENL
       [MAP_EVERY EXPAND_TAC ["D"; "X1"] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&110 < X1` THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["D"; "Hm"; "X1"] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&110 * (C * Pstar) pow 10) * sqrt(&110 * (C * Pstar) pow 10) * (&1 + Pstar) / &10000` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410C_HMAX1 THEN CONJ_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        REAL_ARITH_TAC];
      EXPAND_TAC "dd" THEN
      REWRITE_TAC[REAL_ARITH `&2 * b * t * x / c = (&2 * b * t * x) / c`] THEN
      SIMP_TAC[REAL_LE_LDIV_EQ; ASSUME `&0 < C`; REAL_MUL_LID] THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "dd" THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      TRY(MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC) THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MAP_EVERY UNDISCH_TAC [`&0 < B`; `&0 < C`] THEN REAL_ARITH_TAC;
      EXPAND_TAC "Hm" THEN MATCH_MP_TAC SQRT_POS_LE THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN UNDISCH_TAC `&110 < X1` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N. abs N <= (&2 + Pstar) * ep * D ==> abs(--N * inv D) <= (&2 + Pstar) * ep`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_INV] THEN
    SUBGOAL_THEN `abs D = D /\ &0 < D` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `&1 <= D` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN
    UNDISCH_TAC `abs N <= (&2 + Pstar) * ep * D` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(e * ns_momI Fp (&110) e) <= abs(ns_momI Fp (&110) e) /\
    abs(e * ns_bp_deta (ns_momI Fp) (&110) e) <= abs(ns_bp_deta (ns_momI Fp) (&110) e) /\
    ep * (Hm * (X1 - &110)) <= ep * (D * (&1 + Pstar) / &10000) /\
    ep * (dd * (X1 - &110)) <= ep * (D / &1000) /\
    ep <= ep * D /\ &0 <= Pstar * ep * D`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      REWRITE_TAC[REAL_ABS_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 < ep` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `X1 * Hm` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 <= Hm` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 < ep` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * X1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `&110 < X1` THEN REAL_ARITH_TAC;
        ASM_REWRITE_TAC[REAL_MUL_LID]];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < ep` THEN REAL_ARITH_TAC;
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      MAP_EVERY UNDISCH_TAC [`&0 < Pstar`; `&0 < ep`; `&1 <= D`] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[p410c_dJ; p410c_dJp] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`real_integral (real_interval[&110,X1]) (\x. ns_pv U0 x e * ns_profH F0 x e) -
       &4 * e * real_integral (real_interval[&110,X1]) (\x. ns_profH F0 x e) =
       real_integral (real_interval[&110,X1]) (\x. (ns_pv U0 x e - &4 * e) * ns_profH F0 x e)`;
      `abs(real_integral (real_interval[&110,X1]) (\x. (ns_pv U0 x e - &4 * e) * ns_profH F0 x e)) <=
       (ep * Hm) * (X1 - &110)`;
      `abs(ns_momJ Fp U (&110) e) + &4 * abs(ns_momI Fp (&110) e) <= ep`;
      `abs(e * ns_momI Fp (&110) e) <= abs(ns_momI Fp (&110) e)`;
      `ep * (Hm * (X1 - &110)) <= ep * (D * (&1 + Pstar) / &10000)`;
      `ep <= ep * D`; `&0 <= Pstar * ep * D`] THEN
    REAL_ARITH_TAC;
    MAP_EVERY UNDISCH_TAC
     [`real_integral (real_interval[&110,X1])
         (\x. ns_peta U0 x e * ns_profH F0 x e + ns_pv U0 x e * &2 * x * ns_peta F0 x e) -
       &4 * real_integral (real_interval[&110,X1]) (\x. ns_profH F0 x e) -
       &4 * e * real_integral (real_interval[&110,X1]) (\x. &2 * x * ns_peta F0 x e) =
       real_integral (real_interval[&110,X1])
         (\x. (ns_peta U0 x e - &4) * ns_profH F0 x e +
              (ns_pv U0 x e - &4 * e) * (&2 * x * ns_peta F0 x e))`;
      `abs(real_integral (real_interval[&110,X1])
         (\x. (ns_peta U0 x e - &4) * ns_profH F0 x e +
              (ns_pv U0 x e - &4 * e) * (&2 * x * ns_peta F0 x e))) <=
       (ep * Hm + ep * (dd + (&1 + &1 / &400) * Hm)) * (X1 - &110)`;
      `abs(ns_bp_deta (ns_momJ Fp U) (&110) e) + &4 * abs(ns_momI Fp (&110) e) +
       &4 * abs(ns_bp_deta (ns_momI Fp) (&110) e) <= ep`;
      `abs(e * ns_bp_deta (ns_momI Fp) (&110) e) <= abs(ns_bp_deta (ns_momI Fp) (&110) e)`;
      `ep * (Hm * (X1 - &110)) <= ep * (D * (&1 + Pstar) / &10000)`;
      `ep * (dd * (X1 - &110)) <= ep * (D / &1000)`;
      `ep <= ep * D`; `&0 <= Pstar * ep * D`] THEN
    REAL_ARITH_TAC]);;

(* x^(-p) <= 1 for x >= 1, p >= 0.                                                *)
let NS_T46P410C_RPOW_NEG_LE1 = prove
 (`!x p. &1 <= x /\ &0 <= p ==> x rpow (--p) <= &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
  MP_TAC(SPECL [`&1`; `x:real`; `p:real`] RPOW_LE2) THEN ASM_REWRITE_TAC[RPOW_ONE] THEN
  REAL_ARITH_TAC);;

(* The base pair on the transition [110, Xt]: H0 <= 2x e^B / C,                  *)
(* |2x F0_eta| <= (B + 2) 2x e^B / C and F0^2 <= e^(2B) / C^2.                      *)
let NS_T46P410C_TR_H0 = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R x e.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     &110 <= x /\ x <= &110 * exp Ts /\ abs e <= &1
     ==> &0 <= ns_profH (p410c_F0 C Ts Pstar Fp) x e /\
         ns_profH (p410c_F0 C Ts Pstar Fp) x e <= &2 * x * exp B / C /\
         abs(&2 * x * ns_peta (p410c_F0 C Ts Pstar Fp) x e) <= (B + &2) * (&2 * x * exp B / C) /\
         ns_pv (p410c_F0 C Ts Pstar Fp) x e pow 2 <= exp(&2 * B) / C pow 2 /\
         abs(&2 * ns_pv (p410c_F0 C Ts Pstar Fp) x e * ns_peta (p410c_F0 C Ts Pstar Fp) x e) <=
           (B + &2) * (&2 * exp(&2 * B) / C pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                (&0) (:real^1) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0) (\e. &0)
                (\e. &0) (\e. &0) (\e. &0) Kb (Pi0:real->real) W Bx R` ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup0 h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                   Kb (Pi0:real->real) W Bx R` THEN REWRITE_TAC[p410c_setup0];
    ALL_TAC] THEN
  MP_TAC(SPECL p410c_SVZ NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (p410c_SVZ @ [`x:real`; `e:real`]) NS_T46P410C_TR_PT) THEN
  ASM_REWRITE_TAC[GSYM p410c_F0] THEN STRIP_TAC THEN
  MP_TAC(SPECL (p410c_SVZ @ [`x:real`; `e:real`]) NS_T46P410C_GLOBAL_PT) THEN
  ASM_REWRITE_TAC[GSYM p410c_F0; GSYM p410c_U0] THEN STRIP_TAC THEN
  ABBREV_TAC `F0 = p410c_F0 C Ts Pstar (Fp:real^2->real^1)` THEN
  ABBREV_TAC `f = ns_pv (F0:real^2->real^1) x e` THEN
  ABBREV_TAC `r = ns_peta (F0:real^2->real^1) x e / f` THEN
  SUBGOAL_THEN `ns_peta (F0:real^2->real^1) x e = f * r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN UNDISCH_TAC `&0 < f` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `ns_profE (F0:real^2->real^1) x e pow 2 = &2 * x * f pow 2 /\
                ns_profH (F0:real^2->real^1) x e = &2 * x * f` (fun th -> REWRITE_TAC[th] THEN
                ASSUME_TAC th) THENL
   [REWRITE_TAC[ns_profE; ns_profH; REAL_POW_MUL] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `sqrt(&2 * x) pow 2 = &2 * x` SUBST1_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN UNDISCH_TAC `&110 <= x` THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `ns_profE (F0:real^2->real^1) x e`)) (concl th) && is_imp (concl th) = false && can (find_term ((=) `&2 * x * exp(&2 * B) / C pow 2`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < C pow 2 /\ &0 < &2 * x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
                    UNDISCH_TAC `&110 <= x` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `f pow 2 <= exp(&2 * B) / C pow 2` ASSUME_TAC THENL
   [UNDISCH_TAC `&2 * x * f pow 2 <= &2 * x * exp(&2 * B) / C pow 2` THEN
    REWRITE_TAC[REAL_ARITH `&2 * x * a = (&2 * x) * a`] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `f <= exp B / C` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN REWRITE_TAC[ARITH] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      UNDISCH_TAC `&0 < C` THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_DIV; GSYM REAL_EXP_N] THEN
      REWRITE_TAC[REAL_ARITH `&2 * B = &2 * B`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [UNDISCH_TAC `&110 <= x` THEN REAL_ARITH_TAC; UNDISCH_TAC `&0 < f` THEN REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ARITH `&2 * x * f <= &2 * x * b / c <=> (&2 * x) * f <= (&2 * x) * (b / c)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `abs x = x /\ abs f = f` (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < y ==> abs y = y`) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&110 <= x` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * x * f * abs r <= &2 * x * (exp B / C) * (B + &2)` MP_TAC THENL
     [REWRITE_TAC[REAL_ARITH `&2 * x * a * b = (&2 * x) * (a * b)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ABS_POS];
      REAL_ARITH_TAC];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `abs f = f` SUBST1_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 < y ==> abs y = y`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&2 * f * f * abs r <= &2 * (exp(&2 * B) / C pow 2) * (B + &2)` MP_TAC THENL
     [REWRITE_TAC[REAL_ARITH `&2 * f * f * r = &2 * (f pow 2 * r)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ARITH `&0 <= &2`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2; REAL_ABS_POS];
      REAL_ARITH_TAC]]);;

(* The reference constants are small: cI(Xt) <= Pstar Xt^(8/5), cC(Xt) <=         *)
(* (5/2) Pstar^2 Xt^(1/5) XR^(-1/5), cS(Xt) <= Pstar^2 Xt^(6/5).                     *)
let NS_T46P410C_CREF_BOUNDS = prove
 (`!C Ts Pstar. &0 < Pstar /\ &1 <= &110 * (C * Pstar) pow 10
     ==> &0 <= p410c_cI C Ts Pstar /\ p410c_cI C Ts Pstar <= Pstar * (&110 * exp Ts) rpow (&8 / &5) /\
         &0 <= p410c_cS C Ts Pstar /\ p410c_cS C Ts Pstar <= Pstar pow 2 * (&110 * exp Ts) rpow (&6 / &5) /\
         &0 <= p410c_cC C Ts Pstar /\
         p410c_cC C Ts Pstar <= &5 / &2 * Pstar pow 2 * (&110 * exp Ts) rpow (&1 / &5) *
                                (&110 * (C * Pstar) pow 10) rpow (--(&1 / &5))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p410c_cI; p410c_cS; p410c_cC] THEN
  ABBREV_TAC `XR = &110 * (C * Pstar) pow 10` THEN ABBREV_TAC `Tx = &110 * exp Ts` THEN
  SUBGOAL_THEN `&0 < Tx` ASSUME_TAC THENL
   [EXPAND_TAC "Tx" THEN MP_TAC(SPEC `Ts:real` REAL_EXP_POS_LT) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `XR rpow (--(&1 / &10)) <= &1 /\ XR rpow (--(&1 / &5)) <= &1 /\
                &0 <= XR rpow (--(&1 / &10)) /\ &0 <= XR rpow (--(&1 / &5)) /\
                &0 <= Tx rpow (&8 / &5) /\ &0 <= Tx rpow (&6 / &5) /\ &0 <= Tx rpow (&1 / &5) /\
                sqrt(&2) <= &3 / &2 /\ &0 <= sqrt(&2)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC NS_T46P410C_RPOW_NEG_LE1 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC) THEN
    TRY(MATCH_MP_TAC RPOW_POS_LE THEN UNDISCH_TAC `&0 < Tx` THEN UNDISCH_TAC `&1 <= XR` THEN
        REAL_ARITH_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_LSQRT THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN NO_TAC) THEN
    MATCH_MP_TAC SQRT_POS_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Pstar pow 2` ASSUME_TAC THENL [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT((MATCH_MP_TAC REAL_LE_MUL ORELSE MATCH_MP_TAC REAL_LE_DIV) THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `sqrt(&2) * Pstar * XR rpow (--(&1 / &10)) * Tx rpow (&8 / &5) / (&8 / &5) =
                  (sqrt(&2) * &5 / &8) * XR rpow (--(&1 / &10)) * (Pstar * Tx rpow (&8 / &5))`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `x = &1 * &1 * x`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      UNDISCH_TAC `sqrt(&2) <= &3 / &2` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    REPEAT((MATCH_MP_TAC REAL_LE_MUL ORELSE MATCH_MP_TAC REAL_LE_DIV) THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `(Pstar pow 2 * XR rpow (--(&1 / &5))) * Tx rpow (&6 / &5) / (&6 / &5) / &2 =
                  (&5 / &12 * XR rpow (--(&1 / &5))) * (Pstar pow 2 * Tx rpow (&6 / &5))`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `x = &1 * x`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [UNDISCH_TAC `XR rpow (--(&1 / &5)) <= &1` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
    REPEAT((MATCH_MP_TAC REAL_LE_MUL ORELSE MATCH_MP_TAC REAL_LE_DIV) THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* The I discrepancy: |dI|, |dI'| <= ep.                                          *)
let NS_T46P410C_DB_I = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R e.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R /\ abs e <= &1 /\
     &4 * (B + (B + &2) * (&2 * (&110 * exp Ts)) * (&110 * exp Ts) * exp B +
           Pstar * (&110 * exp Ts) rpow (&8 / &5)) <= ep * (&110 * (C * Pstar) pow 10)
     ==> abs(p410c_dI C Ts Pstar Fp e) <= ep /\ abs(p410c_dIp C Ts Pstar Fp e) <= ep`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN p410c_PRE0_TAC THEN
  MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`] NS_T46P410C_CREF_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Xt = &110 * exp Ts` THEN
  SUBGOAL_THEN `vector[Xt; e]:real^2 IN Bx` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`; `&110`; `Xt:real`; `e:real`]
                NS_T46P410C_MOM_SPLIT) THEN
  ASM_REWRITE_TAC[p410c_F0; p410c_U0] THEN ANTS_TAC THENL
   [UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC; REWRITE_TAC[GSYM p410c_F0; GSYM p410c_U0]] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`; `e:real`; `real_interval[&110,Xt]`]
                NS_T46P410C_CONT4) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[p410c_F0; p410c_U0; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`x <= Xt`; `Xt <= R`; `&110 <= x`] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `exp B / C <= exp B` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &110 <= x /\ x <= Xt
                    ==> abs(ns_profH (p410c_F0 C Ts Pstar Fp) x e) <= &2 * Xt * exp B /\
                        abs(&2 * x * ns_peta (p410c_F0 C Ts Pstar Fp) x e) <=
                        (B + &2) * (&2 * Xt * exp B)` (LABEL_TAC "tr") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                  `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                  `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `R:real`;
                  `x:real`; `e:real`] NS_T46P410C_TR_H0) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&2 * x * exp B / C <= &2 * Xt * exp B` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ARITH `&2 * x * y = (&2 * x) * y`] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN TRY(UNDISCH_TAC `&110 <= x` THEN UNDISCH_TAC `x <= Xt` THEN
                              REAL_ARITH_TAC) THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      UNDISCH_TAC `&0 < C` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 <= y ==> abs y = y`] THEN
      MAP_EVERY UNDISCH_TAC [`ns_profH (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) x e <= &2 * x * exp B / C`;
                             `&2 * x * exp B / C <= &2 * Xt * exp B`] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(B + &2) * (&2 * x * exp B / C)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < B` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(real_integral (real_interval[&110,Xt]) (\x. ns_profH (p410c_F0 C Ts Pstar Fp) x e)) <=
    (&2 * Xt * exp B) * (Xt - &110) /\
    abs(real_integral (real_interval[&110,Xt]) (\x. &2 * x * ns_peta (p410c_F0 C Ts Pstar Fp) x e)) <=
    ((B + &2) * (&2 * Xt * exp B)) * (Xt - &110)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&110 <= Xt` ASSUME_TAC THENL
     [UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_T46P410C_INT_ABS_BOUND THEN ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN REWRITE_TAC[ns_profH] THEN
       NS_T46P410C_REAL_CONT_TAC;
       REPEAT STRIP_TAC THEN USE_THEN "tr" (MP_TAC o SPEC `x:real`) THEN ASM_SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_momI Fp (&110) e) <= B /\ abs(ns_bp_deta (ns_momI Fp) (&110) e) <= B`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `C * abs(ns_momI Fp (&110) e)`; EXISTS_TAC `C * abs(ns_bp_deta (ns_momI Fp) (&110) e)`] THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv(&1 + e pow 2) /\ inv(&1 + e pow 2) <= &1 /\
                abs(--(&2 * e) * inv(&1 + e pow 2) pow 2) <= &2` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= &1 + e pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= inv(&1 + e pow 2) /\ inv(&1 + e pow 2) <= &1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV THEN UNDISCH_TAC `&1 <= &1 + e pow 2` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_NUM; REAL_ABS_POW] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * &1) * &1` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `e:real` REAL_ABS_POS) THEN REAL_ARITH_TAC;
      UNDISCH_TAC `abs e <= &1` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_1_LE THEN REWRITE_TAC[REAL_ABS_POS] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`]];
    ALL_TAC] THEN
  ABBREV_TAC `D = (&110 * (C * Pstar) pow 10) * sqrt(&110 * (C * Pstar) pow 10)` THEN
  SUBGOAL_THEN `&110 * (C * Pstar) pow 10 <= D` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N. abs N <= ep * D ==> abs(--N * inv D) <= ep` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_INV] THEN
    SUBGOAL_THEN `abs D = D /\ &0 < D` STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&110 * (C * Pstar) pow 10 <= D`; `&1 <= &110 * (C * Pstar) pow 10`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN
    UNDISCH_TAC `abs N <= ep * D` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(p410c_cI C Ts Pstar * inv(&1 + e pow 2)) <= Pstar * Xt rpow (&8 / &5) /\
                abs(p410c_cI C Ts Pstar * (--(&2 * e) * inv(&1 + e pow 2) pow 2)) <=
                &2 * Pstar * Xt rpow (&8 / &5) /\
                ep * (&110 * (C * Pstar) pow 10) <= ep * D` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_ABS_POS; REAL_ARITH `&0 <= x ==> abs x = x`];
      ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `&2 * p * t = (p * t) * &2`] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_ABS_POS; REAL_ARITH `&0 <= x ==> abs x = x`];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < ep` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Xt * Xt * exp B /\ &0 <= B * Xt * Xt * exp B /\ &0 <= Xt * exp B /\
                &0 <= B * Xt * exp B /\ &0 <= Pstar * Xt rpow (&8 / &5) /\ &0 <= exp B`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN TRY(MATCH_MP_TAC RPOW_POS_LE) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < B`; `&110 < Xt`; `&0 < Pstar`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p410c_dI; p410c_dIp] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`abs(ns_momI Fp (&110) e) <= B`;
      `abs(real_integral (real_interval[&110,Xt]) (\x. ns_profH (p410c_F0 C Ts Pstar Fp) x e)) <=
       (&2 * Xt * exp B) * (Xt - &110)`;
      `abs(p410c_cI C Ts Pstar * inv(&1 + e pow 2)) <= Pstar * Xt rpow (&8 / &5)`;
      `&4 * (B + (B + &2) * (&2 * Xt) * Xt * exp B + Pstar * Xt rpow (&8 / &5)) <=
       ep * (&110 * (C * Pstar) pow 10)`;
      `ep * (&110 * (C * Pstar) pow 10) <= ep * D`; `&0 < B`; `&110 < Xt`;
      `&0 <= Xt * Xt * exp B`; `&0 <= B * Xt * Xt * exp B`; `&0 <= Xt * exp B`;
      `&0 <= Pstar * Xt rpow (&8 / &5)`] THEN
    REAL_ARITH_TAC;
    MAP_EVERY UNDISCH_TAC
     [`abs(ns_bp_deta (ns_momI Fp) (&110) e) <= B`;
      `abs(real_integral (real_interval[&110,Xt]) (\x. &2 * x * ns_peta (p410c_F0 C Ts Pstar Fp) x e)) <=
       ((B + &2) * (&2 * Xt * exp B)) * (Xt - &110)`;
      `abs(p410c_cI C Ts Pstar * (--(&2 * e) * inv(&1 + e pow 2) pow 2)) <=
       &2 * Pstar * Xt rpow (&8 / &5)`;
      `&4 * (B + (B + &2) * (&2 * Xt) * Xt * exp B + Pstar * Xt rpow (&8 / &5)) <=
       ep * (&110 * (C * Pstar) pow 10)`;
      `ep * (&110 * (C * Pstar) pow 10) <= ep * D`; `&0 < B`; `&110 < Xt`;
      `&0 <= Xt * Xt * exp B`; `&0 <= B * Xt * Xt * exp B`; `&0 <= Xt * exp B`;
      `&0 <= B * Xt * exp B`; `&0 <= Pstar * Xt rpow (&8 / &5)`] THEN
    REAL_ARITH_TAC]);;

(* The Cp discrepancy: |dC|, |dC'| <= ep.                                          *)
let NS_T46P410C_DB_C = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R e.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R /\ abs e <= &1 /\
     &4 * (B + (B + &2) * &2 * (&110 * exp Ts) * exp(&2 * B)) <= ep * C pow 2 /\
     &20 * Pstar pow 2 * (&110 * exp Ts) rpow (&1 / &5) *
     (&110 * (C * Pstar) pow 10) rpow (--(&1 / &5)) <= ep
     ==> abs(p410c_dC C Ts Pstar Fp e) <= ep /\ abs(p410c_dCp C Ts Pstar Fp e) <= ep`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN p410c_PRE0_TAC THEN
  MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`] NS_T46P410C_CREF_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Xt = &110 * exp Ts` THEN
  SUBGOAL_THEN `vector[Xt; e]:real^2 IN Bx` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`; `&110`; `Xt:real`; `e:real`]
                NS_T46P410C_MOM_SPLIT) THEN
  ASM_REWRITE_TAC[p410c_F0; p410c_U0] THEN ANTS_TAC THENL
   [UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC; REWRITE_TAC[GSYM p410c_F0; GSYM p410c_U0]] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `p410c_F0 C Ts Pstar (Fp:real^2->real^1)`;
                 `p410c_U0 C Pstar (U:real^2->real^1)`; `e:real`; `real_interval[&110,Xt]`]
                NS_T46P410C_CONT4) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[p410c_F0; p410c_U0; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`x <= Xt`; `Xt <= R`; `&110 <= x`] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < C pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(real_integral (real_interval[&110,Xt]) (\x. ns_pv (p410c_F0 C Ts Pstar Fp) x e pow 2)) <=
    (exp(&2 * B) / C pow 2) * (Xt - &110) /\
    abs(real_integral (real_interval[&110,Xt])
          (\x. &2 * ns_pv (p410c_F0 C Ts Pstar Fp) x e * ns_peta (p410c_F0 C Ts Pstar Fp) x e)) <=
    ((B + &2) * (&2 * exp(&2 * B) / C pow 2)) * (Xt - &110)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&110 <= Xt` ASSUME_TAC THENL
     [UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_T46P410C_INT_ABS_BOUND THEN ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_T46P410C_REAL_CONT_TAC;
       X_GEN_TAC `x:real` THEN STRIP_TAC THEN
       MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`;
                     `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`;
                     `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `R:real`;
                     `x:real`; `e:real`] NS_T46P410C_TR_H0) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
       ASM_REWRITE_TAC[REAL_ABS_POW; REAL_POW2_ABS]]);
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv(&1 + e pow 2) pow 2 /\ inv(&1 + e pow 2) pow 2 <= &1 /\
                abs(--(&4 * e) * inv(&1 + e pow 2) pow 3) <= &4` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= &1 + e pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= inv(&1 + e pow 2) /\ inv(&1 + e pow 2) <= &1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV THEN UNDISCH_TAC `&1 <= &1 + e pow 2` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_NUM; REAL_ABS_POW] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&4 * &1) * &1` THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [MP_TAC(SPEC `e:real` REAL_ABS_POS) THEN REAL_ARITH_TAC;
        UNDISCH_TAC `abs e <= &1` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_ABS_POS];
        MATCH_MP_TAC REAL_POW_1_LE THEN REWRITE_TAC[REAL_ABS_POS] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_momCp Fp (&110) e) + abs(real_integral (real_interval[&110,Xt])
                  (\x. ns_pv (p410c_F0 C Ts Pstar Fp) x e pow 2)) <= ep / &4 /\
                abs(ns_bp_deta (ns_momCp Fp) (&110) e) +
                abs(real_integral (real_interval[&110,Xt])
                  (\x. &2 * ns_pv (p410c_F0 C Ts Pstar Fp) x e * ns_peta (p410c_F0 C Ts Pstar Fp) x e))
                <= ep / &4` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_LMUL_EQ (ASSUME `&0 < C pow 2`))] THENL
     [SUBGOAL_THEN `C pow 2 * ((exp(&2 * B) / C pow 2) * (Xt - &110)) = exp(&2 * B) * (Xt - &110)`
      ASSUME_TAC THENL [UNDISCH_TAC `&0 < C pow 2` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      SUBGOAL_THEN `C pow 2 * abs(real_integral (real_interval[&110,Xt])
                      (\x. ns_pv (p410c_F0 C Ts Pstar Fp) x e pow 2)) <= exp(&2 * B) * (Xt - &110)`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ALL_TAC] THEN
      SUBGOAL_THEN `exp(&2 * B) * (Xt - &110) <= (B + &2) * &2 * Xt * exp(&2 * B)` ASSUME_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= e * ((&2 * B + &3) * x + &110)
                                 ==> e * (x - &110) <= (B + &2) * &2 * x * e`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        SUBGOAL_THEN `&0 <= B * Xt` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN MAP_EVERY UNDISCH_TAC [`&0 < B`; `&110 < Xt`] THEN
          REAL_ARITH_TAC;
          MAP_EVERY UNDISCH_TAC [`&0 < B`; `&110 < Xt`] THEN REAL_ARITH_TAC];
        ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [`C pow 2 * abs(ns_momCp Fp (&110) e) <= B`;
        `C pow 2 * abs(real_integral (real_interval[&110,Xt])
           (\x. ns_pv (p410c_F0 C Ts Pstar Fp) x e pow 2)) <= exp(&2 * B) * (Xt - &110)`;
        `exp(&2 * B) * (Xt - &110) <= (B + &2) * &2 * Xt * exp(&2 * B)`;
        `&4 * (B + (B + &2) * &2 * Xt * exp(&2 * B)) <= ep * C pow 2`] THEN
      REAL_ARITH_TAC;
      SUBGOAL_THEN `C pow 2 * (((B + &2) * (&2 * exp(&2 * B) / C pow 2)) * (Xt - &110)) =
                    (B + &2) * &2 * exp(&2 * B) * (Xt - &110)`
      ASSUME_TAC THENL [UNDISCH_TAC `&0 < C pow 2` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      SUBGOAL_THEN `C pow 2 * abs(real_integral (real_interval[&110,Xt])
                      (\x. &2 * ns_pv (p410c_F0 C Ts Pstar Fp) x e * ns_peta (p410c_F0 C Ts Pstar Fp) x e))
                    <= (B + &2) * &2 * exp(&2 * B) * (Xt - &110)` ASSUME_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= (B + &2) * &2 * exp(&2 * B) * &110` ASSUME_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        UNDISCH_TAC `&0 < B` THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [`C pow 2 * abs(ns_bp_deta (ns_momCp Fp) (&110) e) <= B`;
        `C pow 2 * abs(real_integral (real_interval[&110,Xt])
           (\x. &2 * ns_pv (p410c_F0 C Ts Pstar Fp) x e * ns_peta (p410c_F0 C Ts Pstar Fp) x e))
         <= (B + &2) * &2 * exp(&2 * B) * (Xt - &110)`;
        `&0 <= (B + &2) * &2 * exp(&2 * B) * &110`;
        `&4 * (B + (B + &2) * &2 * Xt * exp(&2 * B)) <= ep * C pow 2`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(p410c_cC C Ts Pstar * inv(&1 + e pow 2) pow 2) <= ep / &8 /\
                abs(p410c_cC C Ts Pstar * (--(&4 * e) * inv(&1 + e pow 2) pow 3)) <= ep / &2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ONCE_REWRITE_TAC[REAL_ABS_MUL] THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `p410c_cC C Ts Pstar * &1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_SIMP_TAC[REAL_ABS_POS; REAL_ARITH `&0 <= x ==> abs x = x`; REAL_LE_REFL];
        UNDISCH_TAC `p410c_cC C Ts Pstar <= &5 / &2 * Pstar pow 2 * Xt rpow (&1 / &5) *
                     (&110 * (C * Pstar) pow 10) rpow --(&1 / &5)` THEN
        UNDISCH_TAC `&20 * Pstar pow 2 * Xt rpow (&1 / &5) *
                     (&110 * (C * Pstar) pow 10) rpow --(&1 / &5) <= ep` THEN
        REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `p410c_cC C Ts Pstar * &4` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_SIMP_TAC[REAL_ABS_POS; REAL_ARITH `&0 <= x ==> abs x = x`; REAL_LE_REFL];
        UNDISCH_TAC `p410c_cC C Ts Pstar <= &5 / &2 * Pstar pow 2 * Xt rpow (&1 / &5) *
                     (&110 * (C * Pstar) pow 10) rpow --(&1 / &5)` THEN
        UNDISCH_TAC `&20 * Pstar pow 2 * Xt rpow (&1 / &5) *
                     (&110 * (C * Pstar) pow 10) rpow --(&1 / &5) <= ep` THEN
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[p410c_dC; p410c_dCp] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`abs(ns_momCp Fp (&110) e) + abs(real_integral (real_interval[&110,Xt])
         (\x. ns_pv (p410c_F0 C Ts Pstar Fp) x e pow 2)) <= ep / &4`;
      `abs(p410c_cC C Ts Pstar * inv(&1 + e pow 2) pow 2) <= ep / &8`] THEN
    REAL_ARITH_TAC;
    MAP_EVERY UNDISCH_TAC
     [`abs(ns_bp_deta (ns_momCp Fp) (&110) e) +
       abs(real_integral (real_interval[&110,Xt])
         (\x. &2 * ns_pv (p410c_F0 C Ts Pstar Fp) x e * ns_peta (p410c_F0 C Ts Pstar Fp) x e))
       <= ep / &4`;
      `abs(p410c_cC C Ts Pstar * (--(&4 * e) * inv(&1 + e pow 2) pow 3)) <= ep / &2`] THEN
    REAL_ARITH_TAC]);;

(* kappa = int_Xt^Xh (1 - rho)^2 lies in [0, XR].                                  *)
let NS_T46P410C_KAP_BOUNDS = prove
 (`!C Ts Pstar. &0 < Ts /\ &110 * exp Ts <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
                (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= &110 * (C * Pstar) pow 10
     ==> &0 <= p410c_kap C Ts Pstar /\ p410c_kap C Ts Pstar <= &110 * (C * Pstar) pow 10`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p410c_kap] THEN
  ABBREV_TAC `XR = &110 * (C * Pstar) pow 10` THEN
  ABBREV_TAC `Xh = XR * exp(--(&5))` THEN ABBREV_TAC `Xt = &110 * exp Ts` THEN
  SUBGOAL_THEN `(\x. (&1 - p410c_rho XR x) pow 2) real_integrable_on real_interval[Xt,Xh]`
  ASSUME_TAC THENL
   [REWRITE_TAC[p410c_rho] THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    SUBGOAL_THEN `(\x. smooth_step(&2000 * x / XR - &1)) = smooth_step o (\x. &2000 * x / XR - &1)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC[NS_T46P410C_SS_RCONT] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    MATCH_MP_TAC(REAL_ARITH `abs i <= &1 * (Xh - Xt) /\ Xh - Xt <= XR ==> i <= XR`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410C_INT_ABS_BOUND THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`XR:real`; `x:real`] NS_T46P410C_RHO_BOUNDS) THEN
      REWRITE_TAC[REAL_ABS_POW] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_POW_1_LE THEN
      REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `Ts:real` REAL_EXP_POS_LT) THEN EXPAND_TAC "Xt" THEN
      UNDISCH_TAC `Xh <= XR` THEN REAL_ARITH_TAC]]);;

(* The S discrepancy: |dS|, |dS'| <= (2 + Pstar) ep.                              *)
let NS_T46P410C_DB_S = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R e.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R /\ abs e <= &1 /\
     &2 * (B + &2) * (&110 * exp Ts) * exp(&2 * B) <= C pow 2 /\
     &20 * (B + (&200 + Pstar pow 2) * (&110 * exp Ts) +
            Pstar pow 2 * (&110 * exp Ts) rpow (&6 / &5)) <= ep * (&110 * (C * Pstar) pow 10)
     ==> abs(p410c_dS C Ts Pstar Fp U e) <= (&2 + Pstar) * ep /\
         abs(p410c_dSp C Ts Pstar Fp U e) <= (&2 + Pstar) * ep`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN p410c_PRE0_TAC THEN
  MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`] NS_T46P410C_CREF_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`] NS_T46P410C_KAP_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`&110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &1000`;
                           `(&110 * (C * Pstar) pow 10) / &1000 <= (&110 * (C * Pstar) pow 10) * exp(--(&5))`] THEN
    REAL_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(SPECL (p410c_SVZ @ [`&110 * exp Ts`; `e:real`]) NS_T46P410C_MOMB) THEN
  ASM_REWRITE_TAC[GSYM p410c_F0; GSYM p410c_U0] THEN ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&110 < &110 * exp Ts`; `&110 * exp Ts <= R`;
                           `&110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &1000`;
                           `&110 * &4000 <= &110 * (C * Pstar) pow 10`] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  ABBREV_TAC `Xt = &110 * exp Ts` THEN
  ABBREV_TAC `XR = &110 * (C * Pstar) pow 10` THEN
  ABBREV_TAC `kp = p410c_kap C Ts Pstar` THEN
  SUBGOAL_THEN `&0 <= inv(&1 + e pow 2) pow 2 /\ inv(&1 + e pow 2) pow 2 <= &1 /\
                abs(--(&4 * e) * inv(&1 + e pow 2) pow 3) <= &4` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= &1 + e pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= inv(&1 + e pow 2) /\ inv(&1 + e pow 2) <= &1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV THEN UNDISCH_TAC `&1 <= &1 + e pow 2` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_NUM; REAL_ABS_POW] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&4 * &1) * &1` THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [MP_TAC(SPEC `e:real` REAL_ABS_POS) THEN REAL_ARITH_TAC;
        UNDISCH_TAC `abs e <= &1` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_ABS_POS];
        MATCH_MP_TAC REAL_POW_1_LE THEN REWRITE_TAC[REAL_ABS_POS] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(p410c_cS C Ts Pstar * inv(&1 + e pow 2) pow 2) <= Pstar pow 2 * Xt rpow (&6 / &5) /\
    abs(p410c_cS C Ts Pstar * (--(&4 * e) * inv(&1 + e pow 2) pow 3)) <=
    &4 * Pstar pow 2 * Xt rpow (&6 / &5) /\
    abs((ns_pv U (&110) e - &4 * e) pow 2 * kp) <= ep * ep * XR /\
    abs(&2 * (ns_pv U (&110) e - &4 * e) * (ns_peta U (&110) e - &4) * kp) <= &2 * ep * ep * XR /\
    abs(&16 * e pow 2 * Xt) <= &16 * Xt /\ abs(&32 * e * Xt) <= &32 * Xt /\
    abs(&8 * e * (ns_momM (p410c_U0 C Pstar U) Xt e - &4 * e * Xt)) <=
      &8 * (abs(ns_momM (p410c_U0 C Pstar U) Xt e) + &4 * Xt) /\
    abs(&8 * e * (ns_bp_deta (ns_momM (p410c_U0 C Pstar U)) Xt e - &4 * Xt)) <=
      &8 * (abs(ns_bp_deta (ns_momM (p410c_U0 C Pstar U)) Xt e) + &4 * Xt)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(ns_pv U (&110) e - &4 * e) <= ep /\ abs(ns_peta U (&110) e - &4) <= ep /\
                  &0 <= Xt /\ abs(e pow 2) <= &1 /\ &0 <= ep`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC;
        REWRITE_TAC[REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
        ASM_REWRITE_TAC[REAL_ABS_POS];
        UNDISCH_TAC `&0 < ep` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_ABS_POS; REAL_ARITH `&0 <= x ==> abs x = x`];
      ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `&4 * p * t = (p * t) * &4`] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_ABS_POS; REAL_ARITH `&0 <= x ==> abs x = x`];
      ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `ep * ep * XR = (ep * ep) * XR`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_ABS_POS; REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      REWRITE_TAC[REAL_ABS_POW; REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      REWRITE_TAC[REAL_ARITH `&2 * a * b * k <= &2 * ep * ep * XR <=> &2 * ((a * b) * k) <= &2 * ((ep * ep) * XR)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ARITH `&0 <= &2`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS];
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      REWRITE_TAC[REAL_ARITH `&16 * a * x <= &16 * x <=> &16 * (a * x) <= &16 * (&1 * x)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ARITH `&0 <= &16`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      REWRITE_TAC[REAL_ARITH `&32 * a * x <= &32 * x <=> &32 * (a * x) <= &32 * (&1 * x)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ARITH `&0 <= &32`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
      REWRITE_TAC[REAL_ARITH `&8 * a * b <= &8 * c <=> &8 * (a * b) <= &8 * c`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ARITH `&0 <= &8`] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&1 * abs(ns_momM (p410c_U0 C Pstar U) Xt e - &4 * e * Xt)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_LID] THEN
      MATCH_MP_TAC(REAL_ARITH `abs(b) <= c ==> abs(a - b) <= abs a + c`) THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      REWRITE_TAC[REAL_ARITH `&4 * a * x <= &4 * x <=> &4 * (a * x) <= &4 * (&1 * x)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ARITH `&0 <= &4`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
      REWRITE_TAC[REAL_ARITH `&8 * a * b <= &8 * c <=> &8 * (a * b) <= &8 * c`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ARITH `&0 <= &8`] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&1 * abs(ns_bp_deta (ns_momM (p410c_U0 C Pstar U)) Xt e - &4 * Xt)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_LID] THEN
      MATCH_MP_TAC(REAL_ARITH `abs(b) <= c ==> abs(a - b) <= abs a + c`) THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < XR /\ &0 <= Pstar pow 2 * Xt rpow (&6 / &5) /\ &0 <= Pstar * ep /\
                ep * ep <= ep / &100` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN MAP_EVERY UNDISCH_TAC [`&0 < Pstar`; `&0 < ep`] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `ep * ep <= ep * (&1 / &100) ==> ep * ep <= ep / &100`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < ep` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N. abs N <= (&2 + Pstar) * ep * XR ==> abs(--N * inv XR) <= (&2 + Pstar) * ep`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < XR ==> abs XR = XR`; GSYM real_div; REAL_LE_LDIV_EQ] THEN
    UNDISCH_TAC `abs N <= (&2 + Pstar) * ep * XR` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ep * ep * XR <= ep * XR / &100 /\ &0 <= Pstar * ep * XR` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `ep * ep * XR = (ep * ep) * XR`;
                  REAL_ARITH `ep * XR / &100 = (ep / &100) * XR`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Pstar pow 2 * Xt` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    UNDISCH_TAC `&110 < Xt` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p410c_dS; p410c_dSp] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`abs(ns_momS (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U) Xt e) <= B + (&18 + Pstar pow 2) * Xt`;
      `abs(ns_momM (p410c_U0 C Pstar U) Xt e) <= B + &41 / &10 * Xt`;
      `abs(p410c_cS C Ts Pstar * inv(&1 + e pow 2) pow 2) <= Pstar pow 2 * Xt rpow (&6 / &5)`;
      `abs((ns_pv U (&110) e - &4 * e) pow 2 * kp) <= ep * ep * XR`;
      `abs(&16 * e pow 2 * Xt) <= &16 * Xt`;
      `abs(&8 * e * (ns_momM (p410c_U0 C Pstar U) Xt e - &4 * e * Xt)) <=
       &8 * (abs(ns_momM (p410c_U0 C Pstar U) Xt e) + &4 * Xt)`;
      `&20 * (B + (&200 + Pstar pow 2) * Xt + Pstar pow 2 * Xt rpow (&6 / &5)) <= ep * XR`;
      `ep * ep * XR <= ep * XR / &100`; `&0 <= Pstar * ep * XR`; `&0 < B`; `&110 < Xt`;
      `&0 <= Pstar pow 2 * Xt rpow (&6 / &5)`; `&0 <= Pstar pow 2 * Xt`] THEN
    REWRITE_TAC[REAL_ABS_BOUNDS] THEN REAL_ARITH_TAC;
    MAP_EVERY UNDISCH_TAC
     [`abs(ns_bp_deta (ns_momS (p410c_F0 C Ts Pstar Fp) (p410c_U0 C Pstar U)) Xt e) <=
       B + (&35 + &2 * Pstar pow 2) * Xt`;
      `abs(ns_momM (p410c_U0 C Pstar U) Xt e) <= B + &41 / &10 * Xt`;
      `abs(ns_bp_deta (ns_momM (p410c_U0 C Pstar U)) Xt e) <= B + &41 / &10 * Xt`;
      `abs(p410c_cS C Ts Pstar * (--(&4 * e) * inv(&1 + e pow 2) pow 3)) <=
       &4 * Pstar pow 2 * Xt rpow (&6 / &5)`;
      `abs(&2 * (ns_pv U (&110) e - &4 * e) * (ns_peta U (&110) e - &4) * kp) <= &2 * ep * ep * XR`;
      `abs(&32 * e * Xt) <= &32 * Xt`;
      `abs(&8 * e * (ns_bp_deta (ns_momM (p410c_U0 C Pstar U)) Xt e - &4 * Xt)) <=
       &8 * (abs(ns_bp_deta (ns_momM (p410c_U0 C Pstar U)) Xt e) + &4 * Xt)`;
      `&20 * (B + (&200 + Pstar pow 2) * Xt + Pstar pow 2 * Xt rpow (&6 / &5)) <= ep * XR`;
      `ep * ep * XR <= ep * XR / &100`; `&0 <= Pstar * ep * XR`; `&0 < B`; `&110 < Xt`;
      `&0 <= Pstar pow 2 * Xt rpow (&6 / &5)`; `&0 <= Pstar pow 2 * Xt`] THEN
    REWRITE_TAC[REAL_ABS_BOUNDS] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f22: the assembly of NS_T46P410_B7B8.  The repair solver for the *)
(* bump layout of f4 (lam = -3/5, cp = Pstar), monotonicity of the exit data *)
(* in B, the choice of ep (before B) and of C3 (after B), the hypotheses of  *)
(* the bump moment formula for the base pair, the five moment identities at  *)
(* Xh, and the final theorem.                                                *)
(* ========================================================================= *)

let NS_T46P410C_REP1 = prove
 (`!Pstar. &0 < Pstar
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
                        a1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1) + a2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1) = dM e /\
                        inv(&1 + e pow 2) * (y1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 3 1) + y2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 4 1) + y3 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 5 1)) = dI e /\
                        inv(&1 + e pow 2) * (a1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 1 1) + a2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 2 1)) = dJ e /\
                        (a1 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 2) + a2 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 2)) - inv(&1 + e pow 2) pow 2 * (y1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 3 1) + y2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 4 1) + y3 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 5 1)) - inv(&1 + e pow 2) pow 2 * (y1 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 3 2) + y2 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 4 2) + y3 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 5 2)) = dS e /\
                        inv(&1 + e pow 2) pow 2 * (y1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 3 1) + y2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 4 1) + y3 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 5 1)) + inv(&1 + e pow 2) pow 2 * (y1 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 3 2) + y2 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 4 2) + y3 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 5 2)) = dC e)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p410c_Y0`; `p410c_Y1`; `--(&3 / &5)`; `Pstar:real`] NS_T46P410C_REP_SOLVE) THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN ASM_REWRITE_TAC[NS_T46P410C_Y01_POS]);;

(* The exit data are monotone in the bound B.                                   *)
let NS_T46P410C_EXIT_MONO = prove
 (`!h ep dl B B' C (Fp:real^2->real^1) (U:real^2->real^1) V Xe.
     B <= B' /\ p410c_exitV h ep dl B C Fp U V Xe ==> p410c_exitV h ep dl B' C Fp U V Xe`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410c_exitV] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[]);;

(* A linear condition c x <= d holds for 0 <= x <= d / (c + 1).                *)
let NS_T46P410C_LIN_SMALL = prove
 (`!c d x. &0 <= c /\ &0 < d /\ &0 <= x /\ x <= d / (c + &1) ==> c * x <= d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x * (c + &1) <= d` MP_TAC THENL
   [MP_TAC(SPECL [`x:real`; `d:real`; `c + &1`] REAL_LE_RDIV_EQ) THEN
    ANTS_TAC THENL [UNDISCH_TAC `&0 <= c` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `&0 <= x` THEN REAL_ARITH_TAC]);;

(* The choice of ep (and of the coefficient bound tau = CE (2 + P) ep).         *)
let NS_T46P410C_CONST_EP = prove
 (`!Ks Kb CE dl0 P0 Pstar.
     &0 < Ks /\ &0 < Kb /\ &0 <= CE /\ &0 < dl0 /\ &0 <= P0 /\ &0 < Pstar
     ==> ?ep. &0 < ep /\ ep <= &1 / &100 /\ (&2 + Pstar) * ep <= dl0 /\
              CE * ((&2 + Pstar) * ep) <= &1 / &100 /\
              &3 * (CE * ((&2 + Pstar) * ep)) * Kb <= &1 / &1000 /\
              &500 * (&2 * Ks * ep + (CE * ((&2 + Pstar) * ep)) * Kb / &200) *
                (&100 + &4 * P0 + &20 * Pstar pow 2) <= Pstar pow 2 /\
              &10 * (&2 * Ks * ep + (CE * ((&2 + Pstar) * ep)) * Kb / &200) <= Pstar`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= &2 + Pstar /\ &0 <= CE * (&2 + Pstar) /\
                &0 <= &3 * CE * (&2 + Pstar) * Kb /\
                &0 <= &10 * (&2 * Ks + CE * (&2 + Pstar) * Kb / &200) /\
                &0 <= &500 * (&2 * Ks + CE * (&2 + Pstar) * Kb / &200) *
                      (&100 + &4 * P0 + &20 * Pstar pow 2) /\
                &0 < Pstar pow 2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= CE * (&2 + Pstar) /\ &0 <= CE * (&2 + Pstar) * Kb` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      MAP_EVERY UNDISCH_TAC [`&0 <= CE`; `&0 < Pstar`; `&0 < Kb`] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= &2 * Ks + CE * (&2 + Pstar) * Kb / &200` ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 <= CE * (&2 + Pstar) * Kb / &200` MP_TAC THENL
       [REWRITE_TAC[REAL_ARITH `CE * (&2 + Pstar) * Kb / &200 = (CE * (&2 + Pstar) * Kb) / &200`] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        UNDISCH_TAC `&0 < Ks` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= &100 + &4 * P0 + &20 * Pstar pow 2` ASSUME_TAC THENL
     [MP_TAC(SPECL [`Pstar:real`; `2`] REAL_POW_LE) THEN
      MAP_EVERY UNDISCH_TAC [`&0 < Pstar`; `&0 <= P0`] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (&2 * Ks + CE * (&2 + Pstar) * Kb / &200) *
                        (&100 + &4 * P0 + &20 * Pstar pow 2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&0 < Pstar` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 <= CE * (&2 + Pstar) * Kb` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 <= &2 * Ks + CE * (&2 + Pstar) * Kb / &200` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 <= (&2 * Ks + CE * (&2 + Pstar) * Kb / &200) *
                         (&100 + &4 * P0 + &20 * Pstar pow 2)` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `ep = min (&1 / &100)
         (min (dl0 / ((&2 + Pstar) + &1))
         (min ((&1 / &100) / (CE * (&2 + Pstar) + &1))
         (min ((&1 / &1000) / (&3 * CE * (&2 + Pstar) * Kb + &1))
         (min (Pstar pow 2 / (&500 * (&2 * Ks + CE * (&2 + Pstar) * Kb / &200) *
                              (&100 + &4 * P0 + &20 * Pstar pow 2) + &1))
              (Pstar / (&10 * (&2 * Ks + CE * (&2 + Pstar) * Kb / &200) + &1))))))` THEN
  EXISTS_TAC `ep:real` THEN
  SUBGOAL_THEN
   `&0 < ep /\ ep <= &1 / &100 /\ ep <= dl0 / ((&2 + Pstar) + &1) /\
    ep <= (&1 / &100) / (CE * (&2 + Pstar) + &1) /\
    ep <= (&1 / &1000) / (&3 * CE * (&2 + Pstar) * Kb + &1) /\
    ep <= Pstar pow 2 / (&500 * (&2 * Ks + CE * (&2 + Pstar) * Kb / &200) *
                         (&100 + &4 * P0 + &20 * Pstar pow 2) + &1) /\
    ep <= Pstar / (&10 * (&2 * Ks + CE * (&2 + Pstar) * Kb / &200) + &1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ep" THEN REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN
    REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LT_DIV) THEN
    ASM_REWRITE_TAC[] THEN TRY CONJ_TAC THEN TRY(CONV_TAC REAL_RAT_REDUCE_CONV THEN NO_TAC) THEN
    FIRST [UNDISCH_TAC `&0 <= &2 + Pstar` THEN REAL_ARITH_TAC THEN NO_TAC;
           UNDISCH_TAC `&0 <= CE * (&2 + Pstar)` THEN REAL_ARITH_TAC THEN NO_TAC;
           UNDISCH_TAC `&0 <= &3 * CE * (&2 + Pstar) * Kb` THEN REAL_ARITH_TAC THEN NO_TAC;
           UNDISCH_TAC `&0 <= &500 * (&2 * Ks + CE * (&2 + Pstar) * Kb / &200) *
                        (&100 + &4 * P0 + &20 * Pstar pow 2)` THEN REAL_ARITH_TAC THEN NO_TAC;
           UNDISCH_TAC `&0 <= &10 * (&2 * Ks + CE * (&2 + Pstar) * Kb / &200)` THEN
           REAL_ARITH_TAC THEN NO_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ep` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < ep` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410C_LIN_SMALL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC NS_T46P410C_LIN_SMALL THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    MP_TAC(SPECL [`&3 * CE * (&2 + Pstar) * Kb`; `&1 / &1000`; `ep:real`] NS_T46P410C_LIN_SMALL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; REAL_ARITH_TAC];
    MP_TAC(SPECL [`&500 * (&2 * Ks + CE * (&2 + Pstar) * Kb / &200) *
                   (&100 + &4 * P0 + &20 * Pstar pow 2)`; `Pstar pow 2`; `ep:real`]
                 NS_T46P410C_LIN_SMALL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MP_TAC(SPECL [`&10 * (&2 * Ks + CE * (&2 + Pstar) * Kb / &200)`; `Pstar:real`; `ep:real`]
                 NS_T46P410C_LIN_SMALL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* (y^5)^(1/5) = y.                                                           *)
let NS_T46P410C_RPOW5 = prove
 (`!y. &0 <= y ==> (y pow 5) rpow (&1 / &5) = y`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM RPOW_POW] THEN ASM_SIMP_TAC[RPOW_RPOW] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[RPOW_POW; REAL_POW_1]);;

let NS_T46P410C_DIV_LE = prove
 (`!x y e. &0 < e /\ x / e <= y ==> x <= e * y`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`x:real`; `y:real`; `e:real`] REAL_LE_LDIV_EQ) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_T46P410C_DIV_LE2 = prove
 (`!x d e. &0 < d /\ x <= e * d ==> x * inv d <= e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ]);;

(* Large C: C, XR = 110 (C P)^10 and XR^(1/5) all exceed a given A >= 1.        *)
let NS_T46P410C_CGEN = prove
 (`!Pstar A. &0 < Pstar /\ &1 <= A
     ==> ?C3. &0 < C3 /\
              !C. C3 <= C
                  ==> &1 <= C /\ A <= C /\ A <= &110 * (C * Pstar) pow 10 /\
                      A <= (&110 * (C * Pstar) pow 10) rpow (&1 / &5)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `A + A / Pstar` THEN
  SUBGOAL_THEN `&0 < A / Pstar` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&1 <= A` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&1 <= A`; `&0 < A / Pstar`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `A <= C /\ A <= C * Pstar` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`A + A / Pstar <= C`; `&0 < A / Pstar`] THEN REAL_ARITH_TAC;
      MP_TAC(SPECL [`A:real`; `C:real`; `Pstar:real`] REAL_LE_LDIV_EQ) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MAP_EVERY UNDISCH_TAC [`A + A / Pstar <= C`; `&1 <= A`] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `y = C * Pstar` THEN
  SUBGOAL_THEN `&1 <= y` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`A <= y`; `&1 <= A`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `y pow 1 <= y pow 10 /\ y pow 5 <= y pow 10` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_1] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= y pow 5` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN UNDISCH_TAC `&1 <= y` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `y pow 5 <= &110 * y pow 10` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`y pow 5 <= y pow 10`; `&0 <= y pow 5`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`A <= C`; `&1 <= A`] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    MAP_EVERY UNDISCH_TAC [`A <= y`; `y <= y pow 10`; `&0 <= y pow 5`; `y pow 5 <= y pow 10`] THEN
    REAL_ARITH_TAC;
    MP_TAC(SPECL [`y pow 5`; `&110 * y pow 10`; `&1 / &5`] RPOW_LE2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `y:real` NS_T46P410C_RPOW5) THEN
    ANTS_TAC THENL [UNDISCH_TAC `&1 <= y` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `A <= y` THEN REAL_ARITH_TAC]);;

(* The choice of C3 for a given B (after ep): the conditions on C used by the   *)
(* context, the cone and the five discrepancy bounds.                          *)
let NS_T46P410C_CONST_C = prove
 (`!B Pstar ep Ts. &0 < Pstar /\ &0 < ep
     ==> ?C3. &0 < C3 /\
              !C. C3 <= C
                  ==> &1 <= C /\
                      &110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &4000 /\
                      &2 * (B + &2) * (&110 * exp Ts) * exp(&2 * B) <= C pow 2 /\
                      &2 * B <= (&110 * (C * Pstar) pow 10) / &2000 /\
                      &1000 * (B + &440) <= ep * (&110 * (C * Pstar) pow 10) /\
                      &9 * B <= ep * C /\
                      &2 * (B + &2) * (&110 * exp Ts) * exp B <= C /\
                      &4 * (B + (B + &2) * (&2 * (&110 * exp Ts)) * (&110 * exp Ts) * exp B +
                            Pstar * (&110 * exp Ts) rpow (&8 / &5))
                        <= ep * (&110 * (C * Pstar) pow 10) /\
                      &4 * (B + (B + &2) * &2 * (&110 * exp Ts) * exp(&2 * B)) <= ep * C pow 2 /\
                      &20 * Pstar pow 2 * (&110 * exp Ts) rpow (&1 / &5) *
                      (&110 * (C * Pstar) pow 10) rpow (--(&1 / &5)) <= ep /\
                      &20 * (B + (&200 + Pstar pow 2) * (&110 * exp Ts) +
                             Pstar pow 2 * (&110 * exp Ts) rpow (&6 / &5))
                        <= ep * (&110 * (C * Pstar) pow 10)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `T0 = &110 * exp Ts` THEN
  ABBREV_TAC
   `A = max (&1) (max (&4000 * T0) (max (&2 * (B + &2) * T0 * exp(&2 * B))
        (max (&4000 * B) (max ((&1000 * (B + &440)) / ep) (max ((&9 * B) / ep)
        (max (&2 * (B + &2) * T0 * exp B)
        (max ((&4 * (B + (B + &2) * (&2 * T0) * T0 * exp B + Pstar * T0 rpow (&8 / &5))) / ep)
        (max ((&4 * (B + (B + &2) * &2 * T0 * exp(&2 * B))) / ep)
        (max ((&20 * Pstar pow 2 * T0 rpow (&1 / &5)) / ep)
             ((&20 * (B + (&200 + Pstar pow 2) * T0 + Pstar pow 2 * T0 rpow (&6 / &5))) / ep))))))))))` THEN
  SUBGOAL_THEN
   `&1 <= A /\ &4000 * T0 <= A /\ &2 * (B + &2) * T0 * exp(&2 * B) <= A /\ &4000 * B <= A /\
    (&1000 * (B + &440)) / ep <= A /\ (&9 * B) / ep <= A /\ &2 * (B + &2) * T0 * exp B <= A /\
    (&4 * (B + (B + &2) * (&2 * T0) * T0 * exp B + Pstar * T0 rpow (&8 / &5))) / ep <= A /\
    (&4 * (B + (B + &2) * &2 * T0 * exp(&2 * B))) / ep <= A /\
    (&20 * Pstar pow 2 * T0 rpow (&1 / &5)) / ep <= A /\
    (&20 * (B + (&200 + Pstar pow 2) * T0 + Pstar pow 2 * T0 rpow (&6 / &5))) / ep <= A`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL]; ALL_TAC] THEN
  MP_TAC(SPECL [`Pstar:real`; `A:real`] NS_T46P410C_CGEN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` STRIP_ASSUME_TAC) THEN EXISTS_TAC `C3:real` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `C:real`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `XR = &110 * (C * Pstar) pow 10` THEN STRIP_TAC THEN
  SUBGOAL_THEN `C <= C pow 2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`1`; `2`; `C:real`] REAL_POW_MONO) THEN REWRITE_TAC[REAL_POW_1] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `A <= C pow 2 /\ &0 < XR` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`A <= C`; `C <= C pow 2`; `&1 <= A`; `A <= XR`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&4000 * T0 <= A`; `A <= XR`] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[];
    MAP_EVERY UNDISCH_TAC [`&4000 * B <= A`; `A <= XR`] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_T46P410C_DIV_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410C_DIV_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410C_DIV_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410C_DIV_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RPOW_NEG; REAL_MUL_ASSOC] THEN MATCH_MP_TAC NS_T46P410C_DIV_LE2 THEN
    CONJ_TAC THENL [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC NS_T46P410C_DIV_LE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410C_DIV_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[]]);;

(* The bump moment formula applies to the base pair at Xh.                      *)
let NS_T46P410C_PHI_UB_ZERO = prove
 (`!Pstar XR x e. p410c_phi Pstar XR (\e. &0) (\e. &0) (\e. &0) x e = &0 /\
                  p410c_ub XR (\e. &0) (\e. &0) x e = &0`,
  REWRITE_TAC[p410c_phi; p410c_ub] THEN BETA_TAC THEN REAL_ARITH_TAC);;

let NS_T46P410C_BM_HYP = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R (a1:real->real) (a2:real->real) (y1:real->real) (y2:real->real) (y3:real->real) e.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R /\ abs e <= &1
     ==> &0 < Pstar /\ &0 < &110 * (C * Pstar) pow 10 /\
         p410c_Y1 * (&110 * (C * Pstar) pow 10) <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
         (!x. &0 <= x /\ x <= (&110 * (C * Pstar) pow 10) * exp(--(&5))
              ==> ns_pv (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) x e =
                  ns_pv (p410c_F0 C Ts Pstar Fp) x e *
                  (&1 + p410c_phi Pstar (&110 * (C * Pstar) pow 10) y1 y2 y3 x e) /\
                  ns_pv (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) x e =
                  ns_pv (p410c_U0 C Pstar U) x e + p410c_ub (&110 * (C * Pstar) pow 10) a1 a2 x e /\
                  (p410c_Y0 * (&110 * (C * Pstar) pow 10) < x /\
                   x < p410c_Y1 * (&110 * (C * Pstar) pow 10)
                   ==> ns_pv (p410c_U0 C Pstar U) x e = &4 * e /\
                       ns_pv (p410c_F0 C Ts Pstar Fp) x e =
                       Pstar * inv(&1 + e pow 2) * (x / (&110 * (C * Pstar) pow 10)) rpow (&1 / &10) /
                       sqrt(&2 * x))) /\
         (\x. ns_pv (p410c_U0 C Pstar U) x e)
           real_integrable_on real_interval[&0,(&110 * (C * Pstar) pow 10) * exp(--(&5))] /\
         (\x. ns_profH (p410c_F0 C Ts Pstar Fp) x e)
           real_integrable_on real_interval[&0,(&110 * (C * Pstar) pow 10) * exp(--(&5))] /\
         (\x. ns_pv (p410c_U0 C Pstar U) x e * ns_profH (p410c_F0 C Ts Pstar Fp) x e)
           real_integrable_on real_interval[&0,(&110 * (C * Pstar) pow 10) * exp(--(&5))] /\
         (\x. ns_pv (p410c_U0 C Pstar U) x e pow 2 - ns_profE (p410c_F0 C Ts Pstar Fp) x e pow 2 / &2)
           real_integrable_on real_interval[&0,(&110 * (C * Pstar) pow 10) * exp(--(&5))] /\
         (\x. ns_pv (p410c_F0 C Ts Pstar Fp) x e pow 2)
           real_integrable_on real_interval[&0,(&110 * (C * Pstar) pow 10) * exp(--(&5))]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410c_setup0] THEN STRIP_TAC THEN
  MP_TAC(SPECL p410c_SVZ NS_T46P410C_SETUP_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `&110 * (C * Pstar) pow 10` NS_T46P410C_XH_FACTS) THEN
  ANTS_TAC THENL [UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
                  STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < &110 * (C * Pstar) pow 10` ASSUME_TAC THENL
   [UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&110 * (C * Pstar) pow 10) * exp(--(&5))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `p410c_Y1 * (&110 * (C * Pstar) pow 10) <= (&110 * (C * Pstar) pow 10) * exp(--(&5))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--(&1 / &10)) <=
                  (&110 * (C * Pstar) pow 10) * exp(--(&5))` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `&0 < (&110 * (C * Pstar) pow 10) * exp(--(&5))` THEN REAL_ARITH_TAC;
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    UNDISCH_TAC `(&110 * (C * Pstar) pow 10) / &400 <=
                 ((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--(&1 / &10))` THEN
    REWRITE_TAC[p410c_Y1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    REWRITE_TAC[p410c_F0; p410c_U0] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ns_pv; p410c_F2; LIFT_DROP; VECTOR_2] THEN
      REWRITE_TAC[NS_T46P410C_PHI_UB_ZERO] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ns_pv; p410c_U2; LIFT_DROP; VECTOR_2] THEN
      REWRITE_TAC[NS_T46P410C_PHI_UB_ZERO] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&110 * exp Ts <= x /\ (&110 * (C * Pstar) pow 10) / &1000 <= x /\ ~(x <= &110)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`p410c_Y0 * (&110 * (C * Pstar) pow 10) < x`;
                             `&110 * exp Ts <= (&110 * (C * Pstar) pow 10) / &4000`;
                             `&110 * &4000 <= &110 * (C * Pstar) pow 10`] THEN
      REWRITE_TAC[p410c_Y0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ns_pv; p410c_U2; p410c_U1; p410c_Ur; LIFT_DROP; VECTOR_2] THEN
      ASM_REWRITE_TAC[NS_T46P410C_PHI_UB_ZERO; LIFT_DROP] THEN
      MP_TAC(SPECL [`&110 * (C * Pstar) pow 10`; `x:real`] NS_T46P410C_RHO_ONE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `Fp:real^2->real^1`; `x:real`; `e:real`]
                 NS_T46P410C_F0_REF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ns_pv; ns_bp_refF; LIFT_DROP; VECTOR_2];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410C_INTEGRANDS_INTEGRABLE THEN EXISTS_TAC `Bx:real^2->bool` THEN
  ASM_REWRITE_TAC[p410c_F0; p410c_U0; IN_REAL_INTERVAL] THEN CONJ_TAC THENL
   [UNDISCH_TAC `&0 < (&110 * (C * Pstar) pow 10) * exp(--(&5))` THEN REAL_ARITH_TAC;
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`x <= (&110 * (C * Pstar) pow 10) * exp(--(&5))`;
                           `(&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R`] THEN
    REAL_ARITH_TAC]);;

(* The reference moments at Xt in terms of the constants cI, cS, cC.            *)
let NS_T46P410C_REF_T = prove
 (`!C Ts Pstar e. &0 < C /\ &0 < Pstar
     ==> ns_momI (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) (&110 * exp Ts) e =
           p410c_cI C Ts Pstar * inv(&1 + e pow 2) /\
         ns_momS (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ns_bp_refU (&110 * exp Ts) e =
           &16 * e pow 2 * (&110 * exp Ts) - p410c_cS C Ts Pstar * inv(&1 + e pow 2) pow 2 /\
         ns_momCp (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) (&110 * exp Ts) e =
           p410c_cC C Ts Pstar * inv(&1 + e pow 2) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Pstar:real`; `&110 * (C * Pstar) pow 10`; `&110 * exp Ts`; `e:real`]
               NS_T46P410C_REFMOM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[p410c_cI; p410c_cS; p410c_cC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC);;

(* Cancellation.                                                                *)
let NS_T46P410C_MUL_INV_CANCEL = prove
 (`!x z. ~(x = &0) ==> x * (z * inv x) = z /\ inv x * (x * z) = z`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD);;

(* The algebra of the five moment identities at Xh.                             *)
let NS_T46P410C_ALG_M = prove
 (`!m2 m0h m01 xh x1 xr a1 a2 k1 k2 e.
     &0 < xr /\ m2 = m0h + a1 * (xr * k1) + a2 * (xr * k2) /\
     a1 * k1 + a2 * k2 = --(m01 - &4 * e * x1) * inv xr /\
     m0h - &4 * e * xh = m01 - &4 * e * x1
     ==> m2 = &4 * e * xh`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `xr * (a1 * k1 + a2 * k2) = --(m01 - &4 * e * x1)` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`xr:real`; `--(m01 - &4 * e * x1)`]
                                        NS_T46P410C_MUL_INV_CANCEL) THEN
    ANTS_TAC THENL [UNDISCH_TAC `&0 < xr` THEN REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`m2 = m0h + a1 * (xr * k1) + a2 * (xr * k2)`;
                         `m0h - &4 * e * xh = m01 - &4 * e * x1`] THEN
  REAL_ARITH_TAC);;

let NS_T46P410C_ALG_I = prove
 (`!i2 i0h i0t irh irt cI q xr s y1 y2 y3 k3 k4 k5.
     &0 < xr /\ &0 < s /\
     i2 = i0h + q * s * (y1 * (xr * k3) + y2 * (xr * k4) + y3 * (xr * k5)) /\
     q * (y1 * k3 + y2 * k4 + y3 * k5) = --(i0t - cI * q) * inv(xr * s) /\
     i0h - irh = i0t - irt /\ irt = cI * q
     ==> i2 = irh`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(xr * s) * (q * (y1 * k3 + y2 * k4 + y3 * k5)) = --(i0t - cI * q)` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`xr * s`; `--(i0t - cI * q)`]
                                        NS_T46P410C_MUL_INV_CANCEL) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`i2 = i0h + q * s * (y1 * (xr * k3) + y2 * (xr * k4) + y3 * (xr * k5))`;
                         `i0h - irh = i0t - irt`; `irt = cI * q`] THEN
  REAL_ARITH_TAC);;

let NS_T46P410C_ALG_J = prove
 (`!j2 j0h i2 i0h j01 i01 q xr s a1 a2 k1 k2 e.
     &0 < xr /\ &0 < s /\
     j2 = j0h + &4 * e * (i2 - i0h) + q * s * (a1 * (xr * k1) + a2 * (xr * k2)) /\
     q * (a1 * k1 + a2 * k2) = --(j01 - &4 * e * i01) * inv(xr * s) /\
     j0h - &4 * e * i0h = j01 - &4 * e * i01
     ==> j2 = &4 * e * i2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(xr * s) * (q * (a1 * k1 + a2 * k2)) = --(j01 - &4 * e * i01)` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`xr * s`; `--(j01 - &4 * e * i01)`]
                                        NS_T46P410C_MUL_INV_CANCEL) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`j2 = j0h + &4 * e * (i2 - i0h) + q * s * (a1 * (xr * k1) + a2 * (xr * k2))`;
    `j0h - &4 * e * i0h = j01 - &4 * e * i01`] THEN
  REAL_ARITH_TAC);;

let NS_T46P410C_ALG_C = prove
 (`!c2 c0h c0t crh crt cC q xr y1 y2 y3 u3 u4 u5 w3 w4 w5.
     &0 < xr /\
     c2 = c0h + inv xr * (q pow 2 * (y1 * (xr * u3) + y2 * (xr * u4) + y3 * (xr * u5)) +
                          q pow 2 * (y1 pow 2 * (xr * w3) + y2 pow 2 * (xr * w4) +
                                     y3 pow 2 * (xr * w5))) /\
     q pow 2 * (y1 * u3 + y2 * u4 + y3 * u5) + q pow 2 * (y1 pow 2 * w3 + y2 pow 2 * w4 + y3 pow 2 * w5) =
     --(c0t - cC * q pow 2) /\
     c0h - crh = c0t - crt /\ crt = cC * q pow 2
     ==> c2 = crh`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `q pow 2 * (y1 * (xr * u3) + y2 * (xr * u4) + y3 * (xr * u5)) +
                q pow 2 * (y1 pow 2 * (xr * w3) + y2 pow 2 * (xr * w4) + y3 pow 2 * (xr * w5)) =
                xr * (q pow 2 * (y1 * u3 + y2 * u4 + y3 * u5) +
                      q pow 2 * (y1 pow 2 * w3 + y2 pow 2 * w4 + y3 pow 2 * w5))` MP_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(SPECL [`xr:real`; `q pow 2 * (y1 * u3 + y2 * u4 + y3 * u5) +
                            q pow 2 * (y1 pow 2 * w3 + y2 pow 2 * w4 + y3 pow 2 * w5)`]
               NS_T46P410C_MUL_INV_CANCEL) THEN
  ANTS_TAC THENL [UNDISCH_TAC `&0 < xr` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 th])) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`c0h - crh = c0t - crt`; `crt = cC * q pow 2`] THEN
  REAL_ARITH_TAC);;

let NS_T46P410C_ALG_S = prove
 (`!s2 s0h s0t srh srt m0h m0t m01 xh xt x1 xr q a1 a2 y1 y2 y3 k1 k2 l1 l2 m3 m4 m5
    n3 n4 n5 g kap cS e.
     &0 < xr /\
     s2 = s0h + &8 * e * (a1 * (xr * k1) + a2 * (xr * k2)) +
          (a1 pow 2 * (xr * l1) + a2 pow 2 * (xr * l2)) -
          q pow 2 * (y1 * (xr * m3) + y2 * (xr * m4) + y3 * (xr * m5)) -
          q pow 2 * (y1 pow 2 * (xr * n3) + y2 pow 2 * (xr * n4) + y3 pow 2 * (xr * n5)) /\
     a1 * k1 + a2 * k2 = --(m01 - &4 * e * x1) * inv xr /\
     (a1 pow 2 * l1 + a2 pow 2 * l2) - q pow 2 * (y1 * m3 + y2 * m4 + y3 * m5) -
     q pow 2 * (y1 pow 2 * n3 + y2 pow 2 * n4 + y3 pow 2 * n5) =
     --((s0t - (&16 * e pow 2 * xt - cS * q pow 2) - &8 * e * (m0t - &4 * e * xt)) +
        (g - &4 * e) pow 2 * kap) * inv xr /\
     s0h - srh - &8 * e * (m0h - &4 * e * xh) =
     s0t - srt - &8 * e * (m0t - &4 * e * xt) + (g - &4 * e) pow 2 * kap /\
     m0h - &4 * e * xh = m01 - &4 * e * x1 /\
     srt = &16 * e pow 2 * xt - cS * q pow 2
     ==> s2 = srh`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(xr = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < xr` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&8 * e) * (xr * (a1 * k1 + a2 * k2)) = (&8 * e) * --(m01 - &4 * e * x1)`
  MP_TAC THENL
   [AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_T46P410C_MUL_INV_CANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `xr * ((a1 pow 2 * l1 + a2 pow 2 * l2) - q pow 2 * (y1 * m3 + y2 * m4 + y3 * m5) -
                      q pow 2 * (y1 pow 2 * n3 + y2 pow 2 * n4 + y3 pow 2 * n5)) =
                --((s0t - (&16 * e pow 2 * xt - cS * q pow 2) - &8 * e * (m0t - &4 * e * xt)) +
                   (g - &4 * e) pow 2 * kap)` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_T46P410C_MUL_INV_CANCEL]; ALL_TAC] THEN
  SUBGOAL_THEN `(&8 * e) * (m0h - &4 * e * xh) = (&8 * e) * (m01 - &4 * e * x1)` MP_TAC THENL
   [AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`s2 = s0h + &8 * e * (a1 * (xr * k1) + a2 * (xr * k2)) +
          (a1 pow 2 * (xr * l1) + a2 pow 2 * (xr * l2)) -
          q pow 2 * (y1 * (xr * m3) + y2 * (xr * m4) + y3 * (xr * m5)) -
          q pow 2 * (y1 pow 2 * (xr * n3) + y2 pow 2 * (xr * n4) + y3 pow 2 * (xr * n5))`;
    `s0h - srh - &8 * e * (m0h - &4 * e * xh) =
     s0t - srt - &8 * e * (m0t - &4 * e * xt) + (g - &4 * e) pow 2 * kap`;
    `srt = &16 * e pow 2 * xt - cS * q pow 2`] THEN
  REAL_ARITH_TAC);;

(* The five moment identities at Xh.                                           *)
let NS_T46P410C_MOM_XH = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb (Pi0:real->real)
    W Bx R (a1:real->real) (a2:real->real) (y1:real->real) (y2:real->real) (y3:real->real) e.
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W Bx R /\
     (&110 * (C * Pstar) pow 10) * exp(--(&5)) <= R /\ abs e <= &1 /\
     a1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1) + a2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1) = p410c_dM C Pstar U e /\
     inv(&1 + e pow 2) * (y1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 3 1) + y2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 4 1) + y3 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 5 1)) = p410c_dI C Ts Pstar Fp e /\
     inv(&1 + e pow 2) * (a1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 1 1) + a2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 2 1)) = p410c_dJ C Ts Pstar Fp U e /\
     (a1 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 2) + a2 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 2)) - inv(&1 + e pow 2) pow 2 * (y1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 3 1) + y2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 4 1) + y3 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 5 1)) - inv(&1 + e pow 2) pow 2 * (y1 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 3 2) + y2 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 4 2) + y3 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 5 2)) = p410c_dS C Ts Pstar Fp U e /\
     inv(&1 + e pow 2) pow 2 * (y1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 3 1) + y2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 4 1) + y3 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 5 1)) + inv(&1 + e pow 2) pow 2 * (y1 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 3 2) + y2 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 4 2) + y3 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 5 2)) = p410c_dC C Ts Pstar Fp e
     ==> ns_momM (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e =
         ns_momM ns_bp_refU ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e /\
         ns_momI (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e =
         ns_momI (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e /\
         ns_momJ (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)
                 ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e =
         ns_momJ (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ns_bp_refU ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e /\
         ns_momS (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)
                 ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e =
         ns_momS (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ns_bp_refU ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e /\
         ns_momCp (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e =
         ns_momCp (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < C /\ &0 < Pstar /\ &0 < &110 * (C * Pstar) pow 10` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup0 h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe Kb
                                (Pi0:real->real) W Bx R` THEN
    REWRITE_TAC[p410c_setup0] THEN DISCH_THEN(MP_TAC o MATCH_MP NS_T46P410C_SETUP_FACTS) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&110 * &4000 <= &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&110 * (C * Pstar) pow 10)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`; `e:real`] NS_T46P410C_BM_HYP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o MATCH_MP NS_T46P410C_BUMP_MOM)] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `e:real`] NS_T46P410C_DISC_ID_MJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `e:real`] NS_T46P410C_DISC_ID_IC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `R:real`; `e:real`] NS_T46P410C_DISC_ID_S) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`C:real`; `Ts:real`; `Pstar:real`; `e:real`] NS_T46P410C_REF_T) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p410c_dM; p410c_dI; p410c_dJ; p410c_dS; p410c_dC; p410c_kap]) THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  (* I *)
  SUBGOAL_THEN `ns_momI (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e = ns_momI (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`
  (LABEL_TAC "I") THENL
   [MP_TAC(SPECL [`ns_momI (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momI (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momI (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (&110 * exp Ts) e`; `ns_momI (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momI (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) (&110 * exp Ts) e`; `p410c_cI C Ts Pstar`; `inv(&1 + e pow 2)`; `&110 * (C * Pstar) pow 10`; `sqrt(&110 * (C * Pstar) pow 10)`; `(y1:real->real) e`; `(y2:real->real) e`; `(y3:real->real) e`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 3 1)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 4 1)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 5 1)`]
                 NS_T46P410C_ALG_I) THEN
    (ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  (* M *)
  SUBGOAL_THEN `ns_momM (p410c_U2 (&110 * (C * Pstar) pow 10) (U:real^2->real^1) a1 a2) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e = &4 * e * ((&110 * (C * Pstar) pow 10) * exp(--(&5)))`
  (LABEL_TAC "M") THENL
   [MP_TAC(SPECL [`ns_momM (p410c_U2 (&110 * (C * Pstar) pow 10) (U:real^2->real^1) a1 a2) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momM (p410c_U0 C Pstar (U:real^2->real^1)) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momM (p410c_U0 C Pstar (U:real^2->real^1)) ((&110 * (C * Pstar) pow 10) / &1000) e`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`; `(&110 * (C * Pstar) pow 10) / &1000`; `&110 * (C * Pstar) pow 10`; `(a1:real->real) e`; `(a2:real->real) e`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1)`; `e:real`]
                 NS_T46P410C_ALG_M) THEN
    (ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  (* J *)
  SUBGOAL_THEN `ns_momJ (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3) (p410c_U2 (&110 * (C * Pstar) pow 10) (U:real^2->real^1) a1 a2) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e =
                &4 * e * ns_momI (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`
  (LABEL_TAC "J") THENL
   [MP_TAC(SPECL [`ns_momJ (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3) (p410c_U2 (&110 * (C * Pstar) pow 10) (U:real^2->real^1) a1 a2) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momJ (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (p410c_U0 C Pstar (U:real^2->real^1)) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momI (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momI (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momJ (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (p410c_U0 C Pstar (U:real^2->real^1)) ((&110 * (C * Pstar) pow 10) / &1000) e`; `ns_momI (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) ((&110 * (C * Pstar) pow 10) / &1000) e`; `inv(&1 + e pow 2)`; `&110 * (C * Pstar) pow 10`; `sqrt(&110 * (C * Pstar) pow 10)`; `(a1:real->real) e`; `(a2:real->real) e`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 1 1)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 2 1)`; `e:real`]
                 NS_T46P410C_ALG_J) THEN
    (ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  (* S *)
  SUBGOAL_THEN `ns_momS (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3) (p410c_U2 (&110 * (C * Pstar) pow 10) (U:real^2->real^1) a1 a2) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e =
                ns_momS (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ns_bp_refU ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`
  (LABEL_TAC "S") THENL
   [MP_TAC(SPECL [`ns_momS (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3) (p410c_U2 (&110 * (C * Pstar) pow 10) (U:real^2->real^1) a1 a2) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momS (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (p410c_U0 C Pstar (U:real^2->real^1)) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momS (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (p410c_U0 C Pstar (U:real^2->real^1)) (&110 * exp Ts) e`; `ns_momS (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ns_bp_refU ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momS (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ns_bp_refU (&110 * exp Ts) e`; `ns_momM (p410c_U0 C Pstar (U:real^2->real^1)) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momM (p410c_U0 C Pstar (U:real^2->real^1)) (&110 * exp Ts) e`; `ns_momM (p410c_U0 C Pstar (U:real^2->real^1)) ((&110 * (C * Pstar) pow 10) / &1000) e`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`; `&110 * exp Ts`; `(&110 * (C * Pstar) pow 10) / &1000`; `&110 * (C * Pstar) pow 10`; `inv(&1 + e pow 2)`; `(a1:real->real) e`; `(a2:real->real) e`; `(y1:real->real) e`; `(y2:real->real) e`; `(y3:real->real) e`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 2)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 2)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 3 1)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 4 1)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 5 1)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 3 2)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 4 2)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 5 2)`; `ns_pv (U:real^2->real^1) (&110) e`; `real_integral (real_interval[&110 * exp Ts,(&110 * (C * Pstar) pow 10) * exp(--(&5))]) (\x. (&1 - p410c_rho (&110 * (C * Pstar) pow 10) x) pow 2)`; `p410c_cS C Ts Pstar`; `e:real`]
                 NS_T46P410C_ALG_S) THEN
    (ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  (* Cp *)
  SUBGOAL_THEN `ns_momCp (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e = ns_momCp (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`
  (LABEL_TAC "C") THENL
   [MP_TAC(SPECL [`ns_momCp (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momCp (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momCp (p410c_F0 C Ts Pstar (Fp:real^2->real^1)) (&110 * exp Ts) e`; `ns_momCp (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) e`; `ns_momCp (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) (&110 * exp Ts) e`; `p410c_cC C Ts Pstar`; `inv(&1 + e pow 2)`; `&110 * (C * Pstar) pow 10`; `(y1:real->real) e`; `(y2:real->real) e`; `(y3:real->real) e`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 3 1)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 4 1)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 5 1)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 3 2)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 4 2)`; `real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 5 2)`]
                 NS_T46P410C_ALG_C) THEN
    (ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  MP_TAC(SPECL [`Pstar:real`; `&110 * (C * Pstar) pow 10`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`;
                `e:real`] NS_T46P410C_REFMOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    UNDISCH_TAC `&0 < &110 * (C * Pstar) pow 10` THEN REAL_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "R")] THEN
  REMOVE_THEN "M" (fun m -> REMOVE_THEN "I" (fun i -> REMOVE_THEN "J" (fun j ->
  REMOVE_THEN "S" (fun s -> REMOVE_THEN "C" (fun c -> REMOVE_THEN "R" (fun r ->
  REWRITE_TAC[m; i; j; s; c; r])))))));;

(* The layout facts for Xh = XR e^-5 used in the assembly.                     *)
let NS_T46P410C_XH_BOUNDS = prove
 (`!Ts XR. &0 < Ts /\ &110 * exp Ts <= XR / &4000
     ==> &0 < XR /\ &110 * &2000 <= XR /\ &110 <= p410c_Y0 * XR /\
         &111 <= XR * exp(--(&5)) /\ XR * exp(--(&5)) <= XR /\
         XR / &400 <= (XR * exp(--(&5))) * exp(--(&1 / &10)) /\
         &110 * exp Ts <= (XR * exp(--(&5))) * exp(--(&1 / &10)) /\
         (XR * exp(--(&5))) * exp(--(&1 / &10)) <= XR * exp(--(&5))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= exp Ts` ASSUME_TAC THENL
   [MP_TAC(SPEC `Ts:real` REAL_EXP_LE_X) THEN UNDISCH_TAC `&0 < Ts` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&110 * &4000 <= XR` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&1 <= exp Ts`; `&110 * exp Ts <= XR / &4000`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `XR:real` NS_T46P410C_XH_FACTS) THEN
  ANTS_TAC THENL [UNDISCH_TAC `&110 * &4000 <= XR` THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= XR * exp(--(&5))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    UNDISCH_TAC `&110 * &4000 <= XR` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(XR * exp(--(&5))) * exp(--(&1 / &10)) <= XR * exp(--(&5))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p410c_Y0] THEN
  MAP_EVERY UNDISCH_TAC [`&110 * &4000 <= XR`; `XR / &400 <= (XR * exp(--(&5))) * exp(--(&1 / &10))`;
                         `(XR * exp(--(&5))) * exp(--(&1 / &10)) <= XR * exp(--(&5))`;
                         `&110 * exp Ts <= XR / &4000`] THEN
  REAL_ARITH_TAC);;

(* The six clauses of p410_stage3 for the repaired pair.                        *)
let NS_T46P410C_STAGE3 = prove
 (`!h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
    tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx W0 Bx0 P0 Pi0'.
     p410c_setup h Pstar ep dl B C Ts Ks Fp U V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb Pi0 W Bx
                 ((&110 * (C * Pstar) pow 10) * exp(--(&5))) /\
     p410c_setup0 h Pstar ep dl B C Ts Ks Fp U V Xe Kb Pi0 W0 Bx0
                  ((&110 * (C * Pstar) pow 10) * exp(--(&5))) /\
     &2 * (B + &2) * (&110 * exp Ts) * exp(&2 * B) <= C pow 2 /\
     &2 * B <= (&110 * (C * Pstar) pow 10) / &2000 /\
     (!e. abs e <= &1
          ==> (Pi0 has_real_derivative Pi0' e) (atreal e) /\ abs(Pi0 e) <= P0 /\ abs(Pi0' e) <= P0) /\
     &500 * (&2 * Ks * ep + tau * Kb / &200) * (&100 + &4 * P0 + &20 * Pstar pow 2) <= Pstar pow 2 /\
     &10 * (&2 * Ks * ep + tau * Kb / &200) <= Pstar /\
     (!e. abs e <= &1
          ==> a1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 1) + a2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 1) = p410c_dM C Pstar U e /\
              inv(&1 + e pow 2) * (y1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 3 1) + y2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 4 1) + y3 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2)) (&1 / &2) 5 1)) = p410c_dI C Ts Pstar Fp e /\
              inv(&1 + e pow 2) * (a1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 1 1) + a2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (sqrt(&2) * Pstar) (&3 / &5) 2 1)) = p410c_dJ C Ts Pstar Fp U e /\
              (a1 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 1,ns_bp_rhi p410c_Y0 p410c_Y1 1]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 1 2) + a2 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 2,ns_bp_rhi p410c_Y0 p410c_Y1 2]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1) (&0) 2 2)) - inv(&1 + e pow 2) pow 2 * (y1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 3 1) + y2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 4 1) + y3 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (&1 / &10) 5 1)) - inv(&1 + e pow 2) pow 2 * (y1 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 3 2) + y2 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 4 2) + y3 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (&0) 5 2)) = p410c_dS C Ts Pstar Fp U e /\
              inv(&1 + e pow 2) pow 2 * (y1 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 3 1) + y2 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 4 1) + y3 e * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (Pstar) (--(&9 / &10)) 5 1)) + inv(&1 + e pow 2) pow 2 * (y1 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 3,ns_bp_rhi p410c_Y0 p410c_Y1 3]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 3 2) + y2 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 4,ns_bp_rhi p410c_Y0 p410c_Y1 4]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 4 2) + y3 e pow 2 * real_integral (real_interval[ns_bp_rlo p410c_Y0 p410c_Y1 5,ns_bp_rhi p410c_Y0 p410c_Y1 5]) (ns_bp_ker p410c_Y0 p410c_Y1 (&1 / &2) (--(&1)) 5 2)) = p410c_dC C Ts Pstar Fp e)
     ==> p410_stage3 h Pi0 Pstar C Fp U (p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) Fp y1 y2 y3)
                     (p410c_U2 (&110 * (C * Pstar) pow 10) U a1 a2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `tau:real`; `O2:real^1->bool`; `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`; `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`] NS_T46P410C_SETUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Ts:real`; `&110 * (C * Pstar) pow 10`] NS_T46P410C_XH_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_bp_cstrip (&0) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) SUBSET Bx /\
                (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv (Fp:real^2->real^1) X eta)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_setup h Pstar ep dl B C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe
                 tau O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3' Kb (Pi0:real->real) W Bx
                 ((&110 * (C * Pstar) pow 10) * exp(--(&5)))` THEN
    REWRITE_TAC[p410c_setup; p410c_ctx; p410c_exitV] THEN STRIP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p410_stage3] THEN REPEAT CONJ_TAC THENL
   [(* equal to the exit profile for X <= 110 *)
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46P410C_F2_LEFT THEN ASM_REWRITE_TAC[];
    (* smoothness near the closed strip *)
    EXISTS_TAC `Bx:real^2->bool` THEN ASM_REWRITE_TAC[];
    (* positivity *)
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `X <= &110` THENL
     [MP_TAC(ISPECL [`C:real`; `Ts:real`; `Pstar:real`; `&110 * (C * Pstar) pow 10`;
                     `Fp:real^2->real^1`; `U:real^2->real^1`; `y1:real->real`; `y2:real->real`;
                     `y3:real->real`; `a1:real->real`; `a2:real->real`; `vector[X; eta]:real^2`]
                    NS_T46P410C_F2_LEFT) THEN
      ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_pv] THEN
      REWRITE_TAC[GSYM ns_pv] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL ([`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `tau:real`; `O2:real^1->bool`; `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`; `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`] @ [`X:real`; `eta:real`]) NS_T46P410C_GLOBAL_PT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(X <= &110)` THEN REAL_ARITH_TAC; SIMP_TAC[]]];
    (* the relaxed cone on [110, Xh] *)
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    MP_TAC(SPECL ([`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `tau:real`; `O2:real^1->bool`; `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`; `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`] @ [`P0:real`; `Pi0':real->real`; `X:real`; `eta:real`])
                 NS_T46P410C_CONE_ALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    (* the reference pair near Xh *)
    EXISTS_TAC `&1 / &10` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_T46P410C_REF_NEAR THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--(&1 / &10)) <= X`;
      `(&110 * (C * Pstar) pow 10) / &400 <=
       ((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--(&1 / &10))`;
      `&110 * exp Ts <= ((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--(&1 / &10))`] THEN
    REAL_ARITH_TAC;
    (* the five cumulative integrals at Xh *)
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `dl:real`; `B:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `Kb:real`; `Pi0:real->real`; `W0:real^2->bool`; `Bx0:real^2->bool`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`; `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`; `eta:real`] NS_T46P410C_MOM_XH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_LE_REFL] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `p410c_dC C Ts Pstar (Fp:real^2->real^1)`)) (concl th))) THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* NS_T46P410_B7B8: (B.33)-(B.34) and Proposition B.8.                       *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410_B7B8 = prove
 (`!h Pstar (Pi0:real->real).
     &0 < h /\ h < &1 / &100 /\ &0 < Pstar /\
     (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
          smooth_map_on O (lift o Pi0 o drop))
     ==> ?ep dl. &0 < ep /\ &0 < dl /\
           !B. ?C3. &0 < C3 /\
               !C (Fp:real^2->real^1) (U:real^2->real^1).
                 C3 <= C /\ p410_exit h ep dl B C Fp U
                 ==> ?(F2:real^2->real^1) (U2:real^2->real^1).
                       p410_stage3 h Pi0 Pstar C Fp U F2 U2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the constants independent of B: Ks, Kb, P0, the repair solver, ep *)
  MP_TAC NS_T46P410C_SS_RD THEN
  DISCH_THEN(X_CHOOSE_THEN `Ks:real` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPEC `Pstar:real` NS_T46P410C_KB_EXISTS) THEN DISCH_THEN(X_CHOOSE_TAC `Kb:real`) THEN
  SUBGOAL_THEN `&0 < Kb` ASSUME_TAC THENL
   [UNDISCH_TAC `p410c_kb Pstar Kb` THEN SIMP_TAC[p410c_kb]; ALL_TAC] THEN
  MP_TAC(SPECL [`Pi0:real->real`; `O:real^1->bool`] NS_T46P410C_PI0_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:real` (X_CHOOSE_THEN `Pi0':real->real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `Pstar:real` NS_T46P410C_REP1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl0:real` (X_CHOOSE_THEN `CE:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`Ks:real`; `Kb:real`; `CE:real`; `dl0:real`; `P0:real`; `Pstar:real`]
               NS_T46P410C_CONST_EP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ep:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`ep:real`; `&1 / &100`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  (* B: B1 = |B| + 1, Ts and C3 *)
  X_GEN_TAC `B:real` THEN
  ABBREV_TAC `B1 = abs B + &1` THEN
  SUBGOAL_THEN `&0 < B1 /\ B <= B1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B1" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Ts = &40 * Ks * (B1 + &1)` THEN
  SUBGOAL_THEN `&0 < Ts` ASSUME_TAC THENL
   [EXPAND_TAC "Ts" THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < B1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`B1:real`; `Pstar:real`; `ep:real`; `Ts:real`] NS_T46P410C_CONST_C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C3:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C3:real` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`C:real`; `Fp:real^2->real^1`; `U:real^2->real^1`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `C:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the exit data with B1 and the context *)
  UNDISCH_TAC `p410_exit h ep (&1 / &100) B C (Fp:real^2->real^1) (U:real^2->real^1)` THEN
  REWRITE_TAC[NS_T46P410C_EXIT_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:real^2->bool` (X_CHOOSE_TAC `Xe:real`)) THEN
  SUBGOAL_THEN `p410c_exitV h ep (&1 / &100) B1 C (Fp:real^2->real^1) (U:real^2->real^1) V Xe`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410C_EXIT_MONO THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p410c_ctx h Pstar ep (&1 / &100) B1 C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1) V Xe`
  ASSUME_TAC THENL
   [REWRITE_TAC[p410c_ctx] THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Ts:real`; `&110 * (C * Pstar) pow 10`] NS_T46P410C_XH_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the base pair (all coefficients zero) *)
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `&1 / &100`; `B1:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `&0`; `(:real^1)`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `\e:real. &0`; `Kb:real`; `Pi0:real->real`; `O:real^1->bool`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`] NS_T46P410C_SETUP_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[NS_T46P410C_ZERO_COEF; REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W0:real^2->bool` (X_CHOOSE_TAC `Bx0:real^2->bool`)) THEN
  SUBGOAL_THEN `p410c_setup0 h Pstar ep (&1 / &100) B1 C Ts Ks (Fp:real^2->real^1) (U:real^2->real^1)
                             V Xe Kb (Pi0:real->real) W0 Bx0 ((&110 * (C * Pstar) pow 10) * exp(--(&5)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[p410c_setup0]; ALL_TAC] THEN
  (* the discrepancies and the repair *)
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `&1 / &100`; `B1:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `Kb:real`; `Pi0:real->real`; `W0:real^2->bool`; `Bx0:real^2->bool`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`] NS_T46P410C_DISC_SMOOTH) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `Od:real^1->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ep / &500 <= (&2 + Pstar) * ep /\ ep <= (&2 + Pstar) * ep /\ &0 <= (&2 + Pstar) * ep`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= Pstar * ep` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN MAP_EVERY UNDISCH_TAC [`&0 < Pstar`; `&0 < ep`] THEN
      REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < ep` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p410c_dM C Pstar (U:real^2->real^1)`; `p410c_dI C Ts Pstar (Fp:real^2->real^1)`; `p410c_dJ C Ts Pstar (Fp:real^2->real^1) (U:real^2->real^1)`; `p410c_dS C Ts Pstar (Fp:real^2->real^1) (U:real^2->real^1)`; `p410c_dC C Ts Pstar (Fp:real^2->real^1)`; `p410c_dMp C Pstar (U:real^2->real^1)`; `p410c_dIp C Ts Pstar (Fp:real^2->real^1)`; `p410c_dJp C Ts Pstar (Fp:real^2->real^1) (U:real^2->real^1)`; `p410c_dSp C Ts Pstar (Fp:real^2->real^1) (U:real^2->real^1)`; `p410c_dCp C Ts Pstar (Fp:real^2->real^1)`; `Od:real^1->bool`; `(&2 + Pstar) * ep`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL ([`h:real`; `Pstar:real`; `ep:real`; `&1 / &100`; `B1:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `Kb:real`; `Pi0:real->real`; `W0:real^2->bool`; `Bx0:real^2->bool`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`] @ [`e:real`]) NS_T46P410C_DISC_DERIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; STRIP_TAC] THEN
    MP_TAC(SPECL ([`h:real`; `Pstar:real`; `ep:real`; `&1 / &100`; `B1:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `Kb:real`; `Pi0:real->real`; `W0:real^2->bool`; `Bx0:real^2->bool`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`] @ [`e:real`]) NS_T46P410C_DB_M) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; STRIP_TAC] THEN
    MP_TAC(SPECL ([`h:real`; `Pstar:real`; `ep:real`; `&1 / &100`; `B1:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `Kb:real`; `Pi0:real->real`; `W0:real^2->bool`; `Bx0:real^2->bool`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`] @ [`e:real`]) NS_T46P410C_DB_J) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; STRIP_TAC] THEN
    MP_TAC(SPECL ([`h:real`; `Pstar:real`; `ep:real`; `&1 / &100`; `B1:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `Kb:real`; `Pi0:real->real`; `W0:real^2->bool`; `Bx0:real^2->bool`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`] @ [`e:real`]) NS_T46P410C_DB_I) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; STRIP_TAC] THEN
    MP_TAC(SPECL ([`h:real`; `Pstar:real`; `ep:real`; `&1 / &100`; `B1:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `Kb:real`; `Pi0:real->real`; `W0:real^2->bool`; `Bx0:real^2->bool`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`] @ [`e:real`]) NS_T46P410C_DB_S) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; STRIP_TAC] THEN
    MP_TAC(SPECL ([`h:real`; `Pstar:real`; `ep:real`; `&1 / &100`; `B1:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `Kb:real`; `Pi0:real->real`; `W0:real^2->bool`; `Bx0:real^2->bool`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`] @ [`e:real`]) NS_T46P410C_DB_C) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; STRIP_TAC] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `ep / &500` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `ep:real` THEN ASM_REWRITE_TAC[] THEN NO_TAC];
    ALL_TAC] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `p410c_coef (CE * ((&2 + Pstar) * ep)) O2 a1 a2 y1 y2 y3 a1' a2' y1' y2' y3'`
  ASSUME_TAC THENL
   [REWRITE_TAC[p410c_coef] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o (fun th -> MATCH_MP th (ASSUME `abs e <= &1`)) o check (fun th -> can (find_term ((=) `p410c_dC C Ts Pstar (Fp:real^2->real^1)`)) (concl th))) THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the repaired pair and its setup *)
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `&1 / &100`; `B1:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `CE * ((&2 + Pstar) * ep)`; `O2:real^1->bool`; `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`; `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`; `O:real^1->bool`; `(&110 * (C * Pstar) pow 10) * exp(--(&5))`] NS_T46P410C_SETUP_EXISTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:real^2->bool` (X_CHOOSE_TAC `Bx:real^2->bool`)) THEN
  MAP_EVERY EXISTS_TAC
   [`p410c_F2 C Ts Pstar (&110 * (C * Pstar) pow 10) (Fp:real^2->real^1) y1 y2 y3`;
    `p410c_U2 (&110 * (C * Pstar) pow 10) (U:real^2->real^1) a1 a2`] THEN
  MP_TAC(SPECL [`h:real`; `Pstar:real`; `ep:real`; `&1 / &100`; `B1:real`; `C:real`; `Ts:real`; `Ks:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `V:real^2->bool`; `Xe:real`; `CE * ((&2 + Pstar) * ep)`; `O2:real^1->bool`; `a1:real->real`; `a2:real->real`; `y1:real->real`; `y2:real->real`; `y3:real->real`; `a1':real->real`; `a2':real->real`; `y1':real->real`; `y2':real->real`; `y3':real->real`; `Kb:real`; `Pi0:real->real`; `W:real^2->bool`; `Bx:real^2->bool`; `W0:real^2->bool`; `Bx0:real^2->bool`; `P0:real`; `Pi0':real->real`] NS_T46P410C_STAGE3) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o (fun th -> MATCH_MP th (ASSUME `abs e <= &1`)) o check (fun th -> can (find_term ((=) `p410c_dC C Ts Pstar (Fp:real^2->real^1)`)) (concl th))) THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    SIMP_TAC[]]);;

