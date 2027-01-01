(* ========================================================================= *)
(* File ns_t46_l49h.ml: Proposition A.7 of the paper, NS_T46L49_A7: from     *)
(* the normalized reference profile (ns_l49_ref, Prop A.4 with Lemma A.5)    *)
(* to the outer family ns_bp_outer with the exterior form ns_l49_ext.        *)
(*   f0: header and generic helpers copied from ns_t46_asm.ml, renamed       *)
(*       from NS_BP_ to NS_T46L49H_ (proofs unchanged).                      *)
(*   f1: rescaling (rs, rsF) and the scaling of moments and cone data.      *)
(*   f2: the large-ps1 cone margin (CONE_MARGIN).                           *)
(*   f3: smooth improper parametric integrals (TAIL, TAIL2).                 *)
(*   f4-f5: the edit (cutoff chi, bumps, heat factor) and its smoothness.   *)
(*   f6-f9: the moment system and its solution by Lemma 4.7 (COEF).         *)
(*   f10: moments and smoothness of the edited profile.                     *)
(*   f11: the cone on the reference region and the transfer (CONE_XFER).   *)
(*   f12: backward formulas of the reference (REF_I, REF_SP), the edit dz    *)
(*        with Fn evaluated at eta = 0.                                      *)
(*   f13-f16: edited-region estimates (slices, integrals, a-bound, moments).*)
(*   f17-f18: the cone on the edited region (CONE_EDIT_X, CONE_EDIT).       *)
(*   f19-f22: rescaled outer clauses and the normalized facts (NORM_XR).   *)
(*   f23: the outer clauses at one XR (A7_XR) and the theorem NS_T46L49_A7. *)
(* ========================================================================= *)

needs "src/ns_t46_l49_base.ml";;
needs "src/ns_t46_l47.ml";;
needs "src/ns_t46_l49x_heat.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Copied helpers (from ns_t46_asm.ml).                                      *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49H_THICKEN = prove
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

let NS_T46L49H_CONTINUOUS_BOUNDED = prove
 (`!(f:real^M->real^N) k.
     compact k /\ f continuous_on k ==> ?B. !x. x IN k ==> norm(f x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `k:real^M->bool`] COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE]);;

let NS_T46L49H_PARTIAL_LINE_CONST = prove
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

let NS_T46L49H_HALFPLANE_OPEN = prove
 (`!c. open {w:real^2 | w$1 < c}`,
  GEN_TAC THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_T46L49H_LOCAL_PV = prove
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
    ASM_SIMP_TAC[NS_T46L49H_HALFPLANE_OPEN; IN_ELIM_THM; VECTOR_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_pv; ns_pX; ns_peta; VECTOR_2]);;

let NS_T46L49H_REAL_CONT_TAC =
  REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_DIV ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_POW) THEN REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; REAL_CONTINUOUS_ON_ID;
                  REAL_OF_NUM_EQ; ARITH_EQ];;

let NS_T46L49H_PD_MUL = prove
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

let NS_T46L49H_PD_COORD = prove
 (`!i k w. 1 <= k /\ k <= 2
           ==> drop(partial_derivative i (\y:real^2. lift(y$k)) w) = (basis i:real^2)$k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `linear (\y:real^2. lift(y$k))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LIFT_DROP]);;

let NS_T46L49H_PD_CMUL = prove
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

let NS_T46L49H_PD_SUB = prove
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

let NS_T46L49H_PETA_INTEGRANDS = prove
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
   [SIMP_TAC[NS_T46L49H_PD_COORD; ARITH; BASIS_COMPONENT; DIMINDEX_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y:real^2. lift(&2 * y$1))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `&2`; `\y:real^2. lift(y$1)`] SMOOTH_MAP_ON_LIFT_CMUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `drop(partial_derivative 2 (\y:real^2. lift(&2 * y$1)) w) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`; `&2`; `2`; `w:real^2`]
                  NS_T46L49H_PD_CMUL) THEN ASM_REWRITE_TAC[LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(&2 * y$1)`; `Fp:real^2->real^1`]
                  SMOOTH_MAP_ON_LIFT_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_peta (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))) x eta =
                &2 * x * ns_peta Fp x eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(&2 * y$1)`; `Fp:real^2->real^1`;
                   `2`; `w:real^2`] NS_T46L49H_PD_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`;
                   `\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                   `2`; `w:real^2`] NS_T46L49H_PD_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `ns_peta (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))) x eta =
                 &2 * x * ns_peta Fp x eta` THEN
    REWRITE_TAC[ns_peta; ns_pv; ns_profH] THEN ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN
    DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(drop((U:real^2->real^1) y) pow 2)`;
                   `\y. lift((y:real^2)$1 * drop((Fp:real^2->real^1) y) pow 2)`;
                   `2`; `w:real^2`] NS_T46L49H_PD_SUB) THEN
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
                     `2`; `w:real^2`] NS_T46L49H_PD_MUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`;
                   `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`; `2`; `w:real^2`] NS_T46L49H_PD_MUL) THEN
    ASM_SIMP_TAC[LIFT_DROP; SMOOTH_MAP_ON_LIFT_POW] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `drop(partial_derivative 2 (\y. lift(drop((Fp:real^2->real^1) y) pow 2)) w) =
                  &2 * drop(Fp w) * drop(partial_derivative 2 Fp w)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN
      MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`;
                     `2`; `w:real^2`] NS_T46L49H_PD_MUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ns_pv] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_peta; ns_pv; REAL_POW_2] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`;
                   `2`; `w:real^2`] NS_T46L49H_PD_MUL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let NS_T46L49H_MOM_INTEGRAND_EQ = prove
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

let NS_T46L49H_MOM_GEN = prove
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

let NS_T46L49H_SEGMENT_IN = prove
 (`!V X eta x. ns_bp_star V /\ vector[X;eta] IN V /\ &0 < X /\ &0 <= x /\ x <= X
               ==> vector[x;eta]:real^2 IN V`,
  REWRITE_TAC[ns_bp_star] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`vector[X;eta]:real^2`; `x / X`]) THEN
  ASM_SIMP_TAC[VECTOR_2; IN_REAL_INTERVAL; REAL_LE_DIV; REAL_LT_IMP_LE;
               REAL_LE_LDIV_EQ; REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_MUL_LID]);;

let NS_T46L49H_MOM_SMOOTH_DETA = prove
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
  MP_TAC(SPECL [`Fp:real^2->real^1`; `U:real^2->real^1`] NS_T46L49H_MOM_INTEGRAND_EQ) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `ns_momM (U:real^2->real^1)`]
                NS_T46L49H_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                 `ns_momI (Fp:real^2->real^1)`] NS_T46L49H_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `\y. lift(drop((U:real^2->real^1) y) * &2 * y$1 * drop((Fp:real^2->real^1) y))`;
                 `ns_momJ (Fp:real^2->real^1) (U:real^2->real^1)`] NS_T46L49H_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `\y. lift(drop((U:real^2->real^1) y) pow 2 - y$1 * drop((Fp:real^2->real^1) y) pow 2)`;
                 `ns_momS (Fp:real^2->real^1) (U:real^2->real^1)`] NS_T46L49H_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`;
                 `ns_momCp (Fp:real^2->real^1)`] NS_T46L49H_MOM_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `x:real`; `eta:real`]
                NS_T46L49H_PETA_INTEGRANDS) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49H_SEGMENT_IN THEN
     EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[];
     SIMP_TAC[]]));;

let NS_T46L49H_HALFLINE_SPLIT = prove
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

let NS_T46L49H_HALFLINE_EQ = prove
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

let NS_T46L49H_GEN_INTEGRALS_TAC (asl,w as gl) =
  let is_int t = is_comb t &&
                 (try fst(dest_const(fst(strip_comb t))) = "real_integral" with Failure _ -> false) &&
                 length(snd(strip_comb t)) = 2 in
  let ints = find_terms is_int w in
  let ints = itlist (fun t acc -> if exists (aconv t) acc then acc else t::acc) ints [] in
  let ints = filter (fun t -> frees t = intersect (frees t) (frees w)) ints in
  (MAP_EVERY (fun (t,i) -> SPEC_TAC(t, mk_var("ri_" ^ string_of_int i, `:real`)))
             (zip ints (1--length ints)) THEN REPEAT GEN_TAC) gl;;

let NS_T46L49H_TAIL_GEN = prove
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
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46L49H_HALFLINE_EQ THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real->real`; `&0`; `Y1:real`] NS_T46L49H_HALFLINE_SPLIT) THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `f real_integrable_on {x:real | Y1 <= x} /\
                real_integral {x | Y1 <= x} f = real_integral {x | Y1 <= x} g`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  ASM_CASES_TAC `X <= Y1` THENL
   [MP_TAC(ISPECL [`f:real->real`; `X:real`; `Y1:real`] NS_T46L49H_HALFLINE_SPLIT) THEN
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
  MP_TAC(ISPECL [`g:real->real`; `&0`; `X:real`] NS_T46L49H_HALFLINE_SPLIT) THEN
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
  NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC);;

let NS_T46L49H_SMOOTH_LOCAL = prove
 (`!s (f:real^M->real^N).
     open s /\ (!x. x IN s ==> ?t. open t /\ x IN t /\ t SUBSET s /\ smooth_map_on t f)
     ==> smooth_map_on s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[smooth_map_on]);;

let NS_T46L49H_LIFT_COMP_SMOOTH = prove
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

let NS_T46L49H_INTEGRANDS_INTEGRABLE = prove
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
      REWRITE_TAC[ns_profH] THEN NS_T46L49H_REAL_CONT_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
  EXISTS_TAC `\x. ns_pv (U:real^2->real^1) x eta pow 2 - x * ns_pv (Fp:real^2->real^1) x eta pow 2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[NSMF_PROFE_SQ] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_T46L49H_REAL_CONT_TAC]);;

let NS_T46L49H_LOCAL_MOMENT_FORM = prove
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
    ASM_SIMP_TAC[NS_T46L49H_HALFPLANE_OPEN; IN_ELIM_THM; VECTOR_2; ns_bp_mmap];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. w$1 < c ==> ns_bp_press Pax F1 w = ns_bp_press Pax F2 w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_press] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_bp_press Pax (F1:real^2->real^1)`; `ns_bp_press Pax (F2:real^2->real^1)`;
                 `c:real`; `X:real`; `eta:real`] NS_T46L49H_LOCAL_PV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`F1:real^2->real^1`; `F2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_T46L49H_LOCAL_PV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_T46L49H_LOCAL_PV) THEN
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

let NS_T46L49H_VECTOR2_ADD_BASIS2 = prove
 (`!X eta t. vector[X;eta] + t % basis 2 = vector[X; eta + t]:real^2`,
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
           BASIS_COMPONENT; VECTOR_2; ARITH] THEN REAL_ARITH_TAC);;

let NS_T46L49H_DETA_ZERO = prove
 (`!(m:real->real->real) X eta d.
     ns_bp_mmap m differentiable (at (vector[X;eta])) /\ &0 < d /\
     (!e. abs(e - eta) < d ==> m X e = &0)
     ==> ns_bp_deta m X eta = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_deta] THEN
  MP_TAC(ISPECL [`2`; `ns_bp_mmap (m:real->real->real)`; `vector[X;eta]:real^2`; `d:real`]
                NS_T46L49H_PARTIAL_LINE_CONST) THEN
  ASM_REWRITE_TAC[NS_T46L49H_VECTOR2_ADD_BASIS2] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_mmap; VECTOR_2] THEN AP_TERM_TAC THEN
    MP_TAC(SPEC `eta + t` (ASSUME `!e. abs(e - eta) < d ==> (m:real->real->real) X e = &0`)) THEN
    MP_TAC(SPEC `eta:real` (ASSUME `!e. abs(e - eta) < d ==> (m:real->real->real) X e = &0`)) THEN
    REWRITE_TAC[REAL_SUB_REFL; REAL_ABS_0; REAL_ARITH `(eta + t) - eta = t`] THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[DROP_VEC]]);;

let NS_T46L49H_SL_ADD = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L49H_SL_SUB = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_SUB) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L49H_SL_MUL = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L49H_SL_NEG = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L49H_SL_POW = prove
 (`!s (f:real^M->real) n. open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `n:num`] SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L49H_SL_DIV = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
     (!x. x IN s ==> ~(g x = &0))
     ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_DIV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46L49H_SL_EXP = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(exp(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_EXP) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L49H_SL_CONST = prove
 (`!s c. smooth_map_on s (\x:real^M. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_T46L49H_SL_COORD = prove
 (`!s k. open s ==> smooth_map_on s (\x:real^M. lift(x$k))`,
  REWRITE_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;

let NS_T46L49H_SL_DROP = prove
 (`!s (f:real^M->real^1). smooth_map_on s f ==> smooth_map_on s (\x. lift(drop(f x)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_T46L49H_SL_SQRT = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_SQRT) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46L49H_SMOOTH_VECTOR2 = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. vector[f x; g x]:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. vector[f x; g x]:real^2`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2]);;

let NS_T46L49H_SL_LOG = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(log(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_LOG) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46L49H_SMOOTH_UNION = prove
 (`!s t (f:real^M->real^N).
     open s /\ open t /\ smooth_map_on s f /\ smooth_map_on t f
     ==> smooth_map_on (s UNION t) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49H_SMOOTH_LOCAL THEN
  ASM_SIMP_TAC[OPEN_UNION; IN_UNION] THEN X_GEN_TAC `x:real^M` THEN STRIP_TAC THENL
   [EXISTS_TAC `s:real^M->bool`; EXISTS_TAC `t:real^M->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_UNION]);;

let NS_T46L49H_RPOW_NEG_ANTI = prove
 (`!x y m. &0 < x /\ x <= y ==> y rpow (--(&m)) <= x rpow (--(&m))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_LE2 THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POS]);;

let NS_T46L49H_PD_BOX_AGREE = prove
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

let NS_T46L49H_IN_BOX2 = prove
 (`!a1 a2 b1 b2 (y:real^2).
     y IN interval[vector[a1;a2],vector[b1;b2]] <=>
     a1 <= y$1 /\ y$1 <= b1 /\ a2 <= y$2 /\ y$2 <= b2`,
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN CONV_TAC TAUT);;

let NS_T46L49H_MOM_AGREE_OPEN0 = prove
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

let NS_T46L49H_DETA_AGREE_RIGHT = prove
 (`!(m1:real->real->real) m2 V X eta c.
     open V /\ vector[X;eta] IN V /\
     smooth_map_on V (ns_bp_mmap m1) /\ smooth_map_on V (ns_bp_mmap m2) /\
     c <= X /\ abs eta <= &1 /\ (!x e. c <= x /\ abs e <= &1 ==> m1 x e = m2 x e)
     ==> ns_bp_deta m1 X eta = ns_bp_deta m2 X eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_deta] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_T46L49H_PD_BOX_AGREE THEN
  MAP_EVERY EXISTS_TAC [`vector[X; -- &1]:real^2`; `vector[X + &1; &1]:real^2`] THEN
  ASM_REWRITE_TAC[NS_T46L49H_IN_BOX2; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THENL
   [X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN REWRITE_TAC[ns_bp_mmap] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[]]);;

let NS_T46L49H_CUTOFF_LE1 = prove
 (`!t. cutoff_flat t <= &1`,
  GEN_TAC THEN REWRITE_TAC[cutoff_flat] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_POS] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_NEG_LE0] THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49H_BUMP_PROPS = prove
 (`!a b x. &0 <= ns_bp_bump a b x /\ ns_bp_bump a b x <= &1 /\
           (x <= a \/ b <= x ==> ns_bp_bump a b x = &0) /\
           (a < x /\ x < b ==> &0 < ns_bp_bump a b x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_bump] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[CUTOFF_FLAT_POS_LE];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[CUTOFF_FLAT_POS_LE; NS_T46L49H_CUTOFF_LE1];
    DISCH_TAC THEN REWRITE_TAC[REAL_ENTIRE] THEN
    FIRST_X_ASSUM DISJ_CASES_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
    MATCH_MP_TAC CUTOFF_FLAT_ZERO THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[CUTOFF_FLAT_POS_LT] THEN
    ASM_REAL_ARITH_TAC]);;

let NS_T46L49H_SL_CUTOFF = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(cutoff_flat(f x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. lift(cutoff_flat(f x))) =
                (lift o cutoff_flat o drop) o (\x. lift(f x))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; CUTOFF_FLAT_SMOOTH]);;

let NS_T46L49H_SL_BUMP = prove
 (`!s a b (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(ns_bp_bump a b (f x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_bump] THEN MATCH_MP_TAC NS_T46L49H_SL_MUL THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46L49H_SL_CUTOFF THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49H_SL_SUB THEN ASM_REWRITE_TAC[NS_T46L49H_SL_CONST]);;

let NS_T46L49H_SL_RPOW = prove
 (`!s (f:real^M->real) p. open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(f x rpow p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `p:real`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46L49H_PD1_REAL = prove
 (`!g g' t. (g has_real_derivative g') (atreal t)
            ==> partial_derivative 1 (\x:real^1. lift(g(drop x))) (lift t) = lift g'`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[HAS_REAL_FRECHET_DERIVATIVE_AT]) THEN
  REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP; DROP_BASIS] THEN
  REAL_ARITH_TAC);;

let NS_T46L49H_SMOOTH1_DERIV = prove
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
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP NS_T46L49H_PD1_REAL) THEN ASM_REWRITE_TAC[LIFT_DROP];
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[OPEN_UNIV]]);;

let NS_T46L49H_PETA_LINE = prove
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

let NS_T46L49H_DETA_DIFF = prove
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

let NS_T46L49H_R1_DERIV = prove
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
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46L49H_PD1_REAL) THEN
  BETA_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
  MP_TAC(ISPECL [`1`; `j:num`; `c:real^1->real^N`; `lift t`] PARTIAL_DERIVATIVE_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_EQ] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

let NS_T46L49H_R1_VEC3 = prove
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

let NS_T46L49H_R1_VEC3_SMOOTH = prove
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

let NS_T46L49H_PX_LINE = prove
 (`!V (G:real^2->real^1) X eta h h' r.
     open V /\ smooth_map_on V G /\ vector[X;eta] IN V /\ &0 < r /\
     (!t. abs(t - X) < r ==> ns_pv G t eta = h t) /\ (h has_real_derivative h') (atreal X)
     ==> ns_pX G X eta = h'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\t. ns_pv (G:real^2->real^1) t eta`; `X:real`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`h:real->real`; `r:real`] THEN ASM_SIMP_TAC[]]);;


(* ========================================================================= *)
(* Fragment f1: rescaling of profile pairs (paper Prop A.7 proof, "I = XR^  *)
(* (3/2) I^, J = XR^(3/2) J^, M = XR M^, S = XR S^; insertion in the        *)
(* identities for Qs, Ns cancels every XR-factor").  For XR > 0 the pair    *)
(* (rsF XR G, rs XR U) is (G(X/XR, eta) / sqrt XR, U(X/XR, eta)); E is      *)
(* invariant, a and bs are invariant, ps1m and ps2m are multiplied by XR.   *)
(* ========================================================================= *)

let ns_l49h_rs = new_definition
 `ns_l49h_rs XR (G:real^2->real^1) = \w:real^2. G(vector[w$1 / XR; w$2])`;;

let ns_l49h_rsF = new_definition
 `ns_l49h_rsF XR (G:real^2->real^1) =
    \w:real^2. inv(sqrt XR) % G(vector[w$1 / XR; w$2])`;;

let NS_T46L49H_HAS_REAL_INTEGRAL_SCALE = prove
 (`!f:real->real i s c.
     (f has_real_integral i) s /\ &0 < c
     ==> ((\x. f(x / c)) has_real_integral (c * i)) (IMAGE (\x. c * x) s)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[has_real_integral]) THEN
  REWRITE_TAC[has_real_integral] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`inv c:real`; `vec 0:real^1`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_AFFINITY)) THEN
  ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ; DIMINDEX_1; REAL_POW_1;
               REAL_ABS_INV; REAL_INV_INV; VECTOR_MUL_RZERO; VECTOR_NEG_0;
               VECTOR_ADD_RID; REAL_ARITH `&0 < c ==> abs c = c`] THEN
  SUBGOAL_THEN `(\x. (lift o f o drop) (inv c % x)) = lift o (\x. f (x / c)) o drop`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_DEF; DROP_CMUL] THEN
    REWRITE_TAC[real_div; REAL_MUL_SYM];
    REWRITE_TAC[GSYM LIFT_CMUL; GSYM IMAGE_o; o_DEF]]);;
let NS_T46L49H_IMAGE_SCALE_IVL = prove
 (`!c b. &0 < c /\ &0 <= b
         ==> IMAGE (\x. c * x) (real_interval[&0,b]) = real_interval[&0,c * b]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IMAGE_STRETCH_REAL_INTERVAL] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_INTERVAL_EQ_EMPTY; REAL_MUL_RZERO;
               REAL_ARITH `&0 <= b ==> ~(b < &0)`]);;

let NS_T46L49H_IMAGE_SCALE_HALF = prove
 (`!c. &0 < c ==> IMAGE (\x. c * x) {x | &0 <= x} = {x | &0 <= x}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:real` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    DISCH_TAC THEN EXISTS_TAC `y / c` THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_DIV_LMUL; REAL_LT_IMP_NZ]]);;

let NS_T46L49H_INTEGRAL_SCALE_IVL = prove
 (`!f:real->real c X.
     &0 < c /\ &0 <= X /\ f real_integrable_on real_interval[&0,X / c]
     ==> (\x. f(x / c)) real_integrable_on real_interval[&0,X] /\
         real_integral (real_interval[&0,X]) (\x. f(x / c)) =
         c * real_integral (real_interval[&0,X / c]) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_INTEGRABLE_INTEGRAL) THEN
  DISCH_THEN(MP_TAC o SPEC `c:real` o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] NS_T46L49H_HAS_REAL_INTEGRAL_SCALE)) THEN
  ASM_SIMP_TAC[NS_T46L49H_IMAGE_SCALE_IVL; REAL_LE_DIV; REAL_LT_IMP_LE;
               REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[real_integrable_on];
    MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]]);;

let NS_T46L49H_INTEGRAL_SCALE_HALF = prove
 (`!f:real->real c.
     &0 < c /\ f real_integrable_on {x | &0 <= x}
     ==> (\x. f(x / c)) real_integrable_on {x | &0 <= x} /\
         real_integral {x | &0 <= x} (\x. f(x / c)) =
         c * real_integral {x | &0 <= x} f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_INTEGRABLE_INTEGRAL) THEN
  DISCH_THEN(MP_TAC o SPEC `c:real` o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] NS_T46L49H_HAS_REAL_INTEGRAL_SCALE)) THEN
  ASM_SIMP_TAC[NS_T46L49H_IMAGE_SCALE_HALF] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[real_integrable_on];
    MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]]);;
let NS_T46L49H_SCALE_LINEAR = prove
 (`!XR. linear (\w:real^2. vector[w$1 / XR; w$2]:real^2)`,
  GEN_TAC THEN REWRITE_TAC[linear; CART_EQ; FORALL_2; DIMINDEX_2; VECTOR_2;
    VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

let NS_T46L49H_PD_RS = prove
 (`!(g:real^2->real^1) XR X eta.
     ~(XR = &0) /\ g differentiable (at (vector[X / XR; eta]))
     ==> partial_derivative 1 (\w:real^2. g(vector[w$1 / XR; w$2])) (vector[X;eta]) =
         inv XR % partial_derivative 1 g (vector[X / XR; eta]) /\
         partial_derivative 2 (\w:real^2. g(vector[w$1 / XR; w$2])) (vector[X;eta]) =
         partial_derivative 2 g (vector[X / XR; eta])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^2. g(vector[w$1 / XR; w$2]:real^2)):real^2->real^1 =
                g o (\w:real^2. vector[w$1 / XR; w$2]:real^2)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^2. vector[w$1 / XR; w$2]:real^2) differentiable
                (at (vector[X;eta]:real^2))` ASSUME_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN
    REWRITE_TAC[NS_T46L49H_SCALE_LINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^2. vector[w$1 / XR; w$2]:real^2) (vector[X;eta]) =
                vector[X / XR; eta]` ASSUME_TAC THENL
   [REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:real^2->real^1) differentiable (at ((\w:real^2. vector[w$1 / XR; w$2]:real^2)
                                      (vector[X;eta])))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; NS_T46L49H_SCALE_LINEAR] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
  SUBGOAL_THEN `vector[&1 / XR; &0]:real^2 = inv XR % basis 1 /\
                vector[&0 / XR; &1]:real^2 = basis 2`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [SIMP_TAC[CART_EQ; FORALL_2; DIMINDEX_2; VECTOR_2; VECTOR_MUL_COMPONENT;
                BASIS_COMPONENT; ARITH] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[partial_derivative] THEN
  ASM_MESON_TAC[LINEAR_FRECHET_DERIVATIVE; LINEAR_CMUL]);;

let NS_T46L49H_RS_PV = prove
 (`!XR (G:real^2->real^1) (U:real^2->real^1) X eta.
     ns_pv (ns_l49h_rs XR U) X eta = ns_pv U (X / XR) eta /\
     ns_pv (ns_l49h_rsF XR G) X eta = ns_pv G (X / XR) eta / sqrt XR`,
  REWRITE_TAC[ns_l49h_rs; ns_l49h_rsF; ns_pv; VECTOR_2; DROP_CMUL] THEN
  REWRITE_TAC[real_div; REAL_MUL_SYM]);;

let NS_T46L49H_SQRT_SCALE = prove
 (`!XR X. &0 < XR
          ==> sqrt(&2 * X) / sqrt XR = sqrt(&2 * (X / XR)) /\
              &2 * X * inv(sqrt XR) = sqrt XR * (&2 * (X / XR))`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[GSYM SQRT_DIV] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < sqrt XR /\ sqrt XR pow 2 = XR` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
    ABBREV_TAC `s = sqrt XR` THEN
    UNDISCH_TAC `s pow 2 = XR` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD]);;

let NS_T46L49H_RS_EH = prove
 (`!XR (G:real^2->real^1) X eta.
     &0 < XR
     ==> ns_profE (ns_l49h_rsF XR G) X eta = ns_profE G (X / XR) eta /\
         ns_profH (ns_l49h_rsF XR G) X eta = sqrt XR * ns_profH G (X / XR) eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_profE; ns_profH; NS_T46L49H_RS_PV] THENL
   [ASM_SIMP_TAC[GSYM NS_T46L49H_SQRT_SCALE] THEN REWRITE_TAC[real_div] THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < sqrt XR /\ sqrt XR pow 2 = XR` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
    ABBREV_TAC `s = sqrt XR` THEN
    UNDISCH_TAC `s pow 2 = XR` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD]);;

let NS_T46L49H_RS_DIFF = prove
 (`!(g:real^2->real^1) XR X eta.
     g differentiable (at (vector[X / XR; eta]))
     ==> (\w:real^2. g(vector[w$1 / XR; w$2])) differentiable (at (vector[X;eta]))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^2. (g:real^2->real^1)(vector[w$1 / XR; w$2]:real^2)) =
                g o (\w:real^2. vector[w$1 / XR; w$2]:real^2)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
  SIMP_TAC[DIFFERENTIABLE_LINEAR; NS_T46L49H_SCALE_LINEAR] THEN
  ASM_REWRITE_TAC[VECTOR_2]);;

let NS_T46L49H_RS_PD = prove
 (`!XR (U:real^2->real^1) X eta.
     ~(XR = &0) /\ U differentiable (at (vector[X / XR; eta]))
     ==> ns_pX (ns_l49h_rs XR U) X eta = ns_pX U (X / XR) eta / XR /\
         ns_peta (ns_l49h_rs XR U) X eta = ns_peta U (X / XR) eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pX; ns_peta; ns_l49h_rs] THEN
  ASM_SIMP_TAC[NS_T46L49H_PD_RS; DROP_CMUL] THEN
  REWRITE_TAC[real_div; REAL_MUL_SYM]);;

let NS_T46L49H_RSF_PD = prove
 (`!XR (G:real^2->real^1) X eta.
     &0 < XR /\ G differentiable (at (vector[X / XR; eta]))
     ==> ns_pX (ns_l49h_rsF XR G) X eta = ns_pX G (X / XR) eta / (XR * sqrt XR) /\
         ns_peta (ns_l49h_rsF XR G) X eta = ns_peta G (X / XR) eta / sqrt XR`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(XR = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_pX; ns_peta; ns_l49h_rsF] THEN
  MP_TAC(ISPECL [`G:real^2->real^1`; `XR:real`; `X:real`; `eta:real`]
    NS_T46L49H_RS_DIFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CMUL; NS_T46L49H_PD_RS; DROP_CMUL] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

let ns_l49h_int5 = new_definition
 `ns_l49h_int5 (G:real^2->real^1) (U:real^2->real^1) x eta <=>
    (\t. ns_pv U t eta) real_integrable_on real_interval[&0,x] /\
    (\t. ns_profH G t eta) real_integrable_on real_interval[&0,x] /\
    (\t. ns_pv U t eta * ns_profH G t eta) real_integrable_on real_interval[&0,x] /\
    (\t. ns_pv U t eta pow 2 - ns_profE G t eta pow 2 / &2)
      real_integrable_on real_interval[&0,x] /\
    (\t. ns_pv G t eta pow 2) real_integrable_on real_interval[&0,x]`;;

let NS_T46L49H_INT_SCALE_C = prove
 (`!f:real->real c XR X.
     &0 < XR /\ &0 <= X /\ f real_integrable_on real_interval[&0,X / XR]
     ==> (\t. c * f(t / XR)) real_integrable_on real_interval[&0,X] /\
         real_integral (real_interval[&0,X]) (\t. c * f(t / XR)) =
         c * XR * real_integral (real_interval[&0,X / XR]) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `XR:real`; `X:real`] NS_T46L49H_INTEGRAL_SCALE_IVL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL; REAL_INTEGRAL_LMUL] THEN REAL_ARITH_TAC);;

let NS_T46L49H_INT_SCALE_G = prove
 (`!f g:real->real c XR X.
     &0 < XR /\ &0 <= X /\ f real_integrable_on real_interval[&0,X / XR] /\
     (!t. g t = c * f(t / XR))
     ==> g real_integrable_on real_interval[&0,X] /\
         real_integral (real_interval[&0,X]) g =
         c * XR * real_integral (real_interval[&0,X / XR]) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `g = (\t. c * (f:real->real)(t / XR))` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49H_INT_SCALE_C THEN ASM_REWRITE_TAC[]);;

let NS_T46L49H_SQ_TAC =
  TRY REAL_ARITH_TAC THEN
  MP_TAC(ASSUME `&0 < sqrt XR`) THEN MP_TAC(ASSUME `sqrt XR pow 2 = XR`) THEN
  SPEC_TAC(`sqrt XR`,`s:real`) THEN GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC REAL_FIELD;;

let NS_T46L49H_RS_MOM = prove
 (`!XR (G:real^2->real^1) (U:real^2->real^1) X eta.
     &0 < XR /\ &0 <= X /\ ns_l49h_int5 G U (X / XR) eta
     ==> ns_l49h_int5 (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta /\
         ns_momM (ns_l49h_rs XR U) X eta = XR * ns_momM U (X / XR) eta /\
         ns_momI (ns_l49h_rsF XR G) X eta = XR * sqrt XR * ns_momI G (X / XR) eta /\
         ns_momJ (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta =
           XR * sqrt XR * ns_momJ G U (X / XR) eta /\
         ns_momS (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta =
           XR * ns_momS G U (X / XR) eta /\
         ns_momCp (ns_l49h_rsF XR G) X eta = ns_momCp G (X / XR) eta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49h_int5] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt XR /\ sqrt XR pow 2 = XR` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. ns_pv (U:real^2->real^1) t eta`;
                 `\t. ns_pv (ns_l49h_rs XR (U:real^2->real^1)) t eta`;
                 `&1`; `XR:real`; `X:real`] NS_T46L49H_INT_SCALE_G) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN
    REWRITE_TAC[NS_T46L49H_RS_PV] THEN NS_T46L49H_SQ_TAC;
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`\t. ns_profH (G:real^2->real^1) t eta`;
                 `\t. ns_profH (ns_l49h_rsF XR (G:real^2->real^1)) t eta`;
                 `sqrt XR`; `XR:real`; `X:real`] NS_T46L49H_INT_SCALE_G) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN
    ASM_SIMP_TAC[NS_T46L49H_RS_PV; NS_T46L49H_RS_EH];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`\t. ns_pv (U:real^2->real^1) t eta * ns_profH (G:real^2->real^1) t eta`;
                 `\t. ns_pv (ns_l49h_rs XR (U:real^2->real^1)) t eta *
                      ns_profH (ns_l49h_rsF XR (G:real^2->real^1)) t eta`;
                 `sqrt XR`; `XR:real`; `X:real`] NS_T46L49H_INT_SCALE_G) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN
    ASM_SIMP_TAC[NS_T46L49H_RS_PV; NS_T46L49H_RS_EH] THEN NS_T46L49H_SQ_TAC;
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`\t. ns_pv (U:real^2->real^1) t eta pow 2 -
                      ns_profE (G:real^2->real^1) t eta pow 2 / &2`;
                 `\t. ns_pv (ns_l49h_rs XR (U:real^2->real^1)) t eta pow 2 -
                      ns_profE (ns_l49h_rsF XR (G:real^2->real^1)) t eta pow 2 / &2`;
                 `&1`; `XR:real`; `X:real`] NS_T46L49H_INT_SCALE_G) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN
    ASM_SIMP_TAC[NS_T46L49H_RS_PV; NS_T46L49H_RS_EH] THEN NS_T46L49H_SQ_TAC;
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`\t. ns_pv (G:real^2->real^1) t eta pow 2`;
                 `\t. ns_pv (ns_l49h_rsF XR (G:real^2->real^1)) t eta pow 2`;
                 `inv XR`; `XR:real`; `X:real`] NS_T46L49H_INT_SCALE_G) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN
    REWRITE_TAC[NS_T46L49H_RS_PV] THEN NS_T46L49H_SQ_TAC;
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
  UNDISCH_TAC `&0 < XR` THEN CONV_TAC REAL_FIELD);;

let NS_T46L49H_RS_LOCAL = prove
 (`!(f:real^2->real^1) (g:real^2->real^1) XR X eta W.
     ~(XR = &0) /\ open W /\ vector[X;eta] IN W /\
     (!w. w IN W ==> f w = g(vector[w$1 / XR; w$2])) /\
     g differentiable (at (vector[X / XR; eta]))
     ==> ns_pv f X eta = ns_pv g (X / XR) eta /\
         ns_pX f X eta = ns_pX g (X / XR) eta / XR /\
         ns_peta f X eta = ns_peta g (X / XR) eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (f:real^2->real^1) (vector[X;eta]) =
                    partial_derivative i (\w:real^2. (g:real^2->real^1)(vector[w$1 / XR; w$2]))
                                       (vector[X;eta])`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_pv; ns_pX; ns_peta; NS_T46L49H_PD_RS; DROP_CMUL; VECTOR_2] THEN
  REWRITE_TAC[real_div; REAL_MUL_SYM]);;

let NS_T46L49H_RS_DETA = prove
 (`!(m:real->real->real) (mh:real->real->real) c XR X eta W.
     ~(XR = &0) /\ open W /\ vector[X;eta] IN W /\
     (!w:real^2. w IN W ==> m (w$1) (w$2) = c * mh (w$1 / XR) (w$2)) /\
     ns_bp_mmap mh differentiable (at (vector[X / XR; eta]))
     ==> ns_bp_deta m X eta = c * ns_bp_deta mh (X / XR) eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_mmap (m:real->real->real)`;
                 `\v:real^2. c % ns_bp_mmap (mh:real->real->real) v`;
                 `XR:real`; `X:real`; `eta:real`; `W:real^2->bool`]
         NS_T46L49H_RS_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ns_bp_mmap; VECTOR_2; GSYM LIFT_CMUL] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_peta; ns_bp_deta] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CMUL; DROP_CMUL; ETA_AX]);;

let NS_T46L49H_OPEN_STRIP = prove
 (`!a r. open {w:real^2 | a < w$1 /\ abs(w$2) < r}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{w:real^2 | a < w$1 /\ abs(w$2) < r} =
                {w | w$1 > a} INTER ({w | w$2 < r} INTER {w | w$2 > --r})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

let NS_T46L49H_RS_CONEQ = prove
 (`!h (Pi0:real->real) XR (G:real^2->real^1) (U:real^2->real^1) X eta r.
     &0 < XR /\ &0 < X /\ abs eta < r /\
     (!x e. &0 <= x /\ abs e < r ==> ns_l49h_int5 G U x e) /\
     G differentiable (at (vector[X / XR; eta])) /\
     U differentiable (at (vector[X / XR; eta])) /\
     ns_bp_mmap (ns_momM U) differentiable (at (vector[X / XR; eta])) /\
     ns_bp_mmap (ns_momI G) differentiable (at (vector[X / XR; eta])) /\
     ns_bp_mmap (ns_momJ G U) differentiable (at (vector[X / XR; eta])) /\
     ns_bp_mmap (ns_momS G U) differentiable (at (vector[X / XR; eta])) /\
     ns_bp_press Pi0 G differentiable (at (vector[X / XR; eta]))
     ==> ns_profa (ns_l49h_rsF XR G) X eta = ns_profa G (X / XR) eta /\
         ns_profbs (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta =
           ns_profbs G U (X / XR) eta /\
         ns_bp_ps1m h (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta =
           XR * ns_bp_ps1m h G U (X / XR) eta /\
         ns_bp_ps2m h (ns_l49h_rsF XR G) (ns_l49h_rs XR U)
                    (ns_bp_press Pi0 (ns_l49h_rsF XR G)) X eta =
           XR * ns_bp_ps2m h G U (ns_bp_press Pi0 G) (X / XR) eta /\
         ns_bp_V0m h (ns_l49h_rs XR U) X eta = XR * ns_bp_V0m h U (X / XR) eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `W = {w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
  SUBGOAL_THEN `open (W:real^2->bool) /\ vector[X;eta] IN W` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2; NS_T46L49H_OPEN_STRIP] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. w IN W
       ==> ns_momM (ns_l49h_rs XR U) (w$1) (w$2) = XR * ns_momM U (w$1 / XR) (w$2) /\
           ns_momI (ns_l49h_rsF XR G) (w$1) (w$2) =
             (XR * sqrt XR) * ns_momI G (w$1 / XR) (w$2) /\
           ns_momJ (ns_l49h_rsF XR G) (ns_l49h_rs XR U) (w$1) (w$2) =
             (XR * sqrt XR) * ns_momJ G U (w$1 / XR) (w$2) /\
           ns_momS (ns_l49h_rsF XR G) (ns_l49h_rs XR U) (w$1) (w$2) =
             XR * ns_momS G U (w$1 / XR) (w$2) /\
           ns_momCp (ns_l49h_rsF XR G) (w$1) (w$2) = ns_momCp G (w$1 / XR) (w$2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`XR:real`; `G:real^2->real^1`; `U:real^2->real^1`;
                   `(w:real^2)$1`; `(w:real^2)$2`] NS_T46L49H_RS_MOM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
      SIMP_TAC[REAL_MUL_ASSOC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(XR = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_bp_deta (ns_momM (ns_l49h_rs XR U)) X eta =
      XR * ns_bp_deta (ns_momM U) (X / XR) eta /\
    ns_bp_deta (ns_momI (ns_l49h_rsF XR G)) X eta =
      (XR * sqrt XR) * ns_bp_deta (ns_momI G) (X / XR) eta /\
    ns_bp_deta (ns_momJ (ns_l49h_rsF XR G) (ns_l49h_rs XR U)) X eta =
      (XR * sqrt XR) * ns_bp_deta (ns_momJ G U) (X / XR) eta /\
    ns_bp_deta (ns_momS (ns_l49h_rsF XR G) (ns_l49h_rs XR U)) X eta =
      XR * ns_bp_deta (ns_momS G U) (X / XR) eta`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46L49H_RS_DETA THEN
    EXISTS_TAC `W:real^2->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pv (ns_bp_press Pi0 (ns_l49h_rsF XR G)) X eta =
      ns_pv (ns_bp_press Pi0 G) (X / XR) eta /\
    ns_peta (ns_bp_press Pi0 (ns_l49h_rsF XR G)) X eta =
      ns_peta (ns_bp_press Pi0 G) (X / XR) eta`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_bp_press Pi0 (ns_l49h_rsF XR (G:real^2->real^1))`;
                   `ns_bp_press Pi0 (G:real^2->real^1)`;
                   `XR:real`; `X:real`; `eta:real`; `W:real^2->bool`]
           NS_T46L49H_RS_LOCAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
      REWRITE_TAC[ns_bp_press; VECTOR_2] THEN ASM_SIMP_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`XR:real`; `G:real^2->real^1`; `U:real^2->real^1`;
                 `X:real`; `eta:real`] NS_T46L49H_RS_MOM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`XR:real`; `G:real^2->real^1`; `X:real`; `eta:real`]
         NS_T46L49H_RSF_PD) THEN
  MP_TAC(ISPECL [`XR:real`; `U:real^2->real^1`; `X:real`; `eta:real`]
         NS_T46L49H_RS_PD) THEN
  MP_TAC(ISPECL [`XR:real`; `G:real^2->real^1`; `X:real`; `eta:real`]
         NS_T46L49H_RS_EH) THEN
  ASM_REWRITE_TAC[NS_T46L49H_RS_PV] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ns_profa; ns_profbs; ns_bp_ps1m; ns_bp_ps2m; ns_bp_Qm; ns_bp_Nm;
              ns_bp_Wm; ns_bp_V0m] THEN
  ASM_REWRITE_TAC[NS_T46L49H_RS_PV] THEN
  SUBGOAL_THEN `&0 < sqrt XR /\ sqrt XR pow 2 = XR` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ABBREV_TAC `x = X / XR` THEN
  SUBGOAL_THEN `X = XR * x` SUBST1_TAC THENL
   [EXPAND_TAC "x" THEN UNDISCH_TAC `~(XR = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  MP_TAC(ASSUME `&0 < x`) THEN MP_TAC(ASSUME `&0 < sqrt XR`) THEN
  MP_TAC(ASSUME `sqrt XR pow 2 = XR`) THEN
  SPEC_TAC(`sqrt XR`,`s:real`) THEN GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* Fragment f2: the large-ps1 cone test with margins (Lemma 4.5 (2) in the  *)
(* quantitative form needed by ns_bp_outer): for a, b, w in a bounded box   *)
(* with the margins c0 of Lemma 4.5 (2), every p beyond a threshold P0      *)
(* satisfies the relaxed cone at (a, b, p, w p) with the margin mu, in the  *)
(* three gap forms of ns_bp_outer.  With t = b / a everything is            *)
(* polynomial: Pc = p (1 - t w), Jc = p (w + t), v = a (1 + t^2) and        *)
(* 2 (Pc - v')^2 - (v' - 2) Jc^2 = p^2 ((1 + t^2) D - mu (w + t)^2)          *)
(*   - 4 p (1 - t w) v' + 2 v'^2  with v' = v + mu.                          *)
(* ========================================================================= *)

let NS_T46L49H_CONE_POINT_T = prove
 (`!a t w p mu.
     &0 < a /\ &0 < mu /\ &0 < &1 - t * w /\
     &0 < &2 + &2 * w pow 2 - a * (w + t) pow 2 /\
     mu * (w + t) pow 2 <= (&2 + &2 * w pow 2 - a * (w + t) pow 2) / &2 /\
     a * (&1 + t pow 2) + mu + &2 < p * (&1 - t * w) /\
     &8 * (&1 - t * w) * (a * (&1 + t pow 2) + mu) <
       p * (&2 + &2 * w pow 2 - a * (w + t) pow 2)
     ==> mu <= p * (&1 - t * w) - &2 /\
         mu <= ns_cone_U (p * (&1 - t * w)) (p * (w + t)) - a * (&1 + t pow 2)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `D = &2 + &2 * w pow 2 - a * (w + t) pow 2` THEN
  ABBREV_TAC `c = &1 - t * w` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= a * (&1 + t pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < p` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < p * c` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_POS_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `v + mu < u ==> mu <= u - v`) THEN
  MATCH_MP_TAC NS_CONE_SUFF THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * (p * c - (a * (&1 + t pow 2) + mu)) pow 2 -
    ((a * (&1 + t pow 2) + mu) - &2) * (p * (w + t)) pow 2 =
    p pow 2 * ((&1 + t pow 2) * D - mu * (w + t) pow 2) -
    &4 * p * c * (a * (&1 + t pow 2) + mu) +
    &2 * (a * (&1 + t pow 2) + mu) pow 2`
  MP_TAC THENL
   [EXPAND_TAC "D" THEN EXPAND_TAC "c" THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  SUBGOAL_THEN `p pow 2 * D / &2 <= p pow 2 * ((&1 + t pow 2) * D - mu * (w + t) pow 2)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN
    SUBGOAL_THEN `&0 <= t pow 2 * D` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < p * (p * D / &2 - &4 * c * (a * (&1 + t pow 2) + mu))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `a * (&1 + t pow 2) + mu` REAL_LE_POW_2) THEN
  REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC);;

let NS_T46L49H_CONE_MARGIN = prove
 (`!c0 Bd. &0 < c0
   ==> ?mu P0. &0 < mu /\ mu <= c0 /\ &0 < P0 /\
         !a b w p. c0 <= a /\ a <= Bd /\ abs b <= Bd /\ abs w <= Bd /\
                   c0 <= a - b * w /\
                   c0 <= &2 - (&2 * b * w + b pow 2 / a + (a - &2) * w pow 2) /\
                   P0 <= p
                   ==> mu <= a /\ mu <= (p + (--b / a) * (w * p)) - &2 /\
                       mu <= ns_cone_U (p + (--b / a) * (w * p)) (w * p - (--b / a) * p) -
                             (a + b pow 2 / a)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `T1 = abs Bd / c0` THEN
  ABBREV_TAC `K = abs Bd + T1` THEN
  ABBREV_TAC `mu0 = c0 / (&2 * (&1 + K pow 2))` THEN
  ABBREV_TAC `vm = abs Bd * (&1 + T1 pow 2)` THEN
  ABBREV_TAC `cm = &1 + T1 * abs Bd` THEN
  SUBGOAL_THEN `&0 <= T1` ASSUME_TAC THENL
   [EXPAND_TAC "T1" THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MP_TAC(SPEC `Bd:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= vm` ASSUME_TAC THENL
   [EXPAND_TAC "vm" THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MP_TAC(SPEC `T1:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= cm` ASSUME_TAC THENL
   [EXPAND_TAC "cm" THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 <= &1 + x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * (&1 + K pow 2)` ASSUME_TAC THENL
   [MP_TAC(SPEC `K:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < mu0` ASSUME_TAC THENL
   [EXPAND_TAC "mu0" THEN ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `mu0 <= c0 / &2 /\ mu0 * K pow 2 <= c0 / &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "mu0" THEN
    SUBGOAL_THEN `c0 / (&2 * (&1 + K pow 2)) * K pow 2 =
                  (c0 / &2) * (K pow 2 / (&1 + K pow 2)) /\
                  c0 / (&2 * (&1 + K pow 2)) = (c0 / &2) * (&1 / (&1 + K pow 2))`
    (fun th -> REWRITE_TAC[th]) THENL
     [MP_TAC(SPEC `K:real` REAL_LE_POW_2) THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x * y <= x * &1 ==> x * y <= x`) THEN
    (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_LMUL]) THEN
    MP_TAC(SPEC `K:real` REAL_LE_POW_2) THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 <= x ==> &0 < &1 + x`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`mu0:real`;
    `(vm + mu0 + &2) * (abs Bd / c0) + &8 * cm * (vm + mu0) / c0 + &1`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 <= y ==> &0 < x + y + &1`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `w:real`; `p:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < a /\ ~(a = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `t = b / a` THEN
  SUBGOAL_THEN `b = a * t` SUBST_ALL_TAC THENL
   [EXPAND_TAC "t" THEN UNDISCH_TAC `~(a = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a * t) pow 2 / a = a * t pow 2 /\ --(a * t) / a = --t /\
    &2 - (&2 * (a * t) * w + a * t pow 2 + (a - &2) * w pow 2) =
    &2 + &2 * w pow 2 - a * (w + t) pow 2 /\
    a - (a * t) * w = a * (&1 - t * w)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(a = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `abs t <= T1` ASSUME_TAC THENL
   [EXPAND_TAC "T1" THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs t * a` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `abs(a * t) <= Bd` THEN
      ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < a ==> abs a = a`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w + t) pow 2 <= K pow 2` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN EXPAND_TAC "K" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `a * (&1 + t pow 2) <= vm` ASSUME_TAC THENL
   [EXPAND_TAC "vm" THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THENL
     [MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `x <= y ==> &1 + x <= &1 + y`) THEN
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_SIMP_TAC[REAL_ABS_POS; REAL_ARITH `&0 <= x ==> abs x = x`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 - t * w <= cm` ASSUME_TAC THENL
   [EXPAND_TAC "cm" THEN
    MATCH_MP_TAC(REAL_ARITH `abs(t * w) <= x ==> &1 - t * w <= &1 + x`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 - t * w` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < a * (&1 - t * w)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_MUL_POS_LT] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abs Bd` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c0 / abs Bd <= &1 - t * w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `a * (&1 - t * w)` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p + --t * w * p = p * (&1 - t * w) /\ w * p - --t * p = p * (w + t)`
  (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `a + a * t pow 2 = a * (&1 + t pow 2)`] THEN
  SUBGOAL_THEN `&0 < T1` ASSUME_TAC THENL
   [UNDISCH_TAC `abs Bd / c0 = T1` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &8 * cm * (vm + mu0) / c0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (vm + mu0 + &2) * T1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < p` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a * (&1 + t pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 + &2 * w pow 2 - a * (w + t) pow 2` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `mu0 * (w + t) pow 2 <= (&2 + &2 * w pow 2 - a * (w + t) pow 2) / &2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `mu0 * K pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `a * (&1 + t pow 2) + mu0 + &2 < p * (&1 - t * w)` ASSUME_TAC THENL
   [SUBGOAL_THEN `vm + mu0 + &2 < p / T1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `p / T1 = p * (c0 / abs Bd)` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `abs Bd / c0 = T1` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `&0 < abs Bd` THEN UNDISCH_TAC `&0 < c0` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `p * (c0 / abs Bd) <= p * (&1 - t * w)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&8 * (&1 - t * w) * (a * (&1 + t pow 2) + mu0) <
                p * (&2 + &2 * w pow 2 - a * (w + t) pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&8 * cm * (vm + mu0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `p * c0` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `&8 * cm * (vm + mu0) / c0 < p` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `x * y * z / c = (x * y * z) / c`];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49H_CONE_POINT_T THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f3: smooth improper parametric integrals (for the moment        *)
(* discrepancies of the heat factor, paper (A.40)-(A.42)).  For g with       *)
(* abs g <= K x^(-p) on [x0, oo) (p > 0) and G smooth with G(0) = 0,         *)
(* Th q = integral over [x0, oo) of g(x) G(q / x) is C^oo for abs q < 1,     *)
(* with derivative sequence Th n q = integral of g(x) G^(n)(q / x) x^(-n),  *)
(* and abs(Th q) <= C abs q, abs(Th' q) <= C (NS_T46L49H_TAIL).  Proof:      *)
(* derivative sequence of G (SMOOTH_DSEQ), bounds on a compact interval      *)
(* (DSEQ_BOUND, LIP0), the half-line power integrals (RPOW_HALFLINE) and     *)
(* dominated differentiation (NS_HAS_REAL_DERIVATIVE_INTEGRAL_DOMINATED).    *)
(* ========================================================================= *)

let NS_T46L49H_SMOOTH_DSEQ = prove
 (`!G:real->real. smooth_map_on (:real^1) (lift o G o drop)
       ==> ?Gd:num->real->real. Gd 0 = G /\
              (!n x. (Gd n has_real_derivative Gd (SUC n) x) (atreal x)) /\
              (!n. smooth_map_on (:real^1) (lift o Gd n o drop))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!f:real->real. ?f'. smooth_map_on (:real^1) (lift o f o drop)
       ==> (!x. (f has_real_derivative f' x) (atreal x)) /\
           smooth_map_on (:real^1) (lift o f' o drop)`
  MP_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[o_DEF; NS_T46L49H_SMOOTH1_DERIV];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `D:(real->real)->real->real`) THEN
  MP_TAC(ISPECL [`G:real->real`;
                 `\(f:real->real) (n:num). (D:(real->real)->real->real) f`]
         num_RECURSION) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Gd:num->real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `Gd:num->real->real` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n. smooth_map_on (:real^1) (lift o (Gd:num->real->real) n o drop)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

let NS_T46L49H_DSEQ_BOUND = prove
 (`!(Gd:num->real->real) c.
     (!n x. (Gd n has_real_derivative Gd (SUC n) x) (atreal x))
     ==> ?M. !n z. abs z <= c ==> abs(Gd n z) <= M n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPEC `IMAGE ((Gd:num->real->real) n) (real_interval[--c,c])`
         REAL_COMPACT_IMP_BOUNDED) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_COMPACT_CONTINUOUS_IMAGE THEN
    REWRITE_TAC[REAL_COMPACT_INTERVAL; REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN EXISTS_TAC `B:real` THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49H_LIP0 = prove
 (`!(g:real->real) g' c M.
     g(&0) = &0 /\ (!x. (g has_real_derivative g' x) (atreal x)) /\
     (!z. abs z <= c ==> abs(g' z) <= M)
     ==> !z. abs z <= c ==> abs(g z) <= M * abs z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs((g:real->real) z) = abs(g(max (&0) z) - g(min (&0) z)) /\
                abs z = abs(max (&0) z - min (&0) z)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [DISJ_CASES_TAC(REAL_ARITH `&0 <= z \/ z <= &0`) THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= z ==> max (&0) z = z /\ min (&0) z = &0`;
                 REAL_ARITH `z <= &0 ==> max (&0) z = &0 /\ min (&0) z = z`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real->real`; `g':real->real`; `min (&0) z`; `max (&0) z`]
         REAL_MVT_VERY_SIMPLE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `abs((g':real->real) y) <= M` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_T46L49H_INV_SEQ_NULL = prove
 (`!a. &0 < a ==> ((\j. inv(a + &j)) ---> &0) sequentially`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\j:num. inv(&j)` THEN REWRITE_TAC[REALLIM_1_OVER_N] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &j` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < a + &j` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < x ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49H_RPOW_SEQ_NULL = prove
 (`!a s. &0 < a /\ &1 < s ==> ((\j. (a + &j) rpow (&1 - s)) ---> &0) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\j. (a + &j) rpow (&1 - s)) = (\j. inv(a + &j) rpow (s - &1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RPOW_INV] THEN GEN_TAC THEN
    REWRITE_TAC[GSYM RPOW_NEG] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sequentially`; `s - &1`; `\j:num. inv(a + &j)`] LIM_NULL_RPOW) THEN
  REWRITE_TAC[GSYM LIFT_NUM; GSYM TENDSTO_REAL] THEN
  ASM_SIMP_TAC[NS_T46L49H_INV_SEQ_NULL; REAL_SUB_LT] THEN
  REWRITE_TAC[TENDSTO_REAL; o_DEF; LIFT_NUM]);;

let NS_T46L49H_RPOW_IVL_INTEGRAL = prove
 (`!s a b. &1 < s /\ &0 < a /\ a <= b
           ==> ((\x. x rpow (--s)) has_real_integral
                ((a rpow (&1 - s) - b rpow (&1 - s)) / (s - &1))) (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. --(x rpow (&1 - s)) / (s - &1)`; `\x:real. x rpow (--s)`;
                 `a:real`; `b:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`x:real`; `&1 - s`] HAS_REAL_DERIVATIVE_RPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_REAL_DERIVATIVE_NEG) THEN
    DISCH_THEN(MP_TAC o SPEC `inv(s - &1)` o MATCH_MP HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_ARITH `(&1 - s) - &1 = --s`] THEN
    SUBGOAL_THEN `~(s - &1 = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC]);;

let NS_T46L49H_RPOW_HALFLINE = prove
 (`!s a. &1 < s /\ &0 < a
         ==> ((\x. x rpow (--s)) has_real_integral (a rpow (&1 - s) / (s - &1)))
             {x | a <= x}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_HALFLINE_MCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LE THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `b:real` THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. real_integral (real_interval[a,a + &j]) (\x. x rpow (--s)) =
        (a rpow (&1 - s) - (a + &j) rpow (&1 - s)) / (s - &1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    MATCH_MP_TAC NS_T46L49H_RPOW_IVL_INTEGRAL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `j:num` REAL_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REALLIM_RMUL THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [REAL_ARITH `x = x - &0`] THEN
  MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC[REALLIM_CONST] THEN
  MATCH_MP_TAC NS_T46L49H_RPOW_SEQ_NULL THEN ASM_REWRITE_TAC[]);;

let NS_T46L49H_RPOW_SPLIT = prove
 (`!x p n. &0 < x ==> x rpow (--(p + &n)) = x rpow (--p) * inv(x pow n)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_NEG_ADD; RPOW_ADD; RPOW_NEG; RPOW_POW; REAL_INV_MUL]);;

let NS_T46L49H_QX_BOUND = prove
 (`!q x x0. &0 < x0 /\ x0 <= x /\ abs q < &1 ==> abs(q / x) <= inv x0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; real_div] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * inv x` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]]);;

let NS_T46L49H_TAIL_MAJ = prove
 (`!(g:real->real) (Gd:num->real->real) K p x0 M n q x.
     (!x. x0 <= x ==> abs(g x) <= K * x rpow (--p)) /\
     (!n z. abs z <= inv x0 ==> abs(Gd n z) <= M n) /\
     &0 < x0 /\ x0 <= x /\ abs q < &1
     ==> abs(g x * Gd n (q / x) * inv(x pow n)) <= K * M n * x rpow (--(p + &n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(q / x) <= inv x0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_QX_BOUND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_T46L49H_RPOW_SPLIT] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs(inv(x pow n)) = inv(x pow n)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_INV; REAL_ABS_POW] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv(x pow n)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `K * M * r * i = (K * r) * M * i`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[]);;

let NS_T46L49H_TAIL_MAJ0 = prove
 (`!(g:real->real) (Gd:num->real->real) K p x0 M q x.
     (!x. x0 <= x ==> abs(g x) <= K * x rpow (--p)) /\
     (!z. abs z <= inv x0 ==> abs(Gd 0 z) <= M * abs z) /\
     &0 < x0 /\ x0 <= x /\ abs q < &1
     ==> abs(g x * Gd 0 (q / x)) <= K * M * abs q * x rpow (--(p + &1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(q / x) <= inv x0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_QX_BOUND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `p:real`; `1`] NS_T46L49H_RPOW_SPLIT) THEN
  ASM_REWRITE_TAC[REAL_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs(Gd 0 (q / x)) <= M * abs q * inv x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `M * abs(q / x)` THEN
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; real_div;
                 REAL_LE_REFL; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `K * M * q * r * i = (K * r) * (M * q * i)`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_ABS_POS]);;

let NS_T46L49H_DERIV_CONT_ON = prove
 (`!(f:real->real) f' s. (!x. (f has_real_derivative f' x) (atreal x))
                         ==> f real_continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN ASM_MESON_TAC[]);;

let NS_T46L49H_TAIL_CONT = prove
 (`!(g:real->real) (Gd:num->real->real) x0 n q.
     &0 < x0 /\ g real_continuous_on {x | x0 <= x} /\
     (!n x. (Gd n has_real_derivative Gd (SUC n) x) (atreal x))
     ==> (\x. g x * Gd n (q / x) * inv(x pow n)) real_continuous_on {x | x0 <= x}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`\x. (Gd:num->real->real) n (q / x)`;
                 `\x:real. inv(x pow n)`; `{x:real | x0 <= x}`] REAL_CONTINUOUS_ON_MUL)) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(\x. (Gd:num->real->real) n (q / x)) = Gd n o (\x. q / x)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_DIV THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; REAL_CONTINUOUS_ON_ID; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46L49H_DERIV_CONT_ON THEN
      EXISTS_TAC `(Gd:num->real->real) (SUC n)` THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REAL_CONTINUOUS_ON_INV THEN
    SIMP_TAC[REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_ID; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_POW_NZ THEN
    ASM_REAL_ARITH_TAC]);;

let NS_T46L49H_HALF_CLOSED = prove
 (`!x0. real_closed {x | x0 <= x}`,
  GEN_TAC THEN MP_TAC(SPEC `x0:real` REAL_CLOSED_HALFSPACE_GE) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; real_ge]);;

let NS_T46L49H_TAIL_INTEG = prove
 (`!(g:real->real) (Gd:num->real->real) K p x0 M n q.
     &0 < x0 /\ &0 < p /\ g real_continuous_on {x | x0 <= x} /\
     (!x. x0 <= x ==> abs(g x) <= K * x rpow (--p)) /\
     (!n x. (Gd n has_real_derivative Gd (SUC n) x) (atreal x)) /\
     (!n z. abs z <= inv x0 ==> abs(Gd n z) <= M n) /\
     (!z. abs z <= inv x0 ==> abs(Gd 0 z) <= M 1 * abs z) /\
     abs q < &1
     ==> (\x. g x * Gd n (q / x) * inv(x pow n)) real_integrable_on {x | x0 <= x}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
  ASM_CASES_TAC `n = 0` THENL
   [EXISTS_TAC `\x. (K * M 1 * abs q) * x rpow (--(p + &1))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET THEN
      REWRITE_TAC[NS_T46L49H_HALF_CLOSED] THEN
      MATCH_MP_TAC NS_T46L49H_TAIL_CONT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN REWRITE_TAC[real_integrable_on] THEN
      EXISTS_TAC `x0 rpow (&1 - (p + &1)) / ((p + &1) - &1)` THEN
      MATCH_MP_TAC NS_T46L49H_RPOW_HALFLINE THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[real_pow; REAL_INV_1; REAL_MUL_RID; GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC NS_T46L49H_TAIL_MAJ0 THEN ASM_MESON_TAC[]];
    EXISTS_TAC `\x. (K * M (n:num)) * x rpow (--(p + &n))` THEN
    SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET THEN
      REWRITE_TAC[NS_T46L49H_HALF_CLOSED] THEN
      MATCH_MP_TAC NS_T46L49H_TAIL_CONT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN REWRITE_TAC[real_integrable_on] THEN
      EXISTS_TAC `x0 rpow (&1 - (p + &n)) / ((p + &n) - &1)` THEN
      MATCH_MP_TAC NS_T46L49H_RPOW_HALFLINE THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC NS_T46L49H_TAIL_MAJ THEN ASM_MESON_TAC[]]]);;

let NS_T46L49H_DERIV_VAL = prove
 (`!(f:real->real) d1 d2 net.
     (f has_real_derivative d1) net /\ d1 = d2 ==> (f has_real_derivative d2) net`,
  MESON_TAC[]);;

let NS_T46L49H_TAIL_DERIV_PT = prove
 (`!(g:real->real) (Gd:num->real->real) n v q.
     (!n x. (Gd n has_real_derivative Gd (SUC n) x) (atreal x)) /\ &0 < v
     ==> ((\q. g v * Gd n (q / v) * inv(v pow n)) has_real_derivative
          g v * Gd (SUC n) (q / v) * inv(v pow (SUC n))) (atreal q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`(Gd:num->real->real) (SUC n)`,`g':real->real`; `inv v:real`,`f':real`]
         (ISPECL [`\q:real. q / v`; `(Gd:num->real->real) n`]
                 HAS_REAL_DERIVATIVE_CHAIN_UNIV)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `q:real` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[real_div] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_ATREAL THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(v pow n)` o MATCH_MP HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
  DISCH_THEN(MP_TAC o SPEC `(g:real->real) v` o MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46L49H_DERIV_VAL THEN
  FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(rator(concl th))) THEN ACCEPT_TAC th ORELSE
                          (EXISTS_TAC (rand(rator(concl th))) THEN CONJ_TAC THENL
                            [ACCEPT_TAC th; ALL_TAC])) THEN
  REWRITE_TAC[real_pow; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

let NS_T46L49H_TAIL_DERIV = prove
 (`!(g:real->real) (Gd:num->real->real) K p x0 M n q.
     &0 < x0 /\ &0 < p /\ g real_continuous_on {x | x0 <= x} /\
     (!x. x0 <= x ==> abs(g x) <= K * x rpow (--p)) /\
     (!n x. (Gd n has_real_derivative Gd (SUC n) x) (atreal x)) /\
     (!n z. abs z <= inv x0 ==> abs(Gd n z) <= M n) /\
     (!z. abs z <= inv x0 ==> abs(Gd 0 z) <= M 1 * abs z) /\
     abs q < &1
     ==> ((\q. real_integral {x | x0 <= x} (\x. g x * Gd n (q / x) * inv(x pow n)))
          has_real_derivative
          real_integral {x | x0 <= x} (\x. g x * Gd (SUC n) (q / x) * inv(x pow (SUC n))))
         (atreal q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\q x. (g:real->real) x * (Gd:num->real->real) n (q / x) * inv(x pow n)`;
                 `\q x. (g:real->real) x * (Gd:num->real->real) (SUC n) (q / x) *
                        inv(x pow (SUC n))`;
                 `\x. K * (M:num->real) (SUC n) * x rpow (--(p + &(SUC n)))`;
                 `real_interval(--(&1),&1)`; `{x:real | x0 <= x}`]
         NS_HAS_REAL_DERIVATIVE_INTEGRAL_DOMINATED)) THEN
  REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IS_REALINTERVAL_INTERVAL];
      X_GEN_TAC `r:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_T46L49H_TAIL_INTEG THEN
      MAP_EVERY EXISTS_TAC [`K:real`; `p:real`; `M:num->real`] THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REPEAT(MATCH_MP_TAC REAL_INTEGRABLE_LMUL) THEN REWRITE_TAC[real_integrable_on] THEN
      EXISTS_TAC `x0 rpow (&1 - (p + &(SUC n))) / ((p + &(SUC n)) - &1)` THEN
      MATCH_MP_TAC NS_T46L49H_RPOW_HALFLINE THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `n:num` REAL_POS) THEN REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
      ASM_REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`r:real`; `v:real`] THEN
      REWRITE_TAC[IN_REAL_INTERVAL; IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC NS_T46L49H_TAIL_DERIV_PT THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`r:real`; `v:real`] THEN
      REWRITE_TAC[IN_REAL_INTERVAL; IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_T46L49H_TAIL_MAJ THEN EXISTS_TAC `x0:real` THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:real`) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `if q = &0 then &1 / &2 else &0` THEN
    COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `q IN real_interval(--(&1),&1)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN; REAL_OPEN_REAL_INTERVAL]);;

let NS_T46L49H_TAIL = prove
 (`!(g:real->real) (G:real->real) x0 p K.
     &0 < x0 /\ &0 < p /\ g real_continuous_on {x | x0 <= x} /\
     (!x. x0 <= x ==> abs(g x) <= K * x rpow (--p)) /\
     smooth_map_on (:real^1) (lift o G o drop) /\ G(&0) = &0
     ==> ?Th:num->real->real.
           (!q. abs q < &1
                ==> (\x. g x * G(q / x)) real_integrable_on {x | x0 <= x} /\
                    Th 0 q = real_integral {x | x0 <= x} (\x. g x * G(q / x))) /\
           (!n q. abs q < &1 ==> (Th n has_real_derivative Th (SUC n) q) (atreal q)) /\
           (?C. !q. abs q < &1 ==> abs(Th 0 q) <= C * abs q /\ abs(Th 1 q) <= C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_T46L49H_SMOOTH_DSEQ) THEN
  DISCH_THEN(X_CHOOSE_THEN `Gd:num->real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Gd:num->real->real`; `inv x0`] NS_T46L49H_DSEQ_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:num->real`) THEN
  SUBGOAL_THEN `!z. abs z <= inv x0 ==> abs((Gd:num->real->real) 0 z) <= M 1 * abs z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_LIP0 THEN EXISTS_TAC `(Gd:num->real->real) 1` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      X_GEN_TAC `x:real` THEN REWRITE_TAC[ONE; ETA_AX] THEN
      FIRST_ASSUM(ACCEPT_TAC o SPECL [`0`; `x:real`] o
        check (fun th -> can (find_term (fun t -> t = `SUC`)) (concl th)));
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. (\x. (g:real->real) x * (Gd:num->real->real) 0 (q / x) * inv(x pow 0)) =
                    (\x. g x * G(q / x))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; real_pow; REAL_INV_1; REAL_MUL_RID]; ALL_TAC] THEN
  EXISTS_TAC `\n:num q:real. real_integral {x | x0 <= x}
                (\x. (g:real->real) x * (Gd:num->real->real) n (q / x) * inv(x pow n))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q:real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(SPEC `q:real` th)]) THEN
    MATCH_MP_TAC NS_T46L49H_TAIL_INTEG THEN
    MAP_EVERY EXISTS_TAC [`K:real`; `p:real`; `M:num->real`] THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49H_TAIL_DERIV THEN
    MAP_EVERY EXISTS_TAC [`K:real`; `p:real`; `M:num->real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `I1 = x0 rpow (&1 - (p + &1)) / ((p + &1) - &1)` THEN
  SUBGOAL_THEN `((\x. x rpow (--(p + &1))) has_real_integral I1) {x | x0 <= x}`
  ASSUME_TAC THENL
   [EXPAND_TAC "I1" THEN MATCH_MP_TAC NS_T46L49H_RPOW_HALFLINE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `K * M 1 * I1` THEN X_GEN_TAC `q:real` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `real_integral {x | x0 <= x} (\x. (K * M 1 * abs q) * x rpow (--(p + &1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46L49H_TAIL_INTEG THEN
        MAP_EVERY EXISTS_TAC [`K:real`; `p:real`; `M:num->real`] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN ASM_MESON_TAC[real_integrable_on];
        X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        REWRITE_TAC[real_pow; REAL_INV_1; REAL_MUL_RID; GSYM REAL_MUL_ASSOC] THEN
        MATCH_MP_TAC NS_T46L49H_TAIL_MAJ0 THEN ASM_MESON_TAC[]];
      MP_TAC(ISPECL [`\x. x rpow (--(p + &1))`; `K * M 1 * abs q`; `{x:real | x0 <= x}`]
             REAL_INTEGRAL_LMUL) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
      REWRITE_TAC[REAL_LE_REFL; REAL_MUL_AC]];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `real_integral {x | x0 <= x} (\x. (K * M 1) * x rpow (--(p + &1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46L49H_TAIL_INTEG THEN
        MAP_EVERY EXISTS_TAC [`K:real`; `p:real`; `M:num->real`] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN ASM_MESON_TAC[real_integrable_on];
        X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
        MATCH_MP_TAC NS_T46L49H_TAIL_MAJ THEN ASM_MESON_TAC[]];
      MP_TAC(ISPECL [`\x. x rpow (--(p + &1))`; `K * M 1`; `{x:real | x0 <= x}`]
             REAL_INTEGRAL_LMUL) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
      REWRITE_TAC[REAL_LE_REFL; REAL_MUL_AC]]]);;


(* ========================================================================= *)
(* Fragment f4: the edited normalized profile.  Terminal factor facts        *)
(* (SIG_PROPS, FO_PROPS); the heat cutoff chi (0 for x <= e^(1/5) xt, 1 for *)
(* x >= e^(1/2) xt, linear in x so that it is smooth on all of R); the three *)
(* bumps on [2 i xc, (2 i + 1) xc], i = 1, 2, 3, inside the last hold; the  *)
(* edit dF = Fn chi (Hx(2 d / (XR x)) - 1) + sum c_i(eta) bump_i; the edited *)
(* profile ns_l49h_F = Fn + dF.  The edit vanishes for x < 2 xc, is the sum  *)
(* of bumps up to e^(1/5) xt and the heat edit beyond 7 xc (DF_REGIONS), and *)
(* is smooth on every strip abs eta < r on which Fn and c are (DF_SMOOTH).   *)
(* ========================================================================= *)

let NS_T46L49H_FLATW_POS = prove
 (`!t. &0 < t ==> &0 < ns_bp_flatw (&1) t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_flatw] THEN
  ASM_SIMP_TAC[REAL_EXP_POS_LT; REAL_ARITH `&0 < t ==> ~(t <= &0)`]);;

let NS_T46L49H_SIG_PROPS = prove
 (`!t. &0 <= ns_l49_sig t /\ ns_l49_sig t <= &1 /\
       (t <= &0 ==> ns_l49_sig t = &0) /\ (&1 <= t ==> ns_l49_sig t = &1)`,
  GEN_TAC THEN REWRITE_TAC[ns_l49_sig] THEN
  SUBGOAL_THEN `&0 <= ns_bp_flatw (&1) t /\ &0 <= ns_bp_flatw (&1) (&1 - t)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_flatw] THEN CONJ_TAC THEN COND_CASES_TAC THEN
    SIMP_TAC[REAL_LE_REFL; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bp_flatw (&1) t + ns_bp_flatw (&1) (&1 - t)` ASSUME_TAC THENL
   [DISJ_CASES_TAC(REAL_ARITH `&0 < t \/ &0 < &1 - t`) THENL
     [MP_TAC(SPEC `t:real` NS_T46L49H_FLATW_POS);
      MP_TAC(SPEC `&1 - t` NS_T46L49H_FLATW_POS)] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN ASM_REWRITE_TAC[ns_bp_flatw; real_div; REAL_MUL_LZERO];
    DISCH_TAC THEN
    SUBGOAL_THEN `ns_bp_flatw (&1) (&1 - t) = &0` SUBST1_TAC THENL
     [REWRITE_TAC[ns_bp_flatw] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ADD_RID] THEN MATCH_MP_TAC REAL_DIV_REFL THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC NS_T46L49H_FLATW_POS THEN
      ASM_REAL_ARITH_TAC]]);;

let NS_T46L49H_FO_PROPS = prove
 (`!rho y. &0 <= rho
           ==> &1 - rho <= ns_l49_fo rho y /\ ns_l49_fo rho y <= &1 /\
               (y <= &1 ==> ns_l49_fo rho y = &1 - rho) /\
               (&3 <= y ==> ns_l49_fo rho y = &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_l49_fo] THEN
  MP_TAC(SPEC `(y - &1) / &2` NS_T46L49H_SIG_PROPS) THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= rho * s ==> &1 - rho <= &1 - rho * (&1 - s)`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL];
    MATCH_MP_TAC(REAL_ARITH `&0 <= rho * (&1 - s) ==> &1 - rho * (&1 - s) <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `ns_l49_sig ((y - &1) / &2) = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `ns_l49_sig ((y - &1) / &2) = &1` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

let ns_l49h_chi = new_definition
 `ns_l49h_chi xt x =
    smooth_step((x / xt - exp(&1 / &5)) / (exp(&1 / &2) - exp(&1 / &5)))`;;

let ns_l49h_bump = new_definition
 `ns_l49h_bump xc i x = ns_bp_bump (&2 * &i * xc) ((&2 * &i + &1) * xc) x`;;

let ns_l49h_dF = new_definition
 `ns_l49h_dF (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) x eta =
    ns_pv Fn x eta * ns_l49h_chi xt x * (Hx(&2 * ns_dd eta / (XR * x)) - &1) +
    (c(lift eta))$1 * ns_l49h_bump xc 1 x + (c(lift eta))$2 * ns_l49h_bump xc 2 x +
    (c(lift eta))$3 * ns_l49h_bump xc 3 x`;;

let ns_l49h_F = new_definition
 `ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) =
    \w:real^2. lift(ns_pv Fn (w$1) (w$2) + ns_l49h_dF Hx Fn xt xc XR c (w$1) (w$2))`;;

let NS_T46L49H_EXP_ORDER = prove
 (`&7 * exp(--(&4)) < &1 /\ &1 <= exp(&1 / &5) /\ exp(&1 / &5) < exp(&1 / &2) /\
   exp(&1 / &2) < exp(&1) /\ &0 < exp(--(&4))`,
  REWRITE_TAC[REAL_EXP_MONO_LT; REAL_EXP_POS_LT] THEN
  REPEAT CONJ_TAC THEN TRY REAL_ARITH_TAC THENL
   [REWRITE_TAC[REAL_EXP_NEG] THEN
    SUBGOAL_THEN `&9 <= exp(&4)` ASSUME_TAC THENL
     [SUBGOAL_THEN `exp(&4) = exp(&2) pow 2` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&3 <= exp(&2)` MP_TAC THENL
       [MP_TAC(SPEC `&2` REAL_EXP_LE_X) THEN REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `&9 = &3 pow 2 /\ &3 pow 2 <= x ==> &9 <= x`) THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < exp(&4)` ASSUME_TAC THENL [REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPEC `&1 / &5` REAL_EXP_LE_X) THEN REAL_ARITH_TAC]);;

let NS_T46L49H_CHI_PROPS = prove
 (`!xt x. &0 < xt
          ==> &0 <= ns_l49h_chi xt x /\ ns_l49h_chi xt x <= &1 /\
              (x <= exp(&1 / &5) * xt ==> ns_l49h_chi xt x = &0) /\
              (exp(&1 / &2) * xt <= x ==> ns_l49h_chi xt x = &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_l49h_chi; SMOOTH_STEP_BOUNDS] THEN
  MP_TAC NS_T46L49H_EXP_ORDER THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < exp(&1 / &2) - exp(&1 / &5)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC SMOOTH_STEP_0 THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LZERO] THEN
    SUBGOAL_THEN `x / xt <= exp(&1 / &5)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ]; REAL_ARITH_TAC];
    MATCH_MP_TAC SMOOTH_STEP_1 THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
    SUBGOAL_THEN `exp(&1 / &2) <= x / xt` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ]; REAL_ARITH_TAC]]);;

let NS_T46L49H_LBUMP_PROPS = prove
 (`!xc i x. &0 <= ns_l49h_bump xc i x /\ ns_l49h_bump xc i x <= &1 /\
            (x <= &2 * &i * xc \/ (&2 * &i + &1) * xc <= x ==> ns_l49h_bump xc i x = &0) /\
            (&2 * &i * xc < x /\ x < (&2 * &i + &1) * xc ==> &0 < ns_l49h_bump xc i x)`,
  REWRITE_TAC[ns_l49h_bump; NS_T46L49H_BUMP_PROPS]);;

let NS_T46L49H_DF_REGIONS = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) x eta.
     &0 < xc /\ &0 < xt /\ &7 * xc <= exp(&1 / &5) * xt
     ==> (x < &2 * xc ==> ns_l49h_dF Hx Fn xt xc XR c x eta = &0) /\
         (x <= exp(&1 / &5) * xt
          ==> ns_l49h_dF Hx Fn xt xc XR c x eta =
              (c(lift eta))$1 * ns_l49h_bump xc 1 x + (c(lift eta))$2 * ns_l49h_bump xc 2 x +
              (c(lift eta))$3 * ns_l49h_bump xc 3 x) /\
         (&7 * xc <= x
          ==> ns_l49h_dF Hx Fn xt xc XR c x eta =
              ns_pv Fn x eta * ns_l49h_chi xt x * (Hx(&2 * ns_dd eta / (XR * x)) - &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_l49h_dF] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `ns_l49h_chi xt x = &0 /\ ns_l49h_bump xc 1 x = &0 /\
                  ns_l49h_bump xc 2 x = &0 /\ ns_l49h_bump xc 3 x = &0`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`xt:real`; `x:real`] NS_T46L49H_CHI_PROPS);
        MP_TAC(SPECL [`xc:real`; `1`; `x:real`] NS_T46L49H_LBUMP_PROPS);
        MP_TAC(SPECL [`xc:real`; `2`; `x:real`] NS_T46L49H_LBUMP_PROPS);
        MP_TAC(SPECL [`xc:real`; `3`; `x:real`] NS_T46L49H_LBUMP_PROPS)] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_l49h_chi xt x = &0` SUBST1_TAC THENL
     [MP_TAC(SPECL [`xt:real`; `x:real`] NS_T46L49H_CHI_PROPS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_l49h_bump xc 1 x = &0 /\
                  ns_l49h_bump xc 2 x = &0 /\ ns_l49h_bump xc 3 x = &0`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`xc:real`; `1`; `x:real`] NS_T46L49H_LBUMP_PROPS);
        MP_TAC(SPECL [`xc:real`; `2`; `x:real`] NS_T46L49H_LBUMP_PROPS);
        MP_TAC(SPECL [`xc:real`; `3`; `x:real`] NS_T46L49H_LBUMP_PROPS)] THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN DISJ2_TAC THEN
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]]);;

let NS_T46L49H_BUMP_DISJ = prove
 (`!xc i j x. &0 < xc /\ ~(i = j)
              ==> ns_l49h_bump xc i x * ns_l49h_bump xc j x = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ENTIRE] THEN
  MATCH_MP_TAC(TAUT `(~p ==> q) ==> p \/ q`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 * &i * xc < x /\ x < (&2 * &i + &1) * xc` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`xc:real`; `i:num`; `x:real`] NS_T46L49H_LBUMP_PROPS) THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `x <= &2 * &i * xc \/ (&2 * &i + &1) * xc <= x` THENL
     [ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`xc:real`; `j:num`; `x:real`] NS_T46L49H_LBUMP_PROPS) THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `&2 * &i + &1 <= &2 * &j \/ &2 * &j + &1 <= &2 * &i` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `(&2 * &i + &1) * xc` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    DISJ2_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&2 * &i * xc` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L49H_SL_TAC =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_T46L49H_SL_ADD ORELSE MATCH_MP_TAC NS_T46L49H_SL_SUB ORELSE
          MATCH_MP_TAC NS_T46L49H_SL_MUL ORELSE MATCH_MP_TAC NS_T46L49H_SL_NEG ORELSE
          MATCH_MP_TAC NS_T46L49H_SL_POW ORELSE MATCH_MP_TAC NS_T46L49H_SL_DIV) THEN
         REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[NS_T46L49H_SL_CONST];;

let NS_T46L49H_VEC2_ETA = prove
 (`!w:real^2. vector[w$1; w$2] = w`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

let NS_T46L49H_SL_PV = prove
 (`!s (G:real^2->real^1). smooth_map_on s G
       ==> smooth_map_on s (\w. lift(ns_pv G (w$1) (w$2)))`,
  REWRITE_TAC[ns_pv; NS_T46L49H_VEC2_ETA; LIFT_DROP; ETA_AX]);;

let NS_T46L49H_GLUE0 = prove
 (`!(f:real^2->real^1) W a b.
     open W /\ a < b /\ smooth_map_on (W INTER {w | a < w$1}) f /\
     (!w. w IN W /\ w$1 < b ==> f w = vec 0)
     ==> smooth_map_on W f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `W = (W INTER {w:real^2 | a < w$1}) UNION (W INTER {w | w$1 < b})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_UNION; IN_ELIM_THM] THEN
    GEN_TAC THEN ASM_CASES_TAC `(x:real^2) IN W` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `open {w:real^2 | a < w$1} /\ open {w:real^2 | w$1 < b}` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49H_SMOOTH_UNION THEN ASM_SIMP_TAC[OPEN_INTER] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `(\w:real^2. vec 0:real^1)` THEN
  ASM_SIMP_TAC[OPEN_INTER; SMOOTH_MAP_ON_CONST; IN_INTER; IN_ELIM_THM]);;

let NS_T46L49H_SL_CHI = prove
 (`!s xt. open s ==> smooth_map_on s (\w:real^2. lift(ns_l49h_chi xt (w$1)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49h_chi] THEN
  MP_TAC(ISPECL [`s:real^2->bool`;
                 `\w:real^2. lift((w$1 / xt - exp(&1 / &5)) / (exp(&1 / &2) - exp(&1 / &5)))`]
         SMOOTH_MAP_ON_SMOOTH_STEP_COMPOSE) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[real_div] THEN NS_T46L49H_SL_TAC THEN
  ASM_SIMP_TAC[NS_T46L49H_SL_COORD]);;

let NS_T46L49H_SL_HX = prove
 (`!s (Hx:real->real) XR.
     open s /\ (!w:real^2. w IN s ==> &0 < w$1) /\ &0 < XR /\
     smooth_map_on (:real^1) (lift o Hx o drop)
     ==> smooth_map_on s (\w. lift(Hx(&2 * ns_dd(w$2) / (XR * w$1))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `(:real^1)`;
                 `\w:real^2. lift(&2 * ns_dd(w$2) / (XR * w$1))`; `Hx:real->real`]
         SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[ns_dd] THEN NS_T46L49H_SL_TAC THEN
  ASM_SIMP_TAC[NS_T46L49H_SL_COORD] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[]);;

let NS_T46L49H_SL_CC = prove
 (`!s O (c:real^1->real^3) i.
     open s /\ open O /\ smooth_map_on O c /\ (!w:real^2. w IN s ==> lift(w$2) IN O)
     ==> smooth_map_on s (\w. lift((c(lift(w$2)))$i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `(\w:real^2. c(lift(w$2))):real^2->real^3`; `i:num`]
         SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `(\w:real^2. (c:real^1->real^3)(lift(w$2))) = c o (\w. lift(w$2))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `O:real^1->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; SUBSET; FORALL_IN_IMAGE]);;

let NS_T46L49H_SL_LBUMP = prove
 (`!s xc i. open s ==> smooth_map_on s (\w:real^2. lift(ns_l49h_bump xc i (w$1)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49h_bump] THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `&2 * &i * xc`; `(&2 * &i + &1) * xc`;
                 `\w:real^2. w$1`] NS_T46L49H_SL_BUMP) THEN
  ASM_SIMP_TAC[NS_T46L49H_SL_COORD]);;

let NS_T46L49H_OPEN_ESTRIP = prove
 (`!r. open {w:real^2 | abs(w$2) < r}`,
  GEN_TAC THEN
  SUBGOAL_THEN `{w:real^2 | abs(w$2) < r} = {w | w$2 < r} INTER {w | w$2 > --r}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

let NS_T46L49H_DF_SMOOTH = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) r O.
     open O /\ smooth_map_on O c /\ (!e. abs e < r ==> lift e IN O) /\
     smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < r} Fn /\
     smooth_map_on (:real^1) (lift o Hx o drop) /\ &0 < XR /\
     &0 < xc /\ &0 < xt /\ &7 * xc <= exp(&1 / &5) * xt
     ==> smooth_map_on {w:real^2 | abs(w$2) < r}
           (\w. lift(ns_l49h_dF Hx Fn xt xc XR c (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49H_GLUE0 THEN
  MAP_EVERY EXISTS_TAC [`&0`; `&2 * xc`] THEN
  REWRITE_TAC[NS_T46L49H_OPEN_ESTRIP] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ALL_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`; `XR:real`;
                  `c:real^1->real^3`; `(w:real^2)$1`; `(w:real^2)$2`] NS_T46L49H_DF_REGIONS) THEN
    ASM_SIMP_TAC[LIFT_NUM]] THEN
  ABBREV_TAC `S = {w:real^2 | abs(w$2) < r} INTER {w | &0 < w$1}` THEN
  SUBGOAL_THEN `open (S:real^2->bool) /\
                S SUBSET {w:real^2 | &0 < w$1 /\ abs(w$2) < r} /\
                (!w:real^2. w IN S ==> &0 < w$1 /\ lift(w$2) IN O)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    SIMP_TAC[OPEN_INTER; NS_T46L49H_OPEN_ESTRIP;
             REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49h_dF] THEN NS_T46L49H_SL_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_SL_PV THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[NS_T46L49H_SL_CHI];
    MATCH_MP_TAC NS_T46L49H_SL_HX THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_T46L49H_SL_CC THEN EXISTS_TAC `O:real^1->bool` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[NS_T46L49H_SL_LBUMP];
    MATCH_MP_TAC NS_T46L49H_SL_CC THEN EXISTS_TAC `O:real^1->bool` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[NS_T46L49H_SL_LBUMP];
    MATCH_MP_TAC NS_T46L49H_SL_CC THEN EXISTS_TAC `O:real^1->bool` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[NS_T46L49H_SL_LBUMP]]);;


(* ========================================================================= *)
(* Fragment f5: facts extracted from the reference profile (ns_l49_ref):    *)
(* the layout of the parameters (REF_BASICS) and the explicit classical     *)
(* tail Fn(x, eta) = Fn(x, 0) = cex fo(log(x / xtail)) x^(-1-h) / sqrt 2     *)
(* beyond xc, = cex (1 - rho) x^(-1-h) / sqrt 2 in the hold up to e xtail    *)
(* and = cex x^(-1-h) / sqrt 2 beyond e^3 xtail (REF_FCL).                   *)
(* ========================================================================= *)

let NS_T46L49H_RPOW_HALF = prove
 (`!x h. &0 < x ==> x rpow (--(&1 / &2 + h)) / sqrt(&2 * x) =
                    inv(sqrt(&2)) * x rpow (--(&1 + h))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SQRT_MUL; REAL_POS; REAL_LT_IMP_LE; GSYM RPOW_SQRT] THEN
  SUBGOAL_THEN `x rpow (--(&1 / &2 + h)) = x rpow (--(&1 + h)) * x rpow (&1 / &2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x rpow (&1 / &2) /\ &0 < sqrt(&2)` MP_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; SQRT_POS_LT; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_T46L49H_REF_BASICS = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1).
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un
     ==> &0 < h /\ h < &1 / &100 /\ &0 < cex /\ &0 < rho /\ rho <= h / &100 /\
         &1 < xgood /\ xgood < xv /\ xv <= xc /\ &1 < xc /\ &0 < xtail /\
         xc <= exp(--(&4)) * xtail /\ &7 * xc <= exp(&1 / &5) * xtail /\
         cex * xc rpow (--(&1 / &2 + h)) <= rho * h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49_ref] THEN STRIP_TAC THEN
  SUBGOAL_THEN `xgood < xv` ASSUME_TAC THENL
   [MP_TAC(SPEC `1` (ASSUME `!j. 1 <= j /\ j <= 4 ==> (al:num->real) j < be j`)) THEN
    MP_TAC(SPEC `2` (ASSUME `!j. 1 <= j /\ j <= 4 ==> (al:num->real) j < be j`)) THEN
    MP_TAC(SPEC `3` (ASSUME `!j. 1 <= j /\ j <= 4 ==> (al:num->real) j < be j`)) THEN
    MP_TAC(SPEC `4` (ASSUME `!j. 1 <= j /\ j <= 4 ==> (al:num->real) j < be j`)) THEN
    MP_TAC(SPEC `1` (ASSUME `!j. 1 <= j /\ j <= 3 ==> (be:num->real) j < al (j + 1)`)) THEN
    MP_TAC(SPEC `2` (ASSUME `!j. 1 <= j /\ j <= 3 ==> (be:num->real) j < al (j + 1)`)) THEN
    MP_TAC(SPEC `3` (ASSUME `!j. 1 <= j /\ j <= 3 ==> (be:num->real) j < al (j + 1)`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC NS_T46L49H_EXP_ORDER THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < xtail` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `exp(--(&4)) * xtail <= &0` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= e * --t ==> e * t <= &0`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&7 * exp(--(&4)) * xtail` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L49H_LOG_BOUNDS = prove
 (`!x xt c. &0 < xt /\ &0 < x
            ==> (x <= exp c * xt ==> log(x / xt) <= c) /\
                (exp c * xt <= x ==> c <= log(x / xt))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x / xt` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE]; ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE]] THEN
  ASM_SIMP_TAC[EXP_LOG] THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ]; ASM_SIMP_TAC[REAL_LE_RDIV_EQ]]);;

let NS_T46L49H_REF_FCL = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1).
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un
     ==> (!x eta. xc <= x ==> ns_pv Fn x eta = ns_pv Fn x (&0)) /\
         (!x. xc <= x
              ==> &0 < ns_pv Fn x (&0) /\
                  ns_pv Fn x (&0) <= cex * inv(sqrt(&2)) * x rpow (--(&1 + h))) /\
         (!x. xc <= x /\ x <= exp(&1) * xtail
              ==> ns_pv Fn x (&0) = cex * (&1 - rho) * inv(sqrt(&2)) * x rpow (--(&1 + h))) /\
         (!x. exp(&3) * xtail <= x
              ==> ns_pv Fn x (&0) = cex * inv(sqrt(&2)) * x rpow (--(&1 + h)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_BASICS th) THEN
                       MP_TAC th) THEN
  REWRITE_TAC[ns_l49_ref] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x eta. xc <= x
            ==> ns_pv Fn x eta =
                cex * ns_l49_fo rho (log(x / xtail)) * inv(sqrt(&2)) * x rpow (--(&1 + h))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sqrt(&2 * x)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o
      check (fun th -> can (find_term (fun t -> t = `ns_l49_fo`)) (concl th) &&
                       is_forall(concl th))) THEN
    ASM_REWRITE_TAC[ns_profE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x:real`; `h:real`] NS_T46L49H_RPOW_HALF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `sqrt (&2 * x) * ns_pv Fn x eta =
                 cex * x rpow --(&1 / &2 + h) * ns_l49_fo rho (log (x / xtail))` THEN
    UNDISCH_TAC `&0 < sqrt(&2 * x)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`rho:real`; `log(x / xtail)`] NS_T46L49H_FO_PROPS) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < inv(sqrt(&2)) * x rpow (--(&1 + h))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_SIMP_TAC[REAL_LT_INV_EQ; SQRT_POS_LT; REAL_ARITH `&0 < &2`] THEN
      MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `K1 = inv(sqrt(&2)) * x rpow (--(&1 + h))` THEN
    ABBREV_TAC `f = ns_l49_fo rho (log(x / xtail))` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [REAL_MUL_SYM] THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_MUL_ASSOC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`rho:real`; `log(x / xtail)`] NS_T46L49H_FO_PROPS) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `log(x / xtail) <= &1` ASSUME_TAC THENL
     [MP_TAC(SPECL [`x:real`; `xtail:real`; `&1`] NS_T46L49H_LOG_BOUNDS) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[] THEN TRY REAL_ARITH_TAC];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `xc <= x` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&3) * xtail` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `exp(--(&4)) * xtail` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`rho:real`; `log(x / xtail)`] NS_T46L49H_FO_PROPS) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&3 <= log(x / xtail)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`x:real`; `xtail:real`; `&3`] NS_T46L49H_LOG_BOUNDS) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[] THEN TRY REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* Fragment f6: the moment system of the compensating bumps (paper Prop A.7 *)
(* proof, (A.40)-(A.43), Lemma A.1, Lemma A.2): the 3 x 3 solver from Lemma *)
(* 4.7 with constant B0 and diagonal quadratic part (SOLVE3), the moment     *)
(* matrix of the bumps against x^(-1-h), x^(-h), x (B0_INV by Lemma A.1),    *)
(* the row components (ROWS), the splitting of a row integral over [0, oo)  *)
(* into its heat tail and its bump terms (ROW_SPLIT), sums of two tail      *)
(* integrals (TAIL2) and the right-hand sides e -> a Th(2 d(e) / XR) with   *)
(* their derivatives and bounds O(1 / XR) (DFUN, DFUN_BOUND).                *)
(* ========================================================================= *)

let NS_T46L49H_REPLICATE01 = prove
 (`REPLICATE 0 1 = [] /\ REPLICATE 1 1 = [1]`,
  REWRITE_TAC[REPLICATE; ONE] THEN REWRITE_TAC[GSYM ONE]);;

let NS_T46L49H_SOLVE3 = prove
 (`!(B0:real^3^3) (q0:real^3^3^3).
     invertible B0
     ==> ?del C. &0 < del /\ &0 <= C /\
           !d1 d2 d3 d1' d2' d3' O eps.
             open O /\ (!e. abs e <= &1 ==> lift e IN O) /\
             smooth_map_on O (\t. lift(d1(drop t))) /\
             smooth_map_on O (\t. lift(d2(drop t))) /\
             smooth_map_on O (\t. lift(d3(drop t))) /\
             (!e. abs e <= &1
                  ==> (d1 has_real_derivative d1' e) (atreal e) /\
                      (d2 has_real_derivative d2' e) (atreal e) /\
                      (d3 has_real_derivative d3' e) (atreal e) /\
                      abs(d1 e) <= eps /\ abs(d2 e) <= eps /\ abs(d3 e) <= eps /\
                      abs(d1' e) <= eps /\ abs(d2' e) <= eps /\ abs(d3' e) <= eps) /\
             eps <= del
             ==> ?c:real^1->real^3.
                   (?O2. open O2 /\ (!e. abs e <= &1 ==> lift e IN O2) /\
                         smooth_map_on O2 c) /\
                   (!e. abs e <= &1
                        ==> B0 ** c(lift e) + ns_bp_qform q0 (c(lift e)) (c(lift e)) =
                            vector[d1 e; d2 e; d3 e]) /\
                   (!e i. abs e <= &1 /\ 1 <= i /\ i <= 3
                          ==> abs((c(lift e))$i) <= C * eps /\
                              abs((partial_derivative 1 c (lift e))$i) <= C * eps)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. (B0:real^3^3)`; `\t:real^1. (q0:real^3^3^3)`; `1`]
         NS_LEMMA_4_7) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_MAP_ON_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[DIMINDEX_3] THEN
  DISCH_THEN(X_CHOOSE_THEN `del:real` (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`del:real`; `C:real`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\t:real^1. vector[(d1:real->real)(drop t); (d2:real->real)(drop t);
                       (d3:real->real)(drop t)]:real^3`; `eps:real`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46L49H_R1_VEC3_SMOOTH THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`r:num`; `e:real`; `i:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `partial_derivative 1 (\t:real^1. vector[(d1:real->real)(drop t); (d2:real->real)(drop t);
                                                (d3:real->real)(drop t)]:real^3) (lift e) =
        vector[(d1':real->real) e; (d2':real->real) e; (d3':real->real) e]`
      ASSUME_TAC THENL
       [MATCH_MP_TAC NS_T46L49H_R1_VEC3 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(r = 0 \/ r = 1) /\ (i = 1 \/ i = 2 \/ i = 3)` MP_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST1_TAC)
                                 (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
      ASM_REWRITE_TAC[NS_T46L49H_REPLICATE01; iterated_partial; VECTOR_3; LIFT_DROP];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real^1->real^3` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:real^1->real^3` THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `e:real`; `i:num`]);
      FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `e:real`; `i:num`])] THEN
    ASM_REWRITE_TAC[NS_T46L49H_REPLICATE01; iterated_partial; ARITH]]);;

let NS_T46L49H_BUMP_RCONT = prove
 (`!xc j s. (ns_l49h_bump xc j) real_continuous_on s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  REWRITE_TAC[o_DEF; ns_l49h_bump] THEN
  MATCH_MP_TAC NS_T46L49H_SL_BUMP THEN REWRITE_TAC[OPEN_UNIV] THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX; SMOOTH_MAP_ON_ID]);;

let ns_l49h_B0 = new_definition
 `ns_l49h_B0 h xc =
    (lambda i j. real_integral
       (real_interval[(vector[&2 * xc; &4 * xc; &6 * xc]:real^3)$j,
                      (vector[&3 * xc; &5 * xc; &7 * xc]:real^3)$j])
       (\x. x rpow (vector[--(&1 + h); --h; &1]:real^3)$i * ns_l49h_bump xc j x)):real^3^3`;;

let NS_T46L49H_B0_INV = prove
 (`!h xc. &0 < h /\ &0 < xc ==> invertible(ns_l49h_B0 h xc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INVERTIBLE_DET_NZ; ns_l49h_B0] THEN
  MP_TAC(ISPECL [`vector[--(&1 + h); --h; &1]:real^3`; `\j x. ns_l49h_bump xc j x`;
                 `vector[&2 * xc; &4 * xc; &6 * xc]:real^3`;
                 `vector[&3 * xc; &5 * xc; &7 * xc]:real^3`] NS_POWER_MOMENT_DET) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[DIMINDEX_3] THEN REPEAT CONJ_TAC THENL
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
    REWRITE_TAC[VECTOR_3; NS_T46L49H_BUMP_RCONT] THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN
    (CONJ_TAC THENL [REWRITE_TAC[NS_T46L49H_LBUMP_PROPS]; ALL_TAC]) THENL
     [EXISTS_TAC `&5 / &2 * xc`; EXISTS_TAC `&9 / &2 * xc`; EXISTS_TAC `&13 / &2 * xc`] THEN
    (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(SPEC_ALL NS_T46L49H_LBUMP_PROPS)))) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L49H_ROWS = prove
 (`!(B0:real^3^3) (q0:real^3^3^3) (c:real^3) i.
     (!i j l. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ 1 <= l /\ l <= 3 /\ ~(j = l)
              ==> q0$i$j$l = &0) /\
     1 <= i /\ i <= 3
     ==> (B0 ** c + ns_bp_qform q0 c c)$i =
         (B0$i$1 * c$1 + B0$i$2 * c$2 + B0$i$3 * c$3) +
         (q0$i$1$1 * c$1 pow 2 + q0$i$2$2 * c$2 pow 2 + q0$i$3$3 * c$3 pow 2)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[VECTOR_ADD_COMPONENT; matrix_vector_mul; ns_bp_qform; LAMBDA_BETA;
               DIMINDEX_3; SUM_3] THEN
  SUBGOAL_THEN `(q0:real^3^3^3)$i$1$2 = &0 /\ (q0:real^3^3^3)$i$1$3 = &0 /\ (q0:real^3^3^3)$i$2$1 = &0 /\ (q0:real^3^3^3)$i$2$3 = &0 /\
                (q0:real^3^3^3)$i$3$1 = &0 /\ (q0:real^3^3^3)$i$3$2 = &0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let NS_T46L49H_BUMPTERM_INT = prove
 (`!(w:real->real) a b.
     &0 <= a /\ a <= b /\ w real_continuous_on real_interval[a,b] /\
     (!x. ~(x IN real_interval[a,b]) ==> w x = &0)
     ==> (w has_real_integral (real_integral (real_interval[a,b]) w)) {x | &0 <= x}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_ON_SUPERSET THEN
  EXISTS_TAC `real_interval[a,b]` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]]);;

let NS_T46L49H_ROW_SPLIT = prove
 (`!(f:real->real) hh (w:num->real->real) x0 xc.
     &0 <= x0 /\ &0 < xc /\
     (!x. x < x0 ==> hh x = &0) /\ hh real_integrable_on {x | x0 <= x} /\
     (!j. 1 <= j /\ j <= 3
          ==> w j real_continuous_on real_interval[&2 * &j * xc,(&2 * &j + &1) * xc] /\
              (!x. ~(x IN real_interval[&2 * &j * xc,(&2 * &j + &1) * xc]) ==> w j x = &0)) /\
     (!x. &0 <= x ==> f x = hh x + w 1 x + w 2 x + w 3 x)
     ==> f real_integrable_on {x | &0 <= x} /\
         real_integral {x | &0 <= x} f =
         real_integral {x | x0 <= x} hh +
         real_integral (real_interval[&2 * &1 * xc,(&2 * &1 + &1) * xc]) (w 1) +
         real_integral (real_interval[&2 * &2 * xc,(&2 * &2 + &1) * xc]) (w 2) +
         real_integral (real_interval[&2 * &3 * xc,(&2 * &3 + &1) * xc]) (w 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f has_real_integral
      (real_integral {x | x0 <= x} hh +
       real_integral (real_interval[&2 * &1 * xc,(&2 * &1 + &1) * xc]) (w 1) +
       real_integral (real_interval[&2 * &2 * xc,(&2 * &2 + &1) * xc]) (w 2) +
       real_integral (real_interval[&2 * &3 * xc,(&2 * &3 + &1) * xc]) (w 3)))
     {x | &0 <= x}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\x. (hh:real->real) x + (w:num->real->real) 1 x + w 2 x + w 3 x` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC) THEN
    REWRITE_TAC[ETA_AX] THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_ON_SUPERSET THEN
      EXISTS_TAC `{x:real | x0 <= x}` THEN
      ASM_SIMP_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL; IN_ELIM_THM; SUBSET] THEN
      CONJ_TAC THENL [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
                      ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      FIRST_ASSUM(MP_TAC o SPEC `1`);
      FIRST_ASSUM(MP_TAC o SPEC `2`);
      FIRST_ASSUM(MP_TAC o SPEC `3`)] THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_T46L49H_BUMPTERM_INT THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ASM_MESON_TAC[real_integrable_on; REAL_INTEGRAL_UNIQUE]]);;

let NS_T46L49H_TAIL2 = prove
 (`!(g1:real->real) (G1:real->real) (g2:real->real) (G2:real->real) x0 p1 K1 p2 K2.
     &0 < x0 /\ &0 < p1 /\ g1 real_continuous_on {x | x0 <= x} /\
     (!x. x0 <= x ==> abs(g1 x) <= K1 * x rpow (--p1)) /\
     smooth_map_on (:real^1) (lift o G1 o drop) /\ G1(&0) = &0 /\
     &0 < p2 /\ g2 real_continuous_on {x | x0 <= x} /\
     (!x. x0 <= x ==> abs(g2 x) <= K2 * x rpow (--p2)) /\
     smooth_map_on (:real^1) (lift o G2 o drop) /\ G2(&0) = &0
     ==> ?Th:num->real->real.
           (!q. abs q < &1
                ==> (\x. g1 x * G1(q / x) + g2 x * G2(q / x)) real_integrable_on
                    {x | x0 <= x} /\
                    Th 0 q = real_integral {x | x0 <= x}
                               (\x. g1 x * G1(q / x) + g2 x * G2(q / x))) /\
           (!n q. abs q < &1 ==> (Th n has_real_derivative Th (SUC n) q) (atreal q)) /\
           (?C. !q. abs q < &1 ==> abs(Th 0 q) <= C * abs q /\ abs(Th 1 q) <= C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g1:real->real`; `G1:real->real`; `x0:real`; `p1:real`; `K1:real`]
         NS_T46L49H_TAIL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `T1:num->real->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `C1:real`)))) THEN
  MP_TAC(ISPECL [`g2:real->real`; `G2:real->real`; `x0:real`; `p2:real`; `K2:real`]
         NS_T46L49H_TAIL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `T2:num->real->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `C2:real`)))) THEN
  EXISTS_TAC `\n:num q:real. (T1:num->real->real) n q + (T2:num->real->real) n q` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:real` o check (fun th ->
      can (find_term (aconv `T2:num->real->real`)) (concl th) && is_forall(concl th) &&
      not(can (find_term (aconv `has_real_derivative`)) (concl th)) &&
      not(can (find_term (aconv `C2:real`)) (concl th)))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:real` o check (fun th ->
      can (find_term (aconv `T1:num->real->real`)) (concl th) && is_forall(concl th) &&
      not(can (find_term (aconv `has_real_derivative`)) (concl th)) &&
      not(can (find_term (aconv `C1:real`)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL [`\x. (g1:real->real) x * G1(q / x)`; `\x. (g2:real->real) x * G2(q / x)`;
                     `{x:real | x0 <= x}`] REAL_INTEGRABLE_ADD)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(BETA_RULE(ISPECL [`\x. (g1:real->real) x * G1(q / x)`; `\x. (g2:real->real) x * G2(q / x)`;
                     `{x:real | x0 <= x}`] REAL_INTEGRAL_ADD)) THEN
      ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN ASM_SIMP_TAC[ETA_AX];
    EXISTS_TAC `C1 + C2:real` THEN X_GEN_TAC `q:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:real`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:real` o check (fun th ->
      can (find_term (aconv `C1:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let NS_T46L49H_QE_DERIV = prove
 (`!XR e. ((\e. &2 * ns_dd e / XR) has_real_derivative (--(&4 * e) / XR)) (atreal e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_dd; real_div] THEN
  MP_TAC(REAL_DIFF_CONV `((\e. &2 * (&1 - e pow 2) * inv XR) has_real_derivative f') (atreal e)`) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC);;

let NS_T46L49H_QE_BOUND = prove
 (`!XR e. &4 <= XR /\ abs e < &3 / &2 ==> abs(&2 * ns_dd e / XR) < &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_dd] THEN
  SUBGOAL_THEN `&0 < XR` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `e pow 2 < &9 / &4` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x < (&3 / &2) pow 2 ==> x < &9 / &4`) THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LT2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(&1 - e pow 2) <= &5 / &4` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * (&1 - e pow 2) / XR) = (&2 * abs(&1 - e pow 2)) / XR`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L49H_DFUN = prove
 (`!(Th:num->real->real) a XR.
     (!n q. abs q < &1 ==> (Th n has_real_derivative Th (SUC n) q) (atreal q)) /\ &4 <= XR
     ==> smooth_map_on (IMAGE lift (real_interval(--(&3 / &2),&3 / &2)))
           (\t. lift(a * Th 0 (&2 * ns_dd(drop t) / XR))) /\
         (!e. abs e < &3 / &2
              ==> ((\e. a * Th 0 (&2 * ns_dd e / XR)) has_real_derivative
                   a * ((--(&4 * e) / XR) * Th 1 (&2 * ns_dd e / XR))) (atreal e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_SL_MUL THEN
    SIMP_TAC[NS_T46L49H_SL_CONST; REWRITE_RULE[REAL_OPEN] REAL_OPEN_REAL_INTERVAL] THEN
    MP_TAC(ISPECL [`IMAGE lift (real_interval(--(&3 / &2),&3 / &2))`;
                   `IMAGE lift (real_interval(--(&1),&1))`;
                   `\t:real^1. lift(&2 * ns_dd(drop t) / XR)`; `(Th:num->real->real) 0`]
           SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[REWRITE_RULE[REAL_OPEN] REAL_OPEN_REAL_INTERVAL] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE_LIFT_DROP; LIFT_DROP; IN_REAL_INTERVAL] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`XR:real`; `e:real`] NS_T46L49H_QE_BOUND) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      SUBGOAL_THEN `open (IMAGE lift (real_interval(--(&3 / &2),&3 / &2)))` ASSUME_TAC THENL
       [REWRITE_TAC[REWRITE_RULE[REAL_OPEN] REAL_OPEN_REAL_INTERVAL]; ALL_TAC] THEN
      REWRITE_TAC[ns_dd] THEN NS_T46L49H_SL_TAC THEN
      REPEAT STRIP_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
      REWRITE_TAC[LIFT_DROP; ETA_AX; SMOOTH_MAP_ON_ID];
      MP_TAC(ISPECL [`real_interval(--(&1),&1)`; `Th:num->real->real`]
             SMOOTH_MAP_ON_REAL_SEQUENCE) THEN
      REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        SIMP_TAC[]]];
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    MP_TAC(INST [`(Th:num->real->real) 1`,`g':real->real`; `--(&4 * e) / XR`,`f':real`]
           (ISPECL [`\q:real. abs q < &1`; `\e. &2 * ns_dd e / XR`;
                    `(Th:num->real->real) 0`] HAS_REAL_DERIVATIVE_CHAIN)) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ONE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `e:real` o CONJUNCT2) THEN
    REWRITE_TAC[NS_T46L49H_QE_DERIV] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC NS_T46L49H_QE_BOUND THEN ASM_REWRITE_TAC[]]);;

let NS_T46L49H_DFUN_BOUND = prove
 (`!(Th:num->real->real) a XR C e.
     (!q. abs q < &1 ==> abs(Th 0 q) <= C * abs q /\ abs(Th 1 q) <= C) /\
     &4 <= XR /\ abs e <= &1
     ==> abs(a * Th 0 (&2 * ns_dd e / XR)) <= &4 * abs a * C / XR /\
         abs(a * ((--(&4 * e) / XR) * Th 1 (&2 * ns_dd e / XR))) <= &4 * abs a * C / XR`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < XR` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * ns_dd e / XR) < &1 /\ abs(&2 * ns_dd e / XR) <= &2 / XR`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L49H_QE_BOUND THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_dd] THEN
    SUBGOAL_THEN `e pow 2 <= &1` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= &1 pow 2 ==> x <= &1`) THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs(&2 * (&1 - e pow 2) / XR) = (&2 * abs(&1 - e pow 2)) / XR`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NUM] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&2 * ns_dd e / XR`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((Th:num->real->real) 1 (&2 * ns_dd e / XR))` THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs a * C * (&2 / XR)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C * abs(&2 * ns_dd e / XR)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[real_div] THEN
      MP_TAC(SPEC `a:real` REAL_ABS_POS) THEN
      SUBGOAL_THEN `&0 <= inv XR` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]; ALL_TAC] THEN
      SPEC_TAC(`inv XR`,`u:real`) THEN SPEC_TAC(`abs a`,`v:real`) THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= v * C * u` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL]; REAL_ARITH_TAC]];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs a * (&4 / XR) * C` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
      ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_DIV2_EQ] THEN
      REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL; REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_div; REAL_MUL_AC; REAL_LE_REFL]]]);;


(* ========================================================================= *)
(* Fragment f7: the moment equations of the edited profile, pointwise and    *)
(* integrated.  F_PV, the ring identity ALG_P, CHI_BUMP (the heat cutoff     *)
(* vanishes on the bumps), ROW_PTS (the three row integrands of the edit:   *)
(* heat tail plus bump terms), SLICE_RCONT / CHI_RCONT (continuity of the    *)
(* weights), RPOW_MUL_X, GBOUNDS (power bounds of the five tail weights),    *)
(* GFUNS (G1 = Hx - 1, G2 = (Hx - 1)^2), B0_ENTRY, INT_LIN2,                  *)
(* BUMP_RPOW_RCONT, INT_BUMPS (bump-row integrals in terms of B0).           *)
(* ========================================================================= *)

let NS_T46L49H_F_PV = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) x eta.
     ns_pv (ns_l49h_F Hx Fn xt xc XR c) x eta =
     ns_pv Fn x eta + ns_l49h_dF Hx Fn xt xc XR c x eta`,
  REWRITE_TAC[ns_l49h_F; ns_pv; VECTOR_2; LIFT_DROP]);;

let NS_T46L49H_ALG_P = prove
 (`!F k g b1 b2 b3 c1 c2 c3.
     k * b1 = &0 /\ k * b2 = &0 /\ k * b3 = &0 /\
     b1 * b2 = &0 /\ b1 * b3 = &0 /\ b2 * b3 = &0
     ==> (F + (F * k * g + c1 * b1 + c2 * b2 + c3 * b3)) pow 2 - F pow 2 =
         ((&2 * F pow 2 * k) * g + (F pow 2 * k pow 2) * g pow 2) +
         (c1 * (&2 * F * b1) + c1 pow 2 * b1 pow 2) +
         (c2 * (&2 * F * b2) + c2 pow 2 * b2 pow 2) +
         (c3 * (&2 * F * b3) + c3 pow 2 * b3 pow 2)`,
  CONV_TAC REAL_RING);;

let NS_T46L49H_CHI_BUMP = prove
 (`!xt xc j x. &0 < xc /\ &0 < xt /\ &7 * xc <= exp(&1 / &5) * xt /\ 1 <= j /\ j <= 3
               ==> ns_l49h_chi xt x * ns_l49h_bump xc j x = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ENTIRE] THEN
  ASM_CASES_TAC `x <= exp(&1 / &5) * xt` THENL
   [DISJ1_TAC THEN MP_TAC(SPECL [`xt:real`; `x:real`] NS_T46L49H_CHI_PROPS) THEN
    ASM_SIMP_TAC[];
    DISJ2_TAC THEN MP_TAC(SPECL [`xc:real`; `j:num`; `x:real`] NS_T46L49H_LBUMP_PROPS) THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN DISJ2_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&7 * xc` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `j <= 3` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC]]);;

let NS_T46L49H_ROW_PTS = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) x eta.
     &0 < xc /\ &0 < xt /\ &7 * xc <= exp(&1 / &5) * xt /\ &0 < XR /\
     (!x eta. xc <= x ==> ns_pv Fn x eta = ns_pv Fn x (&0)) /\ &0 <= x
     ==> ns_profH (ns_l49h_F Hx Fn xt xc XR c) x eta - ns_profH Fn x eta =
         (&2 * x * ns_pv Fn x (&0) * ns_l49h_chi xt x) *
           (Hx((&2 * ns_dd eta / XR) / x) - &1) +
         (c(lift eta))$1 * (&2 * x * ns_l49h_bump xc 1 x) +
         (c(lift eta))$2 * (&2 * x * ns_l49h_bump xc 2 x) +
         (c(lift eta))$3 * (&2 * x * ns_l49h_bump xc 3 x) /\
         ns_pv (ns_l49h_F Hx Fn xt xc XR c) x eta pow 2 - ns_pv Fn x eta pow 2 =
         ((&2 * ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x) *
            (Hx((&2 * ns_dd eta / XR) / x) - &1) +
          (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x pow 2) *
            (Hx((&2 * ns_dd eta / XR) / x) - &1) pow 2) +
         ((c(lift eta))$1 * (&2 * ns_pv Fn x (&0) * ns_l49h_bump xc 1 x) +
          (c(lift eta))$1 pow 2 * ns_l49h_bump xc 1 x pow 2) +
         ((c(lift eta))$2 * (&2 * ns_pv Fn x (&0) * ns_l49h_bump xc 2 x) +
          (c(lift eta))$2 pow 2 * ns_l49h_bump xc 2 x pow 2) +
         ((c(lift eta))$3 * (&2 * ns_pv Fn x (&0) * ns_l49h_bump xc 3 x) +
          (c(lift eta))$3 pow 2 * ns_l49h_bump xc 3 x pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_profH; NS_T46L49H_F_PV] THEN
  ASM_CASES_TAC `x < xc` THENL
   [MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`; `XR:real`;
                  `c:real^1->real^3`; `x:real`; `eta:real`] NS_T46L49H_DF_REGIONS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `ns_l49h_chi xt x = &0 /\ ns_l49h_bump xc 1 x = &0 /\
                  ns_l49h_bump xc 2 x = &0 /\ ns_l49h_bump xc 3 x = &0`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`xt:real`; `x:real`] NS_T46L49H_CHI_PROPS);
        MP_TAC(SPECL [`xc:real`; `1`; `x:real`] NS_T46L49H_LBUMP_PROPS);
        MP_TAC(SPECL [`xc:real`; `2`; `x:real`] NS_T46L49H_LBUMP_PROPS);
        MP_TAC(SPECL [`xc:real`; `3`; `x:real`] NS_T46L49H_LBUMP_PROPS)] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pv Fn x eta = ns_pv Fn x (&0)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_l49h_dF] THEN
  SUBGOAL_THEN `&2 * ns_dd eta / (XR * x) = (&2 * ns_dd eta / XR) / x` SUBST1_TAC THENL
   [SUBGOAL_THEN `&0 < x` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < XR` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pv Fn x eta = ns_pv Fn x (&0)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49H_ALG_P THEN
  ASM_SIMP_TAC[NS_T46L49H_CHI_BUMP; NS_T46L49H_BUMP_DISJ; ARITH]);;

let NS_T46L49H_SLICE_RCONT = prove
 (`!(G:real^2->real^1) r x0.
     &0 < r /\ &0 < x0 /\ smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < r} G
     ==> (\x. ns_pv G x (&0)) real_continuous_on {x | x0 <= x}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON; ns_pv] THEN
  SUBGOAL_THEN `(lift o (\x. drop((G:real^2->real^1)(vector[x; &0]))) o drop) =
                G o (\t:real^1. vector[drop t; &0]:real^2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_DEF; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
    REWRITE_TAC[linear; CART_EQ; FORALL_2; DIMINDEX_2; VECTOR_2;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; DROP_ADD; DROP_CMUL] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2; LIFT_DROP] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L49H_CHI_RCONT = prove
 (`!xt s. (ns_l49h_chi xt) real_continuous_on s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  REWRITE_TAC[o_DEF; ns_l49h_chi] THEN
  MP_TAC(ISPECL [`(:real^1)`;
                 `\x:real^1. lift((drop x / xt - exp(&1 / &5)) / (exp(&1 / &2) - exp(&1 / &5)))`]
         SMOOTH_MAP_ON_SMOOTH_STEP_COMPOSE) THEN
  REWRITE_TAC[OPEN_UNIV; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[real_div] THEN NS_T46L49H_SL_TAC THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX; SMOOTH_MAP_ON_ID; OPEN_UNIV]);;

let NS_T46L49H_RPOW_MUL_X = prove
 (`!x p. &0 < x ==> x * x rpow (--p) = x rpow (&1 - p) /\
                    (x rpow (--p)) pow 2 = x rpow (--(&2 * p))`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `x * x rpow (--p) = x rpow &1 * x rpow (--p)` SUBST1_TAC THENL
     [REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM RPOW_POW] THEN ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC]);;

let NS_T46L49H_GBOUNDS = prove
 (`!M h a c x.
     &0 < x /\ &0 <= a /\ a <= M * x rpow (--(&1 + h)) /\ &0 <= c /\ c <= &1
     ==> abs(&2 * x * a * c) <= (&2 * M) * x rpow (--h) /\
         abs(&2 * a pow 2 * c) <= (&2 * M pow 2) * x rpow (--(&2 + &2 * h)) /\
         abs(a pow 2 * c pow 2) <= (M pow 2) * x rpow (--(&2 + &2 * h)) /\
         abs(x * (&2 * a pow 2 * c)) <= (&2 * M pow 2) * x rpow (--(&1 + &2 * h)) /\
         abs(x * (a pow 2 * c pow 2)) <= (M pow 2) * x rpow (--(&1 + &2 * h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = x rpow (--(&1 + h))` THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `x rpow (--h) = x * r /\ x rpow (--(&2 + &2 * h)) = r pow 2 /\
                x rpow (--(&1 + &2 * h)) = x * r pow 2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    MP_TAC(SPECL [`x:real`; `&1 + h`] NS_T46L49H_RPOW_MUL_X) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [AP_TERM_TAC THEN REAL_ARITH_TAC;
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `x * x rpow --(&2 * (&1 + h)) = x rpow (&1 - &2 * (&1 + h))`
      SUBST1_TAC THENL
       [MP_TAC(SPECL [`x:real`; `&2 * (&1 + h)`] NS_T46L49H_RPOW_MUL_X) THEN
        ASM_SIMP_TAC[];
        AP_TERM_TAC THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < --M * r` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a * c /\ a * c <= M * r` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `a pow 2 <= (M * r) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a pow 2 * c /\ a pow 2 * c <= (M * r) pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2]; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `c pow 2 <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &1 pow 2 ==> x <= &1`) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a pow 2 * c pow 2 /\ a pow 2 * c pow 2 <= (M * r) pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2]; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x * (a * c) <= x * (M * r) /\ x * (a pow 2 * c) <= x * (M * r) pow 2 /\
                x * (a pow 2 * c pow 2) <= x * (M * r) pow 2 /\
                &0 <= x * (a * c) /\ &0 <= x * (a pow 2 * c) /\ &0 <= x * (a pow 2 * c pow 2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    ((MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]) ORELSE
     (MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]));
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  MAP_EVERY (fun t -> UNDISCH_TAC t)
   [`x * (a * c) <= x * (M * r)`; `x * (a pow 2 * c) <= x * (M * r) pow 2`;
    `x * (a pow 2 * c pow 2) <= x * (M * r) pow 2`; `&0 <= x * (a * c)`;
    `&0 <= x * (a pow 2 * c)`; `&0 <= x * (a pow 2 * c pow 2)`;
    `&0 <= a pow 2 * c`; `a pow 2 * c <= (M * r) pow 2`;
    `&0 <= a pow 2 * c pow 2`; `a pow 2 * c pow 2 <= (M * r) pow 2`] THEN
  REAL_ARITH_TAC);;

let NS_T46L49H_GFUNS = prove
 (`!h (Hx:real->real).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (:real^1) (lift o Hx o drop) /\
     (!Z. &0 <= Z ==> Hx Z = ns_heat_H h Z)
     ==> smooth_map_on (:real^1) (lift o (\z. Hx z - &1) o drop) /\
         (\z. Hx z - &1) (&0) = &0 /\
         smooth_map_on (:real^1) (lift o (\z. (Hx z - &1) pow 2) o drop) /\
         (\z. (Hx z - &1) pow 2) (&0) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Hx:real->real) (&0) = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_REFL; NS_HEAT_H_ZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[o_DEF; REAL_SUB_REFL; REAL_POW_ZERO; ARITH] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift((Hx:real->real)(drop x)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM o_DEF]; ALL_TAC] THEN
  CONJ_TAC THEN NS_T46L49H_SL_TAC THEN ASM_REWRITE_TAC[OPEN_UNIV]);;

let NS_T46L49H_B0_ENTRY = prove
 (`!h xc i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> (ns_l49h_B0 h xc)$i$j =
         real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
           (\x. x rpow ((vector[--(&1 + h); --h; &1]:real^3)$i) * ns_l49h_bump xc j x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_l49h_B0; LAMBDA_BETA; DIMINDEX_3] THEN
  SUBGOAL_THEN `j = 1 \/ j = 2 \/ j = 3` MP_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)] THEN
  REWRITE_TAC[VECTOR_3; REAL_ARITH
   `&2 * &1 * xc = &2 * xc /\ (&2 * &1 + &1) * xc = &3 * xc /\
    &2 * &2 * xc = &4 * xc /\ (&2 * &2 + &1) * xc = &5 * xc /\
    &2 * &3 * xc = &6 * xc /\ (&2 * &3 + &1) * xc = &7 * xc`]);;

let NS_T46L49H_INT_LIN2 = prove
 (`!f g:real->real a b s.
     f real_integrable_on s /\ g real_integrable_on s
     ==> (\x. a * f x + b * g x) real_integrable_on s /\
         real_integral s (\x. a * f x + b * g x) = a * real_integral s f + b * real_integral s g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. a * (f:real->real) x`; `\x. b * (g:real->real) x`; `s:real->bool`]
         REAL_INTEGRABLE_ADD) THEN
  MP_TAC(ISPECL [`\x. a * (f:real->real) x`; `\x. b * (g:real->real) x`; `s:real->bool`]
         REAL_INTEGRAL_ADD) THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL; REAL_INTEGRAL_LMUL]);;

let NS_T46L49H_BUMP_RPOW_RCONT = prove
 (`!xc j r. &0 < xc /\ 1 <= j
            ==> (\x. x rpow r * ns_l49h_bump xc j x) real_continuous_on
                real_interval[&2 * &j * xc,(&2 * &j + &1) * xc] /\
                (\x. ns_l49h_bump xc j x pow 2) real_continuous_on
                real_interval[&2 * &j * xc,(&2 * &j + &1) * xc] /\
                (\x. x * ns_l49h_bump xc j x pow 2) real_continuous_on
                real_interval[&2 * &j * xc,(&2 * &j + &1) * xc]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&0 IN real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])` ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN
    SUBGOAL_THEN `&1 <= &j` MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    DISCH_TAC THEN SUBGOAL_THEN `&0 < &2 * &j * xc` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC) THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_ID; ETA_AX; NS_T46L49H_BUMP_RCONT] THEN
  TRY(MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN ASM_REWRITE_TAC[]) THEN
  TRY(MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN REWRITE_TAC[ETA_AX; NS_T46L49H_BUMP_RCONT]));;

let NS_T46L49H_INT_BUMPS = prove
 (`!(Fn:real^2->real^1) xt xc h f0 cj j.
     &0 < xc /\ &0 < xt /\ &7 * xc <= exp(&1) * xt /\ 1 <= j /\ j <= 3 /\
     (!x. xc <= x /\ x <= exp(&1) * xt ==> ns_pv Fn x (&0) = f0 * x rpow (--(&1 + h)))
     ==> real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
           (\x. cj * (&2 * x * ns_l49h_bump xc j x)) =
         cj * (&2 * real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                      (\x. x rpow &1 * ns_l49h_bump xc j x)) /\
         real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
           (\x. cj * (&2 * ns_pv Fn x (&0) * ns_l49h_bump xc j x) +
                cj pow 2 * ns_l49h_bump xc j x pow 2) =
         cj * ((&2 * f0) * real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                             (\x. x rpow (--(&1 + h)) * ns_l49h_bump xc j x)) +
         cj pow 2 * real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                      (\x. ns_l49h_bump xc j x pow 2) /\
         real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
           (\x. cj * (&2 * x * ns_pv Fn x (&0) * ns_l49h_bump xc j x) +
                cj pow 2 * (x * ns_l49h_bump xc j x pow 2)) =
         cj * ((&2 * f0) * real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                             (\x. x rpow (--h) * ns_l49h_bump xc j x)) +
         cj pow 2 * real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                      (\x. x * ns_l49h_bump xc j x pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `s = real_interval[&2 * &j * xc,(&2 * &j + &1) * xc]` THEN
  SUBGOAL_THEN `!x. x IN s ==> xc <= x /\ x <= exp(&1) * xt /\ &0 < x` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= &j /\ &j <= &3` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `xc <= &2 * &j * xc /\ (&2 * &j + &1) * xc <= &7 * xc` MP_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_ASSOC] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`xc:real`; `j:num`; `&1`] NS_T46L49H_BUMP_RPOW_RCONT) THEN
  MP_TAC(SPECL [`xc:real`; `j:num`; `--(&1 + h)`] NS_T46L49H_BUMP_RPOW_RCONT) THEN
  MP_TAC(SPECL [`xc:real`; `j:num`; `--h`] NS_T46L49H_BUMP_RPOW_RCONT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(\x. x rpow &1 * ns_l49h_bump xc j x) real_integrable_on s /\
    (\x. x rpow (--(&1 + h)) * ns_l49h_bump xc j x) real_integrable_on s /\
    (\x. x rpow (--h) * ns_l49h_bump xc j x) real_integrable_on s /\
    (\x. ns_l49h_bump xc j x pow 2) real_integrable_on s /\
    (\x. x * ns_l49h_bump xc j x pow 2) real_integrable_on s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `real_integral s (\x. (cj * &2) * (x rpow &1 * ns_l49h_bump xc j x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_INTEGRAL_LMUL] THEN REAL_ARITH_TAC];
    TRANS_TAC EQ_TRANS
     `real_integral s (\x. (cj * (&2 * f0)) * (x rpow (--(&1 + h)) * ns_l49h_bump xc j x) +
                           cj pow 2 * ns_l49h_bump xc j x pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN `ns_pv Fn x (&0) = f0 * x rpow (--(&1 + h))` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; REAL_ARITH_TAC];
      ASM_SIMP_TAC[NS_T46L49H_INT_LIN2] THEN REAL_ARITH_TAC];
    TRANS_TAC EQ_TRANS
     `real_integral s (\x. (cj * (&2 * f0)) * (x rpow (--h) * ns_l49h_bump xc j x) +
                           cj pow 2 * (x * ns_l49h_bump xc j x pow 2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN `ns_pv Fn x (&0) = f0 * x rpow (--(&1 + h))` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `x * x rpow (--(&1 + h)) = x rpow (--h)` MP_TAC THENL
       [MP_TAC(SPECL [`x:real`; `&1 + h`] NS_T46L49H_RPOW_MUL_X) THEN
        ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      CONV_TAC REAL_RING;
      ASM_SIMP_TAC[NS_T46L49H_INT_LIN2] THEN REAL_ARITH_TAC]]);;


(* ========================================================================= *)
(* Fragment f8: the quadratic part q0 of the bump system, the predicate     *)
(* ns_l49h_meq (the three moment equations of the edit on [0, oo): angular  *)
(* moment int (H - H_ref), pressure total int (F^2 - F_ref^2) and S total    *)
(* int x (F^2 - F_ref^2)), and the three row lemmas COEF_ROW_A, _P, _S that  *)
(* derive them at one eta from one row of the solved system.                 *)
(* ========================================================================= *)

let ns_l49h_q0 = new_definition
 `ns_l49h_q0 kap xc =
   (lambda i j l. if j = l
                  then (if i = 1
                        then real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                               (\x. ns_l49h_bump xc j x pow 2) / kap
                        else if i = 2
                        then real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                               (\x. x * ns_l49h_bump xc j x pow 2) / kap
                        else &0)
                  else &0):real^3^3^3`;;

let NS_T46L49H_Q0_PROPS = prove
 (`!kap xc.
     (!i j l. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ 1 <= l /\ l <= 3 /\ ~(j = l)
              ==> (ns_l49h_q0 kap xc)$i$j$l = &0) /\
     (!j. 1 <= j /\ j <= 3
          ==> (ns_l49h_q0 kap xc)$1$j$j =
              real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                (\x. ns_l49h_bump xc j x pow 2) / kap /\
              (ns_l49h_q0 kap xc)$2$j$j =
              real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                (\x. x * ns_l49h_bump xc j x pow 2) / kap /\
              (ns_l49h_q0 kap xc)$3$j$j = &0)`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ns_l49h_q0; LAMBDA_BETA; DIMINDEX_3; ARITH]);;

let ns_l49h_meq = new_definition
 `ns_l49h_meq (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) eta <=>
    (\x. ns_profH (ns_l49h_F Hx Fn xt xc XR c) x eta - ns_profH Fn x eta)
      real_integrable_on {x | &0 <= x} /\
    real_integral {x | &0 <= x}
      (\x. ns_profH (ns_l49h_F Hx Fn xt xc XR c) x eta - ns_profH Fn x eta) = &0 /\
    (\x. ns_pv (ns_l49h_F Hx Fn xt xc XR c) x eta pow 2 - ns_pv Fn x eta pow 2)
      real_integrable_on {x | &0 <= x} /\
    real_integral {x | &0 <= x}
      (\x. ns_pv (ns_l49h_F Hx Fn xt xc XR c) x eta pow 2 - ns_pv Fn x eta pow 2) = &0 /\
    (\x. x * (ns_pv (ns_l49h_F Hx Fn xt xc XR c) x eta pow 2 - ns_pv Fn x eta pow 2))
      real_integrable_on {x | &0 <= x} /\
    real_integral {x | &0 <= x}
      (\x. x * (ns_pv (ns_l49h_F Hx Fn xt xc XR c) x eta pow 2 - ns_pv Fn x eta pow 2)) = &0`;;

let NS_T46L49H_W_RCONT = prove
 (`!xc j a (f:real->real).
     &0 < xc /\ 1 <= j /\ f real_continuous_on real_interval[&2 * &j * xc,(&2 * &j + &1) * xc]
     ==> (\x. a * (f x * ns_l49h_bump xc j x)) real_continuous_on
         real_interval[&2 * &j * xc,(&2 * &j + &1) * xc]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX; NS_T46L49H_BUMP_RCONT]);;

let NS_T46L49H_BUMP_OUT = prove
 (`!xc j x. ~(x IN real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
            ==> ns_l49h_bump xc j x = &0`,
  REWRITE_TAC[IN_REAL_INTERVAL; DE_MORGAN_THM; REAL_NOT_LE] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`xc:real`; `j:num`; `x:real`] NS_T46L49H_LBUMP_PROPS) THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49H_COEF_ROW_A = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) eta (B0:real^3^3) T0
    f0 h.
     &0 < xc /\ &0 < xt /\ &7 * xc <= exp(&1 / &5) * xt /\ &0 < XR /\
     (!x eta. xc <= x ==> ns_pv Fn x eta = ns_pv Fn x (&0)) /\
     (!x. xc <= x /\ x <= exp(&1) * xt ==> ns_pv Fn x (&0) = f0 * x rpow (--(&1 + h))) /\
     (\x. (&2 * x * ns_pv Fn x (&0) * ns_l49h_chi xt x) *
          (Hx((&2 * ns_dd eta / XR) / x) - &1)) real_integrable_on
       {x | exp(&1 / &5) * xt <= x} /\
     T0 = real_integral {x | exp(&1 / &5) * xt <= x}
            (\x. (&2 * x * ns_pv Fn x (&0) * ns_l49h_chi xt x) *
                 (Hx((&2 * ns_dd eta / XR) / x) - &1)) /\
     (!j. 1 <= j /\ j <= 3
          ==> B0$3$j = real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                         (\x. x rpow &1 * ns_l49h_bump xc j x)) /\
     B0$3$1 * (c(lift eta))$1 + B0$3$2 * (c(lift eta))$2 + B0$3$3 * (c(lift eta))$3 =
     --(&1 / &2) * T0
     ==> (\x. ns_profH (ns_l49h_F Hx Fn xt xc XR c) x eta - ns_profH Fn x eta)
           real_integrable_on {x | &0 <= x} /\
         real_integral {x | &0 <= x}
           (\x. ns_profH (ns_l49h_F Hx Fn xt xc XR c) x eta - ns_profH Fn x eta) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&7 * xc <= exp(&1) * xt` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&1 / &5) * xt` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_EXP_MONO_LE; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= exp(&1 / &5) * xt` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x < exp(&1 / &5) * xt
                    ==> (&2 * x * ns_pv (Fn:real^2->real^1) x (&0) * ns_l49h_chi xt x) *
                        ((Hx:real->real)((&2 * ns_dd eta / XR) / x) - &1) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xt:real`; `x:real`] NS_T46L49H_CHI_PROPS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ns_l49h_chi xt x = &0` (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= 3
        ==> (\x. ((c:real^1->real^3)(lift eta))$j * (&2 * x * ns_l49h_bump xc j x))
              real_continuous_on real_interval[&2 * &j * xc,(&2 * &j + &1) * xc] /\
            (!x. ~(x IN real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                 ==> ((c:real^1->real^3)(lift eta))$j * (&2 * x * ns_l49h_bump xc j x) = &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL) THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_ID; ETA_AX; NS_T46L49H_BUMP_RCONT];
      SIMP_TAC[NS_T46L49H_BUMP_OUT] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 <= x
        ==> ns_profH (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta -
            ns_profH Fn x eta =
            (&2 * x * ns_pv Fn x (&0) * ns_l49h_chi xt x) *
            (Hx((&2 * ns_dd eta / XR) / x) - &1) +
            (c(lift eta))$1 * (&2 * x * ns_l49h_bump xc 1 x) +
            (c(lift eta))$2 * (&2 * x * ns_l49h_bump xc 2 x) +
            (c(lift eta))$3 * (&2 * x * ns_l49h_bump xc 3 x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`; `XR:real`;
                  `c:real^1->real^3`; `x:real`; `eta:real`] NS_T46L49H_ROW_PTS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\x. ns_profH (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta -
         ns_profH Fn x eta`;
    `\x. (&2 * x * ns_pv (Fn:real^2->real^1) x (&0) * ns_l49h_chi xt x) *
         ((Hx:real->real)((&2 * ns_dd eta / XR) / x) - &1)`;
    `\j x. ((c:real^1->real^3)(lift eta))$j * (&2 * x * ns_l49h_bump xc j x)`;
    `exp(&1 / &5) * xt`; `xc:real`] NS_T46L49H_ROW_SPLIT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Fn:real^2->real^1`; `xt:real`; `xc:real`; `h:real`; `f0:real`;
                `((c:real^1->real^3)(lift eta))$1`; `1`] NS_T46L49H_INT_BUMPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`Fn:real^2->real^1`; `xt:real`; `xc:real`; `h:real`; `f0:real`;
                `((c:real^1->real^3)(lift eta))$2`; `2`] NS_T46L49H_INT_BUMPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`Fn:real^2->real^1`; `xt:real`; `xc:real`; `h:real`; `f0:real`;
                `((c:real^1->real^3)(lift eta))$3`; `3`] NS_T46L49H_INT_BUMPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN

  MAP_EVERY (fun n ->
    FIRST_ASSUM(MP_TAC o SPEC n o check (fun th ->
      can (find_term (aconv `B0:real^3^3`)) (concl th) && is_forall(concl th))) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(SUBST1_TAC o SYM)) [`1`; `2`; `3`] THEN
  UNDISCH_TAC `(B0:real^3^3)$3$1 * (c:real^1->real^3)(lift eta)$1 + B0$3$2 * c(lift eta)$2 +
               B0$3$3 * c(lift eta)$3 = --(&1 / &2) * T0` THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
                                              lhs(concl th) = `T0:real`)) THEN
  NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC);;

let NS_T46L49H_FCL_RCONT = prove
 (`!(Fn:real^2->real^1) xt xc h f0 j.
     &0 < xc /\ &7 * xc <= exp(&1) * xt /\ 1 <= j /\ j <= 3 /\
     (!x. xc <= x /\ x <= exp(&1) * xt ==> ns_pv Fn x (&0) = f0 * x rpow (--(&1 + h)))
     ==> (\x. ns_pv Fn x (&0)) real_continuous_on
         real_interval[&2 * &j * xc,(&2 * &j + &1) * xc]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_EQ THEN
  EXISTS_TAC `\x. f0 * x rpow (--(&1 + h))` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `&1 <= &j /\ &j <= &3` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `xc <= &2 * &j * xc /\ (&2 * &j + &1) * xc <= &7 * xc` MP_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_ASSOC] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&1 <= &j` MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    DISCH_TAC THEN SUBGOAL_THEN `&0 < &2 * &j * xc` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

let NS_T46L49H_COEF_ROW_P = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) eta (B0:real^3^3) T0
    f0 h.
     &0 < xc /\ &0 < xt /\ &7 * xc <= exp(&1 / &5) * xt /\ &0 < XR /\ ~(f0 = &0) /\
     (!x eta. xc <= x ==> ns_pv Fn x eta = ns_pv Fn x (&0)) /\
     (!x. xc <= x /\ x <= exp(&1) * xt ==> ns_pv Fn x (&0) = f0 * x rpow (--(&1 + h))) /\
     (\x. (&2 * ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x) *
          (Hx((&2 * ns_dd eta / XR) / x) - &1) +
          (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x pow 2) *
          (Hx((&2 * ns_dd eta / XR) / x) - &1) pow 2)
       real_integrable_on {x | exp(&1 / &5) * xt <= x} /\
     T0 = real_integral {x | exp(&1 / &5) * xt <= x}
            (\x. (&2 * ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x) *
                 (Hx((&2 * ns_dd eta / XR) / x) - &1) +
                 (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x pow 2) *
                 (Hx((&2 * ns_dd eta / XR) / x) - &1) pow 2) /\
     (!j. 1 <= j /\ j <= 3
          ==> B0$1$j = real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                         (\x. x rpow (--(&1 + h)) * ns_l49h_bump xc j x)) /\
     (B0$1$1 * (c(lift eta))$1 + B0$1$2 * (c(lift eta))$2 + B0$1$3 * (c(lift eta))$3) +
     (real_integral (real_interval[&2 * &1 * xc,(&2 * &1 + &1) * xc])
        (\x. ns_l49h_bump xc 1 x pow 2) / (&2 * f0) * (c(lift eta))$1 pow 2 +
      real_integral (real_interval[&2 * &2 * xc,(&2 * &2 + &1) * xc])
        (\x. ns_l49h_bump xc 2 x pow 2) / (&2 * f0) * (c(lift eta))$2 pow 2 +
      real_integral (real_interval[&2 * &3 * xc,(&2 * &3 + &1) * xc])
        (\x. ns_l49h_bump xc 3 x pow 2) / (&2 * f0) * (c(lift eta))$3 pow 2) =
     --inv(&2 * f0) * T0
     ==> (\x. ns_pv (ns_l49h_F Hx Fn xt xc XR c) x eta pow 2 - ns_pv Fn x eta pow 2)
           real_integrable_on {x | &0 <= x} /\
         real_integral {x | &0 <= x}
           (\x. ns_pv (ns_l49h_F Hx Fn xt xc XR c) x eta pow 2 - ns_pv Fn x eta pow 2) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&7 * xc <= exp(&1) * xt` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&1 / &5) * xt` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_EXP_MONO_LE; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= exp(&1 / &5) * xt` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x < exp(&1 / &5) * xt
        ==> (&2 * ns_pv (Fn:real^2->real^1) x (&0) pow 2 * ns_l49h_chi xt x) *
            ((Hx:real->real)((&2 * ns_dd eta / XR) / x) - &1) +
            (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x pow 2) *
            (Hx((&2 * ns_dd eta / XR) / x) - &1) pow 2 = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xt:real`; `x:real`] NS_T46L49H_CHI_PROPS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ns_l49h_chi xt x = &0` (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= 3
        ==> (\x. ((c:real^1->real^3)(lift eta))$j *
                 (&2 * ns_pv (Fn:real^2->real^1) x (&0) * ns_l49h_bump xc j x) +
                 ((c:real^1->real^3)(lift eta))$j pow 2 * ns_l49h_bump xc j x pow 2)
              real_continuous_on real_interval[&2 * &j * xc,(&2 * &j + &1) * xc] /\
            (!x. ~(x IN real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                 ==> ((c:real^1->real^3)(lift eta))$j *
                     (&2 * ns_pv Fn x (&0) * ns_l49h_bump xc j x) +
                     ((c:real^1->real^3)(lift eta))$j pow 2 * ns_l49h_bump xc j x pow 2 = &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
        REWRITE_TAC[ETA_AX; NS_T46L49H_BUMP_RCONT] THEN
        MATCH_MP_TAC NS_T46L49H_FCL_RCONT THEN
        MAP_EVERY EXISTS_TAC [`xt:real`; `h:real`; `f0:real`] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN REWRITE_TAC[ETA_AX; NS_T46L49H_BUMP_RCONT]];
      SIMP_TAC[NS_T46L49H_BUMP_OUT] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 <= x
        ==> ns_pv (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta pow 2 -
            ns_pv Fn x eta pow 2 =
            ((&2 * ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x) *
             (Hx((&2 * ns_dd eta / XR) / x) - &1) +
             (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x pow 2) *
             (Hx((&2 * ns_dd eta / XR) / x) - &1) pow 2) +
            ((c(lift eta))$1 * (&2 * ns_pv Fn x (&0) * ns_l49h_bump xc 1 x) +
             (c(lift eta))$1 pow 2 * ns_l49h_bump xc 1 x pow 2) +
            ((c(lift eta))$2 * (&2 * ns_pv Fn x (&0) * ns_l49h_bump xc 2 x) +
             (c(lift eta))$2 pow 2 * ns_l49h_bump xc 2 x pow 2) +
            ((c(lift eta))$3 * (&2 * ns_pv Fn x (&0) * ns_l49h_bump xc 3 x) +
             (c(lift eta))$3 pow 2 * ns_l49h_bump xc 3 x pow 2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`; `XR:real`;
                  `c:real^1->real^3`; `x:real`; `eta:real`] NS_T46L49H_ROW_PTS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\x. ns_pv (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta pow 2 -
         ns_pv Fn x eta pow 2`;
    `\x. (&2 * ns_pv (Fn:real^2->real^1) x (&0) pow 2 * ns_l49h_chi xt x) *
         ((Hx:real->real)((&2 * ns_dd eta / XR) / x) - &1) +
         (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x pow 2) *
         (Hx((&2 * ns_dd eta / XR) / x) - &1) pow 2`;
    `\j x. ((c:real^1->real^3)(lift eta))$j *
           (&2 * ns_pv (Fn:real^2->real^1) x (&0) * ns_l49h_bump xc j x) +
           ((c:real^1->real^3)(lift eta))$j pow 2 * ns_l49h_bump xc j x pow 2`;
    `exp(&1 / &5) * xt`; `xc:real`] NS_T46L49H_ROW_SPLIT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Fn:real^2->real^1`; `xt:real`; `xc:real`; `h:real`; `f0:real`;
                `((c:real^1->real^3)(lift eta))$1`; `1`] NS_T46L49H_INT_BUMPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(SPECL [`Fn:real^2->real^1`; `xt:real`; `xc:real`; `h:real`; `f0:real`;
                `((c:real^1->real^3)(lift eta))$2`; `2`] NS_T46L49H_INT_BUMPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(SPECL [`Fn:real^2->real^1`; `xt:real`; `xc:real`; `h:real`; `f0:real`;
                `((c:real^1->real^3)(lift eta))$3`; `3`] NS_T46L49H_INT_BUMPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MAP_EVERY (fun n ->
    FIRST_ASSUM(MP_TAC o SPEC n o check (fun th ->
      can (find_term (aconv `B0:real^3^3`)) (concl th) && is_forall(concl th))) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(SUBST1_TAC o SYM)) [`1`; `2`; `3`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (aconv `T0:real`)) (concl th) &&
                                          not(is_eq(concl th) && lhs(concl th) = `T0:real`))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
                                              lhs(concl th) = `T0:real`)) THEN
  NS_T46L49H_GEN_INTEGRALS_TAC THEN
  UNDISCH_TAC `~(f0 = &0)` THEN CONV_TAC REAL_FIELD);;

let NS_T46L49H_COEF_ROW_S = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) eta (B0:real^3^3) T0
    f0 h.
     &0 < xc /\ &0 < xt /\ &7 * xc <= exp(&1 / &5) * xt /\ &0 < XR /\ ~(f0 = &0) /\
     (!x eta. xc <= x ==> ns_pv Fn x eta = ns_pv Fn x (&0)) /\
     (!x. xc <= x /\ x <= exp(&1) * xt ==> ns_pv Fn x (&0) = f0 * x rpow (--(&1 + h))) /\
     (\x. (x * (&2 * ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x)) *
          (Hx((&2 * ns_dd eta / XR) / x) - &1) +
          (x * (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x pow 2)) *
          (Hx((&2 * ns_dd eta / XR) / x) - &1) pow 2)
       real_integrable_on {x | exp(&1 / &5) * xt <= x} /\
     T0 = real_integral {x | exp(&1 / &5) * xt <= x}
            (\x. (x * (&2 * ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x)) *
                 (Hx((&2 * ns_dd eta / XR) / x) - &1) +
                 (x * (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x pow 2)) *
                 (Hx((&2 * ns_dd eta / XR) / x) - &1) pow 2) /\
     (!j. 1 <= j /\ j <= 3
          ==> B0$2$j = real_integral (real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                         (\x. x rpow (--h) * ns_l49h_bump xc j x)) /\
     (B0$2$1 * (c(lift eta))$1 + B0$2$2 * (c(lift eta))$2 + B0$2$3 * (c(lift eta))$3) +
     (real_integral (real_interval[&2 * &1 * xc,(&2 * &1 + &1) * xc])
        (\x. x * ns_l49h_bump xc 1 x pow 2) / (&2 * f0) * (c(lift eta))$1 pow 2 +
      real_integral (real_interval[&2 * &2 * xc,(&2 * &2 + &1) * xc])
        (\x. x * ns_l49h_bump xc 2 x pow 2) / (&2 * f0) * (c(lift eta))$2 pow 2 +
      real_integral (real_interval[&2 * &3 * xc,(&2 * &3 + &1) * xc])
        (\x. x * ns_l49h_bump xc 3 x pow 2) / (&2 * f0) * (c(lift eta))$3 pow 2) =
     --inv(&2 * f0) * T0
     ==> (\x. x * (ns_pv (ns_l49h_F Hx Fn xt xc XR c) x eta pow 2 - ns_pv Fn x eta pow 2))
           real_integrable_on {x | &0 <= x} /\
         real_integral {x | &0 <= x}
           (\x. x * (ns_pv (ns_l49h_F Hx Fn xt xc XR c) x eta pow 2 - ns_pv Fn x eta pow 2)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&7 * xc <= exp(&1) * xt` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&1 / &5) * xt` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_EXP_MONO_LE; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= exp(&1 / &5) * xt` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x < exp(&1 / &5) * xt
        ==> (x * (&2 * ns_pv (Fn:real^2->real^1) x (&0) pow 2 * ns_l49h_chi xt x)) *
            ((Hx:real->real)((&2 * ns_dd eta / XR) / x) - &1) +
            (x * (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x pow 2)) *
            (Hx((&2 * ns_dd eta / XR) / x) - &1) pow 2 = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xt:real`; `x:real`] NS_T46L49H_CHI_PROPS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ns_l49h_chi xt x = &0` (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= 3
        ==> (\x. ((c:real^1->real^3)(lift eta))$j *
                 (&2 * x * ns_pv (Fn:real^2->real^1) x (&0) * ns_l49h_bump xc j x) +
                 ((c:real^1->real^3)(lift eta))$j pow 2 * (x * ns_l49h_bump xc j x pow 2))
              real_continuous_on real_interval[&2 * &j * xc,(&2 * &j + &1) * xc] /\
            (!x. ~(x IN real_interval[&2 * &j * xc,(&2 * &j + &1) * xc])
                 ==> ((c:real^1->real^3)(lift eta))$j *
                     (&2 * x * ns_pv Fn x (&0) * ns_l49h_bump xc j x) +
                     ((c:real^1->real^3)(lift eta))$j pow 2 * (x * ns_l49h_bump xc j x pow 2) = &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
        REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
        REWRITE_TAC[ETA_AX; NS_T46L49H_BUMP_RCONT] THEN
        MATCH_MP_TAC NS_T46L49H_FCL_RCONT THEN
        MAP_EVERY EXISTS_TAC [`xt:real`; `h:real`; `f0:real`] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN REWRITE_TAC[ETA_AX; NS_T46L49H_BUMP_RCONT]];
      SIMP_TAC[NS_T46L49H_BUMP_OUT] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 <= x
        ==> x * (ns_pv (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta pow 2 -
                 ns_pv Fn x eta pow 2) =
            ((x * (&2 * ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x)) *
             (Hx((&2 * ns_dd eta / XR) / x) - &1) +
             (x * (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x pow 2)) *
             (Hx((&2 * ns_dd eta / XR) / x) - &1) pow 2) +
            ((c(lift eta))$1 * (&2 * x * ns_pv Fn x (&0) * ns_l49h_bump xc 1 x) +
             (c(lift eta))$1 pow 2 * (x * ns_l49h_bump xc 1 x pow 2)) +
            ((c(lift eta))$2 * (&2 * x * ns_pv Fn x (&0) * ns_l49h_bump xc 2 x) +
             (c(lift eta))$2 pow 2 * (x * ns_l49h_bump xc 2 x pow 2)) +
            ((c(lift eta))$3 * (&2 * x * ns_pv Fn x (&0) * ns_l49h_bump xc 3 x) +
             (c(lift eta))$3 pow 2 * (x * ns_l49h_bump xc 3 x pow 2))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`; `XR:real`;
                  `c:real^1->real^3`; `x:real`; `eta:real`] NS_T46L49H_ROW_PTS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\x. x * (ns_pv (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta pow 2 -
              ns_pv Fn x eta pow 2)`;
    `\x. (x * (&2 * ns_pv (Fn:real^2->real^1) x (&0) pow 2 * ns_l49h_chi xt x)) *
         ((Hx:real->real)((&2 * ns_dd eta / XR) / x) - &1) +
         (x * (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xt x pow 2)) *
         (Hx((&2 * ns_dd eta / XR) / x) - &1) pow 2`;
    `\j x. ((c:real^1->real^3)(lift eta))$j *
           (&2 * x * ns_pv (Fn:real^2->real^1) x (&0) * ns_l49h_bump xc j x) +
           ((c:real^1->real^3)(lift eta))$j pow 2 * (x * ns_l49h_bump xc j x pow 2)`;
    `exp(&1 / &5) * xt`; `xc:real`] NS_T46L49H_ROW_SPLIT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Fn:real^2->real^1`; `xt:real`; `xc:real`; `h:real`; `f0:real`;
                `((c:real^1->real^3)(lift eta))$1`; `1`] NS_T46L49H_INT_BUMPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPECL [`Fn:real^2->real^1`; `xt:real`; `xc:real`; `h:real`; `f0:real`;
                `((c:real^1->real^3)(lift eta))$2`; `2`] NS_T46L49H_INT_BUMPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPECL [`Fn:real^2->real^1`; `xt:real`; `xc:real`; `h:real`; `f0:real`;
                `((c:real^1->real^3)(lift eta))$3`; `3`] NS_T46L49H_INT_BUMPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MAP_EVERY (fun n ->
    FIRST_ASSUM(MP_TAC o SPEC n o check (fun th ->
      can (find_term (aconv `B0:real^3^3`)) (concl th) && is_forall(concl th))) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(SUBST1_TAC o SYM)) [`1`; `2`; `3`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (aconv `T0:real`)) (concl th) &&
                                          not(is_eq(concl th) && lhs(concl th) = `T0:real`))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
                                              lhs(concl th) = `T0:real`)) THEN
  NS_T46L49H_GEN_INTEGRALS_TAC THEN
  UNDISCH_TAC `~(f0 = &0)` THEN CONV_TAC REAL_FIELD);;


(* ========================================================================= *)
(* Fragment f9: the compensating coefficients (paper Prop A.7 proof, the    *)
(* solution of the moment system by Lemma A.2 = NS_LEMMA_4_7).  REF_SMOOTH;  *)
(* COEF_TAILS (the three heat-tail families of the A, P, S rows from TAIL   *)
(* and TAIL2); E_BOUND; and NS_T46L49H_COEF: there are R0 and K such that   *)
(* for every XR >= R0 a coefficient map c, smooth near [-1,1], with c and   *)
(* its derivative bounded by K / XR, makes the edited profile satisfy the   *)
(* three moment equations ns_l49h_meq at every eta in [-1,1].              *)
(* ========================================================================= *)

let NS_T46L49H_REF_SMOOTH = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1).
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un
     ==> ?r. &1 < r /\ ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < r} Fn Un /\
             (!x eta. &0 <= x /\ abs eta < r ==> ns_l49h_int5 Fn Un x eta)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49_ref; ns_l49h_int5] THEN STRIP_TAC THEN
  EXISTS_TAC `&1 + e` THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49H_COEF_TAILS = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1) (Hx:real->real).
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un /\
     smooth_map_on (:real^1) (lift o Hx o drop) /\ (!Z. &0 <= Z ==> Hx Z = ns_heat_H h Z)
     ==> ?ThA ThP ThS CA CP CS.
          (!q. abs q < &1
               ==> (\x. (&2 * x * ns_pv Fn x (&0) * ns_l49h_chi xtail x) * (Hx(q / x) - &1))
                     real_integrable_on {x | exp(&1 / &5) * xtail <= x} /\
                   ThA 0 q = real_integral {x | exp(&1 / &5) * xtail <= x}
                     (\x. (&2 * x * ns_pv Fn x (&0) * ns_l49h_chi xtail x) * (Hx(q / x) - &1)) /\
                   (\x. (&2 * ns_pv Fn x (&0) pow 2 * ns_l49h_chi xtail x) * (Hx(q / x) - &1) +
                        (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xtail x pow 2) *
                        (Hx(q / x) - &1) pow 2)
                     real_integrable_on {x | exp(&1 / &5) * xtail <= x} /\
                   ThP 0 q = real_integral {x | exp(&1 / &5) * xtail <= x}
                     (\x. (&2 * ns_pv Fn x (&0) pow 2 * ns_l49h_chi xtail x) * (Hx(q / x) - &1) +
                          (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xtail x pow 2) *
                          (Hx(q / x) - &1) pow 2) /\
                   (\x. (x * (&2 * ns_pv Fn x (&0) pow 2 * ns_l49h_chi xtail x)) *
                        (Hx(q / x) - &1) +
                        (x * (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xtail x pow 2)) *
                        (Hx(q / x) - &1) pow 2)
                     real_integrable_on {x | exp(&1 / &5) * xtail <= x} /\
                   ThS 0 q = real_integral {x | exp(&1 / &5) * xtail <= x}
                     (\x. (x * (&2 * ns_pv Fn x (&0) pow 2 * ns_l49h_chi xtail x)) *
                          (Hx(q / x) - &1) +
                          (x * (ns_pv Fn x (&0) pow 2 * ns_l49h_chi xtail x pow 2)) *
                          (Hx(q / x) - &1) pow 2)) /\
          (!n q. abs q < &1
                 ==> (ThA n has_real_derivative ThA (SUC n) q) (atreal q) /\
                     (ThP n has_real_derivative ThP (SUC n) q) (atreal q) /\
                     (ThS n has_real_derivative ThS (SUC n) q) (atreal q)) /\
          (!q. abs q < &1
               ==> abs(ThA 0 q) <= CA * abs q /\ abs(ThA 1 q) <= CA /\
                   abs(ThP 0 q) <= CP * abs q /\ abs(ThP 1 q) <= CP /\
                   abs(ThS 0 q) <= CS * abs q /\ abs(ThS 1 q) <= CS)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hxs") (LABEL_TAC "hxe"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46L49H_REF_BASICS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46L49H_REF_FCL) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fcl_eq") (CONJUNCTS_THEN2 (LABEL_TAC "fcl_bd")
             (CONJUNCTS_THEN2 (LABEL_TAC "fcl_hold") (LABEL_TAC "fcl_far")))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "msm") (LABEL_TAC "int5"))) o MATCH_MP NS_T46L49H_REF_SMOOTH) THEN
  MP_TAC(SPECL [`h:real`; `Hx:real->real`] NS_T46L49H_GFUNS) THEN
  ANTS_TAC THENL
   [USE_THEN "hxs" (fun th -> USE_THEN "hxe" (fun th' -> REWRITE_TAC[th; th'])) THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g1s") (CONJUNCTS_THEN2 (LABEL_TAC "g10")
               (CONJUNCTS_THEN2 (LABEL_TAC "g2s") (LABEL_TAC "g20"))))] THEN
  ABBREV_TAC `x0 = exp(&1 / &5) * xtail` THEN
  ABBREV_TAC `M = cex * inv(sqrt(&2))` THEN
  SUBGOAL_THEN `&0 < x0 /\ xc <= x0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x0 <= x ==> &0 < x /\ &0 <= ns_pv (Fn:real^2->real^1) x (&0) /\
                    ns_pv Fn x (&0) <= M * x rpow (--(&1 + h)) /\
                    &0 <= ns_l49h_chi xtail x /\ ns_l49h_chi xtail x <= &1`
  (LABEL_TAC "wts") THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `xc <= x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`xtail:real`; `x:real`] NS_T46L49H_CHI_PROPS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "fcl_bd" (MP_TAC o SPEC `x:real`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "M" THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. ns_pv (Fn:real^2->real^1) x (&0)) real_continuous_on {x | x0 <= x} /\
                (ns_l49h_chi xtail) real_continuous_on {x | x0 <= x}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46L49H_CHI_RCONT] THEN MATCH_MP_TAC NS_T46L49H_SLICE_RCONT THEN
    EXISTS_TAC `r:real` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "msm" (fun th -> ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[ns_bp_msmooth] th)));
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\x. &2 * x * ns_pv (Fn:real^2->real^1) x (&0) * ns_l49h_chi xtail x`; `\z. (Hx:real->real) z - &1`;
    `x0:real`; `h:real`; `&2 * M`] NS_T46L49H_TAIL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [ASM_REAL_ARITH_TAC; (NS_T46L49H_REAL_CONT_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN NO_TAC);
           (X_GEN_TAC `x:real` THEN DISCH_TAC THEN
         USE_THEN "wts" (MP_TAC o SPEC `x:real`) THEN
         ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
         MP_TAC(SPECL [`M:real`; `h:real`; `ns_pv (Fn:real^2->real^1) x (&0)`;
                       `ns_l49h_chi xtail x`; `x:real`] NS_T46L49H_GBOUNDS) THEN
         ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN NO_TAC);
           USE_THEN "g1s" ACCEPT_TAC; USE_THEN "g10" (ACCEPT_TAC o BETA_RULE);
           USE_THEN "g2s" ACCEPT_TAC; USE_THEN "g20" (ACCEPT_TAC o BETA_RULE)];
    DISCH_THEN(X_CHOOSE_THEN `ThA:num->real->real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `CA:real`))))] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\x. &2 * ns_pv (Fn:real^2->real^1) x (&0) pow 2 * ns_l49h_chi xtail x`; `\z. (Hx:real->real) z - &1`;
    `\x. ns_pv (Fn:real^2->real^1) x (&0) pow 2 * ns_l49h_chi xtail x pow 2`; `\z. ((Hx:real->real) z - &1) pow 2`;
    `x0:real`; `&2 + &2 * h`; `&2 * M pow 2`; `&2 + &2 * h`; `M pow 2`]
   NS_T46L49H_TAIL2)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [ASM_REAL_ARITH_TAC; (NS_T46L49H_REAL_CONT_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN NO_TAC);
           (X_GEN_TAC `x:real` THEN DISCH_TAC THEN
         USE_THEN "wts" (MP_TAC o SPEC `x:real`) THEN
         ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
         MP_TAC(SPECL [`M:real`; `h:real`; `ns_pv (Fn:real^2->real^1) x (&0)`;
                       `ns_l49h_chi xtail x`; `x:real`] NS_T46L49H_GBOUNDS) THEN
         ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN NO_TAC);
           USE_THEN "g1s" ACCEPT_TAC; USE_THEN "g10" (ACCEPT_TAC o BETA_RULE);
           USE_THEN "g2s" ACCEPT_TAC; USE_THEN "g20" (ACCEPT_TAC o BETA_RULE)];
    DISCH_THEN(X_CHOOSE_THEN `ThP:num->real->real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `CP:real`))))] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\x. x * (&2 * ns_pv (Fn:real^2->real^1) x (&0) pow 2 * ns_l49h_chi xtail x)`; `\z. (Hx:real->real) z - &1`;
    `\x. x * (ns_pv (Fn:real^2->real^1) x (&0) pow 2 * ns_l49h_chi xtail x pow 2)`; `\z. ((Hx:real->real) z - &1) pow 2`;
    `x0:real`; `&1 + &2 * h`; `&2 * M pow 2`; `&1 + &2 * h`; `M pow 2`]
   NS_T46L49H_TAIL2)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [ASM_REAL_ARITH_TAC; (NS_T46L49H_REAL_CONT_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN NO_TAC);
           (X_GEN_TAC `x:real` THEN DISCH_TAC THEN
         USE_THEN "wts" (MP_TAC o SPEC `x:real`) THEN
         ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
         MP_TAC(SPECL [`M:real`; `h:real`; `ns_pv (Fn:real^2->real^1) x (&0)`;
                       `ns_l49h_chi xtail x`; `x:real`] NS_T46L49H_GBOUNDS) THEN
         ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN NO_TAC);
           USE_THEN "g1s" ACCEPT_TAC; USE_THEN "g10" (ACCEPT_TAC o BETA_RULE);
           USE_THEN "g2s" ACCEPT_TAC; USE_THEN "g20" (ACCEPT_TAC o BETA_RULE)];
    DISCH_THEN(X_CHOOSE_THEN `ThS:num->real->real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `CS:real`))))] THEN
  MAP_EVERY EXISTS_TAC [`ThA:num->real->real`; `ThP:num->real->real`; `ThS:num->real->real`;
                        `CA:real`; `CP:real`; `CS:real`] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
           (can (find_term (aconv `ThA:num->real->real`)) (concl th) ||
            can (find_term (aconv `ThP:num->real->real`)) (concl th) ||
            can (find_term (aconv `ThS:num->real->real`)) (concl th))
           then MP_TAC(SPEC_ALL th) else NO_TAC)) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let NS_T46L49H_ABS_PART_LE = prove
 (`!a b c. &0 <= a /\ &0 <= b /\ &0 <= c
                 ==> a <= &4 * (a + b + c) /\ b <= &4 * (a + b + c) /\ c <= &4 * (a + b + c)`,
  REAL_ARITH_TAC);;

let NS_T46L49H_E_BOUND = prove
 (`!aP aS aA CP CS CA XR.
     &0 <= CP /\ &0 <= CS /\ &0 <= CA /\ &0 < XR
     ==> &4 * abs aP * CP / XR <= (&4 * (abs aP * CP + abs aS * CS + abs aA * CA)) / XR /\
         &4 * abs aS * CS / XR <= (&4 * (abs aP * CP + abs aS * CS + abs aA * CA)) / XR /\
         &4 * abs aA * CA / XR <= (&4 * (abs aP * CP + abs aS * CS + abs aA * CA)) / XR`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= abs aP * CP /\ &0 <= abs aS * CS /\ &0 <= abs aA * CA`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN
  SUBGOAL_THEN `&0 <= inv XR` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SPEC_TAC(`inv XR`,`u:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  (CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L49H_COEF = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1) (Hx:real->real).
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un /\
     smooth_map_on (:real^1) (lift o Hx o drop) /\ (!Z. &0 <= Z ==> Hx Z = ns_heat_H h Z)
     ==> ?R0 K. &4 <= R0 /\ &0 <= K /\
          !XR. R0 <= XR
               ==> ?c:real^1->real^3.
                     (?O. open O /\ (!e. abs e <= &1 ==> lift e IN O) /\ smooth_map_on O c) /\
                     (!e i. abs e <= &1 /\ 1 <= i /\ i <= 3
                            ==> abs((c(lift e))$i) <= K / XR /\
                                abs((partial_derivative 1 c (lift e))$i) <= K / XR) /\
                     (!eta. abs eta <= &1 ==> ns_l49h_meq Hx Fn xtail xc XR c eta)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46L49H_COEF_TAILS) THEN
  DISCH_THEN(X_CHOOSE_THEN `ThA:num->real->real` (X_CHOOSE_THEN `ThP:num->real->real`
    (X_CHOOSE_THEN `ThS:num->real->real` (X_CHOOSE_THEN `CA:real`
    (X_CHOOSE_THEN `CP:real` (X_CHOOSE_THEN `CS:real`
    (CONJUNCTS_THEN2 (LABEL_TAC "tint") (CONJUNCTS_THEN2 (LABEL_TAC "tder")
                     (LABEL_TAC "tbd"))))))))) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hxs") (LABEL_TAC "hxe"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46L49H_REF_BASICS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46L49H_REF_FCL) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fcl_eq") (CONJUNCTS_THEN2 (LABEL_TAC "fcl_bd")
             (CONJUNCTS_THEN2 (LABEL_TAC "fcl_hold") (LABEL_TAC "fcl_far")))) THEN
  ABBREV_TAC `f0 = cex * (&1 - rho) * inv(sqrt(&2))` THEN
  SUBGOAL_THEN `&0 < f0` ASSUME_TAC THENL
   [EXPAND_TAC "f0" THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ; SQRT_POS_LT; REAL_ARITH `&0 < &2`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. xc <= x /\ x <= exp(&1) * xtail
                    ==> ns_pv (Fn:real^2->real^1) x (&0) = f0 * x rpow (--(&1 + h))`
  (LABEL_TAC "fcl_f0") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "fcl_hold" (MP_TAC o SPEC `x:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN EXPAND_TAC "f0" THEN
    REWRITE_TAC[REAL_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns_l49h_B0 h xc`; `ns_l49h_q0 (&2 * f0) xc`] NS_T46L49H_SOLVE3) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_B0_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `del:real` (X_CHOOSE_THEN `C:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "solve"))))) THEN
  SUBGOAL_THEN `&0 <= CA /\ &0 <= CP /\ &0 <= CS` STRIP_ASSUME_TAC THENL
   [USE_THEN "tbd" (MP_TAC o SPEC `&0`) THEN REWRITE_TAC[REAL_ABS_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `abs((ThA:num->real->real) 1 (&0))`;
      EXISTS_TAC `abs((ThP:num->real->real) 1 (&0))`;
      EXISTS_TAC `abs((ThS:num->real->real) 1 (&0))`] THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  ABBREV_TAC `E = &4 * (abs(--inv(&2 * f0)) * CP + abs(--inv(&2 * f0)) * CS +
                       abs(--(&1 / &2)) * CA)` THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`max (&4) (E / del)`; `C * E`] THEN
  ASM_SIMP_TAC[REAL_LE_MAX; REAL_LE_REFL; REAL_LE_MUL] THEN
  X_GEN_TAC `XR:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&4 <= XR /\ E / del <= XR /\ &0 < XR` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `max (&4) (E / del) <= XR` THEN REWRITE_TAC[REAL_MAX_LE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `E / XR <= del` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    UNDISCH_TAC `E / del <= XR` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`ThP:num->real->real`; `--inv(&2 * f0)`; `XR:real`] NS_T46L49H_DFUN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "tder" (MP_TAC o SPECL [`n:num`; `q:real`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dps") (LABEL_TAC "dpd"))] THEN
  SUBGOAL_THEN
   `!e. abs e <= &1
        ==> abs(--inv(&2 * f0) * ThP 0 (&2 * ns_dd e / XR)) <= E / XR /\
            abs(--inv(&2 * f0) * ((--(&4 * e) / XR) * ThP 1 (&2 * ns_dd e / XR))) <= E / XR`
  (LABEL_TAC "dpb") THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ThP:num->real->real`; `--inv(&2 * f0)`; `XR:real`; `CP:real`; `e:real`]
           NS_T46L49H_DFUN_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:real` THEN DISCH_TAC THEN
      USE_THEN "tbd" (MP_TAC o SPEC `q:real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> (a <= y /\ b <= y ==> a <= z /\ b <= z)`) THEN
    EXPAND_TAC "E" THEN
    MP_TAC(SPECL [`--inv(&2 * f0)`; `--inv(&2 * f0)`; `--(&1 / &2)`;
                  `CP:real`; `CS:real`; `CA:real`; `XR:real`] NS_T46L49H_E_BOUND) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ThS:num->real->real`; `--inv(&2 * f0)`; `XR:real`] NS_T46L49H_DFUN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "tder" (MP_TAC o SPECL [`n:num`; `q:real`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dss") (LABEL_TAC "dsd"))] THEN
  SUBGOAL_THEN
   `!e. abs e <= &1
        ==> abs(--inv(&2 * f0) * ThS 0 (&2 * ns_dd e / XR)) <= E / XR /\
            abs(--inv(&2 * f0) * ((--(&4 * e) / XR) * ThS 1 (&2 * ns_dd e / XR))) <= E / XR`
  (LABEL_TAC "dsb") THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ThS:num->real->real`; `--inv(&2 * f0)`; `XR:real`; `CS:real`; `e:real`]
           NS_T46L49H_DFUN_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:real` THEN DISCH_TAC THEN
      USE_THEN "tbd" (MP_TAC o SPEC `q:real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> (a <= y /\ b <= y ==> a <= z /\ b <= z)`) THEN
    EXPAND_TAC "E" THEN
    MP_TAC(SPECL [`--inv(&2 * f0)`; `--inv(&2 * f0)`; `--(&1 / &2)`;
                  `CP:real`; `CS:real`; `CA:real`; `XR:real`] NS_T46L49H_E_BOUND) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ThA:num->real->real`; `--(&1 / &2)`; `XR:real`] NS_T46L49H_DFUN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "tder" (MP_TAC o SPECL [`n:num`; `q:real`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "das") (LABEL_TAC "dad"))] THEN
  SUBGOAL_THEN
   `!e. abs e <= &1
        ==> abs(--(&1 / &2) * ThA 0 (&2 * ns_dd e / XR)) <= E / XR /\
            abs(--(&1 / &2) * ((--(&4 * e) / XR) * ThA 1 (&2 * ns_dd e / XR))) <= E / XR`
  (LABEL_TAC "dab") THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ThA:num->real->real`; `--(&1 / &2)`; `XR:real`; `CA:real`; `e:real`]
           NS_T46L49H_DFUN_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:real` THEN DISCH_TAC THEN
      USE_THEN "tbd" (MP_TAC o SPEC `q:real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> (a <= y /\ b <= y ==> a <= z /\ b <= z)`) THEN
    EXPAND_TAC "E" THEN
    MP_TAC(SPECL [`--inv(&2 * f0)`; `--inv(&2 * f0)`; `--(&1 / &2)`;
                  `CP:real`; `CS:real`; `CA:real`; `XR:real`] NS_T46L49H_E_BOUND) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open (IMAGE lift (real_interval(--(&3 / &2),&3 / &2))) /\
                (!e. abs e <= &1 ==> lift e IN IMAGE lift (real_interval(--(&3 / &2),&3 / &2)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[REAL_OPEN] REAL_OPEN_REAL_INTERVAL; IN_IMAGE_LIFT_DROP;
                LIFT_DROP; IN_REAL_INTERVAL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "solve" (MP_TAC o SPECL
   [`\e. --inv(&2 * f0) * (ThP:num->real->real) 0 (&2 * ns_dd e / XR)`;
    `\e. --inv(&2 * f0) * (ThS:num->real->real) 0 (&2 * ns_dd e / XR)`;
    `\e. --(&1 / &2) * (ThA:num->real->real) 0 (&2 * ns_dd e / XR)`;
    `\e. --inv(&2 * f0) * ((--(&4 * e) / XR) * (ThP:num->real->real) 1 (&2 * ns_dd e / XR))`;
    `\e. --inv(&2 * f0) * ((--(&4 * e) / XR) * (ThS:num->real->real) 1 (&2 * ns_dd e / XR))`;
    `\e. --(&1 / &2) * ((--(&4 * e) / XR) * (ThA:num->real->real) 1 (&2 * ns_dd e / XR))`;
    `IMAGE lift (real_interval(--(&3 / &2),&3 / &2))`; `E / XR`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs e < &3 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> MP_TAC(MATCH_MP th (ASSUME `abs e < &3 / &2`))))
      ["dpd"; "dsd"; "dad"] THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> MP_TAC(MATCH_MP th (ASSUME `abs e <= &1`))))
      ["dpb"; "dsb"; "dab"] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real^1->real^3` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sys") (LABEL_TAC "cbd")))) THEN
  EXISTS_TAC `c:real^1->real^3` THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "cbd" (MP_TAC o SPECL [`e:real`; `i:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `eta:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_l49h_meq] THEN
  SUBGOAL_THEN `abs(&2 * ns_dd eta / XR) < &1` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_QE_BOUND THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "tint" (fun th -> MP_TAC(MATCH_MP th (ASSUME `abs(&2 * ns_dd eta / XR) < &1`))) THEN
  STRIP_TAC THEN
  USE_THEN "sys" (fun th -> MP_TAC(MATCH_MP th (ASSUME `abs eta <= &1`))) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((ns_l49h_B0 h xc)$1$1 * (c:real^1->real^3)(lift eta)$1 + (ns_l49h_B0 h xc)$1$2 * c(lift eta)$2 +
     (ns_l49h_B0 h xc)$1$3 * c(lift eta)$3) + (real_integral (real_interval[&2 * &1 * xc,(&2 * &1 + &1) * xc])
        (\x. ns_l49h_bump xc 1 x pow 2) / (&2 * f0) * c(lift eta)$1 pow 2 +
      real_integral (real_interval[&2 * &2 * xc,(&2 * &2 + &1) * xc])
        (\x. ns_l49h_bump xc 2 x pow 2) / (&2 * f0) * c(lift eta)$2 pow 2 +
      real_integral (real_interval[&2 * &3 * xc,(&2 * &3 + &1) * xc])
        (\x. ns_l49h_bump xc 3 x pow 2) / (&2 * f0) * c(lift eta)$3 pow 2) = --inv(&2 * f0) * (ThP:num->real->real) 0 (&2 * ns_dd eta / XR)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o C AP_THM `1` o AP_TERM `($):real^3->num->real` o check (fun th ->
      can (find_term (aconv `ns_bp_qform:real^3^3^3->real^3->real^3->real^3`)) (concl th))) THEN
    REWRITE_TAC[VECTOR_3] THEN
    MP_TAC(ISPECL [`ns_l49h_B0 h xc`; `ns_l49h_q0 (&2 * f0) xc`;
                   `(c:real^1->real^3)(lift eta)`; `1`] NS_T46L49H_ROWS) THEN
    REWRITE_TAC[CONJUNCT1(SPEC_ALL NS_T46L49H_Q0_PROPS)] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[CONJUNCT2(SPECL [`&2 * f0`; `xc:real`] NS_T46L49H_Q0_PROPS); ARITH] THEN
    NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((ns_l49h_B0 h xc)$2$1 * (c:real^1->real^3)(lift eta)$1 + (ns_l49h_B0 h xc)$2$2 * c(lift eta)$2 +
     (ns_l49h_B0 h xc)$2$3 * c(lift eta)$3) + (real_integral (real_interval[&2 * &1 * xc,(&2 * &1 + &1) * xc])
        (\x. x * ns_l49h_bump xc 1 x pow 2) / (&2 * f0) * c(lift eta)$1 pow 2 +
      real_integral (real_interval[&2 * &2 * xc,(&2 * &2 + &1) * xc])
        (\x. x * ns_l49h_bump xc 2 x pow 2) / (&2 * f0) * c(lift eta)$2 pow 2 +
      real_integral (real_interval[&2 * &3 * xc,(&2 * &3 + &1) * xc])
        (\x. x * ns_l49h_bump xc 3 x pow 2) / (&2 * f0) * c(lift eta)$3 pow 2) = --inv(&2 * f0) * (ThS:num->real->real) 0 (&2 * ns_dd eta / XR)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o C AP_THM `2` o AP_TERM `($):real^3->num->real` o check (fun th ->
      can (find_term (aconv `ns_bp_qform:real^3^3^3->real^3->real^3->real^3`)) (concl th))) THEN
    REWRITE_TAC[VECTOR_3] THEN
    MP_TAC(ISPECL [`ns_l49h_B0 h xc`; `ns_l49h_q0 (&2 * f0) xc`;
                   `(c:real^1->real^3)(lift eta)`; `2`] NS_T46L49H_ROWS) THEN
    REWRITE_TAC[CONJUNCT1(SPEC_ALL NS_T46L49H_Q0_PROPS)] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[CONJUNCT2(SPECL [`&2 * f0`; `xc:real`] NS_T46L49H_Q0_PROPS); ARITH] THEN
    NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((ns_l49h_B0 h xc)$3$1 * (c:real^1->real^3)(lift eta)$1 + (ns_l49h_B0 h xc)$3$2 * c(lift eta)$2 +
     (ns_l49h_B0 h xc)$3$3 * c(lift eta)$3) = --(&1 / &2) * (ThA:num->real->real) 0 (&2 * ns_dd eta / XR)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o C AP_THM `3` o AP_TERM `($):real^3->num->real` o check (fun th ->
      can (find_term (aconv `ns_bp_qform:real^3^3^3->real^3->real^3->real^3`)) (concl th))) THEN
    REWRITE_TAC[VECTOR_3] THEN
    MP_TAC(ISPECL [`ns_l49h_B0 h xc`; `ns_l49h_q0 (&2 * f0) xc`;
                   `(c:real^1->real^3)(lift eta)`; `3`] NS_T46L49H_ROWS) THEN
    REWRITE_TAC[CONJUNCT1(SPEC_ALL NS_T46L49H_Q0_PROPS)] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[CONJUNCT2(SPECL [`&2 * f0`; `xc:real`] NS_T46L49H_Q0_PROPS); ARITH] THEN
    NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < xc /\ ~(f0 = &0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [UNDISCH_TAC `&1 < xc` THEN REAL_ARITH_TAC;
                    UNDISCH_TAC `&0 < f0` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xtail:real`; `xc:real`; `XR:real`;
                `c:real^1->real^3`; `eta:real`; `ns_l49h_B0 h xc`;
                `(ThA:num->real->real) 0 (&2 * ns_dd eta / XR)`; `f0:real`; `h:real`] NS_T46L49H_COEF_ROW_A) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (X_GEN_TAC `jj:num` THEN STRIP_TAC THEN
            MP_TAC(SPECL [`h:real`; `xc:real`; `3`; `jj:num`] NS_T46L49H_B0_ENTRY) THEN
            ASM_REWRITE_TAC[VECTOR_3; ARITH])];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xtail:real`; `xc:real`; `XR:real`;
                `c:real^1->real^3`; `eta:real`; `ns_l49h_B0 h xc`;
                `(ThP:num->real->real) 0 (&2 * ns_dd eta / XR)`; `f0:real`; `h:real`] NS_T46L49H_COEF_ROW_P) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (X_GEN_TAC `jj:num` THEN STRIP_TAC THEN
            MP_TAC(SPECL [`h:real`; `xc:real`; `1`; `jj:num`] NS_T46L49H_B0_ENTRY) THEN
            ASM_REWRITE_TAC[VECTOR_3; ARITH])];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xtail:real`; `xc:real`; `XR:real`;
                `c:real^1->real^3`; `eta:real`; `ns_l49h_B0 h xc`;
                `(ThS:num->real->real) 0 (&2 * ns_dd eta / XR)`; `f0:real`; `h:real`] NS_T46L49H_COEF_ROW_S) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (X_GEN_TAC `jj:num` THEN STRIP_TAC THEN
            MP_TAC(SPECL [`h:real`; `xc:real`; `2`; `jj:num`] NS_T46L49H_B0_ENTRY) THEN
            ASM_REWRITE_TAC[VECTOR_3; ARITH])];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f10: smoothness, moment maps and integrability of the edited     *)
(* normalized profile ns_l49h_F = Fn + dF (U = Un unchanged).  The edit     *)
(* context ns_l49h_ectx bundles the standing hypotheses.  The moments of    *)
(* the edited pair are the reference moments plus integrals of the explicit *)
(* edit integrands gI = 2 x dF, gS = x (2 Fn dF + dF^2), gC = 2 Fn dF + dF^2 *)
(* (J is unchanged since U dF = 0), and their eta-derivatives split the same *)
(* way (F_MOMS, F_MSMOOTH).                                                   *)
(* ========================================================================= *)

let ns_l49h_gI = new_definition
 `ns_l49h_gI (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) =
    \w:real^2. lift(&2 * w$1 * ns_l49h_dF Hx Fn xt xc XR c (w$1) (w$2))`;;

let ns_l49h_gC = new_definition
 `ns_l49h_gC (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) =
    \w:real^2. lift(&2 * ns_pv Fn (w$1) (w$2) * ns_l49h_dF Hx Fn xt xc XR c (w$1) (w$2) +
                    ns_l49h_dF Hx Fn xt xc XR c (w$1) (w$2) pow 2)`;;

let ns_l49h_gS = new_definition
 `ns_l49h_gS (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) =
    \w:real^2. lift(w$1 * (&2 * ns_pv Fn (w$1) (w$2) * ns_l49h_dF Hx Fn xt xc XR c (w$1) (w$2) +
                           ns_l49h_dF Hx Fn xt xc XR c (w$1) (w$2) pow 2))`;;

let ns_l49h_ectx = new_definition
 `ns_l49h_ectx (Hx:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) xt xc xv XR
               (c:real^1->real^3) r <=>
    &0 < xc /\ &0 < xt /\ &7 * xc <= exp(&1 / &5) * xt /\ &0 < XR /\ xv <= xc /\ &0 < r /\
    smooth_map_on (:real^1) (lift o Hx o drop) /\
    (?O. open O /\ smooth_map_on O c /\ (!e. abs e < r ==> lift e IN O)) /\
    ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < r} Fn Un /\
    (!x e. &0 <= x /\ abs e < r ==> ns_l49h_int5 Fn Un x e) /\
    (!x e. xv <= x ==> ns_pv Un x e = &0)`;;

let NS_T46L49H_ECTX_SMOOTH = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) xt xc xv XR (c:real^1->real^3) r.
     ns_l49h_ectx Hx Fn Un xt xc xv XR c r
     ==> smooth_map_on {w:real^2 | abs(w$2) < r}
           (\w. lift(ns_l49h_dF Hx Fn xt xc XR c (w$1) (w$2))) /\
         smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < r} (ns_l49h_F Hx Fn xt xc XR c) /\
         smooth_map_on {w:real^2 | abs(w$2) < r} (ns_l49h_gI Hx Fn xt xc XR c) /\
         smooth_map_on {w:real^2 | abs(w$2) < r} (ns_l49h_gC Hx Fn xt xc XR c) /\
         smooth_map_on {w:real^2 | abs(w$2) < r} (ns_l49h_gS Hx Fn xt xc XR c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49h_ectx; ns_bp_msmooth] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on {w:real^2 | abs(w$2) < r}
                  (\w. lift(ns_l49h_dF (Hx:real->real) (Fn:real^2->real^1) xt xc XR
                                       (c:real^1->real^3) (w$1) (w$2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_DF_SMOOTH THEN EXISTS_TAC `O:real^1->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open {w:real^2 | abs(w$2) < r} /\ open {w:real^2 | &0 < w$1 /\ abs(w$2) < r}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46L49H_OPEN_ESTRIP; NS_T46L49H_OPEN_STRIP]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < r}
                  (\w. lift(ns_l49h_dF (Hx:real->real) (Fn:real^2->real^1) xt xc XR
                                       (c:real^1->real^3) (w$1) (w$2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | abs(w$2) < r}` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < r}
                  (\w. lift(ns_pv (Fn:real^2->real^1) (w$1) (w$2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_SL_PV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_l49h_F; ns_l49h_gI] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_SL_ADD THEN ASM_REWRITE_TAC[];
    NS_T46L49H_SL_TAC THEN ASM_SIMP_TAC[NS_T46L49H_SL_COORD];
    ALL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49H_GLUE0 THEN MAP_EVERY EXISTS_TAC [`&0`; `&2 * xc`] THEN
  ASM_REWRITE_TAC[ns_l49h_gC; ns_l49h_gS] THEN
  (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  (CONJ_TAC THENL
    [SUBGOAL_THEN `{w:real^2 | abs(w$2) < r} INTER {w | &0 < w$1} =
                   {w | &0 < w$1 /\ abs(w$2) < r}` SUBST1_TAC THENL
      [SET_TAC[]; NS_T46L49H_SL_TAC THEN ASM_SIMP_TAC[NS_T46L49H_SL_COORD]];
     ALL_TAC]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`; `XR:real`;
                `c:real^1->real^3`; `(w:real^2)$1`; `(w:real^2)$2`] NS_T46L49H_DF_REGIONS) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN REAL_ARITH_TAC);;

let NS_T46L49H_SLICE_INT = prove
 (`!(g:real^2->real^1) r x e.
     smooth_map_on {w:real^2 | abs(w$2) < r} g /\ abs e < r
     ==> (\t. ns_pv g t e) real_integrable_on real_interval[&0,x]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON; ns_pv] THEN
  SUBGOAL_THEN `(lift o (\t. drop((g:real^2->real^1)(vector[t; e]))) o drop) =
                g o (\t:real^1. vector[drop t; e]:real^2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_DEF; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\t:real^1. vector[drop t; e]:real^2) =
                  (\t. (\t:real^1. vector[drop t; &0]:real^2) t + vector[&0; e])` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; CART_EQ; FORALL_2; DIMINDEX_2; VECTOR_2; VECTOR_ADD_COMPONENT] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
    REWRITE_TAC[linear; CART_EQ; FORALL_2; DIMINDEX_2; VECTOR_2;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; DROP_ADD; DROP_CMUL] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | abs(w$2) < r}` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[]]);;

let NS_T46L49H_F_MOMS = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) xt xc xv XR (c:real^1->real^3) r
    x e.
     ns_l49h_ectx Hx Fn Un xt xc xv XR c r /\ &0 <= x /\ abs e < r
     ==> ns_l49h_int5 (ns_l49h_F Hx Fn xt xc XR c) Un x e /\
         ns_momI (ns_l49h_F Hx Fn xt xc XR c) x e =
           ns_momI Fn x e +
           real_integral (real_interval[&0,x]) (\t. ns_pv (ns_l49h_gI Hx Fn xt xc XR c) t e) /\
         ns_momJ (ns_l49h_F Hx Fn xt xc XR c) Un x e = ns_momJ Fn Un x e /\
         ns_momS (ns_l49h_F Hx Fn xt xc XR c) Un x e =
           ns_momS Fn Un x e -
           real_integral (real_interval[&0,x]) (\t. ns_pv (ns_l49h_gS Hx Fn xt xc XR c) t e) /\
         ns_momCp (ns_l49h_F Hx Fn xt xc XR c) x e =
           ns_momCp Fn x e +
           real_integral (real_interval[&0,x]) (\t. ns_pv (ns_l49h_gC Hx Fn xt xc XR c) t e)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_ECTX_SMOOTH (CONJUNCT1 th)) THEN
                       MP_TAC th) THEN
  REWRITE_TAC[ns_l49h_ectx] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49h_int5 (Fn:real^2->real^1) Un x e` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_l49h_int5] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_l49h_gI (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)`;
                 `r:real`; `x:real`; `e:real`] NS_T46L49H_SLICE_INT) THEN
  MP_TAC(ISPECL [`ns_l49h_gC (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)`;
                 `r:real`; `x:real`; `e:real`] NS_T46L49H_SLICE_INT) THEN
  MP_TAC(ISPECL [`ns_l49h_gS (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)`;
                 `r:real`; `x:real`; `e:real`] NS_T46L49H_SLICE_INT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. t IN real_interval[&0,x]
        ==> ns_profH (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) t e =
            ns_profH Fn t e + ns_pv (ns_l49h_gI Hx Fn xt xc XR c) t e /\
            ns_pv (Un:real^2->real^1) t e * ns_profH (ns_l49h_F Hx Fn xt xc XR c) t e =
            ns_pv Un t e * ns_profH Fn t e /\
            ns_pv Un t e pow 2 - ns_profE (ns_l49h_F Hx Fn xt xc XR c) t e pow 2 / &2 =
            (ns_pv Un t e pow 2 - ns_profE Fn t e pow 2 / &2) -
            ns_pv (ns_l49h_gS Hx Fn xt xc XR c) t e /\
            ns_pv (ns_l49h_F Hx Fn xt xc XR c) t e pow 2 =
            ns_pv Fn t e pow 2 + ns_pv (ns_l49h_gC Hx Fn xt xc XR c) t e`
  (LABEL_TAC "pw") THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NSMF_PROFE_SQ] THEN
    REWRITE_TAC[ns_profH; NS_T46L49H_F_PV; ns_l49h_gI; ns_l49h_gS; ns_l49h_gC] THEN
    REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN REWRITE_TAC[GSYM ns_pv] THEN
    SUBGOAL_THEN `ns_pv (Un:real^2->real^1) t e * ns_l49h_dF Hx Fn xt xc XR c t e = &0`
    MP_TAC THENL
     [ASM_CASES_TAC `xv <= t` THENL
       [ASM_SIMP_TAC[REAL_MUL_LZERO];
        MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`; `XR:real`;
                      `c:real^1->real^3`; `t:real`; `e:real`] NS_T46L49H_DF_REGIONS) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[REAL_MUL_RZERO]]];
      CONV_TAC REAL_RING];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49h_int5; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
  ABBREV_TAC `FF = ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)` THEN
  ABBREV_TAC `gI = ns_l49h_gI (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)` THEN
  ABBREV_TAC `gS = ns_l49h_gS (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)` THEN
  ABBREV_TAC `gC = ns_l49h_gC (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)` THEN
  SUBGOAL_THEN
   `(\t. ns_profH (FF:real^2->real^1) t e) real_integrable_on real_interval[&0,x] /\
    real_integral (real_interval[&0,x]) (\t. ns_profH FF t e) =
    real_integral (real_interval[&0,x]) (\t. ns_profH (Fn:real^2->real^1) t e) +
    real_integral (real_interval[&0,x]) (\t. ns_pv (gI:real^2->real^1) t e)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\t. ns_profH (Fn:real^2->real^1) t e`; `\t. ns_pv (gI:real^2->real^1) t e`;
                   `real_interval[&0,x]`] REAL_INTEGRAL_ADD) THEN
    MP_TAC(ISPECL [`\t. ns_profH (Fn:real^2->real^1) t e`; `\t. ns_pv (gI:real^2->real^1) t e`;
                   `real_interval[&0,x]`] REAL_INTEGRABLE_ADD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
      EXISTS_TAC `\t. ns_profH (Fn:real^2->real^1) t e + ns_pv (gI:real^2->real^1) t e` THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "pw" (fun th -> ASM_SIMP_TAC[th]);
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
      REPEAT STRIP_TAC THEN USE_THEN "pw" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. ns_pv (Un:real^2->real^1) t e * ns_profH (FF:real^2->real^1) t e)
      real_integrable_on real_interval[&0,x] /\
    real_integral (real_interval[&0,x]) (\t. ns_pv Un t e * ns_profH FF t e) =
    real_integral (real_interval[&0,x]) (\t. ns_pv Un t e * ns_profH (Fn:real^2->real^1) t e)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
      EXISTS_TAC `\t. ns_pv (Un:real^2->real^1) t e * ns_profH (Fn:real^2->real^1) t e` THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "pw" (fun th -> ASM_SIMP_TAC[th]);
      MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
      REPEAT STRIP_TAC THEN USE_THEN "pw" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. ns_pv (Un:real^2->real^1) t e pow 2 - ns_profE (FF:real^2->real^1) t e pow 2 / &2)
      real_integrable_on real_interval[&0,x] /\
    real_integral (real_interval[&0,x])
      (\t. ns_pv Un t e pow 2 - ns_profE FF t e pow 2 / &2) =
    real_integral (real_interval[&0,x])
      (\t. ns_pv Un t e pow 2 - ns_profE (Fn:real^2->real^1) t e pow 2 / &2) -
    real_integral (real_interval[&0,x]) (\t. ns_pv (gS:real^2->real^1) t e)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\t. ns_pv (Un:real^2->real^1) t e pow 2 - ns_profE (Fn:real^2->real^1) t e pow 2 / &2`;
                   `\t. ns_pv (gS:real^2->real^1) t e`;
                   `real_interval[&0,x]`] REAL_INTEGRAL_SUB) THEN
    MP_TAC(ISPECL [`\t. ns_pv (Un:real^2->real^1) t e pow 2 - ns_profE (Fn:real^2->real^1) t e pow 2 / &2`;
                   `\t. ns_pv (gS:real^2->real^1) t e`;
                   `real_interval[&0,x]`] REAL_INTEGRABLE_SUB) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
      EXISTS_TAC `\t. (ns_pv (Un:real^2->real^1) t e pow 2 - ns_profE (Fn:real^2->real^1) t e pow 2 / &2) -
                      ns_pv (gS:real^2->real^1) t e` THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "pw" (fun th -> ASM_SIMP_TAC[th]);
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
      REPEAT STRIP_TAC THEN USE_THEN "pw" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. ns_pv (FF:real^2->real^1) t e pow 2) real_integrable_on real_interval[&0,x] /\
    real_integral (real_interval[&0,x]) (\t. ns_pv FF t e pow 2) =
    real_integral (real_interval[&0,x]) (\t. ns_pv (Fn:real^2->real^1) t e pow 2) +
    real_integral (real_interval[&0,x]) (\t. ns_pv (gC:real^2->real^1) t e)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\t. ns_pv (Fn:real^2->real^1) t e pow 2`; `\t. ns_pv (gC:real^2->real^1) t e`;
                   `real_interval[&0,x]`] REAL_INTEGRAL_ADD) THEN
    MP_TAC(ISPECL [`\t. ns_pv (Fn:real^2->real^1) t e pow 2`; `\t. ns_pv (gC:real^2->real^1) t e`;
                   `real_interval[&0,x]`] REAL_INTEGRABLE_ADD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
      EXISTS_TAC `\t. ns_pv (Fn:real^2->real^1) t e pow 2 + ns_pv (gC:real^2->real^1) t e` THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "pw" (fun th -> ASM_SIMP_TAC[th]);
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
      REPEAT STRIP_TAC THEN USE_THEN "pw" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let NS_T46L49H_DETA_SUM = prove
 (`!V (m:real->real->real) m1 m2 a X eta.
     open V /\ vector[X;eta] IN V /\
     smooth_map_on V (ns_bp_mmap m1) /\ smooth_map_on V (ns_bp_mmap m2) /\
     (!w:real^2. w IN V ==> m (w$1) (w$2) = m1 (w$1) (w$2) + a * m2 (w$1) (w$2))
     ==> smooth_map_on V (ns_bp_mmap m) /\
         ns_bp_deta m X eta = ns_bp_deta m1 X eta + a * ns_bp_deta m2 X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> ns_bp_mmap m w = ns_bp_mmap m1 w + a % ns_bp_mmap m2 w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_bp_mmap; LIFT_ADD; LIFT_CMUL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^2. ns_bp_mmap m1 w + a % ns_bp_mmap m2 w` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CMUL_OPEN; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ns_bp_deta] THEN
  SUBGOAL_THEN `partial_derivative 2 (ns_bp_mmap m) (vector[X;eta]) =
                partial_derivative 2 (\w:real^2. ns_bp_mmap m1 w + a % ns_bp_mmap m2 w)
                                   (vector[X;eta])` SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_mmap m1 differentiable at (vector[X;eta]) /\
                ns_bp_mmap m2 differentiable at (vector[X;eta])` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^2. a % ns_bp_mmap m2 w) differentiable at (vector[X;eta])`
  ASSUME_TAC THENL [MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; PARTIAL_DERIVATIVE_CMUL; DROP_ADD; DROP_CMUL; ETA_AX]);;

let NS_T46L49H_F_MSMOOTH = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) xt xc xv XR (c:real^1->real^3) r.
     ns_l49h_ectx Hx Fn Un xt xc xv XR c r
     ==> ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < r} (ns_l49h_F Hx Fn xt xc XR c) Un /\
         (!x e. &0 < x /\ abs e < r
                ==> ns_bp_deta (ns_momI (ns_l49h_F Hx Fn xt xc XR c)) x e =
                    ns_bp_deta (ns_momI Fn) x e +
                    &1 * real_integral (real_interval[&0,x])
                           (\t. ns_peta (ns_l49h_gI Hx Fn xt xc XR c) t e) /\
                    ns_bp_deta (ns_momJ (ns_l49h_F Hx Fn xt xc XR c) Un) x e =
                    ns_bp_deta (ns_momJ Fn Un) x e /\
                    ns_bp_deta (ns_momS (ns_l49h_F Hx Fn xt xc XR c) Un) x e =
                    ns_bp_deta (ns_momS Fn Un) x e +
                    --(&1) * real_integral (real_interval[&0,x])
                               (\t. ns_peta (ns_l49h_gS Hx Fn xt xc XR c) t e) /\
                    ns_bp_deta (ns_momCp (ns_l49h_F Hx Fn xt xc XR c)) x e =
                    ns_bp_deta (ns_momCp Fn) x e +
                    &1 * real_integral (real_interval[&0,x])
                           (\t. ns_peta (ns_l49h_gC Hx Fn xt xc XR c) t e))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46L49H_ECTX_SMOOTH) THEN
  FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t -> t = `ns_l49h_ectx`)) (concl th))) THEN
  REWRITE_TAC[ns_l49h_ectx; ns_bp_msmooth] THEN STRIP_TAC THEN
  ABBREV_TAC `V = {w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
  SUBGOAL_THEN `open (V:real^2->bool) /\ {w:real^2 | abs(w$2) < r} INTER {w | &0 < w$1} = V /\
                open {w:real^2 | abs(w$2) < r} /\ ns_bp_star {w:real^2 | abs(w$2) < r}`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[NS_T46L49H_OPEN_STRIP; NS_T46L49H_OPEN_ESTRIP] THEN
    REWRITE_TAC[ns_bp_star; IN_ELIM_THM; VECTOR_2] THEN SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun g ->
    MP_TAC(ISPECL [`{w:real^2 | abs(w$2) < r}`; g;
                   mk_abs(`X:real`, mk_abs(`eta:real`,
                     mk_comb(mk_comb(`real_integral:(real->bool)->(real->real)->real`,
                                     `real_interval[&0,X]`),
                             mk_abs(`x:real`, list_mk_comb(`ns_pv:(real^2->real^1)->real->real->real`,
                                                           [g; `x:real`; `eta:real`])))))]
                  NS_T46L49H_MOM_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[]))
   [`ns_l49h_gI (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)`;
    `ns_l49h_gS (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)`;
    `ns_l49h_gC (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)`] THEN
  SUBGOAL_THEN
   `!w:real^2. w IN V ==> ns_momI (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) (w$1) (w$2) = ns_momI (Fn:real^2->real^1) (w$1) (w$2) + &1 * (\X eta. real_integral (real_interval[&0,X]) (\x. ns_pv (ns_l49h_gI (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta)) (w$1) (w$2)`
  (LABEL_TAC "eqI") THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `xt:real`;
                  `xc:real`; `xv:real`; `XR:real`; `c:real^1->real^3`; `r:real`;
                  `(w:real^2)$1`; `(w:real^2)$2`] NS_T46L49H_F_MOMS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(w:real^2) IN V` THEN EXPAND_TAC "V" THEN
      REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN REAL_ARITH_TAC;
      REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. w IN V ==> ns_momS (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) (Un:real^2->real^1) (w$1) (w$2) = ns_momS (Fn:real^2->real^1) (Un:real^2->real^1) (w$1) (w$2) + --(&1) * (\X eta. real_integral (real_interval[&0,X]) (\x. ns_pv (ns_l49h_gS (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta)) (w$1) (w$2)`
  (LABEL_TAC "eqS") THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `xt:real`;
                  `xc:real`; `xv:real`; `XR:real`; `c:real^1->real^3`; `r:real`;
                  `(w:real^2)$1`; `(w:real^2)$2`] NS_T46L49H_F_MOMS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(w:real^2) IN V` THEN EXPAND_TAC "V" THEN
      REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN REAL_ARITH_TAC;
      REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. w IN V ==> ns_momCp (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) (w$1) (w$2) = ns_momCp (Fn:real^2->real^1) (w$1) (w$2) + &1 * (\X eta. real_integral (real_interval[&0,X]) (\x. ns_pv (ns_l49h_gC (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta)) (w$1) (w$2)`
  (LABEL_TAC "eqC") THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `xt:real`;
                  `xc:real`; `xv:real`; `XR:real`; `c:real^1->real^3`; `r:real`;
                  `(w:real^2)$1`; `(w:real^2)$2`] NS_T46L49H_F_MOMS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(w:real^2) IN V` THEN EXPAND_TAC "V" THEN
      REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN REAL_ARITH_TAC;
      REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN V
                ==> ns_momJ (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3))
                            (Un:real^2->real^1) (w$1) (w$2) = ns_momJ Fn Un (w$1) (w$2)`
  (LABEL_TAC "eqJ") THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `xt:real`;
                  `xc:real`; `xv:real`; `XR:real`; `c:real^1->real^3`; `r:real`;
                  `(w:real^2)$1`; `(w:real^2)$2`] NS_T46L49H_F_MOMS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(w:real^2) IN V` THEN EXPAND_TAC "V" THEN
      REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN REAL_ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[&1; &0]:real^2 IN V` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM; IN_INTER; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MP_TAC(ISPECL [`V:real^2->bool`;
                   `ns_momI (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3))`;
                   `ns_momI (Fn:real^2->real^1)`;
                   `(\X eta. real_integral (real_interval[&0,X]) (\x. ns_pv (ns_l49h_gI (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta))`;
                   `&1`; `&1`; `&0`] NS_T46L49H_DETA_SUM) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "eqI" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `ns_bp_mmap (ns_momJ (Fn:real^2->real^1) (Un:real^2->real^1))` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_mmap] THEN
    USE_THEN "eqJ" (fun th -> ASM_SIMP_TAC[th]);
    MP_TAC(ISPECL [`V:real^2->bool`;
                   `ns_momS (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) (Un:real^2->real^1)`;
                   `ns_momS (Fn:real^2->real^1) (Un:real^2->real^1)`;
                   `(\X eta. real_integral (real_interval[&0,X]) (\x. ns_pv (ns_l49h_gS (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta))`;
                   `--(&1)`; `&1`; `&0`] NS_T46L49H_DETA_SUM) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "eqS" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    MP_TAC(ISPECL [`V:real^2->bool`;
                   `ns_momCp (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3))`;
                   `ns_momCp (Fn:real^2->real^1)`;
                   `(\X eta. real_integral (real_interval[&0,X]) (\x. ns_pv (ns_l49h_gC (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta))`;
                   `&1`; `&1`; `&0`] NS_T46L49H_DETA_SUM) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "eqC" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `e:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[x;e]:real^2 IN V /\ vector[x;e] IN {w:real^2 | abs(w$2) < r}`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM; IN_INTER; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [    MP_TAC(ISPECL [`V:real^2->bool`; `ns_momI (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3))`; `ns_momI (Fn:real^2->real^1)`; `(\X eta. real_integral (real_interval[&0,X]) (\x. ns_pv (ns_l49h_gI (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta))`; `&1`; `x:real`; `e:real`]
           NS_T46L49H_DETA_SUM) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "eqI" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (aconv `ns_l49h_gI (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)`)) (concl th) &&
      can (find_term (aconv `ns_bp_deta`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_bp_deta] THEN AP_TERM_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ns_bp_mmap] THEN USE_THEN "eqJ" (fun th -> ASM_SIMP_TAC[th]);
        MP_TAC(ISPECL [`V:real^2->bool`; `ns_momS (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) (Un:real^2->real^1)`; `ns_momS (Fn:real^2->real^1) (Un:real^2->real^1)`; `(\X eta. real_integral (real_interval[&0,X]) (\x. ns_pv (ns_l49h_gS (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta))`; `--(&1)`; `x:real`; `e:real`]
           NS_T46L49H_DETA_SUM) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "eqS" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (aconv `ns_l49h_gS (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)`)) (concl th) &&
      can (find_term (aconv `ns_bp_deta`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`V:real^2->bool`; `ns_momCp (ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3))`; `ns_momCp (Fn:real^2->real^1)`; `(\X eta. real_integral (real_interval[&0,X]) (\x. ns_pv (ns_l49h_gC (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)) x eta))`; `&1`; `x:real`; `e:real`]
           NS_T46L49H_DETA_SUM) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "eqC" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (aconv `ns_l49h_gC (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3)`)) (concl th) &&
      can (find_term (aconv `ns_bp_deta`)) (concl th))) THEN
    ASM_REWRITE_TAC[]]);;


(* ========================================================================= *)
(* Fragment f11: the cone.  ns_l49h_ncone is the normalized cone test of     *)
(* the reference (large-ps1 test of Lemma 4.5 (2) with margin c0 and bound   *)
(* Bd, plus vs - 2 >= c0 beyond xgood).  CONE_REF: the edited profile        *)
(* inherits it from the reference on [e^-5, xc] (the edit vanishes below    *)
(* 2 xc).  CONE_XFER: a normalized cone at X / XR gives the three gap       *)
(* inequalities of ns_bp_outer (and vs - 2 >= mu beyond XR xgood) for the   *)
(* rescaled pair, by RS_CONEQ and CONE_MARGIN, once XR c0 >= P0.            *)
(* ========================================================================= *)

let ns_l49h_ncone = new_definition
 `ns_l49h_ncone h (Pi0:real->real) xgood (G:real^2->real^1) (U:real^2->real^1) c0 Bd x eta <=>
    let a = ns_profa G x eta
    and bs = ns_profbs G U x eta
    and p1 = ns_bp_ps1m h G U x eta
    and p2 = ns_bp_ps2m h G U (ns_bp_press Pi0 G) x eta in
    c0 <= p1 /\ c0 <= a /\ abs a <= Bd /\ abs bs <= Bd /\ abs(p2 / p1) <= Bd /\
    c0 <= a - bs * (p2 / p1) /\
    c0 <= &2 - (&2 * bs * (p2 / p1) + bs pow 2 / a + (a - &2) * (p2 / p1) pow 2) /\
    (xgood <= x ==> c0 <= (a + bs pow 2 / a) - &2)`;;

let NS_T46L49H_NCONE_MONO = prove
 (`!h (Pi0:real->real) xgood (G:real^2->real^1) (U:real^2->real^1) c0 Bd c1 Bd1 x eta.
     ns_l49h_ncone h Pi0 xgood G U c0 Bd x eta /\ c1 <= c0 /\ Bd <= Bd1
     ==> ns_l49h_ncone h Pi0 xgood G U c1 Bd1 x eta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49h_ncone] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49H_F_LOCAL = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) (w:real^2).
     &0 < xc /\ &0 < xt /\ &7 * xc <= exp(&1 / &5) * xt /\ w$1 < &2 * xc
     ==> ns_l49h_F Hx Fn xt xc XR c w = Fn w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49h_F] THEN
  MP_TAC(SPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`; `XR:real`;
                `c:real^1->real^3`; `(w:real^2)$1`; `(w:real^2)$2`] NS_T46L49H_DF_REGIONS) THEN
  ASM_SIMP_TAC[REAL_ADD_RID] THEN REWRITE_TAC[ns_pv; NS_T46L49H_VEC2_ETA; LIFT_DROP]);;

let NS_T46L49H_CONE_REF = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1).
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un
     ==> ?c0 Bd. &0 < c0 /\
           !(Hx:real->real) XR (c:real^1->real^3) x eta.
             exp(--(&5)) <= x /\ x <= xc /\ abs eta <= &1
             ==> ns_l49h_ncone h Pi0 xgood (ns_l49h_F Hx Fn xtail xc XR c) Un c0 Bd x eta`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_BASICS th) THEN MP_TAC th) THEN
  REWRITE_TAC[ns_l49_ref] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < xc` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c0:real`; `Bd:real`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `ns_l49h_F (Hx:real->real) (Fn:real^2->real^1) xtail xc XR (c:real^1->real^3)`;
                 `Un:real^2->real^1`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `Pi0:real->real`;
                 `&2 * xc`; `x:real`; `eta:real`] NS_T46L49H_LOCAL_MOMENT_FORM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46L49H_F_LOCAL THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[ns_l49h_ncone] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_T46L49H_CONE_XFER = prove
 (`!h (Pi0:real->real) xgood (G:real^2->real^1) (U:real^2->real^1) XR c0 Bd mu P0 r X eta.
     &0 < XR /\ &0 < X /\ abs eta < r /\
     (!x e. &0 <= x /\ abs e < r ==> ns_l49h_int5 G U x e) /\
     G differentiable (at (vector[X / XR; eta])) /\
     U differentiable (at (vector[X / XR; eta])) /\
     ns_bp_mmap (ns_momM U) differentiable (at (vector[X / XR; eta])) /\
     ns_bp_mmap (ns_momI G) differentiable (at (vector[X / XR; eta])) /\
     ns_bp_mmap (ns_momJ G U) differentiable (at (vector[X / XR; eta])) /\
     ns_bp_mmap (ns_momS G U) differentiable (at (vector[X / XR; eta])) /\
     ns_bp_press Pi0 G differentiable (at (vector[X / XR; eta])) /\
     ns_l49h_ncone h Pi0 xgood G U c0 Bd (X / XR) eta /\
     &0 < c0 /\ &0 < mu /\ mu <= c0 /\
     (!a b w p. c0 <= a /\ a <= Bd /\ abs b <= Bd /\ abs w <= Bd /\
                c0 <= a - b * w /\
                c0 <= &2 - (&2 * b * w + b pow 2 / a + (a - &2) * w pow 2) /\
                P0 <= p
                ==> mu <= a /\ mu <= (p + (--b / a) * (w * p)) - &2 /\
                    mu <= ns_cone_U (p + (--b / a) * (w * p)) (w * p - (--b / a) * p) -
                          (a + b pow 2 / a)) /\
     P0 <= XR * c0
     ==> (let a = ns_profa (ns_l49h_rsF XR G) X eta
          and bs = ns_profbs (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta
          and p1 = ns_bp_ps1m h (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta
          and p2 = ns_bp_ps2m h (ns_l49h_rsF XR G) (ns_l49h_rs XR U)
                              (ns_bp_press Pi0 (ns_l49h_rsF XR G)) X eta in
          mu <= a /\ mu <= (p1 + (--bs / a) * p2) - &2 /\
          mu <= ns_cone_U (p1 + (--bs / a) * p2) (p2 - (--bs / a) * p1) -
                (a + bs pow 2 / a)) /\
         (XR * xgood <= X
          ==> mu <= (ns_profa (ns_l49h_rsF XR G) X eta +
                     ns_profbs (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta pow 2 /
                     ns_profa (ns_l49h_rsF XR G) X eta) - &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `XR:real`; `G:real^2->real^1`; `U:real^2->real^1`;
                 `X:real`; `eta:real`; `r:real`] NS_T46L49H_RS_CONEQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `ns_l49h_ncone h Pi0 xgood (G:real^2->real^1) (U:real^2->real^1) c0 Bd (X / XR) eta` THEN
  REWRITE_TAC[ns_l49h_ncone] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `aa = ns_profa (G:real^2->real^1) (X / XR) eta` THEN
  ABBREV_TAC `bb = ns_profbs (G:real^2->real^1) (U:real^2->real^1) (X / XR) eta` THEN
  ABBREV_TAC `q1 = ns_bp_ps1m h (G:real^2->real^1) (U:real^2->real^1) (X / XR) eta` THEN
  ABBREV_TAC `q2 = ns_bp_ps2m h (G:real^2->real^1) (U:real^2->real^1)
                   (ns_bp_press Pi0 G) (X / XR) eta` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`aa:real`; `bb:real`; `q2 / q1`; `XR * q1`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `XR * c0` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `q2 / q1 * (XR * q1) = XR * q2` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(q1 = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `xgood <= X / XR` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `xgood <= X / XR ==> c0 <= (aa + bb pow 2 / aa) - &2` THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* Edited-region estimates: derivative bounds for the cutoff, the heat factor and the bumps. *)

let NS_T46L49H_RDERIV_BOUND = prove
 (`!f:real->real B.
     smooth_map_on (:real^1) (lift o f o drop)
     ==> ?Df M. (!t. (f has_real_derivative Df t) (atreal t)) /\ &0 <= M /\
                (!t. abs t <= B ==> abs(Df t) <= M /\ abs(f t - f(&0)) <= M * abs t)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Gd:num->real->real` STRIP_ASSUME_TAC o
    MATCH_MP NS_T46L49H_SMOOTH_DSEQ) THEN
  MP_TAC(ISPECL [`Gd:num->real->real`; `B:real`] NS_T46L49H_DSEQ_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:num->real`) THEN
  MAP_EVERY EXISTS_TAC [`(Gd:num->real->real) 1`; `abs((M:num->real) 1)`] THEN
  REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `t:real`] o check (fun th ->
      can (find_term (aconv `SUC`)) (concl th))) THEN
    ASM_REWRITE_TAC[ONE];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(M:num->real) 1` THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. (f:real->real) z - f(&0)`; `(Gd:num->real->real) 1`; `B:real`;
                 `abs((M:num->real) 1)`] NS_T46L49H_LIP0) THEN
  REWRITE_TAC[REAL_SUB_REFL] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `z:real` THEN
      GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_SUB_RZERO] THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `z:real`] o check (fun th ->
        can (find_term (aconv `SUC`)) (concl th))) THEN
      ASM_REWRITE_TAC[ONE; ETA_AX];
      X_GEN_TAC `z:real` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(M:num->real) 1` THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[]]);;

let NS_T46L49H_RPOW_ANTI = prove
 (`!x y p. &0 < x /\ x <= y /\ &0 <= p ==> y rpow (--p) <= x rpow (--p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let NS_T46L49H_RPOW0_INTEGRAL = prove
 (`!p x. &0 < p /\ &0 <= x
         ==> ((\t. t rpow (p - &1)) has_real_integral (x rpow p / p)) (real_interval[&0,x])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t:real. t rpow p / p`; `\t:real. t rpow (p - &1)`; `&0`; `x:real`]
         REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`t:real`; `p:real`] HAS_REAL_DERIVATIVE_RPOW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `inv p` o MATCH_MP HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `&0 < p` THEN CONV_TAC REAL_FIELD];
    REWRITE_TAC[RPOW_ZERO] THEN
    SUBGOAL_THEN `~(p = &0)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_SUB_RZERO]]);;

let NS_T46L49H_HALFLINE_REP = prove
 (`!f k:real->real a.
     &0 <= a /\ f real_integrable_on {t | &0 <= t} /\
     (!b. &0 <= b ==> f real_integrable_on real_interval[&0,b]) /\
     (!t. a < t ==> k t = f t)
     ==> k real_integrable_on {t | a <= t} /\
         real_integral (real_interval[&0,a]) f =
         real_integral {t | &0 <= t} f - real_integral {t | a <= t} k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `f:real->real`; `&0`;
                 `--(real_integral {t | &0 <= t} (f:real->real))`; `a:real`]
         NS_T46L49H_TAIL_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN
    EXISTS_TAC `real_interval[&0,b]` THEN
    (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:real->real`; `f:real->real`; `a:real`] NS_T46L49H_HALFLINE_EQ) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC);;

let NS_T46L49H_PETA_CONST = prove
 (`!V (G:real^2->real^1) X eta.
     open V /\ smooth_map_on V G /\ vector[X;eta] IN V /\ abs eta <= &1 /\
     (!e. abs e <= &1 ==> ns_pv G X e = ns_pv G X (&0))
     ==> ns_peta G X eta = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49H_PETA_LINE THEN
  MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `\e:real. ns_pv (G:real^2->real^1) X (&0)`] THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]);;

let NS_T46L49H_DETA_CONST = prove
 (`!V (m:real->real->real) X eta.
     open V /\ smooth_map_on V (ns_bp_mmap m) /\ vector[X;eta] IN V /\ abs eta <= &1 /\
     (!e. abs e <= &1 ==> m X e = m X (&0))
     ==> ns_bp_deta m X eta = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_bp_deta m X eta = ns_peta (ns_bp_mmap m) X eta` SUBST1_TAC THENL
   [REWRITE_TAC[ns_bp_deta; ns_peta]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49H_PETA_CONST THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[ns_pv; ns_bp_mmap; LIFT_DROP; VECTOR_2]);;
let NS_T46L49H_G0_EQ = prove
 (`!h cex t. &0 < h /\ &0 <= t
     ==> sqrt(&2 * t) * cex * t rpow (--(&1 / &2 + h)) =
         sqrt(&2) * cex * t rpow ((&1 - h) - &1)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `t = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_RZERO; SQRT_0; REAL_MUL_LZERO; RPOW_ZERO] THEN
    SUBGOAL_THEN `~((&1 - h) - &1 = &0)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_MUL; REAL_POS; REAL_LT_IMP_LE; GSYM RPOW_SQRT] THEN
  SUBGOAL_THEN `t rpow ((&1 - h) - &1) = t rpow (&1 / &2) * t rpow (--(&1 / &2 + h))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_T46L49H_TWO_INV_SQRT2 = prove
 (`&2 * inv(sqrt(&2)) = sqrt(&2)`,
  SUBGOAL_THEN `&0 < sqrt(&2)` MP_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&2` SQRT_POW_2) THEN REWRITE_TAC[REAL_POS] THEN
  CONV_TAC REAL_FIELD);;

let NS_T46L49H_H_LE = prove
 (`!cex h t a. &0 < t /\ a <= cex * inv(sqrt(&2)) * t rpow (--(&1 + h))
     ==> &2 * t * a <= sqrt(&2) * cex * t rpow ((&1 - h) - &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `sqrt(&2) * cex * t rpow ((&1 - h) - &1) =
                &2 * t * (cex * inv(sqrt(&2)) * t rpow (--(&1 + h)))`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`t:real`; `&1 + h`] NS_T46L49H_RPOW_MUL_X) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `(&1 - h) - &1 = &1 - (&1 + h)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC NS_T46L49H_TWO_INV_SQRT2 THEN CONV_TAC REAL_RING;
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L49H_G0_INT = prove
 (`!h cex x. &0 < h /\ h < &1 /\ &0 <= x
     ==> ((\t. sqrt(&2 * t) * cex * t rpow (--(&1 / &2 + h))) has_real_integral
          (sqrt(&2) * cex * x rpow (&1 - h) / (&1 - h))) (real_interval[&0,x])`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
  EXISTS_TAC `\t. sqrt(&2) * cex * t rpow ((&1 - h) - &1)` THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_T46L49H_G0_EQ THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
    MATCH_MP_TAC NS_T46L49H_RPOW0_INTEGRAL THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L49H_IBACK = prove
 (`!(Fn:real^2->real^1) cex h xc x.
     &0 < h /\ h < &1 /\ &0 < xc /\ xc <= x /\
     (!t s. xc <= t ==> ns_pv Fn t s = ns_pv Fn t (&0)) /\
     (!t. xc <= t ==> ns_pv Fn t (&0) <= cex * inv(sqrt(&2)) * t rpow (--(&1 + h))) /\
     (!b s. &0 <= b /\ abs s <= &1
            ==> (\t. ns_profH Fn t s) real_integrable_on real_interval[&0,b]) /\
     (!s. abs s <= &1
          ==> (\t. ns_profH Fn t s - sqrt(&2 * t) * cex * t rpow (--(&1 / &2 + h)))
                real_integrable_on {t | &0 <= t} /\
              real_integral {t | &0 <= t}
                (\t. ns_profH Fn t s - sqrt(&2 * t) * cex * t rpow (--(&1 / &2 + h))) = &0)
     ==> !s. abs s <= &1
             ==> (\t. ns_profH Fn t (&0) - sqrt(&2 * t) * cex * t rpow (--(&1 / &2 + h)))
                   real_integrable_on {t | x <= t} /\
                 ns_momI Fn x s =
                 sqrt(&2) * cex * x rpow (&1 - h) / (&1 - h) -
                 real_integral {t | x <= t}
                   (\t. ns_profH Fn t (&0) - sqrt(&2 * t) * cex * t rpow (--(&1 / &2 + h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. ns_profH Fn t s - sqrt(&2 * t) * cex * t rpow (--(&1 / &2 + h))`;
                 `\t. ns_profH Fn t (&0) - sqrt(&2 * t) * cex * t rpow (--(&1 / &2 + h))`;
                 `x:real`] NS_T46L49H_HALFLINE_REP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `b:real` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[real_integrable_on] THEN
      EXISTS_TAC `sqrt(&2) * cex * b rpow (&1 - h) / (&1 - h)` THEN
      MATCH_MP_TAC NS_T46L49H_G0_INT THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_profH] THEN
      SUBGOAL_THEN `ns_pv Fn t s = ns_pv Fn t (&0)` (fun th -> REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\t. ns_profH Fn t s`;
                 `\t. sqrt(&2 * t) * cex * t rpow (--(&1 / &2 + h))`;
                 `real_interval[&0,x]`] REAL_INTEGRAL_SUB) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_integrable_on] THEN
      EXISTS_TAC `sqrt(&2) * cex * x rpow (&1 - h) / (&1 - h)` THEN
      MATCH_MP_TAC NS_T46L49H_G0_INT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN
  MP_TAC(SPECL [`h:real`; `cex:real`; `x:real`] NS_T46L49H_G0_INT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[ns_momI] THEN
  UNDISCH_TAC `real_integral (real_interval [&0,x])
       (\t. ns_profH Fn t s - sqrt (&2 * t) * cex * t rpow --(&1 / &2 + h)) =
     &0 - real_integral {t | x <= t}
       (\t. ns_profH Fn t (&0) - sqrt (&2 * t) * cex * t rpow --(&1 / &2 + h))` THEN
  NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC);;

let NS_T46L49H_IBACK_NEG = prove
 (`!(Fn:real^2->real^1) cex h x.
     &0 < h /\ &0 < x /\
     (!t. x <= t ==> ns_pv Fn t (&0) <= cex * inv(sqrt(&2)) * t rpow (--(&1 + h))) /\
     (\t. ns_profH Fn t (&0) - sqrt(&2 * t) * cex * t rpow (--(&1 / &2 + h)))
       real_integrable_on {t | x <= t}
     ==> real_integral {t | x <= t}
           (\t. ns_profH Fn t (&0) - sqrt(&2 * t) * cex * t rpow (--(&1 / &2 + h))) <= &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. ns_profH Fn t (&0) - sqrt(&2 * t) * cex * t rpow (--(&1 / &2 + h))`;
                 `\t:real. &0`; `{t | x <= t}`] REAL_INTEGRAL_LE) THEN
  ASM_REWRITE_TAC[REAL_INTEGRAL_0; REAL_INTEGRABLE_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `cex:real`; `t:real`] NS_T46L49H_G0_EQ) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_ARITH `a - b <= &0 <=> a <= b`; ns_profH] THEN
  MATCH_MP_TAC NS_T46L49H_H_LE THEN ASM_SIMP_TAC[]);;

let NS_T46L49H_REF_I = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1).
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un
     ==> !x eta. xc <= x /\ abs eta <= &1
                 ==> ns_momI Fn x eta = ns_momI Fn x (&0) /\
                     sqrt(&2) * cex * x rpow (&1 - h) <= (&1 - h) * ns_momI Fn x eta`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_BASICS th) THEN
                       STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_FCL th) THEN
                       STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_SMOOTH th) THEN
                       MP_TAC th) THEN
  REWRITE_TAC[ns_l49_ref] THEN STRIP_TAC THEN
  X_GEN_TAC `x:real` THEN X_GEN_TAC `eta:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 < xc` THEN UNDISCH_TAC `xc <= x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Fn:real^2->real^1`; `cex:real`; `h:real`; `xc:real`; `x:real`]
         NS_T46L49H_IBACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `h < &1 / &100` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&1 < xc` THEN REAL_ARITH_TAC;
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th ->
        can (find_term (aconv `inv(sqrt(&2))`)) (concl th) &&
        not (can (find_term (aconv `exp(&1)`)) (concl th)) &&
        not (can (find_term (aconv `exp(&3)`)) (concl th)))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`b:real`; `s:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`b:real`; `s:real`] o check (fun th ->
        can (find_term (aconv `ns_l49h_int5`)) (concl th) && is_forall (concl th))) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        UNDISCH_TAC `abs s <= &1` THEN UNDISCH_TAC `&1 < r` THEN REAL_ARITH_TAC;
        SIMP_TAC[ns_l49h_int5]];
      X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o check (fun th ->
        can (find_term (aconv `at_posinfinity`)) (concl th) && is_forall (concl th))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `eta:real` th) THEN MP_TAC(SPEC `&0` th)) THEN
  ASM_REWRITE_TAC[REAL_ABS_0; REAL_POS] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Fn:real^2->real^1`; `cex:real`; `h:real`; `x:real`] NS_T46L49H_IBACK_NEG) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th ->
        can (find_term (aconv `inv(sqrt(&2))`)) (concl th) &&
        not (can (find_term (aconv `exp(&1)`)) (concl th)) &&
        not (can (find_term (aconv `exp(&3)`)) (concl th)))) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `xc <= x` THEN UNDISCH_TAC `x <= t` THEN REAL_ARITH_TAC; SIMP_TAC[]];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`real_integral {t | x <= t}
      (\t. ns_profH Fn t (&0) - sqrt(&2 * t) * cex * t rpow (--(&1 / &2 + h)))`, `II:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&1 - h) * (sqrt(&2) * cex * x rpow (&1 - h) / (&1 - h)) =
                sqrt(&2) * cex * x rpow (&1 - h)` MP_TAC THENL
   [UNDISCH_TAC `h < &1 / &100` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 - h) * --II` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN UNDISCH_TAC `h < &1 / &100` THEN
    UNDISCH_TAC `II <= &0` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_T46L49H_SQ_BOUND = prove
 (`!E c t p. &0 < t /\ &0 <= c /\ abs E <= c * t rpow (--p)
             ==> E pow 2 <= c pow 2 * t rpow (--(&2 * p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:real`; `p:real`] NS_T46L49H_RPOW_MUL_X) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c * t rpow (--p)` THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_T46L49H_RPOW_IVL2 = prove
 (`!q x y. &0 < q /\ &0 < x /\ x <= y
           ==> ((\t. t rpow (--(&1 + q))) has_real_integral
                ((x rpow (--q) - y rpow (--q)) / q)) (real_interval[x,y])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&1 + q`; `x:real`; `y:real`] NS_T46L49H_RPOW_IVL_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&1 - (&1 + q) = --q`; REAL_ARITH `(&1 + q) - &1 = q`]);;

let NS_T46L49H_SBACK = prove
 (`!(Fn:real^2->real^1) (Un:real^2->real^1) cex h xc x.
     &0 < h /\ &0 < xc /\ xc <= x /\ &0 <= cex /\
     (!t s. xc <= t ==> ns_pv Un t s = &0) /\
     (!t s. xc <= t ==> ns_profE Fn t s = ns_profE Fn t (&0)) /\
     (!t. xc <= t ==> abs(ns_profE Fn t (&0)) <= cex * t rpow (--(&1 / &2 + h))) /\
     (!b s. &0 <= b /\ abs s <= &1
            ==> (\t. ns_pv Un t s pow 2 - ns_profE Fn t s pow 2 / &2)
                  real_integrable_on real_interval[&0,b]) /\
     (!s. abs s <= &1 ==> ((\y. ns_momS Fn Un y s) ---> &0) at_posinfinity)
     ==> !s. abs s <= &1
             ==> ns_momS Fn Un x s = ns_momS Fn Un x (&0) /\
                 &0 <= ns_momS Fn Un x s /\
                 ns_momS Fn Un x s <= cex pow 2 * x rpow (--(&2 * h)) / (&4 * h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. x <= y
        ==> (\t. ns_profE Fn t (&0) pow 2 / &2) real_integrable_on real_interval[x,y] /\
            real_integral (real_interval[x,y])
              (\t. ns_pv Un t (&0) pow 2 - ns_profE Fn t (&0) pow 2 / &2) =
            --(real_integral (real_interval[x,y]) (\t. ns_profE Fn t (&0) pow 2 / &2)) /\
            &0 <= real_integral (real_interval[x,y]) (\t. ns_profE Fn t (&0) pow 2 / &2) /\
            real_integral (real_interval[x,y]) (\t. ns_profE Fn t (&0) pow 2 / &2) <=
            cex pow 2 * x rpow (--(&2 * h)) / (&4 * h)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\t. ns_profE Fn t (&0) pow 2 / &2) real_integrable_on real_interval[x,y]`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
      EXISTS_TAC `\t. --(ns_pv Un t (&0) pow 2 - ns_profE Fn t (&0) pow 2 / &2)` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
        SUBGOAL_THEN `ns_pv Un t (&0) = &0` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INTEGRABLE_NEG THEN
        MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN
        EXISTS_TAC `real_interval[&0,y]` THEN CONJ_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[REAL_ABS_0; REAL_POS] THEN
          ASM_REAL_ARITH_TAC;
          REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\t. ns_profE Fn t (&0) pow 2 / &2`; `real_interval[x,y]`]
             REAL_INTEGRAL_NEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
      X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ns_pv Un t (&0) = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`&2 * h`; `x:real`; `y:real`] NS_T46L49H_RPOW_IVL2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `cex pow 2 / &2` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `cex pow 2 / &2 * (x rpow (--(&2 * h)) - y rpow (--(&2 * h))) / (&2 * h)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
      MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[real_integrable_on] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPECL [`ns_profE Fn t (&0)`; `cex:real`; `t:real`; `&1 / &2 + h`]
             NS_T46L49H_SQ_BOUND) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[];
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `--(&2 * (&1 / &2 + h)) = --(&1 + &2 * h)`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= y rpow (--(&2 * h))` ASSUME_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= cex pow 2 * y rpow (--(&2 * h)) / (&4 * h)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cex pow 2 / &2 * (x rpow (--(&2 * h)) - y rpow (--(&2 * h))) / (&2 * h) =
      cex pow 2 * x rpow (--(&2 * h)) / (&4 * h) - cex pow 2 * y rpow (--(&2 * h)) / (&4 * h)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD; REAL_ARITH_TAC];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "yb") THEN
  SUBGOAL_THEN
   `!s. abs s <= &1
        ==> ((\y. real_integral (real_interval[x,y]) (\t. ns_profE Fn t (&0) pow 2 / &2))
             ---> ns_momS Fn Un x s) at_posinfinity`
  (LABEL_TAC "lim") THENL
   [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\y. ns_momS Fn Un x s - ns_momS Fn Un y s` THEN CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `x:real` THEN
      X_GEN_TAC `y:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
      BETA_TAC THEN REWRITE_TAC[ns_momS] THEN
      MP_TAC(ISPECL [`\t. ns_pv Un t s pow 2 - ns_profE Fn t s pow 2 / &2`; `&0`; `y:real`;
                     `x:real`] REAL_INTEGRAL_COMBINE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term (aconv `real_integrable_on`)) (concl th))) THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `real_integral (real_interval[x,y])
          (\t. ns_pv Un t s pow 2 - ns_profE Fn t s pow 2 / &2) =
        real_integral (real_interval[x,y])
          (\t. ns_pv Un t (&0) pow 2 - ns_profE Fn t (&0) pow 2 / &2)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `t:real` THEN
        REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `ns_pv Un t s = &0 /\ ns_pv Un t (&0) = &0 /\
                      ns_profE Fn t s = ns_profE Fn t (&0)`
          (fun th -> REWRITE_TAC[th]) THEN
        REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "yb" (MP_TAC o SPEC `y:real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC;
      MP_TAC(ISPECL [`at_posinfinity`; `\y:real. ns_momS Fn Un x s`;
                     `\y. ns_momS Fn Un y s`; `ns_momS Fn Un x s`; `&0`] REALLIM_SUB) THEN
      REWRITE_TAC[REALLIM_CONST] THEN BETA_TAC THEN REWRITE_TAC[REAL_SUB_RZERO] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `at_posinfinity`)) (concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_momS Fn Un x s = ns_momS Fn Un x (&0)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_UNIQUE) THEN
    EXISTS_TAC
      `\y. real_integral (real_interval[x,y]) (\t. ns_profE Fn t (&0) pow 2 / &2)` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN CONJ_TAC THEN
    USE_THEN "lim" MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_ABS_0; REAL_POS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_LBOUND);
    MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_UBOUND)] THEN
  EXISTS_TAC
    `\y. real_integral (real_interval[x,y]) (\t. ns_profE Fn t (&0) pow 2 / &2)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY; EVENTUALLY_AT_POSINFINITY] THEN
  (CONJ_TAC THENL
    [USE_THEN "lim" MATCH_MP_TAC THEN REWRITE_TAC[REAL_ABS_0; REAL_POS];
     EXISTS_TAC `x:real` THEN X_GEN_TAC `y:real` THEN REWRITE_TAC[real_ge] THEN
     DISCH_TAC THEN BETA_TAC THEN USE_THEN "yb" (MP_TAC o SPEC `y:real`) THEN
     ASM_SIMP_TAC[]]));;

let NS_T46L49H_RPOW_HALF2 = prove
 (`!q x. &0 < q /\ &0 < x
         ==> ((\t. t rpow (--(&1 + q))) has_real_integral (x rpow (--q) / q)) {t | x <= t}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&1 + q`; `x:real`] NS_T46L49H_RPOW_HALFLINE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&1 - (&1 + q) = --q`; REAL_ARITH `(&1 + q) - &1 = q`]);;

let NS_T46L49H_INV_SQRT2_POW2 = prove
 (`inv(sqrt(&2)) pow 2 = &1 / &2`,
  REWRITE_TAC[REAL_POW_INV] THEN SIMP_TAC[SQRT_POW_2; REAL_POS] THEN REAL_ARITH_TAC);;

let NS_T46L49H_PBACK = prove
 (`!(Fn:real^2->real^1) (Pi0:real->real) cex h xc x.
     &0 < h /\ &0 < xc /\ xc <= x /\ &0 <= cex /\
     (!t s. xc <= t ==> ns_pv Fn t s = ns_pv Fn t (&0)) /\
     (!t. xc <= t ==> abs(ns_pv Fn t (&0)) <= (cex * inv(sqrt(&2))) * t rpow (--(&1 + h))) /\
     (!b s. &0 <= b /\ abs s <= &1
            ==> (\t. ns_pv Fn t s pow 2) real_integrable_on real_interval[&0,b]) /\
     (!s. abs s <= &1
          ==> (\t. ns_pv Fn t s pow 2) real_integrable_on {t | &0 <= t} /\
              Pi0 s = --(real_integral {t | &0 <= t} (\t. ns_pv Fn t s pow 2)))
     ==> !s. abs s <= &1
             ==> Pi0 s + ns_momCp Fn x s = Pi0 (&0) + ns_momCp Fn x (&0) /\
                 --(cex pow 2 * x rpow (--(&1 + &2 * h)) / (&2 * (&1 + &2 * h))) <=
                 Pi0 s + ns_momCp Fn x s /\
                 Pi0 s + ns_momCp Fn x s <= &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. abs s <= &1
        ==> (\t. ns_pv Fn t (&0) pow 2) real_integrable_on {t | x <= t} /\
            Pi0 s + ns_momCp Fn x s =
            --(real_integral {t | x <= t} (\t. ns_pv Fn t (&0) pow 2))`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o check (fun th ->
      can (find_term (aconv `Pi0:real->real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\t. ns_pv Fn t s pow 2`; `\t. ns_pv Fn t (&0) pow 2`; `x:real`]
           NS_T46L49H_HALFLINE_REP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `b:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term (aconv `real_interval[&0,b]`)) (concl th))) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ns_momCp] THEN
    UNDISCH_TAC `real_integral (real_interval [&0,x]) (\t. ns_pv Fn t s pow 2) =
      real_integral {t | &0 <= t} (\t. ns_pv Fn t s pow 2) -
      real_integral {t | x <= t} (\t. ns_pv Fn t (&0) pow 2)` THEN
    NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  REMOVE_THEN "key" (fun th -> MP_TAC(SPEC `s:real` th) THEN MP_TAC(SPEC `&0` th)) THEN
  ASM_REWRITE_TAC[REAL_ABS_0; REAL_POS] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= real_integral {t | x <= t} (\t. ns_pv Fn t (&0) pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `&0 <= real_integral {t | x <= t} (\t. ns_pv Fn t (&0) pow 2)` THEN
    NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC] THEN
  MP_TAC(SPECL [`&1 + &2 * h`; `x:real`] NS_T46L49H_RPOW_HALF2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `cex pow 2 / &2` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `real_integral {t | x <= t} (\t. ns_pv Fn t (&0) pow 2) <=
    cex pow 2 / &2 * x rpow (--(&1 + &2 * h)) / (&1 + &2 * h)`
  MP_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
    MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[real_integrable_on] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ns_pv Fn t (&0)`; `cex * inv(sqrt(&2))`; `t:real`; `&1 + h`]
           NS_T46L49H_SQ_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
        MATCH_MP_TAC SQRT_POS_LE THEN REAL_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL; NS_T46L49H_INV_SQRT2_POW2;
                REAL_ARITH `--(&2 * (&1 + h)) = --(&1 + &1 + &2 * h)`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `cex pow 2 / &2 * x rpow (--(&1 + &2 * h)) / (&1 + &2 * h) =
                cex pow 2 * x rpow (--(&1 + &2 * h)) / (&2 * (&1 + &2 * h))` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD;
    NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC]);;

let NS_T46L49H_ABS_FO = prove
 (`!c P f rho. &0 <= c /\ &0 <= P /\ &1 - rho <= f /\ f <= &1 /\ rho <= &1
               ==> abs(c * P * f) <= c * P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= c * P` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= f` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

let NS_T46L49H_REF_SP = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1).
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un
     ==> !x eta. xc <= x /\ abs eta <= &1
           ==> ns_momS Fn Un x eta = ns_momS Fn Un x (&0) /\
               &0 <= ns_momS Fn Un x eta /\
               ns_momS Fn Un x eta <= cex pow 2 * x rpow (--(&2 * h)) / (&4 * h) /\
               Pi0 eta + ns_momCp Fn x eta = Pi0 (&0) + ns_momCp Fn x (&0) /\
               --(cex pow 2 * x rpow (--(&1 + &2 * h)) / (&2 * (&1 + &2 * h))) <=
               Pi0 eta + ns_momCp Fn x eta /\
               Pi0 eta + ns_momCp Fn x eta <= &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_BASICS th) THEN
                       STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_FCL th) THEN
                       STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_SMOOTH th) THEN
                       MP_TAC th) THEN
  REWRITE_TAC[ns_l49_ref] THEN STRIP_TAC THEN
  X_GEN_TAC `x:real` THEN X_GEN_TAC `eta:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!b s. &0 <= b /\ abs s <= &1 ==> ns_l49h_int5 Fn Un b s` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`b:real`; `s:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (aconv `ns_l49h_int5`)) (concl th) && is_forall (concl th))) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `abs s <= &1` THEN UNDISCH_TAC `&1 < r` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. xc <= t ==> ns_profE Fn t (&0) = cex * t rpow (--(&1 / &2 + h)) *
                                 ns_l49_fo rho (log(t / xtail))` ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM(MATCH_ACCEPT_TAC o SPECL [`t:real`; `&0`] o
      check (fun th -> can (find_term (aconv `ns_l49_fo`)) (concl th) &&
                       can (find_term (aconv `ns_profE`)) (concl th)));
    ALL_TAC] THEN
  SUBGOAL_THEN `!t s. xc <= t ==> ns_profE Fn t s = ns_profE Fn t (&0)` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:real`; `s:real`] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      let th' = check (fun th -> can (find_term (aconv `ns_l49_fo`)) (concl th) &&
                       can (find_term (aconv `ns_profE`)) (concl th) &&
                       length (fst (strip_forall (concl th))) = 2) th in
      REWRITE_TAC[MP (SPECL [`t:real`; `s:real`] th') (ASSUME `xc <= t`);
                  MP (SPECL [`t:real`; `&0`] th') (ASSUME `xc <= t`)]);
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 < xc` THEN UNDISCH_TAC `xc <= x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Fn:real^2->real^1`; `Un:real^2->real^1`; `cex:real`; `h:real`; `xc:real`;
                 `x:real`] NS_T46L49H_SBACK) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `&1 < xc` THEN REAL_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `&0 < cex` THEN REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`t:real`; `s:real`] THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        aconv (concl th) `!x eta. xv <= x ==> ns_pv (Un:real^2->real^1) x eta = &0`)) THEN
      UNDISCH_TAC `xv <= xc` THEN UNDISCH_TAC `xc <= t` THEN REAL_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        let th' = check (fun th -> can (find_term (aconv `ns_l49_fo`)) (concl th) &&
                         can (find_term (aconv `ns_profE`)) (concl th) &&
                         length (fst (strip_forall (concl th))) = 1) th in
        REWRITE_TAC[MP (SPEC `t:real` th') (ASSUME `xc <= t`)]) THEN
      MATCH_MP_TAC NS_T46L49H_ABS_FO THEN EXISTS_TAC `rho:real` THEN
      MP_TAC(SPECL [`rho:real`; `log(t / xtail)`] NS_T46L49H_FO_PROPS) THEN
      ANTS_TAC THENL [UNDISCH_TAC `&0 < rho` THEN REAL_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `&0 < cex` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC RPOW_POS_LE THEN UNDISCH_TAC `&1 < xc` THEN UNDISCH_TAC `xc <= t` THEN
        REAL_ARITH_TAC;
        UNDISCH_TAC `rho <= h / &100` THEN UNDISCH_TAC `h < &1 / &100` THEN REAL_ARITH_TAC];
      MAP_EVERY X_GEN_TAC [`b:real`; `s:real`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`b:real`; `s:real`] o check (fun th ->
        can (find_term (aconv `ns_l49h_int5`)) (concl th) &&
        can (find_term (aconv `abs s <= &1`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[ns_l49h_int5]];
      X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `s:real` o check (fun th ->
        can (find_term (aconv `at_posinfinity`)) (concl th) && is_forall (concl th))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `eta:real`) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`Fn:real^2->real^1`; `Pi0:real->real`; `cex:real`; `h:real`; `xc:real`;
                 `x:real`] NS_T46L49H_PBACK) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `&1 < xc` THEN REAL_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `&0 < cex` THEN REAL_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        let th' = check (fun th -> can (find_term (aconv `inv(sqrt(&2))`)) (concl th) &&
                         can (find_term (aconv `(<):real->real->bool`)) (concl th) &&
                         not (can (find_term (aconv `exp(&1)`)) (concl th)) &&
                         not (can (find_term (aconv `exp(&3)`)) (concl th))) th in
        MP_TAC(MP (SPEC `t:real` th') (ASSUME `xc <= t`))) THEN
      REWRITE_TAC[REAL_MUL_ASSOC] THEN REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`b:real`; `s:real`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`b:real`; `s:real`] o check (fun th ->
        can (find_term (aconv `ns_l49h_int5`)) (concl th) &&
        can (find_term (aconv `abs s <= &1`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[ns_l49h_int5]];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `eta:real`) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SIMP_TAC[]);;

(* The edit with Fn evaluated at eta = 0 (equal to the edit, since Fn is     *)
(* eta-independent beyond xc and the edit vanishes before 2 xc) and its    *)
(* eta-derivative.                                                          *)
let ns_l49h_dz = new_definition
 `ns_l49h_dz (Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) t e =
    ns_pv Fn t (&0) * ns_l49h_chi xt t * (Hx(&2 * ns_dd e / (XR * t)) - &1) +
    (c(lift e))$1 * ns_l49h_bump xc 1 t + (c(lift e))$2 * ns_l49h_bump xc 2 t +
    (c(lift e))$3 * ns_l49h_bump xc 3 t`;;

let ns_l49h_dzd = new_definition
 `ns_l49h_dzd (DHx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) t e =
    ns_pv Fn t (&0) * ns_l49h_chi xt t *
      ((--(&4 * e) / (XR * t)) * DHx(&2 * ns_dd e / (XR * t))) +
    (partial_derivative 1 c (lift e))$1 * ns_l49h_bump xc 1 t +
    (partial_derivative 1 c (lift e))$2 * ns_l49h_bump xc 2 t +
    (partial_derivative 1 c (lift e))$3 * ns_l49h_bump xc 3 t`;;

let NS_T46L49H_DZ_ZERO = prove
 (`!(Hx:real->real) DHx (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) t e.
     &0 < xc /\ &0 < xt /\ &7 * xc <= exp(&1 / &5) * xt /\ t < &2 * xc
     ==> ns_l49h_dz Hx Fn xt xc XR c t e = &0 /\
         ns_l49h_dzd DHx Fn xt xc XR c t e = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49h_chi xt t = &0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`xt:real`; `t:real`] NS_T46L49H_CHI_PROPS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. 1 <= i ==> ns_l49h_bump xc i t = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xc:real`; `i:num`; `t:real`] NS_T46L49H_LBUMP_PROPS) THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN DISJ1_TAC THEN
    SUBGOAL_THEN `&1 <= &i` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&2 * &1 * xc <= &2 * &i * xc` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_l49h_dz; ns_l49h_dzd; ARITH_RULE `1 <= 1 /\ 1 <= 2 /\ 1 <= 3`] THEN
  REAL_ARITH_TAC);;

let NS_T46L49H_DZ_AGREE = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) t e.
     &0 < xc /\ &0 < xt /\ &7 * xc <= exp(&1 / &5) * xt /\
     (!x eta. xc <= x ==> ns_pv Fn x eta = ns_pv Fn x (&0))
     ==> ns_l49h_dF Hx Fn xt xc XR c t e = ns_l49h_dz Hx Fn xt xc XR c t e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `xc <= t` THENL
   [SUBGOAL_THEN `ns_pv Fn t e = ns_pv Fn t (&0)`
      (fun th -> REWRITE_TAC[ns_l49h_dF; ns_l49h_dz; th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `t < &2 * xc` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`; `XR:real`;
                 `c:real^1->real^3`; `t:real`; `e:real`] NS_T46L49H_DF_REGIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`Hx:real->real`; `Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`;
                 `XR:real`; `c:real^1->real^3`; `t:real`; `e:real`] NS_T46L49H_DZ_ZERO) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])]);;

let NS_T46L49H_DZ_DERIV = prove
 (`!(Hx:real->real) DHx (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) t e.
     (!z. (Hx has_real_derivative DHx z) (atreal z)) /\ c differentiable (at (lift e))
     ==> ((\e. ns_l49h_dz Hx Fn xt xc XR c t e) has_real_derivative
          ns_l49h_dzd DHx Fn xt xc XR c t e) (atreal e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49h_dz; ns_l49h_dzd] THEN
  SUBGOAL_THEN
   `((\e. Hx(&2 * ns_dd e / (XR * t))) has_real_derivative
     (--(&4 * e) / (XR * t)) * DHx(&2 * ns_dd e / (XR * t))) (atreal e)`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP
      (GEN `f':real` (SPEC `e:real` (CONJUNCT2
        (MATCH_MP (ISPECL [`\e. &2 * ns_dd e / (XR * t)`; `Hx:real->real`]
                          HAS_REAL_DERIVATIVE_CHAIN_UNIV)
                  (ASSUME `!z. (Hx has_real_derivative DHx z) (atreal z)`)))))
      (SPECL [`XR * t`; `e:real`] NS_T46L49H_QE_DERIV)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_SUB_RZERO] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST];
    REPEAT(MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC) THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_ATREAL THEN
    MATCH_MP_TAC NS_T46L49H_R1_DERIV THEN ASM_REWRITE_TAC[]]);;


(* Fragment f13: bounds for the edit dz (Fn at eta = 0) and its eta-derivative, and   *)
(* the slices of the edit integrands gI, gC, gS along eta (values and eta-derivatives). *)

let NS_T46L49H_Z_BOUND = prove
 (`!XR t e. &0 < XR /\ &1 <= t /\ abs e <= &1
            ==> abs(&2 * ns_dd e / (XR * t)) <= &2 / XR /\
                abs(--(&4 * e) / (XR * t)) <= &4 / XR`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < XR * t` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_dd e) <= &1` ASSUME_TAC THENL
   [REWRITE_TAC[ns_dd] THEN
    SUBGOAL_THEN `e pow 2 <= &1 pow 2` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_ONE]] THEN
    MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_dd e) / (XR * t) <= &1 / XR /\ abs e / (XR * t) <= &1 / XR`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `&1 / XR * XR * t = t` (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `&0 < XR` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_NUM;
               REAL_ARITH `&0 < x ==> abs x = x`] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_T46L49H_PROD_BOUND = prove
 (`!a b A B. abs a <= A /\ abs b <= B ==> abs(a * b) <= A * B`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_T46L49H_BSUM_BOUND = prove
 (`!c1 c2 c3 b1 b2 b3 k.
     abs c1 <= k /\ abs c2 <= k /\ abs c3 <= k /\
     &0 <= b1 /\ b1 <= &1 /\ &0 <= b2 /\ b2 <= &1 /\ &0 <= b3 /\ b3 <= &1
     ==> abs(c1 * b1 + c2 * b2 + c3 * b3) <= &3 * k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(c1 * b1) <= k * &1 /\ abs(c2 * b2) <= k * &1 /\ abs(c3 * b3) <= k * &1`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_T46L49H_DZ_BOUND = prove
 (`!(Hx:real->real) DHx (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) t e Ac MH K.
     &2 <= XR /\ &0 <= MH /\ abs e <= &1 /\
     abs(ns_pv Fn t (&0) * ns_l49h_chi xt t) <= Ac /\
     (~(ns_l49h_chi xt t = &0) ==> &1 <= t) /\
     (!z. abs z <= &1 ==> abs(Hx z - &1) <= MH * abs z /\ abs(DHx z) <= MH) /\
     (!i. 1 <= i /\ i <= 3
          ==> abs((c(lift e))$i) <= K / XR /\
              abs((partial_derivative 1 c (lift e))$i) <= K / XR)
     ==> abs(ns_l49h_dz Hx Fn xt xc XR c t e) <= (&2 * Ac * MH + &3 * K) / XR /\
         abs(ns_l49h_dzd DHx Fn xt xc XR c t e) <= (&4 * Ac * MH + &3 * K) / XR`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= Ac` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(ns_pv Fn t (&0) * ns_l49h_chi xt t)` THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(((c:real^1->real^3)(lift e))$1 * ns_l49h_bump xc 1 t + ((c:real^1->real^3)(lift e))$2 * ns_l49h_bump xc 2 t +
        ((c:real^1->real^3)(lift e))$3 * ns_l49h_bump xc 3 t) <= &3 * (K / XR) /\
    abs((partial_derivative 1 (c:real^1->real^3) (lift e))$1 * ns_l49h_bump xc 1 t +
        (partial_derivative 1 (c:real^1->real^3) (lift e))$2 * ns_l49h_bump xc 2 t +
        (partial_derivative 1 (c:real^1->real^3) (lift e))$3 * ns_l49h_bump xc 3 t) <= &3 * (K / XR)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`xc:real`; `1`; `t:real`] NS_T46L49H_LBUMP_PROPS) THEN
    MP_TAC(SPECL [`xc:real`; `2`; `t:real`] NS_T46L49H_LBUMP_PROPS) THEN
    MP_TAC(SPECL [`xc:real`; `3`; `t:real`] NS_T46L49H_LBUMP_PROPS) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49H_BSUM_BOUND THEN ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49h_dz; ns_l49h_dzd] THEN
  ASM_CASES_TAC `ns_l49h_chi xt t = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID] THEN
    SUBGOAL_THEN `&0 <= &2 * Ac * MH / XR /\ &0 <= &4 * Ac * MH / XR` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `abs(((c:real^1->real^3)(lift e))$1 * ns_l49h_bump xc 1 t + ((c:real^1->real^3)(lift e))$2 * ns_l49h_bump xc 2 t +
        ((c:real^1->real^3)(lift e))$3 * ns_l49h_bump xc 3 t) <= &3 * (K / XR)` THEN
    UNDISCH_TAC `abs((partial_derivative 1 (c:real^1->real^3) (lift e))$1 * ns_l49h_bump xc 1 t +
        (partial_derivative 1 (c:real^1->real^3) (lift e))$2 * ns_l49h_bump xc 2 t +
        (partial_derivative 1 (c:real^1->real^3) (lift e))$3 * ns_l49h_bump xc 3 t) <= &3 * (K / XR)` THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp (concl th) &&
     can (find_term (aconv `&1 <= t`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`XR:real`; `t:real`; `e:real`] NS_T46L49H_Z_BOUND) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&2 * ns_dd e / (XR * t)` o check (fun th ->
    can (find_term (aconv `MH:real`)) (concl th) && is_forall (concl th))) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 / XR` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&2 <= XR ==> &0 < XR`] THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `abs(ns_pv Fn t (&0) * ns_l49h_chi xt t * (Hx(&2 * ns_dd e / (XR * t)) - &1)) <=
    Ac * (MH * (&2 / XR)) /\
    abs(ns_pv Fn t (&0) * ns_l49h_chi xt t *
        ((--(&4 * e) / (XR * t)) * DHx(&2 * ns_dd e / (XR * t)))) <= Ac * ((&4 / XR) * MH)`
  MP_TAC THENL
   [CONJ_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `MH * abs(&2 * ns_dd e / (XR * t))` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `abs(((c:real^1->real^3)(lift e))$1 * ns_l49h_bump xc 1 t + ((c:real^1->real^3)(lift e))$2 * ns_l49h_bump xc 2 t +
      ((c:real^1->real^3)(lift e))$3 * ns_l49h_bump xc 3 t) <= &3 * (K / XR)` THEN
  UNDISCH_TAC `abs((partial_derivative 1 (c:real^1->real^3) (lift e))$1 * ns_l49h_bump xc 1 t +
      (partial_derivative 1 (c:real^1->real^3) (lift e))$2 * ns_l49h_bump xc 2 t +
      (partial_derivative 1 (c:real^1->real^3) (lift e))$3 * ns_l49h_bump xc 3 t) <= &3 * (K / XR)` THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_T46L49H_LINE_SQ_DERIV = prove
 (`!f f' x a. (f has_real_derivative f') (atreal x)
              ==> ((\y. a * f y + f y pow 2) has_real_derivative (a * f' + &2 * f x * f'))
                  (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a * f' + &2 * (f:real->real) x * f' = a * f' + &2 * f x pow (2 - 1) * f'`
  SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_POW_ATREAL THEN ASM_REWRITE_TAC[]]);;

let NS_T46L49H_G_PV = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) xt xc XR (c:real^1->real^3) t e.
     &0 < xc /\ &0 < xt /\ &7 * xc <= exp(&1 / &5) * xt /\
     (!x eta. xc <= x ==> ns_pv Fn x eta = ns_pv Fn x (&0))
     ==> ns_pv (ns_l49h_gI Hx Fn xt xc XR c) t e =
           (&2 * t) * ns_l49h_dz Hx Fn xt xc XR c t e /\
         ns_pv (ns_l49h_gC Hx Fn xt xc XR c) t e =
           (&2 * ns_pv Fn t (&0)) * ns_l49h_dz Hx Fn xt xc XR c t e +
           ns_l49h_dz Hx Fn xt xc XR c t e pow 2 /\
         ns_pv (ns_l49h_gS Hx Fn xt xc XR c) t e =
           t * ((&2 * ns_pv Fn t (&0)) * ns_l49h_dz Hx Fn xt xc XR c t e +
                ns_l49h_dz Hx Fn xt xc XR c t e pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_pv (ns_l49h_gI Hx Fn xt xc XR c) t e = &2 * t * ns_l49h_dF Hx Fn xt xc XR c t e /\
    ns_pv (ns_l49h_gC Hx Fn xt xc XR c) t e =
      &2 * ns_pv Fn t e * ns_l49h_dF Hx Fn xt xc XR c t e +
      ns_l49h_dF Hx Fn xt xc XR c t e pow 2 /\
    ns_pv (ns_l49h_gS Hx Fn xt xc XR c) t e =
      t * (&2 * ns_pv Fn t e * ns_l49h_dF Hx Fn xt xc XR c t e +
           ns_l49h_dF Hx Fn xt xc XR c t e pow 2)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ns_pv; ns_l49h_gI; ns_l49h_gC; ns_l49h_gS; LIFT_DROP; VECTOR_2]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`; `XR:real`;
                 `c:real^1->real^3`; `t:real`; `e:real`] NS_T46L49H_DZ_AGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `xc <= t` THENL
   [SUBGOAL_THEN `ns_pv Fn t e = ns_pv Fn t (&0)` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; REAL_ARITH_TAC];
    MP_TAC(ISPECL [`Hx:real->real`; `Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`;
                   `XR:real`; `c:real^1->real^3`; `t:real`; `e:real`] NS_T46L49H_DZ_ZERO) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])] THEN
    REAL_ARITH_TAC]);;

let NS_T46L49H_G_PETA = prove
 (`!(Hx:real->real) DHx (Fn:real^2->real^1) (Un:real^2->real^1) xt xc xv XR
    (c:real^1->real^3) r t e.
     ns_l49h_ectx Hx Fn Un xt xc xv XR c r /\
     (!x eta. xc <= x ==> ns_pv Fn x eta = ns_pv Fn x (&0)) /\
     (!z. (Hx has_real_derivative DHx z) (atreal z)) /\ abs e <= &1 /\ &1 < r
     ==> ns_peta (ns_l49h_gI Hx Fn xt xc XR c) t e =
           (&2 * t) * ns_l49h_dzd DHx Fn xt xc XR c t e /\
         ns_peta (ns_l49h_gC Hx Fn xt xc XR c) t e =
           (&2 * ns_pv Fn t (&0)) * ns_l49h_dzd DHx Fn xt xc XR c t e +
           &2 * ns_l49h_dz Hx Fn xt xc XR c t e * ns_l49h_dzd DHx Fn xt xc XR c t e /\
         ns_peta (ns_l49h_gS Hx Fn xt xc XR c) t e =
           t * ((&2 * ns_pv Fn t (&0)) * ns_l49h_dzd DHx Fn xt xc XR c t e +
                &2 * ns_l49h_dz Hx Fn xt xc XR c t e * ns_l49h_dzd DHx Fn xt xc XR c t e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46L49H_ECTX_SMOOTH) THEN
  MP_TAC(ASSUME `ns_l49h_ectx Hx Fn Un xt xc xv XR c r`) THEN
  REWRITE_TAC[ns_l49h_ectx] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:real^1->real^3) differentiable (at (lift e))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `O:real^1->bool` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Hx:real->real`; `DHx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`;
                 `XR:real`; `c:real^1->real^3`; `t:real`; `e:real`] NS_T46L49H_DZ_DERIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE[ETA_AX] th)) THEN
  SUBGOAL_THEN
   `!s. ns_pv (ns_l49h_gI Hx Fn xt xc XR c) t s =
          (&2 * t) * ns_l49h_dz Hx Fn xt xc XR c t s /\
        ns_pv (ns_l49h_gC Hx Fn xt xc XR c) t s =
          (&2 * ns_pv Fn t (&0)) * ns_l49h_dz Hx Fn xt xc XR c t s +
          ns_l49h_dz Hx Fn xt xc XR c t s pow 2 /\
        ns_pv (ns_l49h_gS Hx Fn xt xc XR c) t s =
          t * ((&2 * ns_pv Fn t (&0)) * ns_l49h_dz Hx Fn xt xc XR c t s +
               ns_l49h_dz Hx Fn xt xc XR c t s pow 2)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_T46L49H_G_PV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `vector[t:real; e] IN {w:real^2 | abs(w$2) < r}` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46L49H_PETA_LINE THEN
  EXISTS_TAC `{w:real^2 | abs(w$2) < r}` THEN ASM_REWRITE_TAC[NS_T46L49H_OPEN_ESTRIP] THENL
   [EXISTS_TAC `\s. (&2 * t) * ns_l49h_dz Hx Fn xt xc XR c t s`;
    EXISTS_TAC `\s. (&2 * ns_pv Fn t (&0)) * ns_l49h_dz Hx Fn xt xc XR c t s +
                    ns_l49h_dz Hx Fn xt xc XR c t s pow 2`;
    EXISTS_TAC `\s. t * ((&2 * ns_pv Fn t (&0)) * ns_l49h_dz Hx Fn xt xc XR c t s +
                         ns_l49h_dz Hx Fn xt xc XR c t s pow 2)`] THEN
  (CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  TRY(MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
  TRY(MATCH_MP_TAC NS_T46L49H_LINE_SQ_DERIV) THEN
  ASM_REWRITE_TAC[]);;


(* Fragment f14: pure arithmetic for the edited-region cone: the a-bound (A_ARITH), *)
(* the Q lower bound (P1_ARITH), the N bound (P2_ARITH) and the cone test with      *)
(* bs = 0 (NCONE_ARITH).                                                            *)

let NS_T46L49H_A_ARITH = prove
 (`!P Pd m md be bed x h eps.
     &0 < P /\ &0 < x /\ &0 <= h /\ h <= &1 /\ &0 <= eps /\ eps <= &1 / &16 /\
     x * Pd = --(&1 + h) * P /\
     abs(m - &1) <= eps /\ abs(x * md) <= eps /\ abs be <= eps * P /\ abs(x * bed) <= eps * P
     ==> abs((P * m + be) - P) <= &2 * eps * P /\
         abs(--(&2 * x * (Pd * m + P * md + bed) / (P * m + be)) - (&2 + &2 * h)) <= &12 * eps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(P * (m - &1)) <= P * eps` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < P ==> abs P = P`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((P * m + be) - P) <= &2 * eps * P` ASSUME_TAC THENL
   [UNDISCH_TAC `abs(P * (m - &1)) <= P * eps` THEN UNDISCH_TAC `abs be <= eps * P` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&2 * eps * P <= P / &8` ASSUME_TAC THENL
   [SUBGOAL_THEN `eps * P <= (&1 / &16) * P` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&7 / &8 * P <= P * m + be` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < P * m + be` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `--(&2 * x * (Pd * m + P * md + bed) / (P * m + be)) - (&2 + &2 * h) =
    (--(&2) * (P * (x * md)) - &2 * (x * bed) - (&2 + &2 * h) * be) / (P * m + be)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < P * m + be` THEN UNDISCH_TAC `x * Pd = --(&1 + h) * P` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `abs(P * (x * md)) <= P * eps` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < P ==> abs P = P`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&2 + &2 * h) * be) <= &4 * (eps * P)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `eps * (&7 / &8 * P) <= eps * (P * m + be)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `abs(P * (x * md)) <= P * eps` THEN
  UNDISCH_TAC `abs((&2 + &2 * h) * be) <= &4 * (eps * P)` THEN
  UNDISCH_TAC `abs(x * bed) <= eps * P` THEN REAL_ARITH_TAC);;

let NS_T46L49H_P1_ARITH = prove
 (`!h rho x Y H Ir dI dIe eta eps.
     &0 < rho /\ rho <= &1 /\ &0 <= h /\ h <= &1 / &2 /\ abs eta <= &1 /\
     &0 < Y /\ &0 <= eps /\ eps <= rho / &100 /\ &0 < x /\
     (&1 + rho) * Y <= (&1 - h) * Ir /\
     abs dI <= eps * Y /\ abs dIe <= eps * Y /\ abs(x * H - Y) <= &2 * eps * Y
     ==> &0 < x * H /\
         rho / &2 <= --(&1) + ((&1 - h) * (Ir + dI) - (&1 / &2 - h) * eta * dIe) / (x * H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `eps * Y <= rho / &100 * Y` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `rho / &100 * Y <= Y / &100` ASSUME_TAC THENL
   [SUBGOAL_THEN `rho * Y <= &1 * Y` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x * H` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs((&1 - h) * dI) <= eps * Y` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&1 / &2 - h) * eta * dIe) <= &1 * &1 * (eps * Y)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `rho / &2 + &1 <= ((&1 - h) * (Ir + dI) - (&1 / &2 - h) * eta * dIe) / (x * H)`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN `(rho / &2 + &1) * (x * H) <= (rho / &2 + &1) * ((&1 + &2 * eps) * Y)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `rho * (eps * Y) <= &1 * (eps * Y)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `eps * Y <= rho / &100 * Y` THEN
  UNDISCH_TAC `abs((&1 - h) * dI) <= eps * Y` THEN
  UNDISCH_TAC `abs((&1 / &2 - h) * eta * dIe) <= &1 * &1 * (eps * Y)` THEN
  UNDISCH_TAC `(&1 + rho) * Y <= (&1 - h) * Ir` THEN
  REAL_ARITH_TAC);;

let NS_T46L49H_DD_BOUND = prove
 (`!eta. abs eta <= &1 ==> &0 <= ns_dd eta /\ ns_dd eta <= &1`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_dd] THEN
  SUBGOAL_THEN `eta pow 2 <= &1 pow 2` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_ONE]] THEN
  MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let NS_T46L49H_P2_ARITH = prove
 (`!h rho x u Eh Sr S Se Pr Pp Pe eta dl.
     &0 < h /\ h <= &1 / &100 /\ &0 < rho /\ rho <= &1 / &100 /\ &1 <= x /\
     abs eta <= &1 /\ &0 < u /\ u <= rho * h /\
     &0 <= Sr /\ &4 * h * Sr <= x * u pow 2 /\
     abs Pr * (&2 * (&1 + &2 * h)) <= u pow 2 /\
     &0 <= dl /\ dl <= rho * u / &25 /\
     abs(S - Sr) <= dl /\ abs Se <= dl /\ abs(Pp - Pr) <= dl /\ abs Pe <= dl /\
     (&1 - rho) * u / &2 <= Eh
     ==> abs((&4 * h * eta * S - ns_dd eta * Se) / x +
             &4 * (&1 / &2 + h) * eta * Pp - ns_dd eta * Pe) <= rho / &2 * Eh`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `eta:real` NS_T46L49H_DD_BOUND) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(&4 * h * eta * S - ns_dd eta * Se) <= x * u pow 2 + (&4 * h + &1) * dl`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `abs((&4 * h) * (eta * S)) <= (&4 * h) * (&1 * (Sr + dl))` MP_TAC THENL
     [MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(ns_dd eta * Se) <= &1 * dl` MP_TAC THENL
     [MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&4 * h * Sr <= x * u pow 2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&4 * h * eta * S - ns_dd eta * Se) / x) <= u pow 2 + (&4 * h + &1) * dl`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `(&4 * h + &1) * dl <= ((&4 * h + &1) * dl) * x` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    UNDISCH_TAC `abs(&4 * h * eta * S - ns_dd eta * Se) <= x * u pow 2 + (&4 * h + &1) * dl` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&4 * (&1 / &2 + h)) * (eta * Pp)) <=
                (&2 * (&1 + &2 * h)) * (&1 * (abs Pr + dl))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_dd eta * Pe) <= &1 * dl` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `u pow 2 <= (rho * h) * u` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(rho * h) * u <= (rho * u) / &100` ASSUME_TAC THENL
   [SUBGOAL_THEN `h * (rho * u) <= (&1 / &100) * (rho * u)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `h * dl <= dl / &100` ASSUME_TAC THENL
   [SUBGOAL_THEN `h * dl <= (&1 / &100) * dl` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `h * abs Pr <= abs Pr / &100` ASSUME_TAC THENL
   [SUBGOAL_THEN `h * abs Pr <= (&1 / &100) * abs Pr` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `rho / &2 * ((&1 - rho) * u / &2) <= rho / &2 * Eh` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `rho * (rho * u) <= (rho * u) / &100` ASSUME_TAC THENL
   [SUBGOAL_THEN `rho * (rho * u) <= (&1 / &100) * (rho * u)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `abs((&4 * h * eta * S - ns_dd eta * Se) / x) <= u pow 2 + (&4 * h + &1) * dl` THEN
  UNDISCH_TAC `abs((&4 * (&1 / &2 + h)) * (eta * Pp)) <=
                (&2 * (&1 + &2 * h)) * (&1 * (abs Pr + dl))` THEN
  UNDISCH_TAC `abs(ns_dd eta * Pe) <= &1 * dl` THEN
  UNDISCH_TAC `abs Pr * (&2 * (&1 + &2 * h)) <= u pow 2` THEN
  UNDISCH_TAC `u pow 2 <= (rho * h) * u` THEN
  UNDISCH_TAC `(rho * h) * u <= (rho * u) / &100` THEN
  UNDISCH_TAC `h * dl <= dl / &100` THEN
  UNDISCH_TAC `h * abs Pr <= abs Pr / &100` THEN
  UNDISCH_TAC `rho / &2 * ((&1 - rho) * u / &2) <= rho / &2 * Eh` THEN
  UNDISCH_TAC `rho * (rho * u) <= (rho * u) / &100` THEN
  UNDISCH_TAC `dl <= rho * u / &25` THEN
  REAL_ARITH_TAC);;

let NS_T46L49H_NCONE_ARITH = prove
 (`!h rho xgood x a bs p1 p2.
     &0 < h /\ h < &1 / &100 /\ &0 < rho /\ rho <= h /\
     abs(a - (&2 + &2 * h)) <= h /\ bs = &0 /\ rho / &2 <= p1 /\ abs p2 <= p1
     ==> rho / &2 <= p1 /\ rho / &2 <= a /\ abs a <= &3 /\ abs bs <= &3 /\
         abs(p2 / p1) <= &3 /\
         rho / &2 <= a - bs * (p2 / p1) /\
         rho / &2 <= &2 - (&2 * bs * (p2 / p1) + bs pow 2 / a + (a - &2) * (p2 / p1) pow 2) /\
         (xgood <= x ==> rho / &2 <= (a + bs pow 2 / a) - &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < p1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(p2 / p1) <= &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(p2 / p1) pow 2 <= &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `(p2 / p1) pow 2 <= &1 pow 2` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a - &2) * (p2 / p1) pow 2 <= (&3 * h) * &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; REAL_SUB_RZERO] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; real_div; REAL_MUL_LZERO; REAL_ADD_RID; REAL_ADD_LID] THEN
  REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN ASM_REAL_ARITH_TAC);;


(* Fragment f15: integrals of the edit integrands over [0, x]: integrability of the  *)
(* eta-slices, the integrand bounds and the six bounds Dc / XR (DELTA_BOUNDS).        *)

let NS_T46L49H_SLICE_PETA_INT = prove
 (`!(g:real^2->real^1) r x e.
     smooth_map_on {w:real^2 | abs(w$2) < r} g /\ abs e < r
     ==> (\t. ns_peta g t e) real_integrable_on real_interval[&0,x]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\t. ns_peta (g:real^2->real^1) t e) =
                (\t. ns_pv (partial_derivative 2 g) t e)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pv; ns_peta]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49H_SLICE_INT THEN EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
  ASM_REWRITE_TAC[NS_T46L49H_OPEN_ESTRIP]);;

let NS_T46L49H_INT_ABS_BOUND = prove
 (`!f x B. &0 <= x /\ f real_integrable_on real_interval[&0,x] /\
           (!t. &0 <= t /\ t <= x ==> abs(f t) <= B)
           ==> abs(real_integral (real_interval[&0,x]) f) <= B * x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((f:real->real) (&0))` THEN
    REWRITE_TAC[REAL_ABS_POS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real->real`; `&0`; `x:real`;
                 `real_integral (real_interval[&0,x]) f`; `B:real`] HAS_REAL_INTEGRAL_BOUND) THEN
  ASM_SIMP_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL; IN_REAL_INTERVAL; REAL_SUB_RZERO]);;

let NS_T46L49H_GB_ARITH = prove
 (`!t x2 Fz dz dzd cex C k.
     &0 <= t /\ t <= x2 /\ &0 <= cex /\ &0 <= k /\ k <= C /\
     abs(Fz * dz) <= cex * abs dz /\ abs(Fz * dzd) <= cex * abs dzd /\
     abs dz <= k /\ abs dzd <= k
     ==> abs((&2 * t) * dz) <= (&1 + x2) * (&2 + &2 * cex + &2 * C) * k /\
         abs((&2 * t) * dzd) <= (&1 + x2) * (&2 + &2 * cex + &2 * C) * k /\
         abs((&2 * Fz) * dz + dz pow 2) <= (&1 + x2) * (&2 + &2 * cex + &2 * C) * k /\
         abs((&2 * Fz) * dzd + &2 * dz * dzd) <= (&1 + x2) * (&2 + &2 * cex + &2 * C) * k /\
         abs(t * ((&2 * Fz) * dz + dz pow 2)) <= (&1 + x2) * (&2 + &2 * cex + &2 * C) * k /\
         abs(t * ((&2 * Fz) * dzd + &2 * dz * dzd)) <=
         (&1 + x2) * (&2 + &2 * cex + &2 * C) * k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= x2 /\ &0 <= C` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs((&2 * t) * dz) <= &2 * (x2 * k) /\ abs((&2 * t) * dzd) <= &2 * (x2 * k) /\
                abs(dz * dz) <= C * k /\ abs(dz * dzd) <= C * k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= t ==> abs t = t`; GSYM REAL_MUL_ASSOC] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&2 * Fz) * dz + dz pow 2) <= (&2 * cex + C) * k /\
                abs((&2 * Fz) * dzd + &2 * dz * dzd) <= (&2 * cex + &2 * C) * k`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `cex * abs dz <= cex * k /\ cex * abs dzd <= cex * k` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN
    UNDISCH_TAC `abs(Fz * dz) <= cex * abs dz` THEN
    UNDISCH_TAC `abs(Fz * dzd) <= cex * abs dzd` THEN
    UNDISCH_TAC `abs(dz * dz) <= C * k` THEN UNDISCH_TAC `abs(dz * dzd) <= C * k` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(t * ((&2 * Fz) * dz + dz pow 2)) <= x2 * ((&2 * cex + C) * k) /\
    abs(t * ((&2 * Fz) * dzd + &2 * dz * dzd)) <= x2 * ((&2 * cex + &2 * C) * k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= cex * k /\ &0 <= C * k /\ &0 <= x2 * k /\ &0 <= x2 * (cex * k) /\
                &0 <= x2 * (C * k)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

let ns_l49h_Dc = new_definition
 `ns_l49h_Dc cex MH K x2 =
    x2 * ((&1 + x2) * (&2 + &2 * cex + &2 * (&4 * cex * MH + &3 * K)) *
          (&4 * cex * MH + &3 * K))`;;

let NS_T46L49H_INTEGRAND_BOUNDS = prove
 (`!(Hx:real->real) DHx (Fn:real^2->real^1) (Un:real^2->real^1) xt xc xv XR
    (c:real^1->real^3) r cex MH K x2 t e.
     ns_l49h_ectx Hx Fn Un xt xc xv XR c r /\ &1 < r /\ &1 < xc /\
     (!x eta. xc <= x ==> ns_pv Fn x eta = ns_pv Fn x (&0)) /\
     (!t. xc <= t ==> abs(ns_pv Fn t (&0)) <= cex) /\ &0 <= cex /\
     (!z. (Hx has_real_derivative DHx z) (atreal z)) /\ &0 <= MH /\
     (!z. abs z <= &1 ==> abs(Hx z - &1) <= MH * abs z /\ abs(DHx z) <= MH) /\
     (!i. 1 <= i /\ i <= 3
          ==> abs((c(lift e))$i) <= K / XR /\
              abs((partial_derivative 1 c (lift e))$i) <= K / XR) /\
     &2 <= XR /\ abs e <= &1 /\ &0 <= t /\ t <= x2
     ==> abs(ns_pv (ns_l49h_gI Hx Fn xt xc XR c) t e) <=
           (&1 + x2) * (&2 + &2 * cex + &2 * (&4 * cex * MH + &3 * K)) *
           ((&4 * cex * MH + &3 * K) / XR) /\
         abs(ns_peta (ns_l49h_gI Hx Fn xt xc XR c) t e) <=
           (&1 + x2) * (&2 + &2 * cex + &2 * (&4 * cex * MH + &3 * K)) *
           ((&4 * cex * MH + &3 * K) / XR) /\
         abs(ns_pv (ns_l49h_gC Hx Fn xt xc XR c) t e) <=
           (&1 + x2) * (&2 + &2 * cex + &2 * (&4 * cex * MH + &3 * K)) *
           ((&4 * cex * MH + &3 * K) / XR) /\
         abs(ns_peta (ns_l49h_gC Hx Fn xt xc XR c) t e) <=
           (&1 + x2) * (&2 + &2 * cex + &2 * (&4 * cex * MH + &3 * K)) *
           ((&4 * cex * MH + &3 * K) / XR) /\
         abs(ns_pv (ns_l49h_gS Hx Fn xt xc XR c) t e) <=
           (&1 + x2) * (&2 + &2 * cex + &2 * (&4 * cex * MH + &3 * K)) *
           ((&4 * cex * MH + &3 * K) / XR) /\
         abs(ns_peta (ns_l49h_gS Hx Fn xt xc XR c) t e) <=
           (&1 + x2) * (&2 + &2 * cex + &2 * (&4 * cex * MH + &3 * K)) *
           ((&4 * cex * MH + &3 * K) / XR)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_l49h_ectx Hx Fn Un xt xc xv XR c r`) THEN
  REWRITE_TAC[ns_l49h_ectx] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1` o check (fun th ->
      can (find_term (aconv `K:real`)) (concl th))) THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < XR` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= K / XR` MP_TAC THENL
     [ASM_MESON_TAC[REAL_ABS_POS; REAL_LE_TRANS]; ALL_TAC] THEN
    SIMP_TAC[REAL_LE_RDIV_EQ; ASSUME `&0 < XR`; REAL_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < XR` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`xt:real`; `t:real`] NS_T46L49H_CHI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ns_l49h_chi xt t = &0) ==> xc <= t` ASSUME_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC `t <= exp(&1 / &5) * xt` THENL
     [UNDISCH_TAC `~(ns_l49h_chi xt t = &0)` THEN ASM_SIMP_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_l49h_chi xt t = &0) ==> &1 <= t` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `xc <= t` MP_TAC THENL [ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_pv Fn t (&0) * ns_l49h_chi xt t) <= cex` ASSUME_TAC THENL
   [ASM_CASES_TAC `ns_l49h_chi xt t = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ABS_0]; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `cex:real`)) (concl th) && is_forall (concl th))) THEN
      ASM_MESON_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Hx:real->real`; `DHx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`;
                 `XR:real`; `c:real^1->real^3`; `t:real`; `e:real`; `cex:real`; `MH:real`;
                 `K:real`] NS_T46L49H_DZ_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `abs(ns_l49h_dz Hx Fn xt xc XR c t e) <= (&4 * cex * MH + &3 * K) / XR`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * cex * MH + &3 * K) / XR` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[REAL_LE_DIV2_EQ; ASSUME `&0 < XR`] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= c * m ==> &2 * c * m + k <= &4 * c * m + k`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(ns_pv Fn t (&0) * ns_l49h_dz Hx Fn xt xc XR c t e) <=
      cex * abs(ns_l49h_dz Hx Fn xt xc XR c t e) /\
    abs(ns_pv Fn t (&0) * ns_l49h_dzd DHx Fn xt xc XR c t e) <=
      cex * abs(ns_l49h_dzd DHx Fn xt xc XR c t e)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `t < &2 * xc` THENL
     [MP_TAC(ISPECL [`Hx:real->real`; `DHx:real->real`; `Fn:real^2->real^1`; `xt:real`;
                     `xc:real`; `XR:real`; `c:real^1->real^3`; `t:real`; `e:real`]
                    NS_T46L49H_DZ_ZERO) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_ABS_0; REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(ns_pv Fn t (&0)) <= cex` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `cex:real`)) (concl th) && is_forall (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`; `XR:real`;
                 `c:real^1->real^3`; `t:real`; `e:real`] NS_T46L49H_G_PV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`Hx:real->real`; `DHx:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                 `xt:real`; `xc:real`; `xv:real`; `XR:real`; `c:real^1->real^3`; `r:real`;
                 `t:real`; `e:real`] NS_T46L49H_G_PETA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MATCH_MP_TAC NS_T46L49H_GB_ARITH THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 <= b ==> &0 <= &4 * a + &3 * b`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL];
    SIMP_TAC[REAL_LE_LDIV_EQ; ASSUME `&0 < XR`] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 <= b ==> &0 <= &4 * a + &3 * b`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL]]);;

let NS_T46L49H_DELTA_BOUNDS = prove
 (`!(Hx:real->real) DHx (Fn:real^2->real^1) (Un:real^2->real^1) xt xc xv XR
    (c:real^1->real^3) r cex MH K x2 x e.
     ns_l49h_ectx Hx Fn Un xt xc xv XR c r /\ &1 < r /\ &1 < xc /\
     (!x eta. xc <= x ==> ns_pv Fn x eta = ns_pv Fn x (&0)) /\
     (!t. xc <= t ==> abs(ns_pv Fn t (&0)) <= cex) /\ &0 <= cex /\
     (!z. (Hx has_real_derivative DHx z) (atreal z)) /\ &0 <= MH /\
     (!z. abs z <= &1 ==> abs(Hx z - &1) <= MH * abs z /\ abs(DHx z) <= MH) /\
     (!i. 1 <= i /\ i <= 3
          ==> abs((c(lift e))$i) <= K / XR /\
              abs((partial_derivative 1 c (lift e))$i) <= K / XR) /\
     &2 <= XR /\ abs e <= &1 /\ &0 <= x /\ x <= x2
     ==> abs(real_integral (real_interval[&0,x])
               (\t. ns_pv (ns_l49h_gI Hx Fn xt xc XR c) t e)) <= ns_l49h_Dc cex MH K x2 / XR /\
         abs(real_integral (real_interval[&0,x])
               (\t. ns_peta (ns_l49h_gI Hx Fn xt xc XR c) t e)) <= ns_l49h_Dc cex MH K x2 / XR /\
         abs(real_integral (real_interval[&0,x])
               (\t. ns_pv (ns_l49h_gC Hx Fn xt xc XR c) t e)) <= ns_l49h_Dc cex MH K x2 / XR /\
         abs(real_integral (real_interval[&0,x])
               (\t. ns_peta (ns_l49h_gC Hx Fn xt xc XR c) t e)) <= ns_l49h_Dc cex MH K x2 / XR /\
         abs(real_integral (real_interval[&0,x])
               (\t. ns_pv (ns_l49h_gS Hx Fn xt xc XR c) t e)) <= ns_l49h_Dc cex MH K x2 / XR /\
         abs(real_integral (real_interval[&0,x])
               (\t. ns_peta (ns_l49h_gS Hx Fn xt xc XR c) t e)) <= ns_l49h_Dc cex MH K x2 / XR`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46L49H_ECTX_SMOOTH) THEN
  SUBGOAL_THEN `abs e < r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < XR` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Mk = (&1 + x2) * (&2 + &2 * cex + &2 * (&4 * cex * MH + &3 * K)) *
                   ((&4 * cex * MH + &3 * K) / XR)` THEN
  SUBGOAL_THEN
   `!t. &0 <= t /\ t <= x
        ==> abs(ns_pv (ns_l49h_gI Hx Fn xt xc XR c) t e) <= Mk /\
            abs(ns_peta (ns_l49h_gI Hx Fn xt xc XR c) t e) <= Mk /\
            abs(ns_pv (ns_l49h_gC Hx Fn xt xc XR c) t e) <= Mk /\
            abs(ns_peta (ns_l49h_gC Hx Fn xt xc XR c) t e) <= Mk /\
            abs(ns_pv (ns_l49h_gS Hx Fn xt xc XR c) t e) <= Mk /\
            abs(ns_peta (ns_l49h_gS Hx Fn xt xc XR c) t e) <= Mk`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN EXPAND_TAC "Mk" THEN
    MATCH_MP_TAC NS_T46L49H_INTEGRAND_BOUNDS THEN
    MAP_EVERY EXISTS_TAC [`DHx:real->real`; `Un:real^2->real^1`; `xv:real`; `r:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Mk` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    MESON_TAC[REAL_ABS_POS; REAL_LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `Mk * x <= ns_l49h_Dc cex MH K x2 / XR` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Mk * x2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "Mk" THEN REWRITE_TAC[ns_l49h_Dc; real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Mk * x` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49H_INT_ABS_BOUND THEN
  ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [FIRST [MATCH_MP_TAC NS_T46L49H_SLICE_INT; MATCH_MP_TAC NS_T46L49H_SLICE_PETA_INT] THEN
     EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[];
     ASM_MESON_TAC[]]));;


(* Fragment f16: the edited profile on the edited region: a differentiation tactic   *)
(* with user atoms (NS_T46L49H_DIFF_TAC), its value and x-derivative (EDIT_PX), and the *)
(* bounds feeding A_ARITH, P1_ARITH and P2_ARITH.                                      *)

let NS_T46L49H_DIFF_TAC (ths:thm list) : tactic = fun g ->
  let ETA_THM = prove
   (`(f has_real_derivative f') net <=> ((\x. f x) has_real_derivative f') net`,
    REWRITE_TAC[ETA_AX]) in
  let tweak = PURE_REWRITE_RULE [IMP_CONJ] o
              GEN_REWRITE_RULE (LAND_CONV o ONCE_DEPTH_CONV) [ETA_THM] o SPEC_ALL in
  let chainify th =
    CONJUNCTS(REWRITE_RULE[FORALL_AND_THM]
      (GEN_ALL(MATCH_MP HAS_REAL_DERIVATIVE_CHAIN_UNIV th))) in
  let atoms = map tweak (flat (map chainify ths)) in
  let save = !real_differentiation_theorems in
  real_differentiation_theorems := atoms @ save;
  let res = try REAL_DIFF_TAC g
            with e -> (real_differentiation_theorems := save; raise e) in
  real_differentiation_theorems := save; res;;

let NS_T46L49H_RPOW_STEP = prove
 (`!x p. &0 < x ==> x * x rpow (p - &1) = x rpow p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x * x rpow (p - &1) = x rpow &1 * x rpow (p - &1)` SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_T46L49H_EDIT_PX = prove
 (`!(Hx:real->real) DHx (Fn:real^2->real^1) (Un:real^2->real^1) xt xc xv XR
    (c:real^1->real^3) r f0 h Dchi Db1 Db2 Db3 x eta.
     ns_l49h_ectx Hx Fn Un xt xc xv XR c r /\ &1 < r /\ abs eta <= &1 /\
     (!t e. xc <= t ==> ns_pv Fn t e = ns_pv Fn t (&0)) /\
     (!t. xc <= t /\ t <= exp(&1) * xt ==> ns_pv Fn t (&0) = f0 * t rpow (--(&1 + h))) /\
     (!z. (Hx has_real_derivative DHx z) (atreal z)) /\
     (!t. (ns_l49h_chi xt has_real_derivative Dchi t) (atreal t)) /\
     (!t. (ns_l49h_bump xc 1 has_real_derivative Db1 t) (atreal t)) /\
     (!t. (ns_l49h_bump xc 2 has_real_derivative Db2 t) (atreal t)) /\
     (!t. (ns_l49h_bump xc 3 has_real_derivative Db3 t) (atreal t)) /\
     xc < x /\ x < exp(&1) * xt
     ==> ns_pv (ns_l49h_F Hx Fn xt xc XR c) x eta =
           (f0 * x rpow (--(&1 + h))) *
           (&1 + ns_l49h_chi xt x * (Hx(&2 * ns_dd eta / (XR * x)) - &1)) +
           ((c(lift eta))$1 * ns_l49h_bump xc 1 x + (c(lift eta))$2 * ns_l49h_bump xc 2 x +
            (c(lift eta))$3 * ns_l49h_bump xc 3 x) /\
         ns_pX (ns_l49h_F Hx Fn xt xc XR c) x eta =
           (f0 * (--(&1 + h) * x rpow (--(&1 + h) - &1))) *
           (&1 + ns_l49h_chi xt x * (Hx(&2 * ns_dd eta / (XR * x)) - &1)) +
           (f0 * x rpow (--(&1 + h))) *
           (Dchi x * (Hx(&2 * ns_dd eta / (XR * x)) - &1) +
            ns_l49h_chi xt x * ((--(&2 * ns_dd eta / (XR * x)) / x) *
                                DHx(&2 * ns_dd eta / (XR * x)))) +
           ((c(lift eta))$1 * Db1 x + (c(lift eta))$2 * Db2 x + (c(lift eta))$3 * Db3 x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46L49H_ECTX_SMOOTH) THEN
  MP_TAC(ASSUME `ns_l49h_ectx Hx Fn Un xt xc xv XR c r`) THEN
  REWRITE_TAC[ns_l49h_ectx] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. xc <= t /\ t <= exp(&1) * xt
        ==> ns_pv (ns_l49h_F Hx Fn xt xc XR c) t eta =
            (f0 * t rpow (--(&1 + h))) *
            (&1 + ns_l49h_chi xt t * (Hx(&2 * ns_dd eta / (XR * t)) - &1)) +
            ((c(lift eta))$1 * ns_l49h_bump xc 1 t + (c(lift eta))$2 * ns_l49h_bump xc 2 t +
             (c(lift eta))$3 * ns_l49h_bump xc 3 t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    REWRITE_TAC[NS_T46L49H_F_PV] THEN
    MP_TAC(ISPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xt:real`; `xc:real`; `XR:real`;
                   `c:real^1->real^3`; `t:real`; `eta:real`] NS_T46L49H_DZ_AGREE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ns_l49h_dz] THEN
    SUBGOAL_THEN `ns_pv Fn t eta = ns_pv Fn t (&0)` SUBST1_TAC THENL
     [MATCH_MP_TAC(ASSUME `!t e. xc <= t ==> ns_pv (Fn:real^2->real^1) t e = ns_pv Fn t (&0)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_pv Fn t (&0) = f0 * t rpow (--(&1 + h))` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49H_PX_LINE THEN
  MAP_EVERY EXISTS_TAC
   [`{w:real^2 | &0 < w$1 /\ abs(w$2) < r}`;
    `\t. (f0 * t rpow (--(&1 + h))) *
         (&1 + ns_l49h_chi xt t * (Hx(&2 * ns_dd eta / (XR * t)) - &1)) +
         (((c:real^1->real^3)(lift eta))$1 * ns_l49h_bump xc 1 t +
          (c(lift eta))$2 * ns_l49h_bump xc 2 t + (c(lift eta))$3 * ns_l49h_bump xc 3 t)`;
    `min (x - xc) (exp(&1) * xt - x)`] THEN
  ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  NS_T46L49H_DIFF_TAC
   [ASSUME `!z. ((Hx:real->real) has_real_derivative DHx z) (atreal z)`;
    ASSUME `!t. (ns_l49h_chi xt has_real_derivative Dchi t) (atreal t)`;
    ASSUME `!t. (ns_l49h_bump xc 1 has_real_derivative Db1 t) (atreal t)`;
    ASSUME `!t. (ns_l49h_bump xc 2 has_real_derivative Db2 t) (atreal t)`;
    ASSUME `!t. (ns_l49h_bump xc 3 has_real_derivative Db3 t) (atreal t)`] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC;
    UNDISCH_TAC `&0 < x` THEN UNDISCH_TAC `&0 < XR` THEN CONV_TAC REAL_FIELD]);;

let NS_T46L49H_EDIT_A = prove
 (`!(Hx:real->real) DHx (Fn:real^2->real^1) (Un:real^2->real^1) xt xc xv XR
    (c:real^1->real^3) r f0 h Dchi Db1 Db2 Db3 Mchi Mb MH K x2 Pmin eps x eta.
     ns_l49h_ectx Hx Fn Un xt xc xv XR c r /\ &1 < r /\ abs eta <= &1 /\
     (!t e. xc <= t ==> ns_pv Fn t e = ns_pv Fn t (&0)) /\
     (!t. xc <= t /\ t <= exp(&1) * xt ==> ns_pv Fn t (&0) = f0 * t rpow (--(&1 + h))) /\
     (!z. (Hx has_real_derivative DHx z) (atreal z)) /\
     (!t. (ns_l49h_chi xt has_real_derivative Dchi t) (atreal t)) /\
     (!t. (ns_l49h_bump xc 1 has_real_derivative Db1 t) (atreal t)) /\
     (!t. (ns_l49h_bump xc 2 has_real_derivative Db2 t) (atreal t)) /\
     (!t. (ns_l49h_bump xc 3 has_real_derivative Db3 t) (atreal t)) /\
     (!t. abs t <= x2 ==> abs(Dchi t) <= Mchi /\ abs(Db1 t) <= Mb /\ abs(Db2 t) <= Mb /\
                          abs(Db3 t) <= Mb) /\
     (!z. abs z <= &1 ==> abs(Hx z - &1) <= MH * abs z /\ abs(DHx z) <= MH) /\
     (!i. 1 <= i /\ i <= 3 ==> abs((c(lift eta))$i) <= K / XR) /\
     &0 < f0 /\ &0 <= h /\ h <= &1 /\ &0 <= Mchi /\ &0 <= Mb /\ &0 <= MH /\ &0 <= K /\
     &1 < xc /\ x2 < exp(&1) * xt /\ &2 <= XR /\ xc < x /\ x <= x2 /\
     &0 < Pmin /\ Pmin <= f0 * x2 rpow (--(&1 + h)) /\
     &0 <= eps /\ eps <= &1 / &16 /\
     (&2 * MH * (&1 + x2 * Mchi)) / XR <= eps /\
     (&3 * K * (&1 + x2 * Mb)) / XR <= eps * Pmin
     ==> abs(ns_pv (ns_l49h_F Hx Fn xt xc XR c) x eta - f0 * x rpow (--(&1 + h))) <=
           &2 * eps * (f0 * x rpow (--(&1 + h))) /\
         abs(ns_profa (ns_l49h_F Hx Fn xt xc XR c) x eta - (&2 + &2 * h)) <= &12 * eps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Hx:real->real`; `DHx:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                 `xt:real`; `xc:real`; `xv:real`; `XR:real`; `c:real^1->real^3`; `r:real`;
                 `f0:real`; `h:real`; `Dchi:real->real`; `Db1:real->real`; `Db2:real->real`;
                 `Db3:real->real`; `x:real`; `eta:real`] NS_T46L49H_EDIT_PX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[ns_profa] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < x /\ &1 <= x /\ &0 < XR` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Pmin <= f0 * x rpow (--(&1 + h))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `f0 * x2 rpow (--(&1 + h))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L49H_RPOW_ANTI THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `eps * Pmin <= eps * (f0 * x rpow (--(&1 + h)))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`XR:real`; `x:real`; `eta:real`] NS_T46L49H_Z_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `q = &2 * ns_dd eta / (XR * x)` THEN
  SUBGOAL_THEN `abs q <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 / XR` THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_LE_LDIV_EQ; ASSUME `&0 < XR`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `q:real` o check (fun th ->
    can (find_term (aconv `MH:real`)) (concl th) && is_forall (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `abs((Hx:real->real) q - &1) <= MH * (&2 / XR)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `MH * abs q` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`xt:real`; `x:real`] NS_T46L49H_CHI_PROPS) THEN
  ANTS_TAC THENL
   [MP_TAC(ASSUME `ns_l49h_ectx Hx Fn Un xt xc xv XR c r`) THEN
    REWRITE_TAC[ns_l49h_ectx] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:real` o check (fun th ->
    can (find_term (aconv `Mchi:real`)) (concl th) && is_forall (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= MH * x2 * Mchi / XR` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K * x2 * Mb / XR` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49H_A_ARITH THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LT THEN
    ASM_REAL_ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`x:real`; `--(&1 + h)`] NS_T46L49H_RPOW_STEP) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
    REWRITE_TAC[REAL_ARITH `(&1 + a) - &1 = a`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * (MH * (&2 / XR))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `(&2 * MH * (&1 + x2 * Mchi)) / XR <= eps` THEN
      UNDISCH_TAC `&0 <= MH * x2 * Mchi / XR` THEN REWRITE_TAC[real_div] THEN
      REAL_ARITH_TAC];
    SUBGOAL_THEN
     `x * ((Dchi:real->real) x * ((Hx:real->real) q - &1) + ns_l49h_chi xt x * ((--q / x) * (DHx:real->real) q)) =
      x * (Dchi:real->real) x * ((Hx:real->real) q - &1) - ns_l49h_chi xt x * q * (DHx:real->real) q`
    SUBST1_TAC THENL [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `abs(x * (Dchi:real->real) x * ((Hx:real->real) q - &1)) <= x2 * (Mchi * (MH * (&2 / XR))) /\
                  abs(ns_l49h_chi xt x * q * (DHx:real->real) q) <= &1 * ((&2 / XR) * MH)` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN
      (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC NS_T46L49H_PROD_BOUND]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(&2 * MH * (&1 + x2 * Mchi)) / XR <= eps` THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * (K / XR)` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`xc:real`; `1`; `x:real`] NS_T46L49H_LBUMP_PROPS) THEN
      MP_TAC(SPECL [`xc:real`; `2`; `x:real`] NS_T46L49H_LBUMP_PROPS) THEN
      MP_TAC(SPECL [`xc:real`; `3`; `x:real`] NS_T46L49H_LBUMP_PROPS) THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49H_BSUM_BOUND THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `K:real`)) (concl th) && is_forall (concl th))) THEN
      CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `eps * Pmin` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(&3 * K * (&1 + x2 * Mb)) / XR <= eps * Pmin` THEN
      UNDISCH_TAC `&0 <= K * x2 * Mb / XR` THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `x2 * (&3 * (K / XR * Mb))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `!i. 1 <= i /\ i <= 3 ==> abs((c:real^1->real^3)(lift eta)$i) <= K / XR`
        (fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `abs((c:real^1->real^3)(lift eta)$1 * (Db1:real->real) x) <= K / XR * Mb /\
                    abs((c:real^1->real^3)(lift eta)$2 * (Db2:real->real) x) <= K / XR * Mb /\
                    abs((c:real^1->real^3)(lift eta)$3 * (Db3:real->real) x) <= K / XR * Mb`
      MP_TAC THENL
       [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46L49H_PROD_BOUND THEN ASM_REWRITE_TAC[];
        REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `eps * Pmin` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 <= K / XR` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `(&3 * K * (&1 + x2 * Mb)) / XR <= eps * Pmin` THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]]);;

let NS_T46L49H_PRESS_DIFF = prove
 (`!(Pi0:real->real) (F1:real^2->real^1) F2 V X eta.
     open V /\ vector[X;eta] IN V /\
     smooth_map_on V (ns_bp_press Pi0 F1) /\ smooth_map_on V (ns_bp_press Pi0 F2) /\
     smooth_map_on V (ns_bp_mmap (ns_momCp F1)) /\ smooth_map_on V (ns_bp_mmap (ns_momCp F2))
     ==> ns_peta (ns_bp_press Pi0 F2) X eta - ns_peta (ns_bp_press Pi0 F1) X eta =
         ns_bp_deta (ns_momCp F2) X eta - ns_bp_deta (ns_momCp F1) X eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_peta; ns_bp_deta] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `ns_bp_press Pi0 (F2:real^2->real^1)`;
                 `ns_bp_press Pi0 (F1:real^2->real^1)`; `2`; `vector[X;eta]:real^2`]
         NS_T46L49H_PD_SUB) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `ns_bp_mmap (ns_momCp (F2:real^2->real^1))`;
                 `ns_bp_mmap (ns_momCp (F1:real^2->real^1))`; `2`; `vector[X;eta]:real^2`]
         NS_T46L49H_PD_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\y:real^2. lift(drop(ns_bp_press Pi0 (F2:real^2->real^1) y) -
                     drop(ns_bp_press Pi0 (F1:real^2->real^1) y))) =
    (\y. lift(drop(ns_bp_mmap (ns_momCp F2) y) - drop(ns_bp_mmap (ns_momCp F1) y)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_bp_press; ns_bp_mmap; LIFT_DROP] THEN
    GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_T46L49H_PRESS_SMOOTH = prove
 (`!(Pi0:real->real) (Fp:real^2->real^1) O S.
     open O /\ smooth_map_on O (lift o Pi0 o drop) /\ open S /\
     smooth_map_on S (ns_bp_mmap (ns_momCp Fp))
     ==> open (S INTER {w:real^2 | lift(w$2) IN O}) /\
         smooth_map_on (S INTER {w:real^2 | lift(w$2) IN O}) (ns_bp_press Pi0 Fp) /\
         smooth_map_on (S INTER {w:real^2 | lift(w$2) IN O}) (ns_bp_mmap (ns_momCp Fp))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `O:real^1->bool`] NS_T46L49H_LIFT_COMP_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (S INTER {w:real^2 | lift(w$2) IN O})` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_bp_press] THEN MATCH_MP_TAC NS_T46L49H_SL_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THENL
     [EXISTS_TAC `{w:real^2 | lift(w$2) IN O}` THEN ASM_REWRITE_TAC[INTER_SUBSET];
      EXISTS_TAC `S:real^2->bool` THEN REWRITE_TAC[INTER_SUBSET] THEN
      UNDISCH_TAC `smooth_map_on S (ns_bp_mmap (ns_momCp (Fp:real^2->real^1)))` THEN
      REWRITE_TAC[ns_bp_mmap; ETA_AX]];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN
    ASM_REWRITE_TAC[INTER_SUBSET]]);;
let NS_T46L49H_EDIT_MOMENTS = prove
 (`!(Hx:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) xt xc xv XR (c:real^1->real^3) r
    (Pi0:real->real) O h x eta.
     ns_l49h_ectx Hx Fn Un xt xc xv XR c r /\ &1 < r /\ abs eta <= &1 /\ xc < x /\
     open O /\ (!e. abs e <= &1 ==> lift e IN O) /\ smooth_map_on O (lift o Pi0 o drop) /\
     (!e. abs e <= &1 ==> ns_momM Un x e = &0 /\ ns_momJ Fn Un x e = &0) /\
     (!e. abs e <= &1 ==> ns_momI Fn x e = ns_momI Fn x (&0)) /\
     (!e. abs e <= &1 ==> ns_momS Fn Un x e = ns_momS Fn Un x (&0)) /\
     (!e. abs e <= &1 ==> Pi0 e + ns_momCp Fn x e = Pi0 (&0) + ns_momCp Fn x (&0))
     ==> ns_pv Un x eta = &0 /\ ns_pX Un x eta = &0 /\
         ns_bp_Wm h Un x eta = &1 /\
         ns_momM Un x eta = &0 /\ ns_bp_deta (ns_momM Un) x eta = &0 /\
         ns_momJ (ns_l49h_F Hx Fn xt xc XR c) Un x eta = &0 /\
         ns_bp_deta (ns_momJ (ns_l49h_F Hx Fn xt xc XR c) Un) x eta = &0 /\
         ns_momI (ns_l49h_F Hx Fn xt xc XR c) x eta =
           ns_momI Fn x eta +
           real_integral (real_interval[&0,x]) (\t. ns_pv (ns_l49h_gI Hx Fn xt xc XR c) t eta) /\
         ns_bp_deta (ns_momI (ns_l49h_F Hx Fn xt xc XR c)) x eta =
           real_integral (real_interval[&0,x]) (\t. ns_peta (ns_l49h_gI Hx Fn xt xc XR c) t eta) /\
         ns_momS (ns_l49h_F Hx Fn xt xc XR c) Un x eta =
           ns_momS Fn Un x eta -
           real_integral (real_interval[&0,x]) (\t. ns_pv (ns_l49h_gS Hx Fn xt xc XR c) t eta) /\
         ns_bp_deta (ns_momS (ns_l49h_F Hx Fn xt xc XR c) Un) x eta =
           --(real_integral (real_interval[&0,x])
                (\t. ns_peta (ns_l49h_gS Hx Fn xt xc XR c) t eta)) /\
         ns_pv (ns_bp_press Pi0 (ns_l49h_F Hx Fn xt xc XR c)) x eta =
           (Pi0 eta + ns_momCp Fn x eta) +
           real_integral (real_interval[&0,x]) (\t. ns_pv (ns_l49h_gC Hx Fn xt xc XR c) t eta) /\
         ns_peta (ns_bp_press Pi0 (ns_l49h_F Hx Fn xt xc XR c)) x eta =
           real_integral (real_interval[&0,x]) (\t. ns_peta (ns_l49h_gC Hx Fn xt xc XR c) t eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46L49H_F_MSMOOTH) THEN
  MP_TAC(ASSUME `ns_l49h_ectx Hx Fn Un xt xc xv XR c r`) THEN
  REWRITE_TAC[ns_l49h_ectx] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < r} Fn Un`) THEN
  REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < r}
                  (ns_l49h_F Hx Fn xt xc XR c) Un`) THEN
  REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ abs eta < r` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `vector[x:real; eta] IN {w:real^2 | &0 < w$1 /\ abs(w$2) < r}` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Hx:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `xt:real`;
                 `xc:real`; `xv:real`; `XR:real`; `c:real^1->real^3`; `r:real`; `x:real`;
                 `eta:real`] NS_T46L49H_F_MOMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o check (fun th ->
    can (find_term (aconv `ns_bp_deta (ns_momI (ns_l49h_F Hx Fn xt xc XR c))`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!e. abs e <= &1 ==> ns_momM Un x e = ns_momM Un x (&0) /\
                                    ns_momJ Fn Un x e = ns_momJ Fn Un x (&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      let th' = check (fun th -> can (find_term (aconv `ns_momM (Un:real^2->real^1)`)) (concl th) &&
                       is_forall (concl th) && length(fst(strip_forall(concl th))) = 1 &&
                       not (can (find_term (aconv `ns_momM (Un:real^2->real^1) x (&0)`)) (concl th)))
                th in
      MP_TAC(MP (SPEC `s:real` th') (ASSUME `abs s <= &1`)) THEN
      MP_TAC(MP (SPEC `&0` th') (REAL_ARITH `abs(&0) <= &1`))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_momM Un x eta = &0 /\ ns_momJ Fn Un x eta = &0` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let th' = check (fun th -> can (find_term (aconv `ns_momM (Un:real^2->real^1)`)) (concl th) &&
                       is_forall (concl th) && length(fst(strip_forall(concl th))) = 1 &&
                       not (can (find_term (aconv `ns_momM (Un:real^2->real^1) x (&0)`)) (concl th)))
                th in
      ACCEPT_TAC(MP (SPEC `eta:real` th') (ASSUME `abs eta <= &1`)));
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pv Un x eta = &0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      aconv (concl th) `!x e. xv <= x ==> ns_pv (Un:real^2->real^1) x e = &0`)) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_deta (ns_momM Un) x eta = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_DETA_CONST THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
    ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_deta (ns_momJ Fn Un) x eta = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_DETA_CONST THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
    ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_deta (ns_momI Fn) x eta = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_DETA_CONST THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
    ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_deta (ns_momS Fn Un) x eta = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_DETA_CONST THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
    ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `Fn:real^2->real^1`; `O:real^1->bool`;
                 `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}`] NS_T46L49H_PRESS_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `ns_l49h_F Hx Fn xt xc XR c`; `O:real^1->bool`;
                 `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}`] NS_T46L49H_PRESS_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP]; STRIP_TAC] THEN
  SUBGOAL_THEN `vector[x:real; eta] IN
                {w:real^2 | &0 < w$1 /\ abs(w$2) < r} INTER {w:real^2 | lift(w$2) IN O}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTER; IN_ELIM_THM; VECTOR_2] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_peta (ns_bp_press Pi0 Fn) x eta = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_PETA_CONST THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r} INTER {w:real^2 | lift(w$2) IN O}` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_pv; ns_bp_press; LIFT_DROP; VECTOR_2] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `Fn:real^2->real^1`; `ns_l49h_F Hx Fn xt xc XR c`;
                 `{w:real^2 | &0 < w$1 /\ abs(w$2) < r} INTER {w:real^2 | lift(w$2) IN O}`;
                 `x:real`; `eta:real`] NS_T46L49H_PRESS_DIFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ns_pX Un x eta = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_PX_LINE THEN
    MAP_EVERY EXISTS_TAC [`{w:real^2 | &0 < w$1 /\ abs(w$2) < r}`; `\t:real. &0`;
                          `x - xv`] THEN
    ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP; HAS_REAL_DERIVATIVE_CONST] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      aconv (concl th) `!x e. xv <= x ==> ns_pv (Un:real^2->real^1) x e = &0`)) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pv (ns_bp_press Pi0 (ns_l49h_F Hx Fn xt xc XR c)) x eta =
                Pi0 eta + ns_momCp (ns_l49h_F Hx Fn xt xc XR c) x eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pv; ns_bp_press; LIFT_DROP; VECTOR_2]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_bp_Wm] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID; real_div; REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  REPEAT CONJ_TAC THEN
  TRY(UNDISCH_TAC `ns_peta (ns_bp_press Pi0 (ns_l49h_F Hx Fn xt xc XR c)) x eta -
                    ns_peta (ns_bp_press Pi0 Fn) x eta =
        ns_bp_deta (ns_momCp (ns_l49h_F Hx Fn xt xc XR c)) x eta -
        ns_bp_deta (ns_momCp Fn) x eta` THEN ASM_REWRITE_TAC[]) THEN
  REAL_ARITH_TAC);;


(* Fragment f17: the cone on the edited region: the pointwise cone test (CONE_PT),   *)
(* the bridges to the moment form (CEX_Q, CEX_N), numeric identities (NUMS) and the   *)
(* edited-region cone with explicit constants (CONE_EDIT_X).                          *)

let NS_T46L49H_CONE_PT = prove
 (`!h (Pi0:real->real) xgood (G:real^2->real^1) (U:real^2->real^1) rho x eta Q N E.
     &0 < h /\ h < &1 / &100 /\ &0 < rho /\ rho <= h /\ &1 <= x /\ abs eta <= &1 /\
     abs(ns_profa G x eta - (&2 + &2 * h)) <= h /\ ns_profbs G U x eta = &0 /\
     ns_bp_Qm h G U x eta = Q /\ rho / &2 <= Q /\
     ns_bp_Nm h G U (ns_bp_press Pi0 G) x eta = N /\ ns_profE G x eta = E /\ &0 < E /\
     abs N <= rho / &2 * E
     ==> ns_l49h_ncone h Pi0 xgood G U (rho / &2) (&3) x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_l49h_ncone] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC(SPEC `h:real` NS_T46L49H_NCONE_ARITH) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < ns_Lh h eta /\ ns_Lh h eta <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_Lh] THEN
    SUBGOAL_THEN `eta pow 2 <= &1 pow 2` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ONE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= h * eta pow 2 /\ h * eta pow 2 <= h * &1` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_bp_ps1m; ns_bp_ps2m] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `Q <= x * Q / ns_Lh h eta` ASSUME_TAC THENL
   [SUBGOAL_THEN `Q <= Q / ns_Lh h eta` ASSUME_TAC THENL
     [SIMP_TAC[REAL_LE_RDIV_EQ; ASSUME `&0 < ns_Lh h eta`] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Q / ns_Lh h eta` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Lh h eta * E` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(x * N / (ns_Lh h eta * E)) = (x * abs N) / (ns_Lh h eta * E) /\
                x * Q / ns_Lh h eta = (x * Q * E) / (ns_Lh h eta * E)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_MUL] THEN
      SUBGOAL_THEN `abs x = x /\ abs(ns_Lh h eta) = ns_Lh h eta /\ abs E = E`
        (fun th -> REWRITE_TAC[th]) THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < ns_Lh h eta` THEN UNDISCH_TAC `&0 < E` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SIMP_TAC[REAL_LE_DIV2_EQ; ASSUME `&0 < ns_Lh h eta * E`] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `rho / &2 * E` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49H_CEX_Q = prove
 (`!h (G:real^2->real^1) (U:real^2->real^1) x eta Ir dI dIe P eps rho.
     &0 < rho /\ rho <= &1 / &100 /\ &0 <= h /\ h <= &1 / &100 /\ abs eta <= &1 /\
     &1 <= x /\ &0 < P /\ &0 <= eps /\ eps <= rho / &100 /\
     ns_bp_Wm h U x eta = &1 /\ ns_momJ G U x eta = &0 /\
     ns_bp_deta (ns_momJ G U) x eta = &0 /\
     ns_momI G x eta = Ir + dI /\ ns_bp_deta (ns_momI G) x eta = dIe /\
     abs(ns_pv G x eta - P) <= &2 * eps * P /\
     (&1 + rho) * (x * (&2 * x * P)) <= (&1 - h) * Ir /\
     abs dI <= eps * (x * (&2 * x * P)) /\ abs dIe <= eps * (x * (&2 * x * P))
     ==> rho / &2 <= ns_bp_Qm h G U x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_bp_Qm] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_ADD_RID] THEN
  MP_TAC(SPECL [`h:real`; `rho:real`; `x:real`; `x * (&2 * x * P)`; `ns_profH G x eta`;
                `Ir:real`; `dI:real`; `dIe:real`; `eta:real`; `eps:real`] NS_T46L49H_P1_ARITH) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  SUBGOAL_THEN `&0 < x * (&2 * x * P)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
  REWRITE_TAC[ns_profH] THEN
  SUBGOAL_THEN `x * &2 * x * ns_pv G x eta - x * (&2 * x * P) =
                (&2 * x * x) * (ns_pv G x eta - P)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs(&2 * x * x) = &2 * x * x` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * x * x) * (&2 * eps * P)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_T46L49H_CEX_N = prove
 (`!h (Pi0:real->real) (G:real^2->real^1) (U:real^2->real^1) x eta Sr dS dSe Pr dC dCe
    rho u dl P eps.
     &0 < h /\ h <= &1 / &100 /\ &0 < rho /\ rho <= &1 / &100 /\ &1 <= x /\
     abs eta <= &1 /\ &0 < u /\ u <= rho * h /\
     &0 <= Sr /\ &4 * h * Sr <= x * u pow 2 /\
     abs Pr * (&2 * (&1 + &2 * h)) <= u pow 2 /\
     &0 <= dl /\ dl <= rho * u / &25 /\
     abs dS <= dl /\ abs dSe <= dl /\ abs dC <= dl /\ abs dCe <= dl /\
     ns_bp_Wm h U x eta = &1 /\ ns_pv U x eta = &0 /\ ns_momM U x eta = &0 /\
     ns_bp_deta (ns_momM U) x eta = &0 /\
     ns_momS G U x eta = Sr - dS /\ ns_bp_deta (ns_momS G U) x eta = --dSe /\
     ns_pv (ns_bp_press Pi0 G) x eta = Pr + dC /\ ns_peta (ns_bp_press Pi0 G) x eta = dCe /\
     &0 < P /\ abs(ns_pv G x eta - P) <= &2 * eps * P /\ &0 <= eps /\ eps <= &1 / &4 /\
     sqrt(&2 * x) * P = (&1 - rho) * u
     ==> &0 < ns_profE G x eta /\
         abs(ns_bp_Nm h G U (ns_bp_press Pi0 G) x eta) <= rho / &2 * ns_profE G x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * x)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `P / &2 <= ns_pv G x eta` ASSUME_TAC THENL
   [SUBGOAL_THEN `eps * P <= (&1 / &4) * P` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - rho) * u / &2 <= ns_profE G x eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_profE] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt(&2 * x) * (P / &2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `sqrt(&2 * x) * P = (&1 - rho) * u` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&1 - rho) * u / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_bp_Nm] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_NEG_0; REAL_SUB_REFL; REAL_ADD_LID;
              REAL_SUB_RZERO] THEN
  MATCH_MP_TAC NS_T46L49H_P2_ARITH THEN
  MAP_EVERY EXISTS_TAC [`u:real`; `Sr:real`; `Pr:real`; `dl:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49H_NUMS = prove
 (`!cex rho h x. &0 < x
   ==> x * (&2 * x * ((cex * (&1 - rho) * inv(sqrt(&2))) * x rpow (--(&1 + h)))) =
         sqrt(&2) * cex * (&1 - rho) * x rpow (&1 - h) /\
       (cex * x rpow (--(&1 / &2 + h))) pow 2 = cex pow 2 * x rpow (--(&1 + &2 * h)) /\
       x * (cex * x rpow (--(&1 / &2 + h))) pow 2 = cex pow 2 * x rpow (--(&2 * h)) /\
       sqrt(&2 * x) * ((cex * (&1 - rho) * inv(sqrt(&2))) * x rpow (--(&1 + h))) =
         (&1 - rho) * (cex * x rpow (--(&1 / &2 + h)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `x * x rpow (--(&1 + h)) = x rpow (--h) /\ x * x rpow (--h) = x rpow (&1 - h) /\
                (x rpow (--(&1 / &2 + h))) pow 2 = x rpow (--(&1 + &2 * h)) /\
                x * x rpow (--(&1 + &2 * h)) = x rpow (--(&2 * h))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:real`; `&1 + h`] NS_T46L49H_RPOW_MUL_X) THEN
    MP_TAC(SPECL [`x:real`; `h:real`] NS_T46L49H_RPOW_MUL_X) THEN
    MP_TAC(SPECL [`x:real`; `&1 / &2 + h`] NS_T46L49H_RPOW_MUL_X) THEN
    MP_TAC(SPECL [`x:real`; `&1 + &2 * h`] NS_T46L49H_RPOW_MUL_X) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `&1 - (&1 + h) = --h /\ &1 - (&1 + &2 * h) = --(&2 * h) /\
                            &2 * (&1 / &2 + h) = &1 + &2 * h`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `x * (&2 * x * ((cex * (&1 - rho) * inv(sqrt(&2))) * x rpow (--(&1 + h)))) =
                  (&2 * inv(sqrt(&2))) * cex * (&1 - rho) * (x * (x * x rpow (--(&1 + h))))`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[NS_T46L49H_TWO_INV_SQRT2] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[REAL_POW_MUL];
    ASM_REWRITE_TAC[REAL_POW_MUL] THEN
    SUBGOAL_THEN `x * cex pow 2 * x rpow (--(&1 + &2 * h)) =
                  cex pow 2 * (x * x rpow (--(&1 + &2 * h)))` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ASM_REWRITE_TAC[]];
    MP_TAC(SPECL [`x:real`; `h:real`] NS_T46L49H_RPOW_HALF) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < sqrt(&2 * x)` MP_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD]);;

let NS_T46L49H_CONE_EDIT_X = prove
 (`!h (Pi0:real->real) xgood (Hx:real->real) DHx (Fn:real^2->real^1) (Un:real^2->real^1)
    xtail xc xv XR (c:real^1->real^3) r cex rho O Dchi Db1 Db2 Db3 Mchi Mb MH K x2 eps x eta.
     &0 < h /\ h < &1 / &100 /\ &0 < cex /\ &0 < rho /\ rho <= h / &100 /\ &1 < xc /\
     cex * xc rpow (--(&1 / &2 + h)) <= rho * h /\
     ns_l49h_ectx Hx Fn Un xtail xc xv XR c r /\ &1 < r /\
     (!t e. xc <= t ==> ns_pv Fn t e = ns_pv Fn t (&0)) /\
     (!t. xc <= t /\ t <= exp(&1) * xtail
          ==> ns_pv Fn t (&0) = (cex * (&1 - rho) * inv(sqrt(&2))) * t rpow (--(&1 + h))) /\
     (!t. xc <= t ==> abs(ns_pv Fn t (&0)) <= cex) /\
     (!e. abs e <= &1 ==> ns_momM Un x e = &0 /\ ns_momJ Fn Un x e = &0) /\
     (!e. abs e <= &1 ==> ns_momI Fn x e = ns_momI Fn x (&0)) /\
     sqrt(&2) * cex * x rpow (&1 - h) <= (&1 - h) * ns_momI Fn x eta /\
     (!e. abs e <= &1 ==> ns_momS Fn Un x e = ns_momS Fn Un x (&0)) /\
     &0 <= ns_momS Fn Un x eta /\
     ns_momS Fn Un x eta <= cex pow 2 * x rpow (--(&2 * h)) / (&4 * h) /\
     (!e. abs e <= &1 ==> Pi0 e + ns_momCp Fn x e = Pi0 (&0) + ns_momCp Fn x (&0)) /\
     --(cex pow 2 * x rpow (--(&1 + &2 * h)) / (&2 * (&1 + &2 * h))) <=
       Pi0 eta + ns_momCp Fn x eta /\
     Pi0 eta + ns_momCp Fn x eta <= &0 /\
     open O /\ (!e. abs e <= &1 ==> lift e IN O) /\ smooth_map_on O (lift o Pi0 o drop) /\
     (!z. (Hx has_real_derivative DHx z) (atreal z)) /\
     (!t. (ns_l49h_chi xtail has_real_derivative Dchi t) (atreal t)) /\
     (!t. (ns_l49h_bump xc 1 has_real_derivative Db1 t) (atreal t)) /\
     (!t. (ns_l49h_bump xc 2 has_real_derivative Db2 t) (atreal t)) /\
     (!t. (ns_l49h_bump xc 3 has_real_derivative Db3 t) (atreal t)) /\
     (!t. abs t <= x2 ==> abs(Dchi t) <= Mchi /\ abs(Db1 t) <= Mb /\ abs(Db2 t) <= Mb /\
                          abs(Db3 t) <= Mb) /\
     (!z. abs z <= &1 ==> abs(Hx z - &1) <= MH * abs z /\ abs(DHx z) <= MH) /\
     &0 <= Mchi /\ &0 <= Mb /\ &0 <= MH /\ &0 <= K /\
     (!i. 1 <= i /\ i <= 3
          ==> abs((c(lift eta))$i) <= K / XR /\
              abs((partial_derivative 1 c (lift eta))$i) <= K / XR) /\
     x2 < exp(&1) * xtail /\ &2 <= XR /\ xc < x /\ x <= x2 /\ abs eta <= &1 /\
     &0 <= eps /\ eps <= rho / &100 /\
     (&2 * MH * (&1 + x2 * Mchi)) / XR <= eps /\
     (&3 * K * (&1 + x2 * Mb)) / XR <=
       eps * ((cex * (&1 - rho) * inv(sqrt(&2))) * x2 rpow (--(&1 + h))) /\
     ns_l49h_Dc cex MH K x2 / XR <=
       eps * (&2 * ((cex * (&1 - rho) * inv(sqrt(&2))) * x2 rpow (--(&1 + h)))) /\
     ns_l49h_Dc cex MH K x2 / XR <= rho * (cex * x2 rpow (--(&1 / &2 + h))) / &25
     ==> ns_l49h_ncone h Pi0 xgood (ns_l49h_F Hx Fn xtail xc XR c) Un (rho / &2) (&3) x eta /\
         &0 < ns_pv (ns_l49h_F Hx Fn xtail xc XR c) x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `f0 = cex * (&1 - rho) * inv(sqrt(&2))` THEN
  SUBGOAL_THEN `&0 < f0` ASSUME_TAC THENL
   [EXPAND_TAC "f0" THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_LT_INV_EQ] THEN MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x /\ &1 <= x /\ &0 < XR /\ &0 < xtail` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `ns_l49h_ectx Hx Fn Un xtail xc xv XR c r`) THEN
    REWRITE_TAC[ns_l49h_ectx] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `P = f0 * x rpow (--(&1 + h))` THEN
  SUBGOAL_THEN `&0 < P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `f0 * x2 rpow (--(&1 + h)) <= P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L49H_RPOW_ANTI THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < f0 * x2 rpow (--(&1 + h))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the a-bound and the value bound *)
  MP_TAC(ISPECL [`Hx:real->real`; `DHx:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                 `xtail:real`; `xc:real`; `xv:real`; `XR:real`; `c:real^1->real^3`; `r:real`;
                 `f0:real`; `h:real`; `Dchi:real->real`; `Db1:real->real`; `Db2:real->real`;
                 `Db3:real->real`; `Mchi:real`; `Mb:real`; `MH:real`; `K:real`; `x2:real`;
                 `f0 * x2 rpow (--(&1 + h))`; `eps:real`; `x:real`; `eta:real`]
         NS_T46L49H_EDIT_A) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`Hx:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `xtail:real`;
                 `xc:real`; `xv:real`; `XR:real`; `c:real^1->real^3`; `r:real`;
                 `Pi0:real->real`; `O:real^1->bool`; `h:real`; `x:real`; `eta:real`]
         NS_T46L49H_EDIT_MOMENTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`Hx:real->real`; `DHx:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                 `xtail:real`; `xc:real`; `xv:real`; `XR:real`; `c:real^1->real^3`; `r:real`;
                 `cex:real`; `MH:real`; `K:real`; `x2:real`; `x:real`; `eta:real`]
         NS_T46L49H_DELTA_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `dl = ns_l49h_Dc cex MH K x2 / XR` THEN
  ABBREV_TAC `dI = real_integral (real_interval[&0,x])
                     (\t. ns_pv (ns_l49h_gI Hx Fn xtail xc XR c) t eta)` THEN
  ABBREV_TAC `dIe = real_integral (real_interval[&0,x])
                      (\t. ns_peta (ns_l49h_gI Hx Fn xtail xc XR c) t eta)` THEN
  ABBREV_TAC `dC = real_integral (real_interval[&0,x])
                     (\t. ns_pv (ns_l49h_gC Hx Fn xtail xc XR c) t eta)` THEN
  ABBREV_TAC `dCe = real_integral (real_interval[&0,x])
                      (\t. ns_peta (ns_l49h_gC Hx Fn xtail xc XR c) t eta)` THEN
  ABBREV_TAC `dS = real_integral (real_interval[&0,x])
                     (\t. ns_pv (ns_l49h_gS Hx Fn xtail xc XR c) t eta)` THEN
  ABBREV_TAC `dSe = real_integral (real_interval[&0,x])
                      (\t. ns_peta (ns_l49h_gS Hx Fn xtail xc XR c) t eta)` THEN
  MP_TAC(SPECL [`cex:real`; `rho:real`; `h:real`; `x:real`] NS_T46L49H_NUMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < cex * x rpow (--(&1 / &2 + h)) /\
                cex * x rpow (--(&1 / &2 + h)) <= rho * h /\
                cex * x2 rpow (--(&1 / &2 + h)) <= cex * x rpow (--(&1 / &2 + h))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LT THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `cex * xc rpow (--(&1 / &2 + h))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46L49H_RPOW_ANTI THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46L49H_RPOW_ANTI THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `u = cex * x rpow (--(&1 / &2 + h))` THEN
  SUBGOAL_THEN `&0 <= dl` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs dI` THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * (f0 * x2 rpow (--(&1 + h))) <= x * (&2 * x * P)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 * &1 <= x * x` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(&1 * &1) * (&2 * P) <= (x * x) * (&2 * P)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `f0 * x2 rpow (--(&1 + h)) <= P` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `dl <= eps * (x * (&2 * x * P))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `eps * (&2 * (f0 * x2 rpow (--(&1 + h))))` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + rho) * (x * (&2 * x * P)) <= (&1 - h) * ns_momI Fn x eta` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= sqrt(&2) * cex * x rpow (&1 - h)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[SQRT_POS_LE; REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= rho pow 2 * (sqrt(&2) * cex * x rpow (&1 - h))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN `(&1 + rho) * (sqrt(&2) * cex * (&1 - rho) * x rpow (&1 - h)) =
                  sqrt(&2) * cex * x rpow (&1 - h) -
                  rho pow 2 * (sqrt(&2) * cex * x rpow (&1 - h))` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `sqrt(&2) * cex * x rpow (&1 - h) <= (&1 - h) * ns_momI Fn x eta` THEN
    UNDISCH_TAC `&0 <= rho pow 2 * (sqrt(&2) * cex * x rpow (&1 - h))` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 * h * ns_momS Fn Un x eta <= x * u pow 2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(&4 * h) * (cex pow 2 * x rpow (--(&2 * h)) / (&4 * h)) =
                  cex pow 2 * x rpow (--(&2 * h))` (fun th -> ONCE_REWRITE_TAC[SYM th]) THENL
     [UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `(&4 * h) * a <= (&4 * h) * b ==> &4 * h * a <= (&4 * h) * b`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(Pi0 eta + ns_momCp Fn x eta) * (&2 * (&1 + &2 * h)) <= u pow 2`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abs(Pi0 eta + ns_momCp Fn x eta) <=
                  cex pow 2 * x rpow (--(&1 + &2 * h)) / (&2 * (&1 + &2 * h))` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(cex pow 2 * x rpow (--(&1 + &2 * h)) / (&2 * (&1 + &2 * h))) *
                  (&2 * (&1 + &2 * h)) = cex pow 2 * x rpow (--(&1 + &2 * h))`
      (fun th -> ONCE_REWRITE_TAC[SYM th]) THENL
     [UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `dl <= rho * u / &25` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `rho * (cex * x2 rpow (--(&1 / &2 + h))) / &25` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `rho * (cex * x2 rpow (--(&1 / &2 + h))) <= rho * u` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `ns_l49h_F Hx Fn xtail xc XR c`;
                 `Un:real^2->real^1`; `x:real`; `eta:real`; `ns_momS Fn Un x eta`;
                 `dS:real`; `dSe:real`; `Pi0 eta + ns_momCp Fn x eta`; `dC:real`; `dCe:real`;
                 `rho:real`; `u:real`; `dl:real`; `P:real`; `eps:real`] NS_T46L49H_CEX_N) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `rho / &2 <= ns_bp_Qm h (ns_l49h_F Hx Fn xtail xc XR c) Un x eta`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49H_CEX_Q THEN
    MAP_EVERY EXISTS_TAC [`ns_momI Fn x eta`; `dI:real`; `dIe:real`; `P:real`; `eps:real`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `dl:real` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `eps * P <= (&1 / &16) * P` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `abs(ns_pv (ns_l49h_F Hx Fn xtail xc XR c) x eta - P) <= &2 * eps * P` THEN
    UNDISCH_TAC `&0 < P` THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NS_T46L49H_CONE_PT THEN
  MAP_EVERY EXISTS_TAC
   [`ns_bp_Qm h (ns_l49h_F Hx Fn xtail xc XR c) Un x eta`;
    `ns_bp_Nm h (ns_l49h_F Hx Fn xtail xc XR c) Un
       (ns_bp_press Pi0 (ns_l49h_F Hx Fn xtail xc XR c)) x eta`;
    `ns_profE (ns_l49h_F Hx Fn xtail xc XR c) x eta`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
  REWRITE_TAC[ns_profbs] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO]);;


(* Fragment f18: the edited-region cone with constants taken from the reference      *)
(* (CONE_EDIT): derivative bounds for chi, the bumps and the heat factor, and the      *)
(* threshold R2.                                                                     *)

let NS_T46L49H_CHI_SMOOTH1 = prove
 (`!xt. smooth_map_on (:real^1) (lift o ns_l49h_chi xt o drop)`,
  GEN_TAC THEN REWRITE_TAC[o_DEF; ns_l49h_chi] THEN
  MP_TAC(ISPECL [`(:real^1)`;
                 `\x:real^1. lift((drop x / xt - exp(&1 / &5)) / (exp(&1 / &2) - exp(&1 / &5)))`]
         SMOOTH_MAP_ON_SMOOTH_STEP_COMPOSE) THEN
  REWRITE_TAC[OPEN_UNIV; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[real_div] THEN NS_T46L49H_SL_TAC THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX; SMOOTH_MAP_ON_ID; OPEN_UNIV]);;

let NS_T46L49H_BUMP_SMOOTH1 = prove
 (`!xc j. smooth_map_on (:real^1) (lift o ns_l49h_bump xc j o drop)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[o_DEF; ns_l49h_bump] THEN
  MP_TAC(ISPECL [`(:real^1)`; `&2 * &j * xc`; `(&2 * &j + &1) * xc`; `drop`]
         NS_T46L49H_SL_BUMP) THEN
  REWRITE_TAC[OPEN_UNIV; LIFT_DROP; ETA_AX; SMOOTH_MAP_ON_ID]);;

let NS_T46L49H_FCL_LE = prove
 (`!cex h t F. &0 < cex /\ &0 <= h /\ &1 <= t /\ &0 < F /\
               F <= cex * inv(sqrt(&2)) * t rpow (--(&1 + h))
               ==> abs F <= cex`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t rpow (--(&1 + h)) <= &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `t:real`; `&1 + h`] NS_T46L49H_RPOW_ANTI) THEN
    REWRITE_TAC[RPOW_ONE] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(sqrt(&2)) <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INV_LE_1 THEN
    MATCH_MP_TAC REAL_LE_RSQRT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(sqrt(&2)) * t rpow (--(&1 + h)) <= &1 * &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC SQRT_POS_LE THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `cex * inv(sqrt(&2)) * t rpow (--(&1 + h)) <= cex * (&1 * &1)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NS_T46L49H_SMALL_ARITH = prove
 (`!E Dc Pmin umin rho XR A B.
     &0 < rho /\ &0 < Pmin /\ &0 < umin /\ &0 <= Dc /\ &0 <= A /\ &0 <= B /\
     E = A + B / Pmin + Dc / (&2 * Pmin) /\
     &3 + &100 * E / rho + &25 * Dc / (rho * umin) <= XR
     ==> &0 <= E / XR /\ E / XR <= rho / &100 /\
         A / XR <= E / XR /\ B / XR <= E / XR * Pmin /\
         Dc / XR <= E / XR * (&2 * Pmin) /\ Dc / XR <= rho * umin / &25 /\ &2 <= XR`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B / Pmin /\ &0 <= Dc / (&2 * Pmin)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &100 * E / rho /\ &0 <= &25 * Dc / (rho * umin)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < XR` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    SIMP_TAC[REAL_LE_LDIV_EQ; ASSUME `&0 < XR`] THEN
    SUBGOAL_THEN `&100 * E / rho <= XR` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[REAL_ARITH `&100 * E / rho = (&100 * E) / rho`; REAL_LE_LDIV_EQ;
             ASSUME `&0 < rho`] THEN
    REAL_ARITH_TAC;
    SIMP_TAC[REAL_LE_DIV2_EQ; ASSUME `&0 < XR`] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH `E / XR * Pmin = (E * Pmin) / XR`] THEN
    SIMP_TAC[REAL_LE_DIV2_EQ; ASSUME `&0 < XR`] THEN
    SUBGOAL_THEN `B = B / Pmin * Pmin` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Pmin` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `E:real`)) THEN
    SUBGOAL_THEN `B / Pmin * Pmin / Pmin = B / Pmin` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Pmin` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ARITH `E / XR * (&2 * Pmin) = (E * (&2 * Pmin)) / XR`] THEN
    SIMP_TAC[REAL_LE_DIV2_EQ; ASSUME `&0 < XR`] THEN
    SUBGOAL_THEN `Dc = Dc / (&2 * Pmin) * (&2 * Pmin)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Pmin` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `E:real`)) THEN
    SUBGOAL_THEN `Dc / (&2 * Pmin) * (&2 * Pmin) / (&2 * Pmin) = Dc / (&2 * Pmin)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Pmin` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC];
    SIMP_TAC[REAL_LE_LDIV_EQ; ASSUME `&0 < XR`] THEN
    SUBGOAL_THEN `&25 * Dc / (rho * umin) <= XR` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < rho * umin` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[REAL_ARITH `&25 * Dc / (rho * umin) = (&25 * Dc) / (rho * umin)`;
             REAL_LE_LDIV_EQ; ASSUME `&0 < rho * umin`] THEN
    REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_T46L49H_DC_POS = prove
 (`!cex MH K x2. &0 <= cex /\ &0 <= MH /\ &0 <= K /\ &0 <= x2 ==> &0 <= ns_l49h_Dc cex MH K x2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49h_Dc] THEN
  SUBGOAL_THEN `&0 <= &4 * cex * MH + &3 * K` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 <= b ==> &0 <= &4 * a + &3 * b`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49H_CONE_EDIT = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1) (Hx:real->real) K.
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un /\
     smooth_map_on (:real^1) (lift o Hx o drop) /\ (!Z. &0 <= Z ==> Hx Z = ns_heat_H h Z) /\
     &0 <= K
     ==> ?R2. &0 < R2 /\
         !XR (c:real^1->real^3) r x eta.
           R2 <= XR /\ ns_l49h_ectx Hx Fn Un xtail xc xv XR c r /\ &1 < r /\
           (!e i. abs e <= &1 /\ 1 <= i /\ i <= 3
                  ==> abs((c(lift e))$i) <= K / XR /\
                      abs((partial_derivative 1 c (lift e))$i) <= K / XR) /\
           xc < x /\ x <= exp(&1 / &2) * xtail /\ abs eta <= &1
           ==> ns_l49h_ncone h Pi0 xgood (ns_l49h_F Hx Fn xtail xc XR c) Un
                             (rho / &2) (&3) x eta /\
               &0 < ns_pv (ns_l49h_F Hx Fn xtail xc XR c) x eta`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_BASICS th) THEN
               STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_FCL th) THEN
               ASSUME_TAC(MATCH_MP NS_T46L49H_REF_I th) THEN
               ASSUME_TAC(MATCH_MP NS_T46L49H_REF_SP th) THEN
               MP_TAC th) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ns_l49_ref] THEN STRIP_TAC THEN
  ABBREV_TAC `x2 = exp(&1 / &2) * xtail` THEN
  SUBGOAL_THEN `&0 < x2 /\ x2 < exp(&1) * xtail` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x2" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LT] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_l49h_chi xtail`; `x2:real`] NS_T46L49H_RDERIV_BOUND) THEN
  REWRITE_TAC[NS_T46L49H_CHI_SMOOTH1] THEN
  DISCH_THEN(X_CHOOSE_THEN `Dchi:real->real` (X_CHOOSE_THEN `Mchi:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`ns_l49h_bump xc 1`; `x2:real`] NS_T46L49H_RDERIV_BOUND) THEN
  REWRITE_TAC[NS_T46L49H_BUMP_SMOOTH1] THEN
  DISCH_THEN(X_CHOOSE_THEN `Db1:real->real` (X_CHOOSE_THEN `Mb1:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`ns_l49h_bump xc 2`; `x2:real`] NS_T46L49H_RDERIV_BOUND) THEN
  REWRITE_TAC[NS_T46L49H_BUMP_SMOOTH1] THEN
  DISCH_THEN(X_CHOOSE_THEN `Db2:real->real` (X_CHOOSE_THEN `Mb2:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`ns_l49h_bump xc 3`; `x2:real`] NS_T46L49H_RDERIV_BOUND) THEN
  REWRITE_TAC[NS_T46L49H_BUMP_SMOOTH1] THEN
  DISCH_THEN(X_CHOOSE_THEN `Db3:real->real` (X_CHOOSE_THEN `Mb3:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`Hx:real->real`; `&1`] NS_T46L49H_RDERIV_BOUND) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `DHx:real->real` (X_CHOOSE_THEN `MH:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(Hx:real->real) (&0) = &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `&0` (ASSUME `!Z. &0 <= Z ==> (Hx:real->real) Z = ns_heat_H h Z`)) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NS_HEAT_H_ZERO THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Mb = Mb1 + Mb2 + Mb3` THEN
  ABBREV_TAC `Pmin = (cex * (&1 - rho) * inv(sqrt(&2))) * x2 rpow (--(&1 + h))` THEN
  ABBREV_TAC `Dc = ns_l49h_Dc cex MH K x2` THEN
  ABBREV_TAC `umin = cex * x2 rpow (--(&1 / &2 + h))` THEN
  SUBGOAL_THEN `&0 < Pmin /\ &0 < umin /\ &0 <= Dc` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Pmin" THEN EXPAND_TAC "umin" THEN EXPAND_TAC "Dc" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[REAL_LT_INV_EQ] THEN MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
        MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LT THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46L49H_DC_POS THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `E = &2 * MH * (&1 + x2 * Mchi) + (&3 * K * (&1 + x2 * Mb)) / Pmin +
                  Dc / (&2 * Pmin)` THEN
  SUBGOAL_THEN `&0 <= &2 * MH * (&1 + x2 * Mchi) /\ &0 <= &3 * K * (&1 + x2 * Mb) /\ &0 <= Mb`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= Mb` ASSUME_TAC THENL [EXPAND_TAC "Mb" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a ==> &0 <= &1 + a`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    SUBGOAL_THEN `&0 <= (&3 * K * (&1 + x2 * Mb)) / Pmin /\ &0 <= Dc / (&2 * Pmin)` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `&3 + &100 * E / rho + &25 * Dc / (rho * umin)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&0 <= &100 * E / rho /\ &0 <= &25 * Dc / (rho * umin)` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`XR:real`; `c:real^1->real^3`; `r:real`; `x:real`; `eta:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`E:real`; `Dc:real`; `Pmin:real`; `umin:real`; `rho:real`; `XR:real`;
                `&2 * MH * (&1 + x2 * Mchi)`; `&3 * K * (&1 + x2 * Mb)`]
         NS_T46L49H_SMALL_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&1 <= x /\ xv <= x` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. xc <= t /\ t <= exp(&1) * xtail
        ==> ns_pv Fn t (&0) = (cex * (&1 - rho) * inv(sqrt(&2))) * t rpow (--(&1 + h))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> let th' = check (fun th ->
        can (find_term (aconv `exp(&1)`)) (concl th) &&
        can (find_term (aconv `inv(sqrt(&2))`)) (concl th) && is_forall (concl th)) th in
      MP_TAC(MP (SPEC `t:real` th') (ASSUME `xc <= t /\ t <= exp(&1) * xtail`))) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. xc <= t ==> abs(ns_pv Fn t (&0)) <= cex` ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_T46L49H_FCL_LE THEN MAP_EVERY EXISTS_TAC [`h:real`; `t:real`] THEN
    FIRST_ASSUM(fun th -> let th' = check (fun th ->
        can (find_term (aconv `inv(sqrt(&2))`)) (concl th) &&
        can (find_term (aconv `(<):real->real->bool`)) (concl th) &&
        not (can (find_term (aconv `exp(&1)`)) (concl th)) &&
        not (can (find_term (aconv `exp(&3)`)) (concl th)) && is_forall (concl th)) th in
      MP_TAC(MP (SPEC `t:real` th') (ASSUME `xc <= t`))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. abs s <= &1 ==> ns_momM Un x s = &0 /\ ns_momJ Fn Un x s = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> let th' = check (fun th ->
        can (find_term (aconv `ns_momM (Un:real^2->real^1)`)) (concl th) &&
        is_forall (concl th) && length(fst(strip_forall(concl th))) = 2) th in
      ACCEPT_TAC(MP (SPECL [`x:real`; `s:real`] th')
                    (CONJ (ASSUME `xv <= x`) (ASSUME `abs s <= &1`))));
    ALL_TAC] THEN
  SUBGOAL_THEN `xc <= x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s. abs s <= &1 ==> ns_momI Fn x s = ns_momI Fn x (&0)) /\
    sqrt(&2) * cex * x rpow (&1 - h) <= (&1 - h) * ns_momI Fn x eta`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> let th' = check (fun th ->
        can (find_term (aconv `ns_momI (Fn:real^2->real^1)`)) (concl th) &&
        can (find_term (aconv `sqrt(&2)`)) (concl th) && is_forall (concl th)) th in
      CONJ_TAC THENL
       [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
        ACCEPT_TAC(CONJUNCT1(MP (SPECL [`x:real`; `s:real`] th')
                                (CONJ (ASSUME `xc <= x`) (ASSUME `abs s <= &1`))));
        ACCEPT_TAC(CONJUNCT2(MP (SPECL [`x:real`; `eta:real`] th')
                                (CONJ (ASSUME `xc <= x`) (ASSUME `abs eta <= &1`))))]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s. abs s <= &1 ==> ns_momS Fn Un x s = ns_momS Fn Un x (&0)) /\
    (!s. abs s <= &1 ==> Pi0 s + ns_momCp Fn x s = Pi0 (&0) + ns_momCp Fn x (&0)) /\
    &0 <= ns_momS Fn Un x eta /\
    ns_momS Fn Un x eta <= cex pow 2 * x rpow (--(&2 * h)) / (&4 * h) /\
    --(cex pow 2 * x rpow (--(&1 + &2 * h)) / (&2 * (&1 + &2 * h))) <=
      Pi0 eta + ns_momCp Fn x eta /\
    Pi0 eta + ns_momCp Fn x eta <= &0`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> let th' = check (fun th ->
        can (find_term (aconv `ns_momS (Fn:real^2->real^1) (Un:real^2->real^1)`)) (concl th) &&
        can (find_term (aconv `ns_momCp (Fn:real^2->real^1)`)) (concl th) &&
        is_forall (concl th)) th in
      let at s = MP (SPECL [`x:real`; s] th') (CONJ (ASSUME `xc <= x`) (ASSUME (mk_comb(mk_comb(`(<=):real->real->bool`, mk_comb(`abs`, s)), `&1`)))) in
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `s:real` THEN DISCH_TAC THEN ACCEPT_TAC(CONJUNCT1(at `s:real`));
        X_GEN_TAC `s:real` THEN DISCH_TAC THEN
        ACCEPT_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(at `s:real`)))));
        MP_TAC(at `eta:real`) THEN SIMP_TAC[];
        MP_TAC(at `eta:real`) THEN SIMP_TAC[];
        MP_TAC(at `eta:real`) THEN SIMP_TAC[];
        MP_TAC(at `eta:real`) THEN SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. abs t <= x2 ==> abs(Dchi t) <= Mchi /\ abs(Db1 t) <= Mb /\
                                    abs(Db2 t) <= Mb /\ abs(Db3 t) <= Mb`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MAP_EVERY (fun f -> FIRST_ASSUM(fun th -> let th' = check (fun th ->
        can (find_term (aconv f)) (concl th) && is_forall (concl th) &&
        is_imp (snd(strip_forall(concl th)))) th in
      MP_TAC(MP (SPEC `t:real` th') (ASSUME `abs t <= x2`))))
      [`Dchi:real->real`; `Db1:real->real`; `Db2:real->real`; `Db3:real->real`] THEN
    EXPAND_TAC "Mb" THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. abs z <= &1 ==> abs((Hx:real->real) z - &1) <= MH * abs z /\
                                    abs(DHx z) <= MH`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> let th' = check (fun th ->
        can (find_term (aconv `DHx:real->real`)) (concl th) && is_forall (concl th) &&
        is_imp (snd(strip_forall(concl th)))) th in
      MP_TAC(MP (SPEC `z:real` th') (ASSUME `abs z <= &1`))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 3
                    ==> abs(((c:real^1->real^3)(lift eta))$i) <= K / XR /\
                        abs((partial_derivative 1 c (lift eta))$i) <= K / XR`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> let th' = check (fun th ->
        can (find_term (aconv `K / XR`)) (concl th) && is_forall (concl th) &&
        length(fst(strip_forall(concl th))) = 2) th in
      ACCEPT_TAC(MP (SPECL [`eta:real`; `i:num`] th')
                    (CONJ (ASSUME `abs eta <= &1`) (ASSUME `1 <= i /\ i <= 3`))));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `xgood:real`; `Hx:real->real`; `DHx:real->real`;
                 `Fn:real^2->real^1`; `Un:real^2->real^1`; `xtail:real`; `xc:real`; `xv:real`;
                 `XR:real`; `c:real^1->real^3`; `r:real`; `cex:real`; `rho:real`;
                 `O:real^1->bool`; `Dchi:real->real`; `Db1:real->real`; `Db2:real->real`;
                 `Db3:real->real`; `Mchi:real`; `Mb:real`; `MH:real`; `K:real`; `x2:real`;
                 `E / XR`; `x:real`; `eta:real`] NS_T46L49H_CONE_EDIT_X) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;


(* Fragment f19: rescaling of smoothness (RS_SMOOTH, RS_MSMOOTH), of the pressure     *)
(* datum (RS_PI0), and the existence of the editing context (ECTX_EXISTS).          *)

let NS_T46L49H_RS_SMOOTH = prove
 (`!XR S (g:real^2->real^1).
     &0 < XR /\ open S /\ (!w:real^2. w IN S ==> vector[w$1 / XR; w$2]:real^2 IN S) /\
     smooth_map_on S g
     ==> smooth_map_on S (\w:real^2. g(vector[w$1 / XR; w$2]))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^2. (g:real^2->real^1)(vector[w$1 / XR; w$2])) =
                g o (\w:real^2. vector[w$1 / XR; w$2]:real^2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `S:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(\w:real^2. vector[w$1 / XR; w$2]:real^2) =
                  (\w:real^2. vector[w$1 / XR; w$2]:real^2) o (\w. w)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN
    ASM_REWRITE_TAC[NS_T46L49H_SCALE_LINEAR; SMOOTH_MAP_ON_ID]]);;

let NS_T46L49H_RS_MSMOOTH = prove
 (`!XR (G:real^2->real^1) (U:real^2->real^1) r.
     &0 < XR /\ ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < r} G U /\
     (!x e. &0 <= x /\ abs e < r ==> ns_l49h_int5 G U x e)
     ==> ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < r}
                       (ns_l49h_rsF XR G) (ns_l49h_rs XR U)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  ABBREV_TAC `S = {w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
  SUBGOAL_THEN `open (S:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[NS_T46L49H_OPEN_STRIP]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN S ==> vector[w$1 / XR; w$2]:real^2 IN S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(g:real^2->real^1) c. smooth_map_on S g
                  ==> smooth_map_on S (\w:real^2. c % g(vector[w$1 / XR; w$2]))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L49H_RS_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN S
                  ==> ns_l49h_int5 G U (w$1 / XR) (w$2) /\ &0 <= w$1`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_l49h_rsF] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_l49h_rs] THEN MATCH_MP_TAC NS_T46L49H_RS_SMOOTH THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^2. XR % ns_bp_mmap (ns_momM (U:real^2->real^1)) (vector[w$1 / XR; w$2])`;
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^2. (XR * sqrt XR) %
                 ns_bp_mmap (ns_momI (G:real^2->real^1)) (vector[w$1 / XR; w$2])`;
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^2. (XR * sqrt XR) %
                 ns_bp_mmap (ns_momJ (G:real^2->real^1) U) (vector[w$1 / XR; w$2])`;
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^2. XR %
                 ns_bp_mmap (ns_momS (G:real^2->real^1) U) (vector[w$1 / XR; w$2])`;
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^2. &1 %
                 ns_bp_mmap (ns_momCp (G:real^2->real^1)) (vector[w$1 / XR; w$2])`] THEN
  (REPEAT CONJ_TAC THENL
    [FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC;
     MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC NS_T46L49H_RS_SMOOTH THEN ASM_REWRITE_TAC[]]) THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
    can (find_term (aconv `ns_l49h_int5`)) (concl th) && is_forall (concl th) &&
    length(fst(strip_forall(concl th))) = 1)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`XR:real`; `G:real^2->real^1`; `U:real^2->real^1`; `(w:real^2)$1`;
                 `(w:real^2)$2`] NS_T46L49H_RS_MOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_bp_mmap; VECTOR_2; GSYM LIFT_CMUL; VECTOR_MUL_LID; REAL_MUL_LID] THEN
  TRY(AP_TERM_TAC THEN REAL_ARITH_TAC));;

let NS_T46L49H_RS_PI0 = prove
 (`!XR (G:real^2->real^1) (Pi0:real->real) eta.
     &0 < XR /\ (\t. ns_pv G t eta pow 2) real_integrable_on {t | &0 <= t} /\
     Pi0 eta = --(real_integral {t | &0 <= t} (\t. ns_pv G t eta pow 2))
     ==> (\x. ns_pv (ns_l49h_rsF XR G) x eta pow 2) real_integrable_on {x | &0 <= x} /\
         Pi0 eta = --(real_integral {x | &0 <= x} (\x. ns_pv (ns_l49h_rsF XR G) x eta pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. ns_pv (ns_l49h_rsF XR G) x eta pow 2) =
                (\x. inv XR * ns_pv (G:real^2->real^1) (x / XR) eta pow 2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NS_T46L49H_RS_PV] THEN GEN_TAC THEN
    REWRITE_TAC[REAL_POW_DIV] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`\t. ns_pv (G:real^2->real^1) t eta pow 2`; `XR:real`]
                          NS_T46L49H_INTEGRAL_SCALE_HALF)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\x. ns_pv (G:real^2->real^1) (x / XR) eta pow 2`; `inv XR`;
                           `{x | &0 <= x}`] REAL_INTEGRAL_LMUL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `real_integral {x | &0 <= x} (\x. ns_pv (G:real^2->real^1) (x / XR) eta pow 2) =
               XR * real_integral {x | &0 <= x} (\t. ns_pv G t eta pow 2)` THEN
  UNDISCH_TAC `Pi0 eta = --(real_integral {t | &0 <= t} (\t. ns_pv (G:real^2->real^1) t eta pow 2))` THEN
  NS_T46L49H_GEN_INTEGRALS_TAC THEN
  UNDISCH_TAC `&0 < XR` THEN CONV_TAC REAL_FIELD);;

let NS_T46L49H_MSMOOTH_SUBSET = prove
 (`!S T (G:real^2->real^1) (U:real^2->real^1).
     ns_bp_msmooth S G U /\ T SUBSET S ==> ns_bp_msmooth T G U`,
  REWRITE_TAC[ns_bp_msmooth] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN
  ASM_REWRITE_TAC[]);;

let NS_T46L49H_ECTX_EXISTS = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1) (Hx:real->real) XR
    (c:real^1->real^3) O.
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un /\
     smooth_map_on (:real^1) (lift o Hx o drop) /\ &0 < XR /\
     open O /\ (!e. abs e <= &1 ==> lift e IN O) /\ smooth_map_on O c
     ==> ?r. &1 < r /\ ns_l49h_ectx Hx Fn Un xtail xc xv XR c r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_BASICS th) THEN
               STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_SMOOTH th) THEN
               MP_TAC th) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ns_l49_ref] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`IMAGE lift (real_interval[--(&1),&1])`; `O:real^1->bool`]
         NS_T46L49H_THICKEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM real_compact; REAL_COMPACT_INTERVAL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `min r (&1 + d)` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_l49h_ectx] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < xc /\ &0 < min r (&1 + d)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `lift(max (--(&1)) (min (&1) s))` THEN
    REWRITE_TAC[IN_IMAGE; IN_REAL_INTERVAL; DIST_LIFT] THEN CONJ_TAC THENL
     [EXISTS_TAC `max (--(&1)) (min (&1) s)` THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_T46L49H_MSMOOTH_SUBSET THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (aconv `ns_l49h_int5`)) (concl th) && is_forall (concl th))) THEN
    ASM_REAL_ARITH_TAC]);;


(* Fragment f20: rescaled clauses of ns_bp_outer: positivity (RS_C4), integrability   *)
(* (RS_C5), the inner region (RS_C7), the patches (RS_C8), the region beyond xv (RS_C9), *)
(* the limits (RS_LIMS) and the renormalized angular identity (RS_ANG).               *)

let NS_T46L49H_RS_C4 = prove
 (`!XR (G:real^2->real^1).
     &0 < XR /\ (!x eta. &0 < x /\ abs eta <= &1 ==> &0 < ns_pv G x eta)
     ==> !X eta. &0 < X /\ abs eta <= &1 ==> &0 < ns_pv (ns_l49h_rsF XR G) X eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46L49H_RS_PV] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_DIV];
    MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]]);;

let NS_T46L49H_RS_C5 = prove
 (`!XR (G:real^2->real^1) (U:real^2->real^1) r.
     &0 < XR /\ &1 < r /\ (!x e. &0 <= x /\ abs e < r ==> ns_l49h_int5 G U x e)
     ==> !X eta. &0 <= X /\ abs eta <= &1
           ==> (\x. ns_pv (ns_l49h_rs XR U) x eta) real_integrable_on real_interval[&0,X] /\
               (\x. ns_profH (ns_l49h_rsF XR G) x eta) real_integrable_on real_interval[&0,X] /\
               (\x. ns_pv (ns_l49h_rs XR U) x eta * ns_profH (ns_l49h_rsF XR G) x eta)
                 real_integrable_on real_interval[&0,X] /\
               (\x. ns_pv (ns_l49h_rs XR U) x eta pow 2 -
                    ns_profE (ns_l49h_rsF XR G) x eta pow 2 / &2)
                 real_integrable_on real_interval[&0,X] /\
               (\x. ns_pv (ns_l49h_rsF XR G) x eta pow 2) real_integrable_on real_interval[&0,X]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`XR:real`; `G:real^2->real^1`; `U:real^2->real^1`; `X:real`; `eta:real`]
         NS_T46L49H_RS_MOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    SIMP_TAC[ns_l49h_int5]]);;

let NS_T46L49H_RS_C7 = prove
 (`!XR (G:real^2->real^1) (U:real^2->real^1) Pstar.
     &0 < XR /\
     (!x eta. &0 < x /\ x <= &1 /\ abs eta <= &1
              ==> ns_pv U x eta = &4 * eta /\
                  ns_profE G x eta = Pstar * inv(&1 + eta pow 2) * x rpow (&1 / &10))
     ==> !X eta. &0 < X /\ X <= XR /\ abs eta <= &1
                 ==> ns_pv (ns_l49h_rs XR U) X eta = &4 * eta /\
                     ns_profE (ns_l49h_rsF XR G) X eta =
                     Pstar * inv(&1 + eta pow 2) * (X / XR) rpow (&1 / &10)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_T46L49H_RS_PV; NS_T46L49H_RS_EH] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L49H_RPOW_SCALE = prove
 (`!X XR p. &0 < X /\ &0 < XR
            ==> (X / XR) rpow (--p) = XR rpow p * X rpow (--p)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RPOW_DIV; REAL_LT_IMP_LE; RPOW_NEG] THEN
  SUBGOAL_THEN `&0 < XR rpow p` MP_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_T46L49H_RS_C8 = prove
 (`!XR (G:real^2->real^1) (U:real^2->real^1) (al:num->real) (be:num->real) c1 lam.
     &0 < XR /\ (!j. 1 <= j /\ j <= 4 ==> &0 <= al j) /\
     (!j x eta. 1 <= j /\ j <= 4 /\ al j < x /\ x < be j /\ abs eta <= &1
                ==> ns_pv U x eta = &0 /\
                    ns_profE G x eta = c1 * inv(&1 + eta pow 2) * x rpow (--(&1 / &2 + lam)))
     ==> !j X eta. 1 <= j /\ j <= 4 /\ XR * al j < X /\ X < XR * be j /\ abs eta <= &1
                   ==> ns_pv (ns_l49h_rs XR U) X eta = &0 /\
                       (~(j = 2)
                        ==> ns_profE (ns_l49h_rsF XR G) X eta =
                            (c1 * XR rpow (&1 / &2 + lam)) * inv(&1 + eta pow 2) *
                            X rpow (--(&1 / &2 + lam)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `XR * al(j:num)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `X / XR`; `eta:real`] o check (fun th ->
    can (find_term (aconv `c1:real`)) (concl th))) THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_SIMP_TAC[NS_T46L49H_RS_PV; NS_T46L49H_RS_EH] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[NS_T46L49H_RPOW_SCALE] THEN REAL_ARITH_TAC);;

let NS_T46L49H_RS_C9 = prove
 (`!XR (G:real^2->real^1) (U:real^2->real^1) r xv.
     &0 < XR /\ &1 < r /\ &0 <= xv /\
     (!x e. &0 <= x /\ abs e < r ==> ns_l49h_int5 G U x e) /\
     (!x eta. xv <= x /\ abs eta <= &1
              ==> ns_pv U x eta = &0 /\ ns_momM U x eta = &0 /\ ns_momJ G U x eta = &0)
     ==> !X eta. XR * xv <= X /\ abs eta <= &1
                 ==> ns_pv (ns_l49h_rs XR U) X eta = &0 /\
                     ns_momM (ns_l49h_rs XR U) X eta = &0 /\
                     ns_momJ (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= X /\ xv <= X / XR` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `XR * xv` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`XR:real`; `G:real^2->real^1`; `U:real^2->real^1`; `X:real`; `eta:real`]
         NS_T46L49H_RS_MOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[NS_T46L49H_RS_PV] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X / XR`; `eta:real`] o check (fun th ->
    can (find_term (aconv `ns_momJ (G:real^2->real^1) (U:real^2->real^1)`)) (concl th) &&
    is_forall (concl th))) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[REAL_MUL_RZERO]);;

let NS_T46L49H_RS_LIMS = prove
 (`!XR (G:real^2->real^1) (U:real^2->real^1) r xv eta.
     &0 < XR /\ &1 < r /\ &0 <= xv /\ abs eta <= &1 /\
     (!x e. &0 <= x /\ abs e < r ==> ns_l49h_int5 G U x e) /\
     (!x. xv <= x ==> ns_momM U x eta = &0 /\ ns_momJ G U x eta = &0) /\
     ((\x. ns_momS G U x eta) ---> &0) at_posinfinity
     ==> ((\X. ns_momM (ns_l49h_rs XR U) X eta) ---> &0) at_posinfinity /\
         ((\X. ns_momJ (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta) ---> &0) at_posinfinity /\
         ((\X. ns_momS (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta) ---> &0) at_posinfinity`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!X. &0 <= X
        ==> ns_momM (ns_l49h_rs XR U) X eta = XR * ns_momM U (X / XR) eta /\
            ns_momJ (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta =
              XR * sqrt XR * ns_momJ G U (X / XR) eta /\
            ns_momS (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta =
              XR * ns_momS G U (X / XR) eta`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`XR:real`; `G:real^2->real^1`; `U:real^2->real^1`; `X:real`; `eta:real`]
           NS_T46L49H_RS_MOM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN EXISTS_TAC `\X:real. &0` THEN
    REWRITE_TAC[REALLIM_CONST; EVENTUALLY_AT_POSINFINITY] THEN
    EXISTS_TAC `XR * xv + &1` THEN X_GEN_TAC `X:real` THEN REWRITE_TAC[real_ge] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= X /\ xv <= X / XR` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `&0 <= XR * xv` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ASM_REAL_ARITH_TAC];
        ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_MUL_RZERO];
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN EXISTS_TAC `\X:real. &0` THEN
    REWRITE_TAC[REALLIM_CONST; EVENTUALLY_AT_POSINFINITY] THEN
    EXISTS_TAC `XR * xv + &1` THEN X_GEN_TAC `X:real` THEN REWRITE_TAC[real_ge] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= X /\ xv <= X / XR` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `&0 <= XR * xv` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ASM_REAL_ARITH_TAC];
        ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_MUL_RZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\X. XR * ns_momS (G:real^2->real^1) U (X / XR) eta` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&0` THEN
    X_GEN_TAC `X:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `((\x. ns_momS (G:real^2->real^1) U x eta) ---> &0) at_posinfinity` THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / XR`) THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `XR * abs b` THEN
  X_GEN_TAC `X:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X / XR`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[real_ge] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN `b * XR <= abs b * XR` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_LT_RDIV_EQ] THEN
  REAL_ARITH_TAC);;

let NS_T46L49H_ANG_PT = prove
 (`!XR X cex h. &0 < XR /\ &0 <= X
     ==> sqrt(&2 * X) * (cex * XR rpow (&1 / &2 + h)) * X rpow (--(&1 / &2 + h)) =
         sqrt XR * (sqrt(&2 * (X / XR)) * cex * (X / XR) rpow (--(&1 / &2 + h)))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `X = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_RZERO; real_div; REAL_MUL_LZERO; SQRT_0]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`XR:real`; `X:real`] NS_T46L49H_SQRT_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`X:real`; `XR:real`; `&1 / &2 + h`] NS_T46L49H_RPOW_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&0 < sqrt XR` MP_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_T46L49H_RS_ANG = prove
 (`!XR (G:real^2->real^1) cex h eta.
     &0 < XR /\
     (\x. ns_profH G x eta - sqrt(&2 * x) * cex * x rpow (--(&1 / &2 + h)))
       real_integrable_on {x | &0 <= x} /\
     real_integral {x | &0 <= x}
       (\x. ns_profH G x eta - sqrt(&2 * x) * cex * x rpow (--(&1 / &2 + h))) = &0
     ==> (\X. ns_profH (ns_l49h_rsF XR G) X eta -
              sqrt(&2 * X) * (cex * XR rpow (&1 / &2 + h)) * X rpow (--(&1 / &2 + h)))
           real_integrable_on {X | &0 <= X} /\
         real_integral {X | &0 <= X}
           (\X. ns_profH (ns_l49h_rsF XR G) X eta -
                sqrt(&2 * X) * (cex * XR rpow (&1 / &2 + h)) * X rpow (--(&1 / &2 + h))) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\x. ns_profH (G:real^2->real^1) x eta - sqrt(&2 * x) * cex * x rpow (--(&1 / &2 + h))`;
     `XR:real`] NS_T46L49H_INTEGRAL_SCALE_HALF)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!X. X IN {X | &0 <= X}
        ==> sqrt XR * (ns_profH (G:real^2->real^1) (X / XR) eta -
                       sqrt(&2 * (X / XR)) * cex * (X / XR) rpow (--(&1 / &2 + h))) =
            ns_profH (ns_l49h_rsF XR G) X eta -
            sqrt(&2 * X) * (cex * XR rpow (&1 / &2 + h)) * X rpow (--(&1 / &2 + h))`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NS_T46L49H_RS_EH; NS_T46L49H_ANG_PT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
    EXISTS_TAC `\X. sqrt XR * (ns_profH (G:real^2->real^1) (X / XR) eta -
                       sqrt(&2 * (X / XR)) * cex * (X / XR) rpow (--(&1 / &2 + h)))` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `real_integral {X | &0 <= X}
     (\X. sqrt XR * (ns_profH (G:real^2->real^1) (X / XR) eta -
                     sqrt(&2 * (X / XR)) * cex * (X / XR) rpow (--(&1 / &2 + h))))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\X. ns_profH (G:real^2->real^1) (X / XR) eta -
          sqrt(&2 * (X / XR)) * cex * (X / XR) rpow (--(&1 / &2 + h))`;
     `sqrt XR`; `{X | &0 <= X}`] REAL_INTEGRAL_LMUL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ENTIRE] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RZERO]);;


(* Fragment f21: the rescaled exterior clauses (RS_EXT) and the rescaled cone clause  *)
(* of ns_bp_outer (RS_CONE, from CONE_XFER).                                        *)

let NS_T46L49H_RS_EXT = prove
 (`!XR (G:real^2->real^1) (U:real^2->real^1) r h cex rho xtail.
     &0 < XR /\ &1 < r /\ &0 < xtail /\ &0 <= rho /\
     ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < r} G U /\
     (!x e. &0 <= x /\ abs e < r ==> ns_l49h_int5 G U x e) /\
     (!x eta. xtail <= x /\ abs eta <= &1 ==> ns_pv U x eta = &0 /\ ns_momM U x eta = &0) /\
     (!x eta. exp(&1 / &2) * xtail <= x /\ abs eta <= &1
              ==> ns_profE G x eta =
                  cex * x rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / (XR * x)) *
                  ns_l49_fo rho (log(x / xtail)))
     ==> (!X eta. exp(&3) * XR * xtail <= X /\ abs eta <= &1
                  ==> ns_pv (ns_l49h_rs XR U) X eta = &0 /\
                      ns_bp_V0m h (ns_l49h_rs XR U) X eta = &0 /\
                      ns_profE (ns_l49h_rsF XR G) X eta =
                      (cex * XR rpow (&1 / &2 + h)) * X rpow (--(&1 / &2 + h)) *
                      ns_heat_H h (&2 * ns_dd eta / X)) /\
         (!X eta. XR * xtail <= X /\ abs eta <= &1 ==> ns_pv (ns_l49h_rs XR U) X eta = &0) /\
         (!X eta. exp(&1 / &2) * XR * xtail <= X /\ abs eta <= &1
                  ==> ns_profE (ns_l49h_rsF XR G) X eta =
                      ns_l49_Eext h rho (cex * XR rpow (&1 / &2 + h)) (XR * xtail) X eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!X eta. XR * xtail <= X /\ abs eta <= &1
                        ==> ns_pv (ns_l49h_rs XR U) X eta = &0 /\
                            ns_momM (ns_l49h_rs XR U) X eta = &0`
  (LABEL_TAC "uz") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `xtail <= X / XR /\ &0 <= X` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `XR * xtail` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`XR:real`; `G:real^2->real^1`; `U:real^2->real^1`; `X:real`; `eta:real`]
           NS_T46L49H_RS_MOM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[NS_T46L49H_RS_PV] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X / XR`; `eta:real`] o check (fun th ->
      can (find_term (aconv `ns_momM (U:real^2->real^1)`)) (concl th) && is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[REAL_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. exp(&1 / &2) * XR * xtail <= X /\ abs eta <= &1
            ==> ns_profE (ns_l49h_rsF XR G) X eta =
                ns_l49_Eext h rho (cex * XR rpow (&1 / &2 + h)) (XR * xtail) X eta`
  (LABEL_TAC "ee") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `exp(&1 / &2) * XR * xtail` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46L49H_RS_EH] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X / XR`; `eta:real`] o check (fun th ->
      can (find_term (aconv `ns_l49_fo`)) (concl th) && is_forall (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ns_l49_Eext] THEN
    SUBGOAL_THEN `XR * X / XR = X /\ (X / XR) / xtail = X / (XR * xtail)`
      (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `&0 < XR` THEN UNDISCH_TAC `&0 < xtail` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46L49H_RPOW_SCALE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "uz" (fun th -> ACCEPT_TAC(CONJUNCT1(MP (SPECL [`X:real`; `eta:real`] th)
                       (ASSUME `XR * xtail <= X /\ abs eta <= &1`))));
      USE_THEN "ee" ACCEPT_TAC]] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `XR * xtail <= X /\ exp(&1 / &2) * XR * xtail <= X /\ &0 < X`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < XR * xtail` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= exp(&3) /\ exp(&1 / &2) <= exp(&3)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_EXP_MONO_LE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&1 / &5)` THEN
        CONJ_TAC THENL [REWRITE_TAC[NS_T46L49H_EXP_ORDER]; ALL_TAC] THEN
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 * (XR * xtail) <= exp(&3) * (XR * xtail) /\
                  exp(&1 / &2) * (XR * xtail) <= exp(&3) * (XR * xtail)` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `exp(&3) * XR * xtail <= X` THEN UNDISCH_TAC `&0 < XR * xtail` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "uz" (fun th -> STRIP_ASSUME_TAC(MP (SPECL [`X:real`; `eta:real`] th)
                   (CONJ (ASSUME `XR * xtail <= X`) (ASSUME `abs eta <= &1`)))) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ns_bp_V0m] THEN
    SUBGOAL_THEN `ns_bp_deta (ns_momM (ns_l49h_rs XR U)) X eta = &0` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L49H_DETA_CONST THEN
      EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
      MP_TAC(ISPECL [`XR:real`; `G:real^2->real^1`; `U:real^2->real^1`; `r:real`]
             NS_T46L49H_RS_MSMOOTH) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC] THEN
      ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP; IN_ELIM_THM; VECTOR_2] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      USE_THEN "uz" (fun th ->
        REWRITE_TAC[CONJUNCT2(MP (SPECL [`X:real`; `s:real`] th)
                       (CONJ (ASSUME `XR * xtail <= X`) (ASSUME `abs s <= &1`)));
                    CONJUNCT2(MP (SPECL [`X:real`; `&0`] th)
                       (CONJ (ASSUME `XR * xtail <= X`) (REAL_ARITH `abs(&0) <= &1`)))]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; real_div; REAL_MUL_LZERO; REAL_SUB_REFL];
    USE_THEN "ee" (fun th -> REWRITE_TAC[MP (SPECL [`X:real`; `eta:real`] th)
                    (CONJ (ASSUME `exp(&1 / &2) * XR * xtail <= X`) (ASSUME `abs eta <= &1`))]) THEN
    REWRITE_TAC[ns_l49_Eext] THEN
    SUBGOAL_THEN `ns_l49_fo rho (log(X / (XR * xtail))) = &1` (fun th -> REWRITE_TAC[th]) THENL
     [MP_TAC(SPECL [`rho:real`; `log(X / (XR * xtail))`] NS_T46L49H_FO_PROPS) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(SPECL [`X:real`; `XR * xtail`; `&3`] NS_T46L49H_LOG_BOUNDS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC];
      REAL_ARITH_TAC]]);;

let NS_T46L49H_RS_CONE = prove
 (`!h (Pi0:real->real) xgood (G:real^2->real^1) (U:real^2->real^1) XR r xtail c0 Bd mu P0 O.
     &0 < XR /\ &1 < r /\ exp(--(&5)) <= xgood /\
     ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < r} G U /\
     (!x e. &0 <= x /\ abs e < r ==> ns_l49h_int5 G U x e) /\
     open O /\ (!e. abs e <= &1 ==> lift e IN O) /\ smooth_map_on O (lift o Pi0 o drop) /\
     (!x eta. exp(--(&5)) <= x /\ x <= exp(&1 / &2) * xtail /\ abs eta <= &1
              ==> ns_l49h_ncone h Pi0 xgood G U c0 Bd x eta) /\
     &0 < c0 /\ &0 < mu /\ mu <= c0 /\
     (!a b w p. c0 <= a /\ a <= Bd /\ abs b <= Bd /\ abs w <= Bd /\
                c0 <= a - b * w /\
                c0 <= &2 - (&2 * b * w + b pow 2 / a + (a - &2) * w pow 2) /\
                P0 <= p
                ==> mu <= a /\ mu <= (p + (--b / a) * (w * p)) - &2 /\
                    mu <= ns_cone_U (p + (--b / a) * (w * p)) (w * p - (--b / a) * p) -
                          (a + b pow 2 / a)) /\
     P0 <= XR * c0
     ==> (!X eta. exp(--(&5)) * XR <= X /\ X <= exp(&1 / &2) * XR * xtail /\ abs eta <= &1
                  ==> let a = ns_profa (ns_l49h_rsF XR G) X eta
                      and bs = ns_profbs (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta
                      and p1 = ns_bp_ps1m h (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta
                      and p2 = ns_bp_ps2m h (ns_l49h_rsF XR G) (ns_l49h_rs XR U)
                                          (ns_bp_press Pi0 (ns_l49h_rsF XR G)) X eta in
                      mu <= a /\ mu <= (p1 + (--bs / a) * p2) - &2 /\
                      mu <= ns_cone_U (p1 + (--bs / a) * p2) (p2 - (--bs / a) * p1) -
                            (a + bs pow 2 / a)) /\
         (!X eta. XR * xgood <= X /\ X <= exp(&1 / &2) * XR * xtail /\ abs eta <= &1
                  ==> mu <= (ns_profa (ns_l49h_rsF XR G) X eta +
                             ns_profbs (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta pow 2 /
                             ns_profa (ns_l49h_rsF XR G) X eta) - &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < r} G U`) THEN
  REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `G:real^2->real^1`; `O:real^1->bool`;
                 `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}`] NS_T46L49H_PRESS_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!X eta. exp(--(&5)) * XR <= X /\ X <= exp(&1 / &2) * XR * xtail /\ abs eta <= &1
            ==> (let a = ns_profa (ns_l49h_rsF XR G) X eta
                 and bs = ns_profbs (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta
                 and p1 = ns_bp_ps1m h (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta
                 and p2 = ns_bp_ps2m h (ns_l49h_rsF XR G) (ns_l49h_rs XR U)
                                     (ns_bp_press Pi0 (ns_l49h_rsF XR G)) X eta in
                 mu <= a /\ mu <= (p1 + (--bs / a) * p2) - &2 /\
                 mu <= ns_cone_U (p1 + (--bs / a) * p2) (p2 - (--bs / a) * p1) -
                       (a + bs pow 2 / a)) /\
                (XR * xgood <= X
                 ==> mu <= (ns_profa (ns_l49h_rsF XR G) X eta +
                            ns_profbs (ns_l49h_rsF XR G) (ns_l49h_rs XR U) X eta pow 2 /
                            ns_profa (ns_l49h_rsF XR G) X eta) - &2)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `exp(--(&5)) * XR` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `vector[X / XR; eta] IN {w:real^2 | &0 < w$1 /\ abs(w$2) < r} /\
                  vector[X / XR; eta] IN {w:real^2 | &0 < w$1 /\ abs(w$2) < r} INTER
                                         {w:real^2 | lift(w$2) IN O}`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_INTER; IN_ELIM_THM; VECTOR_2] THEN
      ASM_SIMP_TAC[REAL_LT_DIV] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L49H_CONE_XFER THEN
    MAP_EVERY EXISTS_TAC [`c0:real`; `Bd:real`; `P0:real`; `r:real`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
      ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
      ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
      ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
      ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
      ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
      ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r} INTER {w:real^2 | lift(w$2) IN O}` THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN
    SUBGOAL_THEN `exp(--(&5)) * XR <= X` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `XR * xgood` THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]]]);;


(* Fragment f22: the exterior form of the edited profile (EXT_PROFILE) and the       *)
(* normalized facts for the edited pair at one XR (NORM_XR).                          *)

let NS_T46L49H_EXT_PROFILE = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1) (Hx:real->real) XR
    (c:real^1->real^3) x eta.
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un /\
     (!Z. &0 <= Z ==> Hx Z = ns_heat_H h Z) /\ &0 < XR /\ &7 * xc <= x /\ abs eta <= &1
     ==> &0 < ns_pv (ns_l49h_F Hx Fn xtail xc XR c) x eta /\
         (exp(&1 / &2) * xtail <= x
          ==> ns_profE (ns_l49h_F Hx Fn xtail xc XR c) x eta =
              cex * x rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / (XR * x)) *
              ns_l49_fo rho (log(x / xtail)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_BASICS th) THEN MP_TAC th)
    STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ns_l49_ref] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ xc <= x` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 * ns_dd eta / (XR * x)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `eta:real` NS_T46L49H_DD_BOUND) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `&2 * ns_dd eta / (XR * x)`] NS_HEAT_H_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`xtail:real`; `x:real`] NS_T46L49H_CHI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_pv (ns_l49h_F Hx Fn xtail xc XR c) x eta =
    ns_pv Fn x eta * ((&1 - ns_l49h_chi xtail x) +
                      ns_l49h_chi xtail x * ns_heat_H h (&2 * ns_dd eta / (XR * x)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46L49H_F_PV] THEN
    MP_TAC(ISPECL [`Hx:real->real`; `Fn:real^2->real^1`; `xtail:real`; `xc:real`; `XR:real`;
                   `c:real^1->real^3`; `x:real`; `eta:real`] NS_T46L49H_DF_REGIONS) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MP (CONJUNCT2(CONJUNCT2 th)) (ASSUME `&7 * xc <= x`)]) THEN
    SUBGOAL_THEN `(Hx:real->real) (&2 * ns_dd eta / (XR * x)) =
                  ns_heat_H h (&2 * ns_dd eta / (XR * x))` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `&0 < ns_pv (Fn:real^2->real^1) x eta`)) (snd(strip_forall(concl th))) ||
        (is_forall (concl th) &&
         can (term_match [] `!x eta. &0 < x /\ abs eta <= &1 ==> &0 < ns_pv (Fn:real^2->real^1) x eta`) (concl th)))) THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `ns_heat_H h (&2 * ns_dd eta / (XR * x)) <=
                    (&1 - ns_l49h_chi xtail x) +
                    ns_l49h_chi xtail x * ns_heat_H h (&2 * ns_dd eta / (XR * x))`
      MP_TAC THENL
       [SUBGOAL_THEN `&0 <= (&1 - ns_l49h_chi xtail x) *
                            (&1 - ns_heat_H h (&2 * ns_dd eta / (XR * x)))` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ns_l49h_chi xtail x = &1` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_profE] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o check (fun th ->
    can (find_term (aconv `ns_l49_fo`)) (concl th) &&
    can (find_term (aconv `ns_profE`)) (concl th) && is_forall (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_profE] THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LID; REAL_ADD_LID] THEN
  ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN REAL_ARITH_TAC);;

let NS_T46L49H_NORM_XR = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1) (Hx:real->real) XR
    (c:real^1->real^3) r.
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un /\
     (!Z. &0 <= Z ==> Hx Z = ns_heat_H h Z) /\
     ns_l49h_ectx Hx Fn Un xtail xc xv XR c r /\ &1 < r /\
     (!eta. abs eta <= &1 ==> ns_l49h_meq Hx Fn xtail xc XR c eta) /\
     (!x eta. xc < x /\ x <= exp(&1 / &2) * xtail /\ abs eta <= &1
              ==> &0 < ns_pv (ns_l49h_F Hx Fn xtail xc XR c) x eta)
     ==> ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < r}
                       (ns_l49h_F Hx Fn xtail xc XR c) Un /\
         (!x e. &0 <= x /\ abs e < r ==> ns_l49h_int5 (ns_l49h_F Hx Fn xtail xc XR c) Un x e) /\
         (!x eta. &0 < x /\ abs eta <= &1 ==> &0 < ns_pv (ns_l49h_F Hx Fn xtail xc XR c) x eta) /\
         (!eta. abs eta <= &1
                ==> (\t. ns_pv (ns_l49h_F Hx Fn xtail xc XR c) t eta pow 2)
                      real_integrable_on {t | &0 <= t} /\
                    Pi0 eta = --(real_integral {t | &0 <= t}
                                  (\t. ns_pv (ns_l49h_F Hx Fn xtail xc XR c) t eta pow 2))) /\
         (!x eta. &0 < x /\ x <= &1 /\ abs eta <= &1
                  ==> ns_pv Un x eta = &4 * eta /\
                      ns_profE (ns_l49h_F Hx Fn xtail xc XR c) x eta =
                      Pstar * inv(&1 + eta pow 2) * x rpow (&1 / &10)) /\
         (!j x eta. 1 <= j /\ j <= 4 /\ al j < x /\ x < be j /\ abs eta <= &1
                    ==> ns_pv Un x eta = &0 /\
                        ns_profE (ns_l49h_F Hx Fn xtail xc XR c) x eta =
                        c1 * inv(&1 + eta pow 2) * x rpow (--(&1 / &2 + lam))) /\
         (!x eta. xv <= x /\ abs eta <= &1
                  ==> ns_pv Un x eta = &0 /\ ns_momM Un x eta = &0 /\
                      ns_momJ (ns_l49h_F Hx Fn xtail xc XR c) Un x eta = &0) /\
         (!eta. abs eta <= &1
                ==> ((\x. ns_momS (ns_l49h_F Hx Fn xtail xc XR c) Un x eta) ---> &0)
                      at_posinfinity /\
                    (\x. ns_profH (ns_l49h_F Hx Fn xtail xc XR c) x eta -
                         sqrt(&2 * x) * cex * x rpow (--(&1 / &2 + h)))
                      real_integrable_on {x | &0 <= x} /\
                    real_integral {x | &0 <= x}
                      (\x. ns_profH (ns_l49h_F Hx Fn xtail xc XR c) x eta -
                           sqrt(&2 * x) * cex * x rpow (--(&1 / &2 + h))) = &0) /\
         (!x eta. exp(&1 / &2) * xtail <= x /\ abs eta <= &1
                  ==> ns_profE (ns_l49h_F Hx Fn xtail xc XR c) x eta =
                      cex * x rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / (XR * x)) *
                      ns_l49_fo rho (log(x / xtail))) /\
         (!x eta. xtail <= x /\ abs eta <= &1 ==> ns_pv Un x eta = &0 /\ ns_momM Un x eta = &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_T46L49H_REF_BASICS th) THEN
               ASSUME_TAC th THEN MP_TAC th) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ns_l49_ref] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46L49H_F_MSMOOTH) THEN
  MP_TAC(ASSUME `ns_l49h_ectx Hx Fn Un xtail xc xv XR c r`) THEN
  REWRITE_TAC[ns_l49h_ectx] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x eta. x < &2 * xc
                        ==> ns_pv (ns_l49h_F Hx Fn xtail xc XR c) x eta = ns_pv Fn x eta /\
                            ns_profE (ns_l49h_F Hx Fn xtail xc XR c) x eta = ns_profE Fn x eta`
  (LABEL_TAC "loc") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_pv (ns_l49h_F Hx Fn xtail xc XR c) x eta = ns_pv Fn x eta`
      (fun th -> REWRITE_TAC[ns_profE; th]) THEN
    REWRITE_TAC[ns_pv] THEN AP_TERM_TAC THEN MATCH_MP_TAC NS_T46L49H_F_LOCAL THEN
    ASM_REWRITE_TAC[VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= 4 ==> be j < xv` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `j = 1 \/ j = 2 \/ j = 3 \/ j = 4` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN
                             MP_TAC(SPEC `3` th) THEN MP_TAC(SPEC `4` th)) o check (fun th ->
      aconv (concl th) `!j. 1 <= j /\ j <= 4 ==> (al:num->real) j < (be:num->real) j`)) THEN
    FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN
                             MP_TAC(SPEC `3` th)) o check (fun th ->
      aconv (concl th) `!j. 1 <= j /\ j <= 3 ==> (be:num->real) j < (al:num->real) (j + 1)`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:real`; `s:real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Hx:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `xtail:real`;
                   `xc:real`; `xv:real`; `XR:real`; `c:real^1->real^3`; `r:real`; `x:real`;
                   `s:real`] NS_T46L49H_F_MOMS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `x < &2 * xc` THENL
     [USE_THEN "loc" (fun th -> REWRITE_TAC[CONJUNCT1(MP (SPECL [`x:real`; `eta:real`] th)
                                  (ASSUME `x < &2 * xc`))]) THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
        `!x eta. &0 < x /\ abs eta <= &1 ==> &0 < ns_pv (Fn:real^2->real^1) x eta`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `x <= exp(&1 / &2) * xtail` THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `exp(&1 / &2) * xtail`)) (concl th) &&
        can (find_term (aconv `ns_l49h_F Hx Fn xtail xc XR c`)) (concl th) &&
        is_forall (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Pi0:real->real`;
                   `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
                   `c1:real`; `cex:real`; `rho:real`; `xc:real`; `Fn:real^2->real^1`;
                   `Un:real^2->real^1`; `Hx:real->real`; `XR:real`; `c:real^1->real^3`;
                   `x:real`; `eta:real`] NS_T46L49H_EXT_PROFILE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC NS_T46L49H_EXP_ORDER THEN STRIP_TAC THEN
    SUBGOAL_THEN `exp(&1 / &5) * xtail <= exp(&1 / &2) * xtail` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(REWRITE_RULE[ns_l49h_meq]
      (MP (SPEC `s:real` (check (fun th -> can (find_term (aconv `ns_l49h_meq`)) (concl th) &&
                                  is_forall (concl th)) th)) (ASSUME `abs s <= &1`)))) THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(MP (SPEC `s:real` (check (fun th ->
        can (find_term (aconv `Pi0:real->real`)) (concl th) &&
        can (find_term (aconv `real_integrable_on`)) (concl th) && is_forall (concl th)) th))
      (ASSUME `abs s <= &1`))) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(\t. ns_pv (ns_l49h_F Hx Fn xtail xc XR c) t s pow 2) =
      (\t. (\t. ns_pv (ns_l49h_F Hx Fn xtail xc XR c) t s pow 2 - ns_pv Fn t s pow 2) t +
           (\t. ns_pv Fn t s pow 2) t)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`\t. ns_pv (ns_l49h_F Hx Fn xtail xc XR c) t s pow 2 - ns_pv Fn t s pow 2`;
                   `\t. ns_pv (Fn:real^2->real^1) t s pow 2`; `{t:real | &0 <= t}`]
           REAL_INTEGRABLE_ADD) THEN
    MP_TAC(ISPECL [`\t. ns_pv (ns_l49h_F Hx Fn xtail xc XR c) t s pow 2 - ns_pv Fn t s pow 2`;
                   `\t. ns_pv (Fn:real^2->real^1) t s pow 2`; `{t:real | &0 <= t}`]
           REAL_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `Pi0 s = --(real_integral {t | &0 <= t} (\t. ns_pv (Fn:real^2->real^1) t s pow 2))` THEN
    UNDISCH_TAC `real_integral {x | &0 <= x}
       (\x. ns_pv (ns_l49h_F Hx Fn xtail xc XR c) x s pow 2 - ns_pv Fn x s pow 2) = &0` THEN
    NS_T46L49H_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `x < &2 * xc` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "loc" (fun th -> REWRITE_TAC[CONJUNCT2(MP (SPECL [`x:real`; `eta:real`] th)
                                 (ASSUME `x < &2 * xc`))]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (aconv `x rpow (&1 / &10)`)) (concl th) && is_forall (concl th))) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `x < &2 * xc` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        can (find_term (aconv `be (j:num) < xv`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "loc" (fun th -> REWRITE_TAC[CONJUNCT2(MP (SPECL [`x:real`; `eta:real`] th)
                                 (ASSUME `x < &2 * xc`))]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o SPEC `j:num` o check (fun th ->
      can (find_term (aconv `lam:real`)) (concl th) &&
      can (find_term (aconv `c1:real`)) (concl th) && is_forall (concl th))) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Hx:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `xtail:real`;
                   `xc:real`; `xv:real`; `XR:real`; `c:real^1->real^3`; `r:real`; `x:real`;
                   `eta:real`] NS_T46L49H_F_MOMS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> let th' = check (fun th -> aconv (concl th)
      `!x eta. xv <= x /\ abs eta <= &1
               ==> ns_momM (Un:real^2->real^1) x eta = &0 /\ ns_momJ (Fn:real^2->real^1) Un x eta = &0`) th in
      STRIP_ASSUME_TAC(MP (SPECL [`x:real`; `eta:real`] th')
                          (CONJ (ASSUME `xv <= x`) (ASSUME `abs eta <= &1`)))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
      `!x e. xv <= x ==> ns_pv (Un:real^2->real^1) x e = &0`)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(REWRITE_RULE[ns_l49h_meq]
      (MP (SPEC `s:real` (check (fun th -> can (find_term (aconv `ns_l49h_meq`)) (concl th) &&
                                  is_forall (concl th)) th)) (ASSUME `abs s <= &1`)))) THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(MP (SPEC `s:real` (check (fun th ->
        can (find_term (aconv `at_posinfinity`)) (concl th) && is_forall (concl th)) th))
      (ASSUME `abs s <= &1`))) THEN
    STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
      EXISTS_TAC `\x. ns_momS Fn Un x s -
                      real_integral (real_interval[&0,x])
                        (\t. t * (ns_pv (ns_l49h_F Hx Fn xtail xc XR c) t s pow 2 -
                                  ns_pv Fn t s pow 2))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&0` THEN
        X_GEN_TAC `x:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`Hx:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `xtail:real`;
                       `xc:real`; `xv:real`; `XR:real`; `c:real^1->real^3`; `r:real`; `x:real`;
                       `s:real`] NS_T46L49H_F_MOMS) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
        ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
        X_GEN_TAC `t:real` THEN DISCH_TAC THEN
        REWRITE_TAC[NS_T46L49H_F_PV; ns_pv; ns_l49h_gS; LIFT_DROP; VECTOR_2] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `((\x. ns_momS Fn Un x s -
              real_integral (real_interval[&0,x])
                (\t. t * (ns_pv (ns_l49h_F Hx Fn xtail xc XR c) t s pow 2 -
                          ns_pv Fn t s pow 2))) ---> &0 - &0) at_posinfinity`
      MP_TAC THENL
       [MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MP_TAC(ISPECL [`\x. x * (ns_pv (ns_l49h_F Hx Fn xtail xc XR c) x s pow 2 -
                                    ns_pv Fn x s pow 2)`; `&0`]
                 NS_REAL_INTEGRAL_HALFLINE_LIM) THEN
          ASM_REWRITE_TAC[]];
        REWRITE_TAC[REAL_SUB_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x. ns_profH (ns_l49h_F Hx Fn xtail xc XR c) x s -
           sqrt(&2 * x) * cex * x rpow (--(&1 / &2 + h))) =
      (\x. (\x. ns_profH (ns_l49h_F Hx Fn xtail xc XR c) x s - ns_profH Fn x s) x +
           (\x. ns_profH Fn x s - sqrt(&2 * x) * cex * x rpow (--(&1 / &2 + h))) x)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`\x. ns_profH (ns_l49h_F Hx Fn xtail xc XR c) x s - ns_profH Fn x s`;
                   `\x. ns_profH Fn x s - sqrt(&2 * x) * cex * x rpow (--(&1 / &2 + h))`;
                   `{x:real | &0 <= x}`] REAL_INTEGRABLE_ADD) THEN
    MP_TAC(ISPECL [`\x. ns_profH (ns_l49h_F Hx Fn xtail xc XR c) x s - ns_profH Fn x s`;
                   `\x. ns_profH Fn x s - sqrt(&2 * x) * cex * x rpow (--(&1 / &2 + h))`;
                   `{x:real | &0 <= x}`] REAL_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Pi0:real->real`;
                   `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
                   `c1:real`; `cex:real`; `rho:real`; `xc:real`; `Fn:real^2->real^1`;
                   `Un:real^2->real^1`; `Hx:real->real`; `XR:real`; `c:real^1->real^3`;
                   `x:real`; `eta:real`] NS_T46L49H_EXT_PROFILE) THEN
    ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC NS_T46L49H_EXP_ORDER THEN STRIP_TAC THEN
    SUBGOAL_THEN `exp(&1 / &5) * xtail <= exp(&1 / &2) * xtail` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `xv <= x` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `xtail:real` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC NS_T46L49H_EXP_ORDER THEN STRIP_TAC THEN
      SUBGOAL_THEN `exp(--(&4)) * xtail <= &1 * xtail` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
        `!x e. xv <= x ==> ns_pv (Un:real^2->real^1) x e = &0`)) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th -> let th' = check (fun th -> aconv (concl th)
        `!x eta. xv <= x /\ abs eta <= &1
                 ==> ns_momM (Un:real^2->real^1) x eta = &0 /\ ns_momJ (Fn:real^2->real^1) Un x eta = &0`) th in
        ACCEPT_TAC(CONJUNCT1(MP (SPECL [`x:real`; `eta:real`] th')
                                (CONJ (ASSUME `xv <= x`) (ASSUME `abs eta <= &1`)))))]]);;


(* Fragment f23: the outer clauses for one XR (A7_XR) and the theorem NS_T46L49_A7.    *)
(* The family: Fo XR = rsF XR (edited profile with the coefficient map of COEF at XR), *)
(* Uo XR = rs XR Un, cpatch XR = c1 XR^(1/2+lam), cinf XR = cex XR^(1/2+h).           *)

let NS_T46L49H_A7_XR = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1) (Hx:real->real) K XR
    (c:real^1->real^3) c0r Bdr R2 c0 Bd mu P0.
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un /\
     smooth_map_on (:real^1) (lift o Hx o drop) /\ (!Z. &0 <= Z ==> Hx Z = ns_heat_H h Z) /\
     &0 <= K /\
     (?O. open O /\ (!e. abs e <= &1 ==> lift e IN O) /\ smooth_map_on O c) /\
     (!e i. abs e <= &1 /\ 1 <= i /\ i <= 3
            ==> abs((c(lift e))$i) <= K / XR /\
                abs((partial_derivative 1 c (lift e))$i) <= K / XR) /\
     (!eta. abs eta <= &1 ==> ns_l49h_meq Hx Fn xtail xc XR c eta) /\
     &0 < c0r /\
     (!(Hx:real->real) XR (c:real^1->real^3) x eta.
        exp(--(&5)) <= x /\ x <= xc /\ abs eta <= &1
        ==> ns_l49h_ncone h Pi0 xgood (ns_l49h_F Hx Fn xtail xc XR c) Un c0r Bdr x eta) /\
     (!XR (c:real^1->real^3) r x eta.
        R2 <= XR /\ ns_l49h_ectx Hx Fn Un xtail xc xv XR c r /\ &1 < r /\
        (!e i. abs e <= &1 /\ 1 <= i /\ i <= 3
               ==> abs((c(lift e))$i) <= K / XR /\
                   abs((partial_derivative 1 c (lift e))$i) <= K / XR) /\
        xc < x /\ x <= exp(&1 / &2) * xtail /\ abs eta <= &1
        ==> ns_l49h_ncone h Pi0 xgood (ns_l49h_F Hx Fn xtail xc XR c) Un
                          (rho / &2) (&3) x eta /\
            &0 < ns_pv (ns_l49h_F Hx Fn xtail xc XR c) x eta) /\
     c0 = min c0r (rho / &2) /\ Bd = max Bdr (&3) /\
     &0 < mu /\ mu <= c0 /\
     (!a b w p. c0 <= a /\ a <= Bd /\ abs b <= Bd /\ abs w <= Bd /\
                c0 <= a - b * w /\
                c0 <= &2 - (&2 * b * w + b pow 2 / a + (a - &2) * w pow 2) /\
                P0 <= p
                ==> mu <= a /\ mu <= (p + (--b / a) * (w * p)) - &2 /\
                    mu <= ns_cone_U (p + (--b / a) * (w * p)) (w * p - (--b / a) * p) -
                          (a + b pow 2 / a)) /\
     P0 <= XR * c0 /\ R2 <= XR /\ &100 <= XR * xtail /\ &0 < XR
     ==> (&0 < (c1 * XR rpow (&1 / &2 + lam)) /\ &0 < (cex * XR rpow (&1 / &2 + h)) /\
         (?V. open V /\ {w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET V /\
              V SUBSET {w:real^2 | &0 < w$1} /\
              smooth_map_on V (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) /\ smooth_map_on V (ns_l49h_rs XR Un) /\
              smooth_map_on V (ns_bp_mmap (ns_momM (ns_l49h_rs XR Un))) /\
              smooth_map_on V (ns_bp_mmap (ns_momI (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)))) /\
              smooth_map_on V (ns_bp_mmap (ns_momJ (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) (ns_l49h_rs XR Un))) /\
              smooth_map_on V (ns_bp_mmap (ns_momS (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) (ns_l49h_rs XR Un))) /\
              smooth_map_on V (ns_bp_mmap (ns_momCp (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c))))) /\
         (!X eta. &0 < X /\ abs eta <= &1 ==> &0 < ns_pv (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) X eta) /\
         (!X eta. &0 <= X /\ abs eta <= &1
                  ==> (\x. ns_pv (ns_l49h_rs XR Un) x eta) real_integrable_on real_interval[&0,X] /\
                      (\x. ns_profH (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) x eta) real_integrable_on real_interval[&0,X] /\
                      (\x. ns_pv (ns_l49h_rs XR Un) x eta * ns_profH (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) x eta)
                        real_integrable_on real_interval[&0,X] /\
                      (\x. ns_pv (ns_l49h_rs XR Un) x eta pow 2 - ns_profE (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) x eta pow 2 / &2)
                        real_integrable_on real_interval[&0,X] /\
                      (\x. ns_pv (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) x eta pow 2) real_integrable_on real_interval[&0,X]) /\
         (!eta. abs eta <= &1
                ==> (\x. ns_pv (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) x eta pow 2) real_integrable_on {x | &0 <= x} /\
                    Pi0 eta = --(real_integral {x | &0 <= x} (\x. ns_pv (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) x eta pow 2))) /\
         (!X eta. &0 < X /\ X <= XR /\ abs eta <= &1
                  ==> ns_pv (ns_l49h_rs XR Un) X eta = &4 * eta /\
                      ns_profE (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) X eta =
                      Pstar * inv(&1 + eta pow 2) * (X / XR) rpow (&1 / &10)) /\
         (!j X eta. 1 <= j /\ j <= 4 /\ XR * al j < X /\ X < XR * be j /\ abs eta <= &1
                    ==> ns_pv (ns_l49h_rs XR Un) X eta = &0 /\
                        (~(j = 2)
                         ==> ns_profE (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) X eta =
                             (c1 * XR rpow (&1 / &2 + lam)) * inv(&1 + eta pow 2) * X rpow (--(&1 / &2 + lam)))) /\
         (!X eta. XR * xv <= X /\ abs eta <= &1
                  ==> ns_pv (ns_l49h_rs XR Un) X eta = &0 /\ ns_momM (ns_l49h_rs XR Un) X eta = &0 /\
                      ns_momJ (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) (ns_l49h_rs XR Un) X eta = &0) /\
         (!eta. abs eta <= &1
                ==> ((\X. ns_momM (ns_l49h_rs XR Un) X eta) ---> &0) at_posinfinity /\
                    ((\X. ns_momJ (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) (ns_l49h_rs XR Un) X eta) ---> &0) at_posinfinity /\
                    ((\X. ns_momS (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) (ns_l49h_rs XR Un) X eta) ---> &0) at_posinfinity /\
                    (\X. ns_profH (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) X eta -
                         sqrt(&2 * X) * (cex * XR rpow (&1 / &2 + h)) * X rpow (--(&1 / &2 + h)))
                      real_integrable_on {X | &0 <= X} /\
                    real_integral {X | &0 <= X}
                      (\X. ns_profH (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) X eta -
                           sqrt(&2 * X) * (cex * XR rpow (&1 / &2 + h)) * X rpow (--(&1 / &2 + h))) = &0) /\
         (?mu. &0 < mu /\
            (!X eta. exp(--(&5)) * XR <= X /\ X <= exp(&1 / &2) * XR * xtail /\ abs eta <= &1
                     ==> let a = ns_profa (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) X eta
                         and bs = ns_profbs (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) (ns_l49h_rs XR Un) X eta
                         and p1 = ns_bp_ps1m h (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) (ns_l49h_rs XR Un) X eta
                         and p2 = ns_bp_ps2m h (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) (ns_l49h_rs XR Un) (ns_bp_press Pi0 (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c))) X eta in
                         mu <= a /\ mu <= (p1 + (--bs / a) * p2) - &2 /\
                         mu <= ns_cone_U (p1 + (--bs / a) * p2) (p2 - (--bs / a) * p1) -
                               (a + bs pow 2 / a)) /\
            (!X eta. XR * xgood <= X /\ X <= exp(&1 / &2) * XR * xtail /\ abs eta <= &1
                     ==> mu <= (ns_profa (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) X eta +
                                ns_profbs (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) (ns_l49h_rs XR Un) X eta pow 2 / ns_profa (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) X eta) - &2)) /\
         (!X eta. exp(&3) * XR * xtail <= X /\ abs eta <= &1
                  ==> ns_pv (ns_l49h_rs XR Un) X eta = &0 /\ ns_bp_V0m h (ns_l49h_rs XR Un) X eta = &0 /\
                      ns_profE (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) X eta =
                      (cex * XR rpow (&1 / &2 + h)) * X rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / X))) /\
         (&0 < (cex * XR rpow (&1 / &2 + h)) /\ &100 <= XR * xtail /\
            (cex * XR rpow (&1 / &2 + h)) * (XR * xtail) rpow (--(&1 / &2 + h)) <= rho * h /\
            (!X eta. XR * xtail <= X /\ abs eta <= &1 ==> ns_pv (ns_l49h_rs XR Un) X eta = &0) /\
            (!X eta. exp(&1 / &2) * XR * xtail <= X /\ abs eta <= &1
                     ==> ns_profE (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) X eta =
                         ns_l49_Eext h rho ((cex * XR rpow (&1 / &2 + h))) (XR * xtail) X eta))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46L49H_REF_BASICS) THEN
  MP_TAC(ASSUME `ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un`) THEN
  REWRITE_TAC[ns_l49_ref] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `OP:real^1->bool` STRIP_ASSUME_TAC o check (fun th ->
    is_exists (concl th) && can (find_term (aconv `lift o (Pi0:real->real) o drop`)) (concl th))) THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Pi0:real->real`;
                 `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
                 `c1:real`; `cex:real`; `rho:real`; `xc:real`; `Fn:real^2->real^1`;
                 `Un:real^2->real^1`; `Hx:real->real`; `XR:real`; `c:real^1->real^3`;
                 `O:real^1->bool`] NS_T46L49H_ECTX_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x eta. xc < x /\ x <= exp(&1 / &2) * xtail /\ abs eta <= &1
            ==> ns_l49h_ncone h Pi0 xgood (ns_l49h_F Hx Fn xtail xc XR c) Un
                              (rho / &2) (&3) x eta /\
                &0 < ns_pv (ns_l49h_F Hx Fn xtail xc XR c) x eta`
  (LABEL_TAC "edit") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (aconv `R2:real`)) (concl th) && is_forall (concl th))) THEN
    EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Pi0:real->real`;
                 `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
                 `c1:real`; `cex:real`; `rho:real`; `xc:real`; `Fn:real^2->real^1`;
                 `Un:real^2->real^1`; `Hx:real->real`; `XR:real`; `c:real^1->real^3`;
                 `r:real`] NS_T46L49H_NORM_XR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "edit" (fun th -> ACCEPT_TAC(CONJUNCT2(MP (SPECL [`x:real`; `eta:real`] th)
      (CONJ (ASSUME `xc < x`) (CONJ (ASSUME `x <= exp(&1 / &2) * xtail`)
                                    (ASSUME `abs eta <= &1`))))));
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < c0 /\ c0 <= c0r /\ c0 <= rho / &2 /\ Bdr <= Bd /\ &3 <= Bd`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_MAX; REAL_LE_REFL] THEN
    UNDISCH_TAC `&0 < c0r` THEN UNDISCH_TAC `&0 < rho` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x eta. exp(--(&5)) <= x /\ x <= exp(&1 / &2) * xtail /\ abs eta <= &1
            ==> ns_l49h_ncone h Pi0 xgood (ns_l49h_F Hx Fn xtail xc XR c) Un c0 Bd x eta`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `x <= xc` THENL
     [MATCH_MP_TAC NS_T46L49H_NCONE_MONO THEN
      MAP_EVERY EXISTS_TAC [`c0r:real`; `Bdr:real`] THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (aconv `c0r:real`)) (concl th) && is_forall (concl th))) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46L49H_NCONE_MONO THEN
      MAP_EVERY EXISTS_TAC [`rho / &2`; `&3`] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "edit" (fun th -> ACCEPT_TAC(CONJUNCT1(MP (SPECL [`x:real`; `eta:real`] th)
        (CONJ (REAL_ARITH `~(x <= xc) ==> xc < x` |> C MP (ASSUME `~(x <= xc)`))
              (CONJ (ASSUME `x <= exp(&1 / &2) * xtail`) (ASSUME `abs eta <= &1`))))))];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= 4 ==> &0 <= al j` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `j = 1 \/ j = 2 \/ j = 3 \/ j = 4` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    FIRST_ASSUM((fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN
                           MP_TAC(SPEC `3` th) THEN MP_TAC(SPEC `4` th)) o check (fun th ->
      aconv (concl th) `!j. 1 <= j /\ j <= 4 ==> (al:num->real) j < (be:num->real) j`)) THEN
    FIRST_ASSUM((fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN
                           MP_TAC(SPEC `3` th)) o check (fun th ->
      aconv (concl th) `!j. 1 <= j /\ j <= 3 ==> (be:num->real) j < (al:num->real) (j + 1)`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `&1 < xgood` THEN UNDISCH_TAC `xgood < (al:num->real) 1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`XR:real`; `ns_l49h_F Hx Fn xtail xc XR c`; `Un:real^2->real^1`; `r:real`;
                 `h:real`; `cex:real`; `rho:real`; `xtail:real`] NS_T46L49H_RS_EXT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < rho` THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`XR:real`; `ns_l49h_F Hx Fn xtail xc XR c`; `Un:real^2->real^1`; `r:real`]
         NS_T46L49H_RS_MSMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LT THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LT THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < r}` THEN
    UNDISCH_TAC `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < r}
                   (ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR c)) (ns_l49h_rs XR Un)` THEN
    REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[NS_T46L49H_OPEN_STRIP; SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THEN GEN_TAC THEN UNDISCH_TAC `&1 < r` THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_T46L49H_RS_C4 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46L49H_RS_C5 THEN EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46L49H_RS_PI0 THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> ACCEPT_TAC(MP (SPEC `s:real` (check (fun th ->
      can (find_term (aconv `Pi0:real->real`)) (concl th) &&
      can (find_term (aconv `ns_l49h_F Hx Fn xtail xc XR c`)) (concl th) &&
      is_forall (concl th)) th)) (ASSUME `abs s <= &1`)));
    MATCH_MP_TAC NS_T46L49H_RS_C7 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46L49H_RS_C8 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46L49H_RS_C9 THEN EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&1 < xgood` THEN UNDISCH_TAC `xgood < xv` THEN REAL_ARITH_TAC;
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC(MP (SPEC `s:real` (check (fun th ->
      can (find_term (aconv `at_posinfinity`)) (concl th) &&
      can (find_term (aconv `ns_l49h_F Hx Fn xtail xc XR c`)) (concl th) &&
      is_forall (concl th)) th)) (ASSUME `abs s <= &1`))) THEN
    MP_TAC(ISPECL [`XR:real`; `ns_l49h_F Hx Fn xtail xc XR c`; `Un:real^2->real^1`; `r:real`;
                   `xv:real`; `s:real`] NS_T46L49H_RS_LIMS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `&1 < xgood` THEN UNDISCH_TAC `xgood < xv` THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> let th' = check (fun th ->
          can (find_term (aconv `ns_momJ (ns_l49h_F Hx Fn xtail xc XR c) Un`)) (concl th) &&
          can (find_term (aconv `xv <= x`)) (snd(strip_forall(concl th))) &&
          is_forall (concl th)) th in
        MP_TAC(MP (SPECL [`x:real`; `s:real`] th')
                  (CONJ (ASSUME `xv <= x`) (ASSUME `abs s <= &1`)))) THEN
      SIMP_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`XR:real`; `ns_l49h_F Hx Fn xtail xc XR c`; `cex:real`; `h:real`;
                   `s:real`] NS_T46L49H_RS_ANG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `mu:real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L49H_RS_CONE THEN
    MAP_EVERY EXISTS_TAC [`r:real`; `c0:real`; `Bd:real`; `P0:real`; `OP:real^1->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `exp(--(&5)) <= exp(--(&4))` MP_TAC THENL
     [REWRITE_TAC[REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC NS_T46L49H_EXP_ORDER THEN UNDISCH_TAC `&1 < xgood` THEN REAL_ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LT THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `(cex * XR rpow (&1 / &2 + h)) * (XR * xtail) rpow (--(&1 / &2 + h)) =
                  cex * xtail rpow (--(&1 / &2 + h))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RPOW_MUL; REAL_LT_IMP_LE; RPOW_NEG] THEN
      SUBGOAL_THEN `&0 < XR rpow (&1 / &2 + h)` MP_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `cex * xc rpow (--(&1 / &2 + h))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [UNDISCH_TAC `&0 < cex` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L49H_RPOW_ANTI THEN
    MP_TAC NS_T46L49H_EXP_ORDER THEN STRIP_TAC THEN
    SUBGOAL_THEN `exp(--(&4)) * xtail <= &1 * xtail` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN UNDISCH_TAC `&0 < xtail` THEN
      UNDISCH_TAC `&7 * exp(--(&4)) < &1` THEN UNDISCH_TAC `&0 < exp(--(&4))` THEN
      REAL_ARITH_TAC;
      UNDISCH_TAC `xc <= exp(--(&4)) * xtail` THEN UNDISCH_TAC `&1 < xc` THEN
      UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let NS_T46L49_A7 = prove
 (`!h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1).
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un
     ==> ?Rstar (cpatch:real->real) (cinf:real->real)
          (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
           ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo /\
           ns_l49_ext h Rstar xtail rho cinf Fo Uo`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46L49H_REF_BASICS) THEN
  MP_TAC(SPEC `h:real` NS_T46L49_HEAT_EXT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Hx:real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Pi0:real->real`;
                 `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
                 `c1:real`; `cex:real`; `rho:real`; `xc:real`; `Fn:real^2->real^1`;
                 `Un:real^2->real^1`; `Hx:real->real`] NS_T46L49H_COEF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:real` (X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM] o check (fun th ->
    can (find_term (aconv `ns_l49h_meq`)) (concl th) && is_forall (concl th))) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:real->real^1->real^3` (LABEL_TAC "cc")) THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Pi0:real->real`;
                 `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
                 `c1:real`; `cex:real`; `rho:real`; `xc:real`; `Fn:real^2->real^1`;
                 `Un:real^2->real^1`] NS_T46L49H_CONE_REF) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0r:real` (X_CHOOSE_THEN `Bdr:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Pi0:real->real`;
                 `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
                 `c1:real`; `cex:real`; `rho:real`; `xc:real`; `Fn:real^2->real^1`;
                 `Un:real^2->real^1`; `Hx:real->real`; `K:real`] NS_T46L49H_CONE_EDIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R2:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `c0 = min c0r (rho / &2)` THEN ABBREV_TAC `Bd = max Bdr (&3)` THEN
  SUBGOAL_THEN `&0 < c0` ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c0:real`; `Bd:real`] NS_T46L49H_CONE_MARGIN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:real` (X_CHOOSE_THEN `P0:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0 <= P0 / c0 /\ &0 <= &100 / xtail` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Rstar = &1 + R0 + R2 + P0 / c0 + &100 / xtail` THEN
  SUBGOAL_THEN `&0 < Rstar` ASSUME_TAC THENL
   [EXPAND_TAC "Rstar" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!XR. Rstar <= XR
         ==> R0 <= XR /\ R2 <= XR /\ &0 < XR /\ P0 <= XR * c0 /\ &100 <= XR * xtail`
  (LABEL_TAC "rs") THENL
   [X_GEN_TAC `XR:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `R0 <= XR /\ R2 <= XR /\ &0 < XR /\ P0 / c0 <= XR /\ &100 / xtail <= XR`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `Rstar <= XR` THEN EXPAND_TAC "Rstar" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `P0 / c0 <= XR` THEN SIMP_TAC[REAL_LE_LDIV_EQ; ASSUME `&0 < c0`] THEN
      REAL_ARITH_TAC;
      UNDISCH_TAC `&100 / xtail <= XR` THEN SIMP_TAC[REAL_LE_LDIV_EQ; ASSUME `&0 < xtail`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`Rstar:real`; `\XR. c1 * XR rpow (&1 / &2 + lam)`; `\XR. cex * XR rpow (&1 / &2 + h)`;
    `\XR. ns_l49h_rsF XR (ns_l49h_F Hx Fn xtail xc XR ((cc:real->real^1->real^3) XR))`;
    `\XR:real. ns_l49h_rs XR (Un:real^2->real^1)`] THEN
  REWRITE_TAC[ns_bp_outer; ns_l49_ext] THEN BETA_TAC THEN
  MP_TAC(ASSUME `ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un`) THEN
  REWRITE_TAC[ns_l49_ref] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `xv < xtail` ASSUME_TAC THENL
   [MP_TAC NS_T46L49H_EXP_ORDER THEN STRIP_TAC THEN
    SUBGOAL_THEN `exp(--(&4)) * xtail < &1 * xtail` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `XR:real` THEN DISCH_TAC THEN
  USE_THEN "rs" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `XR:real` th) (ASSUME `Rstar <= XR`))) THEN
  USE_THEN "cc" (fun th -> ASSUME_TAC(MP (SPEC `XR:real` th) (ASSUME `R0 <= XR`))) THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Pi0:real->real`;
                 `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
                 `c1:real`; `cex:real`; `rho:real`; `xc:real`; `Fn:real^2->real^1`;
                 `Un:real^2->real^1`; `Hx:real->real`; `K:real`; `XR:real`;
                 `(cc:real->real^1->real^3) XR`; `c0r:real`; `Bdr:real`; `R2:real`;
                 `c0:real`; `Bd:real`; `mu:real`; `P0:real`] NS_T46L49H_A7_XR) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[];
     DISCH_THEN(fun th -> FIRST [ACCEPT_TAC(CONJUNCT1 th); ACCEPT_TAC(CONJUNCT2 th)])]));;


