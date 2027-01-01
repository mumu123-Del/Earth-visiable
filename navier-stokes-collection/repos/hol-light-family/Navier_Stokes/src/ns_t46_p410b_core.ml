(* ========================================================================= *)
(* ns_t46_p410b_core.ml: fragments f0-f19 of the unit ns_t46_p410b (the      *)
(* Appendix B construction and the first-collar cone); the rest of the unit  *)
(* (ns_t46_p410b_core2.ml, ns_t46_p410b.ml) builds on this file.             *)
(*                                                                           *)
(* Unit ns_t46_p410b: Props B.3-B.6 and the bounds (B.32) of Appendix B,     *)
(* NS_T46P410_B3B6, and the generic stress-free conversion lemma             *)
(* NS_T46P410B_SFREE_T0 ((B.15) implies T0 = 0 in moment form). Built on     *)
(* ns_t46_p410_base.ml (the definitions p410 and the generic tools           *)
(* NS_T46P410).                                                              *)
(* ========================================================================= *)

needs "src/ns_t46_p410_base.ml";;
needs "src/ns_t46_flatprim.ml";;
needs "src/ns_p55_l51.ml";;
needs "src/ns_t46_p410d.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f1: the moment-form bridge on the CLOSED eta-range (regular     *)
(* integrated sources = moment form (4.16)) and the stress-free conversion  *)
(* lemma NS_T46P410B_SFREE_T0.                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Verbatim from ns_t46_asm.ml (fragment f2), NS_BP_PD_MUL to                *)
(* NS_BP_MOM_SMOOTH_DETA, renamed NS_T46P410B_: partial derivatives of       *)
(* products, the eta-partials of the moment integrands, and the              *)
(* eta-derivatives of the moments as integrals of eta-partials.              *)
(* ------------------------------------------------------------------------- *)

(* Partial derivatives of products of real-valued profile maps.            *)
let NS_T46P410B_PD_MUL = prove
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

let NS_T46P410B_PD_COORD = prove
 (`!i k w. 1 <= k /\ k <= 2
           ==> drop(partial_derivative i (\y:real^2. lift(y$k)) w) = (basis i:real^2)$k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `linear (\y:real^2. lift(y$k))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LIFT_DROP]);;

let NS_T46P410B_PD_CMUL = prove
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

let NS_T46P410B_PD_SUB = prove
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
let NS_T46P410B_PETA_INTEGRANDS = prove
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
   [SIMP_TAC[NS_T46P410B_PD_COORD; ARITH; BASIS_COMPONENT; DIMINDEX_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y:real^2. lift(&2 * y$1))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `&2`; `\y:real^2. lift(y$1)`] SMOOTH_MAP_ON_LIFT_CMUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `drop(partial_derivative 2 (\y:real^2. lift(&2 * y$1)) w) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`; `&2`; `2`; `w:real^2`]
                  NS_T46P410B_PD_CMUL) THEN ASM_REWRITE_TAC[LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(&2 * y$1)`; `Fp:real^2->real^1`]
                  SMOOTH_MAP_ON_LIFT_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_peta (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))) x eta =
                &2 * x * ns_peta Fp x eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(&2 * y$1)`; `Fp:real^2->real^1`;
                   `2`; `w:real^2`] NS_T46P410B_PD_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`;
                   `\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                   `2`; `w:real^2`] NS_T46P410B_PD_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `ns_peta (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))) x eta =
                 &2 * x * ns_peta Fp x eta` THEN
    REWRITE_TAC[ns_peta; ns_pv; ns_profH] THEN ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN
    DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(drop((U:real^2->real^1) y) pow 2)`;
                   `\y. lift((y:real^2)$1 * drop((Fp:real^2->real^1) y) pow 2)`;
                   `2`; `w:real^2`] NS_T46P410B_PD_SUB) THEN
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
                     `2`; `w:real^2`] NS_T46P410B_PD_MUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`;
                   `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`; `2`; `w:real^2`] NS_T46P410B_PD_MUL) THEN
    ASM_SIMP_TAC[LIFT_DROP; SMOOTH_MAP_ON_LIFT_POW] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `drop(partial_derivative 2 (\y. lift(drop((Fp:real^2->real^1) y) pow 2)) w) =
                  &2 * drop(Fp w) * drop(partial_derivative 2 Fp w)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN
      MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`;
                     `2`; `w:real^2`] NS_T46P410B_PD_MUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ns_pv] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_peta; ns_pv; REAL_POW_2] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`;
                   `2`; `w:real^2`] NS_T46P410B_PD_MUL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;
let NS_T46P410B_MOM_INTEGRAND_EQ = prove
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

let NS_T46P410B_MOM_GEN = prove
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

let NS_T46P410B_SEGMENT_IN = prove
 (`!V X eta x. ns_bp_star V /\ vector[X;eta] IN V /\ &0 < X /\ &0 <= x /\ x <= X
               ==> vector[x;eta]:real^2 IN V`,
  REWRITE_TAC[ns_bp_star] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`vector[X;eta]:real^2`; `x / X`]) THEN
  ASM_SIMP_TAC[VECTOR_2; IN_REAL_INTERVAL; REAL_LE_DIV; REAL_LT_IMP_LE;
               REAL_LE_LDIV_EQ; REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_MUL_LID]);;

let NS_T46P410B_MOM_SMOOTH_DETA = prove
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
  MP_TAC(SPECL [`Fp:real^2->real^1`; `U:real^2->real^1`] NS_T46P410B_MOM_INTEGRAND_EQ) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `ns_momM (U:real^2->real^1)`]
                NS_T46P410B_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                 `ns_momI (Fp:real^2->real^1)`] NS_T46P410B_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `\y. lift(drop((U:real^2->real^1) y) * &2 * y$1 * drop((Fp:real^2->real^1) y))`;
                 `ns_momJ (Fp:real^2->real^1) (U:real^2->real^1)`] NS_T46P410B_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `\y. lift(drop((U:real^2->real^1) y) pow 2 - y$1 * drop((Fp:real^2->real^1) y) pow 2)`;
                 `ns_momS (Fp:real^2->real^1) (U:real^2->real^1)`] NS_T46P410B_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`;
                 `ns_momCp (Fp:real^2->real^1)`] NS_T46P410B_MOM_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `x:real`; `eta:real`]
                NS_T46P410B_PETA_INTEGRANDS) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410B_SEGMENT_IN THEN
     EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[];
     SIMP_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* Radial pressure balance on an open set gives Pi_eta_X = 2 F F_eta at     *)
(* every point of it (no restriction abs eta < 1, unlike NSMF_PI_MIXED).    *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_LINE_NBHD = prove
 (`!V x eta. open V /\ vector[x;eta]:real^2 IN V
             ==> ?d. &0 < d /\ !e. abs(e - eta) < d ==> vector[x;e]:real^2 IN V`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  DISCH_THEN(MP_TAC o SPEC `vector[x;eta]:real^2`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[IN_BALL; dist] THEN
  MP_TAC(ISPEC `vector[x;eta] - vector[x;e]:real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46P410B_PI_MIXED = prove
 (`!V (Fp:real^2->real^1) (Pi:real^2->real^1) x eta.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V Pi /\ vector[x;eta]:real^2 IN V /\
     (!w:real^2. w IN V ==> ns_pX Pi (w$1) (w$2) = ns_pv Fp (w$1) (w$2) pow 2)
     ==> ns_pX (partial_derivative 2 Pi) x eta =
         &2 * ns_pv Fp x eta * ns_peta Fp x eta`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_pX (partial_derivative 2 Pi) x eta =
    ns_peta (partial_derivative 1 (Pi:real^2->real^1)) x eta`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pX; ns_peta] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_SYM THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    UNDISCH_TAC `smooth_map_on V (Pi:real^2->real^1)` THEN SIMP_TAC[smooth_map_on];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `x:real`; `eta:real`] NS_T46P410B_LINE_NBHD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  EXISTS_TAC `\e. ns_pv (Fp:real^2->real^1) x e pow 2` THEN
  EXISTS_TAC `eta:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\e. ns_pv (partial_derivative 1 (Pi:real^2->real^1)) x e` THEN
    EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `e:real` THEN DISCH_TAC THEN REWRITE_TAC[NSMF_PV_PARTIAL] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `vector[x;e]:real^2` o check (fun th ->
        can (find_term ((=) `ns_pX (Pi:real^2->real^1)`)) (concl th))) THEN
      REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]];
    MP_TAC(ISPECL [`\e. ns_pv (Fp:real^2->real^1) x e`; `ns_peta (Fp:real^2->real^1) x eta`;
                   `eta:real`; `2`] HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[REAL_POW_1]]]);;

(* ------------------------------------------------------------------------- *)
(* The axial source integral in moment form on any eta-line inside V        *)
(* (proof of NSMF_SN_INTEGRAL of ns_moment_form.ml, with radial pressure    *)
(* balance on all of V instead of the open strip, so that abs eta = 1 is    *)
(* allowed).                                                                 *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_SN_INTEGRAL = prove
 (`!h X eta (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) V.
     open V /\ &0 <= X /\
     smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
     (!x. x IN real_interval[&0,X] ==> vector[x;eta] IN (V:real^2->bool)) /\
     (!w:real^2. w IN V ==> ns_pX Pi (w$1) (w$2) = ns_pv Fp (w$1) (w$2) pow 2)
     ==> real_integral (real_interval[&0,X]) (\x. ns_profSn h U Pi x eta) =
         --(X * ns_profW h U X eta * ns_pv U X eta) +
         (&1 / &2 - h) *
           (ns_momM U X eta -
            eta * real_integral (real_interval[&0,X]) (\x. ns_peta U x eta)) +
         &4 * h * eta * ns_momS Fp U X eta -
         ns_dd eta * real_integral (real_interval[&0,X])
                       (\x. &2 * ns_pv U x eta * ns_peta U x eta -
                            &2 * x * ns_pv Fp x eta * ns_peta Fp x eta) +
         X * (&4 * (&1 / &2 + h) * eta * ns_pv Pi X eta - ns_dd eta * ns_peta Pi X eta)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN real_interval[&0,X]
        ==> ns_pX (Pi:real^2->real^1) x eta = ns_pv (Fp:real^2->real^1) x eta pow 2 /\
            ns_pX (partial_derivative 2 Pi) x eta =
            &2 * ns_pv Fp x eta * ns_peta Fp x eta`
  (LABEL_TAC "pw") THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `vector[x;eta]:real^2` o check (fun th ->
        can (find_term ((=) `ns_pX (Pi:real^2->real^1)`)) (concl th))) THEN
      ASM_REWRITE_TAC[VECTOR_2];
      MATCH_MP_TAC NS_T46P410B_PI_MIXED THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. ns_pv (Fp:real^2->real^1) t eta) real_continuous_on real_interval[&0,X] /\
    (\t. ns_pv (U:real^2->real^1) t eta) real_continuous_on real_interval[&0,X] /\
    (\t. ns_peta (Fp:real^2->real^1) t eta) real_continuous_on real_interval[&0,X] /\
    (\t. ns_peta (U:real^2->real^1) t eta) real_continuous_on real_interval[&0,X]`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC NSMF_PV_CONT ORELSE MATCH_MP_TAC NSMF_PETA_CONT) THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. t * ns_profW h (U:real^2->real^1) t eta`;
    `\t. &1 - &2 * (&1 / &2 - h) * eta * ns_pv (U:real^2->real^1) t eta -
         ns_dd eta * ns_peta U t eta`;
    `\t. ns_pv (U:real^2->real^1) t eta`;
    `\t. ns_pX (U:real^2->real^1) t eta`;
    `&0`; `X:real`] NSMF_FTC_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NSMF_XW_DERIV THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real. t`; `\t:real. &1`;
    `\t. ns_pv (Pi:real^2->real^1) t eta`; `\t. ns_pX (Pi:real^2->real^1) t eta`;
    `&0`; `X:real`] NSMF_FTC_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real. t`; `\t:real. &1`;
    `\t. ns_peta (Pi:real^2->real^1) t eta`;
    `\t. ns_pX (partial_derivative 2 (Pi:real^2->real^1)) t eta`;
    `&0`; `X:real`] NSMF_FTC_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NSMF_PETA_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\x. ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) x eta`;
    `\x. (x * ns_profW h (U:real^2->real^1) x eta) * ns_pX U x eta +
         (&1 - &2 * (&1 / &2 - h) * eta * ns_pv U x eta - ns_dd eta * ns_peta U x eta) *
         ns_pv U x eta`;
    `\x. ns_pv (U:real^2->real^1) x eta`;
    `\x. ns_peta (U:real^2->real^1) x eta`;
    `\x. ns_pv (U:real^2->real^1) x eta pow 2 -
         ns_profE (Fp:real^2->real^1) x eta pow 2 / &2`;
    `\x. &2 * ns_pv (U:real^2->real^1) x eta * ns_peta U x eta -
         &2 * x * ns_pv (Fp:real^2->real^1) x eta * ns_peta Fp x eta`;
    `\x. x * ns_pX (Pi:real^2->real^1) x eta + &1 * ns_pv Pi x eta`;
    `\x. x * ns_pX (partial_derivative 2 (Pi:real^2->real^1)) x eta +
         &1 * ns_peta Pi x eta`;
    `--(&1)`; `&1 / &2 - h`; `--((&1 / &2 - h) * eta)`; `&4 * h * eta`;
    `--(ns_dd eta)`; `&4 * (&1 / &2 + h) * eta`; `--(ns_dd eta)`;
    `real_interval[&0,X]`] NSMF_INT_LIN7) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE];
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NSMF_CONT_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NSMF_CONT_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      REWRITE_TAC[ns_profE; real_div] THEN NSMF_CONT_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NSMF_CONT_TAC;
      ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE];
      ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE];
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_profSn; ns_profHc] THEN
      USE_THEN "pw" (MP_TAC o C MATCH_MP (ASSUME `x IN real_interval[&0,X]`)) THEN
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
      SUBGOAL_THEN
       `ns_profE (Fp:real^2->real^1) x eta pow 2 = &2 * x * ns_pv Fp x eta pow 2`
      SUBST1_TAC THENL
       [MATCH_MP_TAC NSMF_PROFE_SQ THEN
        UNDISCH_TAC `x IN real_interval[&0,X]` THEN
        REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE)) THEN
  REWRITE_TAC[ns_momM; ns_momS] THEN REAL_ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The bridge on the closed eta-range: for profiles smooth on an open set V *)
(* star-shaped toward the axis, with Fp nonzero on the segment and radial   *)
(* pressure balance on V, the integrated sources are X H Qs and X Ns in     *)
(* moment form (4.16) (cf. NS_BP_BRIDGE of ns_t46_asm.ml, which needs the   *)
(* open eta-range).                                                          *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_BRIDGE = prove
 (`!h V (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
     ns_bp_star V /\ &0 < X /\ vector[X;eta]:real^2 IN V /\
     (!x. &0 <= x /\ x <= X ==> ~(ns_pv Fp x eta = &0)) /\
     (!w:real^2. w IN V ==> ns_pX Pi (w$1) (w$2) = ns_pv Fp (w$1) (w$2) pow 2)
     ==> real_integral (real_interval[&0,X])
           (\x. ns_profH Fp x eta * ns_profSq h Fp U x eta) =
         X * ns_profH Fp X eta * ns_bp_Qm h Fp U X eta /\
         real_integral (real_interval[&0,X]) (\x. ns_profSn h U Pi x eta) =
         X * ns_bp_Nm h Fp U Pi X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN real_interval[&0,X] ==> vector[x;eta]:real^2 IN V`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_T46P410B_SEGMENT_IN THEN EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `X:real`; `eta:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `V:real^2->bool`] NSMF_SQ_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN X_GEN_TAC `x:real` THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `X:real`; `eta:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pi:real^2->real^1`; `V:real^2->bool`] NS_T46P410B_SN_INTEGRAL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`]
                NS_T46P410B_MOM_SMOOTH_DETA) THEN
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
  SUBGOAL_THEN `~(ns_pv (Fp:real^2->real^1) X eta = &0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_bp_Qm; ns_bp_Nm; ns_profH] THEN
  UNDISCH_TAC `~(ns_pv (Fp:real^2->real^1) X eta = &0)` THEN UNDISCH_TAC `&0 < X` THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The smooth pressure p410_press Pi0 Fp = Pi0 + X A_X(F^2): smoothness and *)
(* radial pressure balance on a star-shaped open set, and agreement with    *)
(* the moment-form pressure ns_bp_press Pi0 Fp = Pi0 + Cp for X >= 0.       *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_PRESS_PX = prove
 (`!(Pi0:real->real) (Fp:real^2->real^1) B.
     open B /\ ns_bp_star B /\ smooth_map_on B Fp /\
     smooth_map_on B (\w:real^2. lift(Pi0(w$2)))
     ==> smooth_map_on B (p410_press Pi0 Fp) /\
         !w:real^2. w IN B
                    ==> ns_pX (p410_press Pi0 Fp) (w$1) (w$2) = ns_pv Fp (w$1) (w$2) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `p410_sq (Fp:real^2->real^1)`] NS_MOM_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_T46P410_SQ_SMOOTH] THEN ASM_MESON_TAC[ns_bp_star]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `p410_press Pi0 (Fp:real^2->real^1) =
                (\w:real^2. lift(Pi0(w$2)) + lift(w$1 * ns_avg (p410_sq Fp) (w$1) (w$2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; p410_press; LIFT_ADD]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_pX; NS_T46P410_VECTOR2_ETA] THEN
  MP_TAC(ISPECL [`1`; `\w:real^2. lift(Pi0(w$2))`;
                 `\w:real^2. lift(w$1 * ns_avg (p410_sq Fp) (w$1) (w$2))`; `w:real^2`]
                PARTIAL_DERIVATIVE_ADD) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DROP_ADD] THEN
  SUBGOAL_THEN `drop(partial_derivative 1 (\w:real^2. lift(Pi0(w$2))) w) = &0`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`B:real^2->bool`; `\w:real^2. lift(Pi0(w$2))`; `(w:real^2)$1`;
                   `(w:real^2)$2`] NSMF_PV_DERIV_X) THEN
    ASM_REWRITE_TAC[NS_T46P410_VECTOR2_ETA; ns_pv; ns_pX; VECTOR_2; LIFT_DROP] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\t:real. (Pi0:real->real)((w:real^2)$2)`; `(w:real^2)$1`] THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[REAL_ADD_LID; ns_pv; p410_sq; LIFT_DROP;
                                  NS_T46P410_VECTOR2_ETA]);;

let NS_T46P410B_PRESS_MOM = prove
 (`!(Pi0:real->real) (Fp:real^2->real^1) B.
     open B /\ ns_bp_star B /\ smooth_map_on B Fp
     ==> !w:real^2. w IN B /\ &0 <= w$1 ==> p410_press Pi0 Fp w = ns_bp_press Pi0 Fp w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `p410_sq (Fp:real^2->real^1)`] NS_MOM_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_T46P410_SQ_SMOOTH] THEN ASM_MESON_TAC[ns_bp_star]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN DISCH_TAC THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  REWRITE_TAC[p410_press; ns_bp_press; ns_momCp] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[ns_pv; p410_sq; LIFT_DROP]);;

let NS_T46P410B_PRESS_LOCAL_PV = prove
 (`!(Pi0:real->real) (Fp:real^2->real^1) B X eta.
     open B /\ ns_bp_star B /\ smooth_map_on B Fp /\ vector[X;eta]:real^2 IN B /\ &0 < X
     ==> ns_pv (p410_press Pi0 Fp) X eta = ns_pv (ns_bp_press Pi0 Fp) X eta /\
         ns_peta (p410_press Pi0 Fp) X eta = ns_peta (ns_bp_press Pi0 Fp) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `Fp:real^2->real^1`; `B:real^2->bool`]
                NS_T46P410B_PRESS_MOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_pv] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[VECTOR_2; REAL_LT_IMP_LE];
    REWRITE_TAC[ns_peta] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `B INTER {w:real^2 | &0 < w$1}` THEN
    SUBGOAL_THEN `open {w:real^2 | &0 < w$1}` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
    ASM_SIMP_TAC[OPEN_INTER; IN_INTER; IN_ELIM_THM; VECTOR_2] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* ------------------------------------------------------------------------- *)
(* p410_pXX is the X-derivative of ns_pX along the X-line.                   *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_PXX = prove
 (`!(f:real^2->real^1) x eta.
     p410_pXX f x eta = ns_pX (partial_derivative 1 f) x eta`,
  REWRITE_TAC[p410_pXX; ns_pX; iterated_partial]);;

(* ------------------------------------------------------------------------- *)
(* The stress-free equations (B.15) on a segment integrate to               *)
(*   int_0^X H Sq = -4 L X^2 F_X,   int_0^X Sn = -2 L X U_X.                 *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_SFREE_INTEGRALS = prove
 (`!h (Pi0:real->real) (Fp:real^2->real^1) (U:real^2->real^1) V X eta.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\ &0 <= X /\
     (!x. x IN real_interval[&0,X]
          ==> vector[x;eta]:real^2 IN V /\ p410_sfree h Pi0 Fp U x eta)
     ==> real_integral (real_interval[&0,X])
           (\x. ns_profH Fp x eta * ns_profSq h Fp U x eta) =
         --(&4 * ns_Lh h eta * X pow 2 * ns_pX Fp X eta) /\
         real_integral (real_interval[&0,X])
           (\x. ns_profSn h U (p410_press Pi0 Fp) x eta) =
         --(&2 * ns_Lh h eta * X * ns_pX U X eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THENL
   [MP_TAC(ISPECL
     [`\x. --(&4 * ns_Lh h eta) * (x pow 2 * ns_pX (Fp:real^2->real^1) x eta)`;
      `\x. ns_profH (Fp:real^2->real^1) x eta * ns_profSq h Fp U x eta`;
      `&0`; `X:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS);
    MP_TAC(ISPECL
     [`\x. --(&2 * ns_Lh h eta) * (x * ns_pX (U:real^2->real^1) x eta)`;
      `\x. ns_profSn h (U:real^2->real^1) (p410_press Pi0 Fp) x eta`;
      `&0`; `X:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS)] THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [ALL_TAC;
     MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC]) THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[p410_sfree] THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN
     `ns_profH (Fp:real^2->real^1) x eta * ns_profSq h Fp U x eta =
      --(&4 * ns_Lh h eta) *
      (x pow 2 * ns_pX (partial_derivative 1 Fp) x eta + (&2 * x * &1) * ns_pX Fp x eta)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ns_profH; GSYM NS_T46P410B_PXX] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term ((=) `ns_profSq h (Fp:real^2->real^1) U x eta`)) (concl th))) THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\t:real. t`; `&1`; `x:real`; `2`] HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN
      CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[REAL_POW_1];
      MATCH_MP_TAC NSMF_PX_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `ns_profSn h (U:real^2->real^1) (p410_press Pi0 Fp) x eta =
      --(&2 * ns_Lh h eta) *
      (x * ns_pX (partial_derivative 1 U) x eta + &1 * ns_pX U x eta)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        can (find_term ((=) `ns_profSn h (U:real^2->real^1) (p410_press Pi0 Fp) x eta`))
            (concl th))) THEN
      REWRITE_TAC[NS_T46P410B_PXX] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN
    MATCH_MP_TAC NSMF_PX_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* L = 1 - 2 h eta^2 is positive on the closed eta-range for h < 1/2.        *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_LH_POS = prove
 (`!h eta. &0 <= h /\ h < &1 / &2 /\ abs eta <= &1
           ==> &0 < ns_Lh h eta /\ ns_Lh h eta <= &1 /\ eta pow 2 <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_Lh] THEN
  SUBGOAL_THEN `eta pow 2 <= &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`2`; `abs eta`; `&1`] REAL_POW_LE2) THEN
    REWRITE_TAC[REAL_POW2_ABS] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `h * eta pow 2 <= h * &1 /\ &0 <= h * eta pow 2` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The stress-free conversion lemma ((B.15) ==> T0 = 0 in moment form).     *)
(* If Fp, U are smooth on an open set containing the closed strip           *)
(* [0, X1] x [-1, 1], Fp > 0 there, Pi0 is smooth near [-1, 1], and the     *)
(* stress-free equations (B.15) (p410_sfree, regular form, pressure         *)
(* Pi0 + X A_X(F^2)) hold on the strip, then the moment-form stress T0 of   *)
(* (4.11), with the pressure Pi0 + Cp, vanishes on (0, X1] x [-1, 1].        *)
(* Route: the bridge NS_T46P410B_BRIDGE (moment form = integrated sources)  *)
(* and the integrated equations NS_T46P410B_SFREE_INTEGRALS give            *)
(* Qs = -2 L F_X / F and Ns = -2 L U_X, i.e. ps = s.                         *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_SFREE_T0 = prove
 (`!h (Pi0:real->real) (Fp:real^2->real^1) (U:real^2->real^1) V X1.
     &0 < h /\ h < &1 / &2 /\ open V /\ ns_bp_cstrip (&0) X1 SUBSET V /\
     smooth_map_on V Fp /\ smooth_map_on V U /\
     (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
          smooth_map_on O (lift o Pi0 o drop)) /\
     (!X eta. &0 <= X /\ X <= X1 /\ abs eta <= &1
              ==> &0 < ns_pv Fp X eta /\ p410_sfree h Pi0 Fp U X eta)
     ==> !X eta. &0 < X /\ X <= X1 /\ abs eta <= &1
                 ==> ns_bp_T0thm h Fp U X eta = &0 /\
                     ns_bp_T0zm h Fp U (ns_bp_press Pi0 Fp) X eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `&0`; `X1:real`] NS_T46P410_CSTRIP_BOX2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `O:real^1->bool` NS_T46P410_LINE_THICK) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `e = min e1 e2` THEN
  SUBGOAL_THEN `&0 < e /\ e <= e1 /\ e <= e2 /\ e <= &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!t. abs t < &1 + e ==> lift t IN (O:real^1->bool)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `!t. abs t < &1 + e2 ==> lift t IN (O:real^1->bool)` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `B = ns_bp_box (&0 - e) (X1 + e) (&1 + e)` THEN
  SUBGOAL_THEN `B SUBSET (V:real^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_box (&0 - e1) (X1 + e1) (&1 + e1)` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "B" THEN
    REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `open (B:real^2->bool) /\ ns_bp_star B` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[NS_T46P410_BOX_OPEN] THEN
    MATCH_MP_TAC NS_T46P410_BOX_STAR THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on B (Fp:real^2->real^1) /\ smooth_map_on B (U:real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on B (\w:real^2. lift((Pi0:real->real)(w$2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | lift(w$2) IN O}` THEN
    ASM_SIMP_TAC[NS_T46P410_LIFT_COMP_SMOOTH] THEN
    EXPAND_TAC "B" THEN REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `!t. abs t < &1 + e ==> lift t IN (O:real^1->bool)` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `Fp:real^2->real^1`; `B:real^2->bool`]
                NS_T46P410B_PRESS_PX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[X;eta]:real^2 IN B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= X ==> &0 < ns_pv (Fp:real^2->real^1) x eta /\
                                           p410_sfree h Pi0 Fp U x eta`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `B:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `p410_press Pi0 (Fp:real^2->real^1)`; `X:real`; `eta:real`]
                NS_T46P410B_BRIDGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN ASM_SIMP_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `B:real^2->bool`; `X:real`; `eta:real`] NS_T46P410B_SFREE_INTEGRALS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_SEGMENT_IN THEN EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `Fp:real^2->real^1`; `B:real^2->bool`; `X:real`;
                 `eta:real`] NS_T46P410B_PRESS_LOCAL_PV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_bp_Nm h Fp U (p410_press Pi0 Fp) X eta =
                ns_bp_Nm h (Fp:real^2->real^1) U (ns_bp_press Pi0 Fp) X eta`
  ASSUME_TAC THENL [REWRITE_TAC[ns_bp_Nm] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv (Fp:real^2->real^1) X eta` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_REFL]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_profE (Fp:real^2->real^1) X eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_profE] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_Qm h (Fp:real^2->real^1) U X eta =
                --(&2 * ns_Lh h eta * ns_pX Fp X eta / ns_pv Fp X eta)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `X * ns_profH (Fp:real^2->real^1) X eta * ns_bp_Qm h Fp U X eta =
                 --(&4 * ns_Lh h eta * X pow 2 * ns_pX Fp X eta)` THEN
    REWRITE_TAC[ns_profH] THEN
    UNDISCH_TAC `&0 < ns_pv (Fp:real^2->real^1) X eta` THEN UNDISCH_TAC `&0 < X` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_Nm h (Fp:real^2->real^1) U (ns_bp_press Pi0 Fp) X eta =
                --(&2 * ns_Lh h eta * ns_pX U X eta)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `p410_press Pi0 (Fp:real^2->real^1)`)) (lhs(concl th))
      && can (find_term ((=) `ns_bp_Nm`)) (lhs(concl th)))) THEN
    UNDISCH_TAC `X * ns_bp_Nm h (Fp:real^2->real^1) U (p410_press Pi0 Fp) X eta =
                 --(&2 * ns_Lh h eta * X * ns_pX U X eta)` THEN
    UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_bp_T0thm; ns_bp_T0zm; ns_bp_ps1m; ns_bp_ps2m; ns_profa; ns_profbs] THEN
  UNDISCH_TAC `&0 < ns_pv (Fp:real^2->real^1) X eta` THEN
  UNDISCH_TAC `&0 < ns_Lh h eta` THEN
  UNDISCH_TAC `&0 < ns_profE (Fp:real^2->real^1) X eta` THEN
  CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* Fragment f2: the comparison function f0 of (B.11).  The series           *)
(* p410b_fk k z = sum over n of (-1/2)^(n+k) z^n / (n! (n+k+1)!) is the k-th *)
(* derivative of p410_f0 = p410b_fk 0; smoothness through the 1D criterion  *)
(* SMOOTH_MAP_ON_REAL_SEQUENCE and a generic power-series derivative lemma; *)
(* tail bounds by the ratio test; the numerical bounds (B.11) and the       *)
(* endpoint bound f0 + z f0' < -.18 of the proof of Prop B.3.               *)
(* ========================================================================= *)

let p410b_fk = new_definition
 `p410b_fk k z =
    real_infsum (from 0)
      (\n. (--(&1 / &2)) pow (n + k) * z pow n / (&(FACT n) * &(FACT(n + k + 1))))`;;

(* ------------------------------------------------------------------------- *)
(* Termwise differentiation of a real power series whose derivative series  *)
(* has infinite radius.                                                      *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_PSER_DERIV = prove
 (`!(c:num->real) x.
     (!r. &0 < r ==> real_summable (from 0) (\n. abs(c n) * &n * r pow n))
     ==> real_summable (from 0) (\n. c n * x pow n) /\
         ((\x. real_infsum (from 0) (\n. c n * x pow n)) has_real_derivative
          real_infsum (from 0) (\n. c(n + 1) * &(n + 1) * x pow n)) (atreal x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `r = abs x + &1` THEN
  SUBGOAL_THEN `&0 < r /\ abs x < r` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!y. abs y <= r ==> real_summable (from 0) (\n. (c:num->real) n * y pow n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\n. abs((c:num->real) n) * &n * r pow n` THEN ASM_SIMP_TAC[] THEN
    EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[GE; IN_FROM] THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `r pow n` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE; REAL_OF_NUM_LE]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real n:num. (c:num->real) n * (&n * y pow (n - 1))`;
                 `\n:num. abs((c:num->real) n) * &n * r pow (n - 1)`;
                 `\y:real. y IN real_interval[--r,r]`; `from 0`]
                REAL_SERIES_COMPARISON_UNIFORM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM real_summable] THEN
      SUBGOAL_THEN `(\n:num. abs((c:num->real) n) * &n * r pow (n - 1)) =
                    (\n. inv r * (abs(c n) * &n * r pow n))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
        ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
        SUBGOAL_THEN `r pow n = r * r pow (n - 1)` SUBST1_TAC THENL
         [SUBGOAL_THEN `n = SUC(n - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
          THENL [ASM_ARITH_TAC; REWRITE_TAC[real_pow]];
          ALL_TAC] THEN
        UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN ASM_SIMP_TAC[]];
      EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NUM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_TAC `l:real->real`)] THEN
  MP_TAC(ISPECL [`real_interval[--r,r]`; `\n:num y:real. (c:num->real) n * y pow n`;
                 `\n:num y:real. (c:num->real) n * (&n * y pow (n - 1))`; `l:real->real`;
                 `from 0`] HAS_REAL_DERIVATIVE_SERIES) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      MP_TAC(ISPECL [`\t:real. t`; `&1`; `x':real`; `n:num`] HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_RID];
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN REWRITE_TAC[GE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`x:real`; `real_infsum (from 0) (\n. (c:num->real) n * x pow n)`] THEN
      REWRITE_TAC[IN_REAL_INTERVAL; REAL_SUMS_INFSUM] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]];
    DISCH_THEN(X_CHOOSE_TAC `g:real->real`)] THEN
  SUBGOAL_THEN `real_infsum (from 0) (\n. c(n + 1) * &(n + 1) * x pow n) = (l:real->real) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
    MP_TAC(ISPECL [`1`; `\n:num. (c:num->real) n * (&n * x pow (n - 1))`; `(l:real->real) x`;
                   `0`] REAL_SUMS_REINDEX) THEN
    REWRITE_TAC[ADD_SUB; ADD_CLAUSES] THEN
    SUBGOAL_THEN `(\n. (c:num->real)(SUC n) * (&(SUC n) * x pow n)) =
                  (\n. c(n + 1) * &(n + 1) * x pow n)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ADD1]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `((\n. (c:num->real) n * (&n * x pow (n - 1))) real_sums (l:real->real) x)
                  (from 0)` MP_TAC THENL
     [REWRITE_TAC[real_sums; REALLIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
        can (find_term ((=) `l:real->real`)) (concl th) && is_forall(concl th) &&
        not(can (find_term ((=) `g:real->real`)) (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_SUMS_OFFSET)) THEN
      REWRITE_TAC[ARITH] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
      REWRITE_TAC[SUM_SING_NUMSEG; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_RZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`g:real->real`; `r - abs x`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th ->
      can (find_term ((=) `g:real->real`)) (concl th))) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th ->
      can (find_term ((=) `g:real->real`)) (concl th))) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o SPEC `real_interval(--r,r)` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_DERIVATIVE_WITHIN_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`g:real->real`; `(l:real->real) x`; `x:real`; `real_interval(--r,r)`]
                  HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
    REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of p410b_fk and their elementary properties.            *)
(* ------------------------------------------------------------------------- *)

let p410b_fkc = new_definition
 `p410b_fkc k n = (--(&1 / &2)) pow (n + k) / (&(FACT n) * &(FACT(n + k + 1)))`;;

let NS_T46P410B_FK_ALT = prove
 (`!k z. p410b_fk k z = real_infsum (from 0) (\n. p410b_fkc k n * z pow n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410b_fk; p410b_fkc] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_T46P410B_FACT_POS = prove
 (`!n. &0 < &(FACT n)`,
  REWRITE_TAC[REAL_OF_NUM_LT; FACT_LT]);;

let NS_T46P410B_FKC_SHIFT = prove
 (`!k n. p410b_fkc k (n + 1) * &(n + 1) = p410b_fkc (k + 1) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410b_fkc] THEN
  SUBGOAL_THEN `n + 1 + k = n + k + 1 /\ (n + 1) + k + 1 = n + (k + 1) + 1` STRIP_ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM ADD1; FACT; GSYM REAL_OF_NUM_MUL] THEN
  REWRITE_TAC[ADD1] THEN
  MP_TAC(SPEC `n:num` NS_T46P410B_FACT_POS) THEN
  MP_TAC(SPEC `n + (k + 1) + 1` NS_T46P410B_FACT_POS) THEN
  SUBGOAL_THEN `&0 < &(n + 1)` MP_TAC THENL [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC REAL_FIELD);;

let NS_T46P410B_FKC_ABS = prove
 (`!k n. abs(p410b_fkc k n) = (&1 / &2) pow (n + k) / (&(FACT n) * &(FACT(n + k + 1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410b_fkc; REAL_ABS_DIV; REAL_ABS_POW; REAL_ABS_NEG;
                                  REAL_ABS_MUL; REAL_ABS_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let NS_T46P410B_FKC_RATIO = prove
 (`!k n. abs(p410b_fkc k (n + 1)) * (&2 * &(n + 1) * &(n + k + 2)) = abs(p410b_fkc k n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_T46P410B_FKC_ABS] THEN
  SUBGOAL_THEN `(n + 1) + k + 1 = SUC(n + k + 1) /\ n + 1 = SUC n /\
                n + k + 2 = SUC(n + k + 1) /\ (n + 1) + k = SUC(n + k)` STRIP_ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[FACT; GSYM REAL_OF_NUM_MUL; real_pow] THEN
  MP_TAC(SPEC `n:num` NS_T46P410B_FACT_POS) THEN
  MP_TAC(SPEC `n + k + 1` NS_T46P410B_FACT_POS) THEN
  SUBGOAL_THEN `&0 < &(SUC n) /\ &0 < &(SUC(n + k + 1))` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_T46P410B_RATIO_ALG = prove
 (`!B P r n m. &0 <= B /\ &0 <= P /\ &0 < r /\ r <= n /\ &1 <= n /\ &0 <= m
               ==> B * (n + &1) * (r * P) <= &1 / &2 * ((B * (&2 * (n + &1) * (n + m + &2))) * n * P)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] THEN
  SUBGOAL_THEN `&1 / &2 * ((B * (&2 * (n + &1) * (n + m + &2))) * n * P) - B * (n + &1) * (r * P) =
                (B * (n + &1) * P) * (n * (n + m + &2) - r)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 <= n * (n + m + &1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let NS_T46P410B_FK_MAJ = prove
 (`!k r. &0 < r ==> real_summable (from 0) (\n. abs(p410b_fkc k n) * &n * r pow n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_summable] THEN
  MP_TAC(SPEC `r:real` REAL_ARCH_SIMPLE) THEN DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  MATCH_MP_TAC REAL_SERIES_RATIO THEN
  MAP_EVERY EXISTS_TAC [`&1 / &2`; `N0 + 1`] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[GE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `r <= &n /\ &1 <= &n` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N0` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `n:num`] NS_T46P410B_FKC_RATIO) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ADD1; REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NUM; REAL_ABS_ABS] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < r ==> abs r = r`; REAL_POW_ADD; REAL_POW_1;
               GSYM REAL_OF_NUM_ADD] THEN
  MP_TAC(SPECL [`abs(p410b_fkc k (n + 1))`; `r pow n`; `r:real`; `&n`; `&k`]
                NS_T46P410B_RATIO_ALG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_POS; REAL_POW_LE; REAL_LT_IMP_LE; REAL_POS]; REAL_ARITH_TAC]);;

let NS_T46P410B_FK_DERIV = prove
 (`!k z. real_summable (from 0) (\n. p410b_fkc k n * z pow n) /\
         (p410b_fk k has_real_derivative p410b_fk (k + 1) z) (atreal z)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`p410b_fkc k`; `z:real`] NS_T46P410B_PSER_DERIV) THEN
  REWRITE_TAC[NS_T46P410B_FK_MAJ] THEN
  REWRITE_TAC[REAL_MUL_ASSOC; NS_T46P410B_FKC_SHIFT] THEN
  REWRITE_TAC[GSYM NS_T46P410B_FK_ALT] THEN
  SUBGOAL_THEN `(\x. p410b_fk k x) = p410b_fk k` (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ETA_AX]);;

let NS_T46P410B_FK_SMOOTH = prove
 (`!k. smooth_map_on (:real^1) (lift o p410b_fk k o drop)`,
  MP_TAC(ISPECL [`(:real)`; `p410b_fk`] SMOOTH_MAP_ON_REAL_SEQUENCE) THEN
  REWRITE_TAC[REAL_OPEN_UNIV; IN_UNIV; IMAGE_LIFT_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[GSYM ADD1; NS_T46P410B_FK_DERIV] THEN
  REWRITE_TAC[ADD1; NS_T46P410B_FK_DERIV]);;

let NS_T46P410B_F0_FK = prove
 (`!z. p410_f0 z = p410b_fk 0 z`,
  GEN_TAC THEN REWRITE_TAC[p410_f0; p410b_fk; ADD_CLAUSES] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN `(--(z / &2)) pow n = (--(&1 / &2)) pow n * z pow n` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[real_div; REAL_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Tails of series with a ratio bound, and the split of p410b_fk into a     *)
(* partial sum and a small tail.                                            *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_TAIL = prove
 (`!(a:num->real) N q.
     &0 < q /\ q < &1 /\ (!n. N <= n ==> abs(a(n + 1)) <= q * abs(a n))
     ==> real_summable (from N) a /\
         abs(real_infsum (from N) a) <= abs(a N) / (&1 - q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. N <= n ==> abs((a:num->real) n) * q pow N <= abs(a N) * q pow n`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[LE] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_LE_REFL];
      REWRITE_TAC[LE] THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[REAL_LE_REFL];
        FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[ADD1] THEN DISCH_TAC THEN
        REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(q * abs((a:num->real) n)) * q pow N` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
          SUBGOAL_THEN `(q * abs((a:num->real) n)) * q pow N = q * (abs(a n) * q pow N) /\
                        abs((a:num->real) N) * q pow n * q = q * (abs(a N) * q pow n)`
          (CONJUNCTS_THEN SUBST1_TAC) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:real`] REAL_SUMS_GP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `abs((a:num->real) N) / q pow N` o MATCH_MP REAL_SERIES_LMUL) THEN
  DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  MP_TAC(ISPECL [`a:num->real`; `\n. abs((a:num->real) N) / q pow N * q pow n`; `from N`;
                 `abs((a:num->real) N) / q pow N * q pow N / (&1 - q)`]
                REAL_SERIES_COMPARISON_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < q pow N` MP_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    SPEC_TAC(`q pow N`,`p:real`) THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; real_div; REAL_ARITH `(a * inv p) * b = (a * b) * inv p`] THEN
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[REAL_SUMS_SUMMABLE]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
  UNDISCH_TAC `abs l <= abs((a:num->real) N) / q pow N * q pow N / (&1 - q)` THEN
  SUBGOAL_THEN `&0 < q pow N` MP_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SPEC_TAC(`q pow N`,`p:real`) THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `abs(l:real)`)) (concl th))) THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> l <= x ==> l <= y`) THEN
  UNDISCH_TAC `&0 < p` THEN UNDISCH_TAC `q < &1` THEN CONV_TAC REAL_FIELD);;

let NS_T46P410B_FK_SPLIT = prove
 (`!k N z q.
     1 <= N /\ &0 < q /\ q < &1 /\
     (!n. N <= n ==> abs z <= q * (&2 * &(n + 1) * &(n + k + 2)))
     ==> abs(p410b_fk k z - sum(0..N-1) (\n. p410b_fkc k n * z pow n)) <=
         abs(p410b_fkc k N * z pow N) / (&1 - q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. p410b_fkc k n * z pow n`; `N:num`; `q:real`] NS_T46P410B_TAIL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_POW_ADD; REAL_POW_1] THEN
    MP_TAC(SPECL [`k:num`; `n:num`] NS_T46P410B_FKC_RATIO) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `abs(p410b_fkc k (n + 1)) * abs z pow n * abs z =
      (abs(p410b_fkc k (n + 1)) * abs z pow n) * abs z /\
      q * (abs(p410b_fkc k (n + 1)) * &2 * &(n + 1) * &(n + k + 2)) * abs z pow n =
      (abs(p410b_fkc k (n + 1)) * abs z pow n) * (q * &2 * &(n + 1) * &(n + k + 2))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_POW_LE];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o BETA_RULE)) THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> abs a <= c ==> abs b <= c`) THEN
  MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
  MP_TAC(ISPECL [`\n. p410b_fkc k n * z pow n`; `p410b_fk k z`; `0`; `N:num`]
                REAL_SUMS_OFFSET) THEN
  REWRITE_TAC[NS_T46P410B_FK_ALT; REAL_SUMS_INFSUM; NS_T46P410B_FK_DERIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Explicit partial sums of f0 and f0' with tail bounds.                     *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_PROD_LB = prove
 (`!n k a b. a <= n + 1 /\ b <= n + k + 2
             ==> &2 * &a * &b <= &2 * &(n + 1) * &(n + k + 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
  REPEAT(MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC) THEN ASM_ARITH_TAC);;

let NS_T46P410B_F0_SPLIT3 = prove
 (`!z. &0 <= z /\ z <= &41 / &10
       ==> abs(p410_f0 z - (&1 - z / &4 + z pow 2 / &48 - z pow 3 / &1152)) <=
           z pow 4 / &42000`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NS_T46P410B_F0_FK] THEN
  MP_TAC(SPECL [`0`; `4`; `z:real`; `&41 / &600`] NS_T46P410B_FK_SPLIT) THEN
  ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[ARITH] THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN MP_TAC(SPECL [`n:num`; `0`; `5`; `6`] NS_T46P410B_PROD_LB) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN REWRITE_TAC[ADD_CLAUSES] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  REWRITE_TAC[p410b_fkc] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SUBGOAL_THEN `&0 <= z pow 4` MP_TAC THENL [ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_T46P410B_F0_SPLIT4 = prove
 (`!z. &0 <= z /\ z <= &4
       ==> abs(p410_f0 z - (&1 - z / &4 + z pow 2 / &48 - z pow 3 / &1152 + z pow 4 / &46080)) <=
           z pow 5 / &2600000`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NS_T46P410B_F0_FK] THEN
  MP_TAC(SPECL [`0`; `5`; `z:real`; `&1 / &21`] NS_T46P410B_FK_SPLIT) THEN
  ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[ARITH] THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN MP_TAC(SPECL [`n:num`; `0`; `6`; `7`] NS_T46P410B_PROD_LB) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN REWRITE_TAC[ADD_CLAUSES] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  REWRITE_TAC[p410b_fkc] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SUBGOAL_THEN `&0 <= z pow 5` MP_TAC THENL [ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_T46P410B_F1_SPLIT4 = prove
 (`!z. &0 <= z /\ z <= &4
       ==> abs(p410b_fk 1 z - (--(&1 / &4) + z / &24 - z pow 2 / &384 + z pow 3 / &11520)) <=
           z pow 4 / &520000`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `4`; `z:real`; `&2 / &35`] NS_T46P410B_FK_SPLIT) THEN
  ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[ARITH] THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN MP_TAC(SPECL [`n:num`; `1`; `5`; `7`] NS_T46P410B_PROD_LB) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  REWRITE_TAC[p410b_fkc] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SUBGOAL_THEN `&0 <= z pow 4` MP_TAC THENL [ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_T46P410B_F1_SPLIT2 = prove
 (`!z. &0 <= z /\ z <= &41 / &10
       ==> abs(p410b_fk 1 z - (--(&1 / &4) + z / &24)) <= z pow 2 / &330`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `2`; `z:real`; `&41 / &300`] NS_T46P410B_FK_SPLIT) THEN
  ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[ARITH] THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN MP_TAC(SPECL [`n:num`; `1`; `3`; `5`] NS_T46P410B_PROD_LB) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  REWRITE_TAC[p410b_fkc] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SUBGOAL_THEN `&0 <= z pow 2` MP_TAC THENL [ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_T46P410B_F2_SPLIT1 = prove
 (`!z. &0 <= z /\ z <= &41 / &10
       ==> abs(p410b_fk 2 z - &1 / &24) <= z / &150`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `1`; `z:real`; `&41 / &200`] NS_T46P410B_FK_SPLIT) THEN
  ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[ARITH] THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN MP_TAC(SPECL [`n:num`; `2`; `2`; `5`] NS_T46P410B_PROD_LB) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  REWRITE_TAC[p410b_fkc] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The numerical bounds: (B.11) (with 1/4 in place of .265), the sign and   *)
(* size of f0' and f0'', and the endpoint bound f0 + z f0' <= -.18 on        *)
(* [3.96, 4] used for the endpoint inequality (B.19).                        *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_F0_BOUNDS = prove
 (`!z. &0 <= z /\ z <= &41 / &10 ==> &1 / &4 <= p410_f0 z /\ p410_f0 z <= &1`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `z:real` NS_T46P410B_F0_SPLIT3) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `z pow 4 <= (&41 / &10) pow 4` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ABBREV_TAC `s = &41 / &10 - z` THEN
    SUBGOAL_THEN `z = &41 / &10 - s /\ &0 <= s /\ &0 <= s pow 2 /\ &0 <= s pow 3`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `z pow 4 <= (&41 / &10) pow 4` THEN
    UNDISCH_TAC `abs(p410_f0 z - (&1 - z / &4 + z pow 2 / &48 - z pow 3 / &1152)) <=
                 z pow 4 / &42000` THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    UNDISCH_TAC `&0 <= s` THEN UNDISCH_TAC `&0 <= s pow 2` THEN UNDISCH_TAC `&0 <= s pow 3` THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `z pow 2 <= &41 / &10 * z /\ &0 <= z pow 3 /\
                  z pow 4 <= (&41 / &10) pow 3 * z`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `z pow 4 = z pow 3 * z` SUBST1_TAC THENL
         [REWRITE_TAC[num_CONV `4`; real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC `abs(p410_f0 z - (&1 - z / &4 + z pow 2 / &48 - z pow 3 / &1152)) <=
                 z pow 4 / &42000` THEN
    UNDISCH_TAC `z pow 2 <= &41 / &10 * z` THEN UNDISCH_TAC `&0 <= z pow 3` THEN
    UNDISCH_TAC `z pow 4 <= (&41 / &10) pow 3 * z` THEN UNDISCH_TAC `&0 <= z` THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC]);;

let NS_T46P410B_F1_BOUNDS = prove
 (`!z. &0 <= z /\ z <= &41 / &10
       ==> --(&31 / &100) <= p410b_fk 1 z /\ p410b_fk 1 z <= --(&1 / &50)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `z:real` NS_T46P410B_F1_SPLIT2) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `z pow 2 <= (&41 / &10) pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= z pow 2` MP_TAC THENL [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  UNDISCH_TAC `&0 <= z` THEN UNDISCH_TAC `z <= &41 / &10` THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let NS_T46P410B_F2_BOUNDS = prove
 (`!z. &0 <= z /\ z <= &41 / &10 ==> abs(p410b_fk 2 z) <= &1 / &14`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `z:real` NS_T46P410B_F2_SPLIT1) THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46P410B_F0_ENDPOINT = prove
 (`!z. &99 / &25 <= z /\ z <= &4 ==> p410_f0 z + z * p410b_fk 1 z <= --(&9 / &50)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `z:real` NS_T46P410B_F0_SPLIT4) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:real` NS_T46P410B_F1_SPLIT4) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `abs(z * p410b_fk 1 z - z * (--(&1 / &4) + z / &24 - z pow 2 / &384 + z pow 3 / &11520)) <=
    z pow 5 / &520000`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= z ==> abs z = z`] THEN
    SUBGOAL_THEN `z pow 5 / &520000 = z * (z pow 4 / &520000)` SUBST1_TAC THENL
     [REWRITE_TAC[num_CONV `5`; real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `z pow 5 <= &4 pow 5` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `s = z - &99 / &25` THEN
  SUBGOAL_THEN `z = &99 / &25 + s /\ &0 <= s /\ s <= &1 / &25` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= s pow 2 /\ s pow 2 <= s / &25 /\ &0 <= s pow 3 /\ s pow 3 <= s / &625 /\
                &0 <= s pow 4 /\ s pow 4 <= s / &15625`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN
      MATCH_MP_TAC(REAL_ARITH `t * t <= t * (&1 / &25) ==> t * t <= t / &25`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `s pow 3 = s * s pow 2` SUBST1_TAC THENL
       [REWRITE_TAC[num_CONV `3`; real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `t * u <= t * (&1 / &625) ==> t * u <= t / &625`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &25) pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]; CONV_TAC REAL_RAT_REDUCE_CONV];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `s pow 4 = s * s pow 3` SUBST1_TAC THENL
       [REWRITE_TAC[num_CONV `4`; real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `t * u <= t * (&1 / &15625) ==> t * u <= t / &15625`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &25) pow 3` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]; CONV_TAC REAL_RAT_REDUCE_CONV]];
    ALL_TAC] THEN
  UNDISCH_TAC `abs(p410_f0 z - (&1 - z / &4 + z pow 2 / &48 - z pow 3 / &1152 + z pow 4 / &46080)) <=
               z pow 5 / &2600000` THEN
  UNDISCH_TAC `abs(z * p410b_fk 1 z - z * (--(&1 / &4) + z / &24 - z pow 2 / &384 +
                                          z pow 3 / &11520)) <= z pow 5 / &520000` THEN
  UNDISCH_TAC `z pow 5 <= &4 pow 5` THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `z:real`)) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MAP_EVERY UNDISCH_TAC [`&0 <= s`; `s <= &1 / &25`; `&0 <= s pow 2`; `s pow 2 <= s / &25`;
                         `&0 <= s pow 3`; `s pow 3 <= s / &625`; `&0 <= s pow 4`;
                         `s pow 4 <= s / &15625`] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f3: the flat weight and the smooth step of the construction.    *)
(* p410b_st s = w(s) / (w(s) + w(1 - s)), w = ns_bp_flatw 1 (exp(-1/s^2)),  *)
(* so that near 0 the step is exp(-1/s^2) times a smooth positive factor   *)
(* (the factor exp(-t1^2/y^2) of (4.33) after scaling s = y / t1).          *)
(* ------------------------------------------------------------------------- *)
(* Verbatim from ns_t46_asm.ml (fragment f2), NS_BP_POLY_SEQUENCE2 to        *)
(* NS_BP_FLATW_SMOOTH, renamed NS_T46P410B_.                                 *)
(* ========================================================================= *)

let NS_T46P410B_POLY_SEQUENCE2 = prove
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

let NS_T46P410B_HAS_DERIV_POLY_EXP2 = prove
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

let NS_T46P410B_POLY_EXP2_BOUND = prove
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
let NS_T46P410B_FLAT2_SEQ_DERIV = prove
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
    MP_TAC(SPECL [`(Q:num->real->real) n`; `c:real`] NS_T46P410B_POLY_EXP2_BOUND) THEN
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
                   `x:real`] NS_T46P410B_HAS_DERIV_POLY_EXP2) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC]);;

let NS_T46P410B_FLATW_SMOOTH = prove
 (`!c. &0 < c ==> smooth_map_on (:real^1) (lift o ns_bp_flatw c o drop)`,
  GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_THEN `Q:num->real->real`
   (X_CHOOSE_THEN `Q':num->real->real` STRIP_ASSUME_TAC)
   (SPEC `c:real` NS_T46P410B_POLY_SEQUENCE2) THEN
  MP_TAC(ISPECL
   [`(:real)`;
    `\n:num t:real. if t <= &0 then &0
                    else (Q:num->real->real) n (inv t) * exp(--(c * inv t pow 2))`]
   SMOOTH_MAP_ON_REAL_SEQUENCE) THEN
  REWRITE_TAC[REAL_OPEN_UNIV; IN_UNIV; IMAGE_LIFT_UNIV] THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`c:real`; `Q:num->real->real`; `Q':num->real->real`]
                 NS_T46P410B_FLAT2_SEQ_DERIV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; ns_bp_flatw; real_div; REAL_POW_INV]);;
(* ------------------------------------------------------------------------- *)
(* Integrals over half-lines.                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Elementary facts on the flat weight.                                      *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_FLATW_ZERO = prove
 (`!c y. y <= &0 ==> ns_bp_flatw c y = &0`,
  SIMP_TAC[ns_bp_flatw]);;

let NS_T46P410B_FLATW_POS = prove
 (`!c y. &0 < y ==> &0 < ns_bp_flatw c y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_flatw] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < y ==> ~(y <= &0)`; REAL_EXP_POS_LT]);;

let NS_T46P410B_FLATW_POS_LE = prove
 (`!c y. &0 <= ns_bp_flatw c y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_flatw] THEN COND_CASES_TAC THEN
  REWRITE_TAC[REAL_LE_REFL; REAL_EXP_POS_LE]);;

let NS_T46P410B_FLATW_LE1 = prove
 (`!c y. &0 <= c ==> ns_bp_flatw c y <= &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_flatw] THEN COND_CASES_TAC THEN
  REWRITE_TAC[REAL_POS] THEN ONCE_REWRITE_TAC[GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[REAL_LE_POW_2]);;

let NS_T46P410B_FLATW_MONO = prove
 (`!c x y. &0 <= c /\ x <= y ==> ns_bp_flatw c x <= ns_bp_flatw c y`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x <= &0` THENL
   [ASM_SIMP_TAC[NS_T46P410B_FLATW_ZERO; NS_T46P410B_FLATW_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(y <= &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_bp_flatw; REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The smooth step p410b_st.                                                 *)
(* ------------------------------------------------------------------------- *)

let p410b_st = new_definition
 `p410b_st s = ns_bp_flatw (&1) s / (ns_bp_flatw (&1) s + ns_bp_flatw (&1) (&1 - s))`;;

let NS_T46P410B_ST_DENOM = prove
 (`!s. &0 < ns_bp_flatw (&1) s + ns_bp_flatw (&1) (&1 - s)`,
  GEN_TAC THEN ASM_CASES_TAC `&0 < s` THENL
   [MP_TAC(SPECL [`&1`; `s:real`] NS_T46P410B_FLATW_POS) THEN
    MP_TAC(SPECL [`&1`; `&1 - s`] NS_T46P410B_FLATW_POS_LE) THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`&1`; `&1 - s`] NS_T46P410B_FLATW_POS) THEN
    MP_TAC(SPECL [`&1`; `s:real`] NS_T46P410B_FLATW_POS_LE) THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410B_ST_0 = prove
 (`!s. s <= &0 ==> p410b_st s = &0`,
  SIMP_TAC[p410b_st; NS_T46P410B_FLATW_ZERO; real_div; REAL_MUL_LZERO]);;

let NS_T46P410B_ST_1 = prove
 (`!s. &1 <= s ==> p410b_st s = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410b_st] THEN
  SUBGOAL_THEN `ns_bp_flatw (&1) (&1 - s) = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_FLATW_ZERO THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RID] THEN MATCH_MP_TAC REAL_DIV_REFL THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC NS_T46P410B_FLATW_POS THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46P410B_ST_BOUNDS = prove
 (`!s. &0 <= p410b_st s /\ p410b_st s <= &1`,
  GEN_TAC THEN REWRITE_TAC[p410b_st] THEN MATCH_MP_TAC CUTOFF_RATIO_BOUNDS THEN
  REWRITE_TAC[NS_T46P410B_FLATW_POS_LE; NS_T46P410B_ST_DENOM]);;

let NS_T46P410B_ST_MONO = prove
 (`!s t. s <= t ==> p410b_st s <= p410b_st t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410b_st] THEN MATCH_MP_TAC CUTOFF_RATIO_MONO THEN
  REWRITE_TAC[NS_T46P410B_FLATW_POS_LE; NS_T46P410B_ST_DENOM] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_T46P410B_FLATW_MONO THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410B_ST_SMOOTH = prove
 (`smooth_map_on (:real^1) (lift o p410b_st o drop)`,
  MP_TAC(SPEC `&1` NS_T46P410B_FLATW_SMOOTH) THEN REWRITE_TAC[REAL_LT_01] THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift(ns_bp_flatw (&1) (drop x)))` ASSUME_TAC THENL
   [UNDISCH_TAC `smooth_map_on (:real^1) (lift o ns_bp_flatw (&1) o drop)` THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift(ns_bp_flatw (&1) (&1 - drop x)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\x. lift(ns_bp_flatw (&1) (&1 - drop x))) =
                  (\x:real^1. lift(ns_bp_flatw (&1) (drop((\x:real^1. lift(&1 - drop x)) x))))`
    SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPOSE_1D THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
    MATCH_MP_TAC NS_T46P410_SL_SUB THEN REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST] THEN
    REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `lift o p410b_st o drop =
                (\x. lift(ns_bp_flatw (&1) (drop x) /
                          (ns_bp_flatw (&1) (drop x) + ns_bp_flatw (&1) (&1 - drop x))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; p410b_st]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410_SL_DIV THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410_SL_ADD THEN ASM_REWRITE_TAC[OPEN_UNIV];
    GEN_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN REWRITE_TAC[NS_T46P410B_ST_DENOM]]);;

(* ========================================================================= *)
(* Fragment f4: one-dimensional primitives and log-coordinate glue for the  *)
(* construction: smooth primitives of smooth functions vanishing on y <= 0, *)
(* and functions of y = log(X Lam / 4) = log(X / X0) extended by 0 to       *)
(* X <= 2 / Lam (smooth across X = 0).                                       *)
(* ========================================================================= *)

let NS_T46P410B_SMOOTH_REAL_CONT = prove
 (`!(g:real->real) s. smooth_map_on (:real^1) (lift o g o drop) ==> g real_continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; SUBSET_UNIV]);;

let NS_T46P410B_PRIM = prove
 (`!g:real->real.
     smooth_map_on (:real^1) (lift o g o drop) /\ (!y. y <= &0 ==> g y = &0)
     ==> (!y. y <= &0 ==> real_integral (real_interval[--(&1),y]) g = &0) /\
         (!y. ((\y. real_integral (real_interval[--(&1),y]) g) has_real_derivative g y)
              (atreal y)) /\
         smooth_map_on (:real^1)
           (lift o (\y. real_integral (real_interval[--(&1),y]) g) o drop)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. y <= &0 ==> real_integral (real_interval[--(&1),y]) g = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[--(&1),y]) (\x:real. &0)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_INTEGRAL_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. ((\y. real_integral (real_interval[--(&1),y]) g) has_real_derivative g y) (atreal y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real` THEN ASM_CASES_TAC `y <= --(&1 / &2)` THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
      MAP_EVERY EXISTS_TAC [`\y:real. &0`; `&1 / &2`] THEN
      REWRITE_TAC[REAL_HALF; REAL_LT_01] THEN CONJ_TAC THENL
       [X_GEN_TAC `z:real` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN BETA_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN `(g:real->real) y = &0` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]]];
      MP_TAC(ISPECL [`g:real->real`; `--(&1)`; `y + &1`] REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[NS_T46P410B_SMOOTH_REAL_CONT]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `y:real`) THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `real_interval(--(&1),y + &1)` o
        MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_DERIVATIVE_WITHIN_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`\y. real_integral (real_interval[--(&1),y]) (g:real->real)`; `(g:real->real) y`;
                     `y:real`; `real_interval(--(&1),y + &1)`]
                    HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
      REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_REAL_DERIVATIVE_1D THEN
  EXISTS_TAC `g:real->real` THEN ASM_REWRITE_TAC[OPEN_UNIV]);;

(* Verbatim from ns_t46_asm.ml (NS_BP_SMOOTH_LOCAL, NS_BP_SMOOTH_UNION),     *)
(* renamed.                                                                  *)
let NS_T46P410B_SMOOTH_LOCAL = prove
 (`!s (f:real^M->real^N).
     open s /\ (!x. x IN s ==> ?t. open t /\ x IN t /\ t SUBSET s /\ smooth_map_on t f)
     ==> smooth_map_on s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[smooth_map_on]);;

let NS_T46P410B_SMOOTH_UNION = prove
 (`!s t (f:real^M->real^N).
     open s /\ open t /\ smooth_map_on s f /\ smooth_map_on t f
     ==> smooth_map_on (s UNION t) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410B_SMOOTH_LOCAL THEN
  ASM_SIMP_TAC[OPEN_UNION; IN_UNION] THEN X_GEN_TAC `x:real^M` THEN STRIP_TAC THENL
   [EXISTS_TAC `s:real^M->bool`; EXISTS_TAC `t:real^M->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_UNION]);;

(* ------------------------------------------------------------------------- *)
(* Functions of y = log(X Lam / 4), extended by 0 to X <= 2 / Lam.           *)
(* ------------------------------------------------------------------------- *)

let p410b_lg = new_definition
 `p410b_lg Lam (g:real->real) X = if X <= &2 / Lam then &0 else g(log(X * Lam / &4))`;;

let NS_T46P410B_LOG_NONPOS = prove
 (`!x. &0 < x /\ x <= &1 ==> log x <= &0`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`x:real`; `&1`] LOG_MONO_LE_IMP) THEN
  ASM_REWRITE_TAC[LOG_1]);;

let NS_T46P410B_XL = prove
 (`!Lam X c. &0 < Lam
             ==> (&0 < X ==> &0 < X * Lam / &4) /\
                 (X * Lam / &4 <= c <=> X <= &4 * c / Lam) /\
                 (X * Lam / &4 < c <=> X < &4 * c / Lam) /\
                 (c <= X * Lam / &4 <=> &4 * c / Lam <= X) /\
                 (c < X * Lam / &4 <=> &4 * c / Lam < X)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `X * Lam / &4 = (X * Lam) / &4 /\ &4 * c / Lam = (&4 * c) / Lam` STRIP_ASSUME_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ;
               REAL_ARITH `&0 < &4`; REAL_LT_DIV; REAL_LT_MUL] THEN
  REAL_ARITH_TAC);;

let NS_T46P410B_LG = prove
 (`!Lam (g:real->real).
     &0 < Lam /\ smooth_map_on (:real^1) (lift o g o drop) /\ (!y. y <= &0 ==> g y = &0)
     ==> (!X. &0 < X ==> p410b_lg Lam g X = g(log(X * Lam / &4))) /\
         (!X. X <= &4 / Lam ==> p410b_lg Lam g X = &0) /\
         smooth_map_on (:real^1) (lift o p410b_lg Lam g o drop)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!X. &0 < X ==> p410b_lg Lam g X = (g:real->real)(log(X * Lam / &4))`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:real` THEN DISCH_TAC THEN REWRITE_TAC[p410b_lg] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC NS_T46P410B_LOG_NONPOS THEN ASM_SIMP_TAC[NS_T46P410B_XL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 / Lam` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < inv Lam` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_INV]; REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. X <= &4 / Lam ==> p410b_lg Lam (g:real->real) X = &0` ASSUME_TAC THENL
   [X_GEN_TAC `X:real` THEN DISCH_TAC THEN ASM_CASES_TAC `&0 < X` THENL
     [ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC NS_T46P410B_LOG_NONPOS THEN ASM_SIMP_TAC[NS_T46P410B_XL] THEN
      ASM_REWRITE_TAC[REAL_ARITH `&4 * &1 / Lam = &4 / Lam`];
      REWRITE_TAC[p410b_lg] THEN
      SUBGOAL_THEN `X <= &2 / Lam` (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&0` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(:real^1) = {x | drop x < &4 / Lam} UNION {x | &1 / Lam < drop x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_UNION; IN_ELIM_THM] THEN
    SUBGOAL_THEN `&1 / Lam < &4 / Lam` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV2_EQ] THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `open {x:real^1 | drop x < &4 / Lam} /\ open {x:real^1 | &1 / Lam < drop x}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[drop] THEN CONJ_TAC THENL
     [REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT];
      REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410B_SMOOTH_UNION THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\x:real^1. lift(&0)` THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; IN_ELIM_THM; o_THM] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 / Lam` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_01]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\x:real^1. lift((g:real->real)(drop(lift(log(drop(lift(drop x * Lam / &4)))))))` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; o_THM; LIFT_DROP] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. lift((g:real->real)(log(drop x * Lam / &4)))) =
                (\x:real^1. lift(g(drop((\x:real^1. lift(log(drop x * Lam / &4))) x))))`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPOSE_1D THEN EXISTS_TAC `(:real^1)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
  SUBGOAL_THEN `(\x:real^1. lift(log(drop x * Lam / &4))) =
                (\x:real^1. lift(log(drop((\x:real^1. lift(drop x * Lam / &4)) x))))`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_LOG THEN ASM_REWRITE_TAC[LIFT_DROP; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN
    REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The time-like parameters of the construction, all functions of the log  *)
(* coordinate y = log(X / X0), X0 = 4 / Lam:                                 *)
(*   ea = (1 - k0) st(y / t1) + k0 st(y - log(3 Lam))  (kappa = 1 - ea);     *)
(*   Ea = int ea (Psi = y - Ea, psi = X exp(-Ea) = X0 exp(Psi));            *)
(*   Ax = (2/5) int st(y - log(3 Lam))  (the late shear a_x = 0.8 st);      *)
(* the first collar is 0 < y <= t1, the late transitions are at             *)
(* X = 12 e^s (y = log(3 Lam) + s, 0 <= s <= 1).                             *)
(* ------------------------------------------------------------------------- *)

let p410b_ea = new_definition
 `p410b_ea t1 k0 Lam y = (&1 - k0) * p410b_st(y / t1) + k0 * p410b_st(y - log(&3 * Lam))`;;

let p410b_Ea = new_definition
 `p410b_Ea t1 k0 Lam y = real_integral (real_interval[--(&1),y]) (p410b_ea t1 k0 Lam)`;;

let p410b_Ax = new_definition
 `p410b_Ax Lam y =
    &2 / &5 * real_integral (real_interval[--(&1),y]) (\u. p410b_st(u - log(&3 * Lam)))`;;

let p410b_psi = new_definition
 `p410b_psi t1 k0 Lam X = X * exp(--(p410b_lg Lam (p410b_Ea t1 k0 Lam) X))`;;

let NS_T46P410B_ST_COMP = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
                       ==> smooth_map_on s (\x. lift(p410b_st(f x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. lift(p410b_st(f x))) =
                (\x. lift(p410b_st(drop((\x:real^M. lift(f x)) x))))`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPOSE_1D THEN EXISTS_TAC `(:real^1)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_T46P410B_ST_SMOOTH]);;

let NS_T46P410B_EA_PROPS = prove
 (`!t1 k0 Lam.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam)
     ==> smooth_map_on (:real^1) (lift o p410b_ea t1 k0 Lam o drop) /\
         (!y. y <= &0 ==> p410b_ea t1 k0 Lam y = &0) /\
         (!y. &0 <= p410b_ea t1 k0 Lam y /\ p410b_ea t1 k0 Lam y <= &1) /\
         (!x y. x <= y ==> p410b_ea t1 k0 Lam x <= p410b_ea t1 k0 Lam y) /\
         (!y. t1 <= y /\ y <= log(&3 * Lam) ==> p410b_ea t1 k0 Lam y = &1 - k0) /\
         (!y. log(&3 * Lam) + &1 <= y ==> p410b_ea t1 k0 Lam y = &1) /\
         (!y. y <= log(&3 * Lam) ==> p410b_ea t1 k0 Lam y = (&1 - k0) * p410b_st(y / t1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log(&3 * Lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[p410b_ea] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `lift o p410b_ea t1 k0 Lam o drop =
                  (\x:real^1. lift((&1 - k0) * p410b_st(drop x / t1) +
                                   k0 * p410b_st(drop x - log(&3 * Lam))))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; p410b_ea]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410_SL_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_T46P410_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST] THEN
    MATCH_MP_TAC NS_T46P410B_ST_COMP THEN REWRITE_TAC[OPEN_UNIV] THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC NS_T46P410_SL_MUL;
      MATCH_MP_TAC NS_T46P410_SL_SUB] THEN
    REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `y / t1 <= &0 /\ y - log(&3 * Lam) <= &0` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ASM_SIMP_TAC[NS_T46P410B_ST_0] THEN REAL_ARITH_TAC];
    GEN_TAC THEN MP_TAC(SPEC `y / t1` NS_T46P410B_ST_BOUNDS) THEN
    MP_TAC(SPEC `y - log(&3 * Lam)` NS_T46P410B_ST_BOUNDS) THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 - k0) * &1 + k0 * &1` THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC NS_T46P410B_ST_MONO]) THENL
     [ASM_SIMP_TAC[REAL_LE_DIV2_EQ]; ASM_REAL_ARITH_TAC];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= y / t1 /\ y - log(&3 * Lam) <= &0` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ASM_SIMP_TAC[NS_T46P410B_ST_0; NS_T46P410B_ST_1] THEN REAL_ARITH_TAC];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= y / t1 /\ &1 <= y - log(&3 * Lam)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ASM_SIMP_TAC[NS_T46P410B_ST_1] THEN REAL_ARITH_TAC];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `y - log(&3 * Lam) <= &0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46P410B_ST_0] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Monotonicity from the sign of a global derivative.                         *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_MONO_DERIV = prove
 (`!f f' a b.
     a <= b /\
     (!x. a <= x /\ x <= b ==> (f has_real_derivative f' x) (atreal x)) /\
     (!x. a <= x /\ x <= b ==> &0 <= f' x)
     ==> f a <= f b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_INCREASING_IMP THEN
  MAP_EVERY EXISTS_TAC [`f':real->real`; `real_interval[a,b]`] THEN
  ASM_REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL; REAL_LE_REFL] THEN
  REPEAT STRIP_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN ASM_SIMP_TAC[]);;

let NS_T46P410B_DERIV_BOUND = prove
 (`!f f' a b c.
     a <= b /\
     (!x. a <= x /\ x <= b ==> (f has_real_derivative f' x) (atreal x)) /\
     (!x. a <= x /\ x <= b ==> f' x <= c)
     ==> f b - f a <= c * (b - a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. c * x - (f:real->real) x`; `\x. c - (f':real->real) x`; `a:real`; `b:real`]
                NS_T46P410B_MONO_DERIV) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`\x:real. x`; `&1`; `c:real`; `x:real`] HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_RID];
      REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_SUB_LE] THEN ASM_SIMP_TAC[]];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The primitive Ea, Psi = y - Ea, and the reparametrisation psi.           *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_PRIM_BOUNDS = prove
 (`!(E:real->real) e t1 k0 L1.
     (!y. (E has_real_derivative e y) (atreal y)) /\ E(&0) = &0 /\
     (!y. &0 <= e y /\ e y <= &1) /\ (!x y. x <= y ==> e x <= e y) /\
     (!x. t1 <= x ==> &1 - e x <= k0) /\ (!x. L1 <= x ==> e x = &1) /\
     &0 < t1 /\ t1 <= L1 /\ &0 <= k0
     ==> (!y. &0 <= y ==> &0 <= E y /\ E y <= y * e y /\ E y <= y /\
                          y - E y <= t1 + k0 * L1) /\
         (!y. L1 <= y ==> y - E y = L1 - E L1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. ((\y. y - (E:real->real) y) has_real_derivative (&1 - e y)) (atreal y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. a <= b /\ L1 <= a ==> (\y. y - (E:real->real) y) b = (\y. y - E y) a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(REAL_ARITH `x <= y /\ y <= x ==> y = x`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_MONO_DERIV THEN EXISTS_TAC `\y:real. &1 - (e:real->real) y` THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(e:real->real) x = &1` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MP_TAC(ISPECL [`\y. y - (E:real->real) y`; `\y:real. &1 - (e:real->real) y`;
                     `a:real`; `b:real`; `&0`] NS_T46P410B_DERIV_BOUND) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(e:real->real) x = &1` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`L1:real`; `y:real`]) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL]] THEN
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (E:real->real) y` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`E:real->real`; `e:real->real`; `&0`; `y:real`] NS_T46P410B_MONO_DERIV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(E:real->real) y <= y * e y` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`E:real->real`; `e:real->real`; `&0`; `y:real`; `(e:real->real) y`]
                  NS_T46P410B_DERIV_BOUND) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `y * (e:real->real) y <= y` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= k0 * L1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `y <= t1` THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `t1 - (E:real->real) t1 <= t1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`E:real->real`; `e:real->real`; `&0`; `t1:real`] NS_T46P410B_MONO_DERIV) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y. y - (E:real->real) y`; `\y:real. &1 - (e:real->real) y`;
                 `t1:real`; `min y L1`; `k0:real`] NS_T46P410B_DERIV_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\y. y - (E:real->real) y) y = (\y. y - E y) (min y L1)` MP_TAC THENL
   [ASM_CASES_TAC `y <= L1` THENL
     [AP_TERM_TAC THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `min y L1 = L1` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `k0 * (min y L1 - t1) <= k0 * L1` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NS_T46P410B_EA_INT = prove
 (`!t1 k0 Lam.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam)
     ==> smooth_map_on (:real^1) (lift o p410b_Ea t1 k0 Lam o drop) /\
         (!y. (p410b_Ea t1 k0 Lam has_real_derivative p410b_ea t1 k0 Lam y) (atreal y)) /\
         (!y. y <= &0 ==> p410b_Ea t1 k0 Lam y = &0) /\
         (!y. &0 <= y ==> &0 <= p410b_Ea t1 k0 Lam y /\
                          p410b_Ea t1 k0 Lam y <= y * p410b_ea t1 k0 Lam y /\
                          p410b_Ea t1 k0 Lam y <= y /\
                          y - p410b_Ea t1 k0 Lam y <= t1 + k0 * (log(&3 * Lam) + &1)) /\
         (!y. log(&3 * Lam) + &1 <= y
              ==> y - p410b_Ea t1 k0 Lam y =
                  (log(&3 * Lam) + &1) - p410b_Ea t1 k0 Lam (log(&3 * Lam) + &1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46P410B_EA_PROPS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN STRIP_TAC THEN
  MP_TAC(SPEC `p410b_ea t1 k0 Lam` NS_T46P410B_PRIM) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM p410b_Ea] THEN
  SUBGOAL_THEN `(\y. p410b_Ea t1 k0 Lam y) = p410b_Ea t1 k0 Lam` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < log(&3 * Lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410B_PRIM_BOUNDS THEN ASM_SIMP_TAC[REAL_LE_REFL; ETA_AX] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `p410b_ea t1 k0 Lam t1 = &1 - k0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `&1 - k0`)) (concl th) &&
      is_forall(concl th) && not(can (find_term ((=) `p410b_st`)) (concl th)))) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410b_ea t1 k0 Lam t1 <= p410b_ea t1 k0 Lam x` MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match [] `!x y. x <= y ==> f x <= (f:real->real) y`) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f5: the reparametrisation psi(X) = X exp(-Ea(log(X Lam / 4))),   *)
(* equal to X for X <= X0 = 4 / Lam and to X0 exp(Psi(y)) for X > 0, with   *)
(* 0 <= Psi <= t1 + k0 (log(3 Lam) + 1) and Psi constant beyond X = 12 e;    *)
(* psi' = exp(-Ea) (1 - ea) = kappa psi / X.                                 *)
(* ========================================================================= *)

let NS_T46P410B_PSI_PROPS = prove
 (`!t1 k0 Lam.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam)
     ==> smooth_map_on (:real^1) (lift o p410b_psi t1 k0 Lam o drop) /\
         (!X. X <= &4 / Lam ==> p410b_psi t1 k0 Lam X = X) /\
         (!X. &0 < X
              ==> p410b_psi t1 k0 Lam X =
                  &4 / Lam * exp(log(X * Lam / &4) - p410b_Ea t1 k0 Lam (log(X * Lam / &4)))) /\
         (!X. &0 <= X ==> &0 <= p410b_psi t1 k0 Lam X /\ p410b_psi t1 k0 Lam X <= X) /\
         (!X. &4 / Lam <= X
              ==> &4 / Lam <= p410b_psi t1 k0 Lam X /\
                  p410b_psi t1 k0 Lam X <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))) /\
         (!X. &0 < X
              ==> (p410b_psi t1 k0 Lam has_real_derivative
                   exp(--(p410b_Ea t1 k0 Lam (log(X * Lam / &4)))) *
                   (&1 - p410b_ea t1 k0 Lam (log(X * Lam / &4)))) (atreal X)) /\
         (!X. &12 * exp(&1) <= X
              ==> p410b_psi t1 k0 Lam X = p410b_psi t1 k0 Lam (&12 * exp(&1)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410B_EA_INT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410B_EA_PROPS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
    can (find_term ((=) `t1 <= log(&3 * Lam)`)) (concl th))) THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Lam:real`; `p410b_Ea t1 k0 Lam`] NS_T46P410B_LG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!X. &0 < X ==> X = &4 / Lam * exp(log(X * Lam / &4))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < X * Lam / &4` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_T46P410B_XL]; ALL_TAC] THEN
    ASM_SIMP_TAC[EXP_LOG] THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. &0 < X
        ==> p410b_psi t1 k0 Lam X =
            &4 / Lam * exp(log(X * Lam / &4) - p410b_Ea t1 k0 Lam (log(X * Lam / &4)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[p410b_psi; real_sub; REAL_EXP_ADD; REAL_MUL_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* smooth *)
    SUBGOAL_THEN `lift o p410b_psi t1 k0 Lam o drop =
                  (\x:real^1. lift(drop x * exp(--(drop((lift o p410b_lg Lam (p410b_Ea t1 k0 Lam) o drop) x)))))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; p410b_psi; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410_SL_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
     [REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX];
      MATCH_MP_TAC NS_T46P410_SL_EXP THEN REWRITE_TAC[OPEN_UNIV] THEN
      MATCH_MP_TAC NS_T46P410_SL_NEG THEN REWRITE_TAC[OPEN_UNIV] THEN
      MATCH_MP_TAC NS_T46P410_SL_DROP THEN ASM_REWRITE_TAC[ETA_AX]];
    (* identity below X0 *)
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[p410b_psi; REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID];
    (* bounds for X >= 0 *)
    X_GEN_TAC `X:real` THEN DISCH_TAC THEN ASM_CASES_TAC `X = &0` THENL
     [ASM_REWRITE_TAC[p410b_psi; REAL_MUL_LZERO; REAL_LE_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[p410b_psi] THEN ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `&0 <= log(X * Lam / &4)` THENL
     [SUBGOAL_THEN `&0 <= p410b_Ea t1 k0 Lam (log(X * Lam / &4))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC];
      SUBGOAL_THEN `p410b_Ea t1 k0 Lam (log(X * Lam / &4)) = &0` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `p410b_Ea t1 k0 Lam y = &0`)) (concl th))) THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC]] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE];
       GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
       ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ONCE_REWRITE_TAC[GSYM REAL_EXP_0] THEN
       REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC]);
    (* bounds for X >= X0 *)
    X_GEN_TAC `X:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&4 / Lam` THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &4`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&0 <= log(X * Lam / &4)` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_SIMP_TAC[NS_T46P410B_XL] THEN
      ASM_REWRITE_TAC[REAL_ARITH `&4 * &1 / Lam = &4 / Lam`];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `log(X * Lam / &4)` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `y * p410b_ea t1 k0 Lam y`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &4`; REAL_LT_IMP_LE] THEN
      ONCE_REWRITE_TAC[GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &4`; REAL_LT_IMP_LE; REAL_EXP_MONO_LE]];
    (* derivative *)
    X_GEN_TAC `X:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < X * Lam / &4` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_T46P410B_XL]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC
     [`\X. X * exp(--(p410b_Ea t1 k0 Lam (log(X * Lam / &4))))`; `X:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `Z:real` THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC[p410b_psi] THEN
      SUBGOAL_THEN `&0 < Z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\X. p410b_Ea t1 k0 Lam (log(X * Lam / &4))) has_real_derivative
       p410b_ea t1 k0 Lam (log(X * Lam / &4)) * inv X) (atreal X)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(\X. p410b_Ea t1 k0 Lam (log(X * Lam / &4))) =
                    p410b_Ea t1 k0 Lam o (\X. log(X * Lam / &4))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `inv X = inv(X * Lam / &4) * (Lam / &4)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      SUBGOAL_THEN `(\X. log(X * Lam / &4)) = log o (\X. X * Lam / &4)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN
      ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_LOG; o_THM] THEN
      MP_TAC(ISPECL [`\X:real. X`; `&1`; `Lam / &4`; `X:real`] HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\X:real. X`; `&1`;
                   `\X. exp(--(p410b_Ea t1 k0 Lam (log(X * Lam / &4))))`;
                   `exp(--(p410b_Ea t1 k0 Lam (log(X * Lam / &4)))) *
                    --(p410b_ea t1 k0 Lam (log(X * Lam / &4)) * inv X)`; `X:real`]
                  HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN ANTS_TAC THENL
     [SUBGOAL_THEN `(\X. exp(--(p410b_Ea t1 k0 Lam (log(X * Lam / &4))))) =
                    exp o (\X. --(p410b_Ea t1 k0 Lam (log(X * Lam / &4))))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_EXP] THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD];
    (* constancy beyond X = 12 e *)
    X_GEN_TAC `X:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < &12 * exp(&1) /\ &0 < X` STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `&1` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `log((&12 * exp(&1)) * Lam / &4) = log(&3 * Lam) + &1` SUBST1_TAC THENL
     [SUBGOAL_THEN `(&12 * exp(&1)) * Lam / &4 = (&3 * Lam) * exp(&1)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[LOG_MUL; REAL_EXP_POS_LT; LOG_EXP; REAL_ARITH `&1 < x ==> &0 < x`];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `(log(&3 * Lam) + &1) - p410b_Ea t1 k0 Lam (log(&3 * Lam) + &1)`))
          (concl th))) THEN
    SUBGOAL_THEN `log(&3 * Lam) + &1 = log((&12 * exp(&1)) * Lam / &4)` SUBST1_TAC THENL
     [SUBGOAL_THEN `(&12 * exp(&1)) * Lam / &4 = (&3 * Lam) * exp(&1)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[LOG_MUL; REAL_EXP_POS_LT; LOG_EXP; REAL_ARITH `&1 < x ==> &0 < x`];
      ALL_TAC] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_LE_INV_EQ] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The constructed profile.  With psi as above, theta(y) = st((y - t1)/tau)  *)
(* (direction blend), theta2(y) = st(y - log Lam) (U-shear off on X in       *)
(* [4, 4e]), K = 5 / dls^2:                                                  *)
(*   F = Fn(psi(X), eta) exp(-Ax(y)),                                        *)
(*   U = Un(psi(X), eta) + int_0^X vm,                                       *)
(*   vm = -c1 psi Un_X(psi) + 2 K c2 psi Fn_X(psi) Fn(psi) Zs,               *)
(*   c1 = theta kappa / X, c2 = theta kappa (1 - theta2) / X                  *)
(* (c1, c2 extended by 0 to X <= 2 / Lam), so that the total U-slope is      *)
(*   D_y U = kappa (1 - theta) D Un(psi) - theta (1 - theta2) a K F^2 Zs.     *)
(* ------------------------------------------------------------------------- *)

let p410b_c1 = new_definition
 `p410b_c1 t1 k0 tau Lam X =
    p410b_lg Lam (\y. p410b_st((y - t1) / tau) * (&1 - p410b_ea t1 k0 Lam y)) X / X`;;

let p410b_c2 = new_definition
 `p410b_c2 t1 k0 tau Lam X =
    p410b_lg Lam (\y. p410b_st((y - t1) / tau) * (&1 - p410b_ea t1 k0 Lam y) *
                      (&1 - p410b_st(y - log Lam))) X / X`;;

let p410b_cF = new_definition
 `p410b_cF t1 k0 Lam (Fn:real^2->real^1) =
    \w:real^2. lift(drop(Fn(vector[p410b_psi t1 k0 Lam (w$1); w$2])) *
                    exp(--(p410b_lg Lam (p410b_Ax Lam) (w$1))))`;;

let p410b_vm = new_definition
 `p410b_vm t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) =
    \w:real^2.
      lift(--(p410b_c1 t1 k0 tau Lam (w$1) * p410b_psi t1 k0 Lam (w$1) *
              drop(partial_derivative 1 Un (vector[p410b_psi t1 k0 Lam (w$1); w$2]))) +
           &2 * K * p410b_c2 t1 k0 tau Lam (w$1) * p410b_psi t1 k0 Lam (w$1) *
           drop(partial_derivative 1 Fn (vector[p410b_psi t1 k0 Lam (w$1); w$2])) *
           drop(Fn(vector[p410b_psi t1 k0 Lam (w$1); w$2])) * Zs(w$2))`;;

let p410b_cU = new_definition
 `p410b_cU t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) =
    \w:real^2. lift(drop(Un(vector[p410b_psi t1 k0 Lam (w$1); w$2])) +
                    w$1 * ns_avg (p410b_vm t1 k0 tau Lam K Zs Fn Un) (w$1) (w$2))`;;

(* Verbatim from ns_t46_asm.ml (NS_BP_SMOOTH_VECTOR2), renamed.               *)
let NS_T46P410B_SMOOTH_VECTOR2 = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. vector[f x; g x]:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. vector[f x; g x]:real^2`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2]);;

(* Functions g(log(X Lam / 4)) / X, extended by 0 to X <= 2 / Lam.            *)
let NS_T46P410B_LGX = prove
 (`!Lam (g:real->real).
     &0 < Lam /\ smooth_map_on (:real^1) (lift o g o drop) /\ (!y. y <= &0 ==> g y = &0)
     ==> smooth_map_on (:real^1) (lift o (\X. p410b_lg Lam g X / X) o drop) /\
         (!X. X <= &4 / Lam ==> p410b_lg Lam g X / X = &0) /\
         (!X. &0 < X ==> p410b_lg Lam g X / X = g(log(X * Lam / &4)) / X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Lam:real`; `g:real->real`] NS_T46P410B_LG) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[real_div; REAL_MUL_LZERO] THEN
  SUBGOAL_THEN `(:real^1) = {x | drop x < &4 / Lam} UNION {x | &1 / Lam < drop x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_UNION; IN_ELIM_THM] THEN
    SUBGOAL_THEN `&1 / Lam < &4 / Lam` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV2_EQ] THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `open {x:real^1 | drop x < &4 / Lam} /\ open {x:real^1 | &1 / Lam < drop x}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[drop] THEN CONJ_TAC THENL
     [REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT];
      REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410B_SMOOTH_UNION THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\x:real^1. lift(&0)` THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; IN_ELIM_THM; o_THM] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 / Lam` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_01]; ALL_TAC] THEN
  SUBGOAL_THEN `lift o (\X. p410b_lg Lam g X * inv X) o drop =
                (\x:real^1. lift(drop((lift o p410b_lg Lam g o drop) x) * drop(lift(inv(drop x)))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410_SL_DROP THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `(:real^1)` THEN ASM_REWRITE_TAC[SUBSET_UNIV; ETA_AX];
    REWRITE_TAC[LIFT_DROP] THEN
    MP_TAC(ISPECL [`{x:real^1 | &1 / Lam < drop x}`; `\x:real^1. x`] CUTOFF_SMOOTH_MAP_ON_LIFT_INV) THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; IN_ELIM_THM] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of the constructed profile on the half-box                    *)
(*   H e = {w | -e < w$1, abs(w$2) < 1 + e}                                  *)
(* when the natural parts are smooth on a box (-e, b) x (-1-e, 1+e) that    *)
(* contains the range of psi.                                                *)
(* ------------------------------------------------------------------------- *)

let p410b_H = new_definition
 `p410b_H e = {w:real^2 | --e < w$1 /\ abs(w$2) < &1 + e}`;;

let NS_T46P410B_H_PROPS = prove
 (`!e. &0 < e
       ==> open(p410b_H e) /\ ns_bp_star(p410b_H e) /\ ns_bp_chalf (&0) SUBSET p410b_H e`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `p410b_H e = {w:real^2 | w$1 > --e} INTER {w | w$2 < &1 + e} INTER
                              {w | w$2 > --(&1 + e)}` SUBST1_TAC THENL
     [REWRITE_TAC[p410b_H; EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
      REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]];
    REWRITE_TAC[ns_bp_star; p410b_H; IN_ELIM_THM; VECTOR_2; IN_REAL_INTERVAL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`s:real`; `(w:real^2)$1`] NS_T46P410_SCALE_BETWEEN) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; ns_bp_chalf; p410b_H; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410B_W1_SMOOTH = prove
 (`!(f:real->real) s. smooth_map_on (:real^1) (lift o f o drop)
                      ==> smooth_map_on s (\w:real^2. lift(f(w$1)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN
  SUBGOAL_THEN `(\w:real^2. lift(f(w$1))) = (lift o f o drop) o (\w:real^2. lift(w$1))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  ASM_SIMP_TAC[OPEN_UNIV; SUBSET_UNIV; SMOOTH_MAP_ON_LIFT_COORDINATE]);;

let NS_T46P410B_REP_SMOOTH = prove
 (`!(f:real^2->real^1) (psi:real->real) s t.
     open s /\ open t /\ smooth_map_on t f /\ smooth_map_on (:real^1) (lift o psi o drop) /\
     (!w:real^2. w IN s ==> vector[psi(w$1); w$2]:real^2 IN t)
     ==> smooth_map_on s (\w:real^2. f(vector[psi(w$1); w$2]))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^2. (f:real^2->real^1)(vector[psi(w$1); w$2])) =
                f o (\w:real^2. vector[psi(w$1); w$2])` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `t:real^2->bool` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC NS_T46P410B_SMOOTH_VECTOR2 THEN ASM_SIMP_TAC[NS_T46P410B_W1_SMOOTH] THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;

let NS_T46P410B_G12_PROPS = prove
 (`!t1 k0 tau Lam.
     &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam)
     ==> smooth_map_on (:real^1)
           (lift o (\y. p410b_st((y - t1) / tau) * (&1 - p410b_ea t1 k0 Lam y)) o drop) /\
         (!y. y <= &0 ==> p410b_st((y - t1) / tau) * (&1 - p410b_ea t1 k0 Lam y) = &0) /\
         smooth_map_on (:real^1)
           (lift o (\y. p410b_st((y - t1) / tau) * (&1 - p410b_ea t1 k0 Lam y) *
                        (&1 - p410b_st(y - log Lam))) o drop) /\
         (!y. y <= &0 ==> p410b_st((y - t1) / tau) * (&1 - p410b_ea t1 k0 Lam y) *
                          (&1 - p410b_st(y - log Lam)) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. y <= &0 ==> p410b_st((y - t1) / tau) = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410B_ST_0 THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MUL_LZERO] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift(p410b_st((drop x - t1) / tau)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_ST_COMP THEN REWRITE_TAC[OPEN_UNIV; real_div] THEN
    MATCH_MP_TAC NS_T46P410_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST] THEN
    MATCH_MP_TAC NS_T46P410_SL_SUB THEN REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST] THEN
    REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift(&1 - p410b_ea t1 k0 Lam (drop x)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410_SL_SUB THEN REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST] THEN
    UNDISCH_TAC `smooth_map_on (:real^1) (lift o p410b_ea t1 k0 Lam o drop)` THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift(&1 - p410b_st(drop x - log Lam)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410_SL_SUB THEN REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST] THEN
    MATCH_MP_TAC NS_T46P410B_ST_COMP THEN REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC NS_T46P410_SL_SUB THEN REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST] THEN
    REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN CONJ_TAC THEN
  REPEAT(MATCH_MP_TAC NS_T46P410_SL_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC) THEN
  ASM_REWRITE_TAC[]);;

let NS_T46P410B_EXP_GE1 = prove
 (`!x. &0 <= x ==> &1 <= exp x`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `x:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410B_CONS_SMOOTH = prove
 (`!t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b.
     &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < e /\ &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Fn /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Un /\
     smooth_map_on (p410b_H e) (\w:real^2. lift(Zs(w$2)))
     ==> smooth_map_on (p410b_H e) (p410b_cF t1 k0 Lam Fn) /\
         smooth_map_on (p410b_H e) (p410b_vm t1 k0 tau Lam K Zs Fn Un) /\
         smooth_map_on (p410b_H e) (p410b_cU t1 k0 tau Lam K Zs Fn Un)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`] NS_T46P410B_G12_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46P410B_H_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Bx = ns_bp_box (--e) b (&1 + e)` THEN
  SUBGOAL_THEN `open (Bx:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Bx" THEN REWRITE_TAC[NS_T46P410_BOX_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN p410b_H e
                           ==> vector[p410b_psi t1 k0 Lam (w$1); w$2]:real^2 IN Bx`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN REWRITE_TAC[p410b_H; IN_ELIM_THM] THEN STRIP_TAC THEN
    EXPAND_TAC "Bx" THEN REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&1 <= exp(t1 + k0 * (log(&3 * Lam) + &1))` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_EXP_GE1 THEN
      MATCH_MP_TAC REAL_LE_ADD THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `&3 * Lam` LOG_POS_LT) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&4 / Lam <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POS];
      ALL_TAC] THEN
    ASM_CASES_TAC `(w:real^2)$1 <= &4 / Lam` THENL
     [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(w:real^2)$1` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&4 / Lam <= p410b_psi t1 k0 Lam X`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &4 / Lam` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &4`]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (p410b_H e) (\w:real^2. (Fn:real^2->real^1)(vector[p410b_psi t1 k0 Lam (w$1); w$2])) /\
    smooth_map_on (p410b_H e) (\w:real^2. (Un:real^2->real^1)(vector[p410b_psi t1 k0 Lam (w$1); w$2])) /\
    smooth_map_on (p410b_H e)
      (\w:real^2. partial_derivative 1 (Fn:real^2->real^1) (vector[p410b_psi t1 k0 Lam (w$1); w$2])) /\
    smooth_map_on (p410b_H e)
      (\w:real^2. partial_derivative 1 (Un:real^2->real^1) (vector[p410b_psi t1 k0 Lam (w$1); w$2]))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46P410B_REP_SMOOTH THEN
    EXISTS_TAC `Bx:real^2->bool` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (p410b_H e) (\w:real^2. lift(p410b_psi t1 k0 Lam (w$1))) /\
    smooth_map_on (p410b_H e) (\w:real^2. lift(p410b_lg Lam (p410b_Ax Lam) (w$1))) /\
    smooth_map_on (p410b_H e) (\w:real^2. lift(p410b_c1 t1 k0 tau Lam (w$1))) /\
    smooth_map_on (p410b_H e) (\w:real^2. lift(p410b_c2 t1 k0 tau Lam (w$1)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46P410B_W1_SMOOTH THEN ASM_REWRITE_TAC[ETA_AX] THENL
     [MP_TAC(ISPECL [`Lam:real`; `p410b_Ax Lam`] NS_T46P410B_LG) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `\u. p410b_st(u - log(&3 * Lam))` NS_T46P410B_PRIM) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC NS_T46P410B_ST_COMP THEN
          REWRITE_TAC[OPEN_UNIV] THEN MATCH_MP_TAC NS_T46P410_SL_SUB THEN
          REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX];
          REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC NS_T46P410B_ST_0 THEN
          MP_TAC(SPEC `&3 * Lam` LOG_POS_LT) THEN ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `p410b_Ax Lam = (\y. &2 / &5 * real_integral (real_interval[--(&1),y])
                                                 (\u. p410b_st(u - log(&3 * Lam))))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; p410b_Ax]; ALL_TAC] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `lift o (\y. &2 / &5 * real_integral (real_interval[--(&1),y])
                                              (\u. p410b_st(u - log(&3 * Lam)))) o drop =
                      (\x:real^1. lift(&2 / &5 * drop((lift o (\y. real_integral (real_interval[--(&1),y])
                                              (\u. p410b_st(u - log(&3 * Lam)))) o drop) x)))`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
        MATCH_MP_TAC NS_T46P410_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST] THEN
        MATCH_MP_TAC NS_T46P410_SL_DROP THEN ASM_REWRITE_TAC[ETA_AX];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_MUL_RZERO]];
      SUBGOAL_THEN `p410b_c1 t1 k0 tau Lam =
                    (\X. p410b_lg Lam (\y. p410b_st((y - t1) / tau) * (&1 - p410b_ea t1 k0 Lam y)) X / X)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; p410b_c1]; ALL_TAC] THEN
      MP_TAC(ISPECL [`Lam:real`; `\y. p410b_st((y - t1) / tau) * (&1 - p410b_ea t1 k0 Lam y)`]
                    NS_T46P410B_LGX) THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `p410b_c2 t1 k0 tau Lam =
                    (\X. p410b_lg Lam (\y. p410b_st((y - t1) / tau) * (&1 - p410b_ea t1 k0 Lam y) *
                                            (&1 - p410b_st(y - log Lam))) X / X)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; p410b_c2]; ALL_TAC] THEN
      MP_TAC(ISPECL [`Lam:real`; `\y. p410b_st((y - t1) / tau) * (&1 - p410b_ea t1 k0 Lam y) *
                                      (&1 - p410b_st(y - log Lam))`]
                    NS_T46P410B_LGX) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (p410b_H e) (p410b_vm t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1))` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_vm] THEN NS_T46P410_SMOOTH_LIFT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[p410b_cF] THEN NS_T46P410_SMOOTH_LIFT_TAC;
    REWRITE_TAC[p410b_cU] THEN
    MP_TAC(ISPECL [`p410b_H e`; `p410b_vm t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)`] NS_MOM_SMOOTH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ns_bp_star(p410b_H e)` THEN REWRITE_TAC[ns_bp_star];
      STRIP_TAC] THEN
    MATCH_MP_TAC NS_T46P410_SL_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46P410_SL_DROP THEN ASM_REWRITE_TAC[ETA_AX]]);;

(* ========================================================================= *)
(* Fragment f6: elementary properties of the constructed profile: agreement *)
(* with the natural parts for X <= X0 = 4 / Lam, the values for X > 0, the   *)
(* vanishing of the U-slope correction before the blend, positivity.         *)
(* ========================================================================= *)

let NS_T46P410B_C12_PROPS = prove
 (`!t1 k0 tau Lam.
     &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam)
     ==> (!X. X <= &4 / Lam * exp t1
              ==> p410b_c1 t1 k0 tau Lam X = &0 /\ p410b_c2 t1 k0 tau Lam X = &0) /\
         (!X. &0 < X
              ==> p410b_c1 t1 k0 tau Lam X =
                  (p410b_st((log(X * Lam / &4) - t1) / tau) *
                   (&1 - p410b_ea t1 k0 Lam (log(X * Lam / &4)))) / X /\
                  p410b_c2 t1 k0 tau Lam X =
                  (p410b_st((log(X * Lam / &4) - t1) / tau) *
                   (&1 - p410b_ea t1 k0 Lam (log(X * Lam / &4))) *
                   (&1 - p410b_st(log(X * Lam / &4) - log Lam))) / X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`] NS_T46P410B_G12_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Lam:real`; `\y. p410b_st((y - t1) / tau) * (&1 - p410b_ea t1 k0 Lam y)`]
                NS_T46P410B_LG) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Lam:real`; `\y. p410b_st((y - t1) / tau) * (&1 - p410b_ea t1 k0 Lam y) *
                                  (&1 - p410b_st(y - log Lam))`] NS_T46P410B_LG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[p410b_c1; p410b_c2] THEN CONJ_TAC THENL
   [X_GEN_TAC `X:real` THEN DISCH_TAC THEN ASM_CASES_TAC `&0 < X` THENL
     [ALL_TAC;
      REWRITE_TAC[p410b_lg] THEN
      SUBGOAL_THEN `X <= &2 / Lam` (fun th -> REWRITE_TAC[th; real_div; REAL_MUL_LZERO]) THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&0` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `p410b_st((log(X * Lam / &4) - t1) / tau) = &0`
      (fun th -> REWRITE_TAC[th; real_div; REAL_MUL_LZERO]) THEN
    MATCH_MP_TAC NS_T46P410B_ST_0 THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_ARITH `a - b <= &0 <=> a <= b`] THEN
    SUBGOAL_THEN `log(X * Lam / &4) <= log(exp t1)` MP_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_SIMP_TAC[NS_T46P410B_XL] THEN
      SUBGOAL_THEN `X * Lam / &4 = X / (&4 / Lam)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_DIV; REAL_ARITH `&0 < &4`] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[LOG_EXP]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let NS_T46P410B_AX_ZERO = prove
 (`!Lam X. &1 < &3 * Lam /\ X <= &12 ==> p410b_lg Lam (p410b_Ax Lam) X = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410b_lg] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[p410b_Ax; REAL_ENTIRE] THEN DISJ2_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[--(&1),log(X * Lam / &4)]) (\u:real. &0)` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `u:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC NS_T46P410B_ST_0 THEN
  SUBGOAL_THEN `&0 < Lam /\ &0 < X` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `&2 / Lam` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(X * Lam / &4) <= log(&3 * Lam)` MP_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_SIMP_TAC[NS_T46P410B_XL] THEN
    SUBGOAL_THEN `&4 * (&3 * Lam) / Lam = &12` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ASM_REWRITE_TAC[]];
    ASM_REAL_ARITH_TAC]);;

let NS_T46P410B_VM_ZERO = prove
 (`!t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) w.
     &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     w$1 <= &4 / Lam * exp t1
     ==> p410b_vm t1 k0 tau Lam K Zs Fn Un w = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`] NS_T46P410B_C12_PROPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `(w:real^2)$1` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[p410b_vm; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0; REAL_ADD_LID; LIFT_NUM]);;

let NS_T46P410B_CONS_AGREE = prove
 (`!t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1).
     &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam)
     ==> (!w:real^2. w$1 <= &12
                     ==> p410b_cF t1 k0 Lam Fn w = Fn(vector[p410b_psi t1 k0 Lam (w$1); w$2])) /\
         (!w:real^2. w$1 <= &4 / Lam * exp t1
                     ==> p410b_cU t1 k0 tau Lam K Zs Fn Un w =
                         Un(vector[p410b_psi t1 k0 Lam (w$1); w$2])) /\
         (!w:real^2. w$1 <= &4 / Lam
                     ==> p410b_cF t1 k0 Lam Fn w = Fn w /\
                         p410b_cU t1 k0 tau Lam K Zs Fn Un w = Un w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w$1 <= &12
                           ==> p410b_cF t1 k0 Lam Fn w = Fn(vector[p410b_psi t1 k0 Lam (w$1); w$2])`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p410b_cF] THEN
    ASM_SIMP_TAC[NS_T46P410B_AX_ZERO; REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w$1 <= &4 / Lam * exp t1
                           ==> p410b_cU t1 k0 tau Lam K Zs Fn Un w =
                               Un(vector[p410b_psi t1 k0 Lam (w$1); w$2])`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p410b_cU; ns_avg] THEN
    SUBGOAL_THEN `real_integral (real_interval[&0,&1])
                    (\s. ns_pv (p410b_vm t1 k0 tau Lam K Zs Fn Un) (s * (w:real^2)$1) (w$2)) = &0`
    (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO; REAL_ADD_RID; LIFT_DROP]) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&0,&1]) (\s:real. &0)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[ns_pv] THEN
    SUBGOAL_THEN `p410b_vm t1 k0 tau Lam K Zs Fn Un (vector[s * (w:real^2)$1; w$2]) = vec 0`
      (fun th -> REWRITE_TAC[th; DROP_VEC]) THEN
    MATCH_MP_TAC NS_T46P410B_VM_ZERO THEN ASM_REWRITE_TAC[VECTOR_2] THEN
    MP_TAC(SPECL [`s:real`; `(w:real^2)$1`] NS_T46P410_SCALE_BETWEEN) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= &4 / Lam * exp t1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w:real^2)$1 <= &12 /\ w$1 <= &4 / Lam * exp t1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam` THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[NS_T46P410B_EXP_GE1; REAL_LT_IMP_LE; REAL_LE_DIV; REAL_POS]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_T46P410_VECTOR2_ETA]);;

(* ========================================================================= *)
(* Fragment f7: smoothness of the axis data of B.1 (H_s, zeta, chi, phi_s,   *)
(* Z_s) and of the natural profile (B.12) built from (Phi, u).              *)
(* ========================================================================= *)

let NS_T46P410B_RDERIV_SMOOTH = prove
 (`!(f:real->real) O.
     open O /\ smooth_map_on O (lift o f o drop)
     ==> (!x. lift x IN O ==> (f has_real_derivative real_derivative f x) (atreal x)) /\
         smooth_map_on O (lift o real_derivative f o drop)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. lift x IN O ==> (f has_real_derivative real_derivative f x) (atreal x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_DIFFERENTIABLE] THEN
    REWRITE_TAC[REAL_DIFFERENTIABLE_AT] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `O:real^1->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `partial_derivative 1 (lift o (f:real->real) o drop)` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
  X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `drop x`) THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
  REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT; LIFT_DROP] THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SPEC `1` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  REWRITE_TAC[o_THM; GSYM DROP_EQ; DROP_CMUL; LIFT_DROP; DROP_BASIS] THEN
  REAL_ARITH_TAC);;

let NS_T46P410B_W2_SMOOTH = prove
 (`!(f:real->real) O s.
     open O /\ smooth_map_on O (lift o f o drop) /\ (!w:real^2. w IN s ==> lift(w$2) IN O) /\
     open s
     ==> smooth_map_on s (\w:real^2. lift(f(w$2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `{w:real^2 | lift(w$2) IN O}` THEN
  ASM_SIMP_TAC[NS_T46P410_LIFT_COMP_SMOOTH] THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM]);;

let NS_T46P410B_HS_SMOOTH = prove
 (`!h j0. smooth_map_on (:real^1) (lift o p410_Hs h j0 o drop)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `lift o p410_Hs h j0 o drop =
                (\x. lift((&1 / &2 - h) * drop x + (&1 - drop x pow 2) * (&4 * drop x + j0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; p410_Hs; ns_dd; p410_Us]; ALL_TAC] THEN
  NS_T46P410_SMOOTH_LIFT_TAC THEN
  REWRITE_TAC[OPEN_UNIV; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX]);;

let NS_T46P410B_ZETA_SMOOTH = prove
 (`!h j0 sg. &0 < sg
             ==> smooth_map_on (:real^1) (lift o p410_zeta h j0 sg o drop) /\
                 smooth_map_on (:real^1) (lift o p410_chi h j0 sg o drop)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift(p410_Hs h j0 (drop x)))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `j0:real`] NS_T46P410B_HS_SMOOTH) THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^1. ~(p410_Hs h j0 (drop x) pow 2 + sg pow 2 = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC REAL_LET_ADD THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `lift o p410_zeta h j0 sg o drop =
                  (\x. lift(--(ns_Lh h (drop x) * p410_Hs h j0 (drop x)) /
                            (p410_Hs h j0 (drop x) pow 2 + sg pow 2)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; p410_zeta]; ALL_TAC];
    SUBGOAL_THEN `lift o p410_chi h j0 sg o drop =
                  (\x. lift(p410_Hs h j0 (drop x) pow 2 /
                            (p410_Hs h j0 (drop x) pow 2 + sg pow 2)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; p410_chi]; ALL_TAC]] THEN
  MATCH_MP_TAC NS_T46P410_SL_DIV THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN
  REWRITE_TAC[ns_Lh] THEN NS_T46P410_SMOOTH_LIFT_TAC THEN
  ASM_REWRITE_TAC[OPEN_UNIV; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX]);;

let NS_T46P410B_PHIS_SMOOTH = prove
 (`!h j0 sg Lam. &0 < sg ==> smooth_map_on (:real^1) (lift o p410_phis h j0 sg Lam o drop)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`] NS_T46P410B_ZETA_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^1)`; `(:real^(1,1)finite_sum)`; `&0`; `&1`;
                 `\p:real^(1,1)finite_sum.
                    lift(p410_zeta h j0 sg (drop(sndcart p) * drop(fstcart p)))`]
                NS_PARAM_REAL_INTEGRAL_SMOOTH) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; SNDCART_PASTECART; FSTCART_PASTECART; LIFT_DROP] THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `(\p:real^(1,1)finite_sum.
                     lift(p410_zeta h j0 sg (drop(sndcart p) * drop(fstcart p)))) =
                  (\p. lift(p410_zeta h j0 sg (drop((\p:real^(1,1)finite_sum.
                          lift(drop(sndcart p) * drop(fstcart p))) p))))`
    SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPOSE_1D THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
    MATCH_MP_TAC NS_T46P410_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; LIFT_DROP] THEN
    CONJ_TAC THEN MATCH_MP_TAC NSPA_SMOOTH_LINEAR THEN
    REWRITE_TAC[OPEN_UNIV; ETA_AX; LINEAR_FSTCART; LINEAR_SNDCART];
    STRIP_TAC] THEN
  SUBGOAL_THEN `lift o p410_phis h j0 sg Lam o drop =
                (\x:real^1. lift(exp(Lam * drop x *
                   drop((\w:real^1. lift(real_integral (real_interval[&0,&1])
                                    (\s. p410_zeta h j0 sg (s * drop w)))) x))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; p410_phis; LIFT_DROP]; ALL_TAC] THEN
  NS_T46P410_SMOOTH_LIFT_TAC THEN
  ASM_REWRITE_TAC[OPEN_UNIV; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX]);;

let NS_T46P410B_ZS_SMOOTH = prove
 (`!h j0 (Pi0:real->real) O.
     open O /\ smooth_map_on O (lift o Pi0 o drop)
     ==> smooth_map_on O (lift o p410_Zs h j0 Pi0 o drop)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `O:real^1->bool`] NS_T46P410B_RDERIV_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on O (\x. lift(p410_Hs h j0 (drop x)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    MP_TAC(SPECL [`h:real`; `j0:real`] NS_T46P410B_HS_SMOOTH) THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on O (\x. lift((Pi0:real->real)(drop x))) /\
                smooth_map_on O (\x. lift(real_derivative Pi0 (drop x)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `smooth_map_on O (lift o Pi0 o drop)` THEN
    UNDISCH_TAC `smooth_map_on O (lift o real_derivative Pi0 o drop)` THEN
    REWRITE_TAC[o_DEF] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `lift o p410_Zs h j0 Pi0 o drop =
                (\x. lift(--((&1 / &2 + h) * (&1 - &2 * drop x * (&4 * drop x + j0)) *
                               (&4 * drop x + j0)) -
                          p410_Hs h j0 (drop x) * &4 -
                          (&1 - drop x pow 2) * real_derivative Pi0 (drop x) +
                          &4 * (&1 / &2 + h) * drop x * Pi0(drop x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; p410_Zs; p410_Us; ns_dd]; ALL_TAC] THEN
  NS_T46P410_SMOOTH_LIFT_TAC THEN
  ASM_REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX]);;

let NS_T46P410B_NAT_SMOOTH = prove
 (`!h j0 sg Lam C (Phi:real^2->real^1) (u:real^2->real^1) V.
     &0 < sg /\ open V /\ smooth_map_on V Phi /\ smooth_map_on V u
     ==> open {w:real^2 | vector[Lam * w$1; w$2]:real^2 IN V} /\
         smooth_map_on {w:real^2 | vector[Lam * w$1; w$2]:real^2 IN V}
                       (p410_natF h j0 sg Lam C Phi) /\
         smooth_map_on {w:real^2 | vector[Lam * w$1; w$2]:real^2 IN V}
                       (p410_natU j0 Lam u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `linear (\w:real^2. vector[Lam * w$1; w$2]:real^2)` ASSUME_TAC THENL
   [REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `open {w:real^2 | vector[Lam * w$1; w$2]:real^2 IN V}` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\w:real^2. vector[Lam * w$1; w$2]:real^2`; `V:real^2->bool`]
                  CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT];
    ALL_TAC] THEN
  ABBREV_TAC `S = {w:real^2 | vector[Lam * w$1; w$2]:real^2 IN V}` THEN
  SUBGOAL_THEN `!(g:real^2->real^1). smooth_map_on V g
                ==> smooth_map_on S (\w:real^2. g(vector[Lam * w$1; w$2]))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\w:real^2. (g:real^2->real^1)(vector[Lam * w$1; w$2])) =
                  g o (\w:real^2. vector[Lam * w$1; w$2])` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[NSPA_SMOOTH_LINEAR] THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (\w:real^2. lift(p410_phis h j0 sg Lam (w$2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_W2_SMOOTH THEN EXISTS_TAC `(:real^1)` THEN
    ASM_SIMP_TAC[NS_T46P410B_PHIS_SMOOTH; OPEN_UNIV; IN_UNIV; ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p410_natF; p410_natU; p410_Us; real_div] THEN CONJ_TAC THEN
  NS_T46P410_SMOOTH_LIFT_TAC THEN ASM_SIMP_TAC[ETA_AX]);;

(* ========================================================================= *)
(* Fragment f8: the natural profile (B.12) of a natprof pair: smoothness on *)
(* a box around [0, 4.1/Lam] x [-1, 1], positivity, and T0 = 0 in moment    *)
(* form on (0, 4.1/Lam] (stress-free conversion), hence ps = s there.       *)
(* ========================================================================= *)

let NS_T46P410B_NAT_BOX = prove
 (`!h j0 sg Lam C (Phi:real^2->real^1) (u:real^2->real^1) V.
     &0 < Lam /\ &0 < sg /\ open V /\ ns_bp_cstrip (&0) (&41 / &10) SUBSET V /\
     smooth_map_on V Phi /\ smooth_map_on V u
     ==> ?e. &0 < e /\ e <= &1 /\
             ns_bp_cstrip (&0) (&41 / &10 / Lam) SUBSET
               ns_bp_box (&0 - e) (&41 / &10 / Lam + e) (&1 + e) /\
             smooth_map_on (ns_bp_box (&0 - e) (&41 / &10 / Lam + e) (&1 + e))
                           (p410_natF h j0 sg Lam C Phi) /\
             smooth_map_on (ns_bp_box (&0 - e) (&41 / &10 / Lam + e) (&1 + e))
                           (p410_natU j0 Lam u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `Phi:real^2->real^1`;
                 `u:real^2->real^1`; `V:real^2->bool`] NS_T46P410B_NAT_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{w:real^2 | vector[Lam * w$1; w$2]:real^2 IN V}`; `&0`; `&41 / &10 / Lam`]
                NS_T46P410_CSTRIP_BOX2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `(w:real^2)$1 <= &41 / &10 / Lam` THEN
        ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; ns_bp_cstrip; ns_bp_box; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | vector[Lam * w$1; w$2]:real^2 IN V}` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | vector[Lam * w$1; w$2]:real^2 IN V}` THEN ASM_REWRITE_TAC[]]);;

let NS_T46P410B_NATF_POS = prove
 (`!h j0 sg Lam C (Phi:real^2->real^1) X eta.
     &0 < C /\ &0 < drop(Phi(vector[Lam * X; eta]))
     ==> &0 < ns_pv (p410_natF h j0 sg Lam C Phi) X eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv; p410_natF; VECTOR_2; LIFT_DROP] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[p410_phis; REAL_EXP_POS_LT] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]);;

let NS_T46P410B_NAT_T0 = prove
 (`!h (Pi0:real->real) j0 sg Lam C (Cf:num list->real) (Phi:real^2->real^1) (u:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < Lam /\ &0 < C /\ &0 < sg /\
     (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
          smooth_map_on O (lift o Pi0 o drop)) /\
     p410_natprof h Pi0 j0 sg Lam C Cf Phi u /\
     (!Y eta. &0 <= Y /\ Y <= &41 / &10 /\ abs eta <= &1 ==> &0 < drop(Phi(vector[Y; eta])))
     ==> !X eta. &0 < X /\ X <= &41 / &10 / Lam /\ abs eta <= &1
                 ==> ns_bp_T0thm h (p410_natF h j0 sg Lam C Phi) (p410_natU j0 Lam u) X eta = &0 /\
                     ns_bp_T0zm h (p410_natF h j0 sg Lam C Phi) (p410_natU j0 Lam u)
                       (ns_bp_press Pi0 (p410_natF h j0 sg Lam C Phi)) X eta = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `p410_natprof`)) (concl th))) THEN
  REWRITE_TAC[p410_natprof] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `Phi:real^2->real^1`;
                 `u:real^2->real^1`; `V:real^2->bool`] NS_T46P410B_NAT_BOX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NS_T46P410B_SFREE_T0 THEN
  EXISTS_TAC `ns_bp_box (&0 - e) (&41 / &10 / Lam + e) (&1 + e)` THEN
  ASM_REWRITE_TAC[NS_T46P410_BOX_OPEN] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_NATF_POS THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `X <= &41 / &10 / Lam` THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `p410_sfree`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `X <= &41 / &10 / Lam` THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Verbatim from ns_t46_asm.ml (NS_BP_PD_BOX_AGREE, NS_BP_IN_BOX2,           *)
(* NS_BP_LOCAL_PV_CLOSED, NS_BP_LOCAL_MOMENT_FORM_CLOSED), renamed: the      *)
(* moment form at X is determined by the pair on the closed strip            *)
(* [0, c] x [-1, 1] when c >= X.                                             *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_PD_BOX_AGREE = prove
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

let NS_T46P410B_IN_BOX2 = prove
 (`!a1 a2 b1 b2 (y:real^2).
     y IN interval[vector[a1;a2],vector[b1;b2]] <=>
     a1 <= y$1 /\ y$1 <= b1 /\ a2 <= y$2 /\ y$2 <= b2`,
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN CONV_TAC TAUT);;

let NS_T46P410B_LOCAL_PV_CLOSED = prove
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
   [GEN_TAC THEN MATCH_MP_TAC NS_T46P410B_PD_BOX_AGREE THEN
    MAP_EVERY EXISTS_TAC [`vector[x / &2; -- &1]:real^2`; `vector[x; &1]:real^2`] THEN
    ASM_REWRITE_TAC[NS_T46P410B_IN_BOX2; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pv; ns_pX; ns_peta] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC);;

(* The moment form (4.16) is determined by the pair on [0, c] x [-1, 1].    *)
let NS_T46P410B_LOCAL_MOMENT_FORM_CLOSED = prove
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
    MATCH_MP_TAC NS_T46P410B_PD_BOX_AGREE THEN
    MAP_EVERY EXISTS_TAC [`vector[X / &2; -- &1]:real^2`; `vector[X; &1]:real^2`] THEN
    ASM_REWRITE_TAC[NS_T46P410B_IN_BOX2; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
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
                 `c:real`; `X:real`; `eta:real`] NS_T46P410B_LOCAL_PV_CLOSED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`F1:real^2->real^1`; `F2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_T46P410B_LOCAL_PV_CLOSED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_T46P410B_LOCAL_PV_CLOSED) THEN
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


(* ========================================================================= *)
(* Fragment f9: the reparametrisation in X: eaX = ea(y(X)), EaX = Ea(y(X))   *)
(* (glued by 0 for X <= 2 / Lam), psi = X exp(-EaX), psi' = exp(-EaX)        *)
(* (1 - eaX) everywhere, and the deviation bounds on the first collar        *)
(* (y = log(X / X0) <= 1):                                                    *)
(*   0 <= 1 - psi'(t) <= 2 eaX(X),  0 <= t - psi(t) psi'(t) <= 3 t eaX(X),    *)
(*   0 <= X - psi(X) <= X y eaX(X)    (0 <= t <= X).                          *)
(* ========================================================================= *)

let p410b_psid = new_definition
 `p410b_psid t1 k0 Lam X =
    exp(--(p410b_lg Lam (p410b_Ea t1 k0 Lam) X)) * (&1 - p410b_lg Lam (p410b_ea t1 k0 Lam) X)`;;

let NS_T46P410B_EAX_PROPS = prove
 (`!t1 k0 Lam.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam)
     ==> (!X. &0 <= p410b_lg Lam (p410b_ea t1 k0 Lam) X /\
              p410b_lg Lam (p410b_ea t1 k0 Lam) X <= &1) /\
         (!x X. x <= X ==> p410b_lg Lam (p410b_ea t1 k0 Lam) x <=
                           p410b_lg Lam (p410b_ea t1 k0 Lam) X) /\
         (!X. &0 <= p410b_lg Lam (p410b_Ea t1 k0 Lam) X) /\
         (!X. &4 / Lam <= X
              ==> p410b_lg Lam (p410b_Ea t1 k0 Lam) X <=
                  log(X * Lam / &4) * p410b_lg Lam (p410b_ea t1 k0 Lam) X)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410B_EA_PROPS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410B_EA_INT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
    can (find_term ((=) `t1 <= log(&3 * Lam)`)) (concl th))) THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Lam:real`; `p410b_ea t1 k0 Lam`] NS_T46P410B_LG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Lam:real`; `p410b_Ea t1 k0 Lam`] NS_T46P410B_LG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[p410b_lg] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_POS];
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `x <= &2 / Lam` THENL
     [GEN_REWRITE_TAC LAND_CONV [p410b_lg] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[p410b_lg] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < x /\ &0 < X` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 < &2 / Lam` MP_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match [] `!x y. x <= y ==> f x <= (f:real->real) y`) (concl th))) THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    GEN_TAC THEN ASM_CASES_TAC `&0 < X` THENL
     [ASM_SIMP_TAC[] THEN ASM_CASES_TAC `&0 <= log(X * Lam / &4)` THENL
       [ASM_SIMP_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `log(X * Lam / &4)` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `p410b_Ea t1 k0 Lam y = &0`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
      REWRITE_TAC[p410b_lg] THEN
      SUBGOAL_THEN `X <= &2 / Lam` (fun th -> REWRITE_TAC[th; REAL_LE_REFL]) THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&0` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]];
    X_GEN_TAC `X:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&4 / Lam` THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &4`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&0 <= log(X * Lam / &4)` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_SIMP_TAC[NS_T46P410B_XL] THEN
      ASM_REWRITE_TAC[REAL_ARITH `&4 * &1 / Lam = &4 / Lam`];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `log(X * Lam / &4)` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `y * p410b_ea t1 k0 Lam y`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let NS_T46P410B_EXP_NEG_BOUNDS = prove
 (`!E. &0 <= E ==> &0 < exp(--E) /\ exp(--E) <= &1 /\ &1 - E <= exp(--E) /\
                   &1 - &2 * E <= exp(--E) pow 2`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
  REWRITE_TAC[GSYM REAL_EXP_N] THEN
  MP_TAC(SPEC `--E` REAL_EXP_LE_X) THEN MP_TAC(SPEC `&2 * --E` REAL_EXP_LE_X) THEN
  SUBGOAL_THEN `exp(--E) <= exp(&0)` MP_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_0] THEN REAL_ARITH_TAC);;

let NS_T46P410B_PSID_PROPS = prove
 (`!t1 k0 Lam.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam)
     ==> (!x. (p410b_psi t1 k0 Lam has_real_derivative p410b_psid t1 k0 Lam x) (atreal x)) /\
         (!x. &0 <= p410b_psid t1 k0 Lam x /\ p410b_psid t1 k0 Lam x <= &1) /\
         (!x. x * p410b_psid t1 k0 Lam x =
              (&1 - p410b_lg Lam (p410b_ea t1 k0 Lam) x) * p410b_psi t1 k0 Lam x) /\
         (!x. x <= &4 / Lam ==> p410b_psid t1 k0 Lam x = &1) /\
         (!x. &1 - p410b_psid t1 k0 Lam x <=
              p410b_lg Lam (p410b_Ea t1 k0 Lam) x + p410b_lg Lam (p410b_ea t1 k0 Lam) x) /\
         (!x. &0 <= x ==> &0 <= x - p410b_psi t1 k0 Lam x /\
                          x - p410b_psi t1 k0 Lam x <= x * p410b_lg Lam (p410b_Ea t1 k0 Lam) x) /\
         (!x. &0 <= x
              ==> &0 <= x - p410b_psi t1 k0 Lam x * p410b_psid t1 k0 Lam x /\
                  x - p410b_psi t1 k0 Lam x * p410b_psid t1 k0 Lam x <=
                  x * (&2 * p410b_lg Lam (p410b_Ea t1 k0 Lam) x +
                       p410b_lg Lam (p410b_ea t1 k0 Lam) x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410B_EAX_PROPS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410B_PSI_PROPS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
    can (find_term ((=) `t1 <= log(&3 * Lam)`)) (concl th))) THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Lam:real`; `p410b_ea t1 k0 Lam`] NS_T46P410B_LG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Lam:real`; `p410b_Ea t1 k0 Lam`] NS_T46P410B_LG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN ASM_CASES_TAC `&0 < x` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const(fst(strip_comb t))) = "has_real_derivative"
                                 with Failure _ -> false)) (concl th) &&
        can (find_term ((=) `p410b_psi t1 k0 Lam`)) (concl th))) THEN
      ASM_SIMP_TAC[p410b_psid];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
      MAP_EVERY EXISTS_TAC [`\x:real. x`; `&4 / Lam`] THEN
      SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `z:real` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
          can (term_match [] `!X. X <= &4 / Lam ==> p410b_psi t1 k0 Lam X = X`) (concl th))) THEN
        ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN `p410b_psid t1 k0 Lam x = &1` SUBST1_TAC THENL
         [REWRITE_TAC[p410b_psid] THEN
          SUBGOAL_THEN `x <= &4 / Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          ASM_SIMP_TAC[] THEN REWRITE_TAC[REAL_NEG_0; REAL_EXP_0] THEN REAL_ARITH_TAC;
          REWRITE_TAC[HAS_REAL_DERIVATIVE_ID]]]];
    X_GEN_TAC `x:real` THEN REWRITE_TAC[p410b_psid] THEN
    MP_TAC(SPEC `p410b_lg Lam (p410b_Ea t1 k0 Lam) x` NS_T46P410B_EXP_NEG_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
      can (term_match [] `!X. &0 <= p410b_lg Lam (p410b_ea t1 k0 Lam) X /\
                              p410b_lg Lam (p410b_ea t1 k0 Lam) X <= &1`) (concl th))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ a <= &1 /\ &0 <= b /\ b <= &1 /\ a * b <= &1 * &1
                               ==> a * b <= &1`) THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    X_GEN_TAC `x:real` THEN REWRITE_TAC[p410b_psid; p410b_psi] THEN REAL_ARITH_TAC;
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[p410b_psid] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[REAL_NEG_0; REAL_EXP_0] THEN REAL_ARITH_TAC;
    X_GEN_TAC `x:real` THEN REWRITE_TAC[p410b_psid] THEN
    MP_TAC(SPEC `p410b_lg Lam (p410b_Ea t1 k0 Lam) x` NS_T46P410B_EXP_NEG_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
      can (term_match [] `!X. &0 <= p410b_lg Lam (p410b_ea t1 k0 Lam) X /\
                              p410b_lg Lam (p410b_ea t1 k0 Lam) X <= &1`) (concl th))) THEN
    SPEC_TAC(`exp(--(p410b_lg Lam (p410b_Ea t1 k0 Lam) x))`, `q:real`) THEN
    SPEC_TAC(`p410b_lg Lam (p410b_ea t1 k0 Lam) x`, `e:real`) THEN
    SPEC_TAC(`p410b_lg Lam (p410b_Ea t1 k0 Lam) x`, `E:real`) THEN
    REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `q * e <= e` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `q * e <= &1 * e ==> q * e <= e`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[p410b_psi] THEN
    MP_TAC(SPEC `p410b_lg Lam (p410b_Ea t1 k0 Lam) x` NS_T46P410B_EXP_NEG_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`exp(--(p410b_lg Lam (p410b_Ea t1 k0 Lam) x))`, `q:real`) THEN
    SPEC_TAC(`p410b_lg Lam (p410b_Ea t1 k0 Lam) x`, `E:real`) THEN
    REPEAT GEN_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x * q <= x * &1 ==> &0 <= x - x * q`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `x * (&1 - E) <= x * q ==> x - x * q <= x * E`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[p410b_psid; p410b_psi] THEN
    MP_TAC(SPEC `p410b_lg Lam (p410b_Ea t1 k0 Lam) x` NS_T46P410B_EXP_NEG_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
      can (term_match [] `!X. &0 <= p410b_lg Lam (p410b_ea t1 k0 Lam) X /\
                              p410b_lg Lam (p410b_ea t1 k0 Lam) X <= &1`) (concl th))) THEN
    SUBGOAL_THEN `&0 <= p410b_lg Lam (p410b_Ea t1 k0 Lam) x` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`exp(--(p410b_lg Lam (p410b_Ea t1 k0 Lam) x))`, `q:real`) THEN
    SPEC_TAC(`p410b_lg Lam (p410b_ea t1 k0 Lam) x`, `e:real`) THEN
    SPEC_TAC(`p410b_lg Lam (p410b_Ea t1 k0 Lam) x`, `E:real`) THEN
    REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(x * q) * q * (&1 - e) = x * (q pow 2 * (&1 - e))` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `q pow 2 * (&1 - e) <= &1 /\ (&1 - &2 * E) * (&1 - e) <= q pow 2 * (&1 - e)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ a <= &1 /\ &0 <= b /\ b <= &1 /\ a * b <= &1 * &1
                                 ==> a * b <= &1`) THEN
        REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THENL
         [REWRITE_TAC[REAL_LE_POW_2];
          MATCH_MP_TAC(REAL_ARITH `q pow 2 <= &1 pow 2 ==> q pow 2 <= &1`) THEN
          MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN
          CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
          MATCH_MP_TAC(REAL_ARITH `q pow 2 <= &1 pow 2 ==> q pow 2 <= &1`) THEN
          MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x * a <= x * &1 ==> &0 <= x - x * a`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `x * (&1 - (&2 * E + e)) <= x * a ==> x - x * a <= x * (&2 * E + e)`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 - &2 * E) * (&1 - e)` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 <= E * e` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]]);;

(* ========================================================================= *)
(* Fragment f10: chain rules for the reparametrised profile, the derivative *)
(* of the logarithmic cutoffs, and the slope Ax (a_x = 2 D_X Ax).           *)
(* ========================================================================= *)

let NS_T46P410B_PD_W1 = prove
 (`!(g:real->real) g' (w:real^2).
     (g has_real_derivative g') (atreal (w$1))
     ==> partial_derivative 1 (\w:real^2. lift(g(w$1))) w = lift g' /\
         partial_derivative 2 (\w:real^2. lift(g(w$1))) w = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `((\w:real^2. lift(g(w$1))) has_derivative (\v:real^2. g' % lift(v$1))) (at w)`
  MP_TAC THENL
   [SUBGOAL_THEN `(\w:real^2. lift(g(w$1))) = (lift o g o drop) o (\w:real^2. lift(w$1))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    SUBGOAL_THEN `(\v:real^2. g' % lift(v$1)) = (\x:real^1. g' % x) o (\v:real^2. lift(v$1))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
      REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP; DROP_VEC] THEN REAL_ARITH_TAC);;

let NS_T46P410B_REP_PD = prove
 (`!(f:real^2->real^1) (g:real->real) g' s t (w:real^2).
     open s /\ open t /\ smooth_map_on t f /\ smooth_map_on (:real^1) (lift o g o drop) /\
     (!x. (g has_real_derivative g' x) (atreal x)) /\
     (!w:real^2. w IN s ==> vector[g(w$1); w$2]:real^2 IN t) /\ w IN s
     ==> partial_derivative 1 (\w:real^2. f(vector[g(w$1); w$2])) w =
         g'(w$1) % partial_derivative 1 f (vector[g(w$1); w$2]) /\
         partial_derivative 2 (\w:real^2. f(vector[g(w$1); w$2])) w =
         partial_derivative 2 f (vector[g(w$1); w$2])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `t:real^2->bool`; `\w:real^2. lift(g(w$1))`;
                 `\w:real^2. lift(w$2)`; `f:real^2->real^1`] NS_T46L49X_PARTIAL_COMPOSE2) THEN
  REWRITE_TAC[LIFT_DROP] THEN
  SUBGOAL_THEN `smooth_map_on s (\w:real^2. lift(g(w$1))) /\ smooth_map_on s (\w:real^2. lift(w$2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_W1_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410_SL_COORD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`g:real->real`; `(g':real->real)((w:real^2)$1)`; `w:real^2`] NS_T46P410B_PD_W1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `2`; `w:real^2`] NS_T46P410B_PD_COORD) THEN
  MP_TAC(SPECL [`2`; `2`; `w:real^2`] NS_T46P410B_PD_COORD) THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `w:real^2`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`2`; `w:real^2`])] THEN
  ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC);;

let NS_T46P410B_LG_DERIV = prove
 (`!Lam (g:real->real) g'.
     &0 < Lam /\ (!y. (g has_real_derivative g' y) (atreal y)) /\
     (!y. y <= &0 ==> g y = &0 /\ g' y = &0)
     ==> !X. (p410b_lg Lam g has_real_derivative p410b_lg Lam g' X / X) (atreal X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!(f:real->real) X. (!y. y <= &0 ==> f y = &0) /\ &0 < X
                                   ==> p410b_lg Lam f X = f(log(X * Lam / &4))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p410b_lg] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC NS_T46P410B_LOG_NONPOS THEN ASM_SIMP_TAC[NS_T46P410B_XL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 / Lam` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < inv Lam` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_INV]; REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `X:real` THEN ASM_CASES_TAC `&0 < X` THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\x. (g:real->real)(log(x * Lam / &4))`; `X:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:real` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN BETA_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `p410b_lg Lam g' X = (g':real->real)(log(X * Lam / &4))` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(\x. (g:real->real)(log(x * Lam / &4))) = g o (\x. log(x * Lam / &4))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(g':real->real)(log(X * Lam / &4)) / X = g'(log(X * Lam / &4)) * inv(X)`
    SUBST1_TAC THENL [REWRITE_TAC[real_div]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN
    CONJ_TAC THENL [ALL_TAC; BETA_TAC THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `(\x. log(x * Lam / &4)) = log o (\x. x * Lam / &4)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `inv X = inv(X * Lam / &4) * Lam / &4` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN BETA_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `((\x. x * Lam / &4) has_real_derivative &1 * Lam / &4) (atreal X)` MP_TAC THENL
       [MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_ATREAL THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
        REWRITE_TAC[REAL_MUL_LID]];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LOG THEN ASM_SIMP_TAC[NS_T46P410B_XL]];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\x:real. &0`; `&2 / Lam`] THEN
    SUBGOAL_THEN `&0 < &2 / Lam` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:real` THEN DISCH_TAC THEN REWRITE_TAC[p410b_lg] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `p410b_lg Lam g' X / X = &0` SUBST1_TAC THENL
       [REWRITE_TAC[p410b_lg] THEN COND_CASES_TAC THEN REWRITE_TAC[real_div; REAL_MUL_LZERO] THEN
        ASM_REAL_ARITH_TAC;
        REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]]]]);;

let NS_T46P410B_DERIV_CONST_EQ = prove
 (`!f f' a b c.
     a <= b /\
     (!x. a <= x /\ x <= b ==> (f has_real_derivative f' x) (atreal x)) /\
     (!x. a <= x /\ x <= b ==> f' x = c)
     ==> f b = f a + c * (b - a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `f':real->real`; `a:real`; `b:real`; `c:real`]
                NS_T46P410B_DERIV_BOUND) THEN
  MP_TAC(ISPECL [`\x. --((f:real->real) x)`; `\x. --((f':real->real) x)`; `a:real`; `b:real`;
                 `--c`] NS_T46P410B_DERIV_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN BETA_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN ASM_SIMP_TAC[];
      BETA_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  BETA_TAC THEN DISCH_TAC THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC);;

let NS_T46P410B_DERIV_ABS_BOUND = prove
 (`!f f' a b c.
     a <= b /\
     (!x. a <= x /\ x <= b ==> (f has_real_derivative f' x) (atreal x)) /\
     (!x. a <= x /\ x <= b ==> abs(f' x) <= c)
     ==> abs(f b - f a) <= c * (b - a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `f':real->real`; `a:real`; `b:real`; `c:real`]
                NS_T46P410B_DERIV_BOUND) THEN
  MP_TAC(ISPECL [`\x. --((f:real->real) x)`; `\x. --((f':real->real) x)`; `a:real`; `b:real`;
                 `c:real`] NS_T46P410B_DERIV_BOUND) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_NEG] THEN
  SUBGOAL_THEN `!x. a <= x /\ x <= b ==> --((f':real->real) x) <= c /\ f' x <= c` MP_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    SIMP_TAC[] THEN REAL_ARITH_TAC]);;

let p410b_axd = new_definition
 `p410b_axd Lam X = p410b_lg Lam (\y. &2 / &5 * p410b_st(y - log(&3 * Lam))) X / X`;;

let NS_T46P410B_AX_PROPS = prove
 (`!Lam. &1 < &3 * Lam
     ==> smooth_map_on (:real^1) (lift o p410b_Ax Lam o drop) /\
         (!y. (p410b_Ax Lam has_real_derivative &2 / &5 * p410b_st(y - log(&3 * Lam))) (atreal y)) /\
         (!y. y <= log(&3 * Lam) ==> p410b_Ax Lam y = &0 /\
                                     &2 / &5 * p410b_st(y - log(&3 * Lam)) = &0) /\
         (!y. &0 <= &2 / &5 * p410b_st(y - log(&3 * Lam)) /\
              &2 / &5 * p410b_st(y - log(&3 * Lam)) <= &2 / &5) /\
         (!y. log(&3 * Lam) + &1 <= y
              ==> p410b_Ax Lam y = p410b_Ax Lam (log(&3 * Lam) + &1) +
                                   &2 / &5 * (y - (log(&3 * Lam) + &1))) /\
         (!X. (p410b_lg Lam (p410b_Ax Lam) has_real_derivative p410b_axd Lam X) (atreal X)) /\
         (!X. &0 <= p410b_axd Lam X /\ &2 * X * p410b_axd Lam X <= &4 / &5) /\
         (!X. X <= &12 ==> p410b_axd Lam X = &0) /\
         (!X. &12 * exp(&1) <= X ==> &2 * X * p410b_axd Lam X = &4 / &5) /\
         smooth_map_on (:real^1) (lift o p410b_lg Lam (p410b_Ax Lam) o drop) /\
         smooth_map_on (:real^1) (lift o p410b_axd Lam o drop)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < log(&3 * Lam) /\ &0 < Lam` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `L1 = log(&3 * Lam)` THEN
  MP_TAC(ISPEC `\u. p410b_st(u - L1)` NS_T46P410B_PRIM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC NS_T46P410B_ST_COMP THEN
      REWRITE_TAC[OPEN_UNIV] THEN MATCH_MP_TAC NS_T46P410_SL_SUB THEN
      REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX];
      REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC NS_T46P410B_ST_0 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  BETA_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. p410b_Ax Lam y = &2 / &5 * real_integral (real_interval[--(&1),y])
                                                 (\u. p410b_st(u - L1))`
  ASSUME_TAC THENL [EXPAND_TAC "L1" THEN REWRITE_TAC[p410b_Ax]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. (p410b_Ax Lam has_real_derivative &2 / &5 * p410b_st(y - L1)) (atreal y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN SUBGOAL_THEN `p410b_Ax Lam = (\y. &2 / &5 * real_integral (real_interval[--(&1),y])
                                              (\u. p410b_st(u - L1)))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y <= L1 ==> p410b_Ax Lam y = &0 /\ &2 / &5 * p410b_st(y - L1) = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `p410b_st(y - L1) = &0` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_ST_0 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RZERO] THEN
    ASM_CASES_TAC `y <= &0` THENL
     [ASM_SIMP_TAC[REAL_MUL_RZERO]; ALL_TAC] THEN
    MP_TAC(ISPECL [`p410b_Ax Lam`; `\y. &2 / &5 * p410b_st(y - L1)`; `&0`; `y:real`; `&0`]
                  NS_T46P410B_DERIV_CONST_EQ) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
        REPEAT STRIP_TAC THEN BETA_TAC THEN
        SUBGOAL_THEN `p410b_st(x - L1) = &0` SUBST1_TAC THENL
         [MATCH_MP_TAC NS_T46P410B_ST_0 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `p410b_Ax Lam (&0) = &0` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (SPEC `&0` REAL_LE_REFL)]) o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `y <= &0`)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const(fst(strip_comb t))) = "real_integral"
                                 with Failure _ -> false)) (concl th))) THEN
      REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. &0 <= &2 / &5 * p410b_st(y - L1) /\ &2 / &5 * p410b_st(y - L1) <= &2 / &5`
  ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPEC `y - L1` NS_T46P410B_ST_BOUNDS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!y. L1 + &1 <= y
                    ==> p410b_Ax Lam y = p410b_Ax Lam (L1 + &1) + &2 / &5 * (y - (L1 + &1))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46P410B_DERIV_CONST_EQ THEN
    EXISTS_TAC `\y. &2 / &5 * p410b_st(y - L1)` THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      REPEAT STRIP_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `p410b_st(x - L1) = &1` SUBST1_TAC THENL
       [MATCH_MP_TAC NS_T46P410B_ST_1 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (lift o p410b_Ax Lam o drop)` ASSUME_TAC THENL
   [SUBGOAL_THEN `p410b_Ax Lam = (\y. &2 / &5 * real_integral (real_interval[--(&1),y])
                                              (\u. p410b_st(u - L1)))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `lift o (\y. &2 / &5 * real_integral (real_interval[--(&1),y])
                                           (\u. p410b_st(u - L1))) o drop =
                  (\x:real^1. lift(&2 / &5 * drop(((lift o (\y. real_integral (real_interval[--(&1),y])
                                           (\u. p410b_st(u - L1)))) o drop) x)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST] THEN
    MATCH_MP_TAC NS_T46P410_SL_DROP THEN ASM_REWRITE_TAC[ETA_AX; GSYM o_ASSOC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
    is_eq(snd(strip_forall(concl th))) && can (find_term ((=) `p410b_Ax Lam y`)) (concl th))) THEN
  SUBGOAL_THEN `!y. y <= &0 ==> p410b_Ax Lam y = &0 /\ &2 / &5 * p410b_st(y - L1) = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `y <= L1`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. (p410b_lg Lam (p410b_Ax Lam) has_real_derivative p410b_axd Lam X) (atreal X)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[p410b_axd] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`Lam:real`; `p410b_Ax Lam`; `\y. &2 / &5 * p410b_st(y - L1)`]
                  NS_T46P410B_LG_DERIV) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `X:real`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. &0 < X ==> &2 * X * p410b_axd Lam X = &4 / &5 * p410b_st(log(X * Lam / &4) - L1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p410b_axd] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`Lam:real`; `\y. &2 / &5 * p410b_st(y - L1)`] NS_T46P410B_LGX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC NS_T46P410_SL_MUL THEN
        REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST] THEN
        MATCH_MP_TAC NS_T46P410B_ST_COMP THEN
        REWRITE_TAC[OPEN_UNIV] THEN MATCH_MP_TAC NS_T46P410_SL_SUB THEN
        REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `X:real` o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. X <= &12 ==> p410b_axd Lam X = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p410b_axd; p410b_lg; ASSUME `log(&3 * Lam) = L1`] THEN
    COND_CASES_TAC THENL [REWRITE_TAC[real_div; REAL_MUL_LZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `&2 / Lam` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `p410b_st(log(X * Lam / &4) - L1) = &0`
      (fun th -> REWRITE_TAC[th] THEN REWRITE_TAC[real_div; REAL_MUL_RZERO; REAL_MUL_LZERO]) THEN
    MATCH_MP_TAC NS_T46P410B_ST_0 THEN EXPAND_TAC "L1" THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> a - b <= &0`) THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_SIMP_TAC[NS_T46P410B_XL] THEN
    SUBGOAL_THEN `&4 * (&3 * Lam) / Lam = &12` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC `X:real` THEN ASM_CASES_TAC `&0 < X` THENL
     [MP_TAC(SPEC `log(X * Lam / &4) - L1` NS_T46P410B_ST_BOUNDS) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `&2 * X * p410b_axd Lam X`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `p410b_axd Lam X = (&2 * X * p410b_axd Lam X) / (&2 * X)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN `&2 * X * (&4 / &5 * p410b_st(log(X * Lam / &4) - L1)) / (&2 * X) =
                      &4 / &5 * p410b_st(log(X * Lam / &4) - L1)` SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC]];
      SUBGOAL_THEN `p410b_axd Lam X = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    X_GEN_TAC `X:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&12 * exp(&1)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `p410b_st(log(X * Lam / &4) - L1) = &1` SUBST1_TAC THENL
     [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_T46P410B_ST_1 THEN EXPAND_TAC "L1" THEN
    MATCH_MP_TAC(REAL_ARITH `b + &1 <= a ==> &1 <= a - b`) THEN
    SUBGOAL_THEN `log(&3 * Lam) + &1 = log((&3 * Lam) * exp(&1))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[LOG_MUL; REAL_EXP_POS_LT; REAL_ARITH `&1 < x ==> &0 < x`; LOG_EXP]; ALL_TAC] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&3 * Lam) * exp(&1) = (&12 * exp(&1)) * Lam / &4` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`Lam:real`; `p410b_Ax Lam`] NS_T46P410B_LG) THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `p410b_axd Lam = (\X. p410b_lg Lam (\y. &2 / &5 * p410b_st(y - L1)) X / X)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; p410b_axd] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Lam:real`; `\y. &2 / &5 * p410b_st(y - L1)`] NS_T46P410B_LGX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC NS_T46P410_SL_MUL THEN
        REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST] THEN
        MATCH_MP_TAC NS_T46P410B_ST_COMP THEN
        REWRITE_TAC[OPEN_UNIV] THEN MATCH_MP_TAC NS_T46P410_SL_SUB THEN
        REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX];
        ASM_SIMP_TAC[]];
      SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Partial derivatives of w -> f(g(w$1), w$2) * c(w$1).                      *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_REPC_PD = prove
 (`!(f:real^2->real^1) (g:real->real) g' (c:real->real) c' s t (w:real^2).
     open s /\ open t /\ smooth_map_on t f /\ smooth_map_on (:real^1) (lift o g o drop) /\
     smooth_map_on (:real^1) (lift o c o drop) /\
     (!x. (g has_real_derivative g' x) (atreal x)) /\
     (!x. (c has_real_derivative c' x) (atreal x)) /\
     (!w:real^2. w IN s ==> vector[g(w$1); w$2]:real^2 IN t) /\ w IN s
     ==> smooth_map_on s (\w:real^2. lift(drop(f(vector[g(w$1); w$2])) * c(w$1))) /\
         drop(partial_derivative 1 (\w:real^2. lift(drop(f(vector[g(w$1); w$2])) * c(w$1))) w) =
         g'(w$1) * drop(partial_derivative 1 f (vector[g(w$1); w$2])) * c(w$1) +
         drop(f(vector[g(w$1); w$2])) * c'(w$1) /\
         drop(partial_derivative 2 (\w:real^2. lift(drop(f(vector[g(w$1); w$2])) * c(w$1))) w) =
         drop(partial_derivative 2 f (vector[g(w$1); w$2])) * c(w$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on s (\w:real^2. (f:real^2->real^1)(vector[g(w$1); w$2])) /\
                smooth_map_on s (\w:real^2. lift(c(w$1)))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_REP_SMOOTH THEN EXISTS_TAC `t:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410B_W1_SMOOTH THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^2. lift(drop(f(vector[g(w$1); w$2])) * c(w$1))) =
                (\y. lift(drop((\w:real^2. (f:real^2->real^1)(vector[g(w$1); w$2])) y) *
                          drop((\w:real^2. lift(c(w$1))) y)))` SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LIFT_DROP; ETA_AX] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46P410_SL_DROP THEN ASM_REWRITE_TAC[];
    ALL_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `\w:real^2. (f:real^2->real^1)(vector[g(w$1); w$2])`;
                 `\w:real^2. lift(c(w$1))`; `1`; `w:real^2`] NS_T46P410B_PD_MUL) THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `\w:real^2. (f:real^2->real^1)(vector[g(w$1); w$2])`;
                 `\w:real^2. lift(c(w$1))`; `2`; `w:real^2`] NS_T46P410B_PD_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`f:real^2->real^1`; `g:real->real`; `g':real->real`; `s:real^2->bool`;
                 `t:real^2->bool`; `w:real^2`] NS_T46P410B_REP_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:real->real`; `(c':real->real)((w:real^2)$1)`; `w:real^2`] NS_T46P410B_PD_W1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[DROP_CMUL; LIFT_DROP; DROP_VEC] THEN REAL_ARITH_TAC);;

let NS_T46P410B_PSI_IN_BOX = prove
 (`!t1 k0 Lam e b.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < e /\ &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b
     ==> !w:real^2. w IN p410b_H e
                    ==> vector[p410b_psi t1 k0 Lam (w$1); w$2]:real^2 IN ns_bp_box (--e) b (&1 + e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `w:real^2` THEN REWRITE_TAC[p410b_H; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1 <= exp(t1 + k0 * (log(&3 * Lam) + &1))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_EXP_GE1 THEN
    MATCH_MP_TAC REAL_LE_ADD THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `&3 * Lam` LOG_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POS];
    ALL_TAC] THEN
  ASM_CASES_TAC `(w:real^2)$1 <= &4 / Lam` THENL
   [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(w:real^2)$1` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `&4 / Lam <= p410b_psi t1 k0 Lam X`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 / Lam` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &4`]; ASM_REAL_ARITH_TAC]);;

let NS_T46P410B_EXPAX_DERIV = prove
 (`!Lam. &1 < &3 * Lam
     ==> smooth_map_on (:real^1) (lift o (\x. exp(--(p410b_lg Lam (p410b_Ax Lam) x))) o drop) /\
         !x. ((\x. exp(--(p410b_lg Lam (p410b_Ax Lam) x))) has_real_derivative
              --(p410b_axd Lam x) * exp(--(p410b_lg Lam (p410b_Ax Lam) x))) (atreal x)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410B_AX_PROPS) THEN CONJ_TAC THENL
   [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC NS_T46P410_SL_EXP THEN REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC NS_T46P410_SL_NEG THEN REWRITE_TAC[OPEN_UNIV] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `p410b_lg Lam (p410b_Ax Lam)`))
                                             (concl th) &&
      can (find_term (fun t -> try fst(dest_const(fst(strip_comb t))) = "smooth_map_on"
                               with Failure _ -> false)) (concl th))) THEN
    REWRITE_TAC[o_DEF];
    GEN_TAC THEN
    SUBGOAL_THEN `(\x. exp(--(p410b_lg Lam (p410b_Ax Lam) x))) =
                  exp o (\x. --(p410b_lg Lam (p410b_Ax Lam) x))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_EXP] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN ASM_REWRITE_TAC[ETA_AX]]);;

let NS_T46P410B_CF_PD = prove
 (`!t1 k0 Lam (Fn:real^2->real^1) e b.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < e /\ &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Fn
     ==> !w:real^2. w IN p410b_H e
           ==> drop(p410b_cF t1 k0 Lam Fn w) =
               drop(Fn(vector[p410b_psi t1 k0 Lam (w$1); w$2])) *
               exp(--(p410b_lg Lam (p410b_Ax Lam) (w$1))) /\
               drop(partial_derivative 1 (p410b_cF t1 k0 Lam Fn) w) =
               (p410b_psid t1 k0 Lam (w$1) *
                drop(partial_derivative 1 Fn (vector[p410b_psi t1 k0 Lam (w$1); w$2])) -
                drop(Fn(vector[p410b_psi t1 k0 Lam (w$1); w$2])) * p410b_axd Lam (w$1)) *
               exp(--(p410b_lg Lam (p410b_Ax Lam) (w$1))) /\
               drop(partial_derivative 2 (p410b_cF t1 k0 Lam Fn) w) =
               drop(partial_derivative 2 Fn (vector[p410b_psi t1 k0 Lam (w$1); w$2])) *
               exp(--(p410b_lg Lam (p410b_Ax Lam) (w$1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `Lam:real` NS_T46P410B_EXPAX_DERIV) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e:real`; `b:real`] NS_T46P410B_PSI_IN_BOX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46P410B_H_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Fn:real^2->real^1`; `p410b_psi t1 k0 Lam`; `p410b_psid t1 k0 Lam`;
                 `\x. exp(--(p410b_lg Lam (p410b_Ax Lam) x))`;
                 `\x. --(p410b_axd Lam x) * exp(--(p410b_lg Lam (p410b_Ax Lam) x))`;
                 `p410b_H e`; `ns_bp_box (--e) b (&1 + e)`; `w:real^2`] NS_T46P410B_REPC_PD) THEN
  ASM_REWRITE_TAC[NS_T46P410_BOX_OPEN] THEN
  SUBGOAL_THEN `p410b_cF t1 k0 Lam Fn =
                (\w:real^2. lift(drop(Fn(vector[p410b_psi t1 k0 Lam (w$1); w$2])) *
                                 (\x. exp(--(p410b_lg Lam (p410b_Ax Lam) x))) (w$1)))`
  SUBST1_TAC THENL [REWRITE_TAC[p410b_cF; FUN_EQ_THM]; ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP] THEN REAL_ARITH_TAC);;

let NS_T46P410B_H_SCALE = prove
 (`!e (w:real^2) s. &0 < e /\ w IN p410b_H e /\ s IN real_interval[&0,&1]
                   ==> vector[s * w$1; w$2]:real^2 IN p410b_H e`,
  REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `&0 <= (w:real^2)$1` THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&0` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `(w:real^2)$1 <= s * w$1` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (&1 - s) * --x ==> x <= s * x`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

let NS_T46P410B_XAVG_PD = prove
 (`!e (g:real^2->real^1) (w:real^2).
     &0 < e /\ smooth_map_on (p410b_H e) g /\ w IN p410b_H e
     ==> smooth_map_on (p410b_H e) (\w:real^2. lift(w$1 * ns_avg g (w$1) (w$2))) /\
         drop(partial_derivative 1 (\w:real^2. lift(w$1 * ns_avg g (w$1) (w$2))) w) =
         drop(g w) /\
         drop(partial_derivative 2 (\w:real^2. lift(w$1 * ns_avg g (w$1) (w$2))) w) =
         w$1 * ns_avg_eta g (w$1) (w$2) /\
         (&0 <= w$1 ==> w$1 * ns_avg g (w$1) (w$2) =
                        real_integral (real_interval[&0,w$1]) (\x. ns_pv g x (w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46P410B_H_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w s. w IN p410b_H e /\ s IN real_interval[&0,&1]
                      ==> vector[s * w$1; w$2]:real^2 IN p410b_H e` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410B_H_SCALE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (p410b_H e) (\w:real^2. lift(ns_avg g (w$1) (w$2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_AVG_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (p410b_H e) (\w:real^2. lift(w$1))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410_SL_COORD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p410b_H e`; `g:real^2->real^1`; `0`; `w:real^2`] NS_AVG_POW_PRIMITIVE) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; REAL_POW_1; real_pow; REAL_MUL_LID] THEN
  REWRITE_TAC[GSYM ns_avg] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL
   [ASM_REWRITE_TAC[ns_pv; NS_T46P410_VECTOR2_ETA]; ALL_TAC]] THEN
  MP_TAC(ISPECL [`p410b_H e`; `g:real^2->real^1`; `w:real^2`] NS_AVG_PARTIALS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p410b_H e`; `\w:real^2. lift(w$1)`; `\w:real^2. lift(ns_avg g (w$1) (w$2))`;
                 `2`; `w:real^2`] NS_T46P410B_PD_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`2`; `1`; `w:real^2`] NS_T46P410B_PD_COORD) THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`2`; `1`; `w:real^2`] NS_T46P410B_PD_COORD) THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID] THEN
  MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[]);;

let NS_T46P410B_CU_PD = prove
 (`!t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b.
     &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < e /\ &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Fn /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Un /\
     smooth_map_on (p410b_H e) (\w:real^2. lift(Zs(w$2)))
     ==> !w:real^2. w IN p410b_H e
           ==> drop(p410b_cU t1 k0 tau Lam K Zs Fn Un w) =
               drop(Un(vector[p410b_psi t1 k0 Lam (w$1); w$2])) +
               w$1 * ns_avg (p410b_vm t1 k0 tau Lam K Zs Fn Un) (w$1) (w$2) /\
               drop(partial_derivative 1 (p410b_cU t1 k0 tau Lam K Zs Fn Un) w) =
               p410b_psid t1 k0 Lam (w$1) *
               drop(partial_derivative 1 Un (vector[p410b_psi t1 k0 Lam (w$1); w$2])) +
               drop(p410b_vm t1 k0 tau Lam K Zs Fn Un w) /\
               drop(partial_derivative 2 (p410b_cU t1 k0 tau Lam K Zs Fn Un) w) =
               drop(partial_derivative 2 Un (vector[p410b_psi t1 k0 Lam (w$1); w$2])) +
               w$1 * ns_avg_eta (p410b_vm t1 k0 tau Lam K Zs Fn Un) (w$1) (w$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_CONS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e:real`; `b:real`] NS_T46P410B_PSI_IN_BOX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46P410B_H_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `vm = p410b_vm t1 k0 tau Lam K Zs Fn Un` THEN
  MP_TAC(ISPECL [`e:real`; `vm:real^2->real^1`; `w:real^2`] NS_T46P410B_XAVG_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Un:real^2->real^1`; `p410b_psi t1 k0 Lam`; `p410b_psid t1 k0 Lam`;
                 `p410b_H e`; `ns_bp_box (--e) b (&1 + e)`; `w:real^2`] NS_T46P410B_REP_PD) THEN
  ASM_REWRITE_TAC[NS_T46P410_BOX_OPEN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (p410b_H e)
                  (\w:real^2. (Un:real^2->real^1)(vector[p410b_psi t1 k0 Lam (w$1); w$2]))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_REP_SMOOTH THEN EXISTS_TAC `ns_bp_box (--e) b (&1 + e)` THEN
    ASM_REWRITE_TAC[NS_T46P410_BOX_OPEN; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410b_cU t1 k0 tau Lam K Zs Fn Un =
                (\w:real^2. (Un:real^2->real^1)(vector[p410b_psi t1 k0 Lam (w$1); w$2]) +
                            lift(w$1 * ns_avg vm (w$1) (w$2)))` SUBST1_TAC THENL
   [EXPAND_TAC "vm" THEN REWRITE_TAC[p410b_cU; FUN_EQ_THM; LIFT_ADD; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^2. (Un:real^2->real^1)(vector[p410b_psi t1 k0 Lam (w$1); w$2]))
                  differentiable (at w) /\
                (\w:real^2. lift(w$1 * ns_avg vm (w$1) (w$2))) differentiable (at w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `p410b_H e` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; DROP_ADD; LIFT_DROP; DROP_CMUL]);;

(* ========================================================================= *)
(* Fragment f11: partials of explicit profiles along coordinate lines, the  *)
(* derivative of the axis amplitude phi_s ((log phi_s)' = Lam zeta) and the *)
(* values / partials of the natural profile (B.12) in terms of (Phi, u).    *)
(* ========================================================================= *)

let NS_T46P410B_PX_BY_LINE = prove
 (`!V (g:real^2->real^1) x eta d.
     open V /\ smooth_map_on V g /\ vector[x;eta] IN V /\
     ((\t. ns_pv g t eta) has_real_derivative d) (atreal x)
     ==> ns_pX g x eta = d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\t. ns_pv (g:real^2->real^1) t eta`; `x:real`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NSMF_PV_DERIV_X THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]);;

let NS_T46P410B_PETA_BY_LINE = prove
 (`!V (g:real^2->real^1) x eta d.
     open V /\ smooth_map_on V g /\ vector[x;eta] IN V /\
     ((\e. ns_pv g x e) has_real_derivative d) (atreal eta)
     ==> ns_peta g x eta = d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\e. ns_pv (g:real^2->real^1) x e`; `eta:real`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]);;

let NS_T46P410B_GPRIM = prove
 (`!g:real->real.
     smooth_map_on (:real^1) (lift o g o drop)
     ==> !x. ((\x. x * real_integral (real_interval[&0,&1]) (\s. g(s * x))) has_real_derivative
              g x) (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^2) (\w:real^2. lift(g(w$1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_W1_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!w s. w IN (:real^2) /\ s IN real_interval[&0,&1]
                      ==> vector[s * w$1; w$2]:real^2 IN (:real^2)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^2)
                  (\w:real^2. lift(w$1 pow (0 + 1) * real_integral (real_interval[&0,&1])
                                  (\s. s pow 0 * ns_pv (\w:real^2. lift(g(w$1))) (s * w$1) (w$2))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(:real^2)`; `\w:real^2. lift(g(w$1))`; `0`] NS_AVG_POW_SMOOTH) THEN
    ASM_REWRITE_TAC[OPEN_UNIV] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC NS_T46P410_SL_POW THEN REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC NS_T46P410_SL_COORD THEN REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(:real^2)`;
                 `\w:real^2. lift(w$1 pow (0 + 1) * real_integral (real_interval[&0,&1])
                                  (\s. s pow 0 * ns_pv (\w:real^2. lift(g(w$1))) (s * w$1) (w$2)))`;
                 `x:real`; `&0`] NSMF_PV_DERIV_X) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
  MP_TAC(ISPECL [`(:real^2)`; `\w:real^2. lift(g(w$1))`; `0`; `vector[x;&0]:real^2`]
                NS_AVG_POW_PRIMITIVE) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pX] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP; ADD_CLAUSES; REAL_POW_1; real_pow; REAL_MUL_LID]);;

let NS_T46P410B_PHIS_DERIV = prove
 (`!h j0 sg Lam eta.
     &0 < sg
     ==> (p410_phis h j0 sg Lam has_real_derivative
          Lam * p410_zeta h j0 sg eta * p410_phis h j0 sg Lam eta) (atreal eta)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`] NS_T46P410B_ZETA_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `p410_zeta h j0 sg` NS_T46P410B_GPRIM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `eta:real`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `p410_phis h j0 sg Lam =
                exp o (\e. Lam * e * real_integral (real_interval[&0,&1])
                                        (\s. p410_zeta h j0 sg (s * e)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; p410_phis]; ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `Lam * p410_zeta h j0 sg eta *
                exp(Lam * eta * real_integral (real_interval[&0,&1]) (\s. p410_zeta h j0 sg (s * eta))) =
                exp(Lam * eta * real_integral (real_interval[&0,&1]) (\s. p410_zeta h j0 sg (s * eta))) *
                (Lam * p410_zeta h j0 sg eta)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN BETA_TAC THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_EXP] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_REWRITE_TAC[]);;

let NS_T46P410B_HRD_EQ = prove
 (`!f (g:real->real) d d' x.
     (f has_real_derivative d) (atreal x) /\ (!y. f y = g y) /\ d = d'
     ==> (g has_real_derivative d') (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(g:real->real) = f` SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

let NS_T46P410B_NAT_PD = prove
 (`!h j0 sg Lam C (Phi:real^2->real^1) (u:real^2->real^1) V X eta.
     &0 < sg /\ &0 < Lam /\ open V /\ smooth_map_on V Phi /\ smooth_map_on V u /\
     vector[Lam * X; eta] IN V
     ==> ns_pv (p410_natF h j0 sg Lam C Phi) X eta =
         p410_phis h j0 sg Lam eta * ns_pv Phi (Lam * X) eta / C /\
         ns_pX (p410_natF h j0 sg Lam C Phi) X eta =
         p410_phis h j0 sg Lam eta * Lam * ns_pX Phi (Lam * X) eta / C /\
         ns_peta (p410_natF h j0 sg Lam C Phi) X eta =
         p410_phis h j0 sg Lam eta *
         (Lam * p410_zeta h j0 sg eta * ns_pv Phi (Lam * X) eta + ns_peta Phi (Lam * X) eta) / C /\
         ns_pv (p410_natU j0 Lam u) X eta = p410_Us j0 eta + ns_pv u (Lam * X) eta / Lam /\
         ns_pX (p410_natU j0 Lam u) X eta = ns_pX u (Lam * X) eta /\
         ns_peta (p410_natU j0 Lam u) X eta = &4 + ns_peta u (Lam * X) eta / Lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `Phi:real^2->real^1`;
                `u:real^2->real^1`; `V:real^2->bool`] NS_T46P410B_NAT_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `W = {w:real^2 | vector[Lam * w$1; w$2]:real^2 IN V}` THEN
  SUBGOAL_THEN `vector[X;eta]:real^2 IN W` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2]; ALL_TAC] THEN
  SUBGOAL_THEN `!t e. ns_pv (p410_natF h j0 sg Lam C Phi) t e =
                      p410_phis h j0 sg Lam e * ns_pv Phi (Lam * t) e / C /\
                      ns_pv (p410_natU j0 Lam u) t e = p410_Us j0 e + ns_pv u (Lam * t) e / Lam`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_pv; p410_natF; p410_natU; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Phi:real^2->real^1`; `Lam * X`; `eta:real`] NSMF_PV_DERIV_X) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Phi:real^2->real^1`; `Lam * X`; `eta:real`] NSMF_PV_DERIV_ETA) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `u:real^2->real^1`; `Lam * X`; `eta:real`] NSMF_PV_DERIV_X) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `u:real^2->real^1`; `Lam * X`; `eta:real`] NSMF_PV_DERIV_ETA) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!(g:real->real) g'. (g has_real_derivative g') (atreal (Lam * X))
                ==> ((\t. g(Lam * t)) has_real_derivative Lam * g') (atreal X)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\t. (g:real->real)(Lam * t)) = g o (\t. Lam * t)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `Lam * g' = g' * Lam` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN BETA_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `((\t. Lam * t) has_real_derivative Lam * &1) (atreal X)` MP_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
      REWRITE_TAC[REAL_MUL_RID]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_PX_BY_LINE THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `p410_phis h j0 sg Lam eta * Lam * ns_pX Phi (Lam * X) eta / C =
                  (p410_phis h j0 sg Lam eta / C) * (Lam * ns_pX Phi (Lam * X) eta)` SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(\t. p410_phis h j0 sg Lam eta * ns_pv Phi (Lam * t) eta / C) =
                  (\t. (p410_phis h j0 sg Lam eta / C) * (\x. ns_pv Phi x eta) (Lam * t))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410B_PETA_BY_LINE THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46P410B_HRD_EQ THEN
    EXISTS_TAC `\e. inv C * (p410_phis h j0 sg Lam e * ns_pv (Phi:real^2->real^1) (Lam * X) e)` THEN
    EXISTS_TAC `inv C * (p410_phis h j0 sg Lam eta * ns_peta (Phi:real^2->real^1) (Lam * X) eta +
                         (Lam * p410_zeta h j0 sg eta * p410_phis h j0 sg Lam eta) *
                         ns_pv Phi (Lam * X) eta)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      MP_TAC(BETA_RULE(ISPECL [`p410_phis h j0 sg Lam`;
                     `Lam * p410_zeta h j0 sg eta * p410_phis h j0 sg Lam eta`;
                     `\e. ns_pv (Phi:real^2->real^1) (Lam * X) e`;
                     `ns_peta (Phi:real^2->real^1) (Lam * X) eta`; `eta:real`]
                    HAS_REAL_DERIVATIVE_MUL_ATREAL)) THEN
      ASM_SIMP_TAC[NS_T46P410B_PHIS_DERIV];
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC NS_T46P410B_PX_BY_LINE THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\t. p410_Us j0 eta + ns_pv u (Lam * t) eta / Lam) =
                  (\t. p410_Us j0 eta + inv Lam * (\x. ns_pv u x eta) (Lam * t))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_pX u (Lam * X) eta = &0 + inv Lam * (Lam * ns_pX u (Lam * X) eta)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410B_PETA_BY_LINE THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[p410_Us] THEN
    SUBGOAL_THEN `(\e. (&4 * e + j0) + ns_pv u (Lam * X) e / Lam) =
                  (\e. (&4 * e + j0) + inv Lam * (\e. ns_pv u (Lam * X) e) e)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&4 + ns_peta u (Lam * X) eta / Lam = (&4 * &1 + &0) + inv Lam * ns_peta u (Lam * X) eta`
    SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Fragment f12: the bounds (B.13) of the natural parts in usable form:      *)
(* Phi = f0(Y chi) + O(1/Lam), Phi_Y = chi f0'(Y chi) + O(1/Lam),           *)
(* u = -Y zl + O(1/Lam), u_Y = -zl + O(1/Lam), zl = Zs / (2 L), and uniform *)
(* bounds for Phi_eta, Phi_(eta Y), u_eta, u_(eta Y).                       *)
(* ========================================================================= *)

let p410b_zl = new_definition
 `p410b_zl h j0 (Pi0:real->real) eta = p410_Zs h j0 Pi0 eta / (&2 * ns_Lh h eta)`;;

let NS_T46P410B_REF_SMOOTH = prove
 (`!h j0 sg (Pi0:real->real) O.
     &0 < sg /\ &0 <= h /\ h < &1 / &8 /\ open O /\ smooth_map_on O (lift o Pi0 o drop)
     ==> smooth_map_on (:real^2) (\w:real^2. lift(p410_f0(w$1 * p410_chi h j0 sg (w$2)))) /\
         open {w:real^2 | lift(w$2) IN O /\ abs(w$2) < &2} /\
         smooth_map_on {w:real^2 | lift(w$2) IN O /\ abs(w$2) < &2}
                       (\w:real^2. lift(w$1 * p410b_zl h j0 Pi0 (w$2))) /\
         (!w:real^2. abs(w$2) < &2 ==> &0 < ns_Lh h (w$2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w:real^2. abs(w$2) < &2 ==> &0 < ns_Lh h (w$2)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Lh] THEN
    SUBGOAL_THEN `(w:real^2)$2 pow 2 <= &4` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x pow 2 <= &2 pow 2 ==> x pow 2 <= &4`) THEN
      REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN
      SUBGOAL_THEN `h * (w:real^2)$2 pow 2 <= h * &4` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `open {w:real^2 | lift(w$2) IN O /\ abs(w$2) < &2}` ASSUME_TAC THENL
   [SUBGOAL_THEN `{w:real^2 | lift(w$2) IN O /\ abs(w$2) < &2} =
                  {w:real^2 | lift(w$2) IN O} INTER {w:real^2 | w$2 < &2} INTER
                  {w:real^2 | w$2 > --(&2)}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN GEN_TAC THEN
      MATCH_MP_TAC(TAUT `(b <=> c) ==> (a /\ b <=> a /\ c)`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT] THEN
    MP_TAC(ISPECL [`Pi0:real->real`; `O:real^1->bool`] NS_T46P410_LIFT_COMP_SMOOTH) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\w:real^2. lift(p410_f0(w$1 * p410_chi h j0 sg (w$2)))) =
                  (\w. lift(p410b_fk 0 (drop((\w:real^2. lift(w$1 * p410_chi h j0 sg (w$2))) w))))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; NS_T46P410B_F0_FK]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPOSE_1D THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_T46P410B_FK_SMOOTH] THEN
    MATCH_MP_TAC NS_T46P410_SL_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410_SL_COORD THEN REWRITE_TAC[OPEN_UNIV]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410B_W2_SMOOTH THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV; ETA_AX] THEN
    MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`] NS_T46P410B_ZETA_SMOOTH) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410_SL_COORD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[p410b_zl] THEN MATCH_MP_TAC NS_T46P410_SL_DIV THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_W2_SMOOTH THEN EXISTS_TAC `O:real^1->bool` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; NS_T46P410B_ZS_SMOOTH; ETA_AX];
    MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN
    REWRITE_TAC[ns_Lh] THEN MATCH_MP_TAC NS_T46P410_SL_SUB THEN
    ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN
    MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN
    MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN
    MATCH_MP_TAC NS_T46P410_SL_POW THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46P410_SL_COORD THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(&2 * x = &0)`) THEN ASM_SIMP_TAC[]]);;

let NS_T46P410B_B13 = prove
 (`!h (Pi0:real->real) j0 sg O.
     &0 < sg /\ &0 <= h /\ h < &1 / &8 /\ open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
     smooth_map_on O (lift o Pi0 o drop)
     ==> ?M. &0 < M /\
             !Lam C (Cf:num list->real) (Phi:real^2->real^1) (u:real^2->real^1).
               &0 < Lam /\ p410_natprof h Pi0 j0 sg Lam C Cf Phi u
               ==> !Y eta. &0 <= Y /\ Y <= &41 / &10 /\ abs eta <= &1
                     ==> abs(ns_pv Phi Y eta - p410_f0(Y * p410_chi h j0 sg eta)) <= Cf [] / Lam /\
                         abs(ns_pX Phi Y eta -
                             p410_chi h j0 sg eta * p410b_fk 1 (Y * p410_chi h j0 sg eta))
                           <= Cf [1] / Lam /\
                         abs(ns_peta Phi Y eta) <= M + Cf [2] / Lam /\
                         abs(drop(iterated_partial [2;1] Phi (vector[Y;eta]))) <= M + Cf [2;1] / Lam /\
                         abs(ns_pv u Y eta + Y * p410b_zl h j0 Pi0 eta) <= Cf [] / Lam /\
                         abs(ns_pX u Y eta + p410b_zl h j0 Pi0 eta) <= Cf [1] / Lam /\
                         abs(ns_peta u Y eta) <= M + Cf [2] / Lam /\
                         abs(drop(iterated_partial [2;1] u (vector[Y;eta]))) <= M + Cf [2;1] / Lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Pi0:real->real`; `O:real^1->bool`]
               NS_T46P410B_REF_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `S0 = {w:real^2 | lift(w$2) IN O /\ abs(w$2) < &2}` THEN
  ABBREV_TAC `F0m = \w:real^2. lift(p410_f0(w$1 * p410_chi h j0 sg (w$2)))` THEN
  ABBREV_TAC `U0m = \w:real^2. lift(w$1 * p410b_zl h j0 Pi0 (w$2))` THEN
  SUBGOAL_THEN `ns_bp_cstrip (&0) (&41 / &10) SUBSET S0` ASSUME_TAC THENL
   [EXPAND_TAC "S0" THEN REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?B1 B2 B3 B4.
     !x. x IN ns_bp_cstrip (&0) (&41 / &10)
         ==> norm(iterated_partial [2] (F0m:real^2->real^1) x) <= B1 /\
             norm(iterated_partial [2;1] F0m x) <= B2 /\
             norm(iterated_partial [2] (U0m:real^2->real^1) x) <= B3 /\
             norm(iterated_partial [2;1] U0m x) <= B4`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`F0m:real^2->real^1`; `(:real^2)`; `ns_bp_cstrip (&0) (&41 / &10)`; `[2]`]
                  NS_T46L49X_ITERATED_PARTIAL_BOUNDED) THEN
    MP_TAC(ISPECL [`F0m:real^2->real^1`; `(:real^2)`; `ns_bp_cstrip (&0) (&41 / &10)`; `[2;1]`]
                  NS_T46L49X_ITERATED_PARTIAL_BOUNDED) THEN
    MP_TAC(ISPECL [`U0m:real^2->real^1`; `S0:real^2->bool`; `ns_bp_cstrip (&0) (&41 / &10)`; `[2]`]
                  NS_T46L49X_ITERATED_PARTIAL_BOUNDED) THEN
    MP_TAC(ISPECL [`U0m:real^2->real^1`; `S0:real^2->bool`; `ns_bp_cstrip (&0) (&41 / &10)`; `[2;1]`]
                  NS_T46L49X_ITERATED_PARTIAL_BOUNDED) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_T46P410_CSTRIP_COMPACT] THEN
    DISCH_THEN(X_CHOOSE_TAC `b4:real`) THEN DISCH_THEN(X_CHOOSE_TAC `b3:real`) THEN
    DISCH_THEN(X_CHOOSE_TAC `b2:real`) THEN DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
    MAP_EVERY EXISTS_TAC [`b1:real`; `b2:real`; `b3:real`; `b4:real`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `&1 + abs B1 + abs B2 + abs B3 + abs B4` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Lam:real`; `C:real`; `Cf:num list->real`; `Phi:real^2->real^1`;
                       `u:real^2->real^1`] THEN
  REWRITE_TAC[p410_natprof] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`Y:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[Y;eta]:real^2 IN ns_bp_cstrip (&0) (&41 / &10)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NS_T46P410_IN_CSTRIP]; ALL_TAC] THEN
  SUBGOAL_THEN `open (V INTER S0:real^2->bool) /\ vector[Y;eta]:real^2 IN V INTER S0 /\
                smooth_map_on (V INTER S0) (Phi:real^2->real^1) /\
                smooth_map_on (V INTER S0) (u:real^2->real^1) /\
                smooth_map_on (V INTER S0) (F0m:real^2->real^1) /\
                smooth_map_on (V INTER S0) (U0m:real^2->real^1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `ns_bp_cstrip (&0) (&41 / &10) SUBSET V` THEN
      UNDISCH_TAC `ns_bp_cstrip (&0) (&41 / &10) SUBSET S0` THEN
      UNDISCH_TAC `vector[Y;eta]:real^2 IN ns_bp_cstrip (&0) (&41 / &10)` THEN
      REWRITE_TAC[SUBSET; IN_INTER] THEN MESON_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THENL
     [EXISTS_TAC `V:real^2->bool`; EXISTS_TAC `V:real^2->bool`;
      EXISTS_TAC `(:real^2)`; EXISTS_TAC `S0:real^2->bool`] THEN
    ASM_REWRITE_TAC[INTER_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  MAP_EVERY (fun (l,f,g,th) ->
      MP_TAC(ISPECL [l; `V INTER S0:real^2->bool`; f; g] th) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `vector[Y;eta]:real^2`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`[]:num list`,`Phi:real^2->real^1`,`F0m:real^2->real^1`,TEXT_ITERATED_PARTIAL_SUB_OPEN;
    `[1]`,`Phi:real^2->real^1`,`F0m:real^2->real^1`,TEXT_ITERATED_PARTIAL_SUB_OPEN;
    `[2]`,`Phi:real^2->real^1`,`F0m:real^2->real^1`,TEXT_ITERATED_PARTIAL_SUB_OPEN;
    `[2;1]`,`Phi:real^2->real^1`,`F0m:real^2->real^1`,TEXT_ITERATED_PARTIAL_SUB_OPEN;
    `[]:num list`,`u:real^2->real^1`,`U0m:real^2->real^1`,NS_JET_ITERATED_PARTIAL_ADD;
    `[1]`,`u:real^2->real^1`,`U0m:real^2->real^1`,NS_JET_ITERATED_PARTIAL_ADD;
    `[2]`,`u:real^2->real^1`,`U0m:real^2->real^1`,NS_JET_ITERATED_PARTIAL_ADD;
    `[2;1]`,`u:real^2->real^1`,`U0m:real^2->real^1`,NS_JET_ITERATED_PARTIAL_ADD] THEN
  FIRST_X_ASSUM((fun th -> MAP_EVERY (fun l -> MP_TAC(SPECL [l; `Y:real`; `eta:real`] th))
                   [`[]:num list`; `[1]`; `[2]`; `[2;1]`]) o check (fun th ->
    can (find_term ((=) `Cf:num list->real`)) (concl th))) THEN
  ASM_REWRITE_TAC[ALL] THEN
  SUBGOAL_THEN `(\w:real^2. Phi w - lift(p410_f0(w$1 * p410_chi h j0 sg (w$2)))) =
                (\x. Phi x - (F0m:real^2->real^1) x) /\
                (\w:real^2. u w + lift(w$1 * p410_Zs h j0 Pi0 (w$2) / (&2 * ns_Lh h (w$2)))) =
                (\x. u x + (U0m:real^2->real^1) x)` (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "F0m" THEN EXPAND_TAC "U0m" THEN REWRITE_TAC[p410b_zl]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `drop(iterated_partial [] (F0m:real^2->real^1) (vector[Y;eta])) =
                p410_f0(Y * p410_chi h j0 sg eta) /\
                drop(iterated_partial [] (U0m:real^2->real^1) (vector[Y;eta])) =
                Y * p410b_zl h j0 Pi0 eta /\
                drop(iterated_partial [1] (F0m:real^2->real^1) (vector[Y;eta])) =
                p410_chi h j0 sg eta * p410b_fk 1 (Y * p410_chi h j0 sg eta) /\
                drop(iterated_partial [1] (U0m:real^2->real^1) (vector[Y;eta])) =
                p410b_zl h j0 Pi0 eta`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[iterated_partial] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "F0m" THEN REWRITE_TAC[LIFT_DROP; VECTOR_2];
      EXPAND_TAC "U0m" THEN REWRITE_TAC[LIFT_DROP; VECTOR_2];
      REWRITE_TAC[GSYM ns_pX] THEN MATCH_MP_TAC NS_T46P410B_PX_BY_LINE THEN
      EXISTS_TAC `(:real^2)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
      EXPAND_TAC "F0m" THEN REWRITE_TAC[ns_pv; LIFT_DROP; VECTOR_2; NS_T46P410B_F0_FK] THEN
      SUBGOAL_THEN `(\t. p410b_fk 0 (t * p410_chi h j0 sg eta)) =
                    p410b_fk 0 o (\t. t * p410_chi h j0 sg eta)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      SUBGOAL_THEN `p410_chi h j0 sg eta * p410b_fk 1 (Y * p410_chi h j0 sg eta) =
                    p410b_fk 1 (Y * p410_chi h j0 sg eta) * p410_chi h j0 sg eta` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `((\t. t * p410_chi h j0 sg eta) has_real_derivative &1 * p410_chi h j0 sg eta)
                      (atreal Y)` MP_TAC THENL
         [MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_ATREAL THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
          REWRITE_TAC[REAL_MUL_LID]];
        BETA_TAC THEN MP_TAC(SPECL [`0`; `Y * p410_chi h j0 sg eta`] NS_T46P410B_FK_DERIV) THEN
        REWRITE_TAC[ADD_CLAUSES] THEN SIMP_TAC[]];
      REWRITE_TAC[GSYM ns_pX] THEN MATCH_MP_TAC NS_T46P410B_PX_BY_LINE THEN
      EXISTS_TAC `S0:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `vector[Y;eta]:real^2 IN V INTER S0` THEN REWRITE_TAC[IN_INTER] THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "U0m" THEN REWRITE_TAC[ns_pv; LIFT_DROP; VECTOR_2] THEN
      SUBGOAL_THEN `((\t. t * p410b_zl h j0 Pi0 eta) has_real_derivative &1 * p410b_zl h j0 Pi0 eta)
                    (atreal Y)` MP_TAC THENL
       [MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_ATREAL THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
        REWRITE_TAC[REAL_MUL_LID]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vector[Y;eta]:real^2` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `B1:real`)) (concl th))) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NORM_REAL; GSYM drop] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_pv Phi Y eta = drop(iterated_partial [] (Phi:real^2->real^1) (vector[Y;eta])) /\
                ns_pX Phi Y eta = drop(iterated_partial [1] (Phi:real^2->real^1) (vector[Y;eta])) /\
                ns_peta Phi Y eta = drop(iterated_partial [2] (Phi:real^2->real^1) (vector[Y;eta])) /\
                ns_pv u Y eta = drop(iterated_partial [] (u:real^2->real^1) (vector[Y;eta])) /\
                ns_pX u Y eta = drop(iterated_partial [1] (u:real^2->real^1) (vector[Y;eta])) /\
                ns_peta u Y eta = drop(iterated_partial [2] (u:real^2->real^1) (vector[Y;eta]))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ns_pv; ns_pX; ns_peta; iterated_partial]; ALL_TAC] THEN
  ASM_REWRITE_TAC[DROP_SUB; DROP_ADD] THEN
  REPEAT STRIP_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC(REAL_ARITH `!y. abs(x - y) <= c /\ abs y <= B1
                             ==> abs x <= (&1 + abs B1 + abs B2 + abs B3 + abs B4) + c`) THEN
    EXISTS_TAC `drop(iterated_partial [2] (F0m:real^2->real^1) (vector[Y;eta]))`;
    MATCH_MP_TAC(REAL_ARITH `!y. abs(x - y) <= c /\ abs y <= B2
                             ==> abs x <= (&1 + abs B1 + abs B2 + abs B3 + abs B4) + c`) THEN
    EXISTS_TAC `drop(iterated_partial [2;1] (F0m:real^2->real^1) (vector[Y;eta]))`;
    MATCH_MP_TAC(REAL_ARITH `!y. abs(x + y) <= c /\ abs y <= B3
                             ==> abs x <= (&1 + abs B1 + abs B2 + abs B3 + abs B4) + c`) THEN
    EXISTS_TAC `drop(iterated_partial [2] (U0m:real^2->real^1) (vector[Y;eta]))`;
    MATCH_MP_TAC(REAL_ARITH `!y. abs(x + y) <= c /\ abs y <= B4
                             ==> abs x <= (&1 + abs B1 + abs B2 + abs B3 + abs B4) + c`) THEN
    EXISTS_TAC `drop(iterated_partial [2;1] (U0m:real^2->real^1) (vector[Y;eta]))`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f13: pointwise algebra of the sources.  The gradient term       *)
(* -Hc (log F)_eta >= (1 - 2 ep) Lam L chi - errors (two AM-GM steps), the  *)
(* model value -W* = 3 - 8 h eta^2 + (1 - 2 h) j0 eta of -W, and the axial  *)
(* source Sn = Zs + O(delta) for fields delta-close to the axis data.       *)
(* ========================================================================= *)

let NS_T46P410B_AMGM = prove
 (`!a b c. &0 < c ==> abs(a * b) <= c * a pow 2 + b pow 2 / (&4 * c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c * a pow 2 + b pow 2 / (&4 * c) - abs(a * b) =
                (&2 * c * abs a - abs b) pow 2 / (&4 * c)` MP_TAC THENL
   [SUBGOAL_THEN `a pow 2 = abs a pow 2 /\ b pow 2 = abs b pow 2` (fun th -> ONCE_REWRITE_TAC[th]) THENL
     [REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&2 * c * abs a - abs b) pow 2 / (&4 * c)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_T46P410B_DIV_MONO2 = prove
 (`!a b c d. &0 <= a /\ a <= b /\ &0 < d /\ d <= c ==> a / c <= b / d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `a / d` THEN CONJ_TAC THENL
   [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ]]);;

let NS_T46P410B_SQ_LE = prove
 (`!x y. abs x <= y ==> x pow 2 <= y pow 2`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `x pow 2 = abs x pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_T46P410B_ABS_CMUL = prove
 (`!c x. &0 <= c ==> abs(c * x) = c * abs x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[REAL_ABS_REFL]);;

let NS_T46P410B_GRAD_ALG = prove
 (`!Hs D Lam L sg q Q H0 ep dlt.
     &0 < sg /\ &0 < Lam /\ &0 < L /\ &0 < ep /\ abs D <= dlt /\ abs q <= Q /\ abs Hs <= H0
     ==> (&1 - &2 * ep) * (Lam * L * Hs pow 2 / (Hs pow 2 + sg pow 2)) -
         Lam * L * dlt pow 2 / (&4 * ep * sg pow 2) -
         Q pow 2 * (H0 pow 2 + sg pow 2) / (&4 * ep * Lam * L) - dlt * Q
         <= --(Hs + D) * (Lam * (--(L * Hs) / (Hs pow 2 + sg pow 2)) + q)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S = Hs pow 2 + sg pow 2` THEN
  SUBGOAL_THEN `sg pow 2 <= S /\ &0 < S /\ S <= H0 pow 2 + sg pow 2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    SUBGOAL_THEN `&0 < sg pow 2 /\ Hs pow 2 <= H0 pow 2` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT; NS_T46P410B_SQ_LE];
      MP_TAC(SPEC `Hs:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `A = Lam * L * Hs pow 2 / S` THEN
  SUBGOAL_THEN `--(Hs + D) * (Lam * (--(L * Hs) / S) + q) =
                A + (Lam * L / S) * (Hs * D) - Hs * q - D * q` SUBST1_TAC THENL
   [EXPAND_TAC "A" THEN UNDISCH_TAC `&0 < S` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Lam * L / S` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `abs((Lam * L / S) * (Hs * D)) <= ep * A + Lam * L * dlt pow 2 / (&4 * ep * sg pow 2)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `abs((Lam * L / S) * (Hs * D)) = (Lam * L / S) * abs(Hs * D)` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_ABS_CMUL THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(Lam * L / S) * (ep * Hs pow 2 + D pow 2 / (&4 * ep))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; NS_T46P410B_AMGM]; ALL_TAC] THEN
    EXPAND_TAC "A" THEN
    SUBGOAL_THEN `(Lam * L / S) * (ep * Hs pow 2 + D pow 2 / (&4 * ep)) =
                  ep * (Lam * L * Hs pow 2 / S) + (Lam * L) * D pow 2 / (&4 * ep * S)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < S` THEN UNDISCH_TAC `&0 < ep` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> a + x <= a + y`) THEN
    SUBGOAL_THEN `Lam * L * dlt pow 2 / (&4 * ep * sg pow 2) = (Lam * L) * dlt pow 2 / (&4 * ep * sg pow 2)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410B_DIV_MONO2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[NS_T46P410B_SQ_LE];
      MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT]];
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(Hs * q) <= ep * A + Q pow 2 * (H0 pow 2 + sg pow 2) / (&4 * ep * Lam * L)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < ep * Lam * L` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `abs(Hs * q) = abs(Hs * (q * S)) / S` SUBST1_TAC THENL
     [SUBGOAL_THEN `Hs * q = (Hs * (q * S)) / S` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
      THENL [UNDISCH_TAC `&0 < S` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      REWRITE_TAC[REAL_ABS_DIV] THEN AP_TERM_TAC THEN ASM_SIMP_TAC[REAL_ABS_REFL; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MP_TAC(SPECL [`Hs:real`; `(q:real) * S`; `(ep:real) * Lam * L`] NS_T46P410B_AMGM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    EXPAND_TAC "A" THEN
    SUBGOAL_THEN `(ep * (Lam * L * Hs pow 2 / S) + Q pow 2 * (H0 pow 2 + sg pow 2) / (&4 * ep * Lam * L)) * S =
                  (ep * Lam * L) * Hs pow 2 + (Q pow 2 * (H0 pow 2 + sg pow 2) * S) / (&4 * (ep * Lam * L))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < S` THEN UNDISCH_TAC `&0 < ep * Lam * L` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> a + x <= a + y`) THEN
    MATCH_MP_TAC NS_T46P410B_DIV_MONO2 THEN REWRITE_TAC[REAL_LE_POW_2; REAL_LE_REFL] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN
    SUBGOAL_THEN `q pow 2 <= Q pow 2` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_T46P410B_SQ_LE]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Q pow 2 * S pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN `Q pow 2 * (H0 pow 2 + sg pow 2) * S = Q pow 2 * ((H0 pow 2 + sg pow 2) * S) /\
                  S pow 2 = S * S` (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(D * q) <= dlt * Q` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= A` MP_TAC THENL
   [EXPAND_TAC "A" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `abs`)) (concl th) &&
         (can (find_term ((=) `A:real`)) (concl th) || can (find_term ((=) `dlt * Q`)) (concl th))))) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The model value of W and the source Sq for fields close to the axis data. *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_WSTAR = prove
 (`!h j0 eta. &0 < h /\ h < &1 / &100 /\ &0 < j0 /\ j0 <= &1 / &20 /\ abs eta <= &1
     ==> &287 / &100 <= --(&1 - &2 * (&1 / &2 - h) * eta * p410_Us j0 eta - ns_dd eta * &4) /\
         --(&1 - &2 * (&1 / &2 - h) * eta * p410_Us j0 eta - ns_dd eta * &4) <= &306 / &100`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `--(&1 - &2 * (&1 / &2 - h) * eta * p410_Us j0 eta - ns_dd eta * &4) =
                &3 - &8 * h * eta pow 2 + (&1 - &2 * h) * j0 * eta` SUBST1_TAC THENL
   [REWRITE_TAC[p410_Us; ns_dd] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `eta pow 2 <= &1 /\ &0 <= eta pow 2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC(REAL_ARITH `x pow 2 <= &1 pow 2 ==> x pow 2 <= &1`) THEN
    MATCH_MP_TAC NS_T46P410B_SQ_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h * eta pow 2 /\ h * eta pow 2 <= h` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `h * x <= h * &1 ==> h * x <= h`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&1 - &2 * h) * j0 * eta) <= j0` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &1 * j0 * &1 ==> x <= j0`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN SIMP_TAC[REAL_ABS_POS; REAL_LE_MUL] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let NS_T46P410B_ABS_MUL_LE = prove
 (`!x y a b. abs x <= a /\ abs y <= b ==> abs(x * y) <= a * b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_T46P410B_ETA_FACTS = prove
 (`!h j0 eta. &0 < h /\ h < &1 / &100 /\ &0 < j0 /\ j0 <= &1 / &20 /\ abs eta <= &1
     ==> &0 <= ns_dd eta /\ ns_dd eta <= &1 /\ &49 / &50 <= ns_Lh h eta /\ ns_Lh h eta <= &1 /\
         abs(p410_Us j0 eta) <= &81 / &20 /\ abs(p410_Hs h j0 eta) <= &5 /\
         abs((&1 / &2 - h) * eta) <= &1 / &2 /\ abs eta <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `eta pow 2 <= &1 /\ &0 <= eta pow 2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC(REAL_ARITH `x pow 2 <= &1 pow 2 ==> x pow 2 <= &1`) THEN
    MATCH_MP_TAC NS_T46P410B_SQ_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h * eta pow 2 /\ h * eta pow 2 <= h` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `h * x <= h * &1 ==> h * x <= h`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&1 / &2 - h) * eta) <= &1 / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &1 / &2 * &1 ==> x <= &1 / &2`) THEN
    MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(p410_Us j0 eta) <= &81 / &20` ASSUME_TAC THENL
   [REWRITE_TAC[p410_Us] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_dd; ns_Lh] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
  REWRITE_TAC[p410_Hs] THEN
  SUBGOAL_THEN `abs(ns_dd eta * p410_Us j0 eta) <= &1 * &81 / &20` MP_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[ns_dd] THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_T46P410B_SQ_ALG = prove
 (`!h j0 sg Lam eta u avU avUe lv r q dU Q.
     &0 < h /\ h < &1 / &100 /\ &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\ &0 < Lam /\
     abs eta <= &1 /\ abs(u - p410_Us j0 eta) <= dU /\ abs(avU - p410_Us j0 eta) <= dU /\
     abs(avUe - &4) <= dU /\ dU <= &1 / &100 /\
     r = Lam * p410_zeta h j0 sg eta + q /\ abs q <= Q
     ==> &14 / &5 <= --(&1 - &2 * (&1 / &2 - h) * eta * avU - ns_dd eta * avUe) /\
         --(&1 - &2 * (&1 / &2 - h) * eta * avU - ns_dd eta * avUe) <= &31 / &10 /\
         --(&1 - &2 * (&1 / &2 - h) * eta * avU - ns_dd eta * avUe) * lv - &1 / &10 +
         &19 / &20 * (Lam * ns_Lh h eta * p410_chi h j0 sg eta) -
         (Lam * ns_Lh h eta * dU pow 2 / (&1 / &10 * sg pow 2) +
          Q pow 2 * (&5 pow 2 + sg pow 2) / (&1 / &10 * Lam * ns_Lh h eta) + dU * Q)
         <= --((&1 - &2 * (&1 / &2 - h) * eta * avU - ns_dd eta * avUe) * lv) -
            h * (&1 - &2 * eta * u) -
            ((&1 / &2 - h) * eta + ns_dd eta * u) * r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `eta:real`] NS_T46P410B_ETA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `eta:real`] NS_T46P410B_WSTAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs((&1 - &2 * (&1 / &2 - h) * eta * avU - ns_dd eta * avUe) -
                    (&1 - &2 * (&1 / &2 - h) * eta * p410_Us j0 eta - ns_dd eta * &4)) <= &2 * dU`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(&1 - &2 * (&1 / &2 - h) * eta * avU - ns_dd eta * avUe) -
                  (&1 - &2 * (&1 / &2 - h) * eta * p410_Us j0 eta - ns_dd eta * &4) =
                  --(&2 * ((&1 / &2 - h) * eta) * (avU - p410_Us j0 eta)) -
                  ns_dd eta * (avUe - &4)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs(&2 * ((&1 / &2 - h) * eta) * (avU - p410_Us j0 eta)) <= &2 * (&1 / &2 * dU) /\
                  abs(ns_dd eta * (avUe - &4)) <= &1 * dU` MP_TAC THENL
     [CONJ_TAC THEN REPEAT(MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(h * (&1 - &2 * eta * u)) <= &1 / &10` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &1 / &100 * &10 ==> x <= &1 / &10`) THEN
    MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs(eta * u) <= &1 * (&81 / &20 + &1 / &100)` MP_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p410_Hs h j0 eta`; `ns_dd eta * (u - p410_Us j0 eta)`; `Lam:real`; `ns_Lh h eta`;
                `sg:real`; `q:real`; `Q:real`; `&5`; `&1 / &40`; `dU:real`] NS_T46P410B_GRAD_ALG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &1 * dU ==> x <= dU`) THEN
    MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((&1 / &2 - h) * eta + ns_dd eta * u) = p410_Hs h j0 eta + ns_dd eta * (u - p410_Us j0 eta)`
  SUBST1_TAC THENL [REWRITE_TAC[p410_Hs] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[p410_zeta; p410_chi] THEN
  REWRITE_TAC[REAL_ARITH `&1 - &2 * &1 / &40 = &19 / &20`;
              REAL_ARITH `!x. &4 * &1 / &40 * x = &1 / &10 * x`] THEN
  STRIP_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `WW = &1 - &2 * (&1 / &2 - h) * eta * avU - ns_dd eta * avUe` THEN
  POP_ASSUM(K ALL_TAC) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN ABBREV_TAC `GG = Lam * ns_Lh h eta * p410_Hs h j0 eta pow 2 / (p410_Hs h j0 eta pow 2 + sg pow 2)` THEN
  REAL_ARITH_TAC);;

let NS_T46P410B_SN_ALG = prove
 (`!h j0 (Pi0:real->real) eta W xux u ue p pe xpx dU.
     &0 < h /\ h < &1 / &100 /\ &0 < j0 /\ j0 <= &1 / &20 /\ abs eta <= &1 /\
     abs W <= &4 /\ abs xux <= dU /\ abs(u - p410_Us j0 eta) <= dU /\ abs(ue - &4) <= dU /\
     abs(p - Pi0 eta) <= dU /\ abs(pe - real_derivative Pi0 eta) <= dU /\ abs xpx <= dU /\
     &0 <= dU /\ dU <= &1
     ==> abs((--(W * xux) - (&1 / &2 + h) * (&1 - &2 * eta * u) * u -
              ((&1 / &2 - h) * eta + ns_dd eta * u) * ue - ns_dd eta * pe +
              &4 * (&1 / &2 + h) * eta * p + &2 * eta * xpx) -
             p410_Zs h j0 Pi0 eta) <= &45 * dU`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `eta:real`] NS_T46P410B_ETA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Us = p410_Us j0 eta` THEN ABBREV_TAC `Hs = p410_Hs h j0 eta` THEN
  SUBGOAL_THEN `Hs = (&1 / &2 - h) * eta + ns_dd eta * Us` ASSUME_TAC THENL
   [EXPAND_TAC "Hs" THEN EXPAND_TAC "Us" THEN REWRITE_TAC[p410_Hs]; ALL_TAC] THEN
  SUBGOAL_THEN `p410_Zs h j0 Pi0 eta =
                --((&1 / &2 + h) * (&1 - &2 * eta * Us) * Us) - Hs * &4 -
                ns_dd eta * real_derivative Pi0 eta + &4 * (&1 / &2 + h) * eta * Pi0 eta`
  SUBST1_TAC THENL
   [EXPAND_TAC "Hs" THEN EXPAND_TAC "Us" THEN REWRITE_TAC[p410_Zs]; ALL_TAC] THEN
  ABBREV_TAC `e1 = u - Us` THEN ABBREV_TAC `e2 = ue - &4` THEN
  SUBGOAL_THEN `u = Us + e1 /\ ue = &4 + e2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `dd = ns_dd eta` THEN
  SUBGOAL_THEN
   `(--(W * xux) - (&1 / &2 + h) * (&1 - &2 * eta * u) * u -
     ((&1 / &2 - h) * eta + dd * u) * ue - dd * pe +
     &4 * (&1 / &2 + h) * eta * p + &2 * eta * xpx) -
    (--((&1 / &2 + h) * (&1 - &2 * eta * Us) * Us) - Hs * &4 -
     dd * real_derivative Pi0 eta + &4 * (&1 / &2 + h) * eta * Pi0 eta) =
    --(W * xux) - (&1 / &2 + h) * e1 * (&1 - &2 * eta * (&2 * Us + e1)) -
    (&4 * dd * e1 + Hs * e2 + dd * e1 * e2) - dd * (pe - real_derivative Pi0 eta) +
    &4 * (&1 / &2 + h) * eta * (p - Pi0 eta) + &2 * eta * xpx`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(W * xux) <= &4 * dU /\
                abs((&1 / &2 + h) * e1 * (&1 - &2 * eta * (&2 * Us + e1))) <= &1 * (dU * &20) /\
                abs(&4 * dd * e1) <= &4 * (&1 * dU) /\ abs(Hs * e2) <= &5 * dU /\
                abs(dd * e1 * e2) <= &1 * (dU * &1) /\
                abs(dd * (pe - real_derivative Pi0 eta)) <= &1 * dU /\
                abs(&4 * (&1 / &2 + h) * eta * (p - Pi0 eta)) <= &4 * (&1 * (&1 * dU)) /\
                abs(&2 * eta * xpx) <= &2 * (&1 * dU)` MP_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN CONJ_TAC) THEN
    TRY ASM_REAL_ARITH_TAC THEN
    SUBGOAL_THEN `abs(eta * (&2 * Us + e1)) <= &1 * (&81 / &10 + &1)` MP_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f14: chain rule for scaled profiles w -> c(eta) f(Lam X, eta),   *)
(* the second partials of the natural profile, and bounds of the data       *)
(* (Zs, zl, Pi0 and derivatives) on [-1,1].                                 *)
(* ========================================================================= *)

let NS_T46P410B_PD_W2 = prove
 (`!(g:real->real) g' (w:real^2).
     (g has_real_derivative g') (atreal (w$2))
     ==> partial_derivative 1 (\w:real^2. lift(g(w$2))) w = vec 0 /\
         partial_derivative 2 (\w:real^2. lift(g(w$2))) w = lift g'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `((\w:real^2. lift(g(w$2))) has_derivative (\v:real^2. g' % lift(v$2))) (at w)`
  MP_TAC THENL
   [SUBGOAL_THEN `(\w:real^2. lift(g(w$2))) = (lift o g o drop) o (\w:real^2. lift(w$2))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    SUBGOAL_THEN `(\v:real^2. g' % lift(v$2)) = (\x:real^1. g' % x) o (\v:real^2. lift(v$2))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
      REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP; DROP_VEC] THEN REAL_ARITH_TAC);;

let NS_T46P410B_SC_PD = prove
 (`!(f:real^2->real^1) Lam s t (w:real^2).
     open s /\ open t /\ smooth_map_on t f /\
     (!w:real^2. w IN s ==> vector[Lam * w$1; w$2]:real^2 IN t) /\ w IN s
     ==> smooth_map_on s (\w:real^2. f(vector[Lam * w$1; w$2])) /\
         partial_derivative 1 (\w:real^2. f(vector[Lam * w$1; w$2])) w =
         Lam % partial_derivative 1 f (vector[Lam * w$1; w$2]) /\
         partial_derivative 2 (\w:real^2. f(vector[Lam * w$1; w$2])) w =
         partial_derivative 2 f (vector[Lam * w$1; w$2])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on s (\w:real^2. lift(Lam * w$1)) /\ smooth_map_on s (\w:real^2. lift(w$2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN
      MATCH_MP_TAC NS_T46P410_SL_COORD THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410_SL_COORD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `t:real^2->bool`; `\w:real^2. lift(Lam * w$1)`;
                 `\w:real^2. lift(w$2)`; `f:real^2->real^1`] NS_T46L49X_PARTIAL_COMPOSE2) THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `t:real^2->bool`; `\w:real^2. lift(Lam * w$1)`;
                 `\w:real^2. lift(w$2)`; `f:real^2->real^1`] NS_T46L49X_SMOOTH_COMPOSE2) THEN
  REWRITE_TAC[LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`\x:real. Lam * x`; `Lam:real`; `w:real^2`] NS_T46P410B_PD_W1) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `((\x. Lam * x) has_real_derivative Lam * &1) (atreal ((w:real^2)$1))` MP_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
      REWRITE_TAC[REAL_MUL_RID]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `2`; `w:real^2`] NS_T46P410B_PD_COORD) THEN
  MP_TAC(SPECL [`2`; `2`; `w:real^2`] NS_T46P410B_PD_COORD) THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `w:real^2`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `partial_derivative 2 (f:real^2->real^1)`)) (concl th)));
    FIRST_X_ASSUM(MP_TAC o SPECL [`2`; `w:real^2`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `partial_derivative 2 (f:real^2->real^1)`)) (concl th)))] THEN
  ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC);;

let NS_T46P410B_NAT_PD21 = prove
 (`!h j0 sg Lam C (Phi:real^2->real^1) (u:real^2->real^1) V X eta.
     &0 < sg /\ &0 < Lam /\ open V /\ smooth_map_on V Phi /\ smooth_map_on V u /\
     vector[Lam * X; eta] IN V
     ==> ns_peta (partial_derivative 1 (p410_natF h j0 sg Lam C Phi)) X eta =
         Lam / C * (Lam * p410_zeta h j0 sg eta * p410_phis h j0 sg Lam eta *
                    ns_pX Phi (Lam * X) eta +
                    p410_phis h j0 sg Lam eta *
                    drop(iterated_partial [2;1] Phi (vector[Lam * X; eta]))) /\
         ns_peta (partial_derivative 1 (p410_natU j0 Lam u)) X eta =
         drop(iterated_partial [2;1] u (vector[Lam * X; eta]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `Phi:real^2->real^1`;
                `u:real^2->real^1`; `V:real^2->bool`] NS_T46P410B_NAT_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `W = {w:real^2 | vector[Lam * w$1; w$2]:real^2 IN V}` THEN
  SUBGOAL_THEN `vector[X;eta]:real^2 IN W` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (partial_derivative 1 (Phi:real^2->real^1)) /\
                smooth_map_on V (partial_derivative 1 (u:real^2->real^1))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!w:real^2. w IN W
       ==> partial_derivative 1 (p410_natF h j0 sg Lam C Phi) w =
           lift(Lam * p410_phis h j0 sg Lam (w$2) / C *
                drop(partial_derivative 1 Phi (vector[Lam * w$1; w$2])))) /\
    (!w:real^2. w IN W
       ==> partial_derivative 1 (p410_natU j0 Lam u) w =
           partial_derivative 1 u (vector[Lam * w$1; w$2]))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `Phi:real^2->real^1`;
                  `u:real^2->real^1`; `V:real^2->bool`; `(w:real^2)$1`; `(w:real^2)$2`]
                 NS_T46P410B_NAT_PD) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(w:real^2) IN W` THEN EXPAND_TAC "W" THEN
       REWRITE_TAC[IN_ELIM_THM];
       ALL_TAC]) THEN
    REWRITE_TAC[ns_pX; ns_pv; NS_T46P410_VECTOR2_ETA] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_peta] THEN
    SUBGOAL_THEN
     `partial_derivative 2 (partial_derivative 1 (p410_natF h j0 sg Lam C Phi)) (vector[X;eta]) =
      partial_derivative 2 (\w:real^2. lift(Lam * p410_phis h j0 sg Lam (w$2) / C *
                  drop(partial_derivative 1 Phi (vector[Lam * w$1; w$2])))) (vector[X;eta])`
    SUBST1_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `W:real^2->bool` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM ns_peta] THEN MATCH_MP_TAC NS_T46P410B_PETA_BY_LINE THEN
    EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `partial_derivative 1 (p410_natF h j0 sg Lam C Phi)` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
      ALL_TAC] THEN
    REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN
    MATCH_MP_TAC NS_T46P410B_HRD_EQ THEN
    EXISTS_TAC `\e. Lam / C * (p410_phis h j0 sg Lam e * ns_pv (partial_derivative 1 Phi) (Lam * X) e)` THEN
    EXISTS_TAC `Lam / C * (p410_phis h j0 sg Lam eta * ns_peta (partial_derivative 1 Phi) (Lam * X) eta +
                          (Lam * p410_zeta h j0 sg eta * p410_phis h j0 sg Lam eta) *
                          ns_pv (partial_derivative 1 Phi) (Lam * X) eta)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      MP_TAC(BETA_RULE(ISPECL [`p410_phis h j0 sg Lam`;
                     `Lam * p410_zeta h j0 sg eta * p410_phis h j0 sg Lam eta`;
                     `\e. ns_pv (partial_derivative 1 (Phi:real^2->real^1)) (Lam * X) e`;
                     `ns_peta (partial_derivative 1 (Phi:real^2->real^1)) (Lam * X) eta`; `eta:real`]
                    HAS_REAL_DERIVATIVE_MUL_ATREAL)) THEN
      ASM_SIMP_TAC[NS_T46P410B_PHIS_DERIV] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ns_pv; real_div] THEN REAL_ARITH_TAC;
      REWRITE_TAC[ns_pv; ns_peta; ns_pX; iterated_partial] THEN REWRITE_TAC[real_div] THEN
      REAL_ARITH_TAC];
    REWRITE_TAC[ns_peta] THEN
    SUBGOAL_THEN
     `partial_derivative 2 (partial_derivative 1 (p410_natU j0 Lam u)) (vector[X;eta]) =
      partial_derivative 2 (\w:real^2. partial_derivative 1 u (vector[Lam * w$1; w$2])) (vector[X;eta])`
    SUBST1_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `W:real^2->bool` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`partial_derivative 1 (u:real^2->real^1)`; `Lam:real`; `W:real^2->bool`;
                   `V:real^2->bool`; `vector[X;eta]:real^2`] NS_T46P410B_SC_PD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2; iterated_partial]]);;

let NS_T46P410B_DATA_BOUNDS = prove
 (`!h j0 sg (Pi0:real->real) O.
     &0 < sg /\ &0 <= h /\ h < &1 / &8 /\ open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
     smooth_map_on O (lift o Pi0 o drop)
     ==> ?Z. &1 <= Z /\
             !eta. abs eta <= &1
                   ==> abs(p410_Zs h j0 Pi0 eta) <= Z /\ abs(p410b_zl h j0 Pi0 eta) <= Z /\
                       abs(Pi0 eta) <= Z /\ abs(real_derivative Pi0 eta) <= Z /\
                       abs(ns_peta (\w:real^2. lift(p410_Zs h j0 Pi0 (w$2))) (&0) eta) <= Z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Pi0:real->real`; `O:real^1->bool`]
               NS_T46P410B_REF_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `S0 = {w:real^2 | lift(w$2) IN O /\ abs(w$2) < &2}` THEN
  SUBGOAL_THEN `ns_bp_cstrip (&0) (&0) SUBSET S0` ASSUME_TAC THENL
   [EXPAND_TAC "S0" THEN REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN S0 ==> lift(w$2) IN O` ASSUME_TAC THENL
   [EXPAND_TAC "S0" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `O:real^1->bool`] NS_T46P410B_RDERIV_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on S0 (\w:real^2. lift(p410_Zs h j0 Pi0 (w$2))) /\
    smooth_map_on S0 (\w:real^2. lift(Pi0(w$2))) /\
    smooth_map_on S0 (\w:real^2. lift(real_derivative Pi0 (w$2)))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46P410B_W2_SMOOTH THEN EXISTS_TAC `O:real^1->bool` THEN
    ASM_SIMP_TAC[NS_T46P410B_ZS_SMOOTH; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S0 (\w:real^2. lift(p410b_zl h j0 Pi0 (w$2)))` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_zl] THEN MATCH_MP_TAC NS_T46P410_SL_DIV THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN
      REWRITE_TAC[ns_Lh] THEN MATCH_MP_TAC NS_T46P410_SL_SUB THEN
      ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN
      MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN
      MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[NS_T46P410_SL_CONST] THEN
      MATCH_MP_TAC NS_T46P410_SL_POW THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46P410_SL_COORD THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "S0" THEN REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(&2 * x = &0)`) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY (fun (f,l) ->
      MP_TAC(ISPECL [f; `S0:real^2->bool`; `ns_bp_cstrip (&0) (&0)`; l]
                    NS_T46L49X_ITERATED_PARTIAL_BOUNDED))
   [`\w:real^2. lift(p410_Zs h j0 Pi0 (w$2))`,`[]:num list`;
    `\w:real^2. lift(p410b_zl h j0 Pi0 (w$2))`,`[]:num list`;
    `\w:real^2. lift(Pi0(w$2))`,`[]:num list`;
    `\w:real^2. lift(real_derivative Pi0 (w$2))`,`[]:num list`;
    `\w:real^2. lift(p410_Zs h j0 Pi0 (w$2))`,`[2]`] THEN
  ASM_REWRITE_TAC[NS_T46P410_CSTRIP_COMPACT; iterated_partial] THEN
  DISCH_THEN(X_CHOOSE_TAC `b5:real`) THEN DISCH_THEN(X_CHOOSE_TAC `b4:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b3:real`) THEN DISCH_THEN(X_CHOOSE_TAC `b2:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
  EXISTS_TAC `&1 + abs b1 + abs b2 + abs b3 + abs b4 + abs b5` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `vector[&0;eta]:real^2 IN ns_bp_cstrip (&0) (&0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NS_T46P410_IN_CSTRIP; REAL_LE_REFL]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `vector[&0;eta]:real^2` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `ns_bp_cstrip (&0) (&0)`)) (concl th) &&
    can (find_term (fun t -> try fst(dest_var t) = "b1" || fst(dest_var t) = "b2" ||
       fst(dest_var t) = "b3" || fst(dest_var t) = "b4" || fst(dest_var t) = "b5"
       with Failure _ -> false)) (concl th)))) THEN
  ASM_REWRITE_TAC[NORM_LIFT; VECTOR_2; ns_peta] THEN REWRITE_TAC[NORM_REAL; GSYM drop] THEN
  REPEAT DISCH_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410B_CHI_ZETA = prove
 (`!h j0 sg eta. &0 < sg /\ &0 <= h /\ h < &1 / &2 /\ abs eta <= &1
     ==> &0 <= p410_chi h j0 sg eta /\ p410_chi h j0 sg eta < &1 /\
         abs(p410_zeta h j0 sg eta) <= &1 / sg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `H = p410_Hs h j0 eta` THEN
  SUBGOAL_THEN `&0 < H pow 2 + sg pow 2 /\ &0 < sg pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT] THEN MP_TAC(SPEC `H:real` REAL_LE_POW_2) THEN
    MP_TAC(SPECL [`sg:real`; `2`] REAL_POW_LT) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p410_chi; p410_zeta] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NEG] THEN
    SUBGOAL_THEN `abs(H pow 2 + sg pow 2) = H pow 2 + sg pow 2` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_ABS_REFL; REAL_LT_IMP_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `abs(ns_Lh h eta * H) <= abs H` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN
      MATCH_MP_TAC(REAL_ARITH `x * y <= &1 * y ==> x * y <= y`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs H` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&1 / sg * (H pow 2 + sg pow 2) = (H pow 2 + sg pow 2) / sg` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < sg` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN `H pow 2 = abs H pow 2` SUBST1_TAC THENL [REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= abs H * sg` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `abs H - sg` REAL_LE_POW_2) THEN REAL_ARITH_TAC]);;

let NS_T46P410B_NAT_PT = prove
 (`!h (Pi0:real->real) j0 sg Lam (Cf:num list->real) (Phi:real^2->real^1) (u:real^2->real^1)
    M Z Y eta.
     &0 < h /\ h < &1 / &100 /\ &0 < sg /\ &0 < Lam /\ &1 <= M /\ &1 <= Z /\
     (abs(Cf []) + abs(Cf [1]) + abs(Cf [2]) + abs(Cf [2;1])) / Lam <= &1 / &5000 /\
     &0 <= Y /\ Y <= &41 / &10 /\ abs eta <= &1 /\
     abs(ns_pv Phi Y eta - p410_f0(Y * p410_chi h j0 sg eta)) <= Cf [] / Lam /\
     abs(ns_pX Phi Y eta - p410_chi h j0 sg eta * p410b_fk 1 (Y * p410_chi h j0 sg eta))
       <= Cf [1] / Lam /\
     abs(ns_peta Phi Y eta) <= M + Cf [2] / Lam /\
     abs(drop(iterated_partial [2;1] Phi (vector[Y;eta]))) <= M + Cf [2;1] / Lam /\
     abs(ns_pv u Y eta + Y * p410b_zl h j0 Pi0 eta) <= Cf [] / Lam /\
     abs(ns_pX u Y eta + p410b_zl h j0 Pi0 eta) <= Cf [1] / Lam /\
     abs(ns_peta u Y eta) <= M + Cf [2] / Lam /\
     abs(drop(iterated_partial [2;1] u (vector[Y;eta]))) <= M + Cf [2;1] / Lam /\
     abs(p410b_zl h j0 Pi0 eta) <= Z
     ==> &1 / &5 <= ns_pv Phi Y eta /\ ns_pv Phi Y eta <= &21 / &20 /\
         abs(ns_pX Phi Y eta) <= &1 / &2 /\
         --(&2 * Y * ns_pX Phi Y eta / ns_pv Phi Y eta) <=
           &11 * p410_chi h j0 sg eta + &1 / &100 /\
         --(&2 * Y * ns_pX Phi Y eta / ns_pv Phi Y eta) <= &12 /\
         abs(ns_peta Phi Y eta / ns_pv Phi Y eta) <= &5 * (M + &1) /\
         abs(drop(iterated_partial [2;1] Phi (vector[Y;eta]))) <= M + &1 /\
         abs(ns_pv u Y eta) <= &5 * Z /\ abs(ns_pX u Y eta) <= &2 * Z /\
         abs(ns_pX u Y eta + p410b_zl h j0 Pi0 eta) <= &1 / &5000 /\
         abs(ns_peta u Y eta) <= M + &1 /\
         abs(drop(iterated_partial [2;1] u (vector[Y;eta]))) <= M + &1 /\
         (Y = &4 /\ &99 / &100 <= p410_chi h j0 sg eta
          ==> &23 / &10 <= --(&2 * Y * ns_pX Phi Y eta / ns_pv Phi Y eta))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Cf [] / Lam <= &1 / &5000 /\ Cf [1] / Lam <= &1 / &5000 /\
                Cf [2] / Lam <= &1 / &5000 /\ Cf [2;1] / Lam <= &1 / &5000`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
      `a <= &1 / &5000 ==> b <= a ==> b <= &1 / &5000`) o check (fun th ->
      can (find_term ((=) `&1 / &5000`)) (concl th) &&
      can (find_term ((=) `abs((Cf:num list->real) [2;1])`)) (concl th))) THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    MP_TAC(SPEC `(Cf:num list->real) []` REAL_ABS_POS) THEN MP_TAC(SPEC `(Cf:num list->real) [1]` REAL_ABS_POS) THEN
    MP_TAC(SPEC `(Cf:num list->real) [2]` REAL_ABS_POS) THEN MP_TAC(SPEC `(Cf:num list->real) [2;1]` REAL_ABS_POS) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `eta:real`] NS_T46P410B_CHI_ZETA) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `ch = p410_chi h j0 sg eta` THEN
  SUBGOAL_THEN `&0 <= Y * ch /\ Y * ch <= &41 / &10` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &41 / &10 * &1 ==> x <= &41 / &10`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `Y * ch` NS_T46P410B_F0_BOUNDS) THEN MP_TAC(SPEC `Y * ch` NS_T46P410B_F1_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `f0z = p410_f0(Y * ch)` THEN ABBREV_TAC `f1z = p410b_fk 1 (Y * ch)` THEN
  ABBREV_TAC `ph = ns_pv Phi Y eta` THEN ABBREV_TAC `phY = ns_pX Phi Y eta` THEN
  SUBGOAL_THEN `--(&31 / &100) * ch <= ch * f1z /\ ch * f1z <= &0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `ch * (--(&31 / &100)) <= ch * f1z ==> --(&31 / &100) * ch <= ch * f1z`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `x * y <= &0 <=> &0 <= x * --y`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &5 <= ph /\ ph <= &21 / &20 /\ abs phY <= &1 / &2 /\
                --phY <= &31 / &100 * ch + &1 / &5000` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ph` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `--(&2 * Y * phY / ph) <= &11 * ch + &1 / &100` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `--(&2 * Y * p / q) = (&2 * Y * --p) / q`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `Y * --phY <= Y * (&31 / &100 * ch + &1 / &5000) /\
                  Y * (&31 / &100 * ch + &1 / &5000) <= &41 / &10 * (&31 / &100 * ch + &1 / &5000) /\
                  (&11 * ch + &1 / &100) * (&2498 / &10000) <= (&11 * ch + &1 / &100) * ph`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      UNDISCH_TAC `&0 <= ch` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ABS_DIV] THEN
    SUBGOAL_THEN `abs ph = ph` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `(&5 * (M + &1)) * &1 / &5 <= (&5 * (M + &1)) * ph` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `abs(Y * p410b_zl h j0 Pi0 eta) <= &41 / &10 * Z` MP_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN
    MP_TAC(SPEC `Y * ch` NS_T46P410B_F0_ENDPOINT) THEN ANTS_TAC THENL
     [UNDISCH_TAC `Y = &4` THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ARITH `--(&2 * Y * p / q) = (&2 * Y * --p) / q`] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    UNDISCH_TAC `Y = &4` THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(&4 * ch) * f1z = &4 * (ch * f1z)` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f15: the integral form of the moment-form coefficients,         *)
(*   ps1m = int_0^X H Sq / (L H(X)),  ps2m = int_0^X Sn / (L E(X)),          *)
(* for profiles with the pressure p410_press (Pi_X = F^2), and the           *)
(* substitution s = psi(t) in integrals over [0, psi X].                    *)
(* ========================================================================= *)

let NS_T46P410B_INT_FORM = prove
 (`!h (Pi0:real->real) V (Fp:real^2->real^1) (U:real^2->real^1) X eta.
     &0 <= h /\ h < &1 / &2 /\ abs eta <= &1 /\
     open V /\ ns_bp_star V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     smooth_map_on V (\w:real^2. lift(Pi0(w$2))) /\
     &0 < X /\ vector[X;eta]:real^2 IN V /\
     (!x. &0 <= x /\ x <= X ==> ~(ns_pv Fp x eta = &0))
     ==> ns_bp_ps1m h Fp U X eta =
         real_integral (real_interval[&0,X]) (\x. ns_profH Fp x eta * ns_profSq h Fp U x eta) /
         (ns_Lh h eta * ns_profH Fp X eta) /\
         ns_bp_ps2m h Fp U (ns_bp_press Pi0 Fp) X eta =
         real_integral (real_interval[&0,X]) (\x. ns_profSn h U (p410_press Pi0 Fp) x eta) /
         (ns_Lh h eta * ns_profE Fp X eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `Fp:real^2->real^1`; `V:real^2->bool`] NS_T46P410B_PRESS_PX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `p410_press Pi0 (Fp:real^2->real^1)`; `X:real`; `eta:real`] NS_T46P410B_BRIDGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(ns_pv Fp X eta = &0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_profH Fp X eta = &0) /\ ~(ns_profE Fp X eta = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_profH; ns_profE; REAL_ENTIRE; DE_MORGAN_THM] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SQRT_EQ_0] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `Fp:real^2->real^1`; `V:real^2->bool`; `X:real`; `eta:real`]
                NS_T46P410B_PRESS_LOCAL_PV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_bp_ps1m; ns_bp_ps2m] THEN CONJ_TAC THENL
   [UNDISCH_TAC `~(ns_profH Fp X eta = &0)` THEN UNDISCH_TAC `&0 < ns_Lh h eta` THEN
    CONV_TAC REAL_FIELD;
    SUBGOAL_THEN `ns_bp_Nm h Fp U (ns_bp_press Pi0 Fp) X eta =
                  ns_bp_Nm h Fp U (p410_press Pi0 Fp) X eta` SUBST1_TAC THENL
     [REWRITE_TAC[ns_bp_Nm] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(ns_profE Fp X eta = &0)` THEN UNDISCH_TAC `&0 < ns_Lh h eta` THEN
    CONV_TAC REAL_FIELD]);;

let NS_T46P410B_DERIV_CONT_ON = prove
 (`!f f' s. (!x. (f has_real_derivative f' x) (atreal x)) ==> f real_continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN ASM_MESON_TAC[]);;

let NS_T46P410B_PSI_SUBST = prove
 (`!t1 k0 Lam (f:real->real) X.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 <= X /\ f real_continuous_on real_interval[&0, p410b_psi t1 k0 Lam X]
     ==> (!t. &0 <= t /\ t <= X ==> &0 <= p410b_psi t1 k0 Lam t /\
                                    p410b_psi t1 k0 Lam t <= p410b_psi t1 k0 Lam X) /\
         ((\t. f(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t) has_real_integral
          real_integral (real_interval[&0, p410b_psi t1 k0 Lam X]) f) (real_interval[&0,X])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. &0 <= t /\ t <= X ==> &0 <= p410b_psi t1 k0 Lam t /\
                                         p410b_psi t1 k0 Lam t <= p410b_psi t1 k0 Lam X`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_T46P410B_MONO_DERIV THEN EXISTS_TAC `p410b_psid t1 k0 Lam` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p410b_psi t1 k0 Lam (&0) = &0` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_psi; REAL_MUL_LZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real->real`; `p410b_psi t1 k0 Lam`; `p410b_psid t1 k0 Lam`; `&0`; `X:real`;
                 `&0`; `p410b_psi t1 k0 Lam X`; `{}:real->bool`] HAS_REAL_INTEGRAL_SUBSTITUTION) THEN
  ASM_REWRITE_TAC[COUNTABLE_EMPTY; DIFF_EMPTY] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_DERIV_CONT_ON THEN EXISTS_TAC `p410b_psid t1 k0 Lam` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[REAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Averages under the reparametrisation:                                     *)
(*   | int_0^t phi(psi s) ds - (t / psi t) int_0^(psi t) phi | <= 2 Pm (t - psi t). *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_SUBST_DEV = prove
 (`!t1 k0 Lam (phi:real->real) t Pm.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < t /\ phi real_continuous_on real_interval[&0, p410b_psi t1 k0 Lam t] /\
     (!s. &0 <= s /\ s <= p410b_psi t1 k0 Lam t ==> abs(phi s) <= Pm)
     ==> abs(real_integral (real_interval[&0,t]) (\s. phi(p410b_psi t1 k0 Lam s)) -
             (t / p410b_psi t1 k0 Lam t) *
             real_integral (real_interval[&0, p410b_psi t1 k0 Lam t]) phi)
         <= &2 * Pm * (t - p410b_psi t1 k0 Lam t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `phi:real->real`; `t:real`] NS_T46P410B_PSI_SUBST) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam t` THEN
  SUBGOAL_THEN `&0 < p` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[p410b_psi] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `p <= t` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `x - p410b_psi t1 k0 Lam x`)) (concl th) &&
      not (can (find_term ((=) `p410b_psid t1 k0 Lam x`)) (concl th)))) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\s. phi(p410b_psi t1 k0 Lam s)) real_continuous_on real_interval[&0,t]`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\s. (phi:real->real)(p410b_psi t1 k0 Lam s)) = phi o p410b_psi t1 k0 Lam` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_DERIV_CONT_ON THEN EXISTS_TAC `p410b_psid t1 k0 Lam` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `real_interval[&0,p]` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `A = real_integral (real_interval[&0,t]) (\s. phi(p410b_psi t1 k0 Lam s))` THEN
  ABBREV_TAC `B = real_integral (real_interval[&0,p]) phi` THEN
  SUBGOAL_THEN `((\s. phi(p410b_psi t1 k0 Lam s)) has_real_integral A) (real_interval[&0,t])`
  ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\s. &1 - p410b_psid t1 k0 Lam s) has_real_integral (t - p)) (real_interval[&0,t])`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `t - p = (t - p410b_psi t1 k0 Lam t) - (&0 - p410b_psi t1 k0 Lam (&0))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[p410b_psi; REAL_MUL_LZERO] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL [`\s. s - p410b_psi t1 k0 Lam s`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS)) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(A - B) <= Pm * (t - p)` ASSUME_TAC THENL
   [SUBGOAL_THEN `((\s. phi(p410b_psi t1 k0 Lam s) * (&1 - p410b_psid t1 k0 Lam s)) has_real_integral
                   (A - B)) (real_interval[&0,t])` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\s. (phi:real->real)(p410b_psi t1 k0 Lam s)`;
                     `\s. phi(p410b_psi t1 k0 Lam s) * p410b_psid t1 k0 Lam s`;
                     `A:real`; `B:real`; `real_interval[&0,t]`] HAS_REAL_INTEGRAL_SUB) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_SUB_LDISTRIB; REAL_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `A - B = real_integral (real_interval[&0,t])
                    (\s. phi(p410b_psi t1 k0 Lam s) * (&1 - p410b_psid t1 k0 Lam s)) /\
                  Pm * (t - p) = real_integral (real_interval[&0,t])
                    (\s. Pm * (&1 - p410b_psid t1 k0 Lam s))` (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE];
      MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC `Pm * (t - p)` THEN
      MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
      SUBGOAL_THEN `abs(&1 - p410b_psid t1 k0 Lam x) = &1 - p410b_psid t1 k0 Lam x` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ABS_REFL] THEN ASM_MESON_TAC[REAL_SUB_LE]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
        ASM_MESON_TAC[REAL_SUB_LE]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs B <= Pm * p` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    SUBGOAL_THEN `abs(real_integral (real_interval[&0,p]) phi) <= Pm * (p - &0)` MP_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN EXISTS_TAC `phi:real->real` THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; GSYM HAS_REAL_INTEGRAL_INTEGRAL; REAL_INTEGRABLE_CONTINUOUS] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((phi:real->real)(&0))` THEN
        REWRITE_TAC[REAL_ABS_POS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[REAL_SUB_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `A - t / p * B = (A - B) - ((t - p) / p) * B` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < p` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `abs(((t - p) / p) * B) <= Pm * (t - p)` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs((t - p) / p) = (t - p) / p` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(t - p) / p * (Pm * p)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < p` THEN CONV_TAC REAL_FIELD];
    UNDISCH_TAC `abs(A - B) <= Pm * (t - p)` THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f16: ray integrals of averages, the eta-derivative of the        *)
(* pressure p410_press, and the fields of the constructed profile on the    *)
(* first collar (X <= X0 e^t1), where it is the natural profile at psi(X).   *)
(* ========================================================================= *)

let NS_T46P410B_AVG_INT = prove
 (`!V (U:real^2->real^1) t eta.
     open V /\ ns_bp_star V /\ smooth_map_on V U /\ vector[t;eta]:real^2 IN V /\ &0 <= t
     ==> t * ns_avg U t eta = real_integral (real_interval[&0,t]) (\s. ns_pv U s eta) /\
         t * ns_avg_eta U t eta = real_integral (real_interval[&0,t]) (\s. ns_peta U s eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w s. w IN V /\ s IN real_interval[&0,&1] ==> vector[s * w$1; w$2]:real^2 IN V`
  ASSUME_TAC THENL [ASM_MESON_TAC[ns_bp_star]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (partial_derivative 2 (U:real^2->real^1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `0`; `vector[t;eta]:real^2`]
                NS_AVG_POW_PRIMITIVE) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `partial_derivative 2 (U:real^2->real^1)`; `0`;
                 `vector[t;eta]:real^2`] NS_AVG_POW_PRIMITIVE) THEN
  ASM_REWRITE_TAC[VECTOR_2; ADD_CLAUSES; REAL_POW_1; real_pow; REAL_MUL_LID] THEN
  REWRITE_TAC[GSYM ns_avg; NS_AVG_ETA_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_pv; ns_peta]);;

let NS_T46P410B_PRESS_PETA = prove
 (`!(Pi0:real->real) (Fp:real^2->real^1) V X eta.
     open V /\ ns_bp_star V /\ smooth_map_on V Fp /\
     smooth_map_on V (\w:real^2. lift(Pi0(w$2))) /\
     (Pi0 has_real_derivative real_derivative Pi0 eta) (atreal eta) /\
     vector[X;eta]:real^2 IN V /\ &0 <= X
     ==> ns_peta (p410_press Pi0 Fp) X eta =
         real_derivative Pi0 eta +
         real_integral (real_interval[&0,X]) (\s. &2 * ns_pv Fp s eta * ns_peta Fp s eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w s. w IN V /\ s IN real_interval[&0,&1] ==> vector[s * w$1; w$2]:real^2 IN V`
  ASSUME_TAC THENL [ASM_MESON_TAC[ns_bp_star]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (p410_sq (Fp:real^2->real^1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_T46P410_SQ_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\w:real^2. lift(ns_avg (p410_sq Fp) (w$1) (w$2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_AVG_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\w:real^2. lift(w$1))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410_SL_COORD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p410_press Pi0 (Fp:real^2->real^1) =
                (\w:real^2. lift(Pi0(w$2)) + lift(w$1 * ns_avg (p410_sq Fp) (w$1) (w$2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[p410_press; FUN_EQ_THM; LIFT_ADD]; ALL_TAC] THEN
  REWRITE_TAC[ns_peta] THEN
  SUBGOAL_THEN `(\w:real^2. lift(Pi0(w$2))) differentiable (at (vector[X;eta])) /\
                (\w:real^2. lift(w$1 * ns_avg (p410_sq Fp) (w$1) (w$2)))
                differentiable (at (vector[X;eta]))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`2`; `\w:real^2. lift(Pi0(w$2))`;
                 `\w:real^2. lift(w$1 * ns_avg (p410_sq Fp) (w$1) (w$2))`; `vector[X;eta]:real^2`]
                PARTIAL_DERIVATIVE_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DROP_ADD] THEN
  MP_TAC(SPECL [`Pi0:real->real`; `real_derivative Pi0 eta`; `vector[X;eta]:real^2`]
               NS_T46P410B_PD_W2) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `(\w:real^2. lift(w$1 * ns_avg (p410_sq Fp) (w$1) (w$2))) =
                (\w:real^2. lift(drop((\w:real^2. lift(w$1)) w) *
                                 drop((\w:real^2. lift(ns_avg (p410_sq Fp) (w$1) (w$2))) w)))`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\w:real^2. lift(w$1)`;
                 `\w:real^2. lift(ns_avg (p410_sq Fp) (w$1) (w$2))`; `2`; `vector[X;eta]:real^2`]
                NS_T46P410B_PD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `p410_sq (Fp:real^2->real^1)`; `vector[X;eta]:real^2`]
                NS_AVG_PARTIALS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP; VECTOR_2] THEN
  MP_TAC(SPECL [`2`; `1`; `vector[X;eta]:real^2`] NS_T46P410B_PD_COORD) THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `p410_sq (Fp:real^2->real^1)`; `X:real`; `eta:real`]
                NS_T46P410B_AVG_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  STRIP_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `vector[s;eta]:real^2 IN V` ASSUME_TAC THENL
   [SUBGOAL_THEN `vector[s;eta]:real^2 = vector[(s / X) * (vector[X;eta]:real^2)$1; (vector[X;eta]:real^2)$2]`
    SUBST1_TAC THENL
     [REWRITE_TAC[VECTOR_2] THEN ASM_CASES_TAC `X = &0` THENL
       [SUBGOAL_THEN `s = &0` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[REAL_MUL_RZERO];
        AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        UNDISCH_TAC `~(X = &0)` THEN CONV_TAC REAL_FIELD];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
      ASM_CASES_TAC `X = &0` THENL
       [ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_RZERO] THEN REAL_ARITH_TAC;
        CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_peta; p410_sq] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`; `2`;
                 `vector[s;eta]:real^2`] NS_T46P410B_PD_MUL) THEN
  ASM_REWRITE_TAC[REAL_POW_2; ns_pv] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

let NS_T46P410B_P1_FIELDS = prove
 (`!t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b t eta.
     &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < e /\ &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Fn /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Un /\
     smooth_map_on (p410b_H e) (\w:real^2. lift(Zs(w$2))) /\
     vector[t;eta]:real^2 IN p410b_H e /\ t <= &4 / Lam * exp t1
     ==> ns_pv (p410b_cF t1 k0 Lam Fn) t eta = ns_pv Fn (p410b_psi t1 k0 Lam t) eta /\
         ns_pX (p410b_cF t1 k0 Lam Fn) t eta =
         p410b_psid t1 k0 Lam t * ns_pX Fn (p410b_psi t1 k0 Lam t) eta /\
         ns_peta (p410b_cF t1 k0 Lam Fn) t eta = ns_peta Fn (p410b_psi t1 k0 Lam t) eta /\
         ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta = ns_pv Un (p410b_psi t1 k0 Lam t) eta /\
         ns_pX (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta =
         p410b_psid t1 k0 Lam t * ns_pX Un (p410b_psi t1 k0 Lam t) eta /\
         ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta = ns_peta Un (p410b_psi t1 k0 Lam t) eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam * exp t1 <= &12` ASSUME_TAC THENL
   [SUBGOAL_THEN `exp t1 <= &3 * Lam` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(log(&3 * Lam))` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[REAL_EXP_MONO_LE];
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC];
      DISCH_TAC THEN REWRITE_TAC[real_div; REAL_ARITH `(&4 * x) * y = &4 * x * y`] THEN
      SUBGOAL_THEN `inv Lam * exp t1 <= inv Lam * (&3 * Lam)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
        SUBGOAL_THEN `inv Lam * (&3 * Lam) = &3` SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; REAL_ARITH_TAC]]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `Fn:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_CF_PD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vector[t;eta]:real^2`) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`] NS_T46P410B_CU_PD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vector[t;eta]:real^2`) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
  MP_TAC(SPEC `Lam:real` NS_T46P410B_AX_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `t <= &12` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p410b_lg Lam (p410b_Ax Lam) t = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_AX_ZERO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p410b_axd Lam t = &0` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`] NS_T46P410B_CONS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `vm = p410b_vm t1 k0 tau Lam K Zs Fn Un` THEN
  SUBGOAL_THEN `!x e'. x <= &4 / Lam * exp t1 ==> ns_pv vm x e' = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "vm" THEN REWRITE_TAC[ns_pv] THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                  `Fn:real^2->real^1`; `Un:real^2->real^1`; `vector[x;e']:real^2`] NS_T46P410B_VM_ZERO) THEN
    ASM_REWRITE_TAC[VECTOR_2; DROP_VEC] THEN SIMP_TAC[DROP_VEC];
    ALL_TAC] THEN
  MP_TAC(SPEC `e:real` NS_T46P410B_H_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. vector[x;eta]:real^2 IN p410b_H e /\ x <= &4 / Lam * exp t1
                    ==> ns_peta vm x eta = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410B_PETA_BY_LINE THEN
    EXISTS_TAC `p410b_H e` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\e'. ns_pv vm x e') = (\e'. &0)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[FUN_EQ_THM]; REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_avg vm t eta = &0 /\ ns_avg_eta vm t eta = &0 /\ ns_pv vm t eta = &0`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_avg; ns_avg_eta] THEN REPEAT CONJ_TAC THENL
     [ALL_TAC; ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `real_integral (real_interval[&0,&1]) (\s:real. &0)` THEN
    (CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]]) THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    STRIP_TAC THEN BETA_TAC THEN
    (SUBGOAL_THEN `s * t <= &4 / Lam * exp t1` ASSUME_TAC THENL
     [ASM_CASES_TAC `&0 <= t` THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `t:real` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= (&1 - s) * t ==> s * t <= t`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&0` THEN CONJ_TAC THENL
         [MATCH_MP_TAC(REAL_ARITH `&0 <= s * --t ==> s * t <= &0`) THEN
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
          MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]];
      ALL_TAC]) THEN
    TRY(FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `ns_pv vm x e'`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`e:real`; `vector[t;eta]:real^2`; `s:real`] NS_T46P410B_H_SCALE) THEN
    ASM_REWRITE_TAC[VECTOR_2; IN_REAL_INTERVAL];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pv; ns_pX; ns_peta] THEN
  ASM_REWRITE_TAC[REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID; REAL_MUL_RZERO; REAL_SUB_RZERO;
                  REAL_ADD_RID] THEN
  UNDISCH_TAC `ns_pv vm t eta = &0` THEN REWRITE_TAC[ns_pv; VECTOR_2] THEN
  SIMP_TAC[REAL_ADD_RID]);;

let NS_T46P410B_P1_W = prove
 (`!h t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b t eta Um Uem.
     &0 <= h /\ h <= &1 / &2 /\ &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < e /\ &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Fn /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Un /\
     smooth_map_on (p410b_H e) (\w:real^2. lift(Zs(w$2))) /\
     &0 < t /\ t <= &4 / Lam * exp t1 /\ abs eta <= &1 /\
     (!s. &0 <= s /\ s <= p410b_psi t1 k0 Lam t
          ==> abs(ns_pv Un s eta) <= Um /\ abs(ns_peta Un s eta) <= Uem)
     ==> abs(ns_profW h (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta -
             ns_profW h Un (p410b_psi t1 k0 Lam t) eta)
         <= &2 * (Um + Uem) * p410b_lg Lam (p410b_Ea t1 k0 Lam) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[REAL_EXP_POS_LT; REAL_LT_DIV; REAL_ARITH `&0 < &4`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e:real`; `b:real`] NS_T46P410B_PSI_IN_BOX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46P410B_H_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`] NS_T46P410B_CONS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam t` THEN
  SUBGOAL_THEN `&0 < p /\ p <= t /\ t - p <= t * p410b_lg Lam (p410b_Ea t1 k0 Lam) t`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN CONJ_TAC THENL
     [REWRITE_TAC[p410b_psi] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `x - p410b_psi t1 k0 Lam x`)) (concl th) &&
        not (can (find_term ((=) `p410b_psid t1 k0 Lam x`)) (concl th)))) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[p;eta]:real^2 IN ns_bp_box (--e) b (&1 + e) /\
                vector[t;eta]:real^2 IN p410b_H e` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "p" THEN
      SUBGOAL_THEN `vector[p410b_psi t1 k0 Lam t; eta]:real^2 =
                    vector[p410b_psi t1 k0 Lam ((vector[t;eta]:real^2)$1); (vector[t;eta]:real^2)$2]`
      SUBST1_TAC THENL [REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ALL_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,t]) (\s. ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) s eta) =
    real_integral (real_interval[&0,t]) (\s. ns_pv Un (p410b_psi t1 k0 Lam s) eta) /\
    real_integral (real_interval[&0,t]) (\s. ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) s eta) =
    real_integral (real_interval[&0,t]) (\s. ns_peta Un (p410b_psi t1 k0 Lam s) eta)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `s:real` THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                  `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `s:real`; `eta:real`]
                 NS_T46P410B_P1_FIELDS) THEN
    ASM_REWRITE_TAC[] THEN
    (ANTS_TAC THENL
      [CONJ_TAC THENL [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
                       ASM_REAL_ARITH_TAC];
       SIMP_TAC[]]);
    ALL_TAC] THEN
  (* the two averages of cU in ray-integral form *)
  MP_TAC(ISPECL [`p410b_H e`; `p410b_cU t1 k0 tau Lam K Zs Fn Un`; `t:real`; `eta:real`]
                NS_T46P410B_AVG_INT) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_box (--e) b (&1 + e)`; `Un:real^2->real^1`; `p:real`; `eta:real`]
                NS_T46P410B_AVG_INT) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; NS_T46P410_BOX_OPEN; NS_T46P410_BOX_STAR;
               REAL_ARITH `&0 < e ==> --e < &0`] THEN
  STRIP_TAC THEN
  (* substitution bounds *)
  SUBGOAL_THEN `(\s. ns_pv Un s eta) real_continuous_on real_interval[&0,p] /\
                (\s. ns_peta Un s eta) real_continuous_on real_interval[&0,p]` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!x. x IN real_interval[&0,p] ==> vector[x;eta]:real^2 IN ns_bp_box (--e) b (&1 + e)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
      UNDISCH_TAC `vector[p;eta]:real^2 IN ns_bp_box (--e) b (&1 + e)` THEN
      REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSMF_PV_CONT; MATCH_MP_TAC NSMF_PETA_CONT] THEN
    EXISTS_TAC `ns_bp_box (--e) b (&1 + e)` THEN ASM_REWRITE_TAC[NS_T46P410_BOX_OPEN];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `\s. ns_pv Un s eta`; `t:real`; `Um:real`]
               NS_T46P410B_SUBST_DEV) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `\s. ns_peta Un s eta`; `t:real`; `Uem:real`]
               NS_T46P410B_SUBST_DEV) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[ETA_AX] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ns_profW] THEN
  ABBREV_TAC `A1 = real_integral (real_interval[&0,t]) (\s. ns_pv Un (p410b_psi t1 k0 Lam s) eta)` THEN
  ABBREV_TAC `A2 = real_integral (real_interval[&0,t]) (\s. ns_peta Un (p410b_psi t1 k0 Lam s) eta)` THEN
  ABBREV_TAC `B1 = real_integral (real_interval[&0,p]) (\s. ns_pv Un s eta)` THEN
  ABBREV_TAC `B2 = real_integral (real_interval[&0,p]) (\s. ns_peta Un s eta)` THEN
  SUBGOAL_THEN `ns_avg (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta - ns_avg Un p eta =
                (A1 - t / p * B1) / t /\
                ns_avg_eta (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta - ns_avg_eta Un p eta =
                (A2 - t / p * B2) / t` STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      (can (find_term ((=) `ns_avg (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta`)) (concl th) ||
       can (find_term ((=) `ns_avg_eta (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta`)) (concl th) ||
       can (find_term ((=) `ns_avg Un p eta`)) (concl th) ||
       can (find_term ((=) `ns_avg_eta Un p eta`)) (concl th))))) THEN
    UNDISCH_TAC `&0 < p` THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Um /\ &0 <= Uem` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `abs(ns_pv Un s eta)`)) (concl th))) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((A1 - t / p * B1) / t) <= &2 * Um * p410b_lg Lam (p410b_Ea t1 k0 Lam) t /\
                abs((A2 - t / p * B2) / t) <= &2 * Uem * p410b_lg Lam (p410b_Ea t1 k0 Lam) t`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs t = t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ABS_DIV] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    REWRITE_TAC[REAL_ARITH `(&2 * U * L) * t = &2 * U * (t * L)`] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * Um * (t - p)`;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * Uem * (t - p)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * ((&1 / &2 - h) * eta)) <= &1 /\ &0 <= ns_dd eta /\ ns_dd eta <= &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_dd] THEN
    SUBGOAL_THEN `eta pow 2 <= &1 /\ &0 <= eta pow 2` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC(REAL_ARITH `x pow 2 <= &1 pow 2 ==> x pow 2 <= &1`) THEN
      MATCH_MP_TAC NS_T46P410B_SQ_LE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &2 * (&1 / &2 * &1) ==> x <= &1`) THEN
    MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&1 - &2 * (&1 / &2 - h) * eta * ns_avg (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta -
     ns_dd eta * ns_avg_eta (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta) -
    (&1 - &2 * (&1 / &2 - h) * eta * ns_avg Un p eta - ns_dd eta * ns_avg_eta Un p eta) =
    --((&2 * ((&1 / &2 - h) * eta)) * ((A1 - t / p * B1) / t)) -
    ns_dd eta * ((A2 - t / p * B2) / t)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `ns_avg_eta Un p eta`)) (concl th))) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `ns_avg Un p eta`)) (concl th))) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&2 * ((&1 / &2 - h) * eta)) * ((A1 - t / p * B1) / t)) <=
                &1 * (&2 * Um * p410b_lg Lam (p410b_Ea t1 k0 Lam) t) /\
                abs(ns_dd eta * ((A2 - t / p * B2) / t)) <=
                &1 * (&2 * Uem * p410b_lg Lam (p410b_Ea t1 k0 Lam) t)` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_T46P410B_P1_SQ = prove
 (`!h t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b t eta Um Uem.
     &0 <= h /\ h <= &1 / &2 /\ &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\
     &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < e /\ &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Fn /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Un /\
     smooth_map_on (p410b_H e) (\w:real^2. lift(Zs(w$2))) /\
     &0 < t /\ t <= &4 / Lam * exp t1 /\ abs eta <= &1 /\
     (!s. &0 <= s /\ s <= p410b_psi t1 k0 Lam t
          ==> abs(ns_pv Un s eta) <= Um /\ abs(ns_peta Un s eta) <= Uem) /\
     ~(ns_pv Fn (p410b_psi t1 k0 Lam t) eta = &0)
     ==> abs(ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta -
             ns_profSq h Fn Un (p410b_psi t1 k0 Lam t) eta)
         <= &2 * (Um + Uem) * p410b_lg Lam (p410b_Ea t1 k0 Lam) t *
            abs(ns_profl (p410b_cF t1 k0 Lam Fn) t eta) +
            abs(ns_profW h Un (p410b_psi t1 k0 Lam t) eta) *
            p410b_lg Lam (p410b_ea t1 k0 Lam) t *
            abs(ns_profa Fn (p410b_psi t1 k0 Lam t) eta) / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `t:real`; `eta:real`;
                `Um:real`; `Uem:real`] NS_T46P410B_P1_W) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `t:real`; `eta:real`]
               NS_T46P410B_P1_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam t` THEN
  ABBREV_TAC `ea = p410b_lg Lam (p410b_ea t1 k0 Lam) t` THEN
  SUBGOAL_THEN `t * p410b_psid t1 k0 Lam t = (&1 - ea) * p` ASSUME_TAC THENL
   [EXPAND_TAC "ea" THEN EXPAND_TAC "p" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Wc = ns_profW h (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta` THEN
  ABBREV_TAC `Wn = ns_profW h Un p eta` THEN
  SUBGOAL_THEN
   `ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta -
    ns_profSq h Fn Un p eta =
    --((Wc - Wn) * ns_profl (p410b_cF t1 k0 Lam Fn) t eta) -
    Wn * (ea * ns_profa Fn p eta / &2)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_profSq; ns_profl; ns_profHc; ns_profa] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `t * (p410b_psid t1 k0 Lam t * ns_pX Fn p eta) / ns_pv Fn p eta =
                  (&1 - ea) * (p * ns_pX Fn p eta / ns_pv Fn p eta)` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `~(ns_pv Fn p eta = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((Wc - Wn) * ns_profl (p410b_cF t1 k0 Lam Fn) t eta) <=
                (&2 * (Um + Uem) * p410b_lg Lam (p410b_Ea t1 k0 Lam) t) *
                abs(ns_profl (p410b_cF t1 k0 Lam Fn) t eta) /\
                abs(Wn * (ea * ns_profa Fn p eta / &2)) <= abs Wn * ea * abs(ns_profa Fn p eta) / &2`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[REAL_LE_REFL];
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NUM] THEN
      SUBGOAL_THEN `abs ea = ea` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ABS_REFL] THEN EXPAND_TAC "ea" THEN
        MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EAX_PROPS) THEN
        ASM_SIMP_TAC[];
        REAL_ARITH_TAC]];
    REAL_ARITH_TAC]);;

let NS_T46P410B_SUBST_DEV2 = prove
 (`!t1 k0 Lam (phi:real->real) t Pm.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < t /\ phi real_continuous_on real_interval[&0, p410b_psi t1 k0 Lam t] /\
     (!s. &0 <= s /\ s <= p410b_psi t1 k0 Lam t ==> abs(phi s) <= Pm)
     ==> abs(real_integral (real_interval[&0,t]) (\s. phi(p410b_psi t1 k0 Lam s)) -
             real_integral (real_interval[&0, p410b_psi t1 k0 Lam t]) phi)
         <= &3 * Pm * (t - p410b_psi t1 k0 Lam t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `phi:real->real`; `t:real`; `Pm:real`]
               NS_T46P410B_SUBST_DEV) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam t` THEN
  SUBGOAL_THEN `&0 < p /\ p <= t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN CONJ_TAC THENL
     [REWRITE_TAC[p410b_psi] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `x - p410b_psi t1 k0 Lam x`)) (concl th) &&
        not (can (find_term ((=) `p410b_psid t1 k0 Lam x`)) (concl th)))) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `A = real_integral (real_interval[&0,t]) (\s. phi(p410b_psi t1 k0 Lam s))` THEN
  ABBREV_TAC `B = real_integral (real_interval[&0,p]) phi` THEN
  SUBGOAL_THEN `abs B <= Pm * p` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    SUBGOAL_THEN `abs(real_integral (real_interval[&0,p]) phi) <= Pm * (p - &0)` MP_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN EXISTS_TAC `phi:real->real` THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; GSYM HAS_REAL_INTEGRAL_INTEGRAL; REAL_INTEGRABLE_CONTINUOUS] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((phi:real->real)(&0))` THEN
        REWRITE_TAC[REAL_ABS_POS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[REAL_SUB_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `A - B = (A - t / p * B) + ((t - p) / p) * B` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < p` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `abs(((t - p) / p) * B) <= Pm * (t - p)` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs((t - p) / p) = (t - p) / p` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(t - p) / p * (Pm * p)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < p` THEN CONV_TAC REAL_FIELD];
    REAL_ARITH_TAC]);;

let NS_T46P410B_P1_SN = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b t eta Um Uem Pm Pem Dm Wm Sm.
     &0 <= h /\ h <= &1 / &2 /\ &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\
     &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < e /\ &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Fn /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Un /\
     smooth_map_on (p410b_H e) (\w:real^2. lift(Zs(w$2))) /\
     smooth_map_on (p410b_H e) (\w:real^2. lift(Pi0(w$2))) /\
     (Pi0 has_real_derivative real_derivative Pi0 eta) (atreal eta) /\
     &0 < t /\ t <= &4 / Lam * exp t1 /\ abs eta <= &1 /\
     (!s. &0 <= s /\ s <= p410b_psi t1 k0 Lam t
          ==> abs(ns_pv Un s eta) <= Um /\ abs(ns_peta Un s eta) <= Uem /\
              abs(ns_pv Fn s eta pow 2) <= Pm /\
              abs(&2 * ns_pv Fn s eta * ns_peta Fn s eta) <= Pem) /\
     abs(p410b_psi t1 k0 Lam t * ns_pX Un (p410b_psi t1 k0 Lam t) eta) <= Dm /\
     abs(ns_profW h (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta) <= Wm /\
     abs(ns_profSn h Un (p410_press Pi0 Fn) (p410b_psi t1 k0 Lam t) eta) <= Sm
     ==> abs(ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un)
               (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) t eta -
             ns_profSn h Un (p410_press Pi0 Fn) (p410b_psi t1 k0 Lam t) eta *
             p410b_psid t1 k0 Lam t)
         <= Dm * (&2 * (Um + Uem) * p410b_lg Lam (p410b_Ea t1 k0 Lam) t +
                  p410b_lg Lam (p410b_ea t1 k0 Lam) t * Wm) +
            (&3 * Pem + &15 * Pm) * (t - p410b_psi t1 k0 Lam t) +
            Sm * (p410b_lg Lam (p410b_Ea t1 k0 Lam) t + p410b_lg Lam (p410b_ea t1 k0 Lam) t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `t:real`; `eta:real`;
                `Um:real`; `Uem:real`] NS_T46P410B_P1_W) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `t:real`; `eta:real`]
               NS_T46P410B_P1_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EAX_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e:real`; `b:real`] NS_T46P410B_PSI_IN_BOX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46P410B_H_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`] NS_T46P410B_CONS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[REAL_EXP_POS_LT; REAL_LT_DIV; REAL_ARITH `&0 < &4`];
    ALL_TAC] THEN
  ABBREV_TAC `Bx = ns_bp_box (--e) b (&1 + e)` THEN
  SUBGOAL_THEN `open (Bx:real^2->bool) /\ ns_bp_star Bx /\ Bx SUBSET p410b_H e` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Bx" THEN REWRITE_TAC[NS_T46P410_BOX_OPEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410_BOX_STAR THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[SUBSET; ns_bp_box; p410b_H; IN_ELIM_THM] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on Bx (\w:real^2. lift(Pi0(w$2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `p410b_H e` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam t` THEN
  SUBGOAL_THEN `&0 < p /\ p <= t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN CONJ_TAC THENL
     [REWRITE_TAC[p410b_psi] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `x - p410b_psi t1 k0 Lam x`)) (concl th) &&
        not (can (find_term ((=) `p410b_psid t1 k0 Lam x`)) (concl th)))) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[p;eta]:real^2 IN Bx /\ vector[t;eta]:real^2 IN p410b_H e /\
                (!x. &0 <= x /\ x <= p ==> vector[x;eta]:real^2 IN Bx) /\
                (!x. &0 <= x /\ x <= t ==> vector[x;eta]:real^2 IN p410b_H e)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `vector[t;eta]:real^2 IN p410b_H e` ASSUME_TAC THENL
     [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `vector[p;eta]:real^2 IN Bx` ASSUME_TAC THENL
     [EXPAND_TAC "p" THEN
      SUBGOAL_THEN `vector[p410b_psi t1 k0 Lam t; eta]:real^2 =
                    vector[p410b_psi t1 k0 Lam ((vector[t;eta]:real^2)$1); (vector[t;eta]:real^2)$2]`
      SUBST1_TAC THENL [REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [UNDISCH_TAC `vector[p;eta]:real^2 IN Bx` THEN EXPAND_TAC "Bx" THEN
      REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* pressures in integral form *)
  MP_TAC(ISPECL [`Pi0:real->real`; `p410b_cF t1 k0 Lam Fn`; `p410b_H e`] NS_T46P410B_PRESS_PX) THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `Fn:real^2->real^1`; `Bx:real^2->bool`] NS_T46P410B_PRESS_PX) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `p410b_cF t1 k0 Lam Fn`; `p410b_H e`; `t:real`; `eta:real`]
                NS_T46P410_PRESS_EQ) THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `Fn:real^2->real^1`; `Bx:real^2->bool`; `p:real`; `eta:real`]
                NS_T46P410_PRESS_EQ) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; IN_REAL_INTERVAL] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `p410b_cF t1 k0 Lam Fn`; `p410b_H e`; `t:real`; `eta:real`]
                NS_T46P410B_PRESS_PETA) THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `Fn:real^2->real^1`; `Bx:real^2->bool`; `p:real`; `eta:real`]
                NS_T46P410B_PRESS_PETA) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT DISCH_TAC THEN
  (* the cF-integrals are natural integrals along psi *)
  SUBGOAL_THEN
   `ns_momCp (p410b_cF t1 k0 Lam Fn) t eta =
    real_integral (real_interval[&0,t]) (\s. (\x. ns_pv Fn x eta pow 2) (p410b_psi t1 k0 Lam s)) /\
    real_integral (real_interval[&0,t])
      (\s. &2 * ns_pv (p410b_cF t1 k0 Lam Fn) s eta * ns_peta (p410b_cF t1 k0 Lam Fn) s eta) =
    real_integral (real_interval[&0,t])
      (\s. (\x. &2 * ns_pv Fn x eta * ns_peta Fn x eta) (p410b_psi t1 k0 Lam s)) /\
    ns_momCp Fn p eta = real_integral (real_interval[&0,p]) (\x. ns_pv Fn x eta pow 2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_momCp] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                  `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `s:real`; `eta:real`]
                 NS_T46P410B_P1_FIELDS) THEN
    ASM_SIMP_TAC[] THEN (ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  ABBREV_TAC `Fp = p410b_cF t1 k0 Lam Fn` THEN
  ABBREV_TAC `Uc = p410b_cU t1 k0 tau Lam K Zs Fn Un` THEN
  ABBREV_TAC `ea = p410b_lg Lam (p410b_ea t1 k0 Lam) t` THEN
  ABBREV_TAC `Ea = p410b_lg Lam (p410b_Ea t1 k0 Lam) t` THEN
  SUBGOAL_THEN `t * p410b_psid t1 k0 Lam t = (&1 - ea) * p` ASSUME_TAC THENL
   [EXPAND_TAC "ea" THEN EXPAND_TAC "p" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the two pressure differences *)
  SUBGOAL_THEN
   `abs(real_integral (real_interval[&0,t]) (\s. (\x. ns_pv Fn x eta pow 2) (p410b_psi t1 k0 Lam s)) -
        real_integral (real_interval[&0,p]) (\x. ns_pv Fn x eta pow 2)) <= &3 * Pm * (t - p) /\
    abs(real_integral (real_interval[&0,t])
          (\s. (\x. &2 * ns_pv Fn x eta * ns_peta Fn x eta) (p410b_psi t1 k0 Lam s)) -
        real_integral (real_interval[&0,p]) (\x. &2 * ns_pv Fn x eta * ns_peta Fn x eta))
    <= &3 * Pem * (t - p)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46P410B_SUBST_DEV2 THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN TRY(ASM_MESON_TAC[]) THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN MATCH_MP_TAC NSMF_PV_CONT THEN
      EXISTS_TAC `Bx:real^2->bool` THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
    CONJ_TAC THENL [MATCH_MP_TAC NSMF_PV_CONT; MATCH_MP_TAC NSMF_PETA_CONT] THEN
    EXISTS_TAC `Bx:real^2->bool` THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL];
    ALL_TAC] THEN
  ABBREV_TAC `I1c = real_integral (real_interval[&0,t])
                      (\s. (\x. ns_pv Fn x eta pow 2) (p410b_psi t1 k0 Lam s))` THEN
  ABBREV_TAC `I2c = real_integral (real_interval[&0,t])
                      (\s. (\x. &2 * ns_pv Fn x eta * ns_peta Fn x eta) (p410b_psi t1 k0 Lam s))` THEN
  ABBREV_TAC `I1n = real_integral (real_interval[&0,p]) (\x. ns_pv Fn x eta pow 2)` THEN
  ABBREV_TAC `I2n = real_integral (real_interval[&0,p]) (\x. &2 * ns_pv Fn x eta * ns_peta Fn x eta)` THEN
  ABBREV_TAC `Wc = ns_profW h Uc t eta` THEN ABBREV_TAC `Wn = ns_profW h Un p eta` THEN
  ABBREV_TAC `Sn0 = ns_profSn h Un (p410_press Pi0 Fn) p eta` THEN
  ABBREV_TAC `ps = p410b_psid t1 k0 Lam t` THEN
  SUBGOAL_THEN `ns_pX (p410_press Pi0 Fp) t eta = ns_pv Fn p eta pow 2 /\
                ns_pX (p410_press Pi0 Fn) p eta = ns_pv Fn p eta pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `vector[t;eta]:real^2` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ns_pX (p410_press Pi0 Fp)`)) (concl th)));
      FIRST_X_ASSUM(MP_TAC o SPEC `vector[p;eta]:real^2` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ns_pX (p410_press Pi0 Fn)`)) (concl th)))] THEN
    ASM_REWRITE_TAC[VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_profSn h Uc (p410_press Pi0 Fp) t eta - Sn0 * ps =
    (p * ns_pX Un p eta) * ((Wn - Wc) + ea * Wc) - ns_dd eta * (I2c - I2n) +
    &4 * (&1 / &2 + h) * eta * (I1c - I1n) + &2 * eta * (t - p) * ns_pv Fn p eta pow 2 +
    Sn0 * (&1 - ps)` SUBST1_TAC THENL
   [EXPAND_TAC "Sn0" THEN EXPAND_TAC "Wc" THEN EXPAND_TAC "Wn" THEN
    REWRITE_TAC[ns_profSn; ns_profHc] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `Wc * t * ps * ns_pX Un p eta =
                  Wc * ((&1 - ea) * p) * ns_pX Un p eta` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `t * ps`)) THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(Wc - Wn) <= &2 * (Um + Uem) * Ea /\ abs Wc <= Wm /\ &0 <= ea /\
                &0 <= &1 - ps /\ &1 - ps <= Ea + ea /\ abs(ns_dd eta) <= &1 /\
                abs(&4 * (&1 / &2 + h) * eta) <= &4 /\ abs(&2 * eta) <= &2 /\
                abs(ns_pv Fn p eta pow 2) <= Pm` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [EXPAND_TAC "ea" THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "ps" THEN REWRITE_TAC[REAL_SUB_LE] THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "ps" THEN EXPAND_TAC "Ea" THEN EXPAND_TAC "ea" THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ns_dd] THEN
      SUBGOAL_THEN `eta pow 2 <= &1 /\ &0 <= eta pow 2` MP_TAC THENL
       [REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC(REAL_ARITH `x pow 2 <= &1 pow 2 ==> x pow 2 <= &1`) THEN
        MATCH_MP_TAC NS_T46P410B_SQ_LE THEN ASM_REWRITE_TAC[];
        REAL_ARITH_TAC];
      MATCH_MP_TAC(REAL_ARITH `x <= &4 * (&1 * &1) ==> x <= &4`) THEN
      REPEAT(MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `x <= &2 * &1 ==> x <= &2`) THEN
      MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `p:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `abs(ns_pv Fn s eta pow 2)`)) (concl th))) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs((p * ns_pX Un p eta) * ((Wn - Wc) + ea * Wc)) <= Dm * (&2 * (Um + Uem) * Ea + ea * Wm) /\
    abs(ns_dd eta * (I2c - I2n)) <= &1 * (&3 * Pem * (t - p)) /\
    abs(&4 * (&1 / &2 + h) * eta * (I1c - I1n)) <= &4 * (&3 * Pm * (t - p)) /\
    abs(&2 * eta * (t - p) * ns_pv Fn p eta pow 2) <= &2 * ((t - p) * Pm) /\
    abs(Sn0 * (&1 - ps)) <= Sm * (Ea + ea)` MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `abs(ea * Wc) <= ea * Wm` MP_TAC THENL
       [REWRITE_TAC[REAL_ABS_MUL] THEN
        SUBGOAL_THEN `abs ea = ea` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `&4 * (&1 / &2 + h) * eta * (I1c - I1n) = (&4 * (&1 / &2 + h) * eta) * (I1c - I1n)`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `&2 * eta * (t - p) * ns_pv Fn p eta pow 2 = (&2 * eta) * ((t - p) * ns_pv Fn p eta pow 2)`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f17: smoothness of the source integrands H Sq and Sn as maps of  *)
(* w (polynomial in the fields and their averages where F does not vanish),  *)
(* hence continuity along rays; the natural integral identities             *)
(* a_n L H_n = int_0^p H_n Sq_n and -bs_n L E_n = int_0^p Sn_n.            *)
(* ========================================================================= *)

let NS_T46P410B_HSQ_SN_SMOOTH = prove
 (`!h V (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     open V /\ ns_bp_star V /\ smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
     (!w:real^2. w IN V ==> ~(drop(Fp w) = &0))
     ==> smooth_map_on V (\w:real^2. lift(ns_profH Fp (w$1) (w$2) * ns_profSq h Fp U (w$1) (w$2))) /\
         smooth_map_on V (\w:real^2. lift(ns_profSn h U Pi (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on V (\w:real^2. lift(ns_avg U (w$1) (w$2))) /\
                smooth_map_on V (\w:real^2. lift(ns_avg_eta U (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_AVG_ETA_EQ] THEN CONJ_TAC THEN MATCH_MP_TAC NS_AVG_SMOOTH THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns_bp_star]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (partial_derivative 1 (Fp:real^2->real^1)) /\
                smooth_map_on V (partial_derivative 2 (Fp:real^2->real^1)) /\
                smooth_map_on V (partial_derivative 1 (U:real^2->real^1)) /\
                smooth_map_on V (partial_derivative 2 (U:real^2->real^1)) /\
                smooth_map_on V (partial_derivative 1 (Pi:real^2->real^1)) /\
                smooth_map_on V (partial_derivative 2 (Pi:real^2->real^1))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN `!f:real^2->real^1 X eta. f(vector[X;eta]) = f(vector[X;eta])` (K ALL_TAC) THENL
   [REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^2. lift(--(&2 * w$1 *
        (&1 - &2 * (&1 / &2 - h) * w$2 * ns_avg U (w$1) (w$2) -
         (&1 - w$2 pow 2) * ns_avg_eta U (w$1) (w$2)) *
        (drop(Fp w) + w$1 * drop(partial_derivative 1 Fp w))) -
        &2 * w$1 * h * (&1 - &2 * w$2 * drop(U w)) * drop(Fp w) -
        &2 * w$1 * ((&1 / &2 - h) * w$2 + (&1 - w$2 pow 2) * drop(U w)) *
        drop(partial_derivative 2 Fp w))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC; NS_T46P410_SMOOTH_LIFT_TAC THEN ASM_REWRITE_TAC[ETA_AX]] THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_profH; ns_profSq; ns_profW; ns_profl; ns_profHc; ns_pv; ns_pX; ns_peta; ns_dd;
                NS_T46P410_VECTOR2_ETA] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `~(drop((Fp:real^2->real^1) w) = &0)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; CONV_TAC REAL_FIELD];
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^2. lift(--((&1 - &2 * (&1 / &2 - h) * w$2 * ns_avg U (w$1) (w$2) -
         (&1 - w$2 pow 2) * ns_avg_eta U (w$1) (w$2)) * w$1 * drop(partial_derivative 1 U w)) -
        (&1 / &2 + h) * (&1 - &2 * w$2 * drop(U w)) * drop(U w) -
        ((&1 / &2 - h) * w$2 + (&1 - w$2 pow 2) * drop(U w)) * drop(partial_derivative 2 U w) -
        (&1 - w$2 pow 2) * drop(partial_derivative 2 Pi w) +
        &4 * (&1 / &2 + h) * w$2 * drop(Pi w) + &2 * w$2 * w$1 * drop(partial_derivative 1 Pi w))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC; NS_T46P410_SMOOTH_LIFT_TAC THEN ASM_REWRITE_TAC[ETA_AX]] THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_profSn; ns_profW; ns_profHc; ns_pv; ns_pX; ns_peta; ns_dd;
                NS_T46P410_VECTOR2_ETA] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC]);;

let NS_T46P410B_T0_INT_ID = prove
 (`!h (Pi0:real->real) V (Fp:real^2->real^1) (U:real^2->real^1) X eta.
     &0 <= h /\ h < &1 / &2 /\ abs eta <= &1 /\
     open V /\ ns_bp_star V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     smooth_map_on V (\w:real^2. lift(Pi0(w$2))) /\
     &0 < X /\ vector[X;eta]:real^2 IN V /\
     (!x. &0 <= x /\ x <= X ==> ~(ns_pv Fp x eta = &0)) /\
     ns_bp_T0thm h Fp U X eta = &0 /\ ns_bp_T0zm h Fp U (ns_bp_press Pi0 Fp) X eta = &0
     ==> real_integral (real_interval[&0,X]) (\x. ns_profH Fp x eta * ns_profSq h Fp U x eta) =
         ns_profa Fp X eta * ns_Lh h eta * ns_profH Fp X eta /\
         real_integral (real_interval[&0,X]) (\x. ns_profSn h U (p410_press Pi0 Fp) x eta) =
         --(ns_profbs Fp U X eta) * ns_Lh h eta * ns_profE Fp X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                 `U:real^2->real^1`; `X:real`; `eta:real`] NS_T46P410B_INT_FORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ns_pv Fp X eta = &0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_profH Fp X eta = &0) /\ ~(ns_profE Fp X eta = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_profH; ns_profE; REAL_ENTIRE; DE_MORGAN_THM] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SQRT_EQ_0] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_ps1m h Fp U X eta = ns_profa Fp X eta /\
                ns_bp_ps2m h Fp U (ns_bp_press Pi0 Fp) X eta = --(ns_profbs Fp U X eta)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_bp_T0thm h Fp U X eta = &0` THEN
    UNDISCH_TAC `ns_bp_T0zm h Fp U (ns_bp_press Pi0 Fp) X eta = &0` THEN
    REWRITE_TAC[ns_bp_T0thm; ns_bp_T0zm; REAL_ENTIRE] THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ns_bp_ps1m h Fp U X eta = ns_profa Fp X eta` THEN
  UNDISCH_TAC `ns_bp_ps2m h Fp U (ns_bp_press Pi0 Fp) X eta = --(ns_profbs Fp U X eta)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(ns_Lh h eta * ns_profH Fp X eta = &0) /\ ~(ns_Lh h eta * ns_profE Fp X eta = &0)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`real_integral (real_interval[&0,X]) (\x. ns_profH Fp x eta * ns_profSq h Fp U x eta)`,
           `I1:real`) THEN
  SPEC_TAC(`real_integral (real_interval[&0,X]) (\x. ns_profSn h U (p410_press Pi0 Fp) x eta)`,
           `I2:real`) THEN
  REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The setting of the construction: parameters, the natural profile (Fn, Un) *)
(* smooth and positive on a box around [0, b] x [-1,1], stress-free (T0 = 0) *)
(* on (0, psi_max], and the axis data Zs, Pi0 smooth near [-1,1].           *)
(* ------------------------------------------------------------------------- *)

let p410b_set = new_definition
 `p410b_set h (Pi0:real->real) t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1)
            (Un:real^2->real^1) e b <=>
    &0 < h /\ h < &1 / &100 /\ &0 < t1 /\ t1 <= &1 / &100 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\
    &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
    &0 < e /\ &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b /\
    smooth_map_on (ns_bp_box (--e) b (&1 + e)) Fn /\
    smooth_map_on (ns_bp_box (--e) b (&1 + e)) Un /\
    (!w:real^2. w IN ns_bp_box (--e) b (&1 + e) ==> &0 < drop(Fn w)) /\
    smooth_map_on (p410b_H e) (\w:real^2. lift(Zs(w$2))) /\
    smooth_map_on (p410b_H e) (\w:real^2. lift(Pi0(w$2))) /\
    (!eta. abs eta <= &1 ==> (Pi0 has_real_derivative real_derivative Pi0 eta) (atreal eta)) /\
    (!s eta. &0 < s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
             ==> ns_bp_T0thm h Fn Un s eta = &0 /\
                 ns_bp_T0zm h Fn Un (ns_bp_press Pi0 Fn) s eta = &0)`;;

let NS_T46P410B_SET_FACTS = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b
     ==> &0 < Lam /\ &0 < b /\ &0 < e /\
         open(ns_bp_box (--e) b (&1 + e)) /\ ns_bp_star(ns_bp_box (--e) b (&1 + e)) /\
         ns_bp_box (--e) b (&1 + e) SUBSET p410b_H e /\
         open(p410b_H e) /\ ns_bp_star(p410b_H e) /\ ns_bp_chalf (&0) SUBSET p410b_H e /\
         smooth_map_on (p410b_H e) (p410b_cF t1 k0 Lam Fn) /\
         smooth_map_on (p410b_H e) (p410b_vm t1 k0 tau Lam K Zs Fn Un) /\
         smooth_map_on (p410b_H e) (p410b_cU t1 k0 tau Lam K Zs Fn Un) /\
         (!w:real^2. w IN p410b_H e
                     ==> vector[p410b_psi t1 k0 Lam (w$1); w$2]:real^2 IN ns_bp_box (--e) b (&1 + e)) /\
         (!w:real^2. w IN p410b_H e ==> &0 < drop(p410b_cF t1 k0 Lam Fn w)) /\
         smooth_map_on (ns_bp_box (--e) b (&1 + e)) (\w:real^2. lift(Pi0(w$2))) /\
         smooth_map_on (p410b_H e) (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) /\
         smooth_map_on (ns_bp_box (--e) b (&1 + e)) (p410_press Pi0 Fn)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410b_set] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[REAL_EXP_POS_LT; REAL_LT_DIV; REAL_ARITH `&0 < &4`];
    ALL_TAC] THEN
  MP_TAC(SPEC `e:real` NS_T46P410B_H_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`] NS_T46P410B_CONS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e:real`; `b:real`] NS_T46P410B_PSI_IN_BOX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `open(ns_bp_box (--e) b (&1 + e)) /\ ns_bp_star(ns_bp_box (--e) b (&1 + e)) /\
                ns_bp_box (--e) b (&1 + e) SUBSET p410b_H e` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46P410_BOX_OPEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410_BOX_STAR THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[SUBSET; ns_bp_box; p410b_H; IN_ELIM_THM] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_bp_box (--e) b (&1 + e)) (\w:real^2. lift(Pi0(w$2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `p410b_H e` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `Fn:real^2->real^1`; `e:real`; `b:real`]
                 NS_T46P410B_CF_PD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:real^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN MATCH_MP_TAC REAL_LT_MUL THEN
    REWRITE_TAC[REAL_EXP_POS_LT] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`Pi0:real->real`; `p410b_cF t1 k0 Lam Fn`; `p410b_H e`] NS_T46P410B_PRESS_PX) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`Pi0:real->real`; `Fn:real^2->real^1`; `ns_bp_box (--e) b (&1 + e)`]
                  NS_T46P410B_PRESS_PX) THEN
    ASM_SIMP_TAC[]]);;

let NS_T46P410B_P1_G1 = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b t eta Um Uem.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     &0 < t /\ t <= &4 / Lam * exp t1 /\ abs eta <= &1 /\
     (!s. &0 <= s /\ s <= p410b_psi t1 k0 Lam t
          ==> abs(ns_pv Un s eta) <= Um /\ abs(ns_peta Un s eta) <= Uem)
     ==> abs(ns_profH (p410b_cF t1 k0 Lam Fn) t eta *
             ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta -
             (ns_profH Fn (p410b_psi t1 k0 Lam t) eta *
              ns_profSq h Fn Un (p410b_psi t1 k0 Lam t) eta) * p410b_psid t1 k0 Lam t)
         <= &2 * ns_pv Fn (p410b_psi t1 k0 Lam t) eta * t *
            (&2 * (Um + Uem) * p410b_lg Lam (p410b_Ea t1 k0 Lam) t *
             abs(ns_profl (p410b_cF t1 k0 Lam Fn) t eta) +
             abs(ns_profW h Un (p410b_psi t1 k0 Lam t) eta) *
             p410b_lg Lam (p410b_ea t1 k0 Lam) t *
             abs(ns_profa Fn (p410b_psi t1 k0 Lam t) eta) / &2 +
             (&2 * p410b_lg Lam (p410b_Ea t1 k0 Lam) t + p410b_lg Lam (p410b_ea t1 k0 Lam) t) *
             abs(ns_profSq h Fn Un (p410b_psi t1 k0 Lam t) eta))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  MP_TAC(SPECL [`h:real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `t:real`; `eta:real`;
                `Um:real`; `Uem:real`] NS_T46P410B_P1_SQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ARITH `h < &1 / &100 ==> h <= &1 / &2`] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN REWRITE_TAC[ns_pv] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `&0 < drop((Fn:real^2->real^1) w)`)) (concl th))) THEN
    SUBGOAL_THEN `vector[p410b_psi t1 k0 Lam t; eta]:real^2 =
                  vector[p410b_psi t1 k0 Lam ((vector[t;eta]:real^2)$1); (vector[t;eta]:real^2)$2]`
    SUBST1_TAC THENL [REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `t:real`; `eta:real`]
               NS_T46P410B_P1_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EAX_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam t` THEN
  ABBREV_TAC `ps = p410b_psid t1 k0 Lam t` THEN
  ABBREV_TAC `ea = p410b_lg Lam (p410b_ea t1 k0 Lam) t` THEN
  ABBREV_TAC `Ea = p410b_lg Lam (p410b_Ea t1 k0 Lam) t` THEN
  ABBREV_TAC `Sqc = ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta` THEN
  ABBREV_TAC `Sqn = ns_profSq h Fn Un p eta` THEN
  ABBREV_TAC `Fv = ns_pv Fn p eta` THEN
  SUBGOAL_THEN `&0 <= Fv` ASSUME_TAC THENL
   [EXPAND_TAC "Fv" THEN EXPAND_TAC "p" THEN REWRITE_TAC[ns_pv] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `&0 < drop((Fn:real^2->real^1) w)`)) (concl th))) THEN
    SUBGOAL_THEN `vector[p410b_psi t1 k0 Lam t; eta]:real^2 =
                  vector[p410b_psi t1 k0 Lam ((vector[t;eta]:real^2)$1); (vector[t;eta]:real^2)$2]`
    SUBST1_TAC THENL [REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_profH (p410b_cF t1 k0 Lam Fn) t eta * Sqc - (ns_profH Fn p eta * Sqn) * ps =
                &2 * Fv * (t * (Sqc - Sqn) + (t - p * ps) * Sqn)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_profH] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= t - p * ps /\ t - p * ps <= t * (&2 * Ea + ea)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN EXPAND_TAC "ps" THEN EXPAND_TAC "Ea" THEN EXPAND_TAC "ea" THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `Bq = &2 * (Um + Uem) * Ea * abs(ns_profl (p410b_cF t1 k0 Lam Fn) t eta) +
                    abs(ns_profW h Un p eta) * ea * abs(ns_profa Fn p eta) / &2` THEN
  SUBGOAL_THEN `abs(t * (Sqc - Sqn) + (t - p * ps) * Sqn) <= t * (Bq + (&2 * Ea + ea) * abs Sqn)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(t * (Sqc - Sqn)) <= t * Bq /\
                  abs((t - p * ps) * Sqn) <= (t * (&2 * Ea + ea)) * abs Sqn` MP_TAC THENL
     [CONJ_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THENL
       [SUBGOAL_THEN `abs t = t` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
  SUBGOAL_THEN `abs Fv = Fv` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(&2 * Fv) * x = &2 * Fv * x`; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH `a <= b ==> b = c ==> a <= c`)) THEN
  EXPAND_TAC "Bq" THEN REAL_ARITH_TAC);;

let NS_T46P410B_INT_SPLIT_BOUND = prove
 (`!(g:real->real) a c b B.
     a <= c /\ c <= b /\ g real_integrable_on real_interval[a,b] /\
     (!t. a <= t /\ t <= c ==> g t = &0) /\ (!t. c <= t /\ t <= b ==> abs(g t) <= B)
     ==> abs(real_integral (real_interval[a,b]) g) <= B * (b - c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `a:real`; `b:real`; `c:real`] REAL_INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `real_integral (real_interval[a,c]) (g:real->real) = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `real_integral (real_interval[a,c]) (\t:real. &0)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LID] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN
  EXISTS_TAC `g:real->real` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((g:real->real) c)` THEN
    REWRITE_TAC[REAL_ABS_POS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `b:real`] THEN ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_MESON_TAC[]]);;

let NS_T46P410B_LGE_ZERO = prove
 (`!t1 k0 Lam X.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\ X <= &4 / Lam
     ==> p410b_lg Lam (p410b_ea t1 k0 Lam) X = &0 /\ p410b_lg Lam (p410b_Ea t1 k0 Lam) X = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_PROPS) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_INT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`Lam:real`; `p410b_ea t1 k0 Lam`] NS_T46P410B_LG);
    MP_TAC(ISPECL [`Lam:real`; `p410b_Ea t1 k0 Lam`] NS_T46P410B_LG)] THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 < &3 * Lam ==> &0 < Lam`]);;

let NS_T46P410B_PROD3_LE = prove
 (`!a b c A B C. &0 <= a /\ a <= A /\ &0 <= b /\ b <= B /\ &0 <= c /\ c <= C
                 ==> a * b * c <= A * B * C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]);;

let NS_T46P410B_BRACKET_LE = prove
 (`!U1 E1 l1 W1 e1 a1 S1 eaX Lm Wm Am Qm F1 Fmax t X.
     &0 <= U1 /\ &0 <= E1 /\ E1 <= eaX /\ &0 <= e1 /\ e1 <= eaX /\
     abs l1 <= Lm /\ abs W1 <= Wm /\ abs a1 <= Am /\ abs S1 <= Qm /\
     &0 <= F1 /\ F1 <= Fmax /\ &0 < t /\ t <= X
     ==> &2 * F1 * t * (&2 * U1 * E1 * abs l1 + abs W1 * e1 * abs a1 / &2 + (&2 * E1 + e1) * abs S1)
         <= (&2 * Fmax * X) * ((&2 * U1 * Lm + Wm * Am / &2 + &3 * Qm) * eaX)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `E1 * abs l1 <= eaX * Lm` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `U1 * (E1 * abs l1) <= U1 * (eaX * Lm)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs W1 * e1 * abs a1 <= Wm * eaX * Am` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_PROD3_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * E1 + e1) * abs S1 <= (&3 * eaX) * Qm` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= U1 * (E1 * abs l1) /\ &0 <= abs W1 * e1 * abs a1 /\ &0 <= (&2 * E1 + e1) * abs S1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `F1 * t <= Fmax * X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= F1 * t` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * F1 * t) * (&2 * U1 * E1 * abs l1 + abs W1 * e1 * abs a1 / &2 + (&2 * E1 + e1) * abs S1)
                <= (&2 * Fmax * X) * ((&2 * U1 * Lm + Wm * Am / &2 + &3 * Qm) * eaX)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_T46P410B_EAX_AT = prove
 (`!t1 k0 Lam t X.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &4 / Lam <= t /\ t <= X /\ log(X * Lam / &4) <= &1
     ==> &0 <= p410b_lg Lam (p410b_ea t1 k0 Lam) t /\
         p410b_lg Lam (p410b_ea t1 k0 Lam) t <= p410b_lg Lam (p410b_ea t1 k0 Lam) X /\
         &0 <= p410b_lg Lam (p410b_Ea t1 k0 Lam) t /\
         p410b_lg Lam (p410b_Ea t1 k0 Lam) t <= p410b_lg Lam (p410b_ea t1 k0 Lam) X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EAX_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `log(t * Lam / &4) * p410b_lg Lam (p410b_ea t1 k0 Lam) t` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x * a <= &1 * b ==> x * a <= b`) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&1 <= t * Lam / &4 /\ t * Lam / &4 <= X * Lam / &4` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_T46P410B_XL] THEN
    REWRITE_TAC[REAL_ARITH `&4 * &1 / Lam = &4 / Lam`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&4 * (X * Lam / &4) / Lam = X` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log(X * Lam / &4)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410B_DIV_BOUND = prove
 (`!N D N0 D0. &0 < D0 /\ D0 <= D /\ abs N <= N0 ==> abs(N / D) <= N0 / D0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_DIV] THEN
  SUBGOAL_THEN `abs D = D` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410B_DIV_MONO2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_T46P410B_POS_TAC =
  REPEAT((MATCH_MP_TAC REAL_LE_MUL ORELSE MATCH_MP_TAC REAL_LT_MUL ORELSE
          MATCH_MP_TAC REAL_LE_ADD ORELSE MATCH_MP_TAC REAL_LE_DIV ORELSE
          MATCH_MP_TAC REAL_LT_DIV) THEN CONJ_TAC) THEN
  TRY ASM_REAL_ARITH_TAC;;

let NS_T46P410B_P1_DEV1 = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b X eta Um Uem Lm Wm Am Qm Fmin Fmax.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     &4 / Lam < X /\ X <= &4 / Lam * exp t1 /\ abs eta <= &1 /\
     (!s. &0 <= s /\ s <= p410b_psi t1 k0 Lam X
          ==> abs(ns_pv Un s eta) <= Um /\ abs(ns_peta Un s eta) <= Uem) /\
     (!t. &4 / Lam <= t /\ t <= X
          ==> abs(ns_profl (p410b_cF t1 k0 Lam Fn) t eta) <= Lm /\
              abs(ns_profW h Un (p410b_psi t1 k0 Lam t) eta) <= Wm /\
              abs(ns_profa Fn (p410b_psi t1 k0 Lam t) eta) <= Am /\
              abs(ns_profSq h Fn Un (p410b_psi t1 k0 Lam t) eta) <= Qm /\
              ns_pv Fn (p410b_psi t1 k0 Lam t) eta <= Fmax) /\
     &0 < Fmin /\ Fmin <= ns_pv Fn (p410b_psi t1 k0 Lam X) eta
     ==> abs(ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta -
             ns_profa Fn (p410b_psi t1 k0 Lam X) eta)
         <= &50 / &49 * Fmax / Fmin *
            (X * (&2 * (Um + Uem) * Lm + Wm * Am / &2 + &3 * Qm) + Am) *
            log(X * Lam / &4) * p410b_lg Lam (p410b_ea t1 k0 Lam) X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EAX_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `abs(ns_profl (p410b_cF t1 k0 Lam Fn) t eta) <= Lm`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= Um /\ &0 <= Uem` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `&0` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `abs(ns_pv Un s eta) <= Um`)) (concl th))) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Lm /\ &0 <= Wm /\ &0 <= Am /\ &0 <= Qm` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_ABS_POS; REAL_LE_TRANS]; ALL_TAC] THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam X` THEN
  SUBGOAL_THEN `&0 < p /\ p <= X /\ X - p <= X * p410b_lg Lam (p410b_Ea t1 k0 Lam) X`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN CONJ_TAC THENL
     [REWRITE_TAC[p410b_psi] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `x - p410b_psi t1 k0 Lam x`)) (concl th) &&
        not (can (find_term ((=) `p410b_psid t1 k0 Lam x`)) (concl th)))) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `y = log(X * Lam / &4)` THEN
  ABBREV_TAC `ea = p410b_lg Lam (p410b_ea t1 k0 Lam) X` THEN
  ABBREV_TAC `Ea = p410b_lg Lam (p410b_Ea t1 k0 Lam) X` THEN
  SUBGOAL_THEN `&0 <= y /\ y <= &1 /\ Ea <= y * ea /\ &0 <= ea /\ ea <= &1 /\ &0 <= Ea /\
                X - &4 / Lam <= X * y` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= X * Lam / &4 /\ X * Lam / &4 <= exp t1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NS_T46P410B_XL] THEN
      REWRITE_TAC[REAL_ARITH `&4 * &1 / Lam = &4 / Lam`] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= y /\ y <= t1` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
        GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THENL
     [EXPAND_TAC "Ea" THEN EXPAND_TAC "y" THEN EXPAND_TAC "ea" THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `log(X * Lam / &4)`)) (concl th) &&
        can (find_term ((=) `p410b_lg Lam (p410b_Ea t1 k0 Lam) X`)) (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      EXPAND_TAC "ea" THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "ea" THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "Ea" THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `&4 / Lam = X * exp(--y)` SUBST1_TAC THENL
       [EXPAND_TAC "y" THEN REWRITE_TAC[REAL_EXP_NEG] THEN
        SUBGOAL_THEN `exp(log(X * Lam / &4)) = X * Lam / &4` SUBST1_TAC THENL
         [MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MP_TAC(SPEC `y:real` NS_T46P410B_EXP_NEG_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `X * (&1 - y) <= X * q ==> X - X * q <= X * y`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* integral forms *)
  ABBREV_TAC `Fc = p410b_cF t1 k0 Lam Fn` THEN
  ABBREV_TAC `Uc = p410b_cU t1 k0 tau Lam K Zs Fn Un` THEN
  ABBREV_TAC `Bx = ns_bp_box (--e) b (&1 + e)` THEN
  SUBGOAL_THEN `!x. x IN p410b_H e ==> ~(drop(Fc x) = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN Bx ==> ~(drop((Fn:real^2->real^1) x) = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= X ==> vector[x;eta]:real^2 IN p410b_H e`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= p ==> vector[x;eta]:real^2 IN Bx` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `vector[p;eta]:real^2 IN Bx` MP_TAC THENL
     [EXPAND_TAC "p" THEN
      SUBGOAL_THEN `vector[p410b_psi t1 k0 Lam X; eta]:real^2 =
                    vector[p410b_psi t1 k0 Lam ((vector[X;eta]:real^2)$1); (vector[X;eta]:real^2)$2]`
      SUBST1_TAC THENL [REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "Bx" THEN REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `p410b_H e`; `Fc:real^2->real^1`; `Uc:real^2->real^1`;
                 `X:real`; `eta:real`] NS_T46P410B_INT_FORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `ns_bp_T0thm h Fn Un p eta = &0 /\ ns_bp_T0zm h Fn Un (ns_bp_press Pi0 Fn) p eta = &0`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ns_bp_T0thm h Fn Un s eta`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "p" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&4 / Lam <= p410b_psi t1 k0 Lam X`)) (concl th) &&
      can (find_term ((=) `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `Bx:real^2->bool`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                 `p:real`; `eta:real`] NS_T46P410B_T0_INT_ID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1)] THEN
  ABBREV_TAC `fn = \s. ns_profH Fn s eta * ns_profSq h Fn Un s eta` THEN
  ABBREV_TAC `fc = \s. ns_profH Fc s eta * ns_profSq h Fc Uc s eta` THEN
  SUBGOAL_THEN `fn real_continuous_on real_interval[&0,p] /\ fc real_continuous_on real_interval[&0,X]`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `Bx:real^2->bool`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                   `p410_press Pi0 (Fn:real^2->real^1)`] NS_T46P410B_HSQ_SN_SMOOTH) THEN
    MP_TAC(ISPECL [`h:real`; `p410b_H e`; `Fc:real^2->real^1`; `Uc:real^2->real^1`;
                   `p410_press Pi0 (Fc:real^2->real^1)`] NS_T46P410B_HSQ_SN_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN CONJ_TAC THENL
     [EXPAND_TAC "fn" THEN
      MP_TAC(ISPECL [`Bx:real^2->bool`;
        `\w:real^2. lift(ns_profH Fn (w$1) (w$2) * ns_profSq h Fn Un (w$1) (w$2))`;
        `eta:real`; `real_interval[&0,p]`] NSMF_PV_CONT);
      EXPAND_TAC "fc" THEN
      MP_TAC(ISPECL [`p410b_H e`;
        `\w:real^2. lift(ns_profH Fc (w$1) (w$2) * ns_profSq h Fc Uc (w$1) (w$2))`;
        `eta:real`; `real_interval[&0,X]`] NSMF_PV_CONT)] THEN
    ASM_SIMP_TAC[IN_REAL_INTERVAL; ns_pv; VECTOR_2; LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `fn:real->real`; `X:real`] NS_T46P410B_PSI_SUBST) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
  ABBREV_TAC `Ic = real_integral (real_interval[&0,X]) fc` THEN
  ABBREV_TAC `In = real_integral (real_interval[&0,p]) fn` THEN
  SUBGOAL_THEN `((\t. fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t) has_real_integral (Ic - In))
                (real_interval[&0,X])` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "Ic" THEN REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* pointwise: zero below X0, bounded on [X0, X] *)
  ABBREV_TAC `G = &2 * (Um + Uem) * Lm + Wm * Am / &2 + &3 * Qm` THEN
  SUBGOAL_THEN `!t. &0 < t /\ t <= X
                    ==> abs(fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t) <=
                        &2 * ns_pv Fn (p410b_psi t1 k0 Lam t) eta * t *
                        (&2 * (Um + Uem) * p410b_lg Lam (p410b_Ea t1 k0 Lam) t *
                         abs(ns_profl Fc t eta) +
                         abs(ns_profW h Un (p410b_psi t1 k0 Lam t) eta) *
                         p410b_lg Lam (p410b_ea t1 k0 Lam) t *
                         abs(ns_profa Fn (p410b_psi t1 k0 Lam t) eta) / &2 +
                         (&2 * p410b_lg Lam (p410b_Ea t1 k0 Lam) t + p410b_lg Lam (p410b_ea t1 k0 Lam) t) *
                         abs(ns_profSq h Fn Un (p410b_psi t1 k0 Lam t) eta))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "fc" THEN EXPAND_TAC "fn" THEN BETA_TAC THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `t:real`; `eta:real`; `Um:real`; `Uem:real`] NS_T46P410B_P1_G1) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `s:real` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `p410b_psi t1 k0 Lam t` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `p410b_psi t1 k0 Lam t <= p`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. &0 <= t /\ t <= &4 / Lam
                    ==> fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN ASM_CASES_TAC `t = &0` THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "fc" THEN EXPAND_TAC "fn" THEN
      REWRITE_TAC[ns_profH; p410b_psi; REAL_MUL_LZERO; REAL_MUL_RZERO] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `t:real`] NS_T46P410B_LGE_ZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t`)) (concl th) &&
      can (find_term ((=) `abs(ns_profl Fc t eta)`)) (concl th))) THEN
    REWRITE_TAC[ASSUME `p410b_lg Lam (p410b_ea t1 k0 Lam) t = &0`;
                ASSUME `p410b_lg Lam (p410b_Ea t1 k0 Lam) t = &0`;
                REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID; real_div] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. &4 / Lam <= t /\ t <= X
                    ==> abs(fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t) <=
                        (&2 * Fmax * X) * (G * ea)` ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t`)) (concl th) &&
      can (find_term ((=) `abs(ns_profl Fc t eta)`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `abs(ns_profl Fc t eta) <= Lm`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `&0 <= Um /\ &0 <= Uem` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&0` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `abs(ns_pv Un s eta) <= Um`)) (concl th))) THEN
      ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= ns_pv Fn (p410b_psi t1 k0 Lam t) eta` ASSUME_TAC THENL
     [REWRITE_TAC[ns_pv] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `&0 < drop((Fn:real^2->real^1) w)`)) (concl th))) THEN
      SUBGOAL_THEN `vector[p410b_psi t1 k0 Lam t; eta]:real^2 =
                    vector[p410b_psi t1 k0 Lam ((vector[t;eta]:real^2)$1); (vector[t;eta]:real^2)$2]`
      SUBST1_TAC THENL [REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `t:real`; `X:real`] NS_T46P410B_EAX_AT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXPAND_TAC "G" THEN MATCH_MP_TAC NS_T46P410B_BRACKET_LE THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the integral of the difference *)
  SUBGOAL_THEN `abs(Ic - In) <= ((&2 * Fmax * X) * (G * ea)) * (X - &4 / Lam)` ASSUME_TAC THENL
   [SUBGOAL_THEN `Ic - In = real_integral (real_interval[&0,X])
                    (\t. fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t)` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410B_INT_SPLIT_BOUND THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC `Ic - In:real` THEN
      ASM_REWRITE_TAC[];
      BETA_TAC THEN ASM_SIMP_TAC[];
      BETA_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `X:real`; `eta:real`]
               NS_T46P410B_P1_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_profH Fc X eta = &2 * X * ns_pv Fn p eta /\
                ns_profH Fn p eta = &2 * p * ns_pv Fn p eta` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_profH] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Fv = ns_pv Fn p eta` THEN ABBREV_TAC `an = ns_profa Fn p eta` THEN
  ABBREV_TAC `L = ns_Lh h eta` THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `&49 / &50 <= L` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[ns_Lh] THEN
    SUBGOAL_THEN `h * eta pow 2 <= h * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `Ic / (L * &2 * X * Fv) - an = (Ic - X / p * In) / (L * &2 * X * Fv)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `In:real`)) THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ns_profH Fn p eta`)) THEN
    UNDISCH_TAC `&0 < p` THEN UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < L` THEN
    UNDISCH_TAC `Fmin <= Fv` THEN UNDISCH_TAC `&0 < Fmin` THEN
    REPEAT DISCH_TAC THEN SUBGOAL_THEN `~(Fv = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < p` THEN UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < L` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(((&2 * Fmax * X) * (G * ea)) * (X * y) + &2 * (X * y * ea) * Am * Fmax) /
              (&49 / &50 * &2 * X * Fmin)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_DIV_BOUND THEN REPEAT CONJ_TAC THENL
     [NS_T46P410B_POS_TAC;
      REWRITE_TAC[REAL_ARITH `a * &2 * X * ff = (a * &2 * X) * ff`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `Ic - X / p * In = (Ic - In) - ((X - p) / p) * In` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < p` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `abs a <= A /\ abs b <= B ==> abs(a - b) <= A + B`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `((&2 * Fmax * X) * (G * ea)) * (X - &4 / Lam)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "G" THEN
      NS_T46P410B_POS_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `In:real`)) THEN
      FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `ns_profH Fn p eta`)) THEN
      SUBGOAL_THEN `(X - p) / p * (an * L * &2 * p * Fv) = &2 * ((X - p) * (an * L * Fv))`
      SUBST1_TAC THENL [UNDISCH_TAC `&0 < p` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
      REWRITE_TAC[REAL_ARITH `&2 * (X * y * ea) * Am * Fmax = &2 * ((X * y * ea) * (Am * Fmax))`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_ABS_MUL] THEN MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= c ==> abs x <= c`) THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `X * Ea` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[REAL_ARITH `X * y * ea = X * (y * ea)`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN `abs(an * L * Fv) <= Am * &1 * Fmax` MP_TAC THENL
         [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC NS_T46P410B_PROD3_LE THEN
          REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
          REAL_ARITH_TAC]]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < Fmin` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* First collar, fine deviation of ps2 (moment form):                        *)
(*   L E(X) (ps2m + bs_n(p) sqrt(p / X)) = int_0^X (Sn - Sn_n(psi) psi'),    *)
(* p = psi(X); the integrand vanishes below X0 = 4 / Lam and is O(ea).        *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_INT_SPLIT_BOUND0 = prove
 (`!(g:real->real) a c b B.
     a <= c /\ c <= b /\ g real_integrable_on real_interval[a,b] /\
     (!t. a < t /\ t <= c ==> g t = &0) /\ (!t. c <= t /\ t <= b ==> abs(g t) <= B)
     ==> abs(real_integral (real_interval[a,b]) g) <= B * (b - c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `real_integral (real_interval[a,b]) g =
                real_integral (real_interval[a,b]) (\t. if t = a then &0 else (g:real->real) t)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{a:real}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410B_INT_SPLIT_BOUND THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`g:real->real`; `\t. if t = a then &0 else (g:real->real) t`; `{a:real}`;
                   `real_interval[a,b]`] REAL_INTEGRABLE_SPIKE) THEN
    ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING] THEN SIMP_TAC[];
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs((g:real->real) c)` THEN REWRITE_TAC[REAL_ABS_POS] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410B_BRACKET2_LE = prove
 (`!D Dm W Wm S Sm U Ea ea e P d X.
     &0 <= D /\ D <= Dm /\ &0 <= W /\ W <= Wm /\ &0 <= S /\ S <= Sm /\ &0 <= U /\
     &0 <= Ea /\ Ea <= e /\ &0 <= ea /\ ea <= e /\ &0 <= P /\ &0 <= d /\ d <= X * e
     ==> D * (&2 * U * Ea + ea * W) + P * d + S * (Ea + ea) <=
         (Dm * (&2 * U + Wm) + P * X + &2 * Sm) * e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `U * Ea <= U * e /\ ea * W <= e * Wm` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `D * (&2 * U * Ea + ea * W) <= Dm * ((&2 * U + Wm) * e)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_ARITH `&2 * U * Ea = &2 * (U * Ea)`] THEN MATCH_MP_TAC REAL_LE_MUL THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `P * d <= P * (X * e)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `S * (Ea + ea) <= Sm * (&2 * e)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46P410B_P1_DEV2 = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b X eta Um Uem Pm Pem Dm Wm Sm Fmin.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     &4 / Lam < X /\ X <= &4 / Lam * exp t1 /\ abs eta <= &1 /\
     (!s. &0 <= s /\ s <= p410b_psi t1 k0 Lam X
          ==> abs(ns_pv Un s eta) <= Um /\ abs(ns_peta Un s eta) <= Uem /\
              abs(ns_pv Fn s eta pow 2) <= Pm /\
              abs(&2 * ns_pv Fn s eta * ns_peta Fn s eta) <= Pem) /\
     (!t. &4 / Lam <= t /\ t <= X
          ==> abs(p410b_psi t1 k0 Lam t * ns_pX Un (p410b_psi t1 k0 Lam t) eta) <= Dm /\
              abs(ns_profW h (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta) <= Wm /\
              abs(ns_profSn h Un (p410_press Pi0 Fn) (p410b_psi t1 k0 Lam t) eta) <= Sm) /\
     &0 < Fmin /\ Fmin <= ns_pv Fn (p410b_psi t1 k0 Lam X) eta
     ==> abs(ns_bp_ps2m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta +
             ns_profbs Fn Un (p410b_psi t1 k0 Lam X) eta * sqrt(p410b_psi t1 k0 Lam X / X))
         <= &50 / &49 * (Dm * (&2 * (Um + Uem) + Wm) + (&3 * Pem + &15 * Pm) * X + &2 * Sm) *
            X * log(X * Lam / &4) * p410b_lg Lam (p410b_ea t1 k0 Lam) X / (sqrt(&2 * X) * Fmin)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EAX_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `abs(ns_profW h (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta) <= Wm`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `&0` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `abs(ns_pv Un s eta) <= Um`)) (concl th))) THEN
  REWRITE_TAC[REAL_LE_REFL] THEN ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= Um /\ &0 <= Uem /\ &0 <= Pm /\ &0 <= Pem /\ &0 <= Dm /\ &0 <= Wm /\ &0 <= Sm`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_ABS_POS; REAL_LE_TRANS]; ALL_TAC] THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam X` THEN
  SUBGOAL_THEN `&0 < p /\ p <= X /\ X - p <= X * p410b_lg Lam (p410b_Ea t1 k0 Lam) X`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN CONJ_TAC THENL
     [REWRITE_TAC[p410b_psi] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `x - p410b_psi t1 k0 Lam x`)) (concl th) &&
        not (can (find_term ((=) `p410b_psid t1 k0 Lam x`)) (concl th)))) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `y = log(X * Lam / &4)` THEN
  ABBREV_TAC `ea = p410b_lg Lam (p410b_ea t1 k0 Lam) X` THEN
  ABBREV_TAC `Ea = p410b_lg Lam (p410b_Ea t1 k0 Lam) X` THEN
  SUBGOAL_THEN `&0 <= y /\ y <= &1 /\ Ea <= y * ea /\ &0 <= ea /\ ea <= &1 /\ &0 <= Ea /\
                X - &4 / Lam <= X * y` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= X * Lam / &4 /\ X * Lam / &4 <= exp t1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NS_T46P410B_XL] THEN
      REWRITE_TAC[REAL_ARITH `&4 * &1 / Lam = &4 / Lam`] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= y /\ y <= t1` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
        GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THENL
     [EXPAND_TAC "Ea" THEN EXPAND_TAC "y" THEN EXPAND_TAC "ea" THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `log(X * Lam / &4)`)) (concl th) &&
        can (find_term ((=) `p410b_lg Lam (p410b_Ea t1 k0 Lam) X`)) (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      EXPAND_TAC "ea" THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "ea" THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "Ea" THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `&4 / Lam = X * exp(--y)` SUBST1_TAC THENL
       [EXPAND_TAC "y" THEN REWRITE_TAC[REAL_EXP_NEG] THEN
        SUBGOAL_THEN `exp(log(X * Lam / &4)) = X * Lam / &4` SUBST1_TAC THENL
         [MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MP_TAC(SPEC `y:real` NS_T46P410B_EXP_NEG_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `X * (&1 - y) <= X * q ==> X - X * q <= X * y`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* integral forms *)
  ABBREV_TAC `Fc = p410b_cF t1 k0 Lam Fn` THEN
  ABBREV_TAC `Uc = p410b_cU t1 k0 tau Lam K Zs Fn Un` THEN
  ABBREV_TAC `Bx = ns_bp_box (--e) b (&1 + e)` THEN
  SUBGOAL_THEN `!x. x IN p410b_H e ==> ~(drop(Fc x) = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN Bx ==> ~(drop((Fn:real^2->real^1) x) = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= X ==> vector[x;eta]:real^2 IN p410b_H e`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= p ==> vector[x;eta]:real^2 IN Bx` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `vector[p;eta]:real^2 IN Bx` MP_TAC THENL
     [EXPAND_TAC "p" THEN
      SUBGOAL_THEN `vector[p410b_psi t1 k0 Lam X; eta]:real^2 =
                    vector[p410b_psi t1 k0 Lam ((vector[X;eta]:real^2)$1); (vector[X;eta]:real^2)$2]`
      SUBST1_TAC THENL [REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "Bx" THEN REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `p410b_H e`; `Fc:real^2->real^1`; `Uc:real^2->real^1`;
                 `X:real`; `eta:real`] NS_T46P410B_INT_FORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN `ns_bp_T0thm h Fn Un p eta = &0 /\ ns_bp_T0zm h Fn Un (ns_bp_press Pi0 Fn) p eta = &0`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ns_bp_T0thm h Fn Un s eta`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "p" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&4 / Lam <= p410b_psi t1 k0 Lam X`)) (concl th) &&
      can (find_term ((=) `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `Bx:real^2->bool`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                 `p:real`; `eta:real`] NS_T46P410B_T0_INT_ID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  ABBREV_TAC `fn = \s. ns_profSn h Un (p410_press Pi0 Fn) s eta` THEN
  ABBREV_TAC `fc = \s. ns_profSn h Uc (p410_press Pi0 Fc) s eta` THEN
  SUBGOAL_THEN `fn real_continuous_on real_interval[&0,p] /\ fc real_continuous_on real_interval[&0,X]`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `Bx:real^2->bool`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                   `p410_press Pi0 (Fn:real^2->real^1)`] NS_T46P410B_HSQ_SN_SMOOTH) THEN
    MP_TAC(ISPECL [`h:real`; `p410b_H e`; `Fc:real^2->real^1`; `Uc:real^2->real^1`;
                   `p410_press Pi0 (Fc:real^2->real^1)`] NS_T46P410B_HSQ_SN_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN CONJ_TAC THENL
     [EXPAND_TAC "fn" THEN
      MP_TAC(ISPECL [`Bx:real^2->bool`;
        `\w:real^2. lift(ns_profSn h Un (p410_press Pi0 Fn) (w$1) (w$2))`;
        `eta:real`; `real_interval[&0,p]`] NSMF_PV_CONT);
      EXPAND_TAC "fc" THEN
      MP_TAC(ISPECL [`p410b_H e`;
        `\w:real^2. lift(ns_profSn h Uc (p410_press Pi0 Fc) (w$1) (w$2))`;
        `eta:real`; `real_interval[&0,X]`] NSMF_PV_CONT)] THEN
    ASM_SIMP_TAC[IN_REAL_INTERVAL; ns_pv; VECTOR_2; LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `fn:real->real`; `X:real`] NS_T46P410B_PSI_SUBST) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
  ABBREV_TAC `Ic = real_integral (real_interval[&0,X]) fc` THEN
  ABBREV_TAC `In = real_integral (real_interval[&0,p]) fn` THEN
  SUBGOAL_THEN `((\t. fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t) has_real_integral (Ic - In))
                (real_interval[&0,X])` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "Ic" THEN REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* pointwise bound on (0, X] *)
  SUBGOAL_THEN `!t. &0 < t /\ t <= X
      ==> abs(fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t) <=
          abs(p410b_psi t1 k0 Lam t * ns_pX Un (p410b_psi t1 k0 Lam t) eta) *
          (&2 * (Um + Uem) * p410b_lg Lam (p410b_Ea t1 k0 Lam) t +
           p410b_lg Lam (p410b_ea t1 k0 Lam) t * abs(ns_profW h Uc t eta)) +
          (&3 * Pem + &15 * Pm) * (t - p410b_psi t1 k0 Lam t) +
          abs(ns_profSn h Un (p410_press Pi0 Fn) (p410b_psi t1 k0 Lam t) eta) *
          (p410b_lg Lam (p410b_Ea t1 k0 Lam) t + p410b_lg Lam (p410b_ea t1 k0 Lam) t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN EXPAND_TAC "fc" THEN EXPAND_TAC "fn" THEN BETA_TAC THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `t:real`; `eta:real`; `Um:real`; `Uem:real`; `Pm:real`; `Pem:real`;
                  `abs(p410b_psi t1 k0 Lam t * ns_pX Un (p410b_psi t1 k0 Lam t) eta)`;
                  `abs(ns_profW h Uc t eta)`;
                  `abs(ns_profSn h Un (p410_press Pi0 Fn) (p410b_psi t1 k0 Lam t) eta)`]
                 NS_T46P410B_P1_SN) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `real_derivative (Pi0:real->real)`)) (concl th))) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `s:real` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `p410b_psi t1 k0 Lam t` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `p410b_psi t1 k0 Lam t <= p`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* zero on (0, X0] *)
  SUBGOAL_THEN `!t. &0 < t /\ t <= &4 / Lam
                    ==> fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `t:real`] NS_T46P410B_LGE_ZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `p410b_psi t1 k0 Lam t = t` ASSUME_TAC THENL
     [REWRITE_TAC[p410b_psi; ASSUME `p410b_lg Lam (p410b_Ea t1 k0 Lam) t = &0`;
                  REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t`)) (concl th) &&
      can (find_term ((=) `abs(ns_profW h Uc t eta)`)) (concl th))) THEN
    REWRITE_TAC[ASSUME `p410b_lg Lam (p410b_ea t1 k0 Lam) t = &0`;
                ASSUME `p410b_lg Lam (p410b_Ea t1 k0 Lam) t = &0`;
                ASSUME `p410b_psi t1 k0 Lam t = t`;
                REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID; REAL_SUB_REFL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `G = Dm * (&2 * (Um + Uem) + Wm) + (&3 * Pem + &15 * Pm) * X + &2 * Sm` THEN
  SUBGOAL_THEN `!t. &4 / Lam <= t /\ t <= X
                    ==> abs(fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t) <= G * ea`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t`)) (concl th) &&
      can (find_term ((=) `abs(ns_profW h Uc t eta)`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `abs(ns_profW h Uc t eta) <= Wm`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `t:real`; `X:real`] NS_T46P410B_EAX_AT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `&0 <= t - p410b_psi t1 k0 Lam t /\ t - p410b_psi t1 k0 Lam t <= X * ea`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `x - p410b_psi t1 k0 Lam x`)) (concl th) &&
        not (can (find_term ((=) `p410b_psid t1 k0 Lam x`)) (concl th)))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `t * p410b_lg Lam (p410b_Ea t1 k0 Lam) t` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "G" THEN MATCH_MP_TAC NS_T46P410B_BRACKET2_LE THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the integral of the difference *)
  SUBGOAL_THEN `abs(Ic - In) <= (G * ea) * (X - &4 / Lam)` ASSUME_TAC THENL
   [SUBGOAL_THEN `Ic - In = real_integral (real_interval[&0,X])
                    (\t. fc t - fn(p410b_psi t1 k0 Lam t) * p410b_psid t1 k0 Lam t)` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410B_INT_SPLIT_BOUND0 THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC `Ic - In:real` THEN
      ASM_REWRITE_TAC[];
      BETA_TAC THEN ASM_SIMP_TAC[];
      BETA_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `X:real`; `eta:real`]
               NS_T46P410B_P1_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_profE Fc X eta = sqrt(&2 * X) * ns_pv Fn p eta /\
                ns_profE Fn p eta = sqrt(&2 * p) * ns_pv Fn p eta` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_profE] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Fv = ns_pv Fn p eta` THEN ABBREV_TAC `bs = ns_profbs Fn Un p eta` THEN
  ABBREV_TAC `L = ns_Lh h eta` THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `&49 / &50 <= L` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[ns_Lh] THEN
    SUBGOAL_THEN `h * eta pow 2 <= h * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * X) /\ &0 < sqrt X /\ &0 < sqrt p /\ &0 < sqrt(&2)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Ic / (L * sqrt(&2 * X) * Fv) + bs * sqrt(p / X) =
                (Ic - In) / (L * sqrt(&2 * X) * Fv)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `In:real`)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SQRT_MUL; SQRT_DIV] THEN
    SUBGOAL_THEN `~(Fv = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < sqrt X` THEN UNDISCH_TAC `&0 < sqrt p` THEN UNDISCH_TAC `&0 < sqrt(&2)` THEN
    UNDISCH_TAC `&0 < L` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(G * ea * X * y) / (&49 / &50 * sqrt(&2 * X) * Fmin)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_DIV_BOUND THEN REPEAT CONJ_TAC THENL
     [NS_T46P410B_POS_TAC;
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [REAL_ARITH_TAC; ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(G * ea) * (X - &4 / Lam)` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ARITH `G * ea * X * y = (G * ea) * (X * y)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "G" THEN
      NS_T46P410B_POS_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < sqrt(&2 * X)` THEN UNDISCH_TAC `&0 < Fmin` THEN CONV_TAC REAL_FIELD]);;

(* A smooth map is Lipschitz in X, uniformly in eta, on a closed strip.  *)
let NS_T46P410B_X_LIP = prove
 (`!V (g:real^2->real^1) a b.
     open V /\ smooth_map_on V g /\ ns_bp_cstrip a b SUBSET V
     ==> ?M. &0 <= M /\
             !x1 x2 eta. a <= x1 /\ x1 <= x2 /\ x2 <= b /\ abs eta <= &1
                         ==> abs(ns_pv g x2 eta - ns_pv g x1 eta) <= M * (x2 - x1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^2->real^1`; `V:real^2->bool`; `ns_bp_cstrip a b`; `[1]`]
                NS_T46L49X_ITERATED_PARTIAL_BOUNDED) THEN
  ASM_REWRITE_TAC[NS_T46P410_CSTRIP_COMPACT; iterated_partial; NORM_1] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  EXISTS_TAC `abs B` THEN REWRITE_TAC[REAL_ABS_POS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. ns_pv (g:real^2->real^1) t eta`; `\t. ns_pX (g:real^2->real^1) t eta`;
                 `x1:real`; `x2:real`; `abs B`] NS_T46P410B_DERIV_ABS_BOUND) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[NS_T46P410_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_pX] THEN MATCH_MP_TAC(REAL_ARITH `x <= B ==> x <= abs B`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[NS_T46P410_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC]);;

(* First collar: shear and swirl ratio of the composite profile.          *)
let NS_T46P410B_P1_AB = prove
 (`!t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b X eta.
     &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < e /\ &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Fn /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Un /\
     smooth_map_on (p410b_H e) (\w:real^2. lift(Zs(w$2))) /\
     &0 < X /\ X <= &4 / Lam * exp t1 /\ abs eta <= &1 /\
     ~(ns_pv Fn (p410b_psi t1 k0 Lam X) eta = &0)
     ==> ns_profa (p410b_cF t1 k0 Lam Fn) X eta =
         (&1 - p410b_lg Lam (p410b_ea t1 k0 Lam) X) * ns_profa Fn (p410b_psi t1 k0 Lam X) eta /\
         ns_profbs (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta =
         (&1 - p410b_lg Lam (p410b_ea t1 k0 Lam) X) *
         ns_profbs Fn Un (p410b_psi t1 k0 Lam X) eta * sqrt(p410b_psi t1 k0 Lam X / X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `X:real`; `eta:real`]
               NS_T46P410B_P1_FIELDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < p410b_psi t1 k0 Lam X` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_psi] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `x * p410b_psid t1 k0 Lam x`)) (concl th))) THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam X` THEN
  ABBREV_TAC `ea = p410b_lg Lam (p410b_ea t1 k0 Lam) X` THEN
  ABBREV_TAC `ps = p410b_psid t1 k0 Lam X` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ps = (&1 - ea) * p / X` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `X * ps = (&1 - ea) * p` THEN UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[ns_profa; ns_profbs; ns_profE] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SQRT_MUL; SQRT_DIV] THEN
  SUBGOAL_THEN `&0 < sqrt X /\ &0 < sqrt p /\ &0 < sqrt(&2)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(ns_pv Fn p eta = &0)` THEN UNDISCH_TAC `&0 < sqrt X` THEN
  UNDISCH_TAC `&0 < sqrt p` THEN UNDISCH_TAC `&0 < sqrt(&2)` THEN UNDISCH_TAC `&0 < X` THEN
  CONV_TAC REAL_FIELD);;

(* Relaxed cone from the fine deviation (pure algebra).                    *)
let NS_T46P410B_CONE_ALG = prove
 (`!an bq ea d1 d2 D Tt c.
     &0 < an /\ &0 < ea /\ ea < &1 /\ &0 < c /\ &2 + c <= an + bq pow 2 / an /\
     abs(bq / an) <= Tt /\ &0 <= D /\ abs d1 <= D * ea /\ abs d2 <= D * ea /\
     (&1 + Tt) * D <= &1 / &2 /\ (&1 + Tt) * D <= c / &2
     ==> ns_relaxed_cone ((&1 - ea) * an) ((&1 - ea) * bq) (an + d1) (--bq + d2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_relaxed_cone] THEN
  SUBGOAL_THEN `&0 < &1 - ea` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `--((&1 - ea) * bq) / ((&1 - ea) * an) = --(bq / an) /\
                (&1 - ea) * an + ((&1 - ea) * bq) pow 2 / ((&1 - ea) * an) =
                (&1 - ea) * (an + bq pow 2 / an)` (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN UNDISCH_TAC `&0 < &1 - ea` THEN UNDISCH_TAC `&0 < an` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(--(bq / an)) <= Tt` MP_TAC THENL [ASM_REWRITE_TAC[REAL_ABS_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN `(an + d1) + --(bq / an) * (--bq + d2) = (an + bq pow 2 / an) + (d1 + --(bq / an) * d2) /\
                (--bq + d2) - --(bq / an) * (an + d1) = d2 - --(bq / an) * d1`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN UNDISCH_TAC `&0 < an` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ABBREV_TAC `ts = --(bq / an)` THEN ABBREV_TAC `vn = an + bq pow 2 / an` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= Tt` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs ts` THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(d1 + ts * d2) <= (&1 + Tt) * D * ea /\ abs(d2 - ts * d1) <= (&1 + Tt) * D * ea`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(ts * d2) <= Tt * (D * ea) /\ abs(ts * d1) <= Tt * (D * ea)` MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + Tt) * D * ea <= ea / &2 /\ (&1 + Tt) * D * ea <= c / &2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `((&1 + Tt) * D) * ea <= (&1 / &2) * ea ==> (&1 + Tt) * D * ea <= ea / &2`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `((&1 + Tt) * D) * ea <= (c / &2) * &1 ==> (&1 + Tt) * D * ea <= c / &2`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * ea <= ea * vn` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `ea * &2 <= ea * vn ==> &2 * ea <= ea * vn`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_CONE_SUFF THEN
  ABBREV_TAC `P = vn + (d1 + ts * d2)` THEN ABBREV_TAC `J = d2 - ts * d1` THEN
  SUBGOAL_THEN `&3 / &4 * (ea * vn) <= P - (&1 - ea) * vn` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ea * vn` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `v = (&1 - ea) * vn` THEN
  SUBGOAL_THEN `&0 < &2 * (P - v) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `v <= &2` THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (&2 - v) * J pow 2 ==> (v - &2) * J pow 2 <= &0`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `v - &2 <= vn` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `J pow 2 <= (ea / &2) pow 2` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(v - &2) * J pow 2 <= vn * (ea / &2) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&3 / &4 * (ea * vn)) pow 2 <= (P - v) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `vn * (ea / &2) pow 2 < &2 * (&3 / &4 * (ea * vn)) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < (ea pow 2 * vn) * (&9 / &8 * vn - &1 / &4)
                             ==> vn * (ea / &2) pow 2 < &2 * (&3 / &4 * (ea * vn)) pow 2`) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* First collar: the relaxed cone from the fine deviations.                  *)
(* ------------------------------------------------------------------------- *)

(* Natural sup bounds on [0, X] at fixed eta, all by one constant Mb.      *)
let p410b_nb = new_definition
 `p410b_nb h (Pi0:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) X eta Mb fm <=>
    !s. &0 <= s /\ s <= X
        ==> abs(ns_pv Un s eta) <= Mb /\ abs(ns_peta Un s eta) <= Mb /\
            abs(ns_pv Fn s eta pow 2) <= Mb /\
            abs(&2 * ns_pv Fn s eta * ns_peta Fn s eta) <= Mb /\
            abs(s * ns_pX Un s eta) <= Mb /\ abs(ns_profW h Un s eta) <= Mb /\
            abs(ns_profa Fn s eta) <= Mb /\ abs(ns_profSq h Fn Un s eta) <= Mb /\
            abs(ns_profSn h Un (p410_press Pi0 Fn) s eta) <= Mb /\
            fm <= ns_pv Fn s eta /\ ns_pv Fn s eta <= Mb`;;

let NS_T46P410B_L_A = prove
 (`!(Fp:real^2->real^1) X eta. ns_profl Fp X eta = &1 - ns_profa Fp X eta / &2`,
  REWRITE_TAC[ns_profl; ns_profa] THEN REAL_ARITH_TAC);;

let NS_T46P410B_ST_POS = prove
 (`!s. &0 < s ==> &0 < p410b_st s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410b_st] THEN MATCH_MP_TAC REAL_LT_DIV THEN
  REWRITE_TAC[NS_T46P410B_ST_DENOM] THEN MATCH_MP_TAC NS_T46P410B_FLATW_POS THEN
  ASM_REWRITE_TAC[]);;

let NS_T46P410B_EA_P1 = prove
 (`!t1 k0 Lam X.
     &0 < t1 /\ &0 < k0 /\ k0 < &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &4 / Lam < X /\ X <= &4 / Lam * exp t1
     ==> &0 < p410b_lg Lam (p410b_ea t1 k0 Lam) X /\
         p410b_lg Lam (p410b_ea t1 k0 Lam) X <= &1 - k0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_PROPS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Lam:real`; `p410b_ea t1 k0 Lam`] NS_T46P410B_LG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410b_lg Lam (p410b_ea t1 k0 Lam) X = p410b_ea t1 k0 Lam (log(X * Lam / &4))`
  SUBST1_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(X * Lam / &4) /\ log(X * Lam / &4) <= t1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 < X * Lam / &4 /\ X * Lam / &4 <= exp t1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NS_T46P410B_XL] THEN
      REWRITE_TAC[REAL_ARITH `&4 * &1 / Lam = &4 / Lam`] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410b_ea t1 k0 Lam (log(X * Lam / &4)) = (&1 - k0) * p410b_st(log(X * Lam / &4) / t1)`
  SUBST1_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `log(X * Lam / &4) / t1` NS_T46P410B_ST_BOUNDS) THEN
  MP_TAC(SPEC `log(X * Lam / &4) / t1` NS_T46P410B_ST_POS) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `(&1 - k0) * s <= (&1 - k0) * &1 ==> (&1 - k0) * s <= &1 - k0`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410B_D1_ARITH = prove
 (`!X Mb fm y ea.
     &0 < X /\ X <= &2 /\ &1 <= Mb /\ &0 < fm /\ &0 <= y /\ &0 <= ea
     ==> &50 / &49 * Mb / fm * (X * (&2 * (Mb + Mb) * &2 * Mb + Mb * Mb / &2 + &3 * Mb) + Mb) *
         y * ea <= &70 * Mb pow 3 / fm * y * ea`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `B = &2 * (Mb + Mb) * &2 * Mb + Mb * Mb / &2 + &3 * Mb` THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL [EXPAND_TAC "B" THEN NS_T46P410B_POS_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `X * B <= &2 * B` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `Mb <= Mb pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC(REAL_ARITH `Mb * &1 <= Mb * Mb ==> Mb <= Mb * Mb`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `X * B + Mb <= &24 * Mb pow 2` ASSUME_TAC THENL
   [UNDISCH_TAC `X * B <= &2 * B` THEN EXPAND_TAC "B" THEN UNDISCH_TAC `Mb <= Mb pow 2` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Mb * (X * B + Mb) <= Mb * (&24 * Mb pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (y * ea) / fm` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&50 / &49 * Mb / fm * (X * B + Mb) * y * ea =
                (&50 / &49 * (Mb * (X * B + Mb))) * ((y * ea) / fm) /\
                &70 * Mb pow 3 / fm * y * ea = (&70 * Mb pow 3) * ((y * ea) / fm)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN UNDISCH_TAC `&0 < fm` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= Mb pow 3` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `Mb * (X * B + Mb) <= Mb * (&24 * Mb pow 2)` THEN
  REWRITE_TAC[REAL_ARITH `Mb pow 3 = Mb * Mb pow 2`] THEN REAL_ARITH_TAC);;

let NS_T46P410B_D2_ARITH = prove
 (`!X Mb fm y ea.
     &0 < X /\ X <= &2 /\ &1 <= Mb /\ &0 < fm /\ &0 <= y /\ &0 <= ea
     ==> &50 / &49 * (Mb * (&2 * (Mb + Mb) + &5 * Mb) + (&3 * Mb + &15 * Mb) * X + &2 * Mb) *
         X * y * ea / (sqrt(&2 * X) * fm) <= &70 * Mb pow 3 / fm * y * ea`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `B = Mb * (&2 * (Mb + Mb) + &5 * Mb) + (&3 * Mb + &15 * Mb) * X + &2 * Mb` THEN
  SUBGOAL_THEN `Mb <= Mb pow 2 /\ Mb pow 2 <= Mb pow 3` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2; REAL_ARITH `Mb pow 3 = Mb * Mb * Mb`] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `Mb * &1 <= Mb * Mb ==> Mb <= Mb * Mb`);
      MATCH_MP_TAC(REAL_ARITH `(Mb * Mb) * &1 <= (Mb * Mb) * Mb ==> Mb * Mb <= Mb * Mb * Mb`)] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_ARITH `&1 <= Mb ==> &0 <= Mb`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&3 * Mb + &15 * Mb) * X <= (&3 * Mb + &15 * Mb) * &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B /\ B <= &47 * Mb pow 2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN CONJ_TAC THENL
     [NS_T46P410B_POS_TAC;
      UNDISCH_TAC `(&3 * Mb + &15 * Mb) * X <= (&3 * Mb + &15 * Mb) * &2` THEN
      UNDISCH_TAC `Mb <= Mb pow 2` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * X) /\ X <= sqrt(&2 * X)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RSQRT THEN REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC(REAL_ARITH `X * X <= X * &2 ==> X * X <= &2 * X`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `X / sqrt(&2 * X) <= &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (y * ea) / fm` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&50 / &49 * B * X * y * ea / (sqrt(&2 * X) * fm) =
                (&50 / &49 * B * (X / sqrt(&2 * X))) * ((y * ea) / fm) /\
                &70 * Mb pow 3 / fm * y * ea = (&70 * Mb pow 3) * ((y * ea) / fm)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN UNDISCH_TAC `&0 < fm` THEN UNDISCH_TAC `&0 < sqrt(&2 * X)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `B * (X / sqrt(&2 * X)) <= B * &1` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `B <= &47 * Mb pow 2` THEN UNDISCH_TAC `Mb pow 2 <= Mb pow 3` THEN
  UNDISCH_TAC `Mb <= Mb pow 2` THEN UNDISCH_TAC `&1 <= Mb` THEN REAL_ARITH_TAC);;

let NS_T46P410B_P1_D1 = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b X eta Mb fm.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     &4 / Lam < X /\ X <= &4 / Lam * exp t1 /\ X <= &2 /\ abs eta <= &1 /\
     p410b_nb h Pi0 Fn Un X eta Mb fm /\ &1 <= Mb /\ &0 < fm
     ==> abs(ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta -
             ns_profa Fn (p410b_psi t1 k0 Lam X) eta)
         <= &70 * Mb pow 3 / fm * log(X * Lam / &4) * p410b_lg Lam (p410b_ea t1 k0 Lam) X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[p410b_nb] o check (fun th ->
    can (find_term ((=) `p410b_nb`)) (concl th))) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EAX_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!t. &0 <= t /\ t <= X
                    ==> &0 <= p410b_psi t1 k0 Lam t /\ p410b_psi t1 k0 Lam t <= X`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p410b_psi t1 k0 Lam X <= X`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`; `Mb:real`; `Mb:real`; `&2 * Mb`; `Mb:real`; `Mb:real`; `Mb:real`;
                `fm:real`; `Mb:real`] NS_T46P410B_P1_DEV1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `s:real` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `fm <= ns_pv Fn s eta`)) (concl th))) THEN
      ANTS_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `p410b_psi t1 k0 Lam t <= X`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
        SIMP_TAC[]];
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `p410b_psi t1 k0 Lam t <= X`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `p410b_psi t1 k0 Lam t` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `fm <= ns_pv Fn s eta`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                    `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `t:real`; `eta:real`]
                   NS_T46P410B_P1_AB) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC;
        DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
      REWRITE_TAC[NS_T46P410B_L_A] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `&0 <= &1 - p410b_lg Lam (p410b_ea t1 k0 Lam) t /\
                    &1 - p410b_lg Lam (p410b_ea t1 k0 Lam) t <= &1` STRIP_ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `p410b_lg Lam (p410b_ea t1 k0 Lam) X <= &1`)) (concl th))) THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `abs((&1 - p410b_lg Lam (p410b_ea t1 k0 Lam) t) *
                        ns_profa Fn (p410b_psi t1 k0 Lam t) eta) <= &1 * Mb` MP_TAC THENL
       [MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      FIRST_X_ASSUM(MP_TAC o SPEC `p410b_psi t1 k0 Lam X` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `fm <= ns_pv Fn s eta`)) (concl th))) THEN
      ANTS_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `p410b_psi t1 k0 Lam t <= X`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC NS_T46P410B_D1_ARITH THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [ASM_REAL_ARITH_TAC;
         MATCH_MP_TAC LOG_POS THEN ASM_SIMP_TAC[NS_T46P410B_XL] THEN
         REWRITE_TAC[REAL_ARITH `&4 * &1 / Lam = &4 / Lam`] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410B_P1_D2 = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b X eta Mb fm.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     &4 / Lam < X /\ X <= &4 / Lam * exp t1 /\ X <= &2 /\ abs eta <= &1 /\
     p410b_nb h Pi0 Fn Un X eta Mb fm /\ &1 <= Mb /\ &0 < fm
     ==> abs(ns_bp_ps2m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta +
             ns_profbs Fn Un (p410b_psi t1 k0 Lam X) eta * sqrt(p410b_psi t1 k0 Lam X / X))
         <= &70 * Mb pow 3 / fm * log(X * Lam / &4) * p410b_lg Lam (p410b_ea t1 k0 Lam) X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[p410b_nb] o check (fun th ->
    can (find_term ((=) `p410b_nb`)) (concl th))) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EAX_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!t. &0 <= t /\ t <= X
                    ==> &0 <= p410b_psi t1 k0 Lam t /\ p410b_psi t1 k0 Lam t <= X`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p410b_psi t1 k0 Lam X <= X`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`; `Mb:real`; `Mb:real`; `Mb:real`; `Mb:real`; `Mb:real`;
                `&5 * Mb`; `Mb:real`; `fm:real`] NS_T46P410B_P1_DEV2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `s:real` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `fm <= ns_pv Fn s eta`)) (concl th))) THEN
      ANTS_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `p410b_psi t1 k0 Lam t <= X`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
        SIMP_TAC[]];
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `t:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `p410b_psi t1 k0 Lam t <= X`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `p410b_psi t1 k0 Lam t` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `fm <= ns_pv Fn s eta`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`h:real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                    `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `t:real`; `eta:real`;
                    `Mb:real`; `Mb:real`] NS_T46P410B_P1_W) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
        X_GEN_TAC `s:real` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `fm <= ns_pv Fn s eta`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `p410b_lg Lam (p410b_Ea t1 k0 Lam) t <= &1` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `log(t * Lam / &4) * p410b_lg Lam (p410b_ea t1 k0 Lam) t` THEN CONJ_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
            can (find_term ((=) `log(X * Lam / &4) * p410b_lg Lam (p410b_ea t1 k0 Lam) X`)) (concl th))) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `&0 <= log(t * Lam / &4) /\ log(t * Lam / &4) <= &1` STRIP_ASSUME_TAC THENL
         [SUBGOAL_THEN `&1 <= t * Lam / &4 /\ t * Lam / &4 <= exp t1` STRIP_ASSUME_TAC THENL
           [ASM_SIMP_TAC[NS_T46P410B_XL] THEN
            REWRITE_TAC[REAL_ARITH `&4 * &1 / Lam = &4 / Lam`] THEN ASM_REAL_ARITH_TAC;
            ALL_TAC] THEN
          CONJ_TAC THENL [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `t1:real` THEN CONJ_TAC THENL
           [GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
            ASM_REAL_ARITH_TAC;
            ASM_REAL_ARITH_TAC];
          ALL_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH `a * b <= &1 * &1 ==> a * b <= &1`) THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(&2 * (Mb + Mb)) * p410b_lg Lam (p410b_Ea t1 k0 Lam) t <= (&2 * (Mb + Mb)) * &1`
      MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `p410b_psi t1 k0 Lam X` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `fm <= ns_pv Fn s eta`)) (concl th))) THEN
      ANTS_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `p410b_psi t1 k0 Lam t <= X`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC NS_T46P410B_D2_ARITH THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [ASM_REAL_ARITH_TAC;
         MATCH_MP_TAC LOG_POS THEN ASM_SIMP_TAC[NS_T46P410B_XL] THEN
         REWRITE_TAC[REAL_ARITH `&4 * &1 / Lam = &4 / Lam`] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410B_P1_RELM = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b X eta Mb fm c.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ k0 < &1 /\
     &4 / Lam < X /\ X <= &4 / Lam * exp t1 /\ X <= &2 /\ abs eta <= &1 /\
     p410b_nb h Pi0 Fn Un X eta Mb fm /\ &1 <= Mb /\ &0 < fm /\ &0 < c /\
     &0 < ns_profa Fn (p410b_psi t1 k0 Lam X) eta /\
     &2 + &2 * c <= ns_profa Fn (p410b_psi t1 k0 Lam X) eta +
                   ns_profbs Fn Un (p410b_psi t1 k0 Lam X) eta pow 2 /
                   ns_profa Fn (p410b_psi t1 k0 Lam X) eta /\
     abs(ns_profbs Fn Un (p410b_psi t1 k0 Lam X) eta /
         ns_profa Fn (p410b_psi t1 k0 Lam X) eta) <= Mb /\
     (&1 + Mb) * (&70 * Mb pow 3 / fm) * t1 <= &1 / &2 /\
     (&1 + Mb) * (&70 * Mb pow 3 / fm) * t1 <= c / &2 /\
     t1 * Mb pow 3 <= c
     ==> ns_bp_relm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                    (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`; `Mb:real`; `fm:real`] NS_T46P410B_P1_D1) THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`; `Mb:real`; `fm:real`] NS_T46P410B_P1_D2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[p410b_nb] o check (fun th ->
    can (find_term ((=) `p410b_nb`)) (concl th))) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `X:real`] NS_T46P410B_EA_P1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EAX_PROPS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam X` THEN
  SUBGOAL_THEN `&0 < p /\ p <= X` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN CONJ_TAC THENL
     [REWRITE_TAC[p410b_psi] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `p410b_psi t1 k0 Lam X <= X`)) (concl th) &&
        not (can (find_term ((=) `&4 / Lam <= X`)) (concl th)))) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `p:real` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `fm <= ns_pv Fn s eta`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `X:real`; `eta:real`]
               NS_T46P410B_P1_AB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[ns_bp_relm] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ea = p410b_lg Lam (p410b_ea t1 k0 Lam) X` THEN
  ABBREV_TAC `y = log(X * Lam / &4)` THEN
  ABBREV_TAC `an = ns_profa Fn p eta` THEN
  ABBREV_TAC `bs = ns_profbs Fn Un p eta` THEN
  ABBREV_TAC `bq = bs * sqrt(p / X)` THEN
  ABBREV_TAC `ps1 = ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta` THEN
  ABBREV_TAC `ps2 = ns_bp_ps2m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                      (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta` THEN
  SUBGOAL_THEN `ps1 = an + (ps1 - an) /\ ps2 = --bq + (ps2 + bq)` (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= y /\ y <= t1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= X * Lam / &4 /\ X * Lam / &4 <= exp t1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NS_T46P410B_XL] THEN
      REWRITE_TAC[REAL_ARITH `&4 * &1 / Lam = &4 / Lam`] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "y" THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Dc = &70 * Mb pow 3 / fm` THEN
  SUBGOAL_THEN `&0 <= Dc` ASSUME_TAC THENL
   [EXPAND_TAC "Dc" THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`an:real`; `bq:real`; `ea:real`; `ps1 - an:real`; `ps2 + bq:real`;
                `Dc * y:real`; `Mb:real`; `c:real`] NS_T46P410B_CONE_ALG) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `&0 < p / X /\ p / X <= &1 /\ &1 - p / X <= t1` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `p / X = exp(--(p410b_lg Lam (p410b_Ea t1 k0 Lam) X))` SUBST1_TAC THENL
       [EXPAND_TAC "p" THEN REWRITE_TAC[p410b_psi] THEN UNDISCH_TAC `&0 < X` THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MP_TAC(SPEC `--(p410b_lg Lam (p410b_Ea t1 k0 Lam) X)` REAL_EXP_LE_X) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `log(X * Lam / &4) * p410b_lg Lam (p410b_ea t1 k0 Lam) X`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `y * ea <= t1 * &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt(p / X) /\ sqrt(p / X) <= &1 /\ sqrt(p / X) pow 2 = p / X`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(bs / an) pow 2 <= Mb pow 2 /\ an <= Mb` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= bs pow 2 / an /\ bs pow 2 / an <= Mb pow 3` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `bs pow 2 / an = abs(bs / an) pow 2 * an` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW2_ABS] THEN UNDISCH_TAC `&0 < an` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `Mb pow 3 = Mb pow 2 * Mb`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(bs pow 2 / an) * (&1 - p / X) <= Mb pow 3 * t1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((&1 + Mb) * Dc) * y <= ((&1 + Mb) * Dc) * t1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THENL
   [SUBGOAL_THEN `an + bq pow 2 / an = (an + bs pow 2 / an) - (bs pow 2 / an) * (&1 - p / X)`
    SUBST1_TAC THENL
     [EXPAND_TAC "bq" THEN REWRITE_TAC[REAL_POW_MUL] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < an` THEN CONV_TAC REAL_FIELD;
      ASM_REAL_ARITH_TAC];
    EXPAND_TAC "bq" THEN
    REWRITE_TAC[REAL_ARITH `(bs * s) / an = (bs / an) * s`; REAL_ABS_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH `x * s <= Mb * &1 ==> x * s <= Mb`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `abs(ps1 - an) <= &70 * Mb pow 3 / fm * y * ea` THEN EXPAND_TAC "Dc" THEN
    REAL_ARITH_TAC;
    UNDISCH_TAC `abs(ps2 + bq) <= &70 * Mb pow 3 / fm * y * ea` THEN EXPAND_TAC "Dc" THEN
    REAL_ARITH_TAC]);;


