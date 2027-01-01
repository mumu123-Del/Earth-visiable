(* ========================================================================= *)
(* Unit ns_pf_cov: Propositions 7.5, 7.6 and Lemma 7.7 of the paper         *)
(* (covariance matrices and primary data, signed covariance increments,     *)
(* curl potentials and remainders).  Fragments f0-f10 (Prop 7.6, Lemma 7.7  *)
(* and their class lemmas) are in the file ns_pf_cov_l77.ml, fragments      *)
(* f11-f16 (jets, T0star classes, free covariance matrices, smooth zero     *)
(* extension) in ns_pf_cov_jets.ml; this file continues with fragments      *)
(* f17-f25: the free primary data of Proposition 7.5 and NS_PROP_7_5.       *)
(* ========================================================================= *)

needs "src/ns_pf_cov_jets.ml";;
needs "src/ns_pf_torus.ml";;
(* The unit ns_pf_phase provides the strong form of Lemma 7.1.               *)
needs "src/ns_pf_phase.ml";;

prioritize_real();;

type_invention_error := true;;


(* ========================================================================= *)
(* Fragment f17: a fixed smooth bump B(s) = cutoff_flat(1/4 - s^2) with     *)
(* support |s| < 1/2, its periodization pb_e(t) = B(red(t) / e) on the line *)
(* by the nearest-integer reduction red(t) = t - floor(t + 1/2), the local  *)
(* form of pb_e (a translate of B(./e) near each point), and the jets of     *)
(* affine maps.                                                              *)
(* ========================================================================= *)

let ns_pf_cov_bump = new_definition
 `ns_pf_cov_bump s = cutoff_flat(&1 / &4 - s pow 2)`;;

let ns_pf_cov_red = new_definition
 `ns_pf_cov_red t = t - floor(t + &1 / &2)`;;

let ns_pf_cov_pb = new_definition
 `ns_pf_cov_pb e t = ns_pf_cov_bump(ns_pf_cov_red t / e)`;;

let NS_PF_COV_DROP_SMOOTH = prove
 (`smooth_map_on (:real^1) (\x. lift(drop x))`,
  REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_ID]);;

let NS_PF_COV_BUMP_SMOOTH = prove
 (`smooth_map_on (:real^1) (lift o ns_pf_cov_bump o drop)`,
  REWRITE_TAC[o_DEF; ns_pf_cov_bump] THEN
  MP_TAC(ISPECL [`(:real^1)`; `(:real^1)`; `\x:real^1. lift(&1 / &4 - drop x pow 2)`;
                 `cutoff_flat`] SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
  REWRITE_TAC[LIFT_DROP; OPEN_UNIV; IN_UNIV; CUTOFF_FLAT_SMOOTH] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  NS_PF_COV_SMOOTH_TAC [OPEN_UNIV; NS_PF_COV_DROP_SMOOTH]);;

let NS_PF_COV_BUMP_ZERO = prove
 (`!s. &1 / &2 <= abs s ==> ns_pf_cov_bump s = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cov_bump] THEN MATCH_MP_TAC CUTOFF_FLAT_ZERO THEN
  SUBGOAL_THEN `(&1 / &2) pow 2 <= abs s pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW2_ABS] THEN REAL_ARITH_TAC]);;

let NS_PF_COV_BUMP_NZ = prove
 (`!s. ~(ns_pf_cov_bump s = &0) ==> abs s < &1 / &2`,
  MESON_TAC[NS_PF_COV_BUMP_ZERO; REAL_NOT_LT]);;

let NS_PF_COV_BUMP_BOUNDS = prove
 (`!s. &0 <= ns_pf_cov_bump s /\ ns_pf_cov_bump s <= &1`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_cov_bump; CUTOFF_FLAT_POS_LE] THEN
  REWRITE_TAC[cutoff_flat] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_POS] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_NEG_LE0; REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_COV_BUMP_LOWER = prove
 (`!s. abs s <= &1 / &8 ==> cutoff_flat(&15 / &64) <= ns_pf_cov_bump s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cov_bump] THEN MATCH_MP_TAC CUTOFF_FLAT_MONO THEN
  SUBGOAL_THEN `abs s pow 2 <= (&1 / &8) pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW2_ABS] THEN REAL_ARITH_TAC]);;

let NS_PF_COV_BUMP_B0 = prove
 (`&0 < cutoff_flat(&15 / &64)`,
  REWRITE_TAC[CUTOFF_FLAT_POS_LT] THEN REAL_ARITH_TAC);;

(* Bounded jets of the bump, uniformly in lists of bounded length.           *)
let NS_PF_COV_BUMP_JET1 = prove
 (`!l. ?A. &0 <= A /\ !s. norm(iterated_partial l (lift o ns_pf_cov_bump o drop) s) <= A`,
  GEN_TAC THEN
  SUBGOAL_THEN `(iterated_partial l (lift o ns_pf_cov_bump o drop)) continuous_on
                interval[--vec 1:real^1,vec 1]` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN
    REWRITE_TAC[OPEN_UNIV; NS_PF_COV_BUMP_SMOOTH];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] COMPACT_CONTINUOUS_IMAGE)) THEN
  REWRITE_TAC[COMPACT_INTERVAL] THEN DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `A:real` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN X_GEN_TAC `s:real^1` THEN
  ASM_CASES_TAC `(s:real^1) IN interval[--vec 1,vec 1]` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `iterated_partial l (lift o ns_pf_cov_bump o drop) s = vec 0`
    (fun th -> REWRITE_TAC[th; NORM_0] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]) THEN
  TRANS_TAC EQ_TRANS `iterated_partial l (\x:real^1. vec 0:real^1) s` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `(:real^1) DIFF interval[--vec 1,vec 1]` THEN
    ASM_SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_INTERVAL; IN_DIFF; IN_UNIV] THEN
    X_GEN_TAC `y:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_NEG; DROP_VEC] THEN
    DISCH_TAC THEN REWRITE_TAC[o_THM; GSYM DROP_EQ; DROP_VEC; LIFT_DROP] THEN
    MATCH_MP_TAC NS_PF_COV_BUMP_ZERO THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN COND_CASES_TAC THEN REWRITE_TAC[]]);;

let NS_PF_COV_BUMP_JETS = prove
 (`!m. ?A. &0 <= A /\ ns_jet_bound m (:real^1) (lift o ns_pf_cov_bump o drop) A`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\(l:num list) (C:real) (b:num).
                   !s. norm(iterated_partial l (lift o ns_pf_cov_bump o drop) s) <= C`;
                 `{l:num list | ALL (\i. 1 <= i /\ i <= 1) l /\ LENGTH l <= m}`]
    NS_PF_CLASSES_FINITE_MERGE) THEN
  REWRITE_TAC[NS_PF_CLASSES_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_MESON_TAC[REAL_LE_TRANS];
      GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `j:num list` NS_PF_COV_BUMP_JET1) THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[ns_jet_bound; DIMINDEX_1; IN_UNIV] THEN
  ASM_MESON_TAC[]);;

print_string "NS_PF_COV_F17A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The nearest-integer reduction and the periodized bump.                    *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_RED_BOUNDS = prove
 (`!t. --(&1 / &2) <= ns_pf_cov_red t /\ ns_pf_cov_red t < &1 / &2`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_cov_red] THEN MP_TAC(SPEC `t + &1 / &2` FLOOR) THEN
  REAL_ARITH_TAC);;

let NS_PF_COV_RED_SMALL = prove
 (`!t. --(&1 / &2) <= t /\ t < &1 / &2 ==> ns_pf_cov_red t = t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cov_red] THEN
  SUBGOAL_THEN `floor(t + &1 / &2) = &0` (fun th -> REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
  REWRITE_TAC[FLOOR_EQ_0] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_COV_RED_PERIODIC = prove
 (`!t m. integer m ==> ns_pf_cov_red (t + m) = ns_pf_cov_red t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cov_red] THEN
  SUBGOAL_THEN `floor((t + m) + &1 / &2) = floor(t + &1 / &2) + m`
    (fun th -> REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
  REWRITE_TAC[GSYM FLOOR_UNIQUE] THEN MP_TAC(SPEC `t + &1 / &2` FLOOR) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[INTEGER_ADD] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_COV_PB_PERIODIC = prove
 (`!e t m. integer m ==> ns_pf_cov_pb e (t + m) = ns_pf_cov_pb e t`,
  SIMP_TAC[ns_pf_cov_pb; NS_PF_COV_RED_PERIODIC]);;

let NS_PF_COV_PB_NZ = prove
 (`!e t. &0 < e /\ ~(ns_pf_cov_pb e t = &0) ==> abs(ns_pf_cov_red t) < e / &2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cov_pb] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_BUMP_NZ) THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < e ==> abs e = e`; REAL_LT_LDIV_EQ] THEN
  REAL_ARITH_TAC);;

let NS_PF_COV_PB_BOUNDS = prove
 (`!e t. &0 <= ns_pf_cov_pb e t /\ ns_pf_cov_pb e t <= &1`,
  REWRITE_TAC[ns_pf_cov_pb; NS_PF_COV_BUMP_BOUNDS]);;

let NS_PF_COV_PB_LOWER = prove
 (`!e t. &0 < e /\ e <= &1 /\ &0 <= t /\ t <= e / &8 ==> cutoff_flat(&15 / &64) <= ns_pf_cov_pb e t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cov_pb] THEN
  SUBGOAL_THEN `ns_pf_cov_red t = t` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_RED_SMALL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_BUMP_LOWER THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < e ==> abs e = e`; REAL_LE_LDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

(* Local form: near t0, pb_e(t) = B((t - m) / e) with m = floor(t0 + 1/2).  *)
let NS_PF_COV_PB_LOCAL = prove
 (`!e t0 t. &0 < e /\ e <= &1 / &2 /\ abs(t - t0) < &1 / &4
            ==> ns_pf_cov_pb e t = ns_pf_cov_bump((t - floor(t0 + &1 / &2)) / e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cov_pb; ns_pf_cov_red] THEN
  ABBREV_TAC `m = floor(t0 + &1 / &2)` THEN ABBREV_TAC `k = floor(t + &1 / &2)` THEN
  MP_TAC(SPEC `t0 + &1 / &2` FLOOR) THEN MP_TAC(SPEC `t + &1 / &2` FLOOR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `k:real = m` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `m + &1 <= k \/ k + &1 <= m` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LT_INTEGERS; REAL_LT_TOTAL]; ALL_TAC] THEN
  (SUBGOAL_THEN `ns_pf_cov_bump((t - k) / e) = &0 /\ ns_pf_cov_bump((t - m) / e) = &0`
    (fun th -> REWRITE_TAC[th]) THEN
   CONJ_TAC THEN MATCH_MP_TAC NS_PF_COV_BUMP_ZERO THEN
   ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < e ==> abs e = e`; REAL_LE_RDIV_EQ] THEN
   ASM_REAL_ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* Jets of affine maps.                                                      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_AFFINE_PARTIAL = prove
 (`!(L:real^M->real^N) b i x.
     linear L ==> partial_derivative i (\x. L x + b) x = L(basis i)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE THEN
  MP_TAC(ISPECL [`L:real^M->real^N`; `L:real^M->real^N`; `(\x:real^M. b:real^N)`;
                 `(\h:real^M. vec 0:real^N)`; `at (x:real^M)`] HAS_DERIVATIVE_ADD) THEN
  ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR; HAS_DERIVATIVE_CONST; VECTOR_ADD_RID; ETA_AX]);;

let NS_PF_COV_AFFINE_JETS = prove
 (`!(L:real^M->real^N) b l x B.
     linear L /\ (!i. 1 <= i /\ i <= dimindex(:M) ==> norm(L(basis i)) <= B) /\ &0 <= B /\
     ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = [])
     ==> norm(iterated_partial l (\x. L x + b) x) <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN MP_TAC (SPEC `l:num list` NS_JET_LIST_CASES_SNOC) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l':num list`; `i:num`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_APPEND; ALL]) THEN
  REWRITE_TAC[NS_JET_ITERATED_PARTIAL_SNOC] THEN
  SUBGOAL_THEN `partial_derivative i (\x. (L:real^M->real^N) x + b) = (\x. L(basis i))`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[NS_PF_COV_AFFINE_PARTIAL]; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[NORM_0]);;

let NS_PF_COV_AFFINE_SMOOTH = prove
 (`!(L:real^M->real^N) b s. linear L /\ open s ==> smooth_map_on s (\x. L x + b)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_COV_F17_LOADED\n";;

(* ========================================================================= *)
(* Fragment f18: the periodized bump of the plane w2_e(y) = pb_e(y1) pb_e(y2) *)
(* (0 < e <= 1/2): its local form (a product of two translates of B(./e)),  *)
(* smoothness, jets C (1 + 1/e)^(2m), Z^2-periodicity, vanishing near points *)
(* whose reduced coordinates exceed e/2, and the lower bound b0^4 (e/8)^2   *)
(* of its torus mean square (b0 = cutoff_flat(15/64)).                       *)
(* ========================================================================= *)

let ns_pf_cov_w2 = new_definition
 `ns_pf_cov_w2 e (y:real^2) = ns_pf_cov_pb e (y$1) * ns_pf_cov_pb e (y$2)`;;

let NS_PF_COV_OPEN_COMP_ABS_LT = prove
 (`!k c r. open {y:real^N | abs(y$k - c) < r}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{y:real^N | abs(y$k - c) < r} = {y | y$k > c - r} INTER {y | y$k < c + r}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

let NS_PF_COV_OPEN_COMP_ABS_GT = prove
 (`!k c r. open {y:real^N | r < abs(y$k - c)}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{y:real^N | r < abs(y$k - c)} = {y | y$k > c + r} UNION {y | y$k < c - r}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC OPEN_UNION THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

let ns_pf_cov_lbox = new_definition
 `ns_pf_cov_lbox (y0:real^2) =
    {y:real^2 | abs(y$1 - y0$1) < &1 / &4 /\ abs(y$2 - y0$2) < &1 / &4}`;;

let NS_PF_COV_LBOX = prove
 (`!y0:real^2. open(ns_pf_cov_lbox y0) /\ y0 IN ns_pf_cov_lbox y0`,
  GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_cov_lbox] THEN
    SUBGOAL_THEN
     `{y:real^2 | abs(y$1 - (y0:real^2)$1) < &1 / &4 /\ abs(y$2 - y0$2) < &1 / &4} =
      {y | abs(y$1 - y0$1) < &1 / &4} INTER {y | abs(y$2 - y0$2) < &1 / &4}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[NS_PF_COV_OPEN_COMP_ABS_LT];
    REWRITE_TAC[ns_pf_cov_lbox; IN_ELIM_THM] THEN REAL_ARITH_TAC]);;

(* The translated bump factor as a composition with an affine map.         *)
let NS_PF_COV_LIN_COMP = prove
 (`!a k. linear (\y:real^N. lift(a * y$k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC);;

let NS_PF_COV_FACTOR_REP = prove
 (`!e c k. (\y:real^2. lift(ns_pf_cov_bump((y$k - c) / e))) =
           (lift o ns_pf_cov_bump o drop) o
           (\y. (\y:real^2. lift(inv e * y$k)) y + lift(--(inv e * c)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_ADD; LIFT_DROP] THEN
  GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_COV_FACTOR_SMOOTH = prove
 (`!e c k. smooth_map_on (:real^2) (\y:real^2. lift(ns_pf_cov_bump((y$k - c) / e)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_COV_FACTOR_REP] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_PF_COV_BUMP_SMOOTH] THEN
  MATCH_MP_TAC NS_PF_COV_AFFINE_SMOOTH THEN REWRITE_TAC[OPEN_UNIV; NS_PF_COV_LIN_COMP]);;

let NS_PF_COV_FACTOR_JETS = prove
 (`!m. ?C. &0 <= C /\
           !e c k l y. &0 < e /\ (k = 1 \/ k = 2) /\
                       ALL (\i. 1 <= i /\ i <= 2) l /\ LENGTH l <= m
                       ==> norm(iterated_partial l (\y:real^2. lift(ns_pf_cov_bump((y$k - c) / e))) y)
                           <= C * (&1 + inv e) pow m`,
  GEN_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:M`; `:1`,`:K`; `:1`,`:N`] (SPEC `m:num` NS_PF_COV_JET_COMPOSE_AT)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comp"))) THEN
  MP_TAC(SPEC `m:num` NS_PF_COV_BUMP_JETS) THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bj"))) THEN
  EXISTS_TAC `C1 * A` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e:real`; `c:real`; `k:num`; `l:num list`; `y:real^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "k") STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[NS_PF_COV_FACTOR_REP; GSYM REAL_MUL_ASSOC] THEN
  USE_THEN "comp" (MP_TAC o SPECL
    [`(:real^2)`; `(:real^1)`;
     `\y. (\y:real^2. lift(inv e * y$k)) y + lift(--(inv e * c))`;
     `lift o ns_pf_cov_bump o drop`; `\y:real^2. A:real`; `inv e`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_PF_COV_BUMP_SMOOTH] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_AFFINE_SMOOTH THEN REWRITE_TAC[OPEN_UNIV; NS_PF_COV_LIN_COMP];
      REPEAT STRIP_TAC THEN USE_THEN "bj" (MATCH_MP_TAC o REWRITE_RULE[ns_jet_bound]) THEN
      ASM_REWRITE_TAC[IN_UNIV];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_AFFINE_JETS THEN
      ASM_REWRITE_TAC[NS_PF_COV_LIN_COMP; REAL_LE_INV_EQ] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[DIMINDEX_2] THEN STRIP_TAC THEN
      REWRITE_TAC[NORM_LIFT; REAL_ABS_MUL] THEN
      SUBGOAL_THEN `abs(inv e) = inv e` SUBST1_TAC THENL
       [ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < e ==> abs e = e`]; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
      MP_TAC(ISPECL [`basis i:real^2`; `k:num`] COMPONENT_LE_NORM) THEN
      ASM_SIMP_TAC[NORM_BASIS; DIMINDEX_2];
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]];
    DISCH_THEN(MP_TAC o SPECL [`l:num list`; `y:real^2`]) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; IN_UNIV]]);;

print_string "NS_PF_COV_F18A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Local form, smoothness and jets of w2_e.                                 *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_W2_LOCAL = prove
 (`!e (y0:real^2) y.
     &0 < e /\ e <= &1 / &2 /\ y IN ns_pf_cov_lbox y0
     ==> lift(ns_pf_cov_w2 e y) =
         drop(lift(ns_pf_cov_bump((y$1 - floor(y0$1 + &1 / &2)) / e))) %
         lift(ns_pf_cov_bump((y$2 - floor(y0$2 + &1 / &2)) / e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cov_lbox; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL; LIFT_EQ; ns_pf_cov_w2] THEN BINOP_TAC THEN
  MATCH_MP_TAC NS_PF_COV_PB_LOCAL THEN ASM_REWRITE_TAC[]);;

let NS_PF_COV_W2_SMOOTH = prove
 (`!e. &0 < e /\ e <= &1 / &2 ==> smooth_map_on (:real^2) (\y. lift(ns_pf_cov_w2 e y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
  X_GEN_TAC `y0:real^2` THEN
  MAP_EVERY EXISTS_TAC
   [`ns_pf_cov_lbox y0`;
    `\y:real^2. drop(lift(ns_pf_cov_bump((y$1 - floor((y0:real^2)$1 + &1 / &2)) / e))) %
                lift(ns_pf_cov_bump((y$2 - floor(y0$2 + &1 / &2)) / e))`] THEN
  REWRITE_TAC[NS_PF_COV_LBOX; SUBSET_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN REWRITE_TAC[OPEN_UNIV; NS_PF_COV_FACTOR_SMOOTH];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_W2_LOCAL THEN ASM_REWRITE_TAC[]]);;

let NS_PF_COV_W2_JETS = prove
 (`!m. ?C. &0 <= C /\
           !e l y. &0 < e /\ e <= &1 / &2 /\ ALL (\i. 1 <= i /\ i <= 2) l /\ LENGTH l <= m
                   ==> norm(iterated_partial l (\y:real^2. lift(ns_pf_cov_w2 e y)) y)
                       <= C * (&1 + inv e) pow (2 * m)`,
  GEN_TAC THEN MP_TAC(SPEC `m:num` NS_PF_COV_FACTOR_JETS) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fj"))) THEN
  EXISTS_TAC `&2 pow m * C * C` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS; REAL_LE_MUL]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e:real`; `l:num list`; `y0:real^2`] THEN STRIP_TAC THEN
  ABBREV_TAC `F1 = \y:real^2. lift(ns_pf_cov_bump((y$1 - floor((y0:real^2)$1 + &1 / &2)) / e))` THEN
  ABBREV_TAC `F2 = \y:real^2. lift(ns_pf_cov_bump((y$2 - floor((y0:real^2)$2 + &1 / &2)) / e))` THEN
  SUBGOAL_THEN `iterated_partial l (\y:real^2. lift(ns_pf_cov_w2 e y)) y0 =
                iterated_partial l (\y. drop((F1:real^2->real^1) y) % (F2:real^2->real^1) y) y0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `ns_pf_cov_lbox y0` THEN
    REWRITE_TAC[NS_PF_COV_LBOX] THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["F1"; "F2"] THEN MATCH_MP_TAC NS_PF_COV_W2_LOCAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_jet_bound m (:real^2) (F1:real^2->real^1) (C * (&1 + inv e) pow m) /\
                ns_jet_bound m (:real^2) (F2:real^2->real^1) (C * (&1 + inv e) pow m)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_jet_bound; DIMINDEX_2; IN_UNIV] THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["F1"; "F2"] THEN
    USE_THEN "fj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `(:real^2)`; `F1:real^2->real^1`; `F2:real^2->real^1`;
                 `C * (&1 + inv e) pow m`; `C * (&1 + inv e) pow m`] NS_JET_BOUND_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[OPEN_UNIV] THEN MAP_EVERY EXPAND_TAC ["F1"; "F2"] THEN
    REWRITE_TAC[NS_PF_COV_FACTOR_SMOOTH];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; DIMINDEX_2; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `y0:real^2`]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
  REWRITE_TAC[MULT_2; REAL_POW_ADD] THEN REAL_ARITH_TAC);;

let NS_PF_COV_W2_PERIODIC = prove
 (`!e (y:real^2) k. ns_zvec k ==> ns_pf_cov_w2 e (y + k) = ns_pf_cov_w2 e y`,
  REWRITE_TAC[ns_zvec; ns_pf_cov_w2; VECTOR_ADD_COMPONENT] THEN
  SIMP_TAC[NS_PF_COV_PB_PERIODIC]);;

let NS_PF_COV_W2_ZERO_NEAR = prove
 (`!e (y0:real^2).
     &0 < e /\ e <= &1 / &2 /\
     (e / &2 < abs(ns_pf_cov_red(y0$1)) \/ e / &2 < abs(ns_pf_cov_red(y0$2)))
     ==> ?V. open V /\ y0 IN V /\ !y. y IN V ==> ns_pf_cov_w2 e y = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[ns_pf_cov_red] THEN
  ABBREV_TAC `m1 = floor((y0:real^2)$1 + &1 / &2)` THEN ABBREV_TAC `m2 = floor((y0:real^2)$2 + &1 / &2)` THEN
  DISCH_TAC THEN
  EXISTS_TAC `ns_pf_cov_lbox y0 INTER
              ({y:real^2 | e / &2 < abs(y$1 - m1)} UNION {y | e / &2 < abs(y$2 - m2)})` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[NS_PF_COV_LBOX] THEN MATCH_MP_TAC OPEN_UNION THEN
    REWRITE_TAC[NS_PF_COV_OPEN_COMP_ABS_GT];
    ASM_REWRITE_TAC[IN_INTER; IN_UNION; IN_ELIM_THM; NS_PF_COV_LBOX];
    ALL_TAC] THEN
  X_GEN_TAC `y:real^2` THEN REWRITE_TAC[IN_INTER; IN_UNION; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:real`; `y0:real^2`; `y:real^2`] NS_PF_COV_W2_LOCAL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL; LIFT_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ENTIRE] THENL [DISJ1_TAC; DISJ2_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_BUMP_ZERO THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < e ==> abs e = e`; REAL_LE_RDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_COV_ITERATED_ZERO_NEAR = prove
 (`!(f:real^M->real^N) V p l.
     open V /\ p IN V /\ (!q. q IN V ==> f q = vec 0) ==> iterated_partial l f p = vec 0`,
  REPEAT STRIP_TAC THEN TRANS_TAC EQ_TRANS `iterated_partial l (\q:real^M. vec 0:real^N) p` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `V:real^M->bool` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN COND_CASES_TAC THEN REWRITE_TAC[]]);;

let NS_PF_COV_W2_LOWER = prove
 (`!e (y:real^2). &0 < e /\ e <= &1 /\ &0 <= y$1 /\ y$1 <= e / &8 /\ &0 <= y$2 /\ y$2 <= e / &8
                  ==> cutoff_flat(&15 / &64) pow 2 <= ns_pf_cov_w2 e y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cov_w2; REAL_POW_2] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[CUTOFF_FLAT_POS_LE] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_COV_PB_LOWER THEN ASM_REWRITE_TAC[]);;

let NS_PF_COV_W2_INT_LOWER = prove
 (`!e. &0 < e /\ e <= &1 / &2
       ==> cutoff_flat(&15 / &64) pow 4 * (e / &8) pow 2 <=
           drop(integral (interval[vec 0:real^2,vec 1]) (\y. lift(ns_pf_cov_w2 e y pow 2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y:real^2. lift(ns_pf_cov_w2 e y pow 2)) continuous_on (:real^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC NS_PF_COV_SM_POW THEN
    ASM_SIMP_TAC[OPEN_UNIV; NS_PF_COV_W2_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b:real^2. (\y:real^2. lift(ns_pf_cov_w2 e y pow 2)) integrable_on interval[a,b]`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  ABBREV_TAC `b0 = cutoff_flat(&15 / &64)` THEN
  SUBGOAL_THEN `&0 < b0` ASSUME_TAC THENL [EXPAND_TAC "b0" THEN REWRITE_TAC[NS_PF_COV_BUMP_B0]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `drop(integral (interval[vec 0:real^2,(e / &8) % vec 1]) (\y. lift(ns_pf_cov_w2 e y pow 2)))` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `drop(integral (interval[vec 0:real^2,(e / &8) % vec 1]) (\y. lift(b0 pow 4)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[INTEGRAL_CONST; DROP_CMUL; LIFT_DROP] THEN
      SUBGOAL_THEN `content(interval[vec 0:real^2,(e / &8) % vec 1]) = (e / &8) pow 2` SUBST1_TAC THENL
       [ASM_SIMP_TAC[CONTENT_CLOSED_INTERVAL_CASES; DIMINDEX_2; VEC_COMPONENT; VECTOR_MUL_COMPONENT;
                     REAL_MUL_RID; REAL_SUB_RZERO; REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POS;
                     PRODUCT_CONST_NUMSEG_1];
        REAL_ARITH_TAC];
      MATCH_MP_TAC INTEGRAL_DROP_LE THEN ASM_REWRITE_TAC[INTEGRABLE_CONST; LIFT_DROP] THEN
      REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VEC_COMPONENT; VECTOR_MUL_COMPONENT;
                  REAL_MUL_RID] THEN
      X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
      SUBGOAL_THEN `b0 pow 4 = (b0 pow 2) pow 2` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE; ASSUME `&0 < b0`] THEN
      EXPAND_TAC "b0" THEN MATCH_MP_TAC NS_PF_COV_W2_LOWER THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC INTEGRAL_SUBSET_DROP_LE THEN ASM_REWRITE_TAC[LIFT_DROP; REAL_LE_POW_2] THEN
    REWRITE_TAC[SUBSET_INTERVAL; DIMINDEX_2; FORALL_2; VEC_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_COV_F18_LOADED\n";;

(* ========================================================================= *)
(* Fragment f19: the label windows of the free primary data.  For a label   *)
(* gamma with band level gap d = i(l) - i_c(l), window width                 *)
(* e = c_band(l) / 8 and centre Ys = cen + xi0 v_r (chig(xi0) <> 0):          *)
(*   win(H) = w2_e(J^d H - Ys),                                              *)
(* smooth, with jets C (1 + 1/e)^(2m), invariant under the shifts that are  *)
(* integral at level d, vanishing near points off the closed window, whose  *)
(* points have rectangle coordinates (xi0 + d1, d2) with |d1|, |d2| <= e,    *)
(* and with torus mean square at least b0^4 (e/8)^2 (Haar invariance of the *)
(* covering power, NS_LEMMA_6_2, and translation invariance).                *)
(* ========================================================================= *)

let ns_pf_cov_xi0 = new_definition
 `ns_pf_cov_xi0 (g:ns69geo) = @s. ~(ns69g_chig g s = &0)`;;

let ns_pf_cov_ystar = new_definition
 `ns_pf_cov_ystar (g:ns69geo) (lab:num#(int#int#int)#bool) =
    ns69g_cen g lab + ns_pf_cov_xi0 g % ns_vr`;;

let ns_pf_cov_ew = new_definition
 `ns_pf_cov_ew (c:ns69ctx) (lab:num#(int#int#int)#bool) = ns_cband (ns69_h c) (ns_lband lab) / &8`;;

let ns_pf_cov_dl = new_definition
 `ns_pf_cov_dl (c:ns69ctx) (lab:num#(int#int#int)#bool) =
    ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)`;;

let ns_pf_cov_win = new_definition
 `ns_pf_cov_win (c:ns69ctx) (g:ns69geo) lab (H:real^2) =
    ns_pf_cov_w2 (ns_pf_cov_ew c lab) (ns_Jpow (ns_pf_cov_dl c lab) H - ns_pf_cov_ystar g lab)`;;

(* Translation invariance of the torus integral (copy of                     *)
(* NS_PF_RADIAL_TRANSLATE1 and NS_PF_RADIAL_TORUS_TRANSLATE of              *)
(* ns_pf_radial_l82.ml, renamed).                                            *)
let NS_PF_COV_TRANSLATE1 = prove
 (`!(g:real^1->real^N) c.
     g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x)
     ==> integral (interval[vec 0,vec 1]) (\x. g(x + c)) = integral (interval[vec 0,vec 1]) g`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[VECTOR_ADD_SYM] THEN
  REWRITE_TAC[INTEGRAL_TRANSLATION] THEN
  REWRITE_TAC[GSYM INTERVAL_TRANSLATION; VECTOR_ADD_RID] THEN
  MATCH_MP_TAC NS_PF_TORUS_OFFSET1 THEN ASM_REWRITE_TAC[]);;

let NS_PF_COV_VEC2_ADD = prove
 (`!a b (c:real^2). vector[a; b] + c = vector[a + c$1; b + c$2]:real^2`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT; VECTOR_2]);;

let NS_PF_COV_TORUS_TRANSLATE = prove
 (`!(Fu:real^2->real^N) c.
     Fu continuous_on (:real^2) /\ (!y a. ns_zvec a ==> Fu(y + a) = Fu y)
     ==> integral (interval[vec 0,vec 1]) (\y. Fu(y + c)) = integral (interval[vec 0,vec 1]) Fu`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `Fu:real^2->real^N` NS_PF_TORUS_SLICE_PER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!d:real^2. (\y:real^2. (Fu:real^2->real^N)(y + d)) continuous_on (:real^2)` ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(\y:real^2. (Fu:real^2->real^N)(y + d)) = Fu o (\y. y + d)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST] THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d:real^2. (\y:real^2. (Fu:real^2->real^N)(y + d)) continuous_on interval[vec 0,vec 1] /\
                           Fu continuous_on interval[vec 0,vec 1]`
    ASSUME_TAC THENL [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `integral (interval[vec 0,vec 1]) (\y:real^2. (Fu:real^2->real^N)(y + vector[(c:real^2)$1; &0]))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `\y:real^2. (Fu:real^2->real^N)(y + c)` NS_TI_FUBINI) THEN
    MP_TAC(ISPEC `\y:real^2. (Fu:real^2->real^N)(y + vector[(c:real^2)$1; &0])` NS_TI_FUBINI) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `s:real^1` THEN REWRITE_TAC[NS_PF_COV_VEC2_ADD; VECTOR_2; REAL_ADD_RID] THEN
    MP_TAC(ISPECL [`\u:real^1. (Fu:real^2->real^N)(vector[drop s + (c:real^2)$1; drop u])`;
                   `lift((c:real^2)$2)`] NS_PF_COV_TRANSLATE1) THEN
    ASM_SIMP_TAC[NS_PF_TORUS_SLICE_CONT; DROP_ADD; LIFT_DROP; DROP_VEC];
    MP_TAC(ISPEC `\y:real^2. (Fu:real^2->real^N)(y + vector[(c:real^2)$1; &0])` NS_TI_FUBINI_ALT) THEN
    MP_TAC(ISPEC `Fu:real^2->real^N` NS_TI_FUBINI_ALT) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `t:real^1` THEN REWRITE_TAC[NS_PF_COV_VEC2_ADD; VECTOR_2; REAL_ADD_RID] THEN
    MP_TAC(ISPECL [`\u:real^1. (Fu:real^2->real^N)(vector[drop u; drop t])`; `lift((c:real^2)$1)`]
      NS_PF_COV_TRANSLATE1) THEN
    ASM_SIMP_TAC[NS_PF_TORUS_SLICE_CONT; DROP_ADD; LIFT_DROP; DROP_VEC]]);;

print_string "NS_PF_COV_F19A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Smoothness, jets, periodicity and support of the label window.            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_WIN_REP = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     (\H. lift(ns_pf_cov_win c g lab H)) =
     (\y. lift(ns_pf_cov_w2 (ns_pf_cov_ew c lab) y)) o
     (\H. ns_Jpow (ns_pf_cov_dl c lab) H + --(ns_pf_cov_ystar g lab))`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pf_cov_win; VECTOR_SUB]);;

let NS_PF_COV_WIN_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 < ns_pf_cov_ew c lab /\ ns_pf_cov_ew c lab <= &1 / &2
     ==> smooth_map_on (:real^2) (\H. lift(ns_pf_cov_win c g lab H))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_COV_WIN_REP] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^2)` THEN
  ASM_SIMP_TAC[OPEN_UNIV; SUBSET_UNIV; NS_PF_COV_W2_SMOOTH] THEN
  MATCH_MP_TAC NS_PF_COV_AFFINE_SMOOTH THEN REWRITE_TAC[OPEN_UNIV; ETA_AX; NS_PF_CLASSES_JPOW_LINEAR]);;

let NS_PF_COV_JPOW_BASIS_BOUND = prove
 (`!d i. 1 <= i /\ i <= 2 ==> norm(ns_Jpow d (basis i:real^2)) <= &2 * &6 pow d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`d:num`; `basis i:real^2`; `&1`] NS_PF_LABELS_JPOW_BOUND) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `1 <= i /\ i <= dimindex(:2)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[DIMINDEX_2]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`basis i:real^2`; `1`] COMPONENT_LE_NORM);
      MP_TAC(ISPECL [`basis i:real^2`; `2`] COMPONENT_LE_NORM)] THEN
    ASM_SIMP_TAC[NORM_BASIS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_RID] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ns_Jpow d (basis i:real^2)` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_COV_WIN_JETS = prove
 (`!m. ?C. &0 <= C /\
           !(c:ns69ctx) (g:ns69geo) lab l H.
             &0 < ns_pf_cov_ew c lab /\ ns_pf_cov_ew c lab <= &1 / &2 /\ ns_pf_cov_dl c lab <= 2 /\
             ALL (\i. 1 <= i /\ i <= 2) l /\ LENGTH l <= m
             ==> norm(iterated_partial l (\H. lift(ns_pf_cov_win c g lab H)) H)
                 <= C * (&1 + inv(ns_pf_cov_ew c lab)) pow (2 * m)`,
  GEN_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:M`; `:2`,`:K`; `:1`,`:N`] (SPEC `m:num` NS_PF_COV_JET_COMPOSE_AT)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comp"))) THEN
  MP_TAC(SPEC `m:num` NS_PF_COV_W2_JETS) THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wj"))) THEN
  EXISTS_TAC `C1 * C2 * (&1 + &72) pow m` THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_ADD; REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `l:num list`;
                       `H:real^2`] THEN
  STRIP_TAC THEN REWRITE_TAC[NS_PF_COV_WIN_REP] THEN
  ABBREV_TAC `e = ns_pf_cov_ew c lab` THEN ABBREV_TAC `d = ns_pf_cov_dl c lab` THEN
  SUBGOAL_THEN `&6 pow d <= &36` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&6 pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "comp" (MP_TAC o SPECL
    [`(:real^2)`; `(:real^2)`;
     `\H. ns_Jpow d H + --(ns_pf_cov_ystar g (lab:num#(int#int#int)#bool))`;
     `\y:real^2. lift(ns_pf_cov_w2 e y)`; `\H:real^2. C2 * (&1 + inv e) pow (2 * m)`; `&72`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_AFFINE_SMOOTH THEN REWRITE_TAC[OPEN_UNIV; ETA_AX; NS_PF_CLASSES_JPOW_LINEAR];
      ASM_SIMP_TAC[NS_PF_COV_W2_SMOOTH];
      REPEAT STRIP_TAC THEN USE_THEN "wj" MATCH_MP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_AFFINE_JETS THEN
      ASM_REWRITE_TAC[ETA_AX; NS_PF_CLASSES_JPOW_LINEAR] THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN REWRITE_TAC[DIMINDEX_2] THEN STRIP_TAC THEN
        TRANS_TAC REAL_LE_TRANS `&2 * &6 pow d` THEN
        ASM_SIMP_TAC[NS_PF_COV_JPOW_BASIS_BOUND] THEN ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `H:real^2`]) THEN
  ASM_REWRITE_TAC[DIMINDEX_2; IN_UNIV] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN REAL_ARITH_TAC);;

let NS_PF_COV_WIN_PERIODIC = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) d.
     ns_zvec(ns_Jpow (ns_pf_cov_dl c lab) d)
     ==> ns_pf_cov_win c g lab (H + d) = ns_pf_cov_win c g lab H`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cov_win] THEN
  SUBGOAL_THEN `ns_Jpow (ns_pf_cov_dl c lab) (H + d) - ns_pf_cov_ystar g lab =
                (ns_Jpow (ns_pf_cov_dl c lab) H - ns_pf_cov_ystar g lab) +
                ns_Jpow (ns_pf_cov_dl c (lab:num#(int#int#int)#bool)) (d:real^2)`
  SUBST1_TAC THENL
   [MP_TAC(SPEC `ns_pf_cov_dl c (lab:num#(int#int#int)#bool)` NS_PF_CLASSES_JPOW_LINEAR) THEN
    SIMP_TAC[LINEAR_ADD] THEN DISCH_TAC THEN VECTOR_ARITH_TAC;
    ASM_SIMP_TAC[NS_PF_COV_W2_PERIODIC]]);;

let NS_PF_COV_WIN_ZERO_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H0:real^2).
     &0 < ns_pf_cov_ew c lab /\ ns_pf_cov_ew c lab <= &1 / &2 /\
     (ns_pf_cov_ew c lab / &2 <
        abs(ns_pf_cov_red((ns_Jpow (ns_pf_cov_dl c lab) H0 - ns_pf_cov_ystar g lab)$1)) \/
      ns_pf_cov_ew c lab / &2 <
        abs(ns_pf_cov_red((ns_Jpow (ns_pf_cov_dl c lab) H0 - ns_pf_cov_ystar g lab)$2)))
     ==> ?V. open V /\ H0 IN V /\ !H. H IN V ==> ns_pf_cov_win c g lab H = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_pf_cov_ew c lab`;
                 `ns_Jpow (ns_pf_cov_dl c lab) H0 - ns_pf_cov_ystar g (lab:num#(int#int#int)#bool)`]
    NS_PF_COV_W2_ZERO_NEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:real^2->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `{H:real^2 | ns_Jpow (ns_pf_cov_dl c lab) H - ns_pf_cov_ystar g lab IN W}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[ns_pf_cov_win] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUS_SUB THEN REWRITE_TAC[CONTINUOUS_CONST; ETA_AX] THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[NS_PF_CLASSES_JPOW_LINEAR]);;

(* Points of the closed window lie in the rectangle, at rectangle           *)
(* coordinates within e of (xi0, 0).                                        *)
let NS_PF_COV_WIN_COORDS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2).
     &0 < ns_pf_cov_ew c lab /\
     abs(ns_pf_cov_red((ns_Jpow (ns_pf_cov_dl c lab) H - ns_pf_cov_ystar g lab)$1)) <=
       ns_pf_cov_ew c lab / &2 /\
     abs(ns_pf_cov_red((ns_Jpow (ns_pf_cov_dl c lab) H - ns_pf_cov_ystar g lab)$2)) <=
       ns_pf_cov_ew c lab / &2
     ==> ?d1 d2 k. abs d1 <= ns_pf_cov_ew c lab /\ abs d2 <= ns_pf_cov_ew c lab /\ ns_zvec k /\
                   ns_Jpow (ns_pf_cov_dl c lab) H =
                   ns69g_cen g lab + (ns_pf_cov_xi0 g + d1) % ns_vr + d2 % ns_vt + k`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `y = ns_Jpow (ns_pf_cov_dl c lab) H - ns_pf_cov_ystar g (lab:num#(int#int#int)#bool)` THEN
  ABBREV_TAC `e = ns_pf_cov_ew c (lab:num#(int#int#int)#bool)` THEN STRIP_TAC THEN
  ABBREV_TAC `z1 = ns_pf_cov_red((y:real^2)$1)` THEN ABBREV_TAC `z2 = ns_pf_cov_red((y:real^2)$2)` THEN
  MP_TAC NS_PF_LABELS_BG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &1 + ns_bg pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(z1 - ns_bg * z2) / (&1 + ns_bg pow 2)`; `(ns_bg * z1 + z2) / (&1 + ns_bg pow 2)`;
    `vector[floor((y:real^2)$1 + &1 / &2); floor(y$2 + &1 / &2)]:real^2`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH
     `abs z1 <= e / &2 /\ abs(b * z2) <= e / &2 /\ &0 <= e * b pow 2
      ==> abs(z1 - b * z2) <= e * (&1 + b pow 2)`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_LT_IMP_LE; REAL_ABS_MUL;
                 REAL_ARITH `&0 < b ==> abs b = b`] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH
     `abs z2 <= e / &2 /\ abs(b * z1) <= e / &2 /\ &0 <= e * b pow 2
      ==> abs(b * z1 + z2) <= e * (&1 + b pow 2)`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_LT_IMP_LE; REAL_ABS_MUL;
                 REAL_ARITH `&0 < b ==> abs b = b`] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_zvec; VECTOR_2; FLOOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Jpow (ns_pf_cov_dl c lab) H = ns_pf_cov_ystar g lab + (y:real^2)` SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_cov_ystar; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; VECTOR_2; ns_vr; ns_vt] THEN
  MAP_EVERY EXPAND_TAC ["z1"; "z2"] THEN REWRITE_TAC[ns_pf_cov_red] THEN
  UNDISCH_TAC `&0 < &1 + ns_bg pow 2` THEN CONV_TAC REAL_FIELD);;

(* The torus mean square of the window.                                     *)
let NS_PF_COV_WIN_INT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 < ns_pf_cov_ew c lab /\ ns_pf_cov_ew c lab <= &1 / &2
     ==> integral (interval[vec 0,vec 1]) (\H. lift(ns_pf_cov_win c g lab H pow 2)) =
         integral (interval[vec 0,vec 1]) (\y. lift(ns_pf_cov_w2 (ns_pf_cov_ew c lab) y pow 2))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `e = ns_pf_cov_ew c (lab:num#(int#int#int)#bool)` THEN
  SUBGOAL_THEN `(\y:real^2. lift(ns_pf_cov_w2 e y pow 2)) continuous_on (:real^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC NS_PF_COV_SM_POW THEN
    ASM_SIMP_TAC[OPEN_UNIV; NS_PF_COV_W2_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y a:real^2. ns_zvec a ==> lift(ns_pf_cov_w2 e (y + a) pow 2) = lift(ns_pf_cov_w2 e y pow 2)`
  ASSUME_TAC THENL [SIMP_TAC[NS_PF_COV_W2_PERIODIC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\Y:real^2. lift(ns_pf_cov_w2 e (Y + --(ns_pf_cov_ystar g (lab:num#(int#int#int)#bool))) pow 2)`;
                 `ns_pf_cov_dl c (lab:num#(int#int#int)#bool)`] (CONJUNCT1 NS_LEMMA_6_2)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\Y:real^2. lift(ns_pf_cov_w2 e (Y + --(ns_pf_cov_ystar g (lab:num#(int#int#int)#bool))) pow 2)) =
        (\y. lift(ns_pf_cov_w2 e y pow 2)) o (\Y. Y + --(ns_pf_cov_ystar g lab))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST] THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(y + a) + --(ns_pf_cov_ystar g (lab:num#(int#int#int)#bool)) =
                    (y + --(ns_pf_cov_ystar g lab)) + a:real^2` SUBST1_TAC THENL
       [VECTOR_ARITH_TAC; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_cov_win; VECTOR_SUB] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`\y:real^2. lift(ns_pf_cov_w2 e y pow 2)`;
                 `--(ns_pf_cov_ystar g (lab:num#(int#int#int)#bool))`] NS_PF_COV_TORUS_TRANSLATE) THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_COV_WIN_INT_LOWER = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 < ns_pf_cov_ew c lab /\ ns_pf_cov_ew c lab <= &1 / &2
     ==> cutoff_flat(&15 / &64) pow 4 * (ns_pf_cov_ew c lab / &8) pow 2 <=
         drop(integral (interval[vec 0,vec 1]) (\H. lift(ns_pf_cov_win c g lab H pow 2)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_COV_WIN_INT] THEN
  MATCH_MP_TAC NS_PF_COV_W2_INT_LOWER THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_COV_F19_LOADED\n";;

(* ========================================================================= *)
(* Fragment f20: the half powers of T0star on the shell -- |T0star|^(1/2)  *)
(* and T0star_k |T0star|^(-1/2) have weight sqrt(zeta) -- and the amplitude *)
(* factors va_i of the free primary data (i = 1: |T0star|^(1/2); i = 2, 3:  *)
(* T0star_(i-1) |T0star|^(-1/2)), extended by zero off the open shell; they *)
(* are smooth on the lifted chart domain (smooth zero extension, f16).      *)
(* ========================================================================= *)

let NS_PF_COV_RPOW_MQUART_DOT = prove
 (`!w:real^N. (w dot w) rpow --(&1 / &4) = inv(sqrt(norm w))`,
  GEN_TAC THEN REWRITE_TAC[RPOW_NEG] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `&0 <= (w:real^N) dot w` ASSUME_TAC THENL [REWRITE_TAC[DOT_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &4 = (&1 / &2) * (&1 / &2)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RPOW_RPOW] THEN ASM_SIMP_TAC[RPOW_SQRT] THEN
  REWRITE_TAC[vector_norm] THEN ASM_SIMP_TAC[RPOW_SQRT; SQRT_POS_LE]);;

let NS_PF_COV_RPOW_MQUART_SQ = prove
 (`!z. &0 < z ==> (z * z) rpow --(&1 / &4) = inv(sqrt z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `&0 <= z * z` ASSUME_TAC THENL [REWRITE_TAC[REAL_LE_SQUARE]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &4 = (&1 / &2) * (&1 / &2)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RPOW_RPOW] THEN ASM_SIMP_TAC[RPOW_SQRT] THEN
  REWRITE_TAC[GSYM REAL_POW_2; POW_2_SQRT_ABS] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < z ==> abs z = z`; RPOW_SQRT; REAL_LT_IMP_LE]);;

let NS_PF_COV_T0HALF_WB = prove
 (`!(c:ns69ctx) (s:A->real^(3,2)finite_sum->bool) E S.
     ns69_fixed c /\ (!j x. x IN s j ==> x IN ns_cshell c /\ &1 <= S j) /\ (!j. &0 < E j)
     ==> ns_wbound s E S (\j. ns_shelld c) (\j p. sqrt(ns_shellw c p)) (&0)
           (\j p. lift(sqrt(norm(ns_T0star c (fstcart p))))) /\
         (!k. ns_wbound s E S (\j. ns_shelld c) (\j p. sqrt(ns_shellw c p)) (&0)
                (\j p. lift(ns_T0star c (fstcart p)$k / sqrt(norm(ns_T0star c (fstcart p))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hs") ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j x. (x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j ==> x IN ns_cshell c`
  (LABEL_TAC "sub") THENL
   [MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "hs" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. (s:A->real^(3,2)finite_sum->bool) j SUBSET ns_cshell c` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    NS_PF_COV_MEMSH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_T0STAR_LOWER) THEN
  DISCH_THEN(X_CHOOSE_THEN `c':real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_OPEN_CSHELL) THEN
  SUBGOAL_THEN `smooth_map_on (ns_cshell c) (\p. ns_T0star c (fstcart p))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_COV_T0STAR_SMOOTH; NS_PF_CLASSES_CSHELL_LDOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ns_cshell c
        ==> &0 < ns_shellw c p /\ &1 <= ns_shelld c p /\
            &0 < norm(ns_T0star c (fstcart p)) /\
            (c' * ns_shellw c p) * (c' * ns_shellw c p) <=
            ns_T0star c (fstcart p) dot ns_T0star c (fstcart p)`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "low" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME `(p:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
    SUBGOAL_THEN `&0 < c' * ns_shellw c p` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM NORM_POW_2; REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j x. (x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j
          ==> x IN ns_cshell c /\ &1 <= S j * ns_shelld c x /\ &0 < ns_shellw c x /\
              &0 < norm(ns_T0star c (fstcart x)) /\
              (c' * ns_shellw c x) * (c' * ns_shellw c x) <=
              ns_T0star c (fstcart x) dot ns_T0star c (fstcart x)`
  (LABEL_TAC "sx") THENL
   [MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:real^(3,2)finite_sum) IN ns_cshell c` ASSUME_TAC THENL
     [NS_PF_COV_MEMSH_TAC; ALL_TAC] THEN
    USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hs" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `s:A->real^(3,2)finite_sum->bool`; `E:A->real`; `S:A->real`]
         NS_PF_COV_T0STAR_WB) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `s:A->real^(3,2)finite_sum->bool`; `E:A->real`; `S:A->real`]
         NS_PF_COV_T0NORM_WB) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_wbound (s:A->real^(3,2)finite_sum->bool) E S (\j. ns_shelld c)
      (\j p. ns_shellw c p * ns_shellw c p) (&0)
      (\j p. lift(ns_T0star c (fstcart p) dot ns_T0star c (fstcart p)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:A->real^(3,2)finite_sum->bool`; `\j:A. ns_cshell c`; `E:A->real`; `S:A->real`;
                   `\j:A. ns_shelld c`; `\j:A. ns_shellw c`; `\j:A. ns_shellw c`; `&0`; `&0`;
                   `\(x:real^2) (y:real^2). lift(x dot y)`;
                   `\j:A p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`;
                   `\j:A p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`]
           NS_PF_CLASSES_WB_BILINEAR) THEN
    REWRITE_TAC[BILINEAR_DOT; REAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
    SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  (* |T0star|^(-1/2) with weight zeta^(-1/2) *)
  SUBGOAL_THEN
   `ns_wbound (s:A->real^(3,2)finite_sum->bool) E S (\j. ns_shelld c)
      (\j p. inv(sqrt(ns_shellw c p))) (&0)
      (\j p. lift(inv(sqrt(norm(ns_T0star c (fstcart p))))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:A->real^(3,2)finite_sum->bool`; `\j:A. ns_cshell c`; `E:A->real`; `S:A->real`;
                   `\j:A. ns_shelld c`; `\j:A p:real^(3,2)finite_sum. ns_shellw c p * ns_shellw c p`;
                   `--(&1 / &4)`;
                   `\j:A p:real^(3,2)finite_sum. lift(ns_T0star c (fstcart p) dot ns_T0star c (fstcart p))`;
                   `c' * c'`; `0`] NS_PF_COV_WB_RPOW) THEN
    REWRITE_TAC[LIFT_DROP; real_pow; REAL_MUL_LID] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REAL_ARITH_TAC; REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(y:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
        STRIP_TAC THEN REWRITE_TAC[GSYM NORM_POW_2] THEN MATCH_MP_TAC REAL_POW_LT THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
        USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
          (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
        STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_MUL];
        MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
        USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
          (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
        STRIP_TAC THEN
        UNDISCH_TAC `(c' * ns_shellw c x) * (c' * ns_shellw c x) <=
                     ns_T0star c (fstcart x) dot ns_T0star c (fstcart x)` THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_COV_WB_WEIGHT_EQ THEN
    EXISTS_TAC `\j:A p:real^(3,2)finite_sum. (ns_shellw c p * ns_shellw c p) rpow --(&1 / &4)` THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_COV_RPOW_MQUART_SQ THEN
      USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
    MAP_EVERY EXISTS_TAC
     [`\j:A. ns_cshell c`;
      `\j:A p:real^(3,2)finite_sum. lift((ns_T0star c (fstcart p) dot ns_T0star c (fstcart p)) rpow --(&1 / &4))`] THEN
    ASM_REWRITE_TAC[NS_PF_COV_RPOW_MQUART_DOT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_cshell c) (\p. lift(norm(ns_T0star c (fstcart p)))) /\
    smooth_map_on (ns_cshell c) (\p. lift(inv(sqrt(norm(ns_T0star c (fstcart p)))))) /\
    (!k. smooth_map_on (ns_cshell c) (\p. lift(ns_T0star c (fstcart p)$k)))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `smooth_map_on (ns_cshell c) (\p. lift(norm(ns_T0star c (fstcart p))))` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_NORM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(p:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
      SIMP_TAC[GSYM NORM_POS_LT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_cshell c`; `\p:real^(3,2)finite_sum. lift(sqrt(norm(ns_T0star c (fstcart p))))`]
        SMOOTH_MAP_ON_LIFT_INV) THEN
      REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`ns_cshell c`; `\p:real^(3,2)finite_sum. lift(norm(ns_T0star c (fstcart p)))`]
          SMOOTH_MAP_ON_LIFT_SQRT) THEN
        REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(p:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
        SIMP_TAC[];
        X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(p:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
        STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
        ASM_REWRITE_TAC[]];
      GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:A->real^(3,2)finite_sum->bool`; `\j:A. ns_cshell c`; `E:A->real`; `S:A->real`;
                   `\j:A. ns_shelld c`; `\j:A. ns_shellw c`;
                   `\j:A p:real^(3,2)finite_sum. inv(sqrt(ns_shellw c p))`; `&0`; `&0`;
                   `\j:A p:real^(3,2)finite_sum. lift(norm(ns_T0star c (fstcart p)))`;
                   `\j:A p:real^(3,2)finite_sum. lift(inv(sqrt(norm(ns_T0star c (fstcart p)))))`]
           NS_PF_CLASSES_WB_DROPMUL) THEN
    REWRITE_TAC[REAL_ADD_LID; LIFT_DROP] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ETA_AX] THEN MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN
      DISCH_TAC THEN
      USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
      STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ; SQRT_POS_LE];
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC NS_PF_COV_WB_WEIGHT_EQ THEN
    EXISTS_TAC `\j:A p:real^(3,2)finite_sum. ns_shellw c p * inv(sqrt(ns_shellw c p))` THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
      STRIP_TAC THEN
      MP_TAC(SPEC `ns_shellw c x` SQRT_POW_2) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < sqrt(ns_shellw c x)` MP_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
    MAP_EVERY EXISTS_TAC
     [`\j:A. ns_cshell c`;
      `\j:A p:real^(3,2)finite_sum. norm(ns_T0star c (fstcart p)) %
                                    lift(inv(sqrt(norm(ns_T0star c (fstcart p)))))`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^(3,2)finite_sum) IN ns_cshell c`))) THEN
    STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ] THEN
    MP_TAC(SPEC `norm(ns_T0star c (fstcart(x:real^(3,2)finite_sum)))` SQRT_POW_2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sqrt(norm(ns_T0star c (fstcart(x:real^(3,2)finite_sum))))` MP_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  MP_TAC(ISPECL [`s:A->real^(3,2)finite_sum->bool`; `\j:A. ns_cshell c`; `E:A->real`; `S:A->real`;
                 `\j:A. ns_shelld c`; `\j:A. ns_shellw c`; `&0`;
                 `\j:A p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`; `k:num`] NS_PF_COV_WB_COMPONENT) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:A->real^(3,2)finite_sum->bool`; `\j:A. ns_cshell c`; `E:A->real`; `S:A->real`;
                 `\j:A. ns_shelld c`; `\j:A. ns_shellw c`;
                 `\j:A p:real^(3,2)finite_sum. inv(sqrt(ns_shellw c p))`; `&0`; `&0`;
                 `\j:A p:real^(3,2)finite_sum. lift(ns_T0star c (fstcart p)$k)`;
                 `\j:A p:real^(3,2)finite_sum. lift(inv(sqrt(norm(ns_T0star c (fstcart p)))))`]
         NS_PF_CLASSES_WB_DROPMUL) THEN
  REWRITE_TAC[REAL_ADD_LID; LIFT_DROP] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ETA_AX] THEN MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN
    DISCH_TAC THEN
    USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ; SQRT_POS_LE];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC NS_PF_COV_WB_WEIGHT_EQ THEN
  EXISTS_TAC `\j:A p:real^(3,2)finite_sum. ns_shellw c p * inv(sqrt(ns_shellw c p))` THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:A->real^(3,2)finite_sum->bool) j`))) THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `ns_shellw c x` SQRT_POW_2) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sqrt(ns_shellw c x)` MP_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\j:A p:real^(3,2)finite_sum. lift(ns_T0star c (fstcart p)$k / sqrt(norm(ns_T0star c (fstcart p))))) =
    (\j p. ns_T0star c (fstcart p)$k % lift(inv(sqrt(norm(ns_T0star c (fstcart p))))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL; real_div]; ASM_REWRITE_TAC[]]);;

print_string "NS_PF_COV_F20A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The amplitude factors va_i.                                               *)
(* ------------------------------------------------------------------------- *)

let ns_pf_cov_vf = new_definition
 `ns_pf_cov_vf (c:ns69ctx) i (p:real^(3,2)finite_sum) =
    if i = 1 then sqrt(norm(ns_T0star c (fstcart p)))
    else ns_T0star c (fstcart p)$(i - 1) / sqrt(norm(ns_T0star c (fstcart p)))`;;

let ns_pf_cov_va = new_definition
 `ns_pf_cov_va (c:ns69ctx) i (p:real^(3,2)finite_sum) =
    if p IN ns_cshell c then ns_pf_cov_vf c i p else &0`;;

let NS_PF_COV_T0_POS = prove
 (`!(c:ns69ctx) p. ns69_fixed c /\ p IN ns_cshell c ==> &0 < norm(ns_T0star c (fstcart p))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_T0STAR_LOWER) THEN
  DISCH_THEN(X_CHOOSE_THEN `c':real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LTE_TRANS `c' * ns_shellw c p` THEN ASM_SIMP_TAC[REAL_LT_MUL]);;

let NS_PF_COV_VF_SMOOTH = prove
 (`!(c:ns69ctx) i. ns69_fixed c ==> smooth_map_on (ns_cshell c) (\p. lift(ns_pf_cov_vf c i p))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_OPEN_CSHELL) THEN
  SUBGOAL_THEN `smooth_map_on (ns_cshell c) (\p. ns_T0star c (fstcart p))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_COV_T0STAR_SMOOTH; NS_PF_CLASSES_CSHELL_LDOM];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_cshell c) (\p. lift(sqrt(norm(ns_T0star c (fstcart p)))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_cshell c`; `\p:real^(3,2)finite_sum. lift(norm(ns_T0star c (fstcart p)))`]
      SMOOTH_MAP_ON_LIFT_SQRT) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_COV_T0_POS] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_NORM THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM NORM_POS_LT; NS_PF_COV_T0_POS];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_cov_vf] THEN ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ns_cshell c`; `\p:real^(3,2)finite_sum. lift(ns_T0star c (fstcart p)$(i - 1))`;
                 `\p:real^(3,2)finite_sum. lift(sqrt(norm(ns_T0star c (fstcart p))))`]
    SMOOTH_MAP_ON_LIFT_DIV) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
    ASM_SIMP_TAC[NS_PF_COV_T0_POS]]);;

let NS_PF_COV_VF_WB = prove
 (`!(c:ns69ctx) (s:A->real^(3,2)finite_sum->bool) E S i.
     ns69_fixed c /\ (!j x. x IN s j ==> x IN ns_cshell c /\ &1 <= S j) /\ (!j. &0 < E j)
     ==> ns_wbound s E S (\j. ns_shelld c) (\j p. sqrt(ns_shellw c p)) (&0)
           (\j p. lift(ns_pf_cov_vf c i p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `s:A->real^(3,2)finite_sum->bool`; `E:A->real`; `S:A->real`]
    NS_PF_COV_T0HALF_WB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_cov_vf] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[]);;

let NS_PF_COV_VA_EQ = prove
 (`!(c:ns69ctx) i. (\p. lift(ns_pf_cov_va c i p)) =
                   (\q. if q IN ns_cshell c then lift(ns_pf_cov_vf c i q) else vec 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_pf_cov_va] THEN GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[LIFT_NUM]);;

let NS_PF_COV_VA_SMOOTH = prove
 (`!(c:ns69ctx) i. ns69_fixed c ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(ns_pf_cov_va c i p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_COV_VA_EQ] THEN
  MATCH_MP_TAC NS_PF_COV_SHELL_FE THEN ASM_SIMP_TAC[NS_PF_COV_VF_SMOOTH] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `\j:num. ns_cshell c`; `\j:num. &1`; `\j:num. &1`; `i:num`]
    NS_PF_COV_VF_WB) THEN
  ASM_REWRITE_TAC[REAL_LT_01; REAL_LE_REFL] THEN
  REWRITE_TAC[ns_wbound; NS_PF_CLASSES_DIM5] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:real^(3,2)finite_sum`) THEN
  ASM_REWRITE_TAC[RPOW_0; REAL_MUL_LID] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(REAL_ARITH `x <= C * a * b ==> x <= C * b * a`) THEN
                       ACCEPT_TAC th));;

let NS_PF_COV_VA_WB = prove
 (`!(c:ns69ctx) (s:A->real^(3,2)finite_sum->bool) E S i.
     ns69_fixed c /\ (!j x. x IN s j ==> x IN ns_cshell c /\ &1 <= S j) /\ (!j. &0 < E j)
     ==> ns_wbound s E S (\j. ns_shelld c) (\j p. sqrt(ns_shellw c p)) (&0)
           (\j p. lift(ns_pf_cov_va c i p))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
  MAP_EVERY EXISTS_TAC [`\j:A. ns_cshell c`; `\j:A p:real^(3,2)finite_sum. lift(ns_pf_cov_vf c i p)`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:A` THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`j:A`; `x:real^(3,2)finite_sum`]) THEN ASM_SIMP_TAC[];
      SIMP_TAC[ns_pf_cov_va]];
    MATCH_MP_TAC NS_PF_COV_VF_WB THEN ASM_REWRITE_TAC[]]);;

(* The product identity behind the covariance clause (7.26).               *)
let NS_PF_COV_VF_PROD = prove
 (`!(c:ns69ctx) p k. ns69_fixed c /\ p IN ns_cshell c /\ (k = 1 \/ k = 2)
     ==> ns_pf_cov_vf c 1 p * ns_pf_cov_vf c (k + 1) p = ns_T0star c (fstcart p)$k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(k + 1 = 1) /\ (k + 1) - 1 = k` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_cov_vf] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_COV_T0_POS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN SUBGOAL_THEN `&0 < sqrt(norm(ns_T0star c (fstcart(p:real^(3,2)finite_sum))))` MP_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

print_string "NS_PF_COV_F20_LOADED\n";;

(* ========================================================================= *)
(* Fragment f21: jets of the slow cutoffs eta_gamma(x) = chi(qs x) sm(x).   *)
(* A smooth function of qs has bounded jets on the chart shell (q-scale     *)
(* class on the compact box, f12, f13); the slow masks have jets C S^(3|l|) *)
(* (ns_slow_partition); hence the class bound with weight 1, exponent 0 and *)
(* growth (S delta^-1)^(3m) on lifted shell families.                      *)
(* ========================================================================= *)

let NS_PF_COV_XSH_PHIJETS = prove
 (`!(c:ns69ctx) (phi:real->real) m.
     ns69_fixed c /\ smooth_map_on (:real^1) (lift o phi o drop)
     ==> ?B. &0 <= B /\ ns_jet_bound m (ns_pf_cov_xsh c) (\x. lift(phi(ns_qs (ns69_h c) x))) B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ns_pf_cov_xsh c
        ==> &0 < (x:real^3)$3 /\
            ns_pf_cov_gam (ns69_h c) x IN
            interval[pastecart (vector[--(&8 * ns69_Xb c + &1); --(&4); &0]:real^3) (lift(&1 / &4)),
                     pastecart (vector[&8 * ns69_Xb c + &1; &4; &4]:real^3) (lift(&4))]`
  (LABEL_TAC "inK") THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_COV_XSH_FACTS) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_COV_XSH_GAM_K THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `&8 * ns69_Xb c + &1`] NS_PF_COV_K_U) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `h = ns69_h c` THEN
  ABBREV_TAC `K = interval[pastecart (vector[--(&8 * ns69_Xb c + &1); --(&4); &0]:real^3) (lift(&1 / &4)),
                           pastecart (vector[&8 * ns69_Xb c + &1; &4; &4]:real^3) (lift(&4))]` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_PF_COV_PH_U_LEAVES) THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_PF_COV_PH_OPEN_U) THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_pf_cov_U h) (\w:real^(3,1)finite_sum. lift(phi(drop(sndcart w))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_cov_U h`; `(:real^1)`; `\w:real^(3,1)finite_sum. lift(drop(sndcart w))`;
                   `phi:real->real`] SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. lift(phi(ns_qs h x)):real^1) =
                (\w:real^(3,1)finite_sum. lift(phi(drop(sndcart w)))) o ns_pf_cov_gam h`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pf_cov_gam; SNDCART_PASTECART; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. ALL (\i. 1 <= i /\ i <= 3) l
        ==> ?C. !x. x IN ns_pf_cov_xsh c
                    ==> norm(iterated_partial l ((\w:real^(3,1)finite_sum. lift(phi(drop(sndcart w)))) o
                                                 ns_pf_cov_gam h) x) <= C`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `ns_pf_cov_U h`; `\w:real^(3,1)finite_sum. lift(phi(drop(sndcart w)))`;
                   `K:real^(3,1)finite_sum->bool`; `l:num list`] NS_PF_COV_PH_QCLASS_BOUND_V) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (LABEL_TAC "cb")) THEN EXISTS_TAC `C:real` THEN
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    USE_THEN "inK" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^3) IN ns_pf_cov_xsh c`))) THEN
    STRIP_TAC THEN USE_THEN "cb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(l:num list) (C:real) (b:num).
       !x. x IN ns_pf_cov_xsh c
           ==> norm(iterated_partial l ((\w:real^(3,1)finite_sum. lift(phi(drop(sndcart w)))) o
                                        ns_pf_cov_gam h) x) <= C`;
    `{l:num list | ALL (\i. 1 <= i /\ i <= 3) l /\ LENGTH l <= m}`] NS_PF_CLASSES_FINITE_MERGE) THEN
  REWRITE_TAC[NS_PF_CLASSES_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_MESON_TAC[REAL_LE_TRANS];
      X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `ALL (\i. 1 <= i /\ i <= 3) l`)) THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[ns_jet_bound; DIMINDEX_3] THEN ASM_MESON_TAC[]);;

let NS_PF_COV_SM_JETS = prove
 (`!(sm:num->int#int#int->real^3->real) m.
     ns_slow_partition sm
     ==> ?C. &0 <= C /\
             !n a. 1 <= n ==> ns_jet_bound m (:real^3) (lift o sm n a) (C * ns_bS n pow (3 * m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS o REWRITE_RULE[ns_slow_partition]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\(l:num list) (C:real) (b:num).
       !n (a:int#int#int) (x:real^3).
         1 <= n ==> norm(iterated_partial l (lift o (sm:num->int#int#int->real^3->real) n a) x) <=
                    C * ns_bS n pow (3 * m)`;
    `{l:num list | ALL (\i. 1 <= i /\ i <= 3) l /\ LENGTH l <= m}`] NS_PF_CLASSES_FINITE_MERGE) THEN
  REWRITE_TAC[NS_PF_CLASSES_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `C * ns_bS n pow (3 * m)` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2];
      X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN EXISTS_TAC `abs C` THEN TRY(EXISTS_TAC `0`) THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `a:int#int#int`; `x:real^3`] THEN DISCH_TAC THEN
      SUBGOAL_THEN `&1 <= ns_bS n` ASSUME_TAC THENL
       [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `C * ns_bS n pow (3 * LENGTH(l:num list))` THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS `abs C * ns_bS n pow (3 * LENGTH(l:num list))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[ns_jet_bound; DIMINDEX_3; IN_UNIV] THEN
  ASM_MESON_TAC[]);;

print_string "NS_PF_COV_F21A_LOADED\n";;

let NS_PF_COV_GEO_CHI_SM = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns_geo_base c g
     ==> smooth_map_on (:real^1) (lift o ns69g_chi g o drop) /\ ns_slow_partition (ns69g_sm g) /\
         (!n a. smooth_map_on (:real^3) (lift o ns69g_sm g n a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_geo_base; ns_dyadic_profile] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_slow_partition (ns69g_sm g)` THEN SIMP_TAC[ns_slow_partition]);;

let NS_PF_COV_CHIQ_SMOOTH = prove
 (`!(c:ns69ctx) (phi:real->real).
     ns69_fixed c /\ smooth_map_on (:real^1) (lift o phi o drop)
     ==> smooth_map_on (ns_cdom (ns69_h c)) (\x. lift(phi(ns_qs (ns69_h c) x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_cdom (ns69_h c)`; `(:real^1)`; `\x:real^3. lift(ns_qs (ns69_h c) x)`;
                 `phi:real->real`] SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
  ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; LIFT_DROP; NS_PF_CLASSES_OPEN_CDOM] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN ASM_SIMP_TAC[NS_PF_CLASSES_QS_SMOOTH] THEN
  REWRITE_TAC[SUBSET; ns_cdom; IN_ELIM_THM] THEN MESON_TAC[]);;

let NS_PF_COV_LCUT_XSMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns69_fixed c /\ ns_geo_base c g
     ==> smooth_map_on (ns_cdom (ns69_h c)) (\x. lift(ns_lcut c g lab x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COV_GEO_CHI_SM) THEN
  REWRITE_TAC[ns_lcut] THEN MATCH_MP_TAC NS_PF_COV_SM_MUL THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_CDOM THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_COV_CHIQ_SMOOTH THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    SUBGOAL_THEN `(\x:real^3. lift(ns69g_sm g (ns_lband lab) (ns_lbox lab) x)) =
                  lift o ns69g_sm g (ns_lband lab) (ns_lbox lab)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ASM_REWRITE_TAC[]]]);;

let NS_PF_COV_LCUT_XJETS = prove
 (`!(c:ns69ctx) (g:ns69geo) m.
     ns69_fixed c /\ ns_geo_base c g
     ==> ?C. &0 <= C /\
             !lab. 1 <= ns_lband lab
                   ==> ns_jet_bound m (ns_pf_cov_xsh c) (\x. lift(ns_lcut c g lab x))
                                    (C * ns_bS (ns_lband lab) pow (3 * m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COV_GEO_CHI_SM) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_chi g`; `m:num`] NS_PF_COV_XSH_PHIJETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`ns69g_sm g`; `m:num`] NS_PF_COV_SM_JETS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "smj"))) THEN
  EXISTS_TAC `&2 pow m * B * C` THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `open(ns_pf_cov_xsh c) /\ ns_pf_cov_xsh c SUBSET ns_cdom (ns69_h c)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_COV_XSH_OPEN] THEN REWRITE_TAC[SUBSET; ns_pf_cov_xsh; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(ns_lcut c g lab x)) =
    (\x. drop((\x. lift(ns69g_chi g (ns_qs (ns69_h c) x))) x) %
         (lift o ns69g_sm g (ns_lband lab) (ns_lbox lab)) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_lcut; o_THM; LIFT_DROP; GSYM LIFT_CMUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `ns_pf_cov_xsh c`; `\x. lift(ns69g_chi g (ns_qs (ns69_h c) x))`;
                 `lift o ns69g_sm g (ns_lband lab) (ns_lbox lab)`; `B:real`;
                 `C * ns_bS (ns_lband lab) pow (3 * m)`] NS_JET_BOUND_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_cdom (ns69_h c)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_COV_CHIQ_SMOOTH THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      USE_THEN "smj" (MP_TAC o SPEC `ns_lbox (lab:num#(int#int#int)#bool)` o
                      C MATCH_MP (ASSUME `1 <= ns_lband (lab:num#(int#int#int)#bool)`)) THEN
      REWRITE_TAC[ns_jet_bound; IN_UNIV] THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `&2 pow m * B * C * ns_bS (ns_lband lab) pow (3 * m)` THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

(* The class bound on lifted shell families.                                *)
let NS_PF_COV_LCUT_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) E.
     ns69_fixed c /\ ns_geo_base c g /\
     (!lab x. x IN s lab ==> x IN ns_cshell c /\ 1 <= ns_lband lab) /\ (!lab. &0 < E lab)
     ==> ns_wbound s E (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. &1) (&0)
           (\lab p. lift(ns_lcut c g lab (fstcart p)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "hs") ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  REWRITE_TAC[ns_wbound; NS_PF_CLASSES_DIM5] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `LENGTH(l:num list)`] NS_PF_COV_LCUT_XJETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xj"))) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `3 * LENGTH(l:num list)`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  USE_THEN "hs" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(p:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_pf_cov_xsh c` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THEN
    REWRITE_TAC[ns_cshell; ns_shell; ns_pf_cov_xsh; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. lift(ns_lcut c g (lab:num#(int#int#int)#bool) x)`; `ns_pf_cov_xsh c`]
    NS_PF_COV_FST_JETS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_COV_XSH_OPEN] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `ns_cdom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_COV_LCUT_XSMOOTH] THEN
    REWRITE_TAC[SUBSET; ns_pf_cov_xsh; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `p:real^(3,2)finite_sum`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&0 <= C * ns_bS (ns_lband lab) pow (3 * LENGTH(l:num list))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
    REWRITE_TAC[ns_bS; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `C * ns_bS (ns_lband lab) pow (3 * LENGTH(l:num list)) <=
                C * (E:num#(int#int#int)#bool->real) lab rpow &0 *
                (ns_bS (ns_lband lab) * ns_shelld c p) pow (3 * LENGTH l) * &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[RPOW_0; REAL_MUL_LID; REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    REWRITE_TAC[ns_bS; REAL_LE_POW_2] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC; REWRITE_TAC[NORM_0] THEN ASM_REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `C * ns_bS (ns_lband lab) pow (3 * LENGTH(l:num list))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]] THEN
  USE_THEN "xj" (fun th -> MP_TAC(MATCH_MP th (ASSUME `1 <= ns_lband (lab:num#(int#int#int)#bool)`))) THEN
  REWRITE_TAC[ns_jet_bound; DIMINDEX_3] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  UNDISCH_TAC `ALL (\i. i <= 3) l` THEN UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= 5) l` THEN
  REWRITE_TAC[IMP_IMP; AND_ALL] THEN MATCH_MP_TAC MONO_ALL THEN ARITH_TAC);;

print_string "NS_PF_COV_F21_LOADED\n";;

(* ========================================================================= *)
(* Fragment f22: scales and the envelope near the pulse centre.  The band   *)
(* constant c_i lies in (1/(Tg S), 1/S]; the net rate (7.12) is bounded by  *)
(* 4 lambda_0 on [0, L_s] and continuous, so the envelope is at least       *)
(* exp(-lambda_0) within 1/4 of the centre L_s / 2.                          *)
(* ========================================================================= *)

let NS_PF_COV_BQ_CANCEL = prove
 (`!h n. ns_bQ n rpow (--(&1 + h)) * ns_bQ n rpow (&1 + h) = &1`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD] THEN REWRITE_TAC[REAL_ARITH `--x + x = &0`; RPOW_0]);;

(* Copy of NS_PF_PHASE_CBAND (ns_pf_phase_l71.ml), renamed.                 *)
let NS_PF_COV_CBAND = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 4 <= n
     ==> &0 < ns_cband h n /\ ns_cband h n <= inv(ns_bS n) /\
         inv(ns_Tg * ns_bS n) < ns_cband h n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_LABELS_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_COV_BQ_CANCEL) THEN
  MP_TAC NS_PF_LABELS_TG THEN
  SUBGOAL_THEN `&0 < ns_bS n` MP_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    UNDISCH_TAC `&0 <= h /\ h <= &1 /\ 4 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bQ n rpow (&1 + h)` MP_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Tg pow (ns_ilev h n)` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_LABELS_TG THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_cband; real_pow] THEN
  SPEC_TAC(`ns_bQ n rpow (&1 + h)`, `a:real`) THEN
  SPEC_TAC(`ns_bQ n rpow (--(&1 + h))`, `b:real`) THEN
  SPEC_TAC(`ns_bS n`, `S:real`) THEN SPEC_TAC(`ns_Tg pow (ns_ilev h n)`, `t:real`) THEN
  SPEC_TAC(`ns_Tg`, `Tg:real`) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(b / S) * a = inv S` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(S = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `b * a = &1` THEN UNDISCH_TAC `~(S = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `inv S < Tg * (t * a)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_INV_MUL] THEN
    SUBGOAL_THEN `&0 < Tg` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `inv Tg * inv S < inv Tg * (Tg * (t * a))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_LID]]);;

(* The level gap i(l) - i_c(l) is at most 2.                                 *)
let NS_PF_COV_DL_LE2 = prove
 (`!(c:ns69ctx) lab. &0 <= ns69_h c /\ ns69_h c <= &1 /\ 6 <= ns_lband lab
                     ==> ns_pf_cov_dl c lab <= 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cov_dl; ns_clev] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab - 2`; `ns_lband lab`] NS_PF_LABELS_ILEV_LIP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The net rate and the envelope.                                            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_LSLOPE_ABS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < us /\ &0 < ns_Ls c g lab /\ &0 <= v /\ v <= ns_Ls c g lab
     ==> abs(ns_lslope c g us lab v) <= &3 * us / &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_lslope; REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs(ns_lsign lab) = &1` SUBST1_TAC THENL
   [REWRITE_TAC[ns_lsign] THEN COND_CASES_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= v / ns_Ls c g lab /\ v / ns_Ls c g lab <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `us * v / ns_Ls c g lab = us * (v / ns_Ls c g lab)` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= us * (v / ns_Ls c g lab) /\ us * (v / ns_Ls c g lab) <= us` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

(* Copy of NS_PF_CORE_LRATE_EQ (ns_pf_cycle_core.ml), renamed.               *)
let NS_PF_COV_LRATE_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < ns69_h c /\ &0 < ns_llam0 c g lab
     ==> ns_lrate c g us lab v =
         ns_llam0 c g lab *
         (inv(sqrt(&1 + ns_lslope c g us lab v pow 2)) -
          (&1 + ns_lslope c g us lab v pow 2) /
          ((&1 + us pow 2) * sqrt(&1 + us pow 2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_lrate; ns_lBs] THEN
  ABBREV_TAC `ep = ns_beps (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `kk = ns_kfreq (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `L = ns_llam0 c g lab` THEN
  SUBGOAL_THEN `&0 < ep` ASSUME_TAC THENL
   [EXPAND_TAC "ep" THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < kk` ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN REWRITE_TAC[ns_kfreq] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `--(ep rpow --(&1 / &2))` FLOOR) THEN
    SUBGOAL_THEN `&0 < ep rpow --(&1 / &2)` MP_TAC THENL
     [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + us pow 2) rpow (&3 / &2) = (&1 + us pow 2) * sqrt(&1 + us pow 2)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&3 / &2 = &1 + &1 / &2`] THEN
    ASM_SIMP_TAC[RPOW_ADD; RPOW_SQRT; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[REAL_ARITH `&1 = &(1:num)`; RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&1 + us pow 2) * sqrt(&1 + us pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN
    SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(L / (ep * kk pow 2 * (&1 + us pow 2) * sqrt(&1 + us pow 2))) pow 2 =
                L / (ep * kk pow 2 * (&1 + us pow 2) * sqrt(&1 + us pow 2))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE] THEN
    UNDISCH_TAC `&0 < (&1 + us pow 2) * sqrt(&1 + us pow 2)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&1 + ns_lslope c g us lab v pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC(SPEC `ns_lslope c g us lab v` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&1 + us pow 2) /\ &0 < &1 + us pow 2` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_POS_LT];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN
  MAP_EVERY UNDISCH_TAC [`&0 < ep`; `&0 < kk`; `&0 < sqrt(&1 + ns_lslope c g us lab v pow 2)`;
                         `&0 < sqrt(&1 + us pow 2)`; `&0 < &1 + us pow 2`] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_COV_LRATE_BOUND = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < ns69_h c /\ &0 < ns_llam0 c g lab /\ &0 < us /\ &0 < ns_Ls c g lab /\
     &0 <= v /\ v <= ns_Ls c g lab
     ==> abs(ns_lrate c g us lab v) <= &4 * ns_llam0 c g lab`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_COV_LRATE_EQ] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `v:real`]
    NS_PF_COV_LSLOPE_ABS) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `s = ns_lslope c g us lab v` THEN DISCH_TAC THEN
  ABBREV_TAC `L = ns_llam0 c g lab` THEN
  SUBGOAL_THEN `&1 <= &1 + s pow 2 /\ &1 <= &1 + us pow 2` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= sqrt(&1 + s pow 2) /\ &1 <= sqrt(&1 + us pow 2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`&1`; `&1 + s pow 2`] SQRT_MONO_LE);
      MP_TAC(SPECL [`&1`; `&1 + us pow 2`] SQRT_MONO_LE)] THEN
    REWRITE_TAC[SQRT_1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv(sqrt(&1 + s pow 2)) /\ inv(sqrt(&1 + s pow 2)) <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `s pow 2 <= (&9 / &4) * us pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs s pow 2 <= (&3 * us / &2) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      REWRITE_TAC[REAL_POW2_ABS] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 + s pow 2) / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) /\
                (&1 + s pow 2) / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) <= &3`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < (&1 + us pow 2) * sqrt(&1 + us pow 2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `&3 * (&1 + us pow 2)` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs L = L` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_COV_LRATE_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab s. ns_lrate c g us lab real_continuous_on s`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_lslope c g us lab real_continuous_on (s:real->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_lslope c g us lab =
                  (\v. ns_lsign lab * (us / &2 + (us / ns_Ls c g lab) * v))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_lslope; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\v. &1 + ns_lslope c g us lab v pow 2) real_continuous_on (s:real->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_lrate c g us lab =
                (\v. ns_llam0 c g lab * inv(sqrt(&1 + ns_lslope c g us lab v pow 2)) -
                     (ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
                      ns_lBs c g us lab pow 2) * (&1 + ns_lslope c g us lab v pow 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_lrate; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_INV THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\v. sqrt(&1 + ns_lslope c g us lab v pow 2)) =
                  sqrt o (\v. &1 + ns_lslope c g us lab v pow 2)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_SQRT];
    X_GEN_TAC `v:real` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC(SPEC `ns_lslope c g us lab v` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC]);;

let NS_PF_COV_INTEGRAL_ABS = prove
 (`!f a b B. a <= b /\ &0 <= B /\ f real_continuous_on real_interval[a,b] /\
             (!x. x IN real_interval[a,b] ==> abs(f x) <= B)
             ==> abs(real_integral (real_interval[a,b]) f) <= B * (b - a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN EXISTS_TAC `f:real->real` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN
  MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]);;

(* The envelope near the pulse centre.                                       *)
let NS_PF_COV_LENV_LOWER = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < ns69_h c /\ &0 < ns_llam0 c g lab /\ &0 < us /\ &0 < ns_Ls c g lab /\
     &0 <= v /\ v <= ns_Ls c g lab /\ abs(v - ns_Ls c g lab / &2) <= &1 / &4
     ==> exp(--(ns_llam0 c g lab)) <= ns_lenv c g us lab v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_lenv] THEN
  ABBREV_TAC `L = ns_Ls c g lab` THEN ABBREV_TAC `lam = ns_llam0 c g lab` THEN
  SUBGOAL_THEN `!a b. &0 <= a /\ a <= b /\ b <= L /\ b - a <= &1 / &4
                      ==> abs(real_integral (real_interval[a,b]) (ns_lrate c g us lab)) <= lam`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `(&4 * lam) * (b - a)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_INTEGRAL_ABS THEN ASM_REWRITE_TAC[NS_PF_COV_LRATE_CONT] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      EXPAND_TAC "lam" THEN MATCH_MP_TAC NS_PF_COV_LRATE_BOUND THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `(&4 * lam) * (b - a) <= (&4 * lam) * (&1 / &4)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`L / &2`; `v:real`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:real`; `L / &2`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_COV_F22_LOADED\n";;

(* ========================================================================= *)
(* Fragment f23: the free primary amplitudes.  For a label gamma = (n,a,s)  *)
(* and a component i = 1, 2, 3:                                              *)
(*   W_i = kc_i eta_gamma(x) win_gamma(H) va_i(p),                           *)
(*   kc_i = [s = T] sqrt(eps_n) (1 if i = 1, 1/(2 M_gamma) if i = 2, 3),     *)
(* M_gamma the torus mean square of the window; the primary data are        *)
(* w0 = W at the harmonics +-1 (real amplitudes).  Scales of a label and   *)
(* the lower bound M_gamma >= c / S^2.                                     *)
(* ========================================================================= *)

let ns_pf_cov_M = new_definition
 `ns_pf_cov_M (c:ns69ctx) (g:ns69geo) lab =
    drop(integral (interval[vec 0,vec 1]) (\H. lift(ns_pf_cov_win c g lab H pow 2)))`;;

let ns_pf_cov_kc = new_definition
 `ns_pf_cov_kc (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) i =
    (if SND(SND lab) then &1 else &0) * sqrt(ns_beps (ns69_h c) (ns_lband lab)) *
    (if i = 1 then &1 else inv(&2 * ns_pf_cov_M c g lab))`;;

let ns_pf_cov_W = new_definition
 `ns_pf_cov_W (c:ns69ctx) (g:ns69geo) lab i (p:real^(3,2)finite_sum) =
    ns_pf_cov_kc c g lab i * ns_lcut c g lab (fstcart p) * ns_pf_cov_win c g lab (sndcart p) *
    ns_pf_cov_va c i p`;;

let ns_pf_cov_w0f = new_definition
 `ns_pf_cov_w0f (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) (m:int) i
                (p:real^(3,2)finite_sum) =
    if m = &1 \/ m = --(&1) then Cx(ns_pf_cov_W c g lab i p) else Cx(&0)`;;

let NS_PF_COV_LAB_SCALES = prove
 (`!(c:ns69ctx) lab. ns69_fixed c /\ 8 <= ns_lband lab
     ==> &0 < ns_pf_cov_ew c lab /\ ns_pf_cov_ew c lab <= &1 / &2 /\
         ns_pf_cov_ew c lab <= inv(&8 * ns_bS (ns_lband lab)) /\
         inv(ns_pf_cov_ew c lab) <= &8 * (ns_Tg * ns_bS (ns_lband lab)) /\
         ns_pf_cov_dl c lab <= 2 /\ &1 <= ns_bS (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_COV_CBAND) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`] NS_PF_COV_DL_LE2) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&64 <= ns_bS (ns_lband lab)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN
    SUBGOAL_THEN `&8 pow 2 <= &(ns_lband lab) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE; REAL_POS];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC NS_PF_LABELS_TG THEN
  REWRITE_TAC[ns_pf_cov_ew] THEN
  ABBREV_TAC `cb = ns_cband (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `S = ns_bS (ns_lband lab)` THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `inv S <= &1 / &64` MP_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[REAL_INV_MUL] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `inv(cb / &8) = &8 * inv cb` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_Tg * S = inv(inv(ns_Tg * S))` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INV_INV]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_LT_INV_EQ] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

(* The torus mean square of the window: M >= b0^4 / (4096 (Tg S)^2).         *)
let NS_PF_COV_M_LOWER = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. ns69_fixed c /\ 8 <= ns_lband lab
     ==> &0 < ns_pf_cov_M c g lab /\
         inv(&2 * ns_pf_cov_M c g lab) <=
         (&2048 * ns_Tg pow 2 / cutoff_flat(&15 / &64) pow 4) * ns_bS (ns_lband lab) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`] NS_PF_COV_LAB_SCALES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_COV_WIN_INT_LOWER) THEN
  ASM_REWRITE_TAC[GSYM ns_pf_cov_M] THEN
  MP_TAC NS_PF_COV_BUMP_B0 THEN MP_TAC NS_PF_LABELS_TG THEN
  ABBREV_TAC `b0 = cutoff_flat(&15 / &64)` THEN
  ABBREV_TAC `e = ns_pf_cov_ew c lab` THEN ABBREV_TAC `S = ns_bS (ns_lband lab)` THEN
  ABBREV_TAC `M = ns_pf_cov_M c g lab` THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `A = ns_Tg * S` THEN
  SUBGOAL_THEN `&0 < A` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv(&8 * A) <= e` ASSUME_TAC THENL
   [SUBGOAL_THEN `e = inv(inv e)` SUBST1_TAC THENL [REWRITE_TAC[REAL_INV_INV]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `b0 pow 4 * (inv(&8 * A) / &8) pow 2 <= M` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `b0 pow 4 * (e / &8) pow 2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `b0 pow 4 * (inv(&8 * A) / &8) pow 2 = b0 pow 4 / (&4096 * A pow 2)` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < A` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < b0 pow 4 / (&4096 * A pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `inv(&2 * b0 pow 4 / (&4096 * A pow 2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    EXPAND_TAC "A" THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    SUBGOAL_THEN `&0 < b0 pow 4` MP_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ns_Tg * S` MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD]);;

print_string "NS_PF_COV_F23A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Classes of the factors on lifted shell families of labels (bands >= 8).   *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_LINEAR_JETS = prove
 (`!(L:real^M->real^N) l x B.
     linear L /\ (!i. 1 <= i /\ i <= dimindex(:M) ==> norm(L(basis i)) <= B) /\ &0 <= B /\
     ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = [])
     ==> norm(iterated_partial l L x) <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN MP_TAC (SPEC `l:num list` NS_JET_LIST_CASES_SNOC) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l':num list`; `i:num`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_APPEND; ALL]) THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_LINEAR] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[NORM_0]);;

let NS_PF_COV_WINP_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) E.
     ns69_fixed c /\
     (!lab x. x IN s lab ==> x IN ns_cshell c /\ 8 <= ns_lband lab) /\ (!lab. &0 < E lab)
     ==> ns_wbound s E (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c) (\lab p. &1) (&0)
           (\lab p. lift(ns_pf_cov_win c g lab (sndcart p)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hs") ASSUME_TAC)) THEN
  REWRITE_TAC[ns_wbound; NS_PF_CLASSES_DIM5] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  ABBREV_TAC `m = LENGTH(l:num list)` THEN
  MP_TAC(INST_TYPE [`:(3,2)finite_sum`,`:M`; `:2`,`:K`; `:1`,`:N`]
    (SPEC `m:num` NS_PF_COV_JET_COMPOSE_AT)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comp"))) THEN
  MP_TAC(SPEC `m:num` NS_PF_COV_WIN_JETS) THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wj"))) THEN
  MAP_EVERY EXISTS_TAC [`C1 * C2 * (&9 * ns_Tg) pow (2 * m) * (&1 + &1) pow m`; `2 * m`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  USE_THEN "hs" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(p:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`] NS_PF_COV_LAB_SCALES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `e = ns_pf_cov_ew c lab` THEN ABBREV_TAC `S = ns_bS (ns_lband lab)` THEN
  MP_TAC NS_PF_LABELS_TG THEN STRIP_TAC THEN
  USE_THEN "comp" (MP_TAC o SPECL
    [`(:real^(3,2)finite_sum)`; `(:real^2)`; `sndcart:real^(3,2)finite_sum->real^2`;
     `\H:real^2. lift(ns_pf_cov_win c g lab H)`;
     `\p:real^(3,2)finite_sum. C2 * (&1 + inv e) pow (2 * m)`; `&1`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
      MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
      REWRITE_TAC[OPEN_UNIV; LINEAR_SNDCART];
      MATCH_MP_TAC NS_PF_COV_WIN_SMOOTH THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN EXPAND_TAC "e" THEN USE_THEN "wj" MATCH_MP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_LINEAR_JETS THEN
      ASM_REWRITE_TAC[LINEAR_SNDCART; REAL_POS] THEN REPEAT STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS `norm(basis i:real^(3,2)finite_sum)` THEN
      REWRITE_TAC[NORM_SNDCART] THEN ASM_SIMP_TAC[NORM_BASIS; REAL_LE_REFL];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[IN_UNIV; NS_PF_CLASSES_DIM5; o_DEF; LE_REFL] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(&1 + inv e) pow (2 * m) <= (&9 * ns_Tg) pow (2 * m) * S pow (2 * m)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&1 <= ns_Tg * S` MP_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `S pow (2 * m) <= (S * ns_shelld c p) pow (2 * m)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_0; REAL_MUL_LID; REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `C1 * (C2 * (&1 + inv e) pow (2 * m)) * (&1 + &1) pow m` THEN
  CONJ_TAC THENL [FIRST_X_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C1 * C2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 + &1) pow m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&9 * ns_Tg) pow (2 * m)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(C1 * C2) * (&1 + inv e) pow (2 * m) * (&1 + &1) pow m <=
    (C1 * C2) * ((&9 * ns_Tg) pow (2 * m) * (S * ns_shelld c p) pow (2 * m)) * (&1 + &1) pow m`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `(&9 * ns_Tg) pow (2 * m) * S pow (2 * m)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    REAL_ARITH_TAC]);;

print_string "NS_PF_COV_F23B_LOADED\n";;

let NS_PF_COV_KC_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) i.
     ns69_fixed c /\ (!lab x. x IN s lab ==> x IN ns_cshell c /\ 8 <= ns_lband lab)
     ==> ns_wbound s (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
           (\lab. ns_shelld c) (\lab p. &1) (&1 / &2) (\lab p. lift(ns_pf_cov_kc c g lab i))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hs")) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  ABBREV_TAC `CM = &2048 * ns_Tg pow 2 / cutoff_flat(&15 / &64) pow 4` THEN
  SUBGOAL_THEN `&0 <= CM` ASSUME_TAC THENL
   [EXPAND_TAC "CM" THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN SIMP_TAC[REAL_POW_LE; CUTOFF_FLAT_POS_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`&1 + CM`; `2`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  USE_THEN "hs" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(p:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`] NS_PF_COV_LAB_SCALES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_COV_M_LOWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `ep = ns_beps (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `S = ns_bS (ns_lband lab)` THEN
  REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN
  SUBGOAL_THEN `&0 <= (&1 + CM) * ep rpow (&1 / &2) * (S * ns_shelld c p) pow 2 * &1` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[NORM_0; NORM_LIFT] THEN
  ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `abs(ns_pf_cov_kc c g lab i) <= sqrt ep * (&1 + CM * S pow 2)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_cov_kc] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs(sqrt ep) = sqrt ep` SUBST1_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x = x`) THEN MATCH_MP_TAC SQRT_POS_LE THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(if SND(SND(lab:num#(int#int#int)#bool)) then &1 else &0) <= &1` ASSUME_TAC THENL
     [COND_CASES_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs(if i = 1 then &1 else inv(&2 * ns_pf_cov_M c g lab)) <= &1 + CM * S pow 2`
    ASSUME_TAC THENL
     [COND_CASES_TAC THENL
       [MP_TAC(SPEC `S:real` REAL_LE_POW_2) THEN
        SUBGOAL_THEN `&0 <= CM * S pow 2` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; REAL_ARITH_TAC];
        SUBGOAL_THEN `&0 < inv(&2 * ns_pf_cov_M c g lab)` MP_TAC THENL
         [REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        UNDISCH_TAC `inv(&2 * ns_pf_cov_M c g lab) <= CM * S pow 2` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= sqrt ep` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `abs(if SND(SND(lab:num#(int#int#int)#bool)) then &1 else &0) * sqrt ep *
      abs(if i = 1 then &1 else inv(&2 * ns_pf_cov_M c g lab)) <=
      &1 * sqrt ep * (&1 + CM * S pow 2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sqrt ep * (&1 + CM * S pow 2)` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_MUL_RID] THEN
  SUBGOAL_THEN `&1 <= S pow 2 /\ S pow 2 <= (S * ns_shelld c p) pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt ep` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 + CM * S pow 2 <= (&1 + CM) * (S * ns_shelld c p) pow 2` MP_TAC THENL
   [SUBGOAL_THEN `CM * S pow 2 <= CM * (S * ns_shelld c p) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `sqrt ep * (&1 + CM * S pow 2) <= sqrt ep * ((&1 + CM) * (S * ns_shelld c p) pow 2)`
  MP_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

print_string "NS_PF_COV_F23C_LOADED\n";;

let NS_PF_COV_LCUT_PSMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns69_fixed c /\ ns_geo_base c g
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\p:real^(3,2)finite_sum. lift(ns_lcut c g lab (fstcart p)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p:real^(3,2)finite_sum. lift(ns_lcut c g lab (fstcart p))) = (\x. lift(ns_lcut c g lab x)) o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_cdom (ns69_h c)` THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; NS_PF_CLASSES_OPEN_CDOM; NS_PF_COV_LCUT_XSMOOTH] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_ldom; IN_ELIM_THM];
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; LINEAR_FSTCART]]);;

let NS_PF_COV_WINP_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 < ns_pf_cov_ew c lab /\ ns_pf_cov_ew c lab <= &1 / &2
     ==> smooth_map_on (:real^(3,2)finite_sum) (\p. lift(ns_pf_cov_win c g lab (sndcart p)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(ns_pf_cov_win c g lab (sndcart p))) =
                (\H. lift(ns_pf_cov_win c g lab H)) o sndcart` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^2)` THEN
  ASM_SIMP_TAC[OPEN_UNIV; SUBSET_UNIV; NS_PF_COV_WIN_SMOOTH] THEN
  REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN REWRITE_TAC[OPEN_UNIV; LINEAR_SNDCART]);;

(* Antecedents of NS_PF_CLASSES_WB_DROPMUL in NS_PF_COV_W_WB.               *)
let NS_PF_COV_DM_ANTS_TAC =
  ASM_REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THEN
  FIRST
   [MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) j`))) THEN
    REAL_ARITH_TAC;
    GEN_TAC THEN USE_THEN "sm" (STRIP_ASSUME_TAC o SPEC `j:num#(int#int#int)#bool`) THEN
    USE_THEN "sm2" (STRIP_ASSUME_TAC o SPEC `j:num#(int#int#int)#bool`) THEN
    ASM_REWRITE_TAC[]];;

(* The amplitude W_i on lifted shell families: weight sqrt(zeta), exponent 1/2. *)
let NS_PF_COV_W_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) i.
     ns69_fixed c /\ ns_geo_base c g /\
     (!lab x. x IN s lab ==> x IN ns_cshell c /\ 8 <= ns_lband lab)
     ==> ns_wbound s (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
           (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p)) (&1 / &2)
           (\lab p. lift(ns_pf_cov_W c g lab i p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hs"))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_cshell c) /\ ns_cshell c SUBSET ns_ldom (ns69_h c)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL; NS_PF_CLASSES_CSHELL_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab SUBSET ns_cshell c`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "hs" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab x. x IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
            ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c x /\ &0 <= sqrt(ns_shellw c x) /\
                &1 <= ns_bS (ns_lband lab)`
  (LABEL_TAC "pt") THENL
   [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "hs" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`] NS_PF_COV_LAB_SCALES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `x:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab. &0 < ns_beps (ns69_h c) (ns_lband lab)` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab x. x IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
            ==> x IN ns_cshell c /\ &1 <= ns_bS (ns_lband lab)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [ASM SET_TAC[];
      USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab x. x IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
            ==> x IN ns_cshell c /\ 1 <= ns_lband lab`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [ASM SET_TAC[];
      USE_THEN "hs" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      ARITH_TAC];
    ALL_TAC] THEN
  (* the four factors *)
  MP_TAC(ISPECL [`c:ns69ctx`; `s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`; `i:num`]
    NS_PF_COV_VA_WB) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`] NS_PF_COV_WINP_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`] NS_PF_COV_LCUT_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `i:num`] NS_PF_COV_KC_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* smoothness of the factors on U lab = (if s lab = {} then {} else cshell) *)
  ABBREV_TAC `U = \lab. if (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab = {}
                        then {} else ns_cshell c` THEN
  SUBGOAL_THEN
   `!lab. open((U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab) /\
          (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab SUBSET U lab /\
          smooth_map_on (U lab) (\p. lift(ns_pf_cov_va c i p)) /\
          smooth_map_on (U lab) (\p. lift(ns_lcut c g lab (fstcart p))) /\
          smooth_map_on (U lab) (\p. lift(ns_pf_cov_kc c g lab i)) /\
          smooth_map_on (U lab) (\p. lift(ns_pf_cov_win c g lab (sndcart p)))`
  (LABEL_TAC "sm") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN EXPAND_TAC "U" THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[OPEN_EMPTY; SUBSET_REFL; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
      ASM_SIMP_TAC[NS_PF_COV_VA_SMOOTH];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
      ASM_SIMP_TAC[NS_PF_COV_LCUT_PSMOOTH];
      REWRITE_TAC[SMOOTH_MAP_ON_CONST];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
      DISCH_THEN(X_CHOOSE_TAC `x:real^(3,2)finite_sum`) THEN
      USE_THEN "hs" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`] NS_PF_COV_LAB_SCALES) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(3,2)finite_sum)` THEN
      ASM_SIMP_TAC[NS_PF_COV_WINP_SMOOTH; SUBSET_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. smooth_map_on ((U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab)
            (\p. drop(lift(ns_pf_cov_win c g lab (sndcart p))) % lift(ns_pf_cov_va c i p)) /\
          smooth_map_on (U lab)
            (\p. drop(lift(ns_lcut c g lab (fstcart p))) %
                 (drop(lift(ns_pf_cov_win c g lab (sndcart p))) % lift(ns_pf_cov_va c i p)))`
  (LABEL_TAC "sm2") THENL
   [GEN_TAC THEN USE_THEN "sm" (STRIP_ASSUME_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab x. x IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
            ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c x /\ &0 <= &1 /\ &0 <= sqrt(ns_shellw c x) /\
                &0 <= &1 * sqrt(ns_shellw c x) /\ &0 <= &1 * &1 * sqrt(ns_shellw c x)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "pt" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* win x va *)
  MP_TAC(ISPECL [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`; `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`;
                 `\lab:num#(int#int#int)#bool p. sqrt(ns_shellw c p)`; `&0`; `&0`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. lift(ns_pf_cov_win c g lab (sndcart p))`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. lift(ns_pf_cov_va c i p)`] NS_PF_CLASSES_WB_DROPMUL) THEN
  ANTS_TAC THENL
   [NS_PF_COV_DM_ANTS_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LID] THEN DISCH_TAC THEN
  (* lcut x (win x va) *)
  MP_TAC(ISPECL [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`; `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`;
                 `\lab:num#(int#int#int)#bool p. &1 * sqrt(ns_shellw c p)`; `&0`; `&0`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. lift(ns_lcut c g lab (fstcart p))`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. drop(lift(ns_pf_cov_win c g lab (sndcart p))) % lift(ns_pf_cov_va c i p)`]
    NS_PF_CLASSES_WB_DROPMUL) THEN
  ANTS_TAC THENL
   [NS_PF_COV_DM_ANTS_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LID] THEN DISCH_TAC THEN
  (* kc x (lcut x (win x va)) *)
  MP_TAC(ISPECL [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`; `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`;
                 `\lab:num#(int#int#int)#bool p. &1 * &1 * sqrt(ns_shellw c p)`; `&1 / &2`; `&0`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. lift(ns_pf_cov_kc c g lab i)`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. drop(lift(ns_lcut c g lab (fstcart p))) %
                          (drop(lift(ns_pf_cov_win c g lab (sndcart p))) % lift(ns_pf_cov_va c i p))`]
    NS_PF_CLASSES_WB_DROPMUL) THEN
  ANTS_TAC THENL
   [NS_PF_COV_DM_ANTS_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_MUL_LID; LIFT_DROP] THEN
  SUBGOAL_THEN
   `(\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. ns_pf_cov_kc c g lab i %
             ns_lcut c g lab (fstcart p) %
             ns_pf_cov_win c g lab (sndcart p) % lift(ns_pf_cov_va c i p)) =
    (\lab p:real^(3,2)finite_sum. lift(ns_pf_cov_W c g lab i p))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_cov_W; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC;
    REWRITE_TAC[]]);;

print_string "NS_PF_COV_F23_LOADED\n";;

(* ========================================================================= *)
(* Fragment f24: supports of the free primary amplitudes.  Near xi0 the      *)
(* transverse cutoff chig does not vanish; a nonzero jet of W sits at a     *)
(* point of the closed window, whose rectangle coordinates are             *)
(* (xi0 + d1, d2) with |d1|, |d2| <= e, so v = L_s / 2 + d2 / c_i lies     *)
(* within 1/8 of the centre and the envelope is at least exp(-C) there;    *)
(* a point where W does not vanish lies in Omega_cut.                       *)
(* ========================================================================= *)

(* Raising the weight by a factor bounded below where the jets live.        *)
let NS_PF_COV_WB_SUPPORT_WEIGHT = prove
 (`!(s:A->real^M->bool) E S lg w P alpha (f:A->real^M->real^N) c0.
     &0 < c0 /\ ns_wbound s E S lg w alpha f /\
     (!j x. x IN s j ==> &0 <= w j x /\ &0 <= P j x /\ &0 <= S j * lg j x) /\ (!j. &0 < E j) /\
     (!j x l. x IN s j /\ ~(iterated_partial l (f j) x = vec 0) ==> c0 <= P j x)
     ==> ns_wbound s E S lg (\j x. w j x * P j x) alpha f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nn") (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup"))))) THEN
  REWRITE_TAC[ns_wbound] THEN DISCH_THEN(LABEL_TAC "wb") THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "wb" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `ALL (\i. 1 <= i /\ i <= dimindex(:M)) l`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "bd"))) THEN
  MAP_EVERY EXISTS_TAC [`abs C / c0`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  USE_THEN "bd" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^M) IN (s:A->real^M->bool) j`))) THEN
  DISCH_TAC THEN
  USE_THEN "nn" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^M) IN (s:A->real^M->bool) j`))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= E (j:A) rpow alpha * (S j * lg j (x:real^M)) pow b * w j x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs C / c0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `abs C / c0 * E (j:A) rpow alpha * (S j * lg j (x:real^M)) pow b * w j x * P j x =
                (abs C * E j rpow alpha * (S j * lg j x) pow b * w j x) * (P j x / c0)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < c0` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_CASES_TAC `iterated_partial l ((f:A->real^M->real^N) j) x = vec 0` THENL
   [ASM_REWRITE_TAC[NORM_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  USE_THEN "sup" (fun th -> ASSUME_TAC(MP (SPECL [`j:A`; `x:real^M`; `l:num list`] th)
    (CONJ (ASSUME `(x:real^M) IN (s:A->real^M->bool) j`)
          (ASSUME `~(iterated_partial l ((f:A->real^M->real^N) j) x = vec 0)`)))) THEN
  TRANS_TAC REAL_LE_TRANS `abs C * E (j:A) rpow alpha * (S j * lg j (x:real^M)) pow b * w j x` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `C * E (j:A) rpow alpha * (S j * lg j (x:real^M)) pow b * w j x` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID]]);;

(* The transverse cutoff does not vanish near xi0.                          *)
let NS_PF_COV_CHIG_NBHD = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns_geo_base c g
     ==> ?rho. &0 < rho /\ rho <= ns69g_r0 g / &4 /\
               (!s. abs(s - ns_pf_cov_xi0 g) < rho ==> ~(ns69g_chig g s = &0)) /\
               abs(ns_pf_cov_xi0 g) + rho <= ns69g_r0 g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_geo_base] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ns69g_chig g (ns_pf_cov_xi0 g) = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_cov_xi0] THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_pf_cov_xi0 g) < ns69g_r0 g` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(lift o ns69g_chig g o drop) continuous at (lift(ns_pf_cov_xi0 g))` MP_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_INTERIOR THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[INTERIOR_UNIV; IN_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at; o_THM; LIFT_DROP; DIST_LIFT] THEN
  DISCH_THEN(MP_TAC o SPEC `abs(ns69g_chig g (ns_pf_cov_xi0 g))`) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < abs x <=> ~(x = &0)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d (min (ns69g_r0 g / &4) (ns69g_r0 g - abs(ns_pf_cov_xi0 g)))` THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    X_GEN_TAC `t:real` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lift t`) THEN REWRITE_TAC[DIST_LIFT; LIFT_DROP] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* A nonzero jet of W lies over the closed window.                          *)
let NS_PF_COV_W_DERIV_WINDOW = prove
 (`!(c:ns69ctx) (g:ns69geo) lab i l (p:real^(3,2)finite_sum).
     &0 < ns_pf_cov_ew c lab /\ ns_pf_cov_ew c lab <= &1 / &2 /\
     ~(iterated_partial l (\q. lift(ns_pf_cov_W c g lab i q)) p = vec 0)
     ==> abs(ns_pf_cov_red((ns_Jpow (ns_pf_cov_dl c lab) (sndcart p) - ns_pf_cov_ystar g lab)$1))
           <= ns_pf_cov_ew c lab / &2 /\
         abs(ns_pf_cov_red((ns_Jpow (ns_pf_cov_dl c lab) (sndcart p) - ns_pf_cov_ystar g lab)$2))
           <= ns_pf_cov_ew c lab / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT; GSYM DE_MORGAN_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `sndcart(p:real^(3,2)finite_sum)`]
    NS_PF_COV_WIN_ZERO_NEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~(iterated_partial l (\q. lift(ns_pf_cov_W c g lab i q)) (p:real^(3,2)finite_sum) = vec 0)` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_COV_ITERATED_ZERO_NEAR THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum | sndcart q IN V}` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_SNDCART];
    ASM_REWRITE_TAC[IN_ELIM_THM];
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ns_pf_cov_W; REAL_MUL_LZERO; REAL_MUL_RZERO; LIFT_NUM]]);;

(* Rectangle coordinates over the closed window.                            *)
let NS_PF_COV_WINDOW_RPAIR = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) rho.
     ns_slot_system c g /\ &0 < rho /\ abs(ns_pf_cov_xi0 g) + rho <= ns69g_r0 g /\
     &0 < ns_pf_cov_ew c lab /\ ns_pf_cov_ew c lab < rho /\
     abs(ns_pf_cov_red((ns_Jpow (ns_pf_cov_dl c lab) H - ns_pf_cov_ystar g lab)$1)) <=
       ns_pf_cov_ew c lab / &2 /\
     abs(ns_pf_cov_red((ns_Jpow (ns_pf_cov_dl c lab) H - ns_pf_cov_ystar g lab)$2)) <=
       ns_pf_cov_ew c lab / &2
     ==> ?d1 d2. abs d1 <= ns_pf_cov_ew c lab /\ abs d2 <= ns_pf_cov_ew c lab /\
                 ns_rpair c g lab H = (ns_pf_cov_xi0 g + d1, d2) /\
                 H IN ns_rect c g (ns69g_r0 g) lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`]
    NS_PF_COV_WIN_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` (X_CHOOSE_THEN `d2:real` (X_CHOOSE_THEN `k:real^2`
    STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`d1:real`; `d2:real`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_RPAIR_EQ THEN EXISTS_TAC `k:real^2` THEN
    ASM_REWRITE_TAC[GSYM ns_pf_cov_dl] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`ns_pf_cov_xi0 g + d1`; `d2:real`; `k:real^2`] THEN
    ASM_REWRITE_TAC[GSYM ns_pf_cov_dl] THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_COV_F24A_LOADED\n";;

let NS_PF_COV_VCOORD_RPAIR = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) xi et.
     ns_rpair c g lab H = (xi, et) /\ &0 < ns69g_r0 g
     ==> ns_vcoord c g lab H - ns_Ls c g lab / &2 = et / ns_cband (ns69_h c) (ns_lband lab) /\
         ns_vcoord c g lab H / ns_Ls c g lab = &1 / &2 + et / (&2 * ns69g_r0 g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_vcoord; ns_Ls] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN
  UNDISCH_TAC `&0 < ns69g_r0 g` THEN CONV_TAC REAL_FIELD);;

(* The envelope is at least exp(-C) where a jet of W does not vanish.       *)
let NS_PF_COV_W_ENV = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab i l (p:real^(3,2)finite_sum) rho C.
     ns69_fixed c /\ ns_slot_system c g /\ 8 <= ns_lband lab /\
     &0 < rho /\ abs(ns_pf_cov_xi0 g) + rho <= ns69g_r0 g /\ ns_pf_cov_ew c lab < rho /\
     &0 < us /\ &0 < ns_llam0 c g lab /\ ns_llam0 c g lab <= C /\
     &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab /\
     ~(iterated_partial l (\q. lift(ns_pf_cov_W c g lab i q)) p = vec 0)
     ==> exp(--C) <= ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`] NS_PF_COV_LAB_SCALES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `i:num`; `l:num list`;
                `p:real^(3,2)finite_sum`] NS_PF_COV_W_DERIV_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `sndcart(p:real^(3,2)finite_sum)`;
                `rho:real`] NS_PF_COV_WINDOW_RPAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` (X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `sndcart(p:real^(3,2)finite_sum)`;
                `ns_pf_cov_xi0 g + d1`; `d2:real`] NS_PF_COV_VCOORD_RPAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `exp(--(ns_llam0 c g lab))` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_LENV_LOWER THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Ls] THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[NS_PF_CLASSES_CBAND_POS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(d2 / ns_cband (ns69_h c) (ns_lband lab)) <= &1 / &8` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
    UNDISCH_TAC `abs d2 <= ns_pf_cov_ew c lab` THEN REWRITE_TAC[ns_pf_cov_ew] THEN REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* Where W does not vanish, the point lies in Omega_cut.                     *)
let NS_PF_COV_W_OMCUT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab i (p:real^(3,2)finite_sum) rho.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ 8 <= ns_lband lab /\
     &0 < rho /\ rho <= ns69g_r0 g / &4 /\
     (!s. abs(s - ns_pf_cov_xi0 g) < rho ==> ~(ns69g_chig g s = &0)) /\
     abs(ns_pf_cov_xi0 g) + rho <= ns69g_r0 g /\ ns_pf_cov_ew c lab < rho /\
     ~(ns_pf_cov_W c g lab i p = &0)
     ==> p IN ns_Omcut c g lab`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "chig") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC))))))))) THEN
  REWRITE_TAC[ns_pf_cov_W; REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`] NS_PF_COV_LAB_SCALES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_cshell c` ASSUME_TAC THENL
   [UNDISCH_TAC `~(ns_pf_cov_va c i (p:real^(3,2)finite_sum) = &0)` THEN
    REWRITE_TAC[ns_pf_cov_va] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(ns_pf_cov_win c g lab (sndcart(p:real^(3,2)finite_sum)) = &0)` THEN
  REWRITE_TAC[ns_pf_cov_win; ns_pf_cov_w2; REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns_pf_cov_ew c lab`;
                `(ns_Jpow (ns_pf_cov_dl c lab) (sndcart(p:real^(3,2)finite_sum)) - ns_pf_cov_ystar g lab)$1`]
    NS_PF_COV_PB_NZ) THEN
  MP_TAC(SPECL [`ns_pf_cov_ew c lab`;
                `(ns_Jpow (ns_pf_cov_dl c lab) (sndcart(p:real^(3,2)finite_sum)) - ns_pf_cov_ystar g lab)$2`]
    NS_PF_COV_PB_NZ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `sndcart(p:real^(3,2)finite_sum)`;
                `rho:real`] NS_PF_COV_WINDOW_RPAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` (X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `sndcart(p:real^(3,2)finite_sum)`;
                `ns_pf_cov_xi0 g + d1`; `d2:real`] NS_PF_COV_VCOORD_RPAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!(f:real->real) t. ~(f t = &0)
                ==> lift t IN closure (IMAGE lift {s:real | ~(f s = &0)})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `t:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_Kstar c g lab` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Kstar] THEN MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `lift(FST(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum)))) IN
                closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "chig" MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `lift(ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) / ns_Ls c g lab) IN
                closure (IMAGE lift {s:real | ~(ns69g_psi g s = &0)})` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ns69g_psi g (&1 / &2 + d2 / (&2 * ns69g_r0 g)) = &1` (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term (fun t -> t = `&1 / &5`)) (concl th))) THEN
      REWRITE_TAC[REAL_ADD_SUB] THEN
      SUBGOAL_THEN `&0 < &2 * ns69g_r0 g` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_Omcut; ns_Om; ns_Ecl; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_COV_F24_LOADED\n";;

(* ========================================================================= *)
(* Fragment f25: the free primary data are in W_(1/2) with cutoff, satisfy  *)
(* the covariance identity (7.26), (7.30), hence ns_primary; with the       *)
(* covariance matrices of f15 this gives Proposition 7.5 (NS_PROP_7_5).     *)
(* ========================================================================= *)

(* Hypotheses on a geometry for the free construction.                      *)
let ns_pf_cov_freeok = new_definition
 `ns_pf_cov_freeok (c:ns69ctx) (g:ns69geo) us rho C <=>
    ns69_setup c g us /\ 8 <= ns69g_n0 g /\
    &0 < rho /\ rho <= ns69g_r0 g / &4 /\
    (!s. abs(s - ns_pf_cov_xi0 g) < rho ==> ~(ns69g_chig g s = &0)) /\
    abs(ns_pf_cov_xi0 g) + rho <= ns69g_r0 g /\
    inv(&8 * ns_bS (ns69g_n0 g)) < rho /\
    (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab /\ ns_llam0 c g lab <= C)`;;

let NS_PF_COV_FREEOK_LAB = prove
 (`!(c:ns69ctx) (g:ns69geo) us rho C lab.
     ns_pf_cov_freeok c g us rho C /\ ns69g_n0 g <= ns_lband lab
     ==> 8 <= ns_lband lab /\ ns_pf_cov_ew c lab < rho /\ &0 < ns_pf_cov_ew c lab /\
         ns_pf_cov_ew c lab <= &1 / &2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cov_freeok; ns69_setup] THEN STRIP_TAC THEN
  SUBGOAL_THEN `8 <= ns_lband lab` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`] NS_PF_COV_LAB_SCALES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LET_TRANS `inv(&8 * ns_bS (ns_lband lab))` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LET_TRANS `inv(&8 * ns_bS (ns69g_n0 g))` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[ns_bS; REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS; ns_bS] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE]]);;

let NS_PF_COV_LENV_POS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v. &0 < ns_lenv c g us lab v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT]);;

let NS_PF_COV_W_LSMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab i.
     ns69_fixed c /\ ns_geo_base c g /\ &0 < ns_pf_cov_ew c lab /\ ns_pf_cov_ew c lab <= &1 / &2
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(ns_pf_cov_W c g lab i p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p:real^(3,2)finite_sum. lift(ns_pf_cov_W c g lab i p)) =
    (\p. drop(lift(ns_pf_cov_kc c g lab i)) %
         (drop(lift(ns_lcut c g lab (fstcart p))) %
          (drop(lift(ns_pf_cov_win c g lab (sndcart p))) % lift(ns_pf_cov_va c i p))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_cov_W; LIFT_DROP; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST; NS_PF_COV_LCUT_PSMOOTH; NS_PF_COV_VA_SMOOTH] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(3,2)finite_sum)` THEN
  ASM_SIMP_TAC[NS_PF_COV_WINP_SMOOTH; SUBSET_UNIV]);;

(* Invariance under the torus shifts that are integral at level d.          *)
let NS_PF_COV_W_TSHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab i (p:real^(3,2)finite_sum) d.
     ns_zvec(ns_Jpow (ns_pf_cov_dl c lab) d)
     ==> ns_pf_cov_W c g lab i (ns_tshift d p) = ns_pf_cov_W c g lab i p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cov_W; NS_PF_COV_FST_TSHIFT] THEN
  SUBGOAL_THEN `ns_pf_cov_win c g lab (sndcart(ns_tshift d p)) = ns_pf_cov_win c g lab (sndcart p) /\
                ns_pf_cov_va c i (ns_tshift d p) = ns_pf_cov_va c i (p:real^(3,2)finite_sum)`
  (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_tshift; SNDCART_PASTECART] THEN MATCH_MP_TAC NS_PF_COV_WIN_PERIODIC THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_pf_cov_va; ns_pf_cov_vf; NS_PF_COV_FST_TSHIFT] THEN
    REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM; NS_PF_COV_FST_TSHIFT]]);;

(* The class bound with the envelope weight on the W_(1/2) domain.          *)
let NS_PF_COV_W_WCLS_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us rho C i.
     ns_pf_cov_freeok c g us rho C
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
                   (&1 / &2) (\lab p. Cx(ns_pf_cov_W c g lab i p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_pf_cov_freeok; ns69_setup]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  ABBREV_TAC `s = \lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                          p IN ns_cshell c /\ &0 <= ns_vcoord c g lab (sndcart p) /\
                          ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
  SUBGOAL_THEN
   `!lab x. x IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
            ==> lab IN ns_labels c g /\ x IN ns_Ecl c g lab /\ x IN ns_cshell c /\
                &0 <= ns_vcoord c g lab (sndcart x) /\ ns_vcoord c g lab (sndcart x) <= ns_Ls c g lab /\
                8 <= ns_lband lab /\ ns_pf_cov_ew c lab < rho /\ &0 < ns_pf_cov_ew c lab /\
                ns_pf_cov_ew c lab <= &1 / &2`
  (LABEL_TAC "sx") THENL
   [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_COV_FREEOK_LAB THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `us:real`; `C:real`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_LABELS_GEO_BASE_PARTS) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* class of lift W with the shell weight *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `i:num`] NS_PF_COV_W_WB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  (* raise the weight by the envelope *)
  MP_TAC(ISPECL [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. sqrt(ns_shellw c p)`;
                 `\lab p:real^(3,2)finite_sum. ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                 `&1 / &2`;
                 `\lab p:real^(3,2)finite_sum. lift(ns_pf_cov_W c g lab i p)`; `exp(--C)`]
    NS_PF_COV_WB_SUPPORT_WEIGHT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                    `x:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN MATCH_MP_TAC SQRT_POS_LE THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`; `l:num list`] THEN
      STRIP_TAC THEN
      USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_W_ENV THEN
      MAP_EVERY EXISTS_TAC [`i:num`; `l:num list`; `rho:real`] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  (* complexify *)
  SUBGOAL_THEN
   `(\lab p:real^(3,2)finite_sum. Cx(ns_pf_cov_W c g lab i p)) =
    (\lab p. drop(lift(ns_pf_cov_W c g lab i p)) % Cx(&1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; COMPLEX_CMUL; COMPLEX_MUL_RID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `\lab. if (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab = {}
                        then {} else ns_cshell c`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\lab p:real^(3,2)finite_sum.
                    sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`; `&1 / &2`; `&0`;
                 `\lab p:real^(3,2)finite_sum. lift(ns_pf_cov_W c g lab i p)`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. Cx(&1)`] NS_PF_CLASSES_WB_DROPMUL) THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[OPEN_EMPTY; SUBSET_REFL; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN(X_CHOOSE_TAC `x:real^(3,2)finite_sum`) THEN
    USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL; SMOOTH_MAP_ON_CONST] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(y:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
      ASM_SIMP_TAC[NS_PF_COV_W_LSMOOTH; NS_PF_CLASSES_CSHELL_LDOM]];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                  `x:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[REAL_POS];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_COV_WB_CONST THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "sx" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                    `x:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN
      ASM_SIMP_TAC[]]]);;

print_string "NS_PF_COV_F25A_LOADED\n";;

(* The free primary data are in W_(1/2) with cutoff.                        *)
let NS_PF_COV_W0F_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us rho C i.
     ns_pf_cov_freeok c g us rho C
     ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_pf_cov_w0f c g lab (&1) i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_pf_cov_freeok; ns69_setup]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\lab. ns_pf_cov_w0f c g lab (&1) i) =
                (\lab p:real^(3,2)finite_sum. Cx(ns_pf_cov_W c g lab i p))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_cov_w0f]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_CUT_INTRO THEN
  CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC NS_PF_COV_W_WCLS_WB THEN ASM_MESON_TAC[]] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `rho:real`; `C:real`;
                `lab:num#(int#int#int)#bool`] NS_PF_COV_FREEOK_LAB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_LABELS_GEO_BASE_PARTS) THEN ASM_SIMP_TAC[];
    STRIP_TAC] THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `(\p:real^(3,2)finite_sum. Cx(ns_pf_cov_W c g lab i p)) =
                  (\p. drop(lift(ns_pf_cov_W c g lab i p)) % Cx(&1))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; COMPLEX_CMUL; COMPLEX_MUL_RID]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[NS_PF_COV_W_LSMOOTH; SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_zper] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_PF_COV_W_TSHIFT THEN ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_JPOW];
    REWRITE_TAC[ns_cdesc] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_PF_COV_W_TSHIFT THEN REWRITE_TAC[ns_pf_cov_dl] THEN
    MATCH_MP_TAC NS_PF_COV_DECK_ZVEC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0; CX_INJ] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((p:real^(3,2)finite_sum) IN ns_Omcut c g lab)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_COV_W_OMCUT THEN MAP_EVERY EXISTS_TAC [`i:num`; `rho:real`] THEN
    ASM_REWRITE_TAC[]]);;

print_string "NS_PF_COV_F25B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The covariance identity (7.26), (7.30).                                   *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_SUM_TF = prove
 (`!f:bool->real. sum {T, F} f = f T + f F`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`T`; `f:bool->real`; `{F}`] (CONJUNCT2 SUM_CLAUSES)) THEN
  REWRITE_TAC[FINITE_SING; IN_SING; SUM_SING]);;

let NS_PF_COV_W_F_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) n a i (p:real^(3,2)finite_sum).
     ns_pf_cov_W c g (n,a,F) i p = &0`,
  REWRITE_TAC[ns_pf_cov_W; ns_pf_cov_kc; REAL_MUL_LZERO]);;

let NS_PF_COV_W0F_POINT = prove
 (`!(c:ns69ctx) (g:ns69geo) n a (p:real^(3,2)finite_sum) k.
     k = 1 \/ k = 2
     ==> sum {T, F} (\s. ns_rtcov (&2 % ns_revec (ns_pf_cov_w0f c g (n,a,s) (&1)) p)
                                  (&2 % ns_imvec (ns_pf_cov_w0f c g (n,a,s) (&1)) p)$k) =
         &2 * ns_pf_cov_W c g (n,a,T) 1 p * ns_pf_cov_W c g (n,a,T) (k + 1) p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[NS_PF_COV_SUM_TF; ns_rtcov; ns_revec; ns_imvec; ns_pf_cov_w0f] THEN
  REWRITE_TAC[RE_CX; IM_CX; NS_PF_COV_W_F_ZERO] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VECTOR_MUL_COMPONENT; VECTOR_2; VECTOR_3] THEN
  SIMP_TAC[VECTOR_MUL_COMPONENT; VECTOR_3; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

let NS_PF_COV_W_PROD_FIBER = prove
 (`!(c:ns69ctx) (g:ns69geo) lab k (p:real^(3,2)finite_sum).
     ns69_fixed c /\ SND(SND lab) /\ p IN ns_cshell c /\ (k = 1 \/ k = 2) /\
     &0 < ns_pf_cov_M c g lab
     ==> &2 * ns_pf_cov_W c g lab 1 p * ns_pf_cov_W c g lab (k + 1) p =
         (ns_beps (ns69_h c) (ns_lband lab) * ns_lcut c g lab (fstcart p) pow 2 *
          ns_T0star c (fstcart p)$k / ns_pf_cov_M c g lab) *
         ns_pf_cov_win c g lab (sndcart p) pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`; `k:num`] NS_PF_COV_VF_PROD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(k + 1 = 1)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_cov_W; ns_pf_cov_kc; ns_pf_cov_va] THEN
  MP_TAC(SPEC `ns_beps (ns69_h c) (ns_lband lab)` SQRT_POW_2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`sqrt(ns_beps (ns69_h c) (ns_lband lab))`, `se:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_pf_cov_vf c 1 p * ns_pf_cov_vf c (k + 1) p = ns_T0star c (fstcart p)$k` THEN
  UNDISCH_TAC `&0 < ns_pf_cov_M c g lab` THEN UNDISCH_TAC `se pow 2 = ns_beps (ns69_h c) (ns_lband lab)` THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_COV_W0F_YMEAN = prove
 (`!(c:ns69ctx) (g:ns69geo) us rho C n a x k.
     ns_pf_cov_freeok c g us rho C /\ ns69g_n0 g <= n /\ x IN ns_cdom (ns69_h c) /\
     ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c /\ (k = 1 \/ k = 2)
     ==> drop(ns_ymean (\p. lift(sum {T, F}
                (\s. ns_rtcov (&2 % ns_revec (ns_pf_cov_w0f c g (n,a,s) (&1)) p)
                              (&2 % ns_imvec (ns_pf_cov_w0f c g (n,a,s) (&1)) p)$k))) x) =
         ns_beps (ns69_h c) n * ns_lcut c g (n,a,T) x pow 2 * ns_T0star c x$k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MP_TAC(ASSUME `ns_pf_cov_freeok c g us rho C`) THEN
  REWRITE_TAC[ns_pf_cov_freeok; ns69_setup] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `rho:real`; `C:real`;
                `(n,a,T):num#(int#int#int)#bool`] NS_PF_COV_FREEOK_LAB) THEN
  ASM_REWRITE_TAC[ns_lband] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `(n,a,T):num#(int#int#int)#bool`] NS_PF_COV_M_LOWER) THEN
  ASM_REWRITE_TAC[ns_lband] THEN STRIP_TAC THEN
  ABBREV_TAC `lab = (n,a,T):num#(int#int#int)#bool` THEN
  ABBREV_TAC `K = ns_beps (ns69_h c) n * ns_lcut c g lab x pow 2 * ns_T0star c x$k /
                  ns_pf_cov_M c g lab` THEN
  REWRITE_TAC[ns_ymean] THEN
  SUBGOAL_THEN
   `(\y:real^2. lift(sum {T, F}
       (\s. ns_rtcov (&2 % ns_revec (ns_pf_cov_w0f c g (n,a,s) (&1)) (pastecart x y))
                     (&2 % ns_imvec (ns_pf_cov_w0f c g (n,a,s) (&1)) (pastecart x y))$k))) =
    (\y. K % lift(ns_pf_cov_win c g lab y pow 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^2` THEN
    ASM_SIMP_TAC[NS_PF_COV_W0F_POINT] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `k:num`;
                  `pastecart (x:real^3) (y:real^2)`] NS_PF_COV_W_PROD_FIBER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "lab" THEN REWRITE_TAC[];
        REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "K" THEN EXPAND_TAC "lab" THEN REWRITE_TAC[ns_lband];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\H:real^2. lift(ns_pf_cov_win c g lab H pow 2)) integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^2)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC NS_PF_COV_SM_POW THEN
    REWRITE_TAC[OPEN_UNIV] THEN MATCH_MP_TAC NS_PF_COV_WIN_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL] THEN REWRITE_TAC[GSYM ns_pf_cov_M] THEN
  EXPAND_TAC "K" THEN
  UNDISCH_TAC `&0 < ns_pf_cov_M c g lab` THEN CONV_TAC REAL_FIELD);;

print_string "NS_PF_COV_F25C_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Primary data and Proposition 7.5.                                         *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_PRIMARY = prove
 (`!(c:ns69ctx) (g:ns69geo) us rho C.
     ns_pf_cov_freeok c g us rho C ==> ns_primary c g us (ns_pf_cov_w0f c g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_primary] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_pf_cov_w0f] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_pf_cov_w0f; CNJ_CX];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_W0F_CUT THEN
    MAP_EVERY EXISTS_TAC [`rho:real`; `C:real`] THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_W0F_YMEAN THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `rho:real`; `C:real`] THEN ASM_REWRITE_TAC[]]);;

let NS_PF_COV_FREEOK_EVENTUALLY = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us ==> ?rho C. ns_eventually_g g (\g'. ns_pf_cov_freeok c g' us rho C)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns69_setup]) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_COV_CHIG_NBHD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PHASE_LEMMA_7_1_STRONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`rho:real`; `C:real`] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ns_eventually_g]) THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "strong")) THEN
  MP_TAC(SPEC `inv(&8 * rho)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  REWRITE_TAC[ns_eventually_g] THEN
  EXISTS_TAC `MAX N1 (MAX (N2 + 1) (MAX (ns69g_n0 g) 8))` THEN
  X_GEN_TAC `n1:num` THEN REWRITE_TAC[ARITH_RULE `MAX a b <= n <=> a <= n /\ b <= n`] THEN
  STRIP_TAC THEN
  USE_THEN "strong" (MP_TAC o C MATCH_MP (ASSUME `(N1:num) <= n1`) o SPEC `n1:num`) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`
    (X_CHOOSE_THEN `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`
    (X_CHOOSE_THEN `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`
     (CONJUNCTS_THEN2 (LABEL_TAC "lam") (K ALL_TAC))))) THEN
  REWRITE_TAC[ns_pf_cov_freeok; ns69_setup; NS_PF_LABELS_WITH_N0] THEN
  SUBGOAL_THEN `ns_pf_cov_xi0 (ns69g_with_n0 g n1) = ns_pf_cov_xi0 g` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_cov_xi0; NS_PF_LABELS_WITH_N0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_LABELS_GEO_BASE_MONO THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_LABELS_SLOT_MONO THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `inv(&8 * rho) < &n1` ASSUME_TAC THENL
     [TRANS_TAC REAL_LET_TRANS `&N2` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&n1 <= ns_bS n1 /\ &0 < &n1` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ns_bS; REAL_OF_NUM_POW; REAL_OF_NUM_LE; REAL_OF_NUM_LT; EXP_2; LE_SQUARE_REFL] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &8 * rho` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 < (&8 * rho) * &n1` ASSUME_TAC THENL
     [SUBGOAL_THEN `(&8 * rho) * inv(&8 * rho) < (&8 * rho) * &n1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ]];
      ALL_TAC] THEN
    TRANS_TAC REAL_LET_TRANS `inv(&8 * &n1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &8 * &n1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `inv x = &1 / x`] THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    UNDISCH_TAC `&1 < (&8 * rho) * &n1` THEN REAL_ARITH_TAC;
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "lam" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `lab IN ns_labels c (ns69g_with_n0 g n1)`))) THEN
    REWRITE_TAC[NS_PF_LABELS_WITH_N0] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC]);;

let NS_PROP_7_5 = prove
 (`(!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
          (\g'. ?(Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2). ns_covmat_ok c g' Hm)) /\
 (!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
          (\g'. ?(w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex). ns_primary c g' us w0))`,
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_eventually_g] THEN EXISTS_TAC `1` THEN X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
    EXISTS_TAC `ns_pf_cov_Hfree c` THEN MATCH_MP_TAC NS_PF_COV_HFREE_OK THEN
    ASM_REWRITE_TAC[NS_PF_LABELS_WITH_N0];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_FREEOK_EVENTUALLY) THEN
    DISCH_THEN(X_CHOOSE_THEN `rho:real` (X_CHOOSE_THEN `C:real` MP_TAC)) THEN
    REWRITE_TAC[ns_eventually_g] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n1:num` THEN
    MATCH_MP_TAC(TAUT `(b ==> c) ==> (a ==> b) ==> (a ==> c)`) THEN DISCH_TAC THEN
    EXISTS_TAC `ns_pf_cov_w0f c (ns69g_with_n0 g n1)` THEN
    MATCH_MP_TAC NS_PF_COV_PRIMARY THEN
    MAP_EVERY EXISTS_TAC [`rho:real`; `C:real`] THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_COV_F25_LOADED\n";;

