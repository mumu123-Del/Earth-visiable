needs "src/ns_smooth_elem.ml";;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* Unit ns_cone: the cone algebra of the paper, Lemma 4.5.                   *)
(*   ns_cone_U P J is the lower root bound U(Pc,Jc) of (4.21);               *)
(*   ns_relaxed_cone a bs ps1 ps2 is the relaxed cone condition (4.21) with  *)
(*   ts = --bs / a, vs = a + bs^2/a, Pc = ps1 + ts ps2, Jc = ps2 - ts ps1;   *)
(*   ns_admissible_cone adds vs > 2.                                         *)
(* Fragment f0: definitions; the factorisation of the quadratic             *)
(* 2 (P - v)^2 - (v - 2) J^2 in v, with lower root ns_cone_U P J; the       *)
(* equivalence of Lemma 4.5 (1), target NS_CONE_ADMISSIBLE_EQUIV; the gap  *)
(* form NS_CONE_ADMISSIBLE_GAP; 2 < ns_cone_U P J for P > 2.                *)
(* ========================================================================= *)

let ns_cone_U = new_definition
 `ns_cone_U P J = P + J pow 2 / &4 - abs J * sqrt((P - &2) / &2 + J pow 2 / &16)`;;

let ns_relaxed_cone = new_definition
 `ns_relaxed_cone a bs ps1 ps2 <=>
    &0 < a /\ &2 < ps1 + (--bs / a) * ps2 /\
    a + bs pow 2 / a < ns_cone_U (ps1 + (--bs / a) * ps2) (ps2 - (--bs / a) * ps1)`;;

let ns_admissible_cone = new_definition
 `ns_admissible_cone a bs ps1 ps2 <=> ns_relaxed_cone a bs ps1 ps2 /\ &2 < a + bs pow 2 / a`;;

(* ------------------------------------------------------------------------- *)
(* The radicand of ns_cone_U is nonnegative for P >= 2.                      *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_RADICAND_POS = prove
 (`!P J. &2 <= P ==> &0 <= (P - &2) / &2 + J pow 2 / &16`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `J:real` REAL_LE_POW_2) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Factorisation: with s the square root in ns_cone_U, the quadratic         *)
(* 2 (P - v)^2 - (v - 2) J^2 equals 2 (v - v_minus) (v - v_plus), where      *)
(* v_minus = ns_cone_U P J and v_plus = P + J^2/4 + abs J s.                 *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_U_FACTOR = prove
 (`!P J v. &2 <= P
     ==> &2 * (v - ns_cone_U P J) *
         (v - (P + J pow 2 / &4 + abs J * sqrt((P - &2) / &2 + J pow 2 / &16))) =
         &2 * (P - v) pow 2 - (v - &2) * J pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cone_U] THEN
  SUBGOAL_THEN
   `sqrt((P - &2) / &2 + J pow 2 / &16) pow 2 = (P - &2) / &2 + J pow 2 / &16`
  MP_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN ASM_SIMP_TAC[NS_CONE_RADICAND_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC `J:real` REAL_POW2_ABS) THEN
  SPEC_TAC(`sqrt((P - &2) / &2 + J pow 2 / &16)`, `s:real`) THEN
  SPEC_TAC(`abs(J:real)`, `aj:real`) THEN
  REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The lower root does not exceed P, and the upper root is at least P.       *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_U_LE = prove
 (`!P J. &2 <= P ==> ns_cone_U P J <= P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cone_U] THEN
  SUBGOAL_THEN `abs J / &4 <= sqrt((P - &2) / &2 + J pow 2 / &16)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RSQRT THEN
    REWRITE_TAC[REAL_POW_DIV; REAL_POW2_ABS] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs J * abs J / &4 <= abs J * sqrt((P - &2) / &2 + J pow 2 / &16)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC `J:real` REAL_POW2_ABS) THEN REWRITE_TAC[REAL_POW_2] THEN
  REAL_ARITH_TAC);;

let NS_CONE_UPPER_ROOT_GE = prove
 (`!P J. &2 <= P
         ==> P <= P + J pow 2 / &4 + abs J * sqrt((P - &2) / &2 + J pow 2 / &16)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= abs J * sqrt((P - &2) / &2 + J pow 2 / &16)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC SQRT_POS_LE THEN ASM_SIMP_TAC[NS_CONE_RADICAND_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC `J:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Sufficient test: P > 2, v < P and (v - 2) J^2 < 2 (P - v)^2 give          *)
(* v < ns_cone_U P J (for every real v, including v <= 2).                  *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_SUFF = prove
 (`!v P J. &2 < P /\ v < P /\ (v - &2) * J pow 2 < &2 * (P - v) pow 2
           ==> v < ns_cone_U P J`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`P:real`; `J:real`; `v:real`] NS_CONE_U_FACTOR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`P:real`; `J:real`] NS_CONE_UPPER_ROOT_GE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`P + J pow 2 / &4 + abs J * sqrt((P - &2) / &2 + J pow 2 / &16)`,
           `vp:real`) THEN
  SPEC_TAC(`ns_cone_U P J`, `u:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (v - u) * (v - vp)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_POS_LT] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma 4.5 (1) in the variables P = Pc, J = Jc, v = vs.                    *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_NEC = prove
 (`!v P J. &2 < P /\ v < ns_cone_U P J
           ==> v < P /\ (v - &2) * J pow 2 < &2 * (P - v) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:real`; `J:real`] NS_CONE_U_LE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`P:real`; `J:real`; `v:real`] NS_CONE_U_FACTOR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`P:real`; `J:real`] NS_CONE_UPPER_ROOT_GE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `v < ns_cone_U P J` THEN UNDISCH_TAC `ns_cone_U P J <= P` THEN
  SPEC_TAC(`P + J pow 2 / &4 + abs J * sqrt((P - &2) / &2 + J pow 2 / &16)`,
           `vp:real`) THEN
  SPEC_TAC(`ns_cone_U P J`, `u:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (u - v) * (vp - v)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC);;

let NS_CONE_EQUIV_CORE = prove
 (`!v P J. &2 < v
     ==> (&2 < P /\ v < ns_cone_U P J <=>
          v < P /\ (v - &2) * J pow 2 < &2 * (P - v) pow 2)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [MESON_TAC[NS_CONE_NEC];
    STRIP_TAC THEN
    SUBGOAL_THEN `&2 < P` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_CONE_SUFF THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Target 1 (Lemma 4.5 (1)): for vs > 2 the relaxed cone condition, hence    *)
(* the admissible one, is equivalent to (4.22).                              *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_ADMISSIBLE_EQUIV = prove
 (`!a bs ps1 ps2. &0 < a /\ &2 < a + bs pow 2 / a
    ==> (ns_relaxed_cone a bs ps1 ps2 <=>
         a + bs pow 2 / a < ps1 + (--bs / a) * ps2 /\
         (a + bs pow 2 / a - &2) * (ps2 - (--bs / a) * ps1) pow 2 <
         &2 * (ps1 + (--bs / a) * ps2 - (a + bs pow 2 / a)) pow 2)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_relaxed_cone] THEN
  MP_TAC(SPECL [`a + bs pow 2 / a`; `ps1 + (--bs / a) * ps2`;
                `ps2 - (--bs / a) * ps1`] NS_CONE_EQUIV_CORE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ARITH `!x y z:real. (x + y) - z = x + y - z`]);;

let NS_CONE_ADMISSIBLE_EQUIV_ALT = prove
 (`!a bs ps1 ps2. &0 < a /\ &2 < a + bs pow 2 / a
    ==> (ns_admissible_cone a bs ps1 ps2 <=>
         a + bs pow 2 / a < ps1 + (--bs / a) * ps2 /\
         (a + bs pow 2 / a - &2) * (ps2 - (--bs / a) * ps1) pow 2 <
         &2 * (ps1 + (--bs / a) * ps2 - (a + bs pow 2 / a)) pow 2)`,
  SIMP_TAC[ns_admissible_cone; NS_CONE_ADMISSIBLE_EQUIV]);;

(* ------------------------------------------------------------------------- *)
(* The admissible cone in gap form (the gap map Psi of N15): a > 0, vs > 2,  *)
(* Pc > vs and (vs - 2) Jc^2 < 2 (Pc - vs)^2, with no side condition.        *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_ADMISSIBLE_GAP = prove
 (`!a bs ps1 ps2.
     ns_admissible_cone a bs ps1 ps2 <=>
     &0 < a /\ &2 < a + bs pow 2 / a /\
     a + bs pow 2 / a < ps1 + (--bs / a) * ps2 /\
     (a + bs pow 2 / a - &2) * (ps2 - (--bs / a) * ps1) pow 2 <
     &2 * (ps1 + (--bs / a) * ps2 - (a + bs pow 2 / a)) pow 2`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `&0 < a /\ &2 < a + bs pow 2 / a` THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP NS_CONE_ADMISSIBLE_EQUIV_ALT th]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_admissible_cone; ns_relaxed_cone] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For P > 2 the lower root exceeds 2, so 2 < ns_cone_U P J <= P.            *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_U_GT_2 = prove
 (`!P J. &2 < P ==> &2 < ns_cone_U P J`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cone_U] THEN
  SUBGOAL_THEN
   `abs J * sqrt((P - &2) / &2 + J pow 2 / &16) < (P - &2) + J pow 2 / &4`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN CONJ_TAC THENL
   [MP_TAC(SPEC `J:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL; REAL_POW2_ABS] THEN
  SUBGOAL_THEN
   `sqrt((P - &2) / &2 + J pow 2 / &16) pow 2 = (P - &2) / &2 + J pow 2 / &16`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC NS_CONE_RADICAND_POS THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (P - &2) pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f1: Lemma 4.5 (2), the uniform large-ps1 sufficient test on a    *)
(* compact parameter set, target NS_CONE_UNIFORM_LARGE_P.                   *)
(* With c = (a - b w)/a, v = a + b^2/a and                                   *)
(* D = 2 - (2 b w + b^2/a + (a - 2) w^2) > 0 the relaxed cone holds at       *)
(* (a, b, p, w p) once p exceeds the threshold (2 + v)/c + 4 c v / D, which  *)
(* is continuous, hence bounded above, on the compact set.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Pointwise algebra: Pc = p c, Jc = p (w + b/a), and                        *)
(* 2 (Pc - v)^2 - (v - 2) Jc^2 = p (p D - 4 c v) + p^2 (b/a)^2 D + 2 v^2.     *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_LARGE_P_ALG = prove
 (`!a b w p.
     &0 < a /\ &0 < a - b * w /\
     &0 < &2 - (&2 * b * w + b pow 2 / a + (a - &2) * w pow 2) /\
     &2 + a + b pow 2 / a < p * ((a - b * w) / a) /\
     &4 * ((a - b * w) / a) * (a + b pow 2 / a) <
     p * (&2 - (&2 * b * w + b pow 2 / a + (a - &2) * w pow 2))
     ==> ns_relaxed_cone a b p (w * p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(a = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= b pow 2 / a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (a - b * w) / a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < p` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < p * ((a - b * w) / a)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_POS_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_relaxed_cone] THEN
  SUBGOAL_THEN `p + (--b / a) * (w * p) = p * ((a - b * w) / a)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(a = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `w * p - (--b / a) * p = p * (w + b / a)` SUBST1_TAC THENL
   [UNDISCH_TAC `~(a = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_CONE_SUFF THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * (p * ((a - b * w) / a) - (a + b pow 2 / a)) pow 2 -
    ((a + b pow 2 / a) - &2) * (p * (w + b / a)) pow 2 =
    p * (p * (&2 - (&2 * b * w + b pow 2 / a + (a - &2) * w pow 2)) -
         &4 * ((a - b * w) / a) * (a + b pow 2 / a)) +
    p pow 2 * (b / a) pow 2 *
    (&2 - (&2 * b * w + b pow 2 / a + (a - &2) * w pow 2)) +
    &2 * (a + b pow 2 / a) pow 2`
  MP_TAC THENL
   [UNDISCH_TAC `~(a = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < p * (p * (&2 - (&2 * b * w + b pow 2 / a + (a - &2) * w pow 2)) -
              &4 * ((a - b * w) / a) * (a + b pow 2 / a))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= p pow 2 * (b / a) pow 2 *
          (&2 - (&2 * b * w + b pow 2 / a + (a - &2) * w pow 2))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `a + b pow 2 / a` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Pointwise test with the explicit threshold (2 + v)/c + 4 c v / D.         *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_LARGE_P_POINT = prove
 (`!a b w p.
     &0 < a /\ &0 < a - b * w /\
     &2 * b * w + b pow 2 / a + (a - &2) * w pow 2 < &2 /\
     (&2 + a + b pow 2 / a) / ((a - b * w) / a) +
     (&4 * ((a - b * w) / a) * (a + b pow 2 / a)) /
     (&2 - (&2 * b * w + b pow 2 / a + (a - &2) * w pow 2)) < p
     ==> ns_relaxed_cone a b p (w * p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_CONE_LARGE_P_ALG THEN
  SUBGOAL_THEN `&0 <= b pow 2 / a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (a - b * w) / a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 - (&2 * b * w + b pow 2 / a + (a - &2) * w pow 2)`
  ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&2 + a + b pow 2 / a) / ((a - b * w) / a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < (&4 * ((a - b * w) / a) * (a + b pow 2 / a)) /
         (&2 - (&2 * b * w + b pow 2 / a + (a - &2) * w pow 2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[GSYM REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of coordinates, and an upper bound for a continuous            *)
(* real-valued function on a compact set.                                    *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_CONTINUOUS_MAP_COMPONENT = prove
 (`!s:real^N->bool i.
     continuous_map (subtopology euclidean s,euclideanreal) (\x. x$i)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`subtopology euclidean (s:real^N->bool)`; `\x:real^N. x`;
                 `i:num`] CONTINUOUS_MAP_EUCLIDEAN_COMPONENT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
  REWRITE_TAC[CONTINUOUS_MAP_ID]);;

let NS_CONE_COMPACT_UPPER_BOUND = prove
 (`!K:real^N->bool f.
     compact K /\ continuous_map (subtopology euclidean K,euclideanreal) f
     ==> ?B. !x. x IN K ==> f x <= B`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `real_bounded (IMAGE (f:real^N->real) K)` MP_TAC THENL
   [MATCH_MP_TAC REAL_COMPACT_IMP_BOUNDED THEN REWRITE_TAC[real_compact_def] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `subtopology euclidean (K:real^N->bool)` THEN
    ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; COMPACT_IN_EUCLIDEAN; SUBSET_REFL];
    REWRITE_TAC[real_bounded; FORALL_IN_IMAGE] THEN
    MESON_TAC[REAL_ABS_LE; REAL_LE_TRANS]]);;

(* ------------------------------------------------------------------------- *)
(* The threshold is continuous on a set where the hypotheses of Lemma 4.5    *)
(* (2) hold.                                                                 *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_THRESHOLD_CONTINUOUS = prove
 (`!K:real^3->bool.
     (!x. x IN K ==> &0 < x$1 /\ &0 < x$1 - x$2 * x$3 /\
                     &2 * x$2 * x$3 + x$2 pow 2 / x$1 + (x$1 - &2) * x$3 pow 2 < &2)
     ==> continuous_map (subtopology euclidean K,euclideanreal)
          (\x. (&2 + x$1 + x$2 pow 2 / x$1) / ((x$1 - x$2 * x$3) / x$1) +
               (&4 * ((x$1 - x$2 * x$3) / x$1) * (x$1 + x$2 pow 2 / x$1)) /
               (&2 - (&2 * x$2 * x$3 + x$2 pow 2 / x$1 +
                      (x$1 - &2) * x$3 pow 2)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:real^3. x IN K ==> ~(x$1 = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^3. x IN K ==> ~((x$1 - x$2 * x$3) / x$1 = &0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < ((x:real^3)$1 - x$2 * x$3) / x$1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^3. x IN K
       ==> ~(&2 - (&2 * x$2 * x$3 + x$2 pow 2 / x$1 + (x$1 - &2) * x$3 pow 2)
             = &0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `&2 * (x:real^3)$2 * x$3 + x$2 pow 2 / x$1 + (x$1 - &2) * x$3 pow 2 < &2`
    MP_TAC THENL [ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT((MATCH_ACCEPT_TAC NS_CONE_CONTINUOUS_MAP_COMPONENT ORELSE
          MATCH_ACCEPT_TAC CONTINUOUS_MAP_REAL_CONST ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW) THEN
         REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* Target 2 (Lemma 4.5 (2)): one threshold PK for the whole compact set.     *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_UNIFORM_LARGE_P = prove
 (`!K. compact K /\
      (!x:real^3. x IN K ==> &0 < x$1 /\ &0 < x$1 - x$2 * x$3 /\
                            &2 * x$2 * x$3 + x$2 pow 2 / x$1 + (x$1 - &2) * x$3 pow 2 < &2)
      ==> ?PK. &0 < PK /\
               !x ps1. x IN K /\ PK <= ps1 ==> ns_relaxed_cone (x$1) (x$2) ps1 (x$3 * ps1)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`K:real^3->bool`;
    `\x:real^3. (&2 + x$1 + x$2 pow 2 / x$1) / ((x$1 - x$2 * x$3) / x$1) +
                (&4 * ((x$1 - x$2 * x$3) / x$1) * (x$1 + x$2 pow 2 / x$1)) /
                (&2 - (&2 * x$2 * x$3 + x$2 pow 2 / x$1 +
                       (x$1 - &2) * x$3 pow 2))`]
   NS_CONE_COMPACT_UPPER_BOUND) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_CONE_THRESHOLD_CONTINUOUS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  EXISTS_TAC `abs B + &1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real^3`; `ps1:real`] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_CONE_LARGE_P_POINT THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `B:real` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The admissible form: where also vs > 2 the data are admissible.           *)
(* ------------------------------------------------------------------------- *)

let NS_CONE_UNIFORM_LARGE_P_ADMISSIBLE = prove
 (`!K. compact K /\
      (!x:real^3. x IN K ==> &0 < x$1 /\ &0 < x$1 - x$2 * x$3 /\
                            &2 * x$2 * x$3 + x$2 pow 2 / x$1 + (x$1 - &2) * x$3 pow 2 < &2)
      ==> ?PK. &0 < PK /\
               !x ps1. x IN K /\ PK <= ps1
                       ==> ns_relaxed_cone (x$1) (x$2) ps1 (x$3 * ps1) /\
                           (&2 < x$1 + x$2 pow 2 / x$1
                            ==> ns_admissible_cone (x$1) (x$2) ps1 (x$3 * ps1))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_CONE_UNIFORM_LARGE_P) THEN
  MATCH_MP_TAC MONO_EXISTS THEN REWRITE_TAC[ns_admissible_cone] THEN
  MESON_TAC[]);;

