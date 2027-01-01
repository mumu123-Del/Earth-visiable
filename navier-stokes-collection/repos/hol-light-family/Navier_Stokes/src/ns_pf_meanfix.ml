(* ========================================================================= *)
(* Unit ns_pf_meanfix: Lemmas 8.6, 8.7 and 8.8 of the paper                  *)
(* (Sections 8.5-8.6: the temporal update by the torus inverse, the five-row *)
(* rank on the reserved patch, the five-row correction of the defects).      *)
(*                                                                           *)
(* Fragment f0: generic one-dimensional layer for Lemma 8.7.  Smooth bumps   *)
(* cutoff_flat((x - lo) (hi - x)) supported in (lo, hi); their weighted      *)
(* integrals over the half-line s >= 0; solvability of a square linear       *)
(* system with nonzero determinant.                                         *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_moment_matrix.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The bump b(x) = cutoff_flat((x - lo) (hi - x)): smooth, nonnegative,      *)
(* positive exactly on (lo, hi).                                            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_MEANFIX_BUMP_SMOOTH = prove
 (`!lo hi. smooth_map_on (:real^1) (lift o (\x. cutoff_flat((x - lo) * (hi - x))) o drop)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`(:real^1)`; `(:real^1)`; `\x:real^1. lift((drop x - lo) * (hi - drop x))`;
                 `cutoff_flat`] SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
  REWRITE_TAC[LIFT_DROP; OPEN_UNIV; IN_UNIV; CUTOFF_FLAT_SMOOTH] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`(:real^1)`; `\x:real^1. lift(drop x - lo)`; `\x:real^1. lift(hi - drop x)`]
    SMOOTH_MAP_ON_LIFT_MUL) THEN
  REWRITE_TAC[LIFT_DROP; OPEN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`(:real^1)`; `\x:real^1. x`; `\x:real^1. lift lo`] SMOOTH_MAP_ON_LIFT_SUB);
    MP_TAC(ISPECL [`(:real^1)`; `\x:real^1. lift hi`; `\x:real^1. x`] SMOOTH_MAP_ON_LIFT_SUB)] THEN
  REWRITE_TAC[LIFT_DROP; OPEN_UNIV; SMOOTH_MAP_ON_ID; SMOOTH_MAP_ON_CONST]);;

let NS_PF_MEANFIX_BUMP_SUPPORT = prove
 (`!lo hi x. lo < hi /\ ~(cutoff_flat((x - lo) * (hi - x)) = &0) ==> lo < x /\ x < hi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (x - lo) * (hi - x)` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(cutoff_flat((x - lo) * (hi - x)) = &0)` THEN
    ASM_SIMP_TAC[CUTOFF_FLAT_ZERO];
    REWRITE_TAC[REAL_MUL_POS_LT] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_MEANFIX_BUMP_MID = prove
 (`!lo hi. lo < hi ==> &0 < cutoff_flat(((lo + hi) / &2 - lo) * (hi - (lo + hi) / &2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CUTOFF_FLAT_POS_LT] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC);;

let NS_PF_MEANFIX_BUMP_CONT = prove
 (`!lo hi s. (\x. cutoff_flat((x - lo) * (hi - x))) real_continuous_on s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  REWRITE_TAC[NS_PF_MEANFIX_BUMP_SMOOTH]);;

(* ------------------------------------------------------------------------- *)
(* A row integrand f(x) b(x) over the half-line, where f(x) = c x^p for      *)
(* x > 0 and b is a bump on (lo, hi), 0 < lo: c times a power moment.        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_MEANFIX_ROW = prove
 (`!f p c lo hi.
     &0 < lo /\ lo < hi /\ (!x. &0 < x ==> f x = c * x rpow p)
     ==> ((\x. f x * cutoff_flat((x - lo) * (hi - x))) has_real_integral
          (c * real_integral (real_interval[lo,hi])
                 (\x. x rpow p * cutoff_flat((x - lo) * (hi - x))))) {s | &0 <= s}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_ON_SUPERSET THEN
  EXISTS_TAC `real_interval[lo,hi]` THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
    ASM_CASES_TAC `cutoff_flat((x - lo) * (hi - x)) = &0` THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
    MP_TAC(SPECL [`lo:real`; `hi:real`; `x:real`] NS_PF_MEANFIX_BUMP_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\x. c * (x rpow p * cutoff_flat((x - lo) * (hi - x)))` THEN CONJ_TAC THENL
     [X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 < x` (fun th -> ASM_SIMP_TAC[th]) THENL
       [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
      REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
      REWRITE_TAC[NS_PF_MEANFIX_BUMP_CONT] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC]]);;

(* The bump on a cell: continuous, nonnegative, nonzero at the midpoint.    *)
let NS_PF_MEANFIX_BUMP_CELL = prove
 (`!lo hi. lo < hi
    ==> (\x. cutoff_flat((x - lo) * (hi - x))) real_continuous_on real_interval[lo,hi] /\
        (!x. x IN real_interval[lo,hi] ==> &0 <= cutoff_flat((x - lo) * (hi - x))) /\
        (?x. x IN real_interval[lo,hi] /\ ~(cutoff_flat((x - lo) * (hi - x)) = &0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_MEANFIX_BUMP_CONT; CUTOFF_FLAT_POS_LE] THEN
  EXISTS_TAC `(lo + hi) / &2` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC NS_PF_MEANFIX_BUMP_MID THEN
    ASM_REWRITE_TAC[]]);;

(* Rows with three and with two bumps: linear combinations of moments.      *)
let NS_PF_MEANFIX_ROW3 = prove
 (`!f p c u1 u2 u3 l1 h1 l2 h2 l3 h3.
     &0 < l1 /\ l1 < h1 /\ &0 < l2 /\ l2 < h2 /\ &0 < l3 /\ l3 < h3 /\
     (!x. &0 < x ==> f x = c * x rpow p)
     ==> real_integral {s | &0 <= s}
           (\s. f s * (u1 * cutoff_flat((s - l1) * (h1 - s)) + u2 * cutoff_flat((s - l2) * (h2 - s)) +
                       u3 * cutoff_flat((s - l3) * (h3 - s)))) =
         c * (real_integral (real_interval[l1,h1]) (\x. x rpow p * cutoff_flat((x - l1) * (h1 - x))) * u1 +
              real_integral (real_interval[l2,h2]) (\x. x rpow p * cutoff_flat((x - l2) * (h2 - x))) * u2 +
              real_integral (real_interval[l3,h3]) (\x. x rpow p * cutoff_flat((x - l3) * (h3 - x))) * u3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
  EXISTS_TAC `\s. u1 * (f s * cutoff_flat((s - l1) * (h1 - s))) +
                  u2 * (f s * cutoff_flat((s - l2) * (h2 - s))) +
                  u3 * (f s * cutoff_flat((s - l3) * (h3 - s)))` THEN
  CONJ_TAC THENL [REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `c * (real_integral (real_interval[l1,h1]) (\x. x rpow p * cutoff_flat((x - l1) * (h1 - x))) * u1 +
         real_integral (real_interval[l2,h2]) (\x. x rpow p * cutoff_flat((x - l2) * (h2 - x))) * u2 +
         real_integral (real_interval[l3,h3]) (\x. x rpow p * cutoff_flat((x - l3) * (h3 - x))) * u3) =
    u1 * (c * real_integral (real_interval[l1,h1]) (\x. x rpow p * cutoff_flat((x - l1) * (h1 - x)))) +
    u2 * (c * real_integral (real_interval[l2,h2]) (\x. x rpow p * cutoff_flat((x - l2) * (h2 - x)))) +
    u3 * (c * real_integral (real_interval[l3,h3]) (\x. x rpow p * cutoff_flat((x - l3) * (h3 - x))))`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC) THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC NS_PF_MEANFIX_ROW THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_MEANFIX_ROW2 = prove
 (`!f p c u1 u2 l1 h1 l2 h2.
     &0 < l1 /\ l1 < h1 /\ &0 < l2 /\ l2 < h2 /\
     (!x. &0 < x ==> f x = c * x rpow p)
     ==> real_integral {s | &0 <= s}
           (\s. f s * (u1 * cutoff_flat((s - l1) * (h1 - s)) + u2 * cutoff_flat((s - l2) * (h2 - s)))) =
         c * (real_integral (real_interval[l1,h1]) (\x. x rpow p * cutoff_flat((x - l1) * (h1 - x))) * u1 +
              real_integral (real_interval[l2,h2]) (\x. x rpow p * cutoff_flat((x - l2) * (h2 - x))) * u2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
  EXISTS_TAC `\s. u1 * (f s * cutoff_flat((s - l1) * (h1 - s))) +
                  u2 * (f s * cutoff_flat((s - l2) * (h2 - s)))` THEN
  CONJ_TAC THENL [REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `c * (real_integral (real_interval[l1,h1]) (\x. x rpow p * cutoff_flat((x - l1) * (h1 - x))) * u1 +
         real_integral (real_interval[l2,h2]) (\x. x rpow p * cutoff_flat((x - l2) * (h2 - x))) * u2) =
    u1 * (c * real_integral (real_interval[l1,h1]) (\x. x rpow p * cutoff_flat((x - l1) * (h1 - x)))) +
    u2 * (c * real_integral (real_interval[l2,h2]) (\x. x rpow p * cutoff_flat((x - l2) * (h2 - x))))`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC NS_PF_MEANFIX_ROW THEN
  ASM_REWRITE_TAC[]);;

(* A square system with nonzero determinant is solvable.                     *)
let NS_PF_MEANFIX_SOLVE = prove
 (`!(A:real^N^N) y. ~(det A = &0) ==> ?u. A ** u = y`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `matrix_inv(A:real^N^N) ** (y:real^N)` THEN
  REWRITE_TAC[MATRIX_VECTOR_MUL_ASSOC] THEN
  ASM_MESON_TAC[MATRIX_INV_RIGHT; INVERTIBLE_DET_NZ; MATRIX_VECTOR_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Moment matrices of bumps on ordered disjoint cells (Lemma A.1 of the      *)
(* paper, NS_POWER_MOMENT_DET of ns_moment_matrix) in sizes 3 and 2.         *)
(* ------------------------------------------------------------------------- *)

let NS_PF_MEANFIX_DET3 = prove
 (`!(al:real^3) l1 h1 l2 h2 l3 h3.
     ~(al$1 = al$2) /\ ~(al$1 = al$3) /\ ~(al$2 = al$3) /\
     &0 < l1 /\ l1 < h1 /\ h1 < l2 /\ l2 < h2 /\ h2 < l3 /\ l3 < h3
     ==> ~(det((lambda i j. real_integral (real_interval[(vector[l1;l2;l3]:real^3)$j,
                                                         (vector[h1;h2;h3]:real^3)$j])
                  (\x. x rpow al$i * cutoff_flat((x - (vector[l1;l2;l3]:real^3)$j) *
                                                 ((vector[h1;h2;h3]:real^3)$j - x)))):real^3^3) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`al:real^3`;
                 `\j x. cutoff_flat((x - (vector[l1;l2;l3]:real^3)$j) * ((vector[h1;h2;h3]:real^3)$j - x))`;
                 `vector[l1;l2;l3]:real^3`; `vector[h1;h2;h3]:real^3`] NS_POWER_MOMENT_DET) THEN
  BETA_TAC THEN ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= dimindex(:3)
                    ==> &0 < (vector[l1;l2;l3]:real^3)$j /\
                        (vector[l1;l2;l3]:real^3)$j < (vector[h1;h2;h3]:real^3)$j`
  ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_3; FORALL_3; VECTOR_3] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[DIMINDEX_3] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2 \/ i = 3) /\ (j = 1 \/ j = 2 \/ j = 3)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[DIMINDEX_3; ARITH_RULE `j < 3 <=> j <= 2`; FORALL_2] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_MEANFIX_BUMP_CELL THEN
    ASM_SIMP_TAC[]]);;

let NS_PF_MEANFIX_DET2 = prove
 (`!(al:real^2) l1 h1 l2 h2.
     ~(al$1 = al$2) /\ &0 < l1 /\ l1 < h1 /\ h1 < l2 /\ l2 < h2
     ==> ~(det((lambda i j. real_integral (real_interval[(vector[l1;l2]:real^2)$j,
                                                         (vector[h1;h2]:real^2)$j])
                  (\x. x rpow al$i * cutoff_flat((x - (vector[l1;l2]:real^2)$j) *
                                                 ((vector[h1;h2]:real^2)$j - x)))):real^2^2) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`al:real^2`;
                 `\j x. cutoff_flat((x - (vector[l1;l2]:real^2)$j) * ((vector[h1;h2]:real^2)$j - x))`;
                 `vector[l1;l2]:real^2`; `vector[h1;h2]:real^2`] NS_POWER_MOMENT_DET) THEN
  BETA_TAC THEN ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= dimindex(:2)
                    ==> &0 < (vector[l1;l2]:real^2)$j /\
                        (vector[l1;l2]:real^2)$j < (vector[h1;h2]:real^2)$j`
  ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[DIMINDEX_2] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[DIMINDEX_2; ARITH_RULE `j < 2 <=> j <= 1`] THEN
    REWRITE_TAC[ARITH_RULE `1 <= j /\ j <= 1 <=> j = 1`; FORALL_UNWIND_THM2] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_MEANFIX_BUMP_CELL THEN
    ASM_SIMP_TAC[]]);;

(* Support of the bump, in a form usable with MATCH_MP on an assumption.     *)
let NS_PF_MEANFIX_BUMP_SUPPORT_ALT = prove
 (`!lo hi x. ~(cutoff_flat((x - lo) * (hi - x)) = &0) ==> lo < hi ==> lo < x /\ x < hi`,
  MESON_TAC[NS_PF_MEANFIX_BUMP_SUPPORT]);;

(* ========================================================================= *)
(* Fragment f1: Lemma 8.7 (five-row rank on the reserved patch).  On the     *)
(* patch the base is G = 0, V = a x^(-1-2 lambda) (8.24); the rows of (8.25) *)
(* split into an angular block (powers 2, -2-2 lambda, -2 lambda, three      *)
(* bumps) and an axial block (powers 1, 1-2 lambda, two bumps).  Route of    *)
(* the Lean (FiveRowRank.exists_five_row_repair): bumps on disjoint cells of *)
(* (x1, x2) and the moment-matrix Lemma A.1 (NS_POWER_MOMENT_DET), instead   *)
(* of the paper's geometrically scaled copies (ordinary Vandermonde).        *)
(* Cells: d = (x2 - x1) / 7, cell k = [x1 + (2k+1) d, x1 + (2k+2) d].        *)
(* ========================================================================= *)

(* The row integrands after unfolding, put in the form f(s) times dv or gd. *)
let NS_PF_MEANFIX_ROW_FORMS = prove
 (`(!s v d. &2 * v / s * d = (&2 * v / s) * d) /\
   (!s d v g. s pow 2 * (&0 * d + v * g) = (s pow 2 * v) * g) /\
   (!s g v e. &2 * s * &0 * g - s * v * e = --(s * v) * e)`,
  REPEAT CONJ_TAC THEN REAL_ARITH_TAC);;

(* The power identities for x > 0 used by the five rows.                    *)
let NS_PF_MEANFIX_POWERS = prove
 (`!a lam x. &0 < x
    ==> x pow 2 = &1 * x rpow &2 /\
        x = &1 * x rpow &1 /\
        &2 * (a * x rpow --(&1 + &2 * lam)) / x = (&2 * a) * x rpow (--(&2) - &2 * lam) /\
        x pow 2 * (a * x rpow --(&1 + &2 * lam)) = a * x rpow (&1 - &2 * lam) /\
        --(x * (a * x rpow --(&1 + &2 * lam))) = --a * x rpow (--(&2) * lam)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_MUL_LID] THEN
  SUBGOAL_THEN `x rpow (--(&2) - &2 * lam) = x rpow --(&1 + &2 * lam) / x rpow &1 /\
                x rpow (&1 - &2 * lam) = x rpow &2 * x rpow --(&1 + &2 * lam) /\
                x rpow (--(&2) * lam) = x rpow &1 * x rpow --(&1 + &2 * lam)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_SUB; GSYM RPOW_ADD] THEN REPEAT CONJ_TAC THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN
  SUBGOAL_THEN `~(x = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_LEMMA_8_7 = prove
 (`!a lam x1 x2.
    ~(a = &0) /\ &0 < lam /\ &0 < x1 /\ x1 < x2
    ==> ?eta:num->real->real.
          (!j. smooth_map_on (:real^1) (lift o eta j o drop) /\ (!x. ~(eta j x = &0) ==> x1 < x /\ x < x2)) /\
          (!Pt Jth Jz. ?u0 u1 u2 s0 s1.
             ns_five_rows (\x. a * x rpow (--(&1 + &2 * lam))) (\x. &0)
                          (\x. u0 * eta 0 x + u1 * eta 1 x + u2 * eta 2 x) (\x. s0 * eta 3 x + s1 * eta 4 x)
                          Pt Jth Jz)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `d = (x2 - x1) / &7` THEN
  SUBGOAL_THEN `&0 < d /\ x2 = x1 + &7 * d` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `\j x. cutoff_flat((x - (x1 + &(2 * (j MOD 3) + 1) * d)) *
                                ((x1 + &(2 * (j MOD 3) + 2) * d) - x))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN REWRITE_TAC[NS_PF_MEANFIX_BUMP_SMOOTH] THEN
    SUBGOAL_THEN `j MOD 3 = 0 \/ j MOD 3 = 1 \/ j MOD 3 = 2` MP_TAC THENL
     [MP_TAC(SPECL [`j:num`; `3`] MOD_LT_EQ) THEN ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    X_GEN_TAC `x:real` THEN
    DISCH_THEN(MP_TAC o MATCH_MP NS_PF_MEANFIX_BUMP_SUPPORT_ALT) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`vector[&2; --(&2) - &2 * lam; --(&2) * lam]:real^3`;
                 `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`;
                 `x1 + &5 * d`; `x1 + &6 * d`] NS_PF_MEANFIX_DET3) THEN
  ANTS_TAC THENL [REWRITE_TAC[VECTOR_3] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `vector[&0; --Pt / (&2 * a); Jz / a]:real^3` o
             MATCH_MP NS_PF_MEANFIX_SOLVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real^3` MP_TAC) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3] THEN
  SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_3; ARITH; SUM_3; VECTOR_3] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`vector[&1; &1 - &2 * lam]:real^2`;
                 `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`] NS_PF_MEANFIX_DET2) THEN
  ANTS_TAC THENL [REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `vector[&0; --Jth / a]:real^2` o MATCH_MP NS_PF_MEANFIX_SOLVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:real^2` MP_TAC) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2; VECTOR_2] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`(u:real^3)$1`; `(u:real^3)$2`; `(u:real^3)$3`;
                        `(w:real^2)$1`; `(w:real^2)$2`] THEN
  REWRITE_TAC[ns_five_rows] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[NS_PF_MEANFIX_ROW_FORMS] THEN
  SUBGOAL_THEN `&0 < x1 + &1 * d /\ x1 + &1 * d < x1 + &2 * d /\
                &0 < x1 + &3 * d /\ x1 + &3 * d < x1 + &4 * d /\
                &0 < x1 + &5 * d /\ x1 + &5 * d < x1 + &6 * d` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\s:real. s pow 2`; `&2`; `&1`; `(u:real^3)$1`; `(u:real^3)$2`; `(u:real^3)$3`;
                   `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`;
                   `x1 + &5 * d`; `x1 + &6 * d`] NS_PF_MEANFIX_ROW3);
    MP_TAC(ISPECL [`\s:real. s`; `&1`; `&1`; `(w:real^2)$1`; `(w:real^2)$2`;
                   `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`] NS_PF_MEANFIX_ROW2);
    MP_TAC(ISPECL [`\s:real. &2 * (a * s rpow --(&1 + &2 * lam)) / s`; `--(&2) - &2 * lam`; `&2 * a`;
                   `(u:real^3)$1`; `(u:real^3)$2`; `(u:real^3)$3`;
                   `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`;
                   `x1 + &5 * d`; `x1 + &6 * d`] NS_PF_MEANFIX_ROW3);
    MP_TAC(ISPECL [`\s:real. s pow 2 * (a * s rpow --(&1 + &2 * lam))`; `&1 - &2 * lam`; `a:real`;
                   `(w:real^2)$1`; `(w:real^2)$2`;
                   `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`] NS_PF_MEANFIX_ROW2);
    MP_TAC(ISPECL [`\s:real. --(s * (a * s rpow --(&1 + &2 * lam)))`; `--(&2) * lam`; `--a:real`;
                   `(u:real^3)$1`; `(u:real^3)$2`; `(u:real^3)$3`;
                   `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`;
                   `x1 + &5 * d`; `x1 + &6 * d`] NS_PF_MEANFIX_ROW3)] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL [MESON_TAC[NS_PF_MEANFIX_POWERS]; DISCH_THEN SUBST1_TAC]) THEN
  UNDISCH_TAC `~(a = &0)` THEN CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* Fragment f2: localization in the slow variables.  For an open set U of    *)
(* slow points, a field smooth on U x R^2 agrees near each slow fibre with a *)
(* globally smooth field (a cutoff in the slow variable).  Consequences: the *)
(* torus mean is smooth on U with derivatives under the integral, and the    *)
(* torus inverse of ns_torus_inv (NS_TI_INVERSE, a global statement) holds   *)
(* on U x R^2 with the same derivative loss.                                 *)
(* ========================================================================= *)

let NS_PF_MEANFIX_OPEN_FST = prove
 (`!U:real^3->bool. open U ==> open {q:real^(3,2)finite_sum | fstcart q IN U}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

let NS_PF_MEANFIX_SMOOTH_FST = prove
 (`!(f:real^3->real^N) s. open s /\ smooth_map_on (:real^3) f
      ==> smooth_map_on s (\q:real^(3,2)finite_sum. f(fstcart q))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\q:real^(3,2)finite_sum. (f:real^3->real^N)(fstcart q)) = f o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^3)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN ASM_REWRITE_TAC[LINEAR_FSTCART]);;

(* Local equality of iterated partial derivatives on an open set.           *)
let NS_PF_MEANFIX_ITERATED_LOCAL = prove
 (`!l (f:real^M->real^N) g s x.
     open s /\ x IN s /\ (!y. y IN s ==> f y = g y)
     ==> iterated_partial l f x = iterated_partial l g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN s ==> iterated_partial l (f:real^M->real^N) y = iterated_partial l g y`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  SPEC_TAC(`l:num list`,`l:num list`) THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[iterated_partial] THEN X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_REWRITE_TAC[]);;

(* A smooth cutoff in the slow variable: 1 near x0, 0 off cball(x0, 2r).     *)
let NS_PF_MEANFIX_CHI = prove
 (`!(U:real^3->bool) x0. open U /\ x0 IN U
     ==> ?r chi. &0 < r /\ cball(x0,&2 * r) SUBSET U /\
                 smooth_map_on (:real^3) (\x. lift(chi x)) /\
                 (!x. x IN ball(x0,r) ==> chi x = &1) /\
                 (!x. ~(x IN cball(x0,&2 * r)) ==> chi x = &0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  DISCH_THEN(MP_TAC o SPEC `x0:real^3`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e / &3` THEN
  EXISTS_TAC `\x:real^3. smooth_bump (e / &3) (&2 * e / &3) (x - x0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ball(x0:real^3,e)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_CBALL; IN_BALL] THEN GEN_TAC THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `(\x:real^3. lift(smooth_bump (e / &3) (&2 * e / &3) (x - x0))) =
                  (\x. lift(smooth_bump (e / &3) (&2 * e / &3) x)) o (\x. x - x0)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^3)` THEN
    REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
      REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_ID; SMOOTH_MAP_ON_CONST];
      MATCH_MP_TAC SMOOTH_BUMP_SMOOTH THEN ASM_REAL_ARITH_TAC];
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[IN_BALL] THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_BUMP_1 THEN
    REWRITE_TAC[GSYM dist] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[IN_CBALL; REAL_NOT_LE] THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_BUMP_0 THEN
    REWRITE_TAC[GSYM dist] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REAL_ARITH_TAC]);;

(* A field smooth on U x R^2 times a slow cutoff vanishing off a closed      *)
(* subset K of U is smooth everywhere.                                      *)
let NS_PF_MEANFIX_CUTOFF_GLOBAL = prove
 (`!(U:real^3->bool) (f:real^(3,2)finite_sum->real^N) chi K.
     open U /\ smooth_map_on {q | fstcart q IN U} f /\ smooth_map_on (:real^3) (\x. lift(chi x)) /\
     closed K /\ K SUBSET U /\ (!x. ~(x IN K) ==> chi x = &0)
     ==> smooth_map_on (:real^(3,2)finite_sum) (\q. chi(fstcart q) % f q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`n:num`; `(:real^(3,2)finite_sum)`;
                 `\q:real^(3,2)finite_sum. chi(fstcart q) % (f:real^(3,2)finite_sum->real^N) q`]
    CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; SUBSET_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN
  ASM_CASES_TAC `fstcart(p:real^(3,2)finite_sum) IN U` THENL
   [EXISTS_TAC `{q:real^(3,2)finite_sum | fstcart q IN U}` THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_FST; IN_ELIM_THM] THEN
    SUBGOAL_THEN `smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN U}
                    (\q. chi(fstcart q) % (f:real^(3,2)finite_sum->real^N) q)`
     (fun th -> MESON_TAC[th; smooth_map_on]) THEN
    MP_TAC(ISPECL [`{q:real^(3,2)finite_sum | fstcart q IN U}`;
                   `\q:real^(3,2)finite_sum. lift(chi(fstcart q))`;
                   `f:real^(3,2)finite_sum->real^N`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_FST] THEN
    MP_TAC(ISPECL [`\x:real^3. lift(chi x)`; `{q:real^(3,2)finite_sum | fstcart q IN U}`]
      NS_PF_MEANFIX_SMOOTH_FST) THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_FST];
    EXISTS_TAC `{q:real^(3,2)finite_sum | fstcart q IN (:real^3) DIFF K}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MEANFIX_OPEN_FST THEN ASM_REWRITE_TAC[GSYM closed];
      REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN ASM SET_TAC[];
      MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ_OPEN THEN
      EXISTS_TAC `\q:real^(3,2)finite_sum. vec 0:real^N` THEN
      ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_FST; GSYM closed; CONTINUOUSLY_DIFFERENTIABLE_CONST] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN
      ASM_SIMP_TAC[VECTOR_MUL_LZERO]]]);;

(* Local representation: near the slow fibre of x0 in U, f agrees with the   *)
(* globally smooth chi(x) f, chi a cutoff that vanishes off U.               *)
let NS_PF_MEANFIX_LOCAL_REP = prove
 (`!(U:real^3->bool) (f:real^(3,2)finite_sum->real^N) x0.
     open U /\ smooth_map_on {q | fstcart q IN U} f /\ x0 IN U
     ==> ?r chi. &0 < r /\ ball(x0,r) SUBSET U /\
                 (!x. x IN ball(x0,r) ==> chi x = &1) /\ (!x. ~(x IN U) ==> chi x = &0) /\
                 smooth_map_on (:real^(3,2)finite_sum) (\q. chi(fstcart q) % f q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`U:real^3->bool`; `x0:real^3`] NS_PF_MEANFIX_CHI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `chi:real^3->real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`r:real`; `chi:real^3->real`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `cball(x0:real^3,&2 * r)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_BALL; IN_CBALL] THEN GEN_TAC THEN
    ASM_REAL_ARITH_TAC;
    ASM SET_TAC[];
    MATCH_MP_TAC NS_PF_MEANFIX_CUTOFF_GLOBAL THEN
    MAP_EVERY EXISTS_TAC [`U:real^3->bool`; `cball(x0:real^3,&2 * r)`] THEN
    ASM_REWRITE_TAC[CLOSED_CBALL]]);;

(* Fibres over U of a field smooth on U x R^2 are continuous.                *)
let NS_PF_MEANFIX_FIBRE_CONT = prove
 (`!(U:real^3->bool) (f:real^(3,2)finite_sum->real^N) x.
     smooth_map_on {q | fstcart q IN U} f /\ x IN U
     ==> (\y. f(pastecart x y)) continuous_on (:real^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y:real^2. (f:real^(3,2)finite_sum->real^N)(pastecart x y)) =
                f o (\y. pastecart x y)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | fstcart q IN U}` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART; IN_UNIV] THEN
    ASM_REWRITE_TAC[]]);;

(* Torus mean of a slow scalar multiple.                                     *)
let NS_PF_MEANFIX_YMEAN_CMUL_FST = prove
 (`!(f:real^(3,2)finite_sum->real^N) chi x.
     (\y. f(pastecart x y)) integrable_on interval[vec 0,vec 1] \/ chi x = &0
     ==> ns_ymean (\q. chi(fstcart q) % f q) x = chi x % ns_ymean f x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ymean; FSTCART_PASTECART] THEN STRIP_TAC THENL
   [MATCH_MP_TAC INTEGRAL_CMUL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[VECTOR_MUL_LZERO; INTEGRAL_0]]);;

let NS_PF_MEANFIX_YMEAN_EQ = prove
 (`!(f:real^(3,2)finite_sum->real^N).
     ns_ymean f = (\x. integral (interval[vec 0,vec 1]) (\y. f(pastecart x y)))`,
  REWRITE_TAC[FUN_EQ_THM; ns_ymean]);;

(* The torus mean of a field smooth on U x R^2 is smooth on U, with first   *)
(* derivatives under the integral (local form of NS_TI_FIBRE_INTEGRAL_SMOOTH).*)
let NS_PF_MEANFIX_YMEAN_LOCAL = prove
 (`!(U:real^3->bool) (f:real^(3,2)finite_sum->real^N).
     open U /\ smooth_map_on {q | fstcart q IN U} f
     ==> smooth_map_on U (ns_ymean f) /\
         (!i x. 1 <= i /\ i <= 3 /\ x IN U
                ==> partial_derivative i (ns_ymean f) x = ns_ymean (partial_derivative i f) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x0. x0 IN U
         ==> ?r. &0 < r /\ ball(x0,r) SUBSET U /\ smooth_map_on (ball(x0,r)) (ns_ymean f) /\
                 (!i. 1 <= i /\ i <= 3
                      ==> partial_derivative i (ns_ymean (f:real^(3,2)finite_sum->real^N)) x0 =
                          ns_ymean (partial_derivative i f) x0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x0:real^3` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`U:real^3->bool`; `f:real^(3,2)finite_sum->real^N`; `x0:real^3`]
      NS_PF_MEANFIX_LOCAL_REP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `chi:real^3->real` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `g = \q:real^(3,2)finite_sum. chi(fstcart q) % (f:real^(3,2)finite_sum->real^N) q` THEN
    MP_TAC(ISPEC `g:real^(3,2)finite_sum->real^N` NS_TI_FIBRE_INTEGRAL_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM NS_PF_MEANFIX_YMEAN_EQ] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!x. x IN ball(x0:real^3,r) ==> ns_ymean (f:real^(3,2)finite_sum->real^N) x = ns_ymean g x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN AP_TERM_TAC THEN
      EXPAND_TAC "g" THEN REWRITE_TAC[FUN_EQ_THM; FSTCART_PASTECART] THEN
      ASM_SIMP_TAC[VECTOR_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `!q. q IN {q:real^(3,2)finite_sum | fstcart q IN ball(x0,r)}
                      ==> (f:real^(3,2)finite_sum->real^N) q = g q`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXPAND_TAC "g" THEN ASM_SIMP_TAC[VECTOR_MUL_LID];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `ns_ymean (g:real^(3,2)finite_sum->real^N)` THEN
      REWRITE_TAC[OPEN_BALL] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `x0 IN ball(x0:real^3,r)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CENTRE_IN_BALL]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `partial_derivative i (ns_ymean (g:real^(3,2)finite_sum->real^N)) x0` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `ball(x0:real^3,r)` THEN
      ASM_REWRITE_TAC[OPEN_BALL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_ymean] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^2` THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | fstcart q IN ball(x0,r)}` THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_FST; OPEN_BALL] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[smooth_map_on] THEN X_GEN_TAC `n:num` THEN
    ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN] THEN
    X_GEN_TAC `x0:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x0:real^3`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ball(x0:real^3,r)` THEN
    ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL] THEN
    ASM_MESON_TAC[smooth_map_on];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The torus inverse is fibrewise: it depends on the slow fibre of the       *)
(* source only, and it vanishes on fibres where the source vanishes (by the  *)
(* uniqueness NS_TI_UNIQUE).                                                 *)
(* ------------------------------------------------------------------------- *)

let NS_PF_MEANFIX_TINV_FIBRE = prove
 (`!(G:real^(3,2)finite_sum->real^N) H x.
     (!y. G(pastecart x y) = H(pastecart x y))
     ==> !y. ns_tinv G (pastecart x y) = ns_tinv H (pastecart x y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_tinv; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_MEANFIX_TINV_ZERO = prove
 (`!(G:real^(3,2)finite_sum->real^N) x.
     (!y. G(pastecart x y) = vec 0) ==> !y. ns_tinv G (pastecart x y) = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_tinv; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(@u:real^2->real^N. smooth_map_on (:real^2) u /\ (!y a. ns_zvec a ==> u(y + a) = u y) /\
                        integral (interval[vec 0:real^2,vec 1]) u = vec 0 /\
                        (!y. ns_vt$1 % partial_derivative 1 u y + ns_vt$2 % partial_derivative 2 u y =
                             vec 0)) = (\y. vec 0)`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `u:real^2->real^N` THEN REWRITE_TAC[] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`u:real^2->real^N`; `\y:real^2. vec 0:real^N`; `\y:real^2. vec 0:real^N`]
      NS_TI_UNIQUE) THEN
    ASM_REWRITE_TAC[ns_ti_per; SMOOTH_MAP_ON_CONST; INTEGRAL_0; PARTIAL_DERIVATIVE_CONST;
                    VECTOR_MUL_RZERO; VECTOR_ADD_LID];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SMOOTH_MAP_ON_CONST; INTEGRAL_0; PARTIAL_DERIVATIVE_CONST;
                VECTOR_MUL_RZERO; VECTOR_ADD_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The global torus inverse (adapted from the proof of NS_TI_INVERSE of      *)
(* ns_torus_inv.ml): qualitative properties, and the derivative bound with  *)
(* the hypothesis needed by that proof only, namely four torus derivatives  *)
(* on top of the multi-index l (the mean of the source plays no role).      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_MEANFIX_TINV_GLOBAL = prove
 (`!F0:real^(3,2)finite_sum->real^N.
     smooth_map_on (:real^(3,2)finite_sum) F0 /\ ns_zper F0 /\ (!x. ns_ymean F0 x = vec 0)
     ==> smooth_map_on (:real^(3,2)finite_sum) (ns_tinv F0) /\ ns_zper (ns_tinv F0) /\
         (!x. ns_ymean (ns_tinv F0) x = vec 0) /\ (!q. ns_tdir ns_vt (ns_tinv F0) q = F0 q)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `F0:real^(3,2)finite_sum->real^N` NS_TI_TINV_SER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `F0:real^(3,2)finite_sum->real^N` NS_TI_SER_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[NS_TI_SER_ZPER] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_ymean] THEN ASM_SIMP_TAC[NS_TI_SER_MEAN];
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN
    MP_TAC(ISPEC `F0:real^(3,2)finite_sum->real^N` NS_TI_SER_EQUATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`fstcart(q:real^(3,2)finite_sum)`; `sndcart(q:real^(3,2)finite_sum)`]) THEN
    REWRITE_TAC[PASTECART_FST_SND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ns_tdir] THEN
    MP_TAC(ISPECL [`ns_ti_ser (F0:real^(3,2)finite_sum->real^N)`; `fstcart(q:real^(3,2)finite_sum)`; `1`]
      NS_TI_PD_FIBRE) THEN
    MP_TAC(ISPECL [`ns_ti_ser (F0:real^(3,2)finite_sum->real^N)`; `fstcart(q:real^(3,2)finite_sum)`; `2`]
      NS_TI_PD_FIBRE) THEN
    ASM_REWRITE_TAC[ARITH] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[PASTECART_FST_SND]]);;

let NS_PF_MEANFIX_TINV_GLOBAL_BOUND = prove
 (`!l. ALL (\i. 1 <= i /\ i <= 5) l
      ==> ?C. &0 <= C /\
              !(F0:real^(3,2)finite_sum->real^N) B p.
                smooth_map_on (:real^(3,2)finite_sum) F0 /\ ns_zper F0 /\ (!x. ns_ymean F0 x = vec 0) /\
                (!j q. (j = 1 \/ j = 2) /\ fstcart q = fstcart p
                       ==> norm(iterated_partial (APPEND (REPLICATE 4 (j + 3)) l) F0 q) <= B)
                ==> norm(iterated_partial l (ns_tinv F0) p) <= C * B`,
  GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `real_infsum (from 0) (\m. inv(&m pow 2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SERIES_POS THEN
    MAP_EVERY EXISTS_TAC [`\m:num. inv(&m pow 2)`; `from 0`] THEN
    REWRITE_TAC[REAL_SUMS_INFSUM] THEN
    SIMP_TAC[REAL_SUMMABLE_ZETA_INTEGER; LE_REFL; REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`F0:real^(3,2)finite_sum->real^N`; `B:real`;
                       `p:real^(3,2)finite_sum`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `F0:real^(3,2)finite_sum->real^N` NS_TI_TINV_SER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `F0:real^(3,2)finite_sum->real^N` NS_TI_SER_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`\m. ns_ti_tsh (iterated_partial l (F0:real^(3,2)finite_sum->real^N)) m p`;
    `\m. B * inv(&m pow 2)`; `from 0`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `real_infsum (from 0) (\m. inv(&m pow 2)) * B =
                  B * real_infsum (from 0) (\m. inv(&m pow 2))` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_MUL_SYM]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_SUMS] THEN
    MATCH_MP_TAC REAL_SERIES_LMUL THEN REWRITE_TAC[REAL_SUMS_INFSUM] THEN
    MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_TI_TSH_BOUND THEN
  ASM_SIMP_TAC[NS_TI_SMOOTH_ITERATED; NS_TI_ZPER_ITERATED] THEN
  REWRITE_TAC[GSYM ITERATED_PARTIAL_APPEND] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The torus inverse over an open set U of slow points.                      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_MEANFIX_TINV_LOCAL_REP = prove
 (`!(U:real^3->bool) (F0:real^(3,2)finite_sum->real^N) x0.
     open U /\ smooth_map_on {q | fstcart q IN U} F0 /\ ns_zper F0 /\
     (!x. x IN U ==> ns_ymean F0 x = vec 0) /\ x0 IN U
     ==> ?r G. &0 < r /\ ball(x0,r) SUBSET U /\
               smooth_map_on (:real^(3,2)finite_sum) G /\ ns_zper G /\ (!x. ns_ymean G x = vec 0) /\
               (!q. fstcart q IN ball(x0,r) ==> G q = F0 q /\ ns_tinv G q = ns_tinv F0 q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`U:real^3->bool`; `F0:real^(3,2)finite_sum->real^N`; `x0:real^3`]
    NS_PF_MEANFIX_LOCAL_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `chi:real^3->real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`r:real`; `\q:real^(3,2)finite_sum. chi(fstcart q) % (F0:real^(3,2)finite_sum->real^N) q`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ns_zper (F0:real^(3,2)finite_sum->real^N)` THEN
    REWRITE_TAC[ns_zper] THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[ns_tshift; FSTCART_PASTECART];
    X_GEN_TAC `x:real^3` THEN ASM_CASES_TAC `(x:real^3) IN U` THENL
     [MP_TAC(ISPECL [`F0:real^(3,2)finite_sum->real^N`; `chi:real^3->real`; `x:real^3`]
        NS_PF_MEANFIX_YMEAN_CMUL_FST) THEN
      ANTS_TAC THENL
       [DISJ1_TAC THEN MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN
        MATCH_MP_TAC NS_PF_MEANFIX_FIBRE_CONT THEN EXISTS_TAC `U:real^3->bool` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
      MP_TAC(ISPECL [`F0:real^(3,2)finite_sum->real^N`; `chi:real^3->real`; `x:real^3`]
        NS_PF_MEANFIX_YMEAN_CMUL_FST) THEN
      ASM_SIMP_TAC[VECTOR_MUL_LZERO]];
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[VECTOR_MUL_LID] THEN
    MP_TAC(ISPECL [`\q:real^(3,2)finite_sum. chi(fstcart q) % (F0:real^(3,2)finite_sum->real^N) q`;
                   `F0:real^(3,2)finite_sum->real^N`; `fstcart(q:real^(3,2)finite_sum)`]
      NS_PF_MEANFIX_TINV_FIBRE) THEN
    ASM_SIMP_TAC[FSTCART_PASTECART; VECTOR_MUL_LID] THEN
    DISCH_THEN(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)`) THEN
    REWRITE_TAC[PASTECART_FST_SND]]);;

let NS_PF_MEANFIX_TINV_LOCAL = prove
 (`!(U:real^3->bool) (F0:real^(3,2)finite_sum->real^N).
     open U /\ smooth_map_on {q | fstcart q IN U} F0 /\ ns_zper F0 /\
     (!x. x IN U ==> ns_ymean F0 x = vec 0)
     ==> smooth_map_on {q | fstcart q IN U} (ns_tinv F0) /\
         (!q a. fstcart q IN U /\ ns_zvec a ==> ns_tinv F0 (ns_tshift a q) = ns_tinv F0 q) /\
         (!x. x IN U ==> ns_ymean (ns_tinv F0) x = vec 0) /\
         (!q. fstcart q IN U ==> ns_tdir ns_vt (ns_tinv F0) q = F0 q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x0. x0 IN U
         ==> ?r G. &0 < r /\ ball(x0,r) SUBSET U /\
                   smooth_map_on (:real^(3,2)finite_sum) G /\ ns_zper G /\ (!x. ns_ymean G x = vec 0) /\
                   (!q. fstcart q IN ball(x0,r)
                        ==> G q = (F0:real^(3,2)finite_sum->real^N) q /\ ns_tinv G q = ns_tinv F0 q)`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_MEANFIX_TINV_LOCAL_REP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[smooth_map_on] THEN X_GEN_TAC `n:num` THEN
    ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN; NS_PF_MEANFIX_OPEN_FST] THEN
    X_GEN_TAC `q0:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REMOVE_THEN "rep" (MP_TAC o SPEC `fstcart(q0:real^(3,2)finite_sum)`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `G:real^(3,2)finite_sum->real^N`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | fstcart q IN ball(fstcart(q0:real^(3,2)finite_sum),r)}` THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_FST; OPEN_BALL; IN_ELIM_THM; CENTRE_IN_BALL] THEN
    CONJ_TAC THENL [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ_OPEN THEN
    EXISTS_TAC `ns_tinv (G:real^(3,2)finite_sum->real^N)` THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_FST; OPEN_BALL; IN_ELIM_THM] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_SUBSET THEN EXISTS_TAC `(:real^(3,2)finite_sum)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN ASM_MESON_TAC[NS_PF_MEANFIX_TINV_GLOBAL; smooth_map_on];
    MAP_EVERY X_GEN_TAC [`q:real^(3,2)finite_sum`; `a:real^2`] THEN STRIP_TAC THEN
    REMOVE_THEN "rep" (MP_TAC o SPEC `fstcart(q:real^(3,2)finite_sum)`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `G:real^(3,2)finite_sum->real^N`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `fstcart(q:real^(3,2)finite_sum) IN ball(fstcart q,r) /\
                  fstcart(ns_tshift a q) IN ball(fstcart q,r)` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ns_tshift; FSTCART_PASTECART; CENTRE_IN_BALL]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(CONJUNCT2(MATCH_MP th (ASSUME
      `fstcart(ns_tshift a (q:real^(3,2)finite_sum)) IN ball(fstcart q,r)`))) THEN
      MP_TAC(CONJUNCT2(MATCH_MP th (ASSUME `fstcart(q:real^(3,2)finite_sum) IN ball(fstcart q,r)`)))) THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPEC `G:real^(3,2)finite_sum->real^N` NS_PF_MEANFIX_TINV_GLOBAL) THEN
    ASM_REWRITE_TAC[ns_zper] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    REMOVE_THEN "rep" (MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `G:real^(3,2)finite_sum->real^N`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPEC `G:real^(3,2)finite_sum->real^N` NS_PF_MEANFIX_TINV_GLOBAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `x:real^3` th)]) THEN
    REWRITE_TAC[ns_ymean] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `y:real^2` THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (x:real^3) (y:real^2)`) THEN
    ASM_SIMP_TAC[FSTCART_PASTECART; CENTRE_IN_BALL];
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    REMOVE_THEN "rep" (MP_TAC o SPEC `fstcart(q:real^(3,2)finite_sum)`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `G:real^(3,2)finite_sum->real^N`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPEC `G:real^(3,2)finite_sum->real^N` NS_PF_MEANFIX_TINV_GLOBAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `fstcart(q:real^(3,2)finite_sum) IN ball(fstcart q,r)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CENTRE_IN_BALL]; ALL_TAC] THEN
    SUBGOAL_THEN `(F0:real^(3,2)finite_sum->real^N) q = G q` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `q:real^(3,2)finite_sum` th)]) THEN
    REWRITE_TAC[ns_tdir] THEN BINOP_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{q':real^(3,2)finite_sum | fstcart q' IN ball(fstcart(q:real^(3,2)finite_sum),r)}` THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_FST; OPEN_BALL; IN_ELIM_THM]]);;

(* The derivative bound over U: four torus derivatives on top of l, on the   *)
(* slow fibre of the point (the constant C is chosen before U and F0).       *)
let NS_PF_MEANFIX_TINV_LOCAL_BOUND = prove
 (`!l. ALL (\i. 1 <= i /\ i <= 5) l
      ==> ?C. &0 <= C /\
              !(U:real^3->bool) (F0:real^(3,2)finite_sum->real^N) B p.
                open U /\ smooth_map_on {q | fstcart q IN U} F0 /\ ns_zper F0 /\
                (!x. x IN U ==> ns_ymean F0 x = vec 0) /\ fstcart p IN U /\
                (!j q. (j = 1 \/ j = 2) /\ fstcart q = fstcart p
                       ==> norm(iterated_partial (APPEND (REPLICATE 4 (j + 3)) l) F0 q) <= B)
                ==> norm(iterated_partial l (ns_tinv F0) p) <= C * B`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_MEANFIX_TINV_GLOBAL_BOUND) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`U:real^3->bool`; `F0:real^(3,2)finite_sum->real^N`; `B:real`;
                       `p:real^(3,2)finite_sum`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`U:real^3->bool`; `F0:real^(3,2)finite_sum->real^N`; `fstcart(p:real^(3,2)finite_sum)`]
    NS_PF_MEANFIX_TINV_LOCAL_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `G:real^(3,2)finite_sum->real^N`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!q. q IN {q:real^(3,2)finite_sum | fstcart q IN ball(fstcart(p:real^(3,2)finite_sum),r)}
                    ==> (G:real^(3,2)finite_sum->real^N) q = F0 q /\ ns_tinv G q = ns_tinv F0 q`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `open {q:real^(3,2)finite_sum | fstcart q IN ball(fstcart(p:real^(3,2)finite_sum),r)}`
  ASSUME_TAC THENL [SIMP_TAC[NS_PF_MEANFIX_OPEN_FST; OPEN_BALL]; ALL_TAC] THEN
  SUBGOAL_THEN `iterated_partial l (ns_tinv (F0:real^(3,2)finite_sum->real^N)) p =
                iterated_partial l (ns_tinv G) p` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_MEANFIX_ITERATED_LOCAL THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | fstcart q IN ball(fstcart(p:real^(3,2)finite_sum),r)}` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; CENTRE_IN_BALL];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `q:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `iterated_partial (APPEND (REPLICATE 4 (j + 3)) l) (G:real^(3,2)finite_sum->real^N) q =
                iterated_partial (APPEND (REPLICATE 4 (j + 3)) l) F0 q` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_MEANFIX_ITERATED_LOCAL THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | fstcart q IN ball(fstcart(p:real^(3,2)finite_sum),r)}` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; CENTRE_IN_BALL];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fields independent of the torus variable: their partial derivatives are   *)
(* again independent of it, and their torus partials vanish.                 *)
(* ------------------------------------------------------------------------- *)

let NS_PF_MEANFIX_YINV_PD = prove
 (`!(f:real^(3,2)finite_sum->real^N) i.
     (!q a. f(ns_tshift a q) = f q)
     ==> !q a. partial_derivative i f (ns_tshift a q) = partial_derivative i f q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative; frechet_derivative] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `f':real^(3,2)finite_sum->real^N` THEN
  SUBGOAL_THEN `!w:real^2. (\z:real^(3,2)finite_sum. (f:real^(3,2)finite_sum->real^N)(z + pastecart (vec 0) w)) = f`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:real^(3,2)finite_sum` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`z:real^(3,2)finite_sum`; `w:real^2`]) THEN
    REWRITE_TAC[NS_TI_TSHIFT_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[NS_TI_TSHIFT_ADD] THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`f:real^(3,2)finite_sum->real^N`; `f':real^(3,2)finite_sum->real^N`;
                   `pastecart (vec 0:real^3) (a:real^2)`; `q:real^(3,2)finite_sum`]
      HAS_DERIVATIVE_TRANSLATION) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f:real^(3,2)finite_sum->real^N`; `f':real^(3,2)finite_sum->real^N`;
                   `pastecart (vec 0:real^3) (--a:real^2)`;
                   `q + pastecart (vec 0:real^3) (a:real^2)`] HAS_DERIVATIVE_TRANSLATION) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(q + pastecart (vec 0:real^3) (a:real^2)) + pastecart (vec 0) (--a) =
                  q:real^(3,2)finite_sum` (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[GSYM VECTOR_ADD_ASSOC; PASTECART_ADD; VECTOR_ADD_LID; VECTOR_ADD_RINV] THEN
    REWRITE_TAC[PASTECART_VEC; VECTOR_ADD_RID]]);;

let NS_PF_MEANFIX_YINV_ITERATED = prove
 (`!l (f:real^(3,2)finite_sum->real^N).
     (!q a. f(ns_tshift a q) = f q)
     ==> !q a. iterated_partial l f (ns_tshift a q) = iterated_partial l f q`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_MEANFIX_YINV_PD THEN ASM_SIMP_TAC[]);;

let NS_PF_MEANFIX_YINV_PD_ZERO = prove
 (`!(f:real^(3,2)finite_sum->real^N) q j.
     (!q a. f(ns_tshift a q) = f q) /\ f differentiable (at q) /\ 1 <= j /\ j <= 2
     ==> partial_derivative (j + 3) f q = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^(3,2)finite_sum->real^N`; `fstcart(q:real^(3,2)finite_sum)`;
                 `sndcart(q:real^(3,2)finite_sum)`] NS_TI_PD_SLOT) THEN
  ASM_REWRITE_TAC[PASTECART_FST_SND] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(\y. (f:real^(3,2)finite_sum->real^N)(pastecart (fstcart q) y)) = (\y. f q)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^2` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`q:real^(3,2)finite_sum`; `y - sndcart(q:real^(3,2)finite_sum)`]) THEN
    REWRITE_TAC[ns_tshift] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN VECTOR_ARITH_TAC;
    REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]]);;

(* Iterated partials of c (f - g) on an open set where f, g are smooth.      *)
let NS_PF_MEANFIX_ITERATED_CMUL_SUB = prove
 (`!l s c (f:real^M->real^N) g x.
     open s /\ smooth_map_on s f /\ smooth_map_on s g /\ x IN s
     ==> iterated_partial l (\y. c % (f y - g y)) x =
         c % (iterated_partial l f x - iterated_partial l g x)`,
  GEN_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN s ==> iterated_partial l (\y. c % ((f:real^M->real^N) y - g y)) y =
                                c % (iterated_partial l f y - iterated_partial l g y)`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  SPEC_TAC(`l:num list`,`l:num list`) THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[iterated_partial] THEN X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h (\y. c % (iterated_partial t (f:real^M->real^N) y - iterated_partial t g y)) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(iterated_partial t (f:real^M->real^N)) differentiable (at y) /\
                (iterated_partial t (g:real^M->real^N)) differentiable (at y)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CMUL; PARTIAL_DERIVATIVE_SUB; DIFFERENTIABLE_SUB; ETA_AX]);;

(* ========================================================================= *)
(* Fragment f3: facts about the chart domain, the shell and the band factor  *)
(* c_n = Tg^(clev n) Q_n^(1+h) of (6.6) used by Lemma 8.6, and the uniform   *)
(* constants of the weighted bounds up to a given order.                     *)
(*                                                                           *)
(* Provenance: NS_PF_MEANFIX_LINEAR_ZT, _OPEN_T, _QS_SMOOTH, _OPEN_CDOM,     *)
(* _MULTI_FINITE, _FINITE_MERGE, _WB_MONO_ARITH and _WB_UNIFORM are renamed  *)
(* copies of lemmas of ns_pf_classes.ml (named NS_PF_CLASSES_...);           *)
(* NS_PF_MEANFIX_BQ_RPOW, _GAMMA_BOUNDS, _TG and _FLOORLOG are copies of     *)
(* lemmas of ns_pf_labels.ml (named NS_PF_LABELS_...). The copies keep this  *)
(* file independent of those two files.                                      *)
(* ========================================================================= *)

let NS_PF_MEANFIX_LINEAR_ZT = prove
 (`linear (\x:real^3. vector[x$2; x$3]:real^2)`,
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT]);;

let NS_PF_MEANFIX_OPEN_T = prove
 (`open {x:real^3 | &0 < x$3}`,
  MP_TAC(ISPECL [`&0`; `3`] (INST_TYPE [`:3`,`:N`] OPEN_HALFSPACE_COMPONENT_GT)) THEN
  REWRITE_TAC[real_gt]);;

let NS_PF_MEANFIX_QS_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on {x:real^3 | &0 < x$3} (\x. lift(ns_qs h x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^3. lift(ns_qs h x)) =
    (\w:real^2. lift(ns_q h (w$1) (w$2))) o (\x:real^3. vector[x$2; x$3]:real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_qs; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
  ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S; NS_PF_MEANFIX_OPEN_T] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2];
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    REWRITE_TAC[NS_PF_MEANFIX_OPEN_T; NS_PF_MEANFIX_LINEAR_ZT]]);;

let NS_PF_MEANFIX_OPEN_CDOM = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> open(ns_cdom h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_cdom h =
    {x:real^3 | x$1 > &0} INTER
    {x:real^3 | x IN {x:real^3 | &0 < x$3} /\
                lift(ns_qs h x) IN ({y:real^1 | y$1 > inv(&4)} INTER {y:real^1 | y$1 < &4})}`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_cdom; EXTENSION; IN_INTER; IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  REWRITE_TAC[NS_PF_MEANFIX_OPEN_T] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN MATCH_MP_TAC NS_PF_MEANFIX_QS_SMOOTH THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]]);;

let NS_PF_MEANFIX_LDOM_EQ = prove
 (`!h. ns_ldom h = {q:real^(3,2)finite_sum | fstcart q IN ns_cdom h}`,
  REWRITE_TAC[ns_ldom]);;

let NS_PF_MEANFIX_OPEN_LDOM = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> open(ns_ldom h)`,
  SIMP_TAC[NS_PF_MEANFIX_LDOM_EQ; NS_PF_MEANFIX_OPEN_FST; NS_PF_MEANFIX_OPEN_CDOM]);;

(* ------------------------------------------------------------------------- *)
(* The shell: inside the lifted domain, invariant along slow fibres, weight  *)
(* nonnegative, inverse edge distance at least 1.                            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_MEANFIX_FIXED_FACTS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> &0 < ns69_h c /\ ns69_h c < &1 / &100 /\ &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_leading_profiles] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_MEANFIX_SETUP_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us. ns69_setup c g us
     ==> &0 < ns69_h c /\ ns69_h c < &1 / &100 /\ &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c /\
         4 <= ns69g_n0 g`,
  REWRITE_TAC[ns69_setup; ns_geo_base] THEN MESON_TAC[NS_PF_MEANFIX_FIXED_FACTS]);;

let NS_PF_MEANFIX_CSHELL_FIBRE = prove
 (`!(c:ns69ctx) p q. fstcart q = fstcart p
     ==> (q IN ns_cshell c <=> p IN ns_cshell c) /\ (q IN ns_ldom (ns69_h c) <=> p IN ns_ldom (ns69_h c)) /\
         ns_shelld c q = ns_shelld c p /\ ns_shellw c q = ns_shellw c p`,
  SIMP_TAC[ns_cshell; ns_shell; ns_ldom; ns_shelld; ns_shellw; IN_ELIM_THM]);;

let NS_PF_MEANFIX_CSHELL_LDOM = prove
 (`!(c:ns69ctx) p. p IN ns_cshell c ==> p IN ns_ldom (ns69_h c)`,
  SIMP_TAC[ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM]);;

let NS_PF_MEANFIX_FLATW_POS = prove
 (`!aa ab Xa Xb X. &0 <= ns_flatw aa ab Xa Xb X`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_flatw] THEN COND_CASES_TAC THEN
  REWRITE_TAC[REAL_LE_REFL; REAL_EXP_POS_LE]);;

let NS_PF_MEANFIX_SHELL_BOUNDS = prove
 (`!(c:ns69ctx) p n.
     &0 < ns69_Xa c /\ 1 <= n /\ p IN ns_cshell c
     ==> &0 <= ns_shellw c p /\ &1 <= ns_shelld c p /\ &1 <= ns_bS n /\ &1 <= ns_bS n * ns_shelld c p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_shellw; NS_PF_MEANFIX_FLATW_POS] THEN
  SUBGOAL_THEN `&1 <= ns_shelld c p` ASSUME_TAC THENL
   [REWRITE_TAC[ns_shelld] THEN MATCH_MP_TAC REAL_INV_1_LE THEN REWRITE_TAC[ns_delta] THEN
    ABBREV_TAC `X = ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < log(X / ns69_Xa c) /\ &0 < log(ns69_Xb c / X)` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bS n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_MEANFIX_BEPS_POS = prove
 (`!h n. &0 < ns_beps h n`,
  REWRITE_TAC[ns_beps; ns_bQ] THEN REPEAT GEN_TAC THEN MATCH_MP_TAC RPOW_POS_LT THEN
  SIMP_TAC[REAL_LT_INV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The factor c_n: 0 < c_n and 1 / c_n <= 16 Tg S_n for n >= 3 (whether or   *)
(* not the covering level i(n - 2) is a genuine floor-logarithm: when it is *)
(* an @-value, Q_(n-2)^(-(1+h)) < S_(n-2) instead).                          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_MEANFIX_BQ_RPOW = prove
 (`!h n. ns_bQ n rpow (--(&1 + h)) = (&2 rpow (&1 + h)) pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bQ; RPOW_INV; RPOW_NEG; REAL_INV_INV] THEN
  REWRITE_TAC[GSYM RPOW_POW] THEN
  SIMP_TAC[RPOW_RPOW; REAL_POS] THEN REWRITE_TAC[REAL_MUL_SYM]);;

let NS_PF_MEANFIX_GAMMA_BOUNDS = prove
 (`!h. &0 <= h /\ h <= &1 ==> &2 <= &2 rpow (&1 + h) /\ &2 rpow (&1 + h) <= &4`,
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow &1` THEN CONJ_TAC THENL
     [REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_LE_REFL];
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow &2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[RPOW_POW] THEN REAL_ARITH_TAC]]);;

let NS_PF_MEANFIX_TG = prove
 (`&4 <= ns_Tg /\ &1 < ns_Tg`,
  REWRITE_TAC[ns_Tg] THEN MP_TAC(SPEC `&2` SQRT_POS_LE) THEN REAL_ARITH_TAC);;

let NS_PF_MEANFIX_FLOORLOG = prove
 (`!x b. &1 <= x /\ &1 < b ==> ?i. b pow i <= x /\ x < b pow (SUC i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `x:real`] REAL_ARCH_POW) THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC)
    (SPEC `k:num` num_CASES) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[real_pow]) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[GSYM REAL_NOT_LT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

let NS_PF_MEANFIX_CFAC_INV = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 3 <= n
         ==> &0 < ns_cfac h n /\ inv(ns_cfac h n) <= &16 * ns_Tg * ns_bS n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_PF_MEANFIX_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_MEANFIX_BQ_RPOW) THEN
  MP_TAC(SPECL [`h:real`; `n - 2`] NS_PF_MEANFIX_BQ_RPOW) THEN
  MP_TAC NS_PF_MEANFIX_TG THEN
  REWRITE_TAC[ns_cfac; ns_clev; ns_ilev; ns_bS] THEN
  SPEC_TAC(`&2 rpow (&1 + h)`,`ga:real`) THEN GEN_TAC THEN
  ABBREV_TAC `i = @i. ns_Tg pow i <= ns_bQ (n - 2) rpow --(&1 + h) / &(n - 2) pow 2 /\
                      ns_bQ (n - 2) rpow --(&1 + h) / &(n - 2) pow 2 < ns_Tg pow SUC i` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ns_bQ n rpow (&1 + h) = inv(ga pow n)` SUBST1_TAC THENL
   [UNDISCH_TAC `ns_bQ n rpow --(&1 + h) = ga pow n` THEN REWRITE_TAC[RPOW_NEG] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[REAL_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ga /\ &1 <= ns_Tg pow i /\ &0 < ns_Tg pow i` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &(n - 2) pow 2 /\ &(n - 2) pow 2 <= &n pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ns_Tg pow i <= ga pow (n - 2) / &(n - 2) pow 2 /\
     ga pow (n - 2) / &(n - 2) pow 2 < ns_Tg pow SUC i) \/
    ga pow (n - 2) / &(n - 2) pow 2 < &1`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `&1 <= ga pow (n - 2) / &(n - 2) pow 2` THENL
     [DISJ1_TAC THEN EXPAND_TAC "i" THEN
      REWRITE_TAC[ASSUME `ns_bQ (n - 2) rpow --(&1 + h) = ga pow (n - 2)`] THEN
      CONV_TAC SELECT_CONV THEN MATCH_MP_TAC NS_PF_MEANFIX_FLOORLOG THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ga pow n = ga pow 2 * ga pow (n - 2)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ga pow (n - 2) /\ &0 < ga pow 2 /\ ga pow 2 <= &16` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `&16 = &4 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `G = ga pow (n - 2)` THEN ABBREV_TAC `Sm = &(n - 2) pow 2` THEN
  ABBREV_TAC `Tp = ns_Tg pow i` THEN
  SUBGOAL_THEN `G * inv Tp <= ns_Tg * Sm` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < Sm` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [UNDISCH_TAC `G / Sm < ns_Tg pow SUC i` THEN ASM_REWRITE_TAC[real_pow] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC;
      UNDISCH_TAC `G / Sm < &1` THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `&1 * Sm <= (ns_Tg * Tp) * Sm` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
         [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
          ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_LT_MUL]; ALL_TAC] THEN
  REWRITE_TAC[REAL_INV_MUL; REAL_INV_INV] THEN
  SUBGOAL_THEN `inv Tp * ga pow 2 * G = ga pow 2 * (G * inv Tp)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&16 * (ns_Tg * Sm)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_MUL; REAL_LE_INV_EQ];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many multi-indices of bounded length and uniform constants of   *)
(* the weighted bounds up to a given order (copied from ns_pf_classes.ml,   *)
(* lemmas NS_PF_CLASSES_MULTI_FINITE, _FINITE_MERGE, _WB_MONO_ARITH and     *)
(* _WB_UNIFORM, renamed).                                                    *)
(* ------------------------------------------------------------------------- *)

let NS_PF_MEANFIX_MULTI_FINITE = prove
 (`!d m. FINITE {l:num list | ALL (\i. 1 <= i /\ i <= d) l /\ LENGTH l <= m}`,
  GEN_TAC THEN INDUCT_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{[]:num list}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING; LE; LENGTH_EQ_NIL] THEN MESON_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `([]:num list) INSERT
                IMAGE (\p:num#(num list). CONS (FST p) (SND p))
                  ((1..d) CROSS {l:num list | ALL (\i. 1 <= i /\ i <= d) l /\ LENGTH l <= m})` THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_NUMSEG] THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; LENGTH; NOT_CONS_NIL; CONS_11; LE_SUC] THEN
    MESON_TAC[]]);;

let NS_PF_MEANFIX_FINITE_MERGE = prove
 (`!(P:B->real->num->bool) k.
    FINITE k /\
    (!j C C' b b'. P j C b /\ C <= C' /\ b <= b' ==> P j C' b') /\
    (!j. j IN k ==> ?C b. P j C b)
    ==> ?C b. &0 <= C /\ !j. j IN k ==> P j C b`,
  GEN_TAC THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mono") MP_TAC)) THEN
  UNDISCH_TAC `FINITE(k:B->bool)` THEN SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
    REWRITE_TAC[NOT_IN_EMPTY; REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `k:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(LABEL_TAC "ex") THEN
  REMOVE_THEN "IH" MP_TAC THEN ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "ex" (MP_TAC o SPEC `a:B`) THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_TAC `b2:num`)) THEN
  MAP_EVERY EXISTS_TAC [`max C1 C2`; `MAX b1 b2`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `j:B` THEN STRIP_TAC THENL
   [USE_THEN "mono" MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`C2:real`; `b2:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ARITH_TAC];
    USE_THEN "mono" MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`C1:real`; `b1:num`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ARITH_TAC]]);;


let NS_PF_MEANFIX_WB_MONO_ARITH = prove
 (`!C C' e t w b b'.
     &0 <= C /\ C <= C' /\ &0 <= e /\ &1 <= t /\ &0 <= w /\ b <= b'
     ==> C * e * t pow b * w <= C' * e * t pow b' * w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= t pow b /\ t pow b <= t pow b'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
                    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]);;

let NS_PF_MEANFIX_WB_UNIFORM = prove
 (`!(s:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N).
    ns_wbound s E S lg w alpha f /\
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j)
    ==> !m. ?C b. &0 <= C /\
          !l j x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m /\ x IN s j
                  ==> norm(iterated_partial l (f j) x) <=
                      C * E j rpow alpha * (S j * lg j x) pow b * w j x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dom") (LABEL_TAC "E"))) THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL
   [`\l C b. &0 <= C /\
             !j x. (x:real^M) IN s j
                   ==> norm(iterated_partial l ((f:A->real^M->real^N) j) x) <=
                       C * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b *
                       (w:A->real^M->real) j x`;
    `{l:num list | ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m}`]
   NS_PF_MEANFIX_FINITE_MERGE) THEN
  REWRITE_TAC[NS_PF_MEANFIX_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:num list`; `C:real`; `C':real`; `b:num`; `b':num`] THEN
      STRIP_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `C * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b *
        (w:A->real^M->real) j x` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_PF_MEANFIX_WB_MONO_ARITH THEN
      ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE];
      X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
      MAP_EVERY EXISTS_TAC [`abs C`; `b:num`] THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `C * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b *
        (w:A->real^M->real) j x` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_ABS_LE] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_POW_LE THEN
      USE_THEN "dom" (MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]];
    MESON_TAC[]]);;


(* ========================================================================= *)
(* Fragment f4: Lemma 8.6 (the temporal update). The source of the torus     *)
(* inverse is cut off outside ns_ldom; on fibres off the chart domain it is  *)
(* 0 and so is the inverse (uniqueness). Without the cut-off the update      *)
(* would be the @-value of ns_tinv on fibres off the chart domain and for    *)
(* bands n < n0, about which nothing is known (periodicity, mean). The       *)
(* equation (8.22), c_n N(update) = -E, is part of the statement.            *)
(* ========================================================================= *)

let NS_PF_MEANFIX_ITERATED_ZERO = prove
 (`!l. iterated_partial l (\q:real^M. vec 0:real^N) = (\q. vec 0)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[iterated_partial] THEN
  REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]);;

let NS_PF_MEANFIX_REPLICATE4 = prove
 (`!x l:num list. APPEND (REPLICATE 4 x) l = APPEND (REPLICATE 3 x) (CONS x l)`,
  REWRITE_TAC[num_CONV `4`; num_CONV `3`; num_CONV `2`; num_CONV `1`; REPLICATE; APPEND]);;

(* Four torus derivatives on top of l kill a field independent of the torus *)
(* variable (on an open set where it is smooth).                             *)
let NS_PF_MEANFIX_TORUS_TOP = prove
 (`!l (f:real^(3,2)finite_sum->real^N) s q j.
     open s /\ smooth_map_on s f /\ (!q a. f(ns_tshift a q) = f q) /\ q IN s /\ 1 <= j /\ j <= 2
     ==> iterated_partial (APPEND (REPLICATE 4 (j + 3)) l) f q = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_MEANFIX_REPLICATE4] THEN REWRITE_TAC[ITERATED_PARTIAL_APPEND] THEN
  TRANS_TAC EQ_TRANS `iterated_partial (REPLICATE 3 (j + 3)) (\q:real^(3,2)finite_sum. vec 0:real^N) q` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_MEANFIX_ITERATED_LOCAL THEN EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[iterated_partial] THEN X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_MEANFIX_YINV_PD_ZERO THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MEANFIX_YINV_ITERATED THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]];
    REWRITE_TAC[NS_PF_MEANFIX_ITERATED_ZERO]]);;

(* The torus mean composed with the slow projection is smooth on ldom.      *)
let NS_PF_MEANFIX_YMEAN_FST_SMOOTH = prove
 (`!h (E0:real^(3,2)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) E0
     ==> smooth_map_on (ns_ldom h) (\p. ns_ymean E0 (fstcart p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. ns_ymean (E0:real^(3,2)finite_sum->real^N) (fstcart p)) =
                ns_ymean E0 o fstcart` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_cdom h` THEN
  ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_MEANFIX_OPEN_CDOM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_ldom; IN_ELIM_THM];
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; LINEAR_FSTCART];
    MP_TAC(ISPECL [`ns_cdom h`; `E0:real^(3,2)finite_sum->real^N`] NS_PF_MEANFIX_YMEAN_LOCAL) THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_CDOM; GSYM NS_PF_MEANFIX_LDOM_EQ]]);;

(* Global Z^2-periodicity implies periodicity on any set of points (the      *)
(* class ns_mcls asks periodicity only on ns_ldom).                          *)
let NS_PF_MEANFIX_ZPER_LOC = prove
 (`!(f:real^(3,2)finite_sum->real^N) s.
     ns_zper f ==> !p a. p IN s /\ ns_zvec a ==> f(ns_tshift a p) = f p`,
  SIMP_TAC[ns_zper]);;

(* The cut source k (E0 - <E0>_Y) of the temporal update; E0 needs to be     *)
(* periodic on ns_ldom only.                                                 *)
let NS_PF_MEANFIX_SOURCE_LOC = prove
 (`!h (E0:real^(3,2)finite_sum->real^N) k.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) E0 /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> E0(ns_tshift a p) = E0 p)
     ==> smooth_map_on (ns_ldom h) (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0) /\
         ns_zper (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0) /\
         (!x. x IN ns_cdom h
              ==> ns_ymean (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0) x = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\p:real^(3,2)finite_sum. k % ns_yzero (E0:real^(3,2)finite_sum->real^N) p` THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM] THEN
    REWRITE_TAC[ns_yzero] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; ETA_AX; NS_PF_MEANFIX_YMEAN_FST_SMOOTH];
    REWRITE_TAC[ns_zper] THEN MAP_EVERY X_GEN_TAC
     [`p:real^(3,2)finite_sum`; `a:real^2`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `fstcart(ns_tshift a p) = fstcart(p:real^(3,2)finite_sum)` ASSUME_TAC THENL
     [REWRITE_TAC[ns_tshift; FSTCART_PASTECART]; ALL_TAC] THEN
    SUBGOAL_THEN `ns_tshift a (p:real^(3,2)finite_sum) IN ns_ldom h <=> p IN ns_ldom h`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM]; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[ns_yzero];
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN REWRITE_TAC[ns_ymean] THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[ns_yzero] THEN
    REWRITE_TAC[FSTCART_PASTECART] THEN
    SUBGOAL_THEN `(\y:real^2. (E0:real^(3,2)finite_sum->real^N)(pastecart x y)) integrable_on
                  interval[vec 0,vec 1]` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN MATCH_MP_TAC NS_PF_MEANFIX_FIBRE_CONT THEN
      EXISTS_TAC `ns_cdom h` THEN ASM_REWRITE_TAC[GSYM NS_PF_MEANFIX_LDOM_EQ];
      ALL_TAC] THEN
    ABBREV_TAC `cm = ns_ymean (E0:real^(3,2)finite_sum->real^N) x` THEN
    MP_TAC(ISPECL [`\y:real^2. (E0:real^(3,2)finite_sum->real^N)(pastecart x y) - cm`; `k:real`;
                   `interval[vec 0:real^2,vec 1]`] INTEGRAL_CMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC[INTEGRABLE_CONST];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`\y:real^2. (E0:real^(3,2)finite_sum->real^N)(pastecart x y)`; `\y:real^2. cm:real^N`;
                   `interval[vec 0:real^2,vec 1]`] INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[INTEGRABLE_CONST] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INTEGRAL_CONST; CONTENT_UNIT; VECTOR_MUL_LID] THEN
    EXPAND_TAC "cm" THEN REWRITE_TAC[ns_ymean; VECTOR_SUB_REFL; VECTOR_MUL_RZERO]]);;

(* The same for globally periodic E0.                                        *)
let NS_PF_MEANFIX_SOURCE = prove
 (`!h (E0:real^(3,2)finite_sum->real^N) k.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) E0 /\ ns_zper E0
     ==> smooth_map_on (ns_ldom h) (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0) /\
         ns_zper (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0) /\
         (!x. x IN ns_cdom h
              ==> ns_ymean (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0) x = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_MEANFIX_SOURCE_LOC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_MEANFIX_ZPER_LOC THEN ASM_REWRITE_TAC[]);;

(* The temporal update of one band: qualitative properties (E0 periodic on  *)
(* ns_ldom only).                                                            *)
let NS_PF_MEANFIX_UPDATE_TINV_LOC = prove
 (`!h (E0:real^(3,2)finite_sum->real^N) k.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) E0 /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> E0(ns_tshift a p) = E0 p)
     ==> smooth_map_on (ns_ldom h) (ns_tinv (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0)) /\
         ns_zper (ns_tinv (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0)) /\
         (!x. ns_ymean (ns_tinv (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0)) x = vec 0) /\
         (!p. p IN ns_ldom h
              ==> ns_tdir ns_vt (ns_tinv (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0)) p =
                  k % ns_yzero E0 p) /\
         (!x. (!y. E0(pastecart x y) = vec 0)
              ==> !y. ns_tinv (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0)
                        (pastecart x y) = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `E0:real^(3,2)finite_sum->real^N`; `k:real`] NS_PF_MEANFIX_SOURCE_LOC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `Fc = \p:real^(3,2)finite_sum.
                     if p IN ns_ldom h then k % ns_yzero (E0:real^(3,2)finite_sum->real^N) p else vec 0` THEN
  MP_TAC(ISPECL [`ns_cdom h`; `Fc:real^(3,2)finite_sum->real^N`] NS_PF_MEANFIX_TINV_LOCAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_CDOM; GSYM NS_PF_MEANFIX_LDOM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[GSYM NS_PF_MEANFIX_LDOM_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. ~(x IN ns_cdom h)
                    ==> !y. ns_tinv (Fc:real^(3,2)finite_sum->real^N) (pastecart x y) = vec 0`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_MEANFIX_TINV_ZERO THEN
    EXPAND_TAC "Fc" THEN ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_zper] THEN MAP_EVERY X_GEN_TAC [`q:real^(3,2)finite_sum`; `a:real^2`] THEN
    DISCH_TAC THEN ASM_CASES_TAC `fstcart(q:real^(3,2)finite_sum) IN ns_cdom h` THENL
     [ASM_MESON_TAC[];
      SUBGOAL_THEN `ns_tshift a q = pastecart (fstcart(q:real^(3,2)finite_sum)) (sndcart q + a)`
      SUBST1_TAC THENL [REWRITE_TAC[ns_tshift]; ALL_TAC] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM PASTECART_FST_SND] THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `x:real^3` THEN ASM_CASES_TAC `(x:real^3) IN ns_cdom h` THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[ns_ymean; INTEGRAL_0];
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_cdom h` ASSUME_TAC THENL
     [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom h` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "Fc" THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_MEANFIX_TINV_ZERO THEN
    X_GEN_TAC `y:real^2` THEN EXPAND_TAC "Fc" THEN
    REWRITE_TAC[ns_yzero; FSTCART_PASTECART; ns_ymean] THEN
    ASM_REWRITE_TAC[INTEGRAL_0; VECTOR_SUB_REFL; VECTOR_MUL_RZERO; COND_ID]]);;

(* The same for globally periodic E0.                                        *)
let NS_PF_MEANFIX_UPDATE_TINV = prove
 (`!h (E0:real^(3,2)finite_sum->real^N) k.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) E0 /\ ns_zper E0
     ==> smooth_map_on (ns_ldom h) (ns_tinv (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0)) /\
         ns_zper (ns_tinv (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0)) /\
         (!x. ns_ymean (ns_tinv (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0)) x = vec 0) /\
         (!p. p IN ns_ldom h
              ==> ns_tdir ns_vt (ns_tinv (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0)) p =
                  k % ns_yzero E0 p) /\
         (!x. (!y. E0(pastecart x y) = vec 0)
              ==> !y. ns_tinv (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0)
                        (pastecart x y) = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_MEANFIX_UPDATE_TINV_LOC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_MEANFIX_ZPER_LOC THEN ASM_REWRITE_TAC[]);;

(* The derivative bound of the update of one band: four torus derivatives   *)
(* of E0 on top of l, on the slow fibre (the mean of E0 drops out); E0      *)
(* periodic on ns_ldom only.                                                 *)
let NS_PF_MEANFIX_UPDATE_BOUND_LOC = prove
 (`!l. ALL (\i. 1 <= i /\ i <= 5) l
      ==> ?C. &0 <= C /\
              !h (E0:real^(3,2)finite_sum->real^N) k B p.
                &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) E0 /\
                (!p a. p IN ns_ldom h /\ ns_zvec a ==> E0(ns_tshift a p) = E0 p) /\ p IN ns_ldom h /\
                (!j q. (j = 1 \/ j = 2) /\ fstcart q = fstcart p
                       ==> norm(iterated_partial (APPEND (REPLICATE 4 (j + 3)) l) E0 q) <= B)
                ==> norm(iterated_partial l
                           (ns_tinv (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0)) p)
                    <= C * (abs k * B)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_MEANFIX_TINV_LOCAL_BOUND) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`h:real`; `E0:real^(3,2)finite_sum->real^N`; `k:real`; `B:real`;
                       `p:real^(3,2)finite_sum`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `E0:real^(3,2)finite_sum->real^N`; `k:real`] NS_PF_MEANFIX_SOURCE_LOC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `ns_cdom h` THEN
  ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_CDOM; GSYM NS_PF_MEANFIX_LDOM_EQ] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom h` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `q:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:real^(3,2)finite_sum) IN ns_ldom h` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom h` THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial (APPEND (REPLICATE 4 (j + 3)) l)
      (\p. if p IN ns_ldom h then k % ns_yzero (E0:real^(3,2)finite_sum->real^N) p else vec 0) q =
    iterated_partial (APPEND (REPLICATE 4 (j + 3)) l)
      (\p. k % (E0 p - ns_ymean E0 (fstcart p))) q`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_MEANFIX_ITERATED_LOCAL THEN EXISTS_TAC `ns_ldom h` THEN
    ASM_SIMP_TAC[ns_yzero];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`APPEND (REPLICATE 4 (j + 3)) l`; `ns_ldom h`; `k:real`;
                 `E0:real^(3,2)finite_sum->real^N`;
                 `\p:real^(3,2)finite_sum. ns_ymean (E0:real^(3,2)finite_sum->real^N) (fstcart p)`;
                 `q:real^(3,2)finite_sum`] NS_PF_MEANFIX_ITERATED_CMUL_SUB) THEN
  ASM_SIMP_TAC[NS_PF_MEANFIX_YMEAN_FST_SMOOTH] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `\p:real^(3,2)finite_sum. ns_ymean (E0:real^(3,2)finite_sum->real^N) (fstcart p)`;
                 `ns_ldom h`; `q:real^(3,2)finite_sum`; `j:num`] NS_PF_MEANFIX_TORUS_TOP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_MEANFIX_YMEAN_FST_SMOOTH] THEN
    REWRITE_TAC[ns_tshift; FSTCART_PASTECART] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[VECTOR_SUB_RZERO; NORM_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_ABS_POS] THEN ASM_MESON_TAC[]);;

(* The same for globally periodic E0.                                        *)
let NS_PF_MEANFIX_UPDATE_BOUND = prove
 (`!l. ALL (\i. 1 <= i /\ i <= 5) l
      ==> ?C. &0 <= C /\
              !h (E0:real^(3,2)finite_sum->real^N) k B p.
                &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) E0 /\ ns_zper E0 /\ p IN ns_ldom h /\
                (!j q. (j = 1 \/ j = 2) /\ fstcart q = fstcart p
                       ==> norm(iterated_partial (APPEND (REPLICATE 4 (j + 3)) l) E0 q) <= B)
                ==> norm(iterated_partial l
                           (ns_tinv (\p. if p IN ns_ldom h then k % ns_yzero E0 p else vec 0)) p)
                    <= C * (abs k * B)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_MEANFIX_UPDATE_BOUND_LOC) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "loc"))) THEN
  EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`h:real`; `E0:real^(3,2)finite_sum->real^N`; `k:real`; `B:real`;
                       `p:real^(3,2)finite_sum`] THEN
  STRIP_TAC THEN USE_THEN "loc" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_MEANFIX_ZPER_LOC THEN ASM_REWRITE_TAC[]);;

(* Multi-indices with four torus derivatives on top.                         *)
let NS_PF_MEANFIX_ALL_REPLICATE4 = prove
 (`!l j. ALL (\i. 1 <= i /\ i <= 5) l /\ (j = 1 \/ j = 2)
         ==> ALL (\i. 1 <= i /\ i <= 5) (APPEND (REPLICATE 4 (j + 3)) l) /\
             LENGTH (APPEND (REPLICATE 4 (j + 3)) l) <= LENGTH l + 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ALL_APPEND; LENGTH_APPEND; LENGTH_REPLICATE] THEN
  REWRITE_TAC[num_CONV `4`; num_CONV `3`; num_CONV `2`; num_CONV `1`; REPLICATE; ALL] THEN
  ASM_ARITH_TAC);;

(* Lemma 8.6 (the temporal update).                                          *)
let NS_LEMMA_8_6 = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (E:num->real^(3,2)finite_sum->real^1).
    ns69_setup c g us /\ ns_mcls c (ns69g_n0 g) alpha E
    ==> ns_mcls c (ns69g_n0 g) alpha
          (\n. ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                            then --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p else vec 0)) /\
        (!n x. ns69g_n0 g <= n
               ==> ns_ymean (ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                                          then --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p
                                          else vec 0)) x = vec 0) /\
        (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
               ==> ns_tdir ns_vt (ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                                               then --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p
                                               else vec 0)) p =
                   --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Ecls") (LABEL_TAC "Ewb"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_MEANFIX_SETUP_FACTS) THEN
  ABBREV_TAC `h = ns69_h c` THEN ABBREV_TAC `n0 = ns69g_n0 g` THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &2 /\ &0 <= h /\ h <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n0 <= n
        ==> smooth_map_on (ns_ldom h)
              (ns_tinv (\p. if p IN ns_ldom h then --(inv(ns_cfac h n)) % ns_yzero
                              ((E:num->real^(3,2)finite_sum->real^1) n) p else vec 0)) /\
            ns_zper (ns_tinv (\p. if p IN ns_ldom h then --(inv(ns_cfac h n)) % ns_yzero (E n) p
                                  else vec 0)) /\
            (!x. ns_ymean (ns_tinv (\p. if p IN ns_ldom h then --(inv(ns_cfac h n)) % ns_yzero (E n) p
                                        else vec 0)) x = vec 0) /\
            (!p. p IN ns_ldom h
                 ==> ns_tdir ns_vt (ns_tinv (\p. if p IN ns_ldom h
                                                 then --(inv(ns_cfac h n)) % ns_yzero (E n) p
                                                 else vec 0)) p =
                     --(inv(ns_cfac h n)) % ns_yzero (E n) p) /\
            (!x. (!y. E n (pastecart x y) = vec 0)
                 ==> !y. ns_tinv (\p. if p IN ns_ldom h then --(inv(ns_cfac h n)) % ns_yzero (E n) p
                                      else vec 0) (pastecart x y) = vec 0)`
  (LABEL_TAC "band") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_MEANFIX_UPDATE_TINV_LOC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "band" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`) o SPEC `n:num`) THEN
    USE_THEN "Ecls" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`) o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MEANFIX_ZPER_LOC THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PASTECART_FST_SND] THEN
    SUBGOAL_THEN `!y. (E:num->real^(3,2)finite_sum->real^1) n
                        (pastecart (fstcart(p:real^(3,2)finite_sum)) y) = vec 0`
    MP_TAC THENL
     [X_GEN_TAC `y:real^2` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`;
                     `pastecart (fstcart(p:real^(3,2)finite_sum)) (y:real^2)`]
        NS_PF_MEANFIX_CSHELL_FIBRE) THEN
      ASM_REWRITE_TAC[FSTCART_PASTECART] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `fstcart(p:real^(3,2)finite_sum)` o
        check (fun th -> can (term_match [] `!x:real^3. (!y:real^2. P x y) ==> Q x`) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_ACCEPT_TAC o SPEC `sndcart(p:real^(3,2)finite_sum)`)];
    REWRITE_TAC[ns_wbound; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (INST_TYPE [`:1`,`:N`] NS_PF_MEANFIX_UPDATE_BOUND_LOC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ub"))) THEN
    MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`; `ns_beps h`; `ns_bS`;
                   `\n:num. ns_shelld c`; `\n:num. ns_shellw c`; `alpha:real`;
                   `E:num->real^(3,2)finite_sum->real^1`] NS_PF_MEANFIX_WB_UNIFORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_PF_MEANFIX_BEPS_POS] THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN
      COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`; `n:num`] NS_PF_MEANFIX_SHELL_BOUNDS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(MP_TAC o SPEC `LENGTH(l:num list) + 4`) THEN
    DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eb")))) THEN
    MAP_EVERY EXISTS_TAC [`C0 * (&16 * ns_Tg) * C1`; `b1 + 1`] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`; `n:num`] NS_PF_MEANFIX_SHELL_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_MEANFIX_CFAC_INV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
    USE_THEN "Ecls" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`) o SPEC `n:num`) THEN
    ABBREV_TAC `t = ns_bS n * ns_shelld c p` THEN
    ABBREV_TAC `B = C1 * ns_beps h n rpow alpha * t pow b1 * ns_shellw c p` THEN
    SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; RPOW_POS_LT; NS_PF_MEANFIX_BEPS_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "ub" (MP_TAC o SPECL [`h:real`; `(E:num->real^(3,2)finite_sum->real^1) n`;
                                    `--(inv(ns_cfac h n))`; `B:real`; `p:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_MEANFIX_CSHELL_LDOM) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`j:num`; `q:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`; `q:real^(3,2)finite_sum`]
        NS_PF_MEANFIX_CSHELL_FIBRE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(SPECL [`l:num list`; `j:num`] NS_PF_MEANFIX_ALL_REPLICATE4) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "eb" (MP_TAC o SPECL [`APPEND (REPLICATE 4 (j + 3)) (l:num list)`; `n:num`;
                                      `q:real^(3,2)finite_sum`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    SUBGOAL_THEN `abs(--(inv(ns_cfac h n))) <= &16 * ns_Tg * t` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_INV] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&16 * ns_Tg * ns_bS n` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MP_TAC NS_PF_MEANFIX_TG THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MP_TAC NS_PF_MEANFIX_TG THEN REAL_ARITH_TAC; ALL_TAC] THEN
      EXPAND_TAC "t" THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C0 * ((&16 * ns_Tg * t) * B)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "B" THEN REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
      REWRITE_TAC[REAL_LE_REFL; REAL_ARITH
       `C0 * ((&16 * T0 * t) * C1 * e * tb * w) = (C0 * (&16 * T0) * C1) * e * (tb * t) * w`]];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

(* An alias of NS_LEMMA_8_6.                                                 *)
let NS_PF_MEANFIX_LEMMA_8_6_FIX = NS_LEMMA_8_6;;

(* ========================================================================= *)
(* Fragment f5: generic layers for Lemma 8.8.                                *)
(* (a) The five-row solution of Lemma 8.7 with an explicit coefficient       *)
(*     matrix: fixed bumps and fixed numbers m j k such that the increments *)
(*     with coefficients u j = (m j 1 P + m j 2 J_theta + m j 3 J_z) / a     *)
(*     solve the five rows for every amplitude a and every target triple     *)
(*     (the solution is linear in the targets, uniformly in a).             *)
(* (b) Rescaling R = ell x of the five rows (targets J_theta / ell^3,        *)
(*     J_z / ell^2), and locality: only the base on the bump supports        *)
(*     matters.                                                              *)
(* (c) The chart form used by Lemma 8.8: base G = 0, V = c (R / ell)^(-1-2   *)
(*     lambda) on the patch (ell x1, ell x2), increments built from the      *)
(*     bumps at R / ell (ell = sqrt q in a chart, c = q^(-A) a(eta)).        *)
(* ========================================================================= *)

let NS_PF_MEANFIX_ROWS_LINEAR = prove
 (`!lam x1 x2.
     &0 < lam /\ &0 < x1 /\ x1 < x2
     ==> ?eta:num->real->real m:num->num->real.
           (!j. smooth_map_on (:real^1) (lift o eta j o drop) /\ (!x. ~(eta j x = &0) ==> x1 < x /\ x < x2)) /\
           (!a Pt Jth Jz u.
              ~(a = &0) /\ (!j. u j = (m j 1 * Pt + m j 2 * Jth + m j 3 * Jz) / a)
              ==> ns_five_rows (\x. a * x rpow (--(&1 + &2 * lam))) (\x. &0)
                    (\x. u 0 * eta 0 x + u 1 * eta 1 x + u 2 * eta 2 x) (\x. u 3 * eta 3 x + u 4 * eta 4 x)
                    Pt Jth Jz)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `d = (x2 - x1) / &7` THEN
  SUBGOAL_THEN `&0 < d /\ x2 = x1 + &7 * d` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`vector[&2; --(&2) - &2 * lam; --(&2) * lam]:real^3`;
                 `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`;
                 `x1 + &5 * d`; `x1 + &6 * d`] NS_PF_MEANFIX_DET3) THEN
  ANTS_TAC THENL [REWRITE_TAC[VECTOR_3] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `A3 = (lambda i j. real_integral (real_interval[(vector[x1 + &1 * d; x1 + &3 * d; x1 + &5 * d]:real^3)$j,
                                                 (vector[x1 + &2 * d; x1 + &4 * d; x1 + &6 * d]:real^3)$j])
            (\x. x rpow (vector[&2; --(&2) - &2 * lam; --(&2) * lam]:real^3)$i *
                 cutoff_flat((x - (vector[x1 + &1 * d; x1 + &3 * d; x1 + &5 * d]:real^3)$j) *
                             ((vector[x1 + &2 * d; x1 + &4 * d; x1 + &6 * d]:real^3)$j - x)))):real^3^3` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`vector[&1; &1 - &2 * lam]:real^2`;
                 `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`] NS_PF_MEANFIX_DET2) THEN
  ANTS_TAC THENL [REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `A2 = (lambda i j. real_integral (real_interval[(vector[x1 + &1 * d; x1 + &3 * d]:real^2)$j,
                                                 (vector[x1 + &2 * d; x1 + &4 * d]:real^2)$j])
            (\x. x rpow (vector[&1; &1 - &2 * lam]:real^2)$i *
                 cutoff_flat((x - (vector[x1 + &1 * d; x1 + &3 * d]:real^2)$j) *
                             ((vector[x1 + &2 * d; x1 + &4 * d]:real^2)$j - x)))):real^2^2` THEN
  DISCH_TAC THEN
  ABBREV_TAC `N3 = matrix_inv(A3:real^3^3)` THEN ABBREV_TAC `N2 = matrix_inv(A2:real^2^2)` THEN
  SUBGOAL_THEN `!y:real^3. (A3:real^3^3) ** ((N3:real^3^3) ** y) = y` ASSUME_TAC THENL
   [EXPAND_TAC "N3" THEN REWRITE_TAC[MATRIX_VECTOR_MUL_ASSOC] THEN
    ASM_MESON_TAC[MATRIX_INV_RIGHT; INVERTIBLE_DET_NZ; MATRIX_VECTOR_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:real^2. (A2:real^2^2) ** ((N2:real^2^2) ** y) = y` ASSUME_TAC THENL
   [EXPAND_TAC "N2" THEN REWRITE_TAC[MATRIX_VECTOR_MUL_ASSOC] THEN
    ASM_MESON_TAC[MATRIX_INV_RIGHT; INVERTIBLE_DET_NZ; MATRIX_VECTOR_MUL_LID];
    ALL_TAC] THEN
  EXISTS_TAC `\j x. cutoff_flat((x - (x1 + &(2 * (j MOD 3) + 1) * d)) *
                                ((x1 + &(2 * (j MOD 3) + 2) * d) - x))` THEN
  EXISTS_TAC `\j k. if j < 3
                    then (if k = 1 then --((N3:real^3^3)$(j + 1)$2) / &2
                          else if k = 3 then N3$(j + 1)$3 else &0)
                    else (if k = 2 then --((N2:real^2^2)$(j - 2)$2) else &0)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN REWRITE_TAC[NS_PF_MEANFIX_BUMP_SMOOTH] THEN
    SUBGOAL_THEN `j MOD 3 = 0 \/ j MOD 3 = 1 \/ j MOD 3 = 2` MP_TAC THENL
     [MP_TAC(SPECL [`j:num`; `3`] MOD_LT_EQ) THEN ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    X_GEN_TAC `x:real` THEN
    DISCH_THEN(MP_TAC o MATCH_MP NS_PF_MEANFIX_BUMP_SUPPORT_ALT) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `Pt:real`; `Jth:real`; `Jz:real`; `u:num->real`] THEN
  STRIP_TAC THEN
  ABBREV_TAC `w3 = (N3:real^3^3) ** vector[&0; --Pt / (&2 * a); Jz / a]` THEN
  ABBREV_TAC `w2 = (N2:real^2^2) ** vector[&0; --Jth / a]` THEN
  SUBGOAL_THEN `u 0 = (w3:real^3)$1 /\ u 1 = w3$2 /\ u 2 = w3$3 /\ u 3 = (w2:real^2)$1 /\ u 4 = w2$2`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MAP_EVERY EXPAND_TAC ["w3"; "w2"] THEN
    SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_3; DIMINDEX_2; ARITH; SUM_3; SUM_2;
             VECTOR_3; VECTOR_2] THEN
    UNDISCH_TAC `~(a = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(A3:real^3^3) ** w3 = vector[&0; --Pt / (&2 * a); Jz / a] /\
                (A2:real^2^2) ** w2 = vector[&0; --Jth / a]` MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w3"; "w2"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["A3"; "A2"] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_3; DIMINDEX_2; ARITH; SUM_3; SUM_2;
           VECTOR_3; VECTOR_2] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_five_rows] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[NS_PF_MEANFIX_ROW_FORMS] THEN
  SUBGOAL_THEN `&0 < x1 + &1 * d /\ x1 + &1 * d < x1 + &2 * d /\
                &0 < x1 + &3 * d /\ x1 + &3 * d < x1 + &4 * d /\
                &0 < x1 + &5 * d /\ x1 + &5 * d < x1 + &6 * d` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\s:real. s pow 2`; `&2`; `&1`; `(w3:real^3)$1`; `(w3:real^3)$2`; `(w3:real^3)$3`;
                   `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`;
                   `x1 + &5 * d`; `x1 + &6 * d`] NS_PF_MEANFIX_ROW3);
    MP_TAC(ISPECL [`\s:real. s`; `&1`; `&1`; `(w2:real^2)$1`; `(w2:real^2)$2`;
                   `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`] NS_PF_MEANFIX_ROW2);
    MP_TAC(ISPECL [`\s:real. &2 * (a * s rpow --(&1 + &2 * lam)) / s`; `--(&2) - &2 * lam`; `&2 * a`;
                   `(w3:real^3)$1`; `(w3:real^3)$2`; `(w3:real^3)$3`;
                   `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`;
                   `x1 + &5 * d`; `x1 + &6 * d`] NS_PF_MEANFIX_ROW3);
    MP_TAC(ISPECL [`\s:real. s pow 2 * (a * s rpow --(&1 + &2 * lam))`; `&1 - &2 * lam`; `a:real`;
                   `(w2:real^2)$1`; `(w2:real^2)$2`;
                   `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`] NS_PF_MEANFIX_ROW2);
    MP_TAC(ISPECL [`\s:real. --(s * (a * s rpow --(&1 + &2 * lam)))`; `--(&2) * lam`; `--a:real`;
                   `(w3:real^3)$1`; `(w3:real^3)$2`; `(w3:real^3)$3`;
                   `x1 + &1 * d`; `x1 + &2 * d`; `x1 + &3 * d`; `x1 + &4 * d`;
                   `x1 + &5 * d`; `x1 + &6 * d`] NS_PF_MEANFIX_ROW3)] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL [MESON_TAC[NS_PF_MEANFIX_POWERS]; DISCH_THEN SUBST1_TAC]) THEN
  UNDISCH_TAC `~(a = &0)` THEN CONV_TAC REAL_FIELD);;

(* Half-line integrals of a continuous function supported in [lo, hi],      *)
(* 0 < lo, and of its rescaling R maps to Fn(R / ell).                       *)
let NS_PF_MEANFIX_HALFLINE_SCALE = prove
 (`!Fn lo hi ell.
     &0 < lo /\ lo < hi /\ &0 < ell /\ Fn real_continuous_on real_interval[lo,hi] /\
     (!x. ~(x IN real_interval[lo,hi]) ==> Fn x = &0)
     ==> (Fn has_real_integral real_integral (real_interval[lo,hi]) Fn) {s | &0 <= s} /\
         ((\R. Fn(R / ell)) has_real_integral (ell * real_integral (real_interval[lo,hi]) Fn))
           {s | &0 <= s}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Fn has_real_integral real_integral (real_interval[lo,hi]) Fn) (real_interval[lo,hi])`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_ON_SUPERSET THEN EXISTS_TAC `real_interval[lo,hi]` THEN
    ASM_REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN GEN_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fn:real->real`; `real_integral (real_interval[lo,hi]) Fn`; `lo:real`; `hi:real`;
                 `inv ell`; `&0`] HAS_REAL_INTEGRAL_AFFINITY) THEN
  ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ; REAL_ADD_RID; REAL_SUB_RZERO; REAL_INV_INV;
               REAL_ABS_INV] THEN
  SUBGOAL_THEN `abs ell = ell` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_ON_SUPERSET THEN
  EXISTS_TAC `IMAGE (\x. ell * x) (real_interval[lo,hi])` THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `R:real` THEN REWRITE_TAC[IN_IMAGE] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `R / ell` o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `\x. (Fn:real->real)(inv ell * x)` THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[real_div; REAL_MUL_SYM]]);;

(* One row under the rescaling: if H(R) = c Fn(R / ell) then the half-line   *)
(* integral of H is c ell times that of Fn.                                  *)
let NS_PF_MEANFIX_ROW_SCALE = prove
 (`!H Fn lo hi ell c.
     &0 < lo /\ lo < hi /\ &0 < ell /\ Fn real_continuous_on real_interval[lo,hi] /\
     (!x. ~(x IN real_interval[lo,hi]) ==> Fn x = &0) /\ (!R. H R = c * Fn(R / ell))
     ==> real_integral {s | &0 <= s} H = (c * ell) * real_integral {s | &0 <= s} Fn`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Fn:real->real`; `lo:real`; `hi:real`; `ell:real`] NS_PF_MEANFIX_HALFLINE_SCALE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `real_integral {s | &0 <= s} Fn = real_integral (real_interval[lo,hi]) Fn`
  SUBST1_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  SUBGOAL_THEN `H = (\R. c * (\R. (Fn:real->real)(R / ell)) R)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
  ASM_REWRITE_TAC[]);;

(* Continuity tactic for the row integrands on [lo, hi] (0 < lo).            *)
let NS_PF_MEANFIX_CONT_TAC =
  REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_DIV ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_POW) THEN
         REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_ID; REAL_CONTINUOUS_ON_CONST; ETA_AX];;

let NS_PF_MEANFIX_SCALE_IFF = prove
 (`!e x y. ~(e = &0) ==> (e * x = y <=> x = y / e)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN UNDISCH_TAC `~(e = &0)` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_DIV_LMUL]]);;

(* The five rows under the rescaling R = ell x.                              *)
let NS_PF_MEANFIX_FIVE_ROWS_SCALE = prove
 (`!V G f g ell lo hi Pt Jth Jz.
     &0 < ell /\ &0 < lo /\ lo < hi /\
     V real_continuous_on real_interval[lo,hi] /\ G real_continuous_on real_interval[lo,hi] /\
     f real_continuous_on real_interval[lo,hi] /\ g real_continuous_on real_interval[lo,hi] /\
     (!x. ~(x IN real_interval[lo,hi]) ==> f x = &0 /\ g x = &0)
     ==> (ns_five_rows (\R. V(R / ell)) (\R. G(R / ell)) (\R. f(R / ell)) (\R. g(R / ell)) Pt Jth Jz <=>
          ns_five_rows V G f g Pt (Jth / ell pow 3) (Jz / ell pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_five_rows] THEN
  SUBGOAL_THEN `~(ell = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN real_interval[lo,hi] ==> ~(x = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`\R. R pow 2 * f(R / ell)`; `\x. x pow 2 * f x`; `lo:real`; `hi:real`; `ell:real`;
                `ell pow 2`] NS_PF_MEANFIX_ROW_SCALE) THEN
  MP_TAC(SPECL [`\R. R * g(R / ell)`; `\x. x * g x`; `lo:real`; `hi:real`; `ell:real`;
                `ell:real`] NS_PF_MEANFIX_ROW_SCALE) THEN
  MP_TAC(SPECL [`\R. &2 * V(R / ell) / R * f(R / ell)`; `\x. &2 * V x / x * f x`; `lo:real`; `hi:real`;
                `ell:real`; `inv ell`] NS_PF_MEANFIX_ROW_SCALE) THEN
  MP_TAC(SPECL [`\R. R pow 2 * (G(R / ell) * f(R / ell) + V(R / ell) * g(R / ell))`;
                `\x. x pow 2 * (G x * f x + V x * g x)`; `lo:real`; `hi:real`; `ell:real`;
                `ell pow 2`] NS_PF_MEANFIX_ROW_SCALE) THEN
  MP_TAC(SPECL [`\R. &2 * R * G(R / ell) * g(R / ell) - R * V(R / ell) * f(R / ell)`;
                `\x. &2 * x * G x * g x - x * V x * f x`; `lo:real`; `hi:real`; `ell:real`;
                `ell:real`] NS_PF_MEANFIX_ROW_SCALE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [NS_PF_MEANFIX_CONT_TAC;
      ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_SUB_REFL; REAL_ADD_LID];
      X_GEN_TAC `R:real` THEN ABBREV_TAC `x = R / ell` THEN
      SUBGOAL_THEN `R = ell * x` SUBST1_TAC THENL
       [EXPAND_TAC "x" THEN ASM_SIMP_TAC[REAL_DIV_LMUL]; ALL_TAC] THEN
      REWRITE_TAC[real_div; REAL_INV_MUL] THEN
      UNDISCH_TAC `~(ell = &0)` THEN CONV_TAC REAL_FIELD];
    DISCH_THEN SUBST1_TAC]) THEN
  ASM_SIMP_TAC[REAL_MUL_LINV; REAL_MUL_LID] THEN
  SUBGOAL_THEN `~(ell pow 2 * ell = &0) /\ ~(ell * ell = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_MEANFIX_SCALE_IFF] THEN
  SUBGOAL_THEN `ell pow 3 = ell pow 2 * ell /\ ell pow 2 = ell * ell` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_LNEG]);;

(* Only the base on the supports of the increments enters the five rows.     *)
let NS_PF_MEANFIX_FIVE_ROWS_LOCAL = prove
 (`!Vb Gb Vb' Gb' f g Pt Jth Jz.
     (!s. ~(f s = &0) \/ ~(g s = &0) ==> Vb s = Vb' s /\ Gb s = Gb' s)
     ==> (ns_five_rows Vb Gb f g Pt Jth Jz <=> ns_five_rows Vb' Gb' f g Pt Jth Jz)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_five_rows] THEN
  SUBGOAL_THEN
   `(\s. &2 * Vb s / s * f s) = (\s. &2 * Vb' s / s * f s) /\
    (\s. s pow 2 * (Gb s * f s + Vb s * g s)) = (\s. s pow 2 * (Gb' s * f s + Vb' s * g s)) /\
    (\s. &2 * s * Gb s * g s - s * Vb s * f s) = (\s. &2 * s * Gb' s * g s - s * Vb' s * f s)`
  (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `s:real` THEN
  (ASM_CASES_TAC `(f:real->real) s = &0 /\ (g:real->real) s = &0` THENL
    [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST1_TAC) THEN
     REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID; REAL_SUB_REFL];
     FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN
     ASM_REWRITE_TAC[GSYM DE_MORGAN_THM] THEN
     DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[]]));;

let NS_PF_MEANFIX_SMOOTH_REAL_CONT = prove
 (`!(e:real->real) s. smooth_map_on (:real^1) (lift o e o drop) ==> e real_continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  ASM_REWRITE_TAC[]);;

(* Lemma 8.7 in the chart form used by Lemma 8.8: on the patch              *)
(* ell x1 < R < ell x2 the base is G = 0, V = c (R / ell)^(-1-2 lambda); the *)
(* increments are the fixed bumps at R / ell with coefficients linear in    *)
(* the normalized targets (P, J_theta / ell^3, J_z / ell^2), divided by c.   *)
let NS_PF_MEANFIX_FIVE_ROWS_PATCH = prove
 (`!lam x1 x2.
     &0 < lam /\ &0 < x1 /\ x1 < x2
     ==> ?eta:num->real->real m:num->num->real.
           (!j. smooth_map_on (:real^1) (lift o eta j o drop) /\ (!x. ~(eta j x = &0) ==> x1 < x /\ x < x2)) /\
           (!Vb Gb c ell Pt Jth Jz u.
              ~(c = &0) /\ &0 < ell /\
              (!R. ell * x1 < R /\ R < ell * x2
                   ==> Vb R = c * (R / ell) rpow --(&1 + &2 * lam) /\ Gb R = &0) /\
              (!j. u j = (m j 1 * Pt + m j 2 * (Jth / ell pow 3) + m j 3 * (Jz / ell pow 2)) / c)
              ==> ns_five_rows Vb Gb
                    (\R. u 0 * eta 0 (R / ell) + u 1 * eta 1 (R / ell) + u 2 * eta 2 (R / ell))
                    (\R. u 3 * eta 3 (R / ell) + u 4 * eta 4 (R / ell)) Pt Jth Jz)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lam:real`; `x1:real`; `x2:real`] NS_PF_MEANFIX_ROWS_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `eta:num->real->real` (X_CHOOSE_THEN `m:num->num->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rows")))) THEN
  MAP_EVERY EXISTS_TAC [`eta:num->real->real`; `m:num->num->real`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`Vb:real->real`; `Gb:real->real`; `c:real`; `ell:real`;
                       `Pt:real`; `Jth:real`; `Jz:real`; `u:num->real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`Vb:real->real`; `Gb:real->real`;
                 `\R. (\x. c * x rpow --(&1 + &2 * lam)) (R / ell)`; `\R. (\x:real. &0) (R / ell)`;
                 `\R. (\x. u 0 * eta 0 x + u 1 * eta 1 x + u 2 * (eta:num->real->real) 2 x) (R / ell)`;
                 `\R. (\x. u 3 * eta 3 x + u 4 * (eta:num->real->real) 4 x) (R / ell)`;
                 `Pt:real`; `Jth:real`; `Jz:real`] NS_PF_MEANFIX_FIVE_ROWS_LOCAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `R:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `?j. ~((eta:num->real->real) j (R / ell) = &0)` STRIP_ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN SIMP_TAC[REAL_MUL_RZERO; REAL_ADD_LID; DE_MORGAN_THM];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> MP_TAC(SPEC `R / ell` (CONJUNCT2(SPEC `j:num` th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN MP_TAC) THEN
    SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ; ASSUME `&0 < ell`] THEN
    REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`\x. c * x rpow --(&1 + &2 * lam)`; `\x:real. &0`;
                 `\x. u 0 * eta 0 x + u 1 * eta 1 x + u 2 * (eta:num->real->real) 2 x`;
                 `\x. u 3 * eta 3 x + u 4 * (eta:num->real->real) 4 x`;
                 `ell:real`; `x1:real`; `x2:real`; `Pt:real`; `Jth:real`; `Jz:real`]
    NS_PF_MEANFIX_FIVE_ROWS_SCALE) THEN
  SUBGOAL_THEN `!j s. ((eta:num->real->real) j) real_continuous_on s` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_MEANFIX_SMOOTH_REAL_CONT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
      REPEAT(MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC) THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN ASM_REWRITE_TAC[ETA_AX];
      X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
      SUBGOAL_THEN `!j. (eta:num->real->real) j x = &0` (fun th -> REWRITE_TAC[th]) THENL
       [X_GEN_TAC `j:num` THEN
        FIRST_ASSUM(MP_TAC o SPEC `x:real` o CONJUNCT2 o SPEC `j:num`) THEN
        ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC]];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "rows" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The base on the reserved patch in a band chart, (8.24): the similarity    *)
(* identity q(Q^D Z, Q T) = Q q(Z, T), and on m1 <= X <= m2, abs eta < 1 the *)
(* chart base has G = 0 and V = qstar^(-A) a(eta) (R / sqrt qstar)^(-1-2 lambda),  *)
(* a(eta) = 2^(1/2+lambda) cpatch / (1 + eta^2) (Prop. 5.5 patch clause and *)
(* the patch profiles of Theorem 4.6).                                       *)
(* ------------------------------------------------------------------------- *)

let NS_PF_MEANFIX_Q_SIM = prove
 (`!h Q zz tt. &0 < h /\ h < &1 / &2 /\ &0 < Q /\ &0 < tt
               ==> ns_q h (Q rpow (&1 / &2 - h) * zz) (Q * tt) = Q * ns_q h zz tt`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `zz:real`; `tt:real`] NS_Q_ROOT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q0 = ns_q h zz tt` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_Q_UNIQUE THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
  REWRITE_TAC[REAL_POW_MUL; RPOW_MUL] THEN
  SUBGOAL_THEN `(Q rpow (&1 / &2 - h)) pow 2 * Q rpow (&2 * h) = Q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE; GSYM RPOW_ADD] THEN
    SUBGOAL_THEN `(&1 / &2 - h) * &2 + &2 * h = &1` SUBST1_TAC THENL
     [REAL_ARITH_TAC; REWRITE_TAC[RPOW_POW; REAL_POW_1]];
    ALL_TAC] THEN
  UNDISCH_TAC `q0 - zz pow 2 * q0 rpow (&2 * h) = tt` THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING);;

(* The patch clauses of the fixed data.                                      *)
let NS_PF_MEANFIX_FIXED_PATCH = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> (!z. drop(sndcart z) < &1 /\
              ns69_m1 c <= ns_XX (ns69_h c) z /\ ns_XX (ns69_h c) z <= ns69_m2 c
              ==> ns69_uB c z = ns_lead_velocity (ns69_h c) (ns69_Fp c) (ns69_U c) z) /\
         (!X eta. ns69_m1 c <= X /\ X <= ns69_m2 c /\ abs eta < &1
                  ==> ns_pv (ns69_U c) X eta = &0 /\
                      ns_profE (ns69_Fp c) X eta =
                      ns69_cpatch c * inv(&1 + eta pow 2) * X rpow (--(&1 / &2 + ns69_lam c))) /\
         &0 < ns69_m1 c /\ &0 < ns69_lam c /\ &0 < ns69_h c /\ ns69_h c < &1 / &100 /\
         ns69_m1 c < ns69_m2 c /\ &0 < ns69_cpatch c`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_leading_profiles; ns_base_field; ns69_uB] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* The power bookkeeping of the patch formula.                                *)
let NS_PF_MEANFIX_PATCH_ALG = prove
 (`!Q R qs h lam cp e pv.
     &0 < Q /\ &0 < R /\ &0 < qs /\
     sqrt(&2 * (R pow 2 / (&2 * qs))) * pv = cp * e * (R pow 2 / (&2 * qs)) rpow (--(&1 / &2 + lam))
     ==> Q rpow (&1 / &2 + h) * (sqrt Q * R) * ((Q * qs) rpow --(&1 + h) * pv) =
         qs rpow (--(&1 / &2 + h)) * (&2 rpow (&1 / &2 + lam) * cp * e) *
         (R / sqrt qs) rpow (--(&1 + &2 * lam))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt qs /\ &0 < sqrt Q` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * (R pow 2 / (&2 * qs))) = R / sqrt qs` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * (R pow 2 / (&2 * qs)) = R pow 2 / qs` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < qs` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REWRITE_TAC[SQRT_DIV] THEN ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(R pow 2 / (&2 * qs)) rpow (--(&1 / &2 + lam)) =
                &2 rpow (&1 / &2 + lam) * (R / sqrt qs) rpow (--(&1 + &2 * lam))` ASSUME_TAC THENL
   [SUBGOAL_THEN `R pow 2 / (&2 * qs) = ((R / sqrt qs) rpow &2) * inv(&2)` SUBST1_TAC THENL
     [REWRITE_TAC[RPOW_POW; REAL_POW_DIV] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
      UNDISCH_TAC `&0 < qs` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[RPOW_MUL; RPOW_INV] THEN
    SUBGOAL_THEN `&0 <= R / sqrt qs` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_RPOW] THEN
    SUBGOAL_THEN `&2 * --(&1 / &2 + lam) = --(&1 + &2 * lam)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[RPOW_NEG; REAL_INV_INV] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Q rpow (&1 / &2 + h) * sqrt Q * Q rpow --(&1 + h) = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE; GSYM RPOW_ADD] THEN
    SUBGOAL_THEN `(&1 / &2 + h) + &1 / &2 + --(&1 + h) = &0` SUBST1_TAC THENL
     [REAL_ARITH_TAC; REWRITE_TAC[RPOW_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `qs rpow --(&1 + h) * sqrt qs = qs rpow (--(&1 / &2 + h))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE; GSYM RPOW_ADD] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(R / sqrt qs) * pv =
                cp * e * &2 rpow (&1 / &2 + lam) * (R / sqrt qs) rpow (--(&1 + &2 * lam))`
  MP_TAC THENL
   [UNDISCH_TAC `sqrt(&2 * (R pow 2 / (&2 * qs))) * pv =
                 cp * e * (R pow 2 / (&2 * qs)) rpow (--(&1 / &2 + lam))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_MUL] THEN
  UNDISCH_TAC `Q rpow (&1 / &2 + h) * sqrt Q * Q rpow --(&1 + h) = &1` THEN
  UNDISCH_TAC `qs rpow --(&1 + h) * sqrt qs = qs rpow (--(&1 / &2 + h))` THEN
  UNDISCH_TAC `&0 < sqrt qs` THEN UNDISCH_TAC `&0 < R` THEN
  SPEC_TAC(`Q rpow (&1 / &2 + h)`,`a1:real`) THEN SPEC_TAC(`Q rpow --(&1 + h)`,`a2:real`) THEN
  SPEC_TAC(`qs rpow --(&1 + h)`,`a3:real`) THEN SPEC_TAC(`qs rpow (--(&1 / &2 + h))`,`a4:real`) THEN
  SPEC_TAC(`&2 rpow (&1 / &2 + lam)`,`a5:real`) THEN
  SPEC_TAC(`(R / sqrt qs) rpow (--(&1 + &2 * lam))`,`a6:real`) THEN
  SPEC_TAC(`sqrt qs`,`sq:real`) THEN SPEC_TAC(`sqrt Q`,`sQ:real`) THEN
  REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD);;

(* (8.24) in a band chart.                                                    *)
let NS_PF_MEANFIX_PATCH_BASE = prove
 (`!(c:ns69ctx) n x.
     ns69_fixed c /\ x IN ns_cdom (ns69_h c) /\
     ns69_m1 c <= ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x <= ns69_m2 c /\
     abs(ns_ceta (ns69_h c) x) < &1
     ==> (ns_bchart c n x)$3 = &0 /\
         (ns_bchart c n x)$2 =
         ns_qs (ns69_h c) x rpow (--(ns_aexp (ns69_h c))) *
         (&2 rpow (&1 / &2 + ns69_lam c) * ns69_cpatch c * inv(&1 + ns_ceta (ns69_h c) x pow 2)) *
         (x$1 / sqrt(ns_qs (ns69_h c) x)) rpow (--(&1 + &2 * ns69_lam c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_MEANFIX_FIXED_PATCH) THEN
  ABBREV_TAC `h = ns69_h c` THEN
  UNDISCH_TAC `(x:real^3) IN ns_cdom h` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  ABBREV_TAC `Q = ns_bQ n` THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[ns_bQ; REAL_LT_INV_EQ] THEN
    MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &2` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `z = pastecart (vector[sqrt Q * (x:real^3)$1; &0; Q rpow (&1 / &2 - h) * x$2]:real^3)
                            (lift(&1 - Q * x$3))` THEN
  SUBGOAL_THEN `ns_bchart c n x = Q rpow (&1 / &2 + h) % ns69_uB c z` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_bchart; ns_bcyl; ns_unchart; ns_aexp; ns_dexp; VECTOR_3] THEN
    EXPAND_TAC "z" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_qq h z = Q * ns_qs h x` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    REWRITE_TAC[ns_qq; ns_qs; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP] THEN
    REWRITE_TAC[REAL_ARITH `&1 - (&1 - a) = a`] THEN MATCH_MP_TAC NS_PF_MEANFIX_Q_SIM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qs h x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_rr2 z = Q * (x:real^3)$1 pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[ns_rr2; FSTCART_PASTECART; VECTOR_3] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_XX h z = ns_Xc h x` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_XX; ns_Xc] THEN
    UNDISCH_TAC `&0 < Q` THEN UNDISCH_TAC `&0 < ns_qs h x` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns69_uB c z = ns_lead_velocity h (ns69_Fp c) (ns69_U c) z` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "z" THEN
    REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP] THEN
    SUBGOAL_THEN `&0 < Q * (x:real^3)$3` MP_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `w = ns_cyl_map z` THEN
  SUBGOAL_THEN `ns_w_q h w = Q * ns_qs h x /\ ns_w_X h w = ns_Xc h x /\
                ns_w_eta h w = ns_ceta h x` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_w_q h w = Q * ns_qs h x` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[ns_w_q; ns_cyl_map; VECTOR_3; GSYM ns_qq] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:real^3)$1 = Q * (x:real^3)$1 pow 2 /\
                  (w:real^3)$2 = Q rpow (&1 / &2 - h) * (x:real^3)$2` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[ns_cyl_map; VECTOR_3; GSYM ns_rr2] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "z" THEN REWRITE_TAC[FSTCART_PASTECART; VECTOR_3];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_w_X] THEN ASM_REWRITE_TAC[ns_Xc] THEN
      UNDISCH_TAC `&0 < Q` THEN UNDISCH_TAC `&0 < ns_qs h x` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[ns_w_eta; ns_ceta; ns_dexp] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[RPOW_MUL; RPOW_NEG] THEN
      SUBGOAL_THEN `&0 < Q rpow (&1 / &2 - h) /\ &0 < ns_qs h x rpow (&1 / &2 - h)` MP_TAC THENL
       [ASM_SIMP_TAC[RPOW_POS_LT]; CONV_TAC REAL_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pv (ns69_U c) (ns_Xc h x) (ns_ceta h x) = &0 /\
    ns_profE (ns69_Fp c) (ns_Xc h x) (ns_ceta h x) =
    ns69_cpatch c * inv(&1 + ns_ceta h x pow 2) * ns_Xc h x rpow --(&1 / &2 + ns69_lam c)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_lead_velocity; ns_axisym_field; ns_lead_al; ns_lead_be; ns_lead_ga; ns_w_prof] THEN
  ASM_REWRITE_TAC[VECTOR_MUL_COMPONENT; VECTOR_3; LIFT_DROP] THEN
  EXPAND_TAC "z" THEN REWRITE_TAC[FSTCART_PASTECART; VECTOR_3] THEN
  REWRITE_TAC[GSYM ns_pv] THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_ADD_LID; ns_aexp] THEN
  MATCH_MP_TAC NS_PF_MEANFIX_PATCH_ALG THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_profE (ns69_Fp c) (ns_Xc h x) (ns_ceta h x) =
               ns69_cpatch c * inv(&1 + ns_ceta h x pow 2) * ns_Xc h x rpow --(&1 / &2 + ns69_lam c)` THEN
  REWRITE_TAC[ns_profE; ns_Xc]);;

(* On the chart domain (T > 0) the profile variable satisfies abs eta < 1.  *)
let NS_PF_MEANFIX_CETA_LT1 = prove
 (`!h x. &0 < h /\ h < &1 / &2 /\ &0 < x$3 ==> abs(ns_ceta h x) < &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ceta; ns_qs; ns_dexp] THEN
  MP_TAC(SPECL [`h:real`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_ROOT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = ns_q h ((x:real^3)$2) (x$3)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < q rpow (&1 / &2 - h) /\ &0 < q rpow (&2 * h)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < y ==> abs y = y`; REAL_LT_LDIV_EQ; REAL_MUL_LID] THEN
  MATCH_MP_TAC(REAL_ARITH `abs a < abs b /\ &0 < b ==> abs a < b`) THEN
  ASM_REWRITE_TAC[REAL_LT_SQUARE_ABS] THEN
  SUBGOAL_THEN `(q rpow (&1 / &2 - h)) pow 2 = q / q rpow (&2 * h)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `(&1 / &2 - h) * &2 = &1 - &2 * h` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1];
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

(* Lemma 8.7 on the actual base in a band chart, at a point y = (Z, T) of the *)
(* moment domain: the five rows for the chart base velocities                *)
(* V = bchart$2, G = bchart$3 hold for the fixed bumps at R / sqrt qstar, with *)
(* coefficients linear in the normalized targets and divided by the patch    *)
(* amplitude qstar^(-A) a(eta), a(eta) = 2^(1/2+lambda) cpatch / (1 + eta^2).   *)
let NS_PF_MEANFIX_FIVE_ROWS_CHART = prove
 (`!c:ns69ctx. ns69_fixed c
    ==> ?eta:num->real->real m:num->num->real.
          (!j. smooth_map_on (:real^1) (lift o eta j o drop) /\
               (!x. ~(eta j x = &0) ==> sqrt(&2 * ns69_m1 c) < x /\ x < sqrt(&2 * ns69_m2 c))) /\
          (!n y Pt Jth Jz u.
             y IN ns_ztdom (ns69_h c) /\
             (!j. u j = (m j 1 * Pt + m j 2 * (Jth / sqrt(ns_q (ns69_h c) (y$1) (y$2)) pow 3) +
                         m j 3 * (Jz / sqrt(ns_q (ns69_h c) (y$1) (y$2)) pow 2)) /
                        (ns_q (ns69_h c) (y$1) (y$2) rpow (--(ns_aexp (ns69_h c))) *
                         (&2 rpow (&1 / &2 + ns69_lam c) * ns69_cpatch c *
                          inv(&1 + (y$1 / ns_q (ns69_h c) (y$1) (y$2) rpow ns_dexp (ns69_h c)) pow 2))))
             ==> ns_five_rows (\R. (ns_bchart c n (vector[R; y$1; y$2]))$2)
                              (\R. (ns_bchart c n (vector[R; y$1; y$2]))$3)
                              (\R. u 0 * eta 0 (R / sqrt(ns_q (ns69_h c) (y$1) (y$2))) +
                                   u 1 * eta 1 (R / sqrt(ns_q (ns69_h c) (y$1) (y$2))) +
                                   u 2 * eta 2 (R / sqrt(ns_q (ns69_h c) (y$1) (y$2))))
                              (\R. u 3 * eta 3 (R / sqrt(ns_q (ns69_h c) (y$1) (y$2))) +
                                   u 4 * eta 4 (R / sqrt(ns_q (ns69_h c) (y$1) (y$2))))
                              Pt Jth Jz)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_MEANFIX_FIXED_PATCH) THEN
  MP_TAC(SPECL [`ns69_lam c`; `sqrt(&2 * ns69_m1 c)`; `sqrt(&2 * ns69_m2 c)`]
    NS_PF_MEANFIX_FIVE_ROWS_PATCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_MONO_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `eta:num->real->real` (X_CHOOSE_THEN `m:num->num->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "patch")))) THEN
  MAP_EVERY EXISTS_TAC [`eta:num->real->real`; `m:num->num->real`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`; `Pt:real`; `Jth:real`; `Jz:real`; `u:num->real`] THEN
  REWRITE_TAC[ns_ztdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  ABBREV_TAC `h = ns69_h c` THEN ABBREV_TAC `qs = ns_q h ((y:real^2)$1) (y$2)` THEN
  SUBGOAL_THEN `&0 < qs /\ &0 < sqrt qs` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < qs` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[SQRT_POS_LT]];
    ALL_TAC] THEN
  USE_THEN "patch" MATCH_MP_TAC THEN
  EXISTS_TAC `qs rpow --(ns_aexp h) *
              (&2 rpow (&1 / &2 + ns69_lam c) * ns69_cpatch c *
               inv(&1 + ((y:real^2)$1 / qs rpow ns_dexp h) pow 2))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_INV_EQ; REAL_ARITH `&0 < &2`] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < &1 + x`) THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  X_GEN_TAC `R:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `vector[R; (y:real^2)$1; y$2]:real^3`] NS_PF_MEANFIX_PATCH_BASE) THEN
  ASM_REWRITE_TAC[ns_cdom; IN_ELIM_THM; ns_qs; VECTOR_3; ns_ceta] THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `sqrt qs * sqrt(&2 * ns69_m1 c)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `qs * &2 * ns69_m1 c < R pow 2 /\ R pow 2 < qs * &2 * ns69_m2 c` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `sqrt qs * sqrt(&2 * ns69_m1 c) < R`) THEN
    MP_TAC(ASSUME `R < sqrt qs * sqrt(&2 * ns69_m2 c)`) THEN
    REWRITE_TAC[GSYM SQRT_MUL] THEN
    SUBGOAL_THEN `R = sqrt(R pow 2)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th] THEN
                                                GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE]; ALL_TAC] THEN
    REWRITE_TAC[SQRT_MONO_LT_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ns_Xc; ns_qs; VECTOR_3] THEN
    SUBGOAL_THEN `&0 < &2 * qs` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`h:real`; `vector[R; (y:real^2)$1; y$2]:real^3`] NS_PF_MEANFIX_CETA_LT1) THEN
      ASM_REWRITE_TAC[ns_ceta; ns_qs; VECTOR_3] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC];
    SIMP_TAC[REAL_MUL_AC]]);;

