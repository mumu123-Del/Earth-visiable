(* ========================================================================= *)
(* File ns_p55_l54.ml: Lemma 5.4 of the paper (divergence-preserving         *)
(* summation) in the generic support-local form NS_LEMMA_5_4 used by the     *)
(* proof of Proposition 5.5 in ns_p55_asm.ml.                                *)
(*                                                                           *)
(* Route.  The generic core NS_PF_SUM_GENERIC of ns_pf_sum.ml                 *)
(* gives thresholds for the scales; one doubling schedule above them and     *)
(* above the lower bound b gives smoothness (R1), the divergence (R2, from    *)
(* NS_PF_SUM_CUT_DIV), the tails (R3) and the compact cut jets (R5).  The     *)
(* new part is the comparison of the slow residual (5.24): the stress        *)
(* divergence (d_r + 2/r) T_theta e_theta + (d_r + 1/r) T_z e_z is linear in  *)
(* the stresses, with coefficients x_i x_j / r^2, x_i / r^2, x_i / r, 1/r.   *)
(* These are finite sums of r-monomials c x1^a x2^b r^-(a+b+k) of weight      *)
(* k at most 1; each partial derivative raises the weight by one, so the      *)
(* m-jet of a coefficient is O(max(1, 1/r)^(m+1)) uniformly on r > 0          *)
(* (fragment f1).  Where the stresses live (X >= X0) one has r^2 = 2 q X,      *)
(* so 1/r <= C q^(-1/2): the stress part of the residual difference is        *)
(* O(q^-(m+1)/2) times the stress tails (fragment f2), which the schedule     *)
(* makes as flat as needed (R4).  Fragment f0: header and small facts.       *)
(* ========================================================================= *)

needs "src/ns_p55_base.ml";;
needs "src/ns_pf_sum.ml";;

prioritize_real();;

type_invention_error := true;;

(* The cut sum ns_p55_cutsum of Proposition 5.5 is the generic cut sum of    *)
(* ns_pf_sum.ml with its cutoff.                                             *)
let NS_P55L54_CUTSUM_EQ = prove
 (`!h (a:num->real) (Z:num->real^(3,1)finite_sum->real^N).
     ns_p55_cutsum h a Z = ns_pfs_cut h ns_pfs_chi a Z`,
  REWRITE_TAC[FUN_EQ_THM; ns_p55_cutsum; ns_pfs_cut; ns_p55_chi; ns_pfs_chi]);;

(* Monotone gains from the one-step form of the hypothesis.                 *)
let NS_P55L54_GMONO = prove
 (`!g:num->real. (!j. 1 <= j ==> &0 < g j /\ g j <= g (SUC j))
                 ==> !i j. 1 <= i /\ i <= j ==> g i <= g j`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "G") THEN GEN_TAC THEN INDUCT_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH" o check (is_imp o concl)) THEN STRIP_TAC THEN
  ASM_CASES_TAC `i = SUC j` THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(g:num->real) j` THEN CONJ_TAC THENL
   [USE_THEN "IH" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    USE_THEN "G" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC]]);;

(* The open set off the axis.                                                *)
let NS_P55L54_RPOS_OPEN = prove
 (`open {z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}`,
  MP_TAC NS_FL_OPEN_RR2_POS THEN REWRITE_TAC[ns_rr2]);;

(* |x| <= sqrt(x^2 + y^2) and |y| <= sqrt(x^2 + y^2).                       *)
let NS_P55L54_ABS_LE_R = prove
 (`!x y. abs x <= sqrt(x pow 2 + y pow 2) /\ abs y <= sqrt(x pow 2 + y pow 2)`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
  REWRITE_TAC[REAL_POW2_ABS] THEN
  MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

print_string "NS_P55L54_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: r-monomials c x1^a x2^b r^-(a+b+k), r = sqrt(x1^2 + x2^2),     *)
(* of weight k, and the class of finite sums of r-monomials of weight at most *)
(* n (inductive).  On r > 0: d_1 and d_2 map weight k to weight k + 1, d_3 and *)
(* d_4 give zero, and a member of weight n is bounded by C max(1, 1/r)^n.     *)
(* Hence the m-jet of a member is bounded by C max(1, 1/r)^(n + m).          *)
(* ========================================================================= *)

let ns_p55l54_rmon = new_definition
 `ns_p55l54_rmon c a b k (z:real^(3,1)finite_sum) =
    c * fstcart z$1 pow a * fstcart z$2 pow b *
    inv(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)) pow (a + b + k)`;;

(* 1/r is smooth off the axis.                                               *)
let NS_P55L54_INVR_SMOOTH = prove
 (`!s. open s /\ s SUBSET {z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}
       ==> smooth_map_on s
             (\z:real^(3,1)finite_sum. lift(inv(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:real^(3,1)finite_sum. x IN s ==> &0 < fstcart x$1 pow 2 + fstcart x$2 pow 2`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on s (\z:real^(3,1)finite_sum. lift(fstcart z$1 pow 2 + fstcart z$2 pow 2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_SMOOTH_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_SIM_SMOOTH_POW THEN ASM_SIMP_TAC[NS_AX_SMOOTH_LIFT_FSTCART];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on s (\z:real^(3,1)finite_sum. lift(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                   `\z:real^(3,1)finite_sum. lift(fstcart z$1 pow 2 + fstcart z$2 pow 2)`]
           SMOOTH_MAP_ON_LIFT_SQRT) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                 `\z:real^(3,1)finite_sum. lift(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2))`]
         SMOOTH_MAP_ON_LIFT_INV) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_SIMP_TAC[]);;

let NS_P55L54_RMON_SMOOTH = prove
 (`!s c a b k.
     open s /\ s SUBSET {z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}
     ==> smooth_map_on s (\z. lift(ns_p55l54_rmon c a b k z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l54_rmon] THEN
  MP_TAC(SPEC `s:real^(3,1)finite_sum->bool` NS_P55L54_INVR_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT(MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST; NS_SIM_SMOOTH_POW; NS_AX_SMOOTH_LIFT_FSTCART]);;

(* The derivative of an r-monomial along a curve (xf s, yf s).              *)
let NS_P55L54_RMON_1D = prove
 (`!c a b k (xf:real->real) (yf:real->real) xd yd s0.
     (xf has_real_derivative xd) (atreal s0) /\ (yf has_real_derivative yd) (atreal s0) /\
     &0 < xf s0 pow 2 + yf s0 pow 2
     ==> ((\s. c * xf s pow a * yf s pow b *
               inv(sqrt(xf s pow 2 + yf s pow 2)) pow (a + b + k)) has_real_derivative
          c * (&a * xf s0 pow (a - 1) * xd * yf s0 pow b *
               inv(sqrt(xf s0 pow 2 + yf s0 pow 2)) pow (a + b + k) +
               &b * xf s0 pow a * yf s0 pow (b - 1) * yd *
               inv(sqrt(xf s0 pow 2 + yf s0 pow 2)) pow (a + b + k) -
               &(a + b + k) * xf s0 pow a * yf s0 pow b * (xf s0 * xd + yf s0 * yd) *
               inv(sqrt(xf s0 pow 2 + yf s0 pow 2)) pow ((a + b + k) + 2)))
         (atreal s0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x") (CONJUNCTS_THEN2 (LABEL_TAC "y") ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `((\s. (xf:real->real) s pow 2 + (yf:real->real) s pow 2) has_real_derivative
     &2 * xf s0 pow (2 - 1) * xd + &2 * yf s0 pow (2 - 1) * yd) (atreal s0)`
  (LABEL_TAC "du") THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_POW_ATREAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. sqrt((xf:real->real) s pow 2 + (yf:real->real) s pow 2)) has_real_derivative
     inv(&2 * sqrt(xf s0 pow 2 + yf s0 pow 2)) *
     (&2 * xf s0 pow (2 - 1) * xd + &2 * yf s0 pow (2 - 1) * yd)) (atreal s0)`
  (LABEL_TAC "dr") THENL
   [MP_TAC(ISPECL [`\s. (xf:real->real) s pow 2 + (yf:real->real) s pow 2`; `sqrt`;
                   `&2 * (xf:real->real) s0 pow (2 - 1) * xd +
                    &2 * (yf:real->real) s0 pow (2 - 1) * yd`;
                   `inv(&2 * sqrt((xf:real->real) s0 pow 2 + (yf:real->real) s0 pow 2))`;
                   `s0:real`] REAL_DIFF_CHAIN_ATREAL) THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_SQRT; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(sqrt((xf:real->real) s0 pow 2 + (yf:real->real) s0 pow 2) = &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\s. sqrt((xf:real->real) s pow 2 + (yf:real->real) s pow 2)`;
     `inv(&2 * sqrt((xf:real->real) s0 pow 2 + (yf:real->real) s0 pow 2)) *
      (&2 * xf s0 pow (2 - 1) * xd + &2 * yf s0 pow (2 - 1) * yd)`;
     `s0:real`] HAS_REAL_DERIVATIVE_INV_ATREAL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dw") THEN
  USE_THEN "dw" (MP_TAC o SPEC `a + b + k:num` o MATCH_MP HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
  BETA_TAC THEN DISCH_THEN(LABEL_TAC "dz") THEN
  USE_THEN "x" (MP_TAC o SPEC `a:num` o MATCH_MP HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
  DISCH_THEN(LABEL_TAC "dX") THEN
  USE_THEN "y" (MP_TAC o SPEC `b:num` o MATCH_MP HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
  DISCH_THEN(LABEL_TAC "dY") THEN
  USE_THEN "dX" (fun tX -> USE_THEN "dY" (fun tY -> USE_THEN "dz" (fun tZ ->
    MP_TAC(BETA_RULE(SPEC `c:real` (MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL
      (NS_PF_SUM_DMUL tX (NS_PF_SUM_DMUL tY tZ)))))))) THEN
  MATCH_MP_TAC NS_PF_SUM_DERIV_EQ_IMP THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
  ABBREV_TAC `r = sqrt((xf:real->real) s0 pow 2 + (yf:real->real) s0 pow 2)` THEN
  SPEC_TAC(`a + b + k:num`,`N:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID; REAL_SUB_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[SUC_SUB1; ARITH_RULE `SUC N + 2 = N + 3`; REAL_POW_ADD] THEN
  REWRITE_TAC[real_pow] THEN
  SPEC_TAC(`inv r pow N`,`p:real`) THEN
  SPEC_TAC(`(xf:real->real) s0 pow a`,`Xa:real`) THEN
  SPEC_TAC(`(yf:real->real) s0 pow b`,`Yb:real`) THEN
  SPEC_TAC(`(xf:real->real) s0 pow (a - 1)`,`Xa1:real`) THEN
  SPEC_TAC(`(yf:real->real) s0 pow (b - 1)`,`Yb1:real`) THEN
  REPEAT GEN_TAC THEN UNDISCH_TAC `~(r = &0)` THEN CONV_TAC REAL_FIELD);;

print_string "NS_P55L54_F1A_LOADED\n";;

let NS_P55L54_POW_ADD1 = prove
 (`!(x:real) a. x pow (a + 1) = x * x pow a`,
  REWRITE_TAC[GSYM ADD1; real_pow]);;

let NS_P55L54_LINE1 = prove
 (`!(z:real^(3,1)finite_sum).
     ((\s. fstcart z$1 + s) has_real_derivative &1) (atreal (&0)) /\
     ((\s. fstcart z$2 + s) has_real_derivative &1) (atreal (&0)) /\
     ((\s:real. fstcart z$1) has_real_derivative &0) (atreal (&0)) /\
     ((\s:real. fstcart z$2) has_real_derivative &0) (atreal (&0))`,
  GEN_TAC THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_SUM_DERIV_EQ THEN EXISTS_TAC `&0 + &1` THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN
     REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; HAS_REAL_DERIVATIVE_ID];
     REAL_ARITH_TAC]));;

let NS_P55L54_RMON_DIFF = prove
 (`!c a b k (z:real^(3,1)finite_sum).
     &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
     ==> (\z. lift(ns_p55l54_rmon c a b k z)) differentiable at z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}` THEN
  ASM_SIMP_TAC[NS_P55L54_RPOS_OPEN; NS_P55L54_RMON_SMOOTH; SUBSET_REFL; IN_ELIM_THM]);;

(* d_1 of an r-monomial: two r-monomials of weight k + 1.                     *)
let NS_P55L54_RMON_PD1 = prove
 (`!c a b k (z:real^(3,1)finite_sum).
     &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
     ==> partial_derivative 1 (\z. lift(ns_p55l54_rmon c a b k z)) z =
         lift(ns_p55l54_rmon (c * &a) (a - 1) b (k + 1) z +
              ns_p55l54_rmon (--(c * &(a + b + k))) (a + 1) b (k + 1) z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN
  ASM_SIMP_TAC[NS_P55L54_RMON_DIFF] THEN
  REWRITE_TAC[LIFT_DROP; ns_p55l54_rmon] THEN
  SIMP_TAC[NS_SIM_LINE_SPACE; ARITH; REAL_ADD_RID] THEN
  MP_TAC(BETA_RULE(ISPECL [`c:real`; `a:num`; `b:num`; `k:num`;
                 `\s. fstcart(z:real^(3,1)finite_sum)$1 + s`;
                 `\s:real. fstcart(z:real^(3,1)finite_sum)$2`;
                 `&1`; `&0`; `&0`] NS_P55L54_RMON_1D)) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; NS_P55L54_LINE1] THEN
  MATCH_MP_TAC NS_PF_SUM_DERIV_EQ_IMP THEN
  REWRITE_TAC[ARITH_RULE `(a + 1) + b + k + 1 = (a + b + k) + 2`; NS_P55L54_POW_ADD1] THEN
  STRUCT_CASES_TAC(SPEC `a:num` num_CASES) THEN
  REWRITE_TAC[SUC_SUB1; ARITH_RULE `n + b + k + 1 = SUC n + b + k`] THEN
  CONV_TAC REAL_RING);;

(* d_2 of an r-monomial.                                                     *)
let NS_P55L54_RMON_PD2 = prove
 (`!c a b k (z:real^(3,1)finite_sum).
     &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
     ==> partial_derivative 2 (\z. lift(ns_p55l54_rmon c a b k z)) z =
         lift(ns_p55l54_rmon (c * &b) a (b - 1) (k + 1) z +
              ns_p55l54_rmon (--(c * &(a + b + k))) a (b + 1) (k + 1) z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN
  ASM_SIMP_TAC[NS_P55L54_RMON_DIFF] THEN
  REWRITE_TAC[LIFT_DROP; ns_p55l54_rmon] THEN
  SIMP_TAC[NS_SIM_LINE_SPACE; ARITH; REAL_ADD_RID] THEN
  MP_TAC(BETA_RULE(ISPECL [`c:real`; `a:num`; `b:num`; `k:num`;
                 `\s:real. fstcart(z:real^(3,1)finite_sum)$1`;
                 `\s. fstcart(z:real^(3,1)finite_sum)$2 + s`;
                 `&0`; `&1`; `&0`] NS_P55L54_RMON_1D)) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; NS_P55L54_LINE1] THEN
  MATCH_MP_TAC NS_PF_SUM_DERIV_EQ_IMP THEN
  REWRITE_TAC[ARITH_RULE `a + (b + 1) + k + 1 = (a + b + k) + 2`; NS_P55L54_POW_ADD1] THEN
  STRUCT_CASES_TAC(SPEC `b:num` num_CASES) THEN
  REWRITE_TAC[SUC_SUB1; ARITH_RULE `a + n + k + 1 = a + SUC n + k`] THEN
  CONV_TAC REAL_RING);;

(* d_3 and d_4 of an r-monomial vanish.                                      *)
let NS_P55L54_RMON_PD34 = prove
 (`!c a b k i (z:real^(3,1)finite_sum).
     &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2 /\ (i = 3 \/ i = 4)
     ==> partial_derivative i (\z. lift(ns_p55l54_rmon c a b k z)) z = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[GSYM LIFT_NUM] THEN
  MATCH_MP_TAC NS_SIM_PD_LINE THEN ASM_SIMP_TAC[NS_P55L54_RMON_DIFF] THEN
  REWRITE_TAC[LIFT_DROP; ns_p55l54_rmon] THEN
  SIMP_TAC[NS_SIM_LINE_SPACE; NS_SIM_LINE_TIME; ARITH; REAL_ADD_RID] THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]);;

print_string "NS_P55L54_F1B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The class of finite sums of r-monomials of weight at most n.             *)
(* ------------------------------------------------------------------------- *)

let ns_p55l54_rcls_RULES,ns_p55l54_rcls_INDUCT,ns_p55l54_rcls_CASES = new_inductive_definition
 `(!n c a b k. k <= n ==> ns_p55l54_rcls n (ns_p55l54_rmon c a b k)) /\
  (!n (f:real^(3,1)finite_sum->real) g.
      ns_p55l54_rcls n f /\ ns_p55l54_rcls n g ==> ns_p55l54_rcls n (\z. f z + g z))`;;

let NS_P55L54_RCLS_RMON = prove
 (`!n c a b k. k <= n ==> ns_p55l54_rcls n (ns_p55l54_rmon c a b k)`,
  REWRITE_TAC[ns_p55l54_rcls_RULES]);;

let NS_P55L54_RCLS_ADD = prove
 (`!n (f:real^(3,1)finite_sum->real) g.
      ns_p55l54_rcls n f /\ ns_p55l54_rcls n g ==> ns_p55l54_rcls n (\z. f z + g z)`,
  REWRITE_TAC[ns_p55l54_rcls_RULES]);;

let NS_P55L54_RCLS_MONO = prove
 (`!n (f:real^(3,1)finite_sum->real).
     ns_p55l54_rcls n f ==> !m. n <= m ==> ns_p55l54_rcls m f`,
  MATCH_MP_TAC ns_p55l54_rcls_INDUCT THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L54_RCLS_RMON THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L54_RCLS_ADD THEN ASM_MESON_TAC[]]);;

let NS_P55L54_RCLS_ZERO = prove
 (`!n. ns_p55l54_rcls n (\z:real^(3,1)finite_sum. &0)`,
  GEN_TAC THEN MP_TAC(SPECL [`n:num`; `&0`; `0`; `0`; `0`] NS_P55L54_RCLS_RMON) THEN
  REWRITE_TAC[LE_0] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; ns_p55l54_rmon; REAL_MUL_LZERO]);;

(* Smoothness and first partials of class members.                          *)
let NS_P55L54_RCLS_PD = prove
 (`!n (f:real^(3,1)finite_sum->real).
     ns_p55l54_rcls n f
     ==> smooth_map_on {z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}
                       (\z. lift(f z)) /\
         !i. 1 <= i /\ i <= 4
             ==> ?f'. ns_p55l54_rcls (n + 1) f' /\
                      !z. &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
                          ==> partial_derivative i (\z. lift(f z)) z = lift(f' z)`,
  MATCH_MP_TAC ns_p55l54_rcls_INDUCT THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `c:real`; `a:num`; `b:num`; `k:num`] THEN DISCH_TAC THEN
    SIMP_TAC[NS_P55L54_RMON_SMOOTH; NS_P55L54_RPOS_OPEN; SUBSET_REFL] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `\z. ns_p55l54_rmon (c * &a) (a - 1) b (k + 1) z +
                      ns_p55l54_rmon (--(c * &(a + b + k))) (a + 1) b (k + 1) z` THEN
      SIMP_TAC[NS_P55L54_RMON_PD1] THEN MATCH_MP_TAC NS_P55L54_RCLS_ADD THEN
      CONJ_TAC THEN REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_P55L54_RCLS_RMON THEN
      ASM_ARITH_TAC;
      EXISTS_TAC `\z. ns_p55l54_rmon (c * &b) a (b - 1) (k + 1) z +
                      ns_p55l54_rmon (--(c * &(a + b + k))) a (b + 1) (k + 1) z` THEN
      SIMP_TAC[NS_P55L54_RMON_PD2] THEN MATCH_MP_TAC NS_P55L54_RCLS_ADD THEN
      CONJ_TAC THEN REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_P55L54_RCLS_RMON THEN
      ASM_ARITH_TAC;
      EXISTS_TAC `\z:real^(3,1)finite_sum. &0` THEN
      SIMP_TAC[NS_P55L54_RMON_PD34; NS_P55L54_RCLS_ZERO; LIFT_NUM];
      EXISTS_TAC `\z:real^(3,1)finite_sum. &0` THEN
      SIMP_TAC[NS_P55L54_RMON_PD34; NS_P55L54_RCLS_ZERO; LIFT_NUM]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `f:real^(3,1)finite_sum->real`; `g:real^(3,1)finite_sum->real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "sf") (LABEL_TAC "df"))
                             (CONJUNCTS_THEN2 (LABEL_TAC "sg") (LABEL_TAC "dg"))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_SIM_SMOOTH_ADD THEN ASM_REWRITE_TAC[NS_P55L54_RPOS_OPEN]; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "df" (MP_TAC o SPEC `i:num`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':real^(3,1)finite_sum->real` STRIP_ASSUME_TAC) THEN
  USE_THEN "dg" (MP_TAC o SPEC `i:num`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':real^(3,1)finite_sum->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\z. (f':real^(3,1)finite_sum->real) z + g' z` THEN
  ASM_SIMP_TAC[NS_P55L54_RCLS_ADD; ETA_AX] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  REWRITE_TAC[LIFT_ADD] THEN
  SUBGOAL_THEN `(\z. lift((f:real^(3,1)finite_sum->real) z)) differentiable at z /\
                (\z. lift((g:real^(3,1)finite_sum->real) z)) differentiable at z`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}` THEN
    ASM_REWRITE_TAC[NS_P55L54_RPOS_OPEN; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD]);;

(* Iterated partials of class members: weight n + LENGTH l.                 *)
let NS_P55L54_RCLS_ITER = prove
 (`!l. ALL (\i. 1 <= i /\ i <= 4) l
       ==> !n (f:real^(3,1)finite_sum->real).
             ns_p55l54_rcls n f
             ==> ?f'. ns_p55l54_rcls (n + LENGTH l) f' /\
                      !z. &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
                          ==> iterated_partial l (\z. lift(f z)) z = lift(f' z)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; ADD_CLAUSES; iterated_partial] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `f:real^(3,1)finite_sum->real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `f:real^(3,1)finite_sum->real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ft:real^(3,1)finite_sum->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`n + LENGTH(t:num list)`; `ft:real^(3,1)finite_sum->real`] NS_P55L54_RCLS_PD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `h:num` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':real^(3,1)finite_sum->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f':real^(3,1)finite_sum->real` THEN CONJ_TAC THENL
   [REWRITE_TAC[LENGTH; ARITH_RULE `n + SUC m = (n + m) + 1`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  REWRITE_TAC[iterated_partial] THEN
  TRANS_TAC EQ_TRANS `partial_derivative h (\z. lift((ft:real^(3,1)finite_sum->real) z)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}` THEN
    ASM_SIMP_TAC[NS_P55L54_RPOS_OPEN; IN_ELIM_THM];
    ASM_SIMP_TAC[]]);;

(* The bound |c x1^a x2^b r^-(a+b+k)| <= |c| max(1, 1/r)^n for k <= n.        *)
let NS_P55L54_RMON_BOUND = prove
 (`!c a b k n (z:real^(3,1)finite_sum).
     k <= n /\ &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
     ==> abs(ns_p55l54_rmon c a b k z) <=
         abs c * max (&1) (inv(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2))) pow n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l54_rmon] THEN
  MP_TAC(SPECL [`fstcart(z:real^(3,1)finite_sum)$1`; `fstcart(z:real^(3,1)finite_sum)$2`]
         NS_P55L54_ABS_LE_R) THEN
  ABBREV_TAC `r = sqrt(fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2)` THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`fstcart(z:real^(3,1)finite_sum)$1`,`x:real`) THEN
  SPEC_TAC(`fstcart(z:real^(3,1)finite_sum)$2`,`y:real`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < inv r` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
  SUBGOAL_THEN `abs(inv r) = inv r` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_REFL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  REWRITE_TAC[REAL_POW_ADD] THEN
  SUBGOAL_THEN `abs x pow a * inv r pow a <= &1 /\ abs y pow b * inv r pow b <= &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP REAL_MUL_RINV (MATCH_MP REAL_LT_IMP_NZ
      (ASSUME `&0 < r`)))] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv r pow k <= max (&1) (inv r) pow n` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `max (&1) (inv r) pow k` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs x pow a /\ &0 <= abs y pow b /\ &0 <= inv r pow a /\
                &0 <= inv r pow b /\ &0 <= inv r pow k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(abs x pow a * inv r pow a) * (abs y pow b * inv r pow b) * inv r pow k` THEN
  CONJ_TAC THENL [MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= b`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS]);;

(* The bound |f| <= C max(1, 1/r)^n for class members.                     *)
let NS_P55L54_RCLS_BOUND = prove
 (`!n (f:real^(3,1)finite_sum->real).
     ns_p55l54_rcls n f
     ==> ?C. &0 <= C /\
             !z. &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
                 ==> abs(f z) <=
                     C * max (&1) (inv(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2))) pow n`,
  MATCH_MP_TAC ns_p55l54_rcls_INDUCT THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `c:real`; `a:num`; `b:num`; `k:num`] THEN DISCH_TAC THEN
    EXISTS_TAC `abs c` THEN ASM_SIMP_TAC[REAL_ABS_POS; NS_P55L54_RMON_BOUND];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `f:real^(3,1)finite_sum->real`; `g:real^(3,1)finite_sum->real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `C1:real` STRIP_ASSUME_TAC)
                             (X_CHOOSE_THEN `C2:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `C1 + C2:real` THEN ASM_SIMP_TAC[REAL_LE_ADD] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(REAL_ARITH `abs a <= x /\ abs b <= y ==> abs(a + b) <= x + y`) THEN
  ASM_SIMP_TAC[]);;

(* Pointwise jets of class members: C max(1, 1/r)^(n + m) up to order m.    *)
let NS_P55L54_RCLS_JET = prove
 (`!n (f:real^(3,1)finite_sum->real) m.
     ns_p55l54_rcls n f
     ==> ?C. &0 <= C /\
             !z. &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
                 ==> ns_jet_bound m {z} (\z. lift(f z))
                       (C * max (&1) (inv(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)))
                            pow (n + m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. LENGTH l <= m /\ ALL (\i. 1 <= i /\ i <= 4) l
        ==> ?C. !z. &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
                    ==> norm(iterated_partial l (\z. lift((f:real^(3,1)finite_sum->real) z)) z) <=
                        C * max (&1) (inv(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)))
                            pow (n + m)`
  MP_TAC THENL
   [X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
    MP_TAC(SPEC `l:num list` NS_P55L54_RCLS_ITER) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `f:real^(3,1)finite_sum->real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `fl:real^(3,1)finite_sum->real` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`n + LENGTH(l:num list)`; `fl:real^(3,1)finite_sum->real`]
           NS_P55L54_RCLS_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `C:real` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NORM_LIFT] THEN
    TRANS_TAC REAL_LE_TRANS
     `C * max (&1) (inv(sqrt(fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2)))
          pow (n + LENGTH(l:num list))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cf:(num)list->real` (LABEL_TAC "B")) THEN
  MP_TAC(ISPECL [`Cf:(num)list->real`; `4`; `m:num`] NS_PF_SUM_LISTS_MAX) THEN
  DISCH_THEN(X_CHOOSE_THEN `E:real` (LABEL_TAC "E")) THEN
  EXISTS_TAC `abs E` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `y:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `(Cf:(num)list->real) l *
    max (&1) (inv(sqrt(fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2))) pow (n + m)` THEN
  CONJ_TAC THENL
   [USE_THEN "B" (MP_TAC o SPEC `l:num list`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [USE_THEN "E" (MP_TAC o SPEC `l:num list`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC]]);;

print_string "NS_P55L54_F1C_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the stress divergence of (5.24) off the axis.  It is a sum   *)
(* of nine products (r-monomial of weight at most 1) times (a first partial *)
(* or the value of a stress) times a basis vector, so its m-jet at a point  *)
(* with r > 0 is bounded by C max(1, 1/r)^(m+1) times the (m+1)-jets of the *)
(* stresses (NS_P55L54_SDIV_JET).  Also: smoothness where the stresses       *)
(* vanish near the axis, locality, and linearity.                            *)
(* ========================================================================= *)

(* The nine-term expansion.                                                  *)
let NS_P55L54_SDIV_EXPAND = prove
 (`!(Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1) z.
     &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
     ==> ns_stress_div Tt Tw z =
         drop(lift(ns_p55l54_rmon (&1) 1 1 0 z)) %
           (drop(partial_derivative 1 Tt z) % basis 1) +
         drop(lift(ns_p55l54_rmon (&1) 0 2 0 z)) %
           (drop(partial_derivative 2 Tt z) % basis 1) +
         drop(lift(ns_p55l54_rmon (&2) 0 1 1 z)) % (drop(Tt z) % basis 1) +
         drop(lift(ns_p55l54_rmon (--(&1)) 2 0 0 z)) %
           (drop(partial_derivative 1 Tt z) % basis 2) +
         drop(lift(ns_p55l54_rmon (--(&1)) 1 1 0 z)) %
           (drop(partial_derivative 2 Tt z) % basis 2) +
         drop(lift(ns_p55l54_rmon (--(&2)) 1 0 1 z)) % (drop(Tt z) % basis 2) +
         drop(lift(ns_p55l54_rmon (--(&1)) 1 0 0 z)) %
           (drop(partial_derivative 1 Tw z) % basis 3) +
         drop(lift(ns_p55l54_rmon (--(&1)) 0 1 0 z)) %
           (drop(partial_derivative 2 Tw z) % basis 3) +
         drop(lift(ns_p55l54_rmon (--(&1)) 0 0 1 z)) % (drop(Tw z) % basis 3)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_stress_div; ns_radial_d; ns_p55l54_rmon; LIFT_DROP] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
           VECTOR_SUB_COMPONENT; VECTOR_NEG_COMPONENT; BASIS_COMPONENT; VECTOR_3; ARITH] THEN
  SUBGOAL_THEN `~(sqrt(fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2) = &0)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`sqrt(fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2)`,`r:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  UNDISCH_TAC `~(r = &0)` THEN CONV_TAC REAL_FIELD);;

(* One term: smoothness and the Leibniz jet bound.                           *)
let NS_P55L54_TERM_SMOOTH = prove
 (`!s c a b k (S:real^(3,1)finite_sum->real^1) i.
     open s /\
     s SUBSET {z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2} /\
     smooth_map_on s S
     ==> smooth_map_on s
           (\z. drop(lift(ns_p55l54_rmon c a b k z)) % (drop(S z) % (basis i:real^3)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
  ASM_SIMP_TAC[NS_P55L54_RMON_SMOOTH] THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; ETA_AX]);;

let NS_P55L54_TERM_JET = prove
 (`!m s (c:real^(3,1)finite_sum->real) (S:real^(3,1)finite_sum->real^1) i z A E.
     open s /\ z IN s /\ smooth_map_on s (\z. lift(c z)) /\ smooth_map_on s S /\
     1 <= i /\ i <= 3 /\
     ns_jet_bound m {z} (\z. lift(c z)) A /\ ns_jet_bound m {z} S E
     ==> ns_jet_bound m {z} (\z. drop(lift(c z)) % (drop(S z) % (basis i:real^3)))
                      (&2 pow m * A * E)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SUM_JET_MUL_SUB THEN
  EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_REWRITE_TAC[SING_SUBSET] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `s:real^(3,1)finite_sum->bool`; `{z:real^(3,1)finite_sum}`;
                 `S:real^(3,1)finite_sum->real^1`; `\v:real^1. drop v % (basis i:real^3)`;
                 `&1`; `E:real`] NS_PF_SUM_JET_LINEAR_SUB) THEN
  REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[SING_SUBSET; REAL_POS] THEN CONJ_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    GEN_TAC THEN REWRITE_TAC[NORM_MUL] THEN
    ASM_SIMP_TAC[NORM_BASIS; DIMINDEX_3; GSYM NORM_1; REAL_MUL_RID; REAL_LE_REFL]]);;

(* Smoothness of the stress divergence off the axis.                         *)
let NS_P55L54_SDIV_SMOOTH_POS = prove
 (`!s (Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1).
     open s /\
     s SUBSET {z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2} /\
     smooth_map_on s Tt /\ smooth_map_on s Tw
     ==> smooth_map_on s (ns_stress_div Tt Tw)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC
   `\z. drop(lift(ns_p55l54_rmon (&1) 1 1 0 z)) %
          (drop(partial_derivative 1 (Tt:real^(3,1)finite_sum->real^1) z) % (basis 1:real^3)) +
        drop(lift(ns_p55l54_rmon (&1) 0 2 0 z)) %
          (drop(partial_derivative 2 Tt z) % basis 1) +
        drop(lift(ns_p55l54_rmon (&2) 0 1 1 z)) % (drop(Tt z) % basis 1) +
        drop(lift(ns_p55l54_rmon (--(&1)) 2 0 0 z)) %
          (drop(partial_derivative 1 Tt z) % basis 2) +
        drop(lift(ns_p55l54_rmon (--(&1)) 1 1 0 z)) %
          (drop(partial_derivative 2 Tt z) % basis 2) +
        drop(lift(ns_p55l54_rmon (--(&2)) 1 0 1 z)) % (drop(Tt z) % basis 2) +
        drop(lift(ns_p55l54_rmon (--(&1)) 1 0 0 z)) %
          (drop(partial_derivative 1 (Tw:real^(3,1)finite_sum->real^1) z) % basis 3) +
        drop(lift(ns_p55l54_rmon (--(&1)) 0 1 0 z)) %
          (drop(partial_derivative 2 Tw z) % basis 3) +
        drop(lift(ns_p55l54_rmon (--(&1)) 0 0 1 z)) % (drop(Tw z) % basis 3)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_P55L54_SDIV_EXPAND THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. smooth_map_on s (partial_derivative i (Tt:real^(3,1)finite_sum->real^1)) /\
                    smooth_map_on s (partial_derivative i (Tw:real^(3,1)finite_sum->real^1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  MATCH_MP_TAC NS_P55L54_TERM_SMOOTH THEN ASM_REWRITE_TAC[ETA_AX]);;

print_string "NS_P55L54_F2A_LOADED\n";;

(* The sum of the nine terms: Leibniz bounds termwise (the assumptions of    *)
(* NS_P55L54_SDIV_JET below provide the term data).                          *)
let NS_P55L54_SUM9_TAC =
  let term_tac =
    MATCH_MP_TAC NS_P55L54_TERM_JET THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[ARITH; ETA_AX] in
  let smooth_tac =
    REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
    MATCH_MP_TAC NS_P55L54_TERM_SMOOTH THEN ASM_REWRITE_TAC[ETA_AX] in
  REPEAT(MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
         ASM_REWRITE_TAC[SING_SUBSET] THEN REPEAT CONJ_TAC THENL
         [smooth_tac; smooth_tac; term_tac; ALL_TAC]) THEN
  term_tac;;

(* The jet bound of the stress divergence off the axis.                      *)
let NS_P55L54_SDIV_JET = prove
 (`!m. ?C. &0 <= C /\
      !s (Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1) z E.
        open s /\
        s SUBSET {z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2} /\
        z IN s /\ smooth_map_on s Tt /\ smooth_map_on s Tw /\
        ns_jet_bound (SUC m) {z} Tt E /\ ns_jet_bound (SUC m) {z} Tw E
        ==> ns_jet_bound m {z} (ns_stress_div Tt Tw)
              (C * max (&1) (inv(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2))) pow (1 + m) *
               E)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!c a b k. k <= 1
      ==> ?C. &0 <= C /\
              !z. &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
                  ==> ns_jet_bound m {z}
                        (\z:real^(3,1)finite_sum. lift(ns_p55l54_rmon c a b k z))
                        (C * max (&1) (inv(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)))
                             pow (1 + m))`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L54_RCLS_JET THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_P55L54_RCLS_RMON THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cf:real->num->num->num->real` (LABEL_TAC "CF") o
             REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `!c a b k. k <= 1 ==> &0 <= (Cf:real->num->num->num->real) c a b k`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `&2 pow m * ((Cf:real->num->num->num->real) (&1) 1 1 0 + Cf (&1) 0 2 0 + Cf (&2) 0 1 1 +
                Cf (--(&1)) 2 0 0 + Cf (--(&1)) 1 1 0 + Cf (--(&2)) 1 0 1 +
                Cf (--(&1)) 1 0 0 + Cf (--(&1)) 0 1 0 + Cf (--(&1)) 0 0 1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:real^(3,1)finite_sum->bool`; `Tt:real^(3,1)finite_sum->real^1`;
                       `Tw:real^(3,1)finite_sum->real^1`; `z:real^(3,1)finite_sum`; `E:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c a b k. k <= 1
      ==> ns_jet_bound m {z} (\z:real^(3,1)finite_sum. lift(ns_p55l54_rmon c a b k z))
            ((Cf:real->num->num->num->real) c a b k *
             max (&1) (inv(sqrt(fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2)))
             pow (1 + m))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "CF" (fun th -> MP_TAC(SPEC `z:real^(3,1)finite_sum` (CONJUNCT2
      (MP (SPECL [`c:real`; `a:num`; `b:num`; `k:num`] th) (ASSUME `k <= 1`))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Mz = max (&1) (inv(sqrt(fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2)))
         pow (1 + m)` THEN
  SUBGOAL_THEN `!i. smooth_map_on s (partial_derivative i (Tt:real^(3,1)finite_sum->real^1)) /\
                    smooth_map_on s (partial_derivative i (Tw:real^(3,1)finite_sum->real^1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 4
        ==> ns_jet_bound m {z} (partial_derivative i (Tt:real^(3,1)finite_sum->real^1)) E /\
            ns_jet_bound m {z} (partial_derivative i (Tw:real^(3,1)finite_sum->real^1)) E`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SUM_JET_PARTIAL THEN
    ASM_REWRITE_TAC[NS_PF_SUM_DIM4];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_jet_bound m {z} (Tt:real^(3,1)finite_sum->real^1) E /\
                ns_jet_bound m {z} (Tw:real^(3,1)finite_sum->real^1) E`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_JET_BOUND_SUC_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!c a b k. smooth_map_on s (\z. lift(ns_p55l54_rmon c a b k z))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NS_P55L54_RMON_SMOOTH]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_JET_EQ_OPEN_SUB THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  EXISTS_TAC
   `\z. drop(lift(ns_p55l54_rmon (&1) 1 1 0 z)) %
          (drop(partial_derivative 1 (Tt:real^(3,1)finite_sum->real^1) z) % (basis 1:real^3)) +
        drop(lift(ns_p55l54_rmon (&1) 0 2 0 z)) %
          (drop(partial_derivative 2 Tt z) % basis 1) +
        drop(lift(ns_p55l54_rmon (&2) 0 1 1 z)) % (drop(Tt z) % basis 1) +
        drop(lift(ns_p55l54_rmon (--(&1)) 2 0 0 z)) %
          (drop(partial_derivative 1 Tt z) % basis 2) +
        drop(lift(ns_p55l54_rmon (--(&1)) 1 1 0 z)) %
          (drop(partial_derivative 2 Tt z) % basis 2) +
        drop(lift(ns_p55l54_rmon (--(&2)) 1 0 1 z)) % (drop(Tt z) % basis 2) +
        drop(lift(ns_p55l54_rmon (--(&1)) 1 0 0 z)) %
          (drop(partial_derivative 1 (Tw:real^(3,1)finite_sum->real^1) z) % basis 3) +
        drop(lift(ns_p55l54_rmon (--(&1)) 0 1 0 z)) %
          (drop(partial_derivative 2 Tw z) % basis 3) +
        drop(lift(ns_p55l54_rmon (--(&1)) 0 0 1 z)) % (drop(Tw z) % basis 3)` THEN
  ASM_REWRITE_TAC[SING_SUBSET] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_P55L54_SDIV_EXPAND THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC
   `&2 pow m * ((Cf:real->num->num->num->real) (&1) 1 1 0 * Mz) * E +
    &2 pow m * (Cf (&1) 0 2 0 * Mz) * E + &2 pow m * (Cf (&2) 0 1 1 * Mz) * E +
    &2 pow m * (Cf (--(&1)) 2 0 0 * Mz) * E + &2 pow m * (Cf (--(&1)) 1 1 0 * Mz) * E +
    &2 pow m * (Cf (--(&2)) 1 0 1 * Mz) * E + &2 pow m * (Cf (--(&1)) 1 0 0 * Mz) * E +
    &2 pow m * (Cf (--(&1)) 0 1 0 * Mz) * E + &2 pow m * (Cf (--(&1)) 0 0 1 * Mz) * E` THEN
  CONJ_TAC THENL
   [NS_P55L54_SUM9_TAC;
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING]);;

print_string "NS_P55L54_F2B_LOADED\n";;

(* The stress divergence at z only sees the stresses near z (after           *)
(* NS_P55_STRESS_DIV_LOCAL_ZERO of ns_p55_asm.ml).                           *)
let NS_P55L54_SDIV_LOCAL_ZERO = prove
 (`!s (Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1) z.
     open s /\ z IN s /\ (!y. y IN s ==> Tt y = vec 0 /\ Tw y = vec 0)
     ==> ns_stress_div Tt Tw z = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (Tt:real^(3,1)finite_sum->real^1) z = vec 0 /\
                    partial_derivative i (Tw:real^(3,1)finite_sum->real^1) z = vec 0`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`[i:num]`; `s:real^(3,1)finite_sum->bool`;
                     `Tt:real^(3,1)finite_sum->real^1`; `z:real^(3,1)finite_sum`]
             TEXT_ITERATED_PARTIAL_ZERO_OPEN);
      MP_TAC(ISPECL [`[i:num]`; `s:real^(3,1)finite_sum->bool`;
                     `Tw:real^(3,1)finite_sum->real^1`; `z:real^(3,1)finite_sum`]
             TEXT_ITERATED_PARTIAL_ZERO_OPEN)] THEN
    ASM_SIMP_TAC[iterated_partial];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_stress_div; ns_radial_d; DROP_VEC; REAL_MUL_RZERO; REAL_ADD_LID;
               real_div; REAL_MUL_LZERO; REAL_NEG_0; VECTOR_MUL_LZERO; VECTOR_SUB_RZERO]);;

(* The axis lies where X < X0.                                               *)
let NS_P55L54_AXIS_XX = prove
 (`!h X0 (z:real^(3,1)finite_sum).
     &0 < X0 /\ ~(&0 < fstcart z$1 pow 2 + fstcart z$2 pow 2) ==> ns_XX h z < X0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_rr2 (z:real^(3,1)finite_sum) = &0` ASSUME_TAC THENL
   [REWRITE_TAC[ns_rr2] THEN
    MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$1` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$2` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[ns_XX; real_div; REAL_MUL_LZERO]]);;

(* Iterated partials of the stress divergence vanish where X < X0 when the  *)
(* stresses vanish there.                                                     *)
let NS_P55L54_SDIV_ITER_ZERO = prove
 (`!h s X0 (Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1) l z.
     &0 < h /\ h < &1 / &2 /\ open s /\
     (!y. y IN s /\ ns_XX h y < X0 ==> Tt y = vec 0 /\ Tw y = vec 0) /\
     z IN s /\ drop(sndcart z) < &1 /\ ns_XX h z < X0
     ==> iterated_partial l (ns_stress_div Tt Tw) z = vec 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TEXT_ITERATED_PARTIAL_ZERO_OPEN THEN
  EXISTS_TAC `s INTER {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_XX h z < X0}` THEN
  ASM_SIMP_TAC[OPEN_INTER; NS_PF_SUM_OPEN_XX_LT; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_P55L54_SDIV_LOCAL_ZERO THEN
  EXISTS_TAC `s INTER {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_XX h z < X0}` THEN
  ASM_SIMP_TAC[OPEN_INTER; NS_PF_SUM_OPEN_XX_LT; IN_INTER; IN_ELIM_THM]);;

(* Smoothness of the stress divergence when the stresses vanish near the     *)
(* axis (where X < X0).                                                       *)
let NS_P55L54_SDIV_SMOOTH_X0 = prove
 (`!h s X0 (Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ open s /\
     s SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1} /\ &0 < X0 /\
     smooth_map_on s Tt /\ smooth_map_on s Tw /\
     (!z. z IN s /\ ns_XX h z < X0 ==> Tt z = vec 0 /\ Tw z = vec 0)
     ==> smooth_map_on s (ns_stress_div Tt Tw)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `&0 < fstcart(x:real^(3,1)finite_sum)$1 pow 2 + fstcart x$2 pow 2` THENL
   [EXISTS_TAC `s INTER {z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}` THEN
    EXISTS_TAC `ns_stress_div (Tt:real^(3,1)finite_sum->real^1) Tw` THEN
    ASM_SIMP_TAC[OPEN_INTER; NS_P55L54_RPOS_OPEN; IN_INTER; IN_ELIM_THM; INTER_SUBSET] THEN
    MATCH_MP_TAC NS_P55L54_SDIV_SMOOTH_POS THEN
    ASM_SIMP_TAC[OPEN_INTER; NS_P55L54_RPOS_OPEN; INTER_SUBSET] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_XX h (x:real^(3,1)finite_sum) < X0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L54_AXIS_XX THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `s INTER {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_XX h z < X0}` THEN
  EXISTS_TAC `\z:real^(3,1)finite_sum. vec 0:real^3` THEN
  ASM_SIMP_TAC[OPEN_INTER; NS_PF_SUM_OPEN_XX_LT; IN_INTER; IN_ELIM_THM; INTER_SUBSET;
               SMOOTH_MAP_ON_CONST] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_P55L54_SDIV_LOCAL_ZERO THEN
  EXISTS_TAC `s INTER {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_XX h z < X0}` THEN
  ASM_SIMP_TAC[OPEN_INTER; NS_PF_SUM_OPEN_XX_LT; IN_INTER; IN_ELIM_THM]);;

(* Linearity of the stress divergence.                                       *)
let NS_P55L54_SDIV_ADD = prove
 (`!(Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1) Tt' Tw' z.
     Tt differentiable at z /\ Tw differentiable at z /\
     Tt' differentiable at z /\ Tw' differentiable at z
     ==> ns_stress_div (\z. Tt z + Tt' z) (\z. Tw z + Tw' z) z =
         ns_stress_div Tt Tw z + ns_stress_div Tt' Tw' z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_stress_div; ns_radial_d] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; DROP_ADD] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT;
           VECTOR_MUL_COMPONENT; VECTOR_3] THEN
  CONV_TAC REAL_FIELD);;

print_string "NS_P55L54_F2C_LOADED\n";;

(* Smoothness of the slow residual when the stresses vanish where X < X0.    *)
let NS_P55L54_FSLOW_SMOOTH = prove
 (`!h s X0 (AA:real^(3,1)finite_sum->real^3) (BB:real^(3,1)finite_sum->real^3)
     (pp:real^(3,1)finite_sum->real^1) (Tt:real^(3,1)finite_sum->real^1)
     (Tw:real^(3,1)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ open s /\
     s SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1} /\ &0 < X0 /\
     smooth_map_on s AA /\ smooth_map_on s BB /\ smooth_map_on s pp /\
     smooth_map_on s Tt /\ smooth_map_on s Tw /\
     (!z. z IN s /\ ns_XX h z < X0 ==> Tt z = vec 0 /\ Tw z = vec 0)
     ==> smooth_map_on s (ns_p55_Fslow AA BB pp Tt Tw)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_p55_Fslow AA BB pp Tt Tw =
    (\z. ns_residual (&1) (\z. ns_curl AA z + BB z) pp z - ns_stress_div Tt Tw z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55_Fslow]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_NS_RESIDUAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL; ETA_AX];
    MATCH_MP_TAC NS_P55L54_SDIV_SMOOTH_X0 THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `X0:real`] THEN ASM_REWRITE_TAC[]]);;

(* The slow residual of a sum of fields: the slow residual of the first,     *)
(* plus the residual difference, minus the stress divergence of the second  *)
(* stresses (the stress divergence is linear).                                *)
let NS_P55L54_FSLOW_SPLIT = prove
 (`!s (AA:real^(3,1)finite_sum->real^3) (BB:real^(3,1)finite_sum->real^3)
     (pp:real^(3,1)finite_sum->real^1) (Tt:real^(3,1)finite_sum->real^1)
     (Tw:real^(3,1)finite_sum->real^1) (eA:real^(3,1)finite_sum->real^3)
     (eB:real^(3,1)finite_sum->real^3) (ep:real^(3,1)finite_sum->real^1)
     (eTt:real^(3,1)finite_sum->real^1) (eTw:real^(3,1)finite_sum->real^1) z.
     open s /\ z IN s /\
     smooth_map_on s AA /\ smooth_map_on s eA /\
     smooth_map_on s Tt /\ smooth_map_on s Tw /\ smooth_map_on s eTt /\ smooth_map_on s eTw
     ==> ns_p55_Fslow (\z. AA z + eA z) (\z. BB z + eB z) (\z. pp z + ep z)
                      (\z. Tt z + eTt z) (\z. Tw z + eTw z) z =
         ns_p55_Fslow AA BB pp Tt Tw z +
         (ns_residual (&1) (\z. (ns_curl AA z + BB z) + (ns_curl eA z + eB z))
                           (\z. pp z + ep z) z -
          ns_residual (&1) (\z. ns_curl AA z + BB z) pp z) -
         ns_stress_div eTt eTw z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_Fslow] THEN
  SUBGOAL_THEN
   `ns_residual (&1) (\z. ns_curl (\z. AA z + eA z) z + (BB z + eB z)) (\z. pp z + ep z) z =
    ns_residual (&1) (\z. (ns_curl AA z + BB z) + (ns_curl eA z + eB z))
                     (\z. pp z + ep z) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_SUM_RESID_LOCAL THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`AA:real^(3,1)finite_sum->real^3`; `eA:real^(3,1)finite_sum->real^3`;
                   `y:real^(3,1)finite_sum`] NS_PF_SUM_CURL_ADD) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Tt:real^(3,1)finite_sum->real^1`; `Tw:real^(3,1)finite_sum->real^1`;
                 `eTt:real^(3,1)finite_sum->real^1`; `eTw:real^(3,1)finite_sum->real^1`;
                 `z:real^(3,1)finite_sum`] NS_P55L54_SDIV_ADD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN VECTOR_ARITH_TAC);;

print_string "NS_P55L54_F2D_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: pointwise jet bounds with uniform constants.  (i) Bounds of  *)
(* the base form C q^-K (1 + |log q|)^P, with C, K, P depending on the index *)
(* list, give C q^-K jets of every order (log absorbed by one power of q).    *)
(* (ii) The velocity curl(A0 + sum_(j<=J) A_j) + B0 + sum_(j<=J) B_j of the   *)
(* partial sums has (m+1)-jets C_J q^-KU on W, KU independent of J ((5.38)). *)
(* ========================================================================= *)

let NS_P55L54_KJET_ARITH = prove
 (`!w C K P C0 K0 P0 Cl.
     &0 < w /\ w <= &1 /\ abs C <= C0 /\ K <= K0 /\ P <= P0 /\
     (&1 + abs(log w)) pow P0 <= Cl * w rpow (--(&1))
     ==> C * w rpow (--K) * (&1 + abs(log w)) pow P <= (C0 * Cl) * w rpow (--(K0 + &1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= w rpow (--K) /\ &0 <= w rpow (--K0) /\ &0 <= w rpow (--(&1)) /\
                &0 <= (&1 + abs(log w)) pow P /\ &1 <= &1 + abs(log w)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE; ALL_TAC] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `w rpow (--K) <= w rpow (--K0)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + abs(log w)) pow P <= (&1 + abs(log w)) pow P0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `w rpow (--(K0 + &1)) = w rpow (--K0) * w rpow (--(&1))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs C * w rpow (--K) * (&1 + abs(log w)) pow P` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `C0 * w rpow (--K0) * (Cl * w rpow (--(&1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]);;

(* (i): base-form bounds give pointwise jets C w^-K, 0 <= K.                 *)
let NS_P55L54_KJET = prove
 (`!(X:real^(3,1)finite_sum->real^N) (w:real^(3,1)finite_sum->real) S.
     (!z. z IN S ==> &0 < w z /\ w z <= &1) /\
     (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?C K P. !z. z IN S
                          ==> norm(iterated_partial l X z) <=
                              C * w z rpow (--K) * (&1 + abs(log(w z))) pow P)
     ==> !m. ?C K. &0 <= C /\ &0 <= K /\
                   !z. z IN S ==> ns_jet_bound m {z} X (C * w z rpow (--K))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "W") MP_TAC) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cf:(num)list->real` (X_CHOOSE_THEN `Kf:(num)list->real`
    (X_CHOOSE_THEN `Pf:(num)list->num` (LABEL_TAC "B")))) THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`\l:num list. abs((Cf:(num)list->real) l)`; `4`; `m:num`]
         NS_PF_SUM_LISTS_MAX) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C0:real` (LABEL_TAC "C0")) THEN
  MP_TAC(ISPECL [`Kf:(num)list->real`; `4`; `m:num`] NS_PF_SUM_LISTS_MAX) THEN
  DISCH_THEN(X_CHOOSE_THEN `K0:real` (LABEL_TAC "K0")) THEN
  MP_TAC(ISPECL [`Pf:(num)list->num`; `4`; `m:num`] NS_PF_SUM_LISTS_MAXN) THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:num` (LABEL_TAC "P0")) THEN
  MP_TAC(SPECL [`P0:num`; `&1`] NS_PF_SUM_LOG_ABSORB) THEN REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cl:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `abs C0 * Cl` THEN EXISTS_TAC `max (&0) K0 + &1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE]; ALL_TAC] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `y:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `&0 < w(z:real^(3,1)finite_sum) /\ w z <= &1` STRIP_ASSUME_TAC THENL
   [USE_THEN "W" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(Cf:(num)list->real) l * w(z:real^(3,1)finite_sum) rpow (--((Kf:(num)list->real) l)) *
    (&1 + abs(log(w z))) pow ((Pf:(num)list->num) l)` THEN
  CONJ_TAC THENL
   [USE_THEN "B" (MP_TAC o SPEC `l:num list`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((Cf:(num)list->real) l) <= abs C0 /\
                (Kf:(num)list->real) l <= max (&0) K0 /\ (Pf:(num)list->num) l <= P0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "C0" (MP_TAC o SPEC `l:num list`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
      USE_THEN "K0" (MP_TAC o SPEC `l:num list`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
      USE_THEN "P0" (MP_TAC o SPEC `l:num list`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L54_KJET_ARITH THEN EXISTS_TAC `P0:num` THEN ASM_SIMP_TAC[]);;

print_string "NS_P55L54_F3A_LOADED\n";;

(* The partial-sum velocity: base velocity plus increment velocities.       *)
let NS_P55L54_PREFIX_VEL_EQ = prove
 (`!h q0 (A0:real^(3,1)finite_sum->real^3) (B0:real^(3,1)finite_sum->real^3)
    (A:num->real^(3,1)finite_sum->real^3) (B:num->real^(3,1)finite_sum->real^3) J y.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_local_domain h q0) A0 /\
     (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (A j)) /\
     y IN ns_local_domain h q0
     ==> ns_curl (\z. A0 z + vsum(1..J) (\j. A j z)) y + (B0 y + vsum(1..J) (\j. B j y)) =
         (ns_curl A0 y + B0 y) + vsum(1..J) (\j. ns_curl (A j) y + B j y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_local_domain h q0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN 1..J ==> (A:num->real^(3,1)finite_sum->real^3) j differentiable at y`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_local_domain h q0` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`A0:real^(3,1)finite_sum->real^3`;
                 `\z. vsum(1..J) (\j. (A:num->real^(3,1)finite_sum->real^3) j z)`;
                 `y:real^(3,1)finite_sum`] NS_PF_SUM_CURL_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_local_domain h q0` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`A:num->real^(3,1)finite_sum->real^3`; `1`; `J:num`; `y:real^(3,1)finite_sum`]
         NS_PF_SUM_CURL_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VSUM_ADD_NUMSEG] THEN VECTOR_ARITH_TAC);;

(* (ii): (5.38) for the velocity of the partial sums, on W.                   *)
let NS_P55L54_PREFIX_JET = prove
 (`!h q0 W (A0:real^(3,1)finite_sum->real^3) (B0:real^(3,1)finite_sum->real^3)
    (A:num->real^(3,1)finite_sum->real^3) (B:num->real^(3,1)finite_sum->real^3)
    (g:num->real) (ell:num->real) m.
     &0 < h /\ h < &1 / &2 /\ q0 <= &1 /\ W SUBSET ns_local_domain h q0 /\
     smooth_map_on (ns_local_domain h q0) A0 /\ smooth_map_on (ns_local_domain h q0) B0 /\
     (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (A j) /\
                     smooth_map_on (ns_local_domain h q0) (B j)) /\
     (!j. 1 <= j ==> &0 < g j) /\
     (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C b. !z. z IN ns_local_domain h q0
                          ==> norm(iterated_partial l (A j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (g j - ell(LENGTH l)) /\
                              norm(iterated_partial l (B j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (g j - ell(LENGTH l))) /\
     (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?C K P. !z. z IN W
                          ==> norm(iterated_partial l A0 z) <=
                              C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P /\
                              norm(iterated_partial l B0 z) <=
                              C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P)
     ==> ?KU. &0 <= KU /\
              !J. ?CU. &0 <= CU /\
                       !z. z IN W
                           ==> ns_jet_bound (SUC m) {z}
                                 (\z. ns_curl (\z. A0 z + vsum(1..J) (\j. A j z)) z +
                                      (B0 z + vsum(1..J) (\j. B j z)))
                                 (CU * ns_qq h z rpow (--KU))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "AB") (LABEL_TAC "W0")) THEN
  SUBGOAL_THEN `open(ns_local_domain h q0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN ns_local_domain h q0 ==> &0 < ns_qq h z /\ ns_qq h z <= &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `q0:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN W ==> &0 < ns_qq h z /\ ns_qq h z <= &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  (* the base potentials on W *)
  MP_TAC(ISPECL [`A0:real^(3,1)finite_sum->real^3`; `ns_qq h`; `W:real^(3,1)finite_sum->bool`]
         NS_P55L54_KJET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    USE_THEN "W0" (MP_TAC o SPEC `l:num list`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `CA:real` (X_CHOOSE_THEN `KA:real` STRIP_ASSUME_TAC) o
             SPEC `SUC(SUC m)`) THEN
  MP_TAC(ISPECL [`B0:real^(3,1)finite_sum->real^3`; `ns_qq h`; `W:real^(3,1)finite_sum->bool`]
         NS_P55L54_KJET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    USE_THEN "W0" (MP_TAC o SPEC `l:num list`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `CB:real` (X_CHOOSE_THEN `KB:real` STRIP_ASSUME_TAC) o
             SPEC `SUC m`) THEN
  ABBREV_TAC `KU = KA + KB + sum(0..SUC(SUC m)) (\i. abs((ell:num->real) i)) + &1` THEN
  SUBGOAL_THEN `&0 <= sum(0..SUC m) (\i. abs((ell:num->real) i)) /\
                sum(0..SUC m) (\i. abs((ell:num->real) i)) <= sum(0..SUC(SUC m)) (\i. abs(ell i))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`ell:num->real`; `SUC m`; `SUC(SUC m)`] NS_PF_SUM_ELL_SUM_MONO) THEN
    REWRITE_TAC[ARITH_RULE `SUC m <= SUC(SUC m)`];
    ALL_TAC] THEN
  EXISTS_TAC `KU:real` THEN CONJ_TAC THENL [EXPAND_TAC "KU" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* the increments *)
  SUBGOAL_THEN
   `!j. 1 <= j
        ==> ?Cv. &0 <= Cv /\
                 !z. z IN ns_local_domain h q0
                     ==> ns_jet_bound (SUC m) {z}
                           (\z. ns_curl ((A:num->real^(3,1)finite_sum->real^3) j) z +
                                (B:num->real^(3,1)finite_sum->real^3) j z)
                           (Cv * ns_qq h z rpow (--KU))`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(A:num->real^(3,1)finite_sum->real^3) j`; `ns_qq h`;
                   `ns_local_domain h q0`; `(g:num->real) j`; `ell:num->real`]
           NS_PF_SUM_WJET_ABS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_PF_SUM_DIM4] THEN REPEAT STRIP_TAC THEN
      USE_THEN "AB" (MP_TAC o SPECL [`j:num`; `l:num list`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Ca:real` STRIP_ASSUME_TAC o SPEC `SUC(SUC m)`) THEN
    MP_TAC(ISPECL [`(B:num->real^(3,1)finite_sum->real^3) j`; `ns_qq h`;
                   `ns_local_domain h q0`; `(g:num->real) j`; `ell:num->real`]
           NS_PF_SUM_WJET_ABS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_PF_SUM_DIM4] THEN REPEAT STRIP_TAC THEN
      USE_THEN "AB" (MP_TAC o SPECL [`j:num`; `l:num list`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Cb:real` STRIP_ASSUME_TAC o SPEC `SUC m`) THEN
    EXISTS_TAC `&3 * Ca + Cb:real` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < ns_qq h z /\ ns_qq h z <= &1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on (ns_local_domain h q0) ((A:num->real^(3,1)finite_sum->real^3) j) /\
                  smooth_map_on (ns_local_domain h q0) ((B:num->real^(3,1)finite_sum->real^3) j)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_JET_BOUND_LE THEN
    EXISTS_TAC `&3 * (Ca * ns_qq h z rpow ((g:num->real) j -
                                          sum(0..SUC(SUC m)) (\i. abs((ell:num->real) i)) - &1)) +
                Cb * ns_qq h z rpow (g j - sum(0..SUC m) (\i. abs(ell i)) - &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `ns_local_domain h q0` THEN
      ASM_SIMP_TAC[SING_SUBSET; SMOOTH_MAP_ON_NS_CURL; ETA_AX] THEN
      MATCH_MP_TAC NS_PF_SUM_JET_CURL_SUB THEN EXISTS_TAC `ns_local_domain h q0` THEN
      ASM_SIMP_TAC[SING_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (g:num->real) j` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `Ca * ns_qq h z rpow ((g:num->real) j - sum(0..SUC(SUC m)) (\i. abs((ell:num->real) i)) - &1) <=
      Ca * ns_qq h z rpow (--KU) /\
      Cb * ns_qq h z rpow (g j - sum(0..SUC m) (\i. abs(ell i)) - &1) <=
      Cb * ns_qq h z rpow (--KU)`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "KU" THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cv:num->real` (LABEL_TAC "CV") o
             REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  X_GEN_TAC `J:num` THEN
  EXISTS_TAC `(&3 * CA + CB) + sum(1..J) (\j. (Cv:num->real) j)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    REPEAT STRIP_TAC THEN USE_THEN "CV" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq h z /\ ns_qq h z <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN ns_local_domain h q0` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_JET_EQ_OPEN_SUB THEN EXISTS_TAC `ns_local_domain h q0` THEN
  EXISTS_TAC `\z. (ns_curl (A0:real^(3,1)finite_sum->real^3) z +
                   (B0:real^(3,1)finite_sum->real^3) z) +
                  vsum(1..J) (\j. ns_curl ((A:num->real^(3,1)finite_sum->real^3) j) z +
                                  (B:num->real^(3,1)finite_sum->real^3) j z)` THEN
  ASM_SIMP_TAC[SING_SUBSET] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_P55L54_PREFIX_VEL_EQ THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `q0:real`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `(&3 * (CA * ns_qq h z rpow (--KA)) + CB * ns_qq h z rpow (--KB)) +
              sum(1..J) (\j. (Cv:num->real) j * ns_qq h z rpow (--KU))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `ns_local_domain h q0` THEN
    ASM_SIMP_TAC[SING_SUBSET] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL; ETA_AX];
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL; ETA_AX];
      MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `ns_local_domain h q0` THEN
      ASM_SIMP_TAC[SING_SUBSET; SMOOTH_MAP_ON_NS_CURL; ETA_AX] THEN
      MATCH_MP_TAC NS_PF_SUM_JET_CURL_SUB THEN EXISTS_TAC `ns_local_domain h q0` THEN
      ASM_SIMP_TAC[SING_SUBSET];
      MATCH_MP_TAC NS_PF_SUM_JET_VSUM_SUB THEN EXISTS_TAC `ns_local_domain h q0` THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[SING_SUBSET]; ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL; ETA_AX];
        USE_THEN "CV" (MP_TAC o SPEC `j:num`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_RMUL; ETA_AX] THEN
  SUBGOAL_THEN `ns_qq h z rpow (--KA) <= ns_qq h z rpow (--KU) /\
                ns_qq h z rpow (--KB) <= ns_qq h z rpow (--KU)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "KU" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= CA /\ &0 <= CB /\ CA * a <= CA * c /\ CB * b <= CB * c
                           ==> (&3 * (CA * a) + CB * b) + S * c <= ((&3 * CA + CB) + S) * c`) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

print_string "NS_P55L54_F3B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: Step 3 of Lemma 5.4 for the slow residual (5.36).  The tails *)
(* of the cut sums where q < 1/(2 a_J): the velocity tail to order m + 2 and *)
(* the pressure and stress tails to order m + 1 are bounded by               *)
(* 4 q^(g_(J+1)/2 - L(m+3)), L = ns_pfs_loss ell (after                      *)
(* NS_PF_SUM_NS_TAIL_JETS of ns_pf_sum.ml, extended to the                   *)
(* stresses and to increments given for j >= 1 only).                         *)
(* ========================================================================= *)

(* Smoothness of a tail on the local domain.                                *)
let NS_P55L54_TAIL_SMOOTH = prove
 (`!h q0 (a:num->real) (X:num->real^(3,1)finite_sum->real^N) J.
     &0 < h /\ h < &1 / &2 /\ &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (X j))
     ==> smooth_map_on (ns_local_domain h q0)
           (\z. ns_pfs_cut h ns_pfs_chi a X z - vsum(1..J) (\j. X j z))`,
  REPEAT STRIP_TAC THEN MP_TAC NS_PF_SUM_CHI_PROPS THEN STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL [`h:real`; `q0:real`; `ns_pfs_chi`; `a:num->real`;
                   `X:num->real^(3,1)finite_sum->real^N`] NS_PF_SUM_CUT_SMOOTH) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; NS_PF_SUM_OPEN_DOMAIN]]);;

let NS_P55L54_TAIL_JETS = prove
 (`!h q0 (a:num->real) (A:num->real^(3,1)finite_sum->real^3)
    (B:num->real^(3,1)finite_sum->real^3) (p:num->real^(3,1)finite_sum->real^1)
    (Tth:num->real^(3,1)finite_sum->real^1) (Tz:num->real^(3,1)finite_sum->real^1)
    (g:num->real) (ell:num->real) J m z.
     &0 < h /\ h < &1 / &2 /\ q0 <= &1 /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     (!j. 1 <= j
          ==> smooth_map_on (ns_local_domain h q0) (A j) /\
              smooth_map_on (ns_local_domain h q0) (B j) /\
              smooth_map_on (ns_local_domain h q0) (p j) /\
              smooth_map_on (ns_local_domain h q0) (Tth j) /\
              smooth_map_on (ns_local_domain h q0) (Tz j)) /\
     (!J l z. 1 <= J /\ ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= J + 1 /\
              z IN ns_local_domain h q0 /\ ns_qq h z < inv(&2 * a J)
              ==> norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a A z - vsum(1..J) (\j. A j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a B z - vsum(1..J) (\j. B j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a p z - vsum(1..J) (\j. p j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a Tth z - vsum(1..J) (\j. Tth j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a Tz z - vsum(1..J) (\j. Tz j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l))) /\
     1 <= J /\ m + 2 <= J /\ z IN ns_local_domain h q0 /\ ns_qq h z < inv(&2 * a J)
     ==> ns_jet_bound (SUC(SUC m)) {z}
           (\z. ns_curl (\z. ns_pfs_cut h ns_pfs_chi a A z - vsum(1..J) (\j. A j z)) z +
                (ns_pfs_cut h ns_pfs_chi a B z - vsum(1..J) (\j. B j z)))
           (&4 * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (m + 3))) /\
         ns_jet_bound (SUC m) {z}
           (\z. ns_pfs_cut h ns_pfs_chi a p z - vsum(1..J) (\j. p j z))
           (&4 * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (m + 3))) /\
         ns_jet_bound (SUC m) {z}
           (\z. ns_pfs_cut h ns_pfs_chi a Tth z - vsum(1..J) (\j. Tth j z))
           (&4 * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (m + 3))) /\
         ns_jet_bound (SUC m) {z}
           (\z. ns_pfs_cut h ns_pfs_chi a Tz z - vsum(1..J) (\j. Tz j z))
           (&4 * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (m + 3)))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "TL") STRIP_ASSUME_TAC) THEN
  MP_TAC NS_PF_SUM_CHI_PROPS THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `q0:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `G = ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (m + 3))` THEN
  SUBGOAL_THEN `&0 <= G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= m + 3
        ==> inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) <= G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "G" THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_1_LE THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> g - b <= g - a`) THEN
      MP_TAC(SPECL [`ell:num->real`; `LENGTH(l:num list)`; `m + 3`] NS_PF_SUM_LOSS_MONO) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `TA = \z. ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z -
                       vsum(1..J) (\j. A j z)` THEN
  ABBREV_TAC `TB = \z. ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z -
                       vsum(1..J) (\j. B j z)` THEN
  ABBREV_TAC `TP = \z. ns_pfs_cut h ns_pfs_chi a (p:num->real^(3,1)finite_sum->real^1) z -
                       vsum(1..J) (\j. p j z)` THEN
  ABBREV_TAC `TT = \z. ns_pfs_cut h ns_pfs_chi a (Tth:num->real^(3,1)finite_sum->real^1) z -
                       vsum(1..J) (\j. Tth j z)` THEN
  ABBREV_TAC `TZ = \z. ns_pfs_cut h ns_pfs_chi a (Tz:num->real^(3,1)finite_sum->real^1) z -
                       vsum(1..J) (\j. Tz j z)` THEN
  SUBGOAL_THEN `open(ns_local_domain h q0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_local_domain h q0) (TA:real^(3,1)finite_sum->real^3) /\
    smooth_map_on (ns_local_domain h q0) (TB:real^(3,1)finite_sum->real^3) /\
    smooth_map_on (ns_local_domain h q0) (TP:real^(3,1)finite_sum->real^1) /\
    smooth_map_on (ns_local_domain h q0) (TT:real^(3,1)finite_sum->real^1) /\
    smooth_map_on (ns_local_domain h q0) (TZ:real^(3,1)finite_sum->real^1)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["TA"; "TB"; "TP"; "TT"; "TZ"] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC NS_P55L54_TAIL_SMOOTH THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_jet_bound (SUC(SUC(SUC m))) {z} (TA:real^(3,1)finite_sum->real^3) G /\
    ns_jet_bound (SUC(SUC m)) {z} (TB:real^(3,1)finite_sum->real^3) G /\
    ns_jet_bound (SUC m) {z} (TP:real^(3,1)finite_sum->real^1) G /\
    ns_jet_bound (SUC m) {z} (TT:real^(3,1)finite_sum->real^1) G /\
    ns_jet_bound (SUC m) {z} (TZ:real^(3,1)finite_sum->real^1) G`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN REPEAT CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`l:num list`; `y:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "TL" (MP_TAC o SPECL [`J:num`; `l:num list`; `z:real^(3,1)finite_sum`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC]) THEN
    MAP_EVERY EXPAND_TAC ["TA"; "TB"; "TP"; "TT"; "TZ"] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv(&2) pow J *
                ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH(l:num list)))` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `G:real` THEN
    CONJ_TAC THENL [EXPAND_TAC "TP" THEN ASM_REWRITE_TAC[ETA_AX]; ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `G:real` THEN
    CONJ_TAC THENL [EXPAND_TAC "TT" THEN ASM_REWRITE_TAC[ETA_AX]; ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `G:real` THEN
    CONJ_TAC THENL [EXPAND_TAC "TZ" THEN ASM_REWRITE_TAC[ETA_AX]; ASM_REAL_ARITH_TAC]] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `&3 * G + G` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN
   `(\z. ns_curl (\z. ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z -
                      vsum(1..J) (\j. A j z)) z +
         (ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z -
          vsum(1..J) (\j. B j z))) =
    (\z. ns_curl TA z + TB z)`
  SUBST1_TAC THENL [MAP_EVERY EXPAND_TAC ["TA"; "TB"] THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `ns_local_domain h q0` THEN
  ASM_SIMP_TAC[SING_SUBSET; ETA_AX; SMOOTH_MAP_ON_NS_CURL] THEN
  MATCH_MP_TAC NS_PF_SUM_JET_CURL_SUB THEN EXISTS_TAC `ns_local_domain h q0` THEN
  ASM_REWRITE_TAC[SING_SUBSET]);;

print_string "NS_P55L54_F4A_LOADED\n";;

(* The pointwise comparison (5.39) for the slow residual: with partial sums *)
(* (AJ, BJ, pJ, TJt, TJz) and tails (eA, eB, ep, eTt, eTz), whose stresses   *)
(* vanish where X < X0, the l-th partial of the slow residual of the sums   *)
(* differs from that of the partial sums by at most the residual difference *)
(* bound plus the stress divergence bound of the stress tails.               *)
let NS_P55L54_FLAT_CORE = prove
 (`!h q0 X0 (AJ:real^(3,1)finite_sum->real^3) (BJ:real^(3,1)finite_sum->real^3)
    (pJ:real^(3,1)finite_sum->real^1) (TJt:real^(3,1)finite_sum->real^1)
    (TJz:real^(3,1)finite_sum->real^1) (eA:real^(3,1)finite_sum->real^3)
    (eB:real^(3,1)finite_sum->real^3) (ep:real^(3,1)finite_sum->real^1)
    (eTt:real^(3,1)finite_sum->real^1) (eTz:real^(3,1)finite_sum->real^1) Cs l z U E.
     &0 < h /\ h < &1 / &2 /\ &0 < X0 /\ z IN ns_local_domain h q0 /\
     smooth_map_on (ns_local_domain h q0) AJ /\ smooth_map_on (ns_local_domain h q0) BJ /\
     smooth_map_on (ns_local_domain h q0) pJ /\ smooth_map_on (ns_local_domain h q0) TJt /\
     smooth_map_on (ns_local_domain h q0) TJz /\ smooth_map_on (ns_local_domain h q0) eA /\
     smooth_map_on (ns_local_domain h q0) eB /\ smooth_map_on (ns_local_domain h q0) ep /\
     smooth_map_on (ns_local_domain h q0) eTt /\ smooth_map_on (ns_local_domain h q0) eTz /\
     (!y. y IN ns_local_domain h q0 /\ ns_XX h y < X0
          ==> TJt y = vec 0 /\ TJz y = vec 0 /\ eTt y = vec 0 /\ eTz y = vec 0) /\
     ALL (\i. 1 <= i /\ i <= 4) l /\ &0 <= U /\ &0 <= E /\ &0 <= Cs /\
     ns_jet_bound (SUC(LENGTH l)) {z} (\z. ns_curl AJ z + BJ z) U /\
     ns_jet_bound (SUC(SUC(LENGTH l))) {z} (\z. ns_curl eA z + eB z) E /\
     ns_jet_bound (SUC(LENGTH l)) {z} ep E /\
     ns_jet_bound (SUC(LENGTH l)) {z} eTt E /\ ns_jet_bound (SUC(LENGTH l)) {z} eTz E /\
     (!s (Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1) z E.
        open s /\
        s SUBSET {z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2} /\
        z IN s /\ smooth_map_on s Tt /\ smooth_map_on s Tw /\
        ns_jet_bound (SUC(LENGTH l)) {z} Tt E /\ ns_jet_bound (SUC(LENGTH l)) {z} Tw E
        ==> ns_jet_bound (LENGTH l) {z} (ns_stress_div Tt Tw)
              (Cs * max (&1) (inv(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)))
                    pow (1 + LENGTH l) * E))
     ==> norm(iterated_partial l
                (ns_p55_Fslow (\z. AJ z + eA z) (\z. BJ z + eB z) (\z. pJ z + ep z)
                              (\z. TJt z + eTt z) (\z. TJz z + eTz z)) z) <=
         norm(iterated_partial l (ns_p55_Fslow AJ BJ pJ TJt TJz) z) +
         &10 * &2 pow (LENGTH l) * &2 * E * (&1 + U + E) +
         Cs * max (&1) (inv(sqrt(&2 * ns_qq h z * X0))) pow (1 + LENGTH l) * E`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 24 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "SD") THEN
  SUBGOAL_THEN `open(ns_local_domain h q0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_local_domain h q0 SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_local_domain; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  (* smoothness of the three pieces *)
  SUBGOAL_THEN
   `smooth_map_on (ns_local_domain h q0) (ns_p55_Fslow AJ BJ pJ TJt TJz) /\
    smooth_map_on (ns_local_domain h q0)
      (\y. ns_residual (&1) (\z. (ns_curl AJ z + BJ z) + (ns_curl eA z + eB z))
                            (\z. pJ z + ep z) y -
           ns_residual (&1) (\z. ns_curl AJ z + BJ z) pJ y) /\
    smooth_map_on (ns_local_domain h q0) (ns_stress_div eTt eTz)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L54_FSLOW_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `X0:real`] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
      CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_NS_RESIDUAL THEN ASM_REWRITE_TAC[] THEN
      REPEAT(FIRST [CONJ_TAC;
                    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
                    MATCH_MP_TAC SMOOTH_MAP_ON_NS_CURL THEN ASM_REWRITE_TAC[]]);
      MATCH_MP_TAC NS_P55L54_SDIV_SMOOTH_X0 THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `X0:real`] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the decomposition at z *)
  SUBGOAL_THEN
   `iterated_partial l
      (ns_p55_Fslow (\z. AJ z + eA z) (\z. BJ z + eB z) (\z. pJ z + ep z)
                    (\z. TJt z + eTt z) (\z. TJz z + eTz z)) z =
    iterated_partial l (ns_p55_Fslow AJ BJ pJ TJt TJz) z +
    (iterated_partial l
       (\y. ns_residual (&1) (\z. (ns_curl AJ z + BJ z) + (ns_curl eA z + eB z))
                             (\z. pJ z + ep z) y -
            ns_residual (&1) (\z. ns_curl AJ z + BJ z) pJ y) z -
     iterated_partial l (ns_stress_div eTt eTz) z)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `iterated_partial l
        (\y. ns_p55_Fslow AJ BJ pJ TJt TJz y +
             ((\y. ns_residual (&1) (\z. (ns_curl AJ z + BJ z) + (ns_curl eA z + eB z))
                                    (\z. pJ z + ep z) y -
                   ns_residual (&1) (\z. ns_curl AJ z + BJ z) pJ y) y -
              ns_stress_div eTt eTz y)) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
      EXISTS_TAC `ns_local_domain h q0` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC NS_P55L54_FSLOW_SPLIT THEN EXISTS_TAC `ns_local_domain h q0` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:num list`; `ns_local_domain h q0`;
                   `ns_p55_Fslow AJ BJ pJ TJt TJz`;
                   `\y. (\y. ns_residual (&1) (\z. (ns_curl AJ z + BJ z) + (ns_curl eA z + eB z))
                                           (\z. pJ z + ep z) y -
                             ns_residual (&1) (\z. ns_curl AJ z + BJ z) pJ y) y -
                        ns_stress_div eTt eTz y`] NS_JET_ITERATED_PARTIAL_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
      ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`l:num list`; `ns_local_domain h q0`;
                   `\y. ns_residual (&1) (\z. (ns_curl AJ z + BJ z) + (ns_curl eA z + eB z))
                                         (\z. pJ z + ep z) y -
                        ns_residual (&1) (\z. ns_curl AJ z + BJ z) pJ y`;
                   `ns_stress_div eTt eTz`] TEXT_ITERATED_PARTIAL_SUB_OPEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(b:real^3) <= y /\ norm(c:real^3) <= w
    ==> norm(a + (b - c)) <= norm a + y + w`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`LENGTH(l:num list)`; `&1`; `ns_local_domain h q0`;
                   `\z. ns_curl AJ z + BJ z`; `\z. ns_curl eA z + eB z`;
                   `pJ:real^(3,1)finite_sum->real^1`; `ep:real^(3,1)finite_sum->real^1`;
                   `z:real^(3,1)finite_sum`; `U:real`; `E:real`] NS_PF_SUM_RESID_DIFF_JET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL; ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
    DISCH_THEN(MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
    ASM_REWRITE_TAC[LE_REFL; REAL_ABS_NUM] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_XX h (z:real^(3,1)finite_sum) < X0` THENL
   [SUBGOAL_THEN `iterated_partial l (ns_stress_div (eTt:real^(3,1)finite_sum->real^1) eTz) z =
                  vec 0` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_P55L54_SDIV_ITER_ZERO THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `ns_local_domain h q0`; `X0:real`] THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(z:real^(3,1)finite_sum) IN ns_local_domain h q0` THEN
      SIMP_TAC[ns_local_domain; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[NORM_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `q0:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * ns_qq h z * X0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * ns_qq h z * X0 <= fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2 =
                  &2 * ns_qq h z * ns_XX h z` SUBST1_TAC THENL
     [REWRITE_TAC[ns_XX; ns_rr2] THEN UNDISCH_TAC `&0 < ns_qq h z` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2`
  ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "SD" (MP_TAC o SPECL
   [`ns_local_domain h q0 INTER
     {z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}`;
    `eTt:real^(3,1)finite_sum->real^1`; `eTz:real^(3,1)finite_sum->real^1`;
    `z:real^(3,1)finite_sum`; `E:real`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_INTER; NS_P55L54_RPOS_OPEN; INTER_SUBSET; IN_INTER; IN_ELIM_THM] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `ns_local_domain h q0` THEN ASM_REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> max (&1) x <= max (&1) y`) THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[]]);;

print_string "NS_P55L54_F4B_LOADED\n";;

(* Arithmetic for the flatness: the partial-sum residual with its log factor *)
(* and flat remainder, and the stress term with 1/r <= (2 q X0)^(-1/2).       *)
let NS_P55L54_FLAT_ARITH1 = prove
 (`!q C x P Clr C' e M.
     &0 < q /\ q <= &1 /\ &0 <= Clr /\ (&1 + abs(log q)) pow P <= Clr * q rpow (--(&1)) /\
     &M + &1 <= x /\ abs e <= C' * q pow M
     ==> C * q rpow x * (&1 + abs(log q)) pow P + e <= (abs C * Clr + abs C') * q pow M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (&1 + abs(log q)) pow P` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= q rpow x /\ &0 <= q pow M` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_POW_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `q rpow x * q rpow (--(&1)) <= q pow M` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD; GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_INV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `q rpow x * (&1 + abs(log q)) pow P <= Clr * q pow M` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `q rpow x * (Clr * q rpow (--(&1)))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[REAL_ARITH `a * b * c = b * a * c`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `C * q rpow x * (&1 + abs(log q)) pow P <= abs C * Clr * q pow M` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs C * q rpow x * (&1 + abs(log q)) pow P` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `e <= abs C' * q pow M` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `C' * q pow M` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_P55L54_FLAT_ARITH2 = prove
 (`!q X0 Cs m G M.
     &0 < q /\ q <= &1 /\ &0 < X0 /\ &0 <= Cs /\ &M + (&m + &1) / &2 <= G
     ==> Cs * max (&1) (inv(sqrt(&2 * q * X0))) pow (1 + m) * (&4 * q rpow G) <=
         (&4 * Cs * (&1 + inv(sqrt(&2 * X0))) pow (1 + m)) * q pow M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `inv(sqrt(&2 * q * X0)) = inv(sqrt(&2 * X0)) * q rpow (--(&1 / &2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_NEG] THEN ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[GSYM REAL_INV_MUL; GSYM SQRT_MUL] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `c0 = inv(sqrt(&2 * X0))` THEN
  SUBGOAL_THEN `&0 <= c0` ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC SQRT_POS_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Q = q rpow (--(&1 / &2))` THEN
  SUBGOAL_THEN `&1 <= Q` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC NS_PF_SUM_RPOW_NEG_GE1 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `max (&1) (c0 * Q) <= (&1 + c0) * Q` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_MAX_LE] THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `Q:real` THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `max (&1) (c0 * Q) pow (1 + m) <= (&1 + c0) pow (1 + m) * Q pow (1 + m)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Q pow (1 + m) * q rpow G <= q pow M` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE; GSYM RPOW_ADD] THEN
    MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Q pow (1 + m) /\ &0 <= q rpow G /\ &0 <= (&1 + c0) pow (1 + m) /\
                &0 <= max (&1) (c0 * Q) pow (1 + m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_POW_LE] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `Cs * ((&1 + c0) pow (1 + m) * Q pow (1 + m)) * (&4 * q rpow G)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&4 * Cs * (&1 + c0) pow (1 + m)) * (Q pow (1 + m) * q rpow G)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]);;

(* The cut-sum fields are the partial sums plus the tails.                    *)
let NS_P55L54_SPLIT_FUN = prove
 (`!J h (chi:real->real) (a:num->real) (X0:real^(3,1)finite_sum->real^N)
    (X:num->real^(3,1)finite_sum->real^N).
     (\z. X0 z + ns_pfs_cut h chi a X z) =
     (\z. (X0 z + vsum(1..J) (\j. X j z)) + (ns_pfs_cut h chi a X z - vsum(1..J) (\j. X j z)))`,
  REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC);;

print_string "NS_P55L54_F4C_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: (R4) the flatness (5.36) of the slow residual of the cut     *)
(* sums on every open W in the domain, from the bounds (5.38) of the base,    *)
(* the residual hypothesis (5.33) on the partial sums, the tails (5.35) and   *)
(* the comparison NS_P55L54_FLAT_CORE.  For (l, M): J with                   *)
(* g_(J+1)/2 - L(m+3) >= M + KU + (m+1)/2 and rho_J >= M + 1 + KF(m).        *)
(* ========================================================================= *)

(* Partial sums: smoothness and vanishing.                                    *)
let NS_P55L54_PSUM_SMOOTH = prove
 (`!s (X0:real^(3,1)finite_sum->real^N) (X:num->real^(3,1)finite_sum->real^N) J.
     open s /\ smooth_map_on s X0 /\ (!j. 1 <= j ==> smooth_map_on s (X j))
     ==> smooth_map_on s (\z. X0 z + vsum(1..J) (\j. X j z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]);;

let NS_P55L54_PSUM_ZERO = prove
 (`!(X0:real^(3,1)finite_sum->real^N) (X:num->real^(3,1)finite_sum->real^N) J z.
     X0 z = vec 0 /\ (!j. 1 <= j ==> X j z = vec 0)
     ==> X0 z + vsum(1..J) (\j. X j z) = vec 0`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN ASM_SIMP_TAC[IN_NUMSEG]);;

let NS_P55L54_FLAT = prove
 (`!h q0 (g:num->real) (ell:num->real) (a:num->real)
    (A:num->real^(3,1)finite_sum->real^3) (B:num->real^(3,1)finite_sum->real^3)
    (p:num->real^(3,1)finite_sum->real^1) (Tth:num->real^(3,1)finite_sum->real^1)
    (Tz:num->real^(3,1)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < q0 /\ q0 <= &1 /\
     (!j. 1 <= j ==> &0 < g j) /\ (!i j. 1 <= i /\ i <= j ==> g i <= g j) /\
     (!M. ?j. M <= g j) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     (!j. 1 <= j
          ==> smooth_map_on (ns_local_domain h q0) (A j) /\
              smooth_map_on (ns_local_domain h q0) (B j) /\
              smooth_map_on (ns_local_domain h q0) (p j) /\
              smooth_map_on (ns_local_domain h q0) (Tth j) /\
              smooth_map_on (ns_local_domain h q0) (Tz j)) /\
     (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C b. !z. z IN ns_local_domain h q0
                          ==> norm(iterated_partial l (A j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (g j - ell(LENGTH l)) /\
                              norm(iterated_partial l (B j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (g j - ell(LENGTH l))) /\
     (!J l z. 1 <= J /\ ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= J + 1 /\
              z IN ns_local_domain h q0 /\ ns_qq h z < inv(&2 * a J)
              ==> norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a A z - vsum(1..J) (\j. A j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a B z - vsum(1..J) (\j. B j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a p z - vsum(1..J) (\j. p j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a Tth z - vsum(1..J) (\j. Tth j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a Tz z - vsum(1..J) (\j. Tz j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)))
     ==> (!(A0:real^(3,1)finite_sum->real^3) (B0:real^(3,1)finite_sum->real^3)
               (p0:real^(3,1)finite_sum->real^1) (Tth0:real^(3,1)finite_sum->real^1)
               (Tz0:real^(3,1)finite_sum->real^1) W X0 (rho:num->real) (KF:num->real)
               (E:num->(num)list->real^(3,1)finite_sum->real).
                open W /\ W SUBSET ns_local_domain h q0 /\ &0 < X0 /\
                smooth_map_on (ns_local_domain h q0) A0 /\
                smooth_map_on (ns_local_domain h q0) B0 /\
                smooth_map_on (ns_local_domain h q0) p0 /\
                smooth_map_on (ns_local_domain h q0) Tth0 /\
                smooth_map_on (ns_local_domain h q0) Tz0 /\
                (!z. z IN ns_local_domain h q0 /\ ns_XX h z < X0
                     ==> Tth0 z = vec 0 /\ Tz0 z = vec 0 /\
                         !j. 1 <= j ==> Tth j z = vec 0 /\ Tz j z = vec 0) /\
                (!l. ALL (\i. 1 <= i /\ i <= 4) l
                     ==> ?C K P. !z. z IN W
                                     ==> norm(iterated_partial l A0 z) <=
                                         C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P /\
                                         norm(iterated_partial l B0 z) <=
                                         C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P /\
                                         norm(iterated_partial l p0 z) <=
                                         C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P /\
                                         norm(iterated_partial l Tth0 z) <=
                                         C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P /\
                                         norm(iterated_partial l Tz0 z) <=
                                         C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P) /\
                (!M. ?J. !J'. J <= J' ==> M <= rho J') /\
                (!J l. ALL (\i. 1 <= i /\ i <= 4) l
                       ==> ?C P. !z. z IN W
                                     ==> norm(iterated_partial l
                                           (ns_p55_Fslow (\z. A0 z + vsum(1..J) (\j. A j z))
                                                         (\z. B0 z + vsum(1..J) (\j. B j z))
                                                         (\z. p0 z + vsum(1..J) (\j. p j z))
                                                         (\z. Tth0 z + vsum(1..J) (\j. Tth j z))
                                                         (\z. Tz0 z + vsum(1..J) (\j. Tz j z))) z) <=
                                         C * ns_qq h z rpow (rho J - KF(LENGTH l)) *
                                         (&1 + abs(log(ns_qq h z))) pow P + E J l z) /\
                (!J l N. ?C. !z. z IN W ==> abs(E J l z) <= C * ns_qq h z pow N)
                ==> !l M. ALL (\i. 1 <= i /\ i <= 4) l
                          ==> ?d C. &0 < d /\
                                    !z. z IN W /\ ns_qq h z < d
                                        ==> norm(iterated_partial l
                                              (ns_p55_Fslow (\z. A0 z + ns_pfs_cut h ns_pfs_chi a A z)
                                                            (\z. B0 z + ns_pfs_cut h ns_pfs_chi a B z)
                                                            (\z. p0 z + ns_pfs_cut h ns_pfs_chi a p z)
                                                            (\z. Tth0 z + ns_pfs_cut h ns_pfs_chi a Tth z)
                                                            (\z. Tz0 z + ns_pfs_cut h ns_pfs_chi a Tz z)) z)
                                            <= C * ns_qq h z pow M)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "AB") (LABEL_TAC "TL")) THEN
  MAP_EVERY X_GEN_TAC
   [`A0:real^(3,1)finite_sum->real^3`; `B0:real^(3,1)finite_sum->real^3`;
    `p0:real^(3,1)finite_sum->real^1`; `Tth0:real^(3,1)finite_sum->real^1`;
    `Tz0:real^(3,1)finite_sum->real^1`; `W:real^(3,1)finite_sum->bool`; `X0:real`;
    `rho:num->real`; `KF:num->real`; `E:num->(num)list->real^(3,1)finite_sum->real`] THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "VAN") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "W0") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "RHO") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "RES") (LABEL_TAC "EF")) THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `M:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `open(ns_local_domain h q0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  (* (5.38) for the partial-sum velocity *)
  SUBGOAL_THEN
   `!l1. ALL (\i. 1 <= i /\ i <= 4) l1
         ==> ?C K P. !z. z IN W
                         ==> norm(iterated_partial l1 (A0:real^(3,1)finite_sum->real^3) z) <=
                             C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P /\
                             norm(iterated_partial l1 (B0:real^(3,1)finite_sum->real^3) z) <=
                             C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P`
  ASSUME_TAC THENL
   [X_GEN_TAC `l1:num list` THEN DISCH_TAC THEN
    USE_THEN "W0" (MP_TAC o SPEC `l1:num list`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `q0:real`; `W:real^(3,1)finite_sum->bool`;
                 `A0:real^(3,1)finite_sum->real^3`; `B0:real^(3,1)finite_sum->real^3`;
                 `A:num->real^(3,1)finite_sum->real^3`; `B:num->real^(3,1)finite_sum->real^3`;
                 `g:num->real`; `ell:num->real`; `LENGTH(l:num list)`] NS_P55L54_PREFIX_JET) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `KU:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "UJ"))) THEN
  (* the stress divergence constant *)
  MP_TAC(SPEC `LENGTH(l:num list)` NS_P55L54_SDIV_JET) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cs:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "SD"))) THEN
  (* the truncation J *)
  MP_TAC(SPEC `g:num->real` NS_PF_SUM_GAIN_EVENTUALLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `J0:num` STRIP_ASSUME_TAC o
    SPEC `&2 * (&M + KU + (&(LENGTH(l:num list)) + &1) / &2 +
                ns_pfs_loss ell (LENGTH(l:num list) + 3))`) THEN
  USE_THEN "RHO" (X_CHOOSE_TAC `J1:num` o
    SPEC `&M + &1 + (KF:num->real)(LENGTH(l:num list))`) THEN
  ABBREV_TAC `J = J0 + J1 + LENGTH(l:num list) + 2` THEN
  SUBGOAL_THEN `1 <= J /\ LENGTH(l:num list) + 2 <= J /\ J0 <= SUC J /\ J1 <= J`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "J" THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `G = g(SUC J) / &2 - ns_pfs_loss ell (LENGTH(l:num list) + 3)` THEN
  SUBGOAL_THEN `&M + KU + (&(LENGTH(l:num list)) + &1) / &2 <= G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    SUBGOAL_THEN `&2 * (&M + KU + (&(LENGTH(l:num list)) + &1) / &2 +
                        ns_pfs_loss ell (LENGTH(l:num list) + 3)) <= g(SUC J)`
    MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&M + &1 + (KF:num->real)(LENGTH(l:num list)) <= (rho:num->real) J`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "UJ" (X_CHOOSE_THEN `CU:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "UJJ")) o
                 SPEC `J:num`) THEN
  USE_THEN "RES" (MP_TAC o SPECL [`J:num`; `l:num list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cr:real` (X_CHOOSE_THEN `Pr:num` (LABEL_TAC "RJ"))) THEN
  USE_THEN "EF" (X_CHOOSE_THEN `C1:real` (LABEL_TAC "EJ") o
                 SPECL [`J:num`; `l:num list`; `M:num`]) THEN
  MP_TAC(SPECL [`Pr:num`; `&1`] NS_PF_SUM_LOG_ABSORB) THEN REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `Clr:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < (a:num->real) J` ASSUME_TAC THENL
   [MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_POS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `inv(&2 * (a:num->real) J) / &2` THEN
  EXISTS_TAC `(abs Cr * Clr + abs C1) +
              (&10 * &2 pow (LENGTH(l:num list)) * &2) * &4 * (&5 + CU) +
              &4 * Cs * (&1 + inv(sqrt(&2 * X0))) pow (1 + LENGTH(l:num list))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN ns_local_domain h q0` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `q0:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_qq h z < inv(&2 * (a:num->real) J) /\ ns_qq h z <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `inv(&2 * (a:num->real) J) / &2` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> x / &2 < x`) THEN
      REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the tails at z *)
  MP_TAC(ISPECL [`h:real`; `q0:real`; `a:num->real`; `A:num->real^(3,1)finite_sum->real^3`;
                 `B:num->real^(3,1)finite_sum->real^3`; `p:num->real^(3,1)finite_sum->real^1`;
                 `Tth:num->real^(3,1)finite_sum->real^1`; `Tz:num->real^(3,1)finite_sum->real^1`;
                 `g:num->real`; `ell:num->real`; `J:num`; `LENGTH(l:num list)`;
                 `z:real^(3,1)finite_sum`] NS_P55L54_TAIL_JETS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* smoothness and vanishing of the pieces *)
  SUBGOAL_THEN
   `!(X0:real^(3,1)finite_sum->real^3) (X:num->real^(3,1)finite_sum->real^3).
      smooth_map_on (ns_local_domain h q0) X0 /\
      (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (X j))
      ==> smooth_map_on (ns_local_domain h q0) (\z. X0 z + vsum(1..J) (\j. X j z)) /\
          smooth_map_on (ns_local_domain h q0)
            (\z. ns_pfs_cut h ns_pfs_chi a X z - vsum(1..J) (\j. X j z))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC NS_P55L54_PSUM_SMOOTH THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_P55L54_TAIL_SMOOTH THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(X0:real^(3,1)finite_sum->real^1) (X:num->real^(3,1)finite_sum->real^1).
      smooth_map_on (ns_local_domain h q0) X0 /\
      (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (X j))
      ==> smooth_map_on (ns_local_domain h q0) (\z. X0 z + vsum(1..J) (\j. X j z)) /\
          smooth_map_on (ns_local_domain h q0)
            (\z. ns_pfs_cut h ns_pfs_chi a X z - vsum(1..J) (\j. X j z))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC NS_P55L54_PSUM_SMOOTH THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_P55L54_TAIL_SMOOTH THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SPEC `J:num` NS_P55L54_SPLIT_FUN] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`h:real`; `q0:real`; `X0:real`;
    `\z. (A0:real^(3,1)finite_sum->real^3) z + vsum(1..J) (\j. (A:num->real^(3,1)finite_sum->real^3) j z)`;
    `\z. (B0:real^(3,1)finite_sum->real^3) z + vsum(1..J) (\j. (B:num->real^(3,1)finite_sum->real^3) j z)`;
    `\z. (p0:real^(3,1)finite_sum->real^1) z + vsum(1..J) (\j. (p:num->real^(3,1)finite_sum->real^1) j z)`;
    `\z. (Tth0:real^(3,1)finite_sum->real^1) z + vsum(1..J) (\j. (Tth:num->real^(3,1)finite_sum->real^1) j z)`;
    `\z. (Tz0:real^(3,1)finite_sum->real^1) z + vsum(1..J) (\j. (Tz:num->real^(3,1)finite_sum->real^1) j z)`;
    `\z. ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z - vsum(1..J) (\j. A j z)`;
    `\z. ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z - vsum(1..J) (\j. B j z)`;
    `\z. ns_pfs_cut h ns_pfs_chi a (p:num->real^(3,1)finite_sum->real^1) z - vsum(1..J) (\j. p j z)`;
    `\z. ns_pfs_cut h ns_pfs_chi a (Tth:num->real^(3,1)finite_sum->real^1) z - vsum(1..J) (\j. Tth j z)`;
    `\z. ns_pfs_cut h ns_pfs_chi a (Tz:num->real^(3,1)finite_sum->real^1) z - vsum(1..J) (\j. Tz j z)`;
    `Cs:real`; `l:num list`; `z:real^(3,1)finite_sum`;
    `CU * ns_qq h z rpow (--KU)`; `&4 * ns_qq h z rpow G`] NS_P55L54_FLAT_CORE)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ETA_AX; NS_P55L54_TAIL_SMOOTH] THEN REPEAT CONJ_TAC THEN
    TRY(USE_THEN "SD" ACCEPT_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_POS] THEN NO_TAC) THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    USE_THEN "VAN" (MP_TAC o SPEC `y:real^(3,1)finite_sum`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[VECTOR_ADD_LID; VSUM_EQ_0; IN_NUMSEG; NS_PF_SUM_TAIL_ZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `y <= c1 * Q /\ r <= c2 * Q /\ s <= c3 * Q ==> x <= y + r + s ==> x <= (c1 + c2 + c3) * Q`) THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `Cr * ns_qq h z rpow ((rho:num->real) J - (KF:num->real)(LENGTH(l:num list))) *
      (&1 + abs(log(ns_qq h z))) pow Pr +
      (E:num->(num)list->real^(3,1)finite_sum->real) J l z` THEN
    CONJ_TAC THENL [USE_THEN "RJ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_P55L54_FLAT_ARITH1 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    USE_THEN "EJ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`ns_qq h z`; `G:real`; `KU:real`; `M:num`;
                  `&10 * &2 pow (LENGTH(l:num list)) * &2`; `CU:real`] NS_PF_SUM_FLAT_ARITH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS];
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P55L54_FLAT_ARITH2 THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_P55L54_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: (R5) bounded jets on compact x-sets with c <= q <= c'        *)
(* (Prop 5.5, Step 4).  Only finitely many cut terms live there; beyond      *)
(* (1/a_1 + q0)/2 every cut term vanishes near the point, so c' may exceed   *)
(* q0.  The slow residual: the residual by NS_PF_SUM_RESID_DIFF_JET at u = 0 *)
(* and the stress divergence by NS_P55L54_SDIV_JET, since r^2 = 2 q X >=    *)
(* 2 c X0 where the stresses live.                                           *)
(* ========================================================================= *)

(* Jets of the cut sum of one family on c <= q <= c', x in K0.              *)
let NS_P55L54_CUTJET = prove
 (`!h q0 (a:num->real) (X:num->real^(3,1)finite_sum->real^N) K0 c c'.
     &0 < h /\ h < &1 / &2 /\ &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\ inv(a 1) < q0 /\
     (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (X j)) /\ &0 < c /\ c <= c' /\
     (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                        c <= ns_qq h z /\ ns_qq h z <= c' /\ ns_qq h z < q0
                        ==> norm(iterated_partial l (X j) z) <= M)
     ==> !l. ALL (\i. 1 <= i /\ i <= 4) l
             ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                         c <= ns_qq h z /\ ns_qq h z <= c'
                         ==> norm(iterated_partial l (ns_pfs_cut h ns_pfs_chi a X) z) <= M`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "XJ") THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC NS_PF_SUM_CHI_PROPS THEN STRIP_TAC THEN
  ABBREV_TAC `c2 = (inv((a:num->real) 1) + q0) / &2` THEN
  SUBGOAL_THEN `inv((a:num->real) 1) < c2 /\ c2 < q0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c2" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. drop(sndcart z) < &1 /\ c2 < ns_qq h z
        ==> iterated_partial l (ns_pfs_cut h ns_pfs_chi a (X:num->real^(3,1)finite_sum->real^N)) z =
            vec 0`
  (LABEL_TAC "Z") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TEXT_ITERATED_PARTIAL_ZERO_OPEN THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ inv((a:num->real) 1) < ns_qq h z}` THEN
    ASM_SIMP_TAC[NS_PF_SUM_OPEN_QQ_GT; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SUM_CUT_ZERO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `c2 < c` THENL
   [EXISTS_TAC `&0` THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `iterated_partial l (ns_pfs_cut h ns_pfs_chi a (X:num->real^(3,1)finite_sum->real^N)) z = vec 0`
    SUBST1_TAC THENL
     [USE_THEN "Z" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[NORM_0; REAL_LE_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `q0:real`; `ns_pfs_chi`; `a:num->real`;
                 `X:num->real^(3,1)finite_sum->real^N`; `\z:real^(3,1)finite_sum. fstcart z IN K0`;
                 `c:real`; `min c' c2`] NS_PF_SUM_CUT_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `l1:num list`] THEN STRIP_TAC THEN
    USE_THEN "XJ" (MP_TAC o SPECL [`j:num`; `l1:num list`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:real` (LABEL_TAC "M")) THEN EXISTS_TAC `M:real` THEN
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "M" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:real` (LABEL_TAC "M1")) THEN EXISTS_TAC `abs M1` THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  ASM_CASES_TAC `c2 < ns_qq h z` THENL
   [SUBGOAL_THEN
     `iterated_partial l (ns_pfs_cut h ns_pfs_chi a (X:num->real^(3,1)finite_sum->real^N)) z = vec 0`
    SUBST1_TAC THENL
     [USE_THEN "Z" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REWRITE_TAC[NORM_0; REAL_ABS_POS]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `M1:real` THEN REWRITE_TAC[REAL_ABS_LE] THEN
  USE_THEN "M1" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC);;

(* The residual of the zero field vanishes.                                   *)
let NS_P55L54_RESID_ZERO = prove
 (`!nu (z:real^(3,1)finite_sum).
     ns_residual nu (\z:real^(3,1)finite_sum. vec 0:real^3) (\z. vec 0:real^1) z = vec 0`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!j. partial_derivative j (\z:real^(3,1)finite_sum. vec 0:real^3) = (\z. vec 0)`
  ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_residual; ns_laplacian; ns_grad; PARTIAL_DERIVATIVE_CONST;
                  VEC_COMPONENT; VECTOR_MUL_LZERO; VECTOR_MUL_RZERO; VSUM_0; DROP_VEC] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; VEC_COMPONENT; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* Pointwise jets of the residual from those of velocity and pressure.        *)
let NS_P55L54_RESID_JET = prove
 (`!m s (u:real^(3,1)finite_sum->real^3) (pp:real^(3,1)finite_sum->real^1) z E.
     open s /\ z IN s /\ smooth_map_on s u /\ smooth_map_on s pp /\ &0 <= E /\
     ns_jet_bound (SUC(SUC m)) {z} u E /\ ns_jet_bound (SUC m) {z} pp E
     ==> ns_jet_bound m {z} (ns_residual (&1) u pp) (&10 * &2 pow m * &2 * E * (&1 + E))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `&1`; `s:real^(3,1)finite_sum->bool`;
                 `\z:real^(3,1)finite_sum. vec 0:real^3`; `u:real^(3,1)finite_sum->real^3`;
                 `\z:real^(3,1)finite_sum. vec 0:real^1`; `pp:real^(3,1)finite_sum->real^1`;
                 `z:real^(3,1)finite_sum`; `&0`; `E:real`] NS_PF_SUM_RESID_DIFF_JET) THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; REAL_LE_REFL] THEN
  MP_TAC(ISPECL [`SUC m`; `{z:real^(3,1)finite_sum}`; `vec 0:real^3`] NS_PF_SUM_JET_CONST) THEN
  REWRITE_TAC[NORM_0] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[VECTOR_ADD_LID; ETA_AX; NS_P55L54_RESID_ZERO; VECTOR_SUB_RZERO; REAL_ABS_NUM] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

print_string "NS_P55L54_F6A_LOADED\n";;

(* Jets of base plus cut sum of one family on c <= q <= c', x in K0.         *)
let NS_P55L54_FAMJET = prove
 (`!h q0 (a:num->real) (X0:real^(3,1)finite_sum->real^N) (X:num->real^(3,1)finite_sum->real^N)
    K0 c c'.
     &0 < h /\ h < &1 / &2 /\ &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\ inv(a 1) < q0 /\
     (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (X j)) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} X0 /\ &0 < c /\ c <= c' /\
     (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                      c <= ns_qq h z /\ ns_qq h z <= c'
                      ==> norm(iterated_partial l X0 z) <= M) /\
     (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                        c <= ns_qq h z /\ ns_qq h z <= c' /\ ns_qq h z < q0
                        ==> norm(iterated_partial l (X j) z) <= M)
     ==> !l. ALL (\i. 1 <= i /\ i <= 4) l
             ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                         c <= ns_qq h z /\ ns_qq h z <= c'
                         ==> norm(iterated_partial l
                                    (\z. X0 z + ns_pfs_cut h ns_pfs_chi a X z) z) <= M`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 9 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "B0") (LABEL_TAC "XJ")) THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC NS_PF_SUM_CHI_PROPS THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `q0:real`; `a:num->real`; `X:num->real^(3,1)finite_sum->real^N`;
                 `K0:real^3->bool`; `c:real`; `c':real`] NS_P55L54_CUTJET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:real` (LABEL_TAC "M1")) THEN
  USE_THEN "B0" (MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:real` (LABEL_TAC "M0")) THEN
  EXISTS_TAC `M0 + M1:real` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                  (ns_pfs_cut h ns_pfs_chi a (X:num->real^(3,1)finite_sum->real^N))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `q0:real`; `ns_pfs_chi`; `a:num->real`;
                   `X:num->real^(3,1)finite_sum->real^N`] NS_PF_SUM_CUT_SMOOTH) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                 `X0:real^(3,1)finite_sum->real^N`;
                 `ns_pfs_cut h ns_pfs_chi a (X:num->real^(3,1)finite_sum->real^N)`]
         NS_JET_ITERATED_PARTIAL_ADD) THEN
  ASM_REWRITE_TAC[NS_QSCALE_OPEN_TIME] THEN
  DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(NORM_ARITH `norm(x:real^N) <= a /\ norm(y:real^N) <= b ==> norm(x + y) <= a + b`) THEN
  CONJ_TAC THENL
   [USE_THEN "M0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "M1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* A cut sum vanishes at points of t < 1 where the increments vanish (in the *)
(* domain), when 1/a_1 < q0.                                                   *)
let NS_P55L54_CUT_ZERO_X0 = prove
 (`!h q0 (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N) y.
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\ inv(a 1) < q0 /\ drop(sndcart y) < &1 /\
     (y IN ns_local_domain h q0 ==> !j. 1 <= j ==> X j y = vec 0)
     ==> ns_pfs_cut h chi a X y = vec 0`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `ns_qq h y < q0` THENL
   [SUBGOAL_THEN `!j. 1 <= j ==> (X:num->real^(3,1)finite_sum->real^N) j y = vec 0`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ns_local_domain; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[ns_pfs_cut] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    ASM_SIMP_TAC[IN_ELIM_THM; VECTOR_MUL_RZERO];
    MATCH_MP_TAC NS_PF_SUM_CUT_ZERO THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_P55L54_F6B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: (R5) assembled: the five fields and the slow residual of the *)
(* cut sums have bounded jets on compact x-sets with c <= q <= c'.            *)
(* ========================================================================= *)

(* The cut sum is smooth on t < 1 when 1/a_1 < q0.                           *)
let NS_P55L54_CUT_SMOOTH_T1 = prove
 (`!h q0 (a:num->real) (X:num->real^(3,1)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\ inv(a 1) < q0 /\
     (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (X j))
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                       (ns_pfs_cut h ns_pfs_chi a X)`,
  REPEAT STRIP_TAC THEN MP_TAC NS_PF_SUM_CHI_PROPS THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `q0:real`; `ns_pfs_chi`; `a:num->real`;
                 `X:num->real^(3,1)finite_sum->real^N`] NS_PF_SUM_CUT_SMOOTH) THEN
  ASM_SIMP_TAC[]);;

let NS_P55L54_COMPACT = prove
 (`!h q0 (a:num->real) (A:num->real^(3,1)finite_sum->real^3)
    (B:num->real^(3,1)finite_sum->real^3) (p:num->real^(3,1)finite_sum->real^1)
    (Tth:num->real^(3,1)finite_sum->real^1) (Tz:num->real^(3,1)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\ inv(a 1) < q0 /\
     (!j. 1 <= j
          ==> smooth_map_on (ns_local_domain h q0) (A j) /\
              smooth_map_on (ns_local_domain h q0) (B j) /\
              smooth_map_on (ns_local_domain h q0) (p j) /\
              smooth_map_on (ns_local_domain h q0) (Tth j) /\
              smooth_map_on (ns_local_domain h q0) (Tz j))
     ==> (!(A0:real^(3,1)finite_sum->real^3) (B0:real^(3,1)finite_sum->real^3)
               (p0:real^(3,1)finite_sum->real^1) (Tth0:real^(3,1)finite_sum->real^1)
               (Tz0:real^(3,1)finite_sum->real^1) K0 c c' X0.
                compact K0 /\ &0 < c /\ c <= c' /\ &0 < X0 /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} A0 /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} B0 /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} p0 /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tth0 /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tz0 /\
                (!z. drop(sndcart z) < &1 /\ ns_XX h z < X0
                     ==> Tth0 z = vec 0 /\ Tz0 z = vec 0) /\
                (!z. z IN ns_local_domain h q0 /\ ns_XX h z < X0
                     ==> !j. 1 <= j ==> Tth j z = vec 0 /\ Tz j z = vec 0) /\
                (!l. ALL (\i. 1 <= i /\ i <= 4) l
                     ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                                 c <= ns_qq h z /\ ns_qq h z <= c'
                                 ==> norm(iterated_partial l A0 z) <= M /\
                                     norm(iterated_partial l B0 z) <= M /\
                                     norm(iterated_partial l p0 z) <= M /\
                                     norm(iterated_partial l Tth0 z) <= M /\
                                     norm(iterated_partial l Tz0 z) <= M) /\
                (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
                       ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                                   c <= ns_qq h z /\ ns_qq h z <= c' /\ ns_qq h z < q0
                                   ==> norm(iterated_partial l (A j) z) <= M /\
                                       norm(iterated_partial l (B j) z) <= M /\
                                       norm(iterated_partial l (p j) z) <= M /\
                                       norm(iterated_partial l (Tth j) z) <= M /\
                                       norm(iterated_partial l (Tz j) z) <= M)
                ==> !l. ALL (\i. 1 <= i /\ i <= 4) l
                        ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                                    c <= ns_qq h z /\ ns_qq h z <= c'
                                    ==> norm(iterated_partial l (\z. A0 z + ns_pfs_cut h ns_pfs_chi a A z) z) <= M /\
                                        norm(iterated_partial l (\z. B0 z + ns_pfs_cut h ns_pfs_chi a B z) z) <= M /\
                                        norm(iterated_partial l (\z. p0 z + ns_pfs_cut h ns_pfs_chi a p z) z) <= M /\
                                        norm(iterated_partial l (\z. Tth0 z + ns_pfs_cut h ns_pfs_chi a Tth z) z) <= M /\
                                        norm(iterated_partial l (\z. Tz0 z + ns_pfs_cut h ns_pfs_chi a Tz z) z) <= M /\
                                        norm(iterated_partial l
                                               (ns_p55_Fslow (\z. A0 z + ns_pfs_cut h ns_pfs_chi a A z)
                                                             (\z. B0 z + ns_pfs_cut h ns_pfs_chi a B z)
                                                             (\z. p0 z + ns_pfs_cut h ns_pfs_chi a p z)
                                                             (\z. Tth0 z + ns_pfs_cut h ns_pfs_chi a Tth z)
                                                             (\z. Tz0 z + ns_pfs_cut h ns_pfs_chi a Tz z)) z)
                                        <= M)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "SM") THEN
  MAP_EVERY X_GEN_TAC
   [`A0:real^(3,1)finite_sum->real^3`; `B0:real^(3,1)finite_sum->real^3`;
    `p0:real^(3,1)finite_sum->real^1`; `Tth0:real^(3,1)finite_sum->real^1`;
    `Tz0:real^(3,1)finite_sum->real^1`; `K0:real^3->bool`; `c:real`; `c':real`; `X0:real`] THEN
  REPLICATE_TAC 9 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "BV") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IV") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "BJ") (LABEL_TAC "IJ")) THEN
  MP_TAC NS_PF_SUM_CHI_PROPS THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'
                      ==> norm(iterated_partial l (A0:real^(3,1)finite_sum->real^3) z) <= M) /\
    (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'
                      ==> norm(iterated_partial l (B0:real^(3,1)finite_sum->real^3) z) <= M) /\
    (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'
                      ==> norm(iterated_partial l (p0:real^(3,1)finite_sum->real^1) z) <= M) /\
    (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'
                      ==> norm(iterated_partial l (Tth0:real^(3,1)finite_sum->real^1) z) <= M) /\
    (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'
                      ==> norm(iterated_partial l (Tz0:real^(3,1)finite_sum->real^1) z) <= M)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    USE_THEN "BJ" (MP_TAC o SPEC `l:num list`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c' /\ ns_qq h z < q0
                      ==> norm(iterated_partial l ((A:num->real^(3,1)finite_sum->real^3) j) z) <= M) /\
    (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c' /\ ns_qq h z < q0
                      ==> norm(iterated_partial l ((B:num->real^(3,1)finite_sum->real^3) j) z) <= M) /\
    (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c' /\ ns_qq h z < q0
                      ==> norm(iterated_partial l ((p:num->real^(3,1)finite_sum->real^1) j) z) <= M) /\
    (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c' /\ ns_qq h z < q0
                      ==> norm(iterated_partial l ((Tth:num->real^(3,1)finite_sum->real^1) j) z) <= M) /\
    (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c' /\ ns_qq h z < q0
                      ==> norm(iterated_partial l ((Tz:num->real^(3,1)finite_sum->real^1) j) z) <= M)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`j:num`; `l:num list`] THEN DISCH_TAC THEN
    USE_THEN "IJ" (MP_TAC o SPECL [`j:num`; `l:num list`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'
                      ==> norm(iterated_partial l (\z. (A0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z) z) <= M) /\
    (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'
                      ==> norm(iterated_partial l (\z. (B0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z) z) <= M) /\
    (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'
                      ==> norm(iterated_partial l (\z. (p0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (p:num->real^(3,1)finite_sum->real^1) z) z) <= M) /\
    (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'
                      ==> norm(iterated_partial l (\z. (Tth0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tth:num->real^(3,1)finite_sum->real^1) z) z) <= M) /\
    (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?M. !z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'
                      ==> norm(iterated_partial l (\z. (Tz0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tz:num->real^(3,1)finite_sum->real^1) z) z) <= M)`
  (fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
    (zip ["FA";"FB";"FP";"FT";"FZ"] (CONJUNCTS th))) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_P55L54_FAMJET THEN EXISTS_TAC `q0:real` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  SUBGOAL_THEN `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'} SUBSET
                {z:real^(3,1)finite_sum | drop(sndcart z) < &1}` ASSUME_TAC THENL
   [SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  USE_THEN "FA" (MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `MA0:real` (LABEL_TAC "MA0")) THEN
  MP_TAC(ISPECL [`(\z. (A0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z)`;
                 `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'}`] NS_PF_SUM_UJET) THEN
  REWRITE_TAC[NS_PF_SUM_DIM4; IN_ELIM_THM] THEN
  ANTS_TAC THENL [USE_THEN "FA" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `MA:real` STRIP_ASSUME_TAC o SPEC `SUC(SUC(SUC(LENGTH(l:num list))))`) THEN
  USE_THEN "FB" (MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `MB0:real` (LABEL_TAC "MB0")) THEN
  MP_TAC(ISPECL [`(\z. (B0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z)`;
                 `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'}`] NS_PF_SUM_UJET) THEN
  REWRITE_TAC[NS_PF_SUM_DIM4; IN_ELIM_THM] THEN
  ANTS_TAC THENL [USE_THEN "FB" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `MB:real` STRIP_ASSUME_TAC o SPEC `SUC(SUC(LENGTH(l:num list)))`) THEN
  USE_THEN "FP" (MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `MP0:real` (LABEL_TAC "MP0")) THEN
  MP_TAC(ISPECL [`(\z. (p0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (p:num->real^(3,1)finite_sum->real^1) z)`;
                 `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'}`] NS_PF_SUM_UJET) THEN
  REWRITE_TAC[NS_PF_SUM_DIM4; IN_ELIM_THM] THEN
  ANTS_TAC THENL [USE_THEN "FP" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `MP:real` STRIP_ASSUME_TAC o SPEC `SUC(LENGTH(l:num list))`) THEN
  USE_THEN "FT" (MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `MT0:real` (LABEL_TAC "MT0")) THEN
  MP_TAC(ISPECL [`(\z. (Tth0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tth:num->real^(3,1)finite_sum->real^1) z)`;
                 `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'}`] NS_PF_SUM_UJET) THEN
  REWRITE_TAC[NS_PF_SUM_DIM4; IN_ELIM_THM] THEN
  ANTS_TAC THENL [USE_THEN "FT" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `MT:real` STRIP_ASSUME_TAC o SPEC `SUC(LENGTH(l:num list))`) THEN
  USE_THEN "FZ" (MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `MZ0:real` (LABEL_TAC "MZ0")) THEN
  MP_TAC(ISPECL [`(\z. (Tz0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tz:num->real^(3,1)finite_sum->real^1) z)`;
                 `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'}`] NS_PF_SUM_UJET) THEN
  REWRITE_TAC[NS_PF_SUM_DIM4; IN_ELIM_THM] THEN
  ANTS_TAC THENL [USE_THEN "FZ" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `MZ:real` STRIP_ASSUME_TAC o SPEC `SUC(LENGTH(l:num list))`) THEN
  MP_TAC(SPEC `LENGTH(l:num list)` NS_P55L54_SDIV_JET) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cs:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "SD"))) THEN
  EXISTS_TAC `abs MA0 + abs MB0 + abs MP0 + abs MT0 + abs MZ0 + (&10 * &2 pow (LENGTH(l:num list)) * &2 * (&3 * MA + MB + MP) * (&1 + (&3 * MA + MB + MP)) + Cs * max (&1) (inv(sqrt(&2 * c * X0))) pow (1 + LENGTH(l:num list)) * (MT + MZ))` THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= &10 * &2 pow (LENGTH(l:num list)) * &2 * (&3 * MA + MB + MP) * (&1 + (&3 * MA + MB + MP)) + Cs * max (&1) (inv(sqrt(&2 * c * X0))) pow (1 + LENGTH(l:num list)) * (MT + MZ)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'}` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "MA0" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    USE_THEN "MB0" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    USE_THEN "MP0" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    USE_THEN "MT0" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    USE_THEN "MZ0" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&10 * &2 pow (LENGTH(l:num list)) * &2 * (&3 * MA + MB + MP) * (&1 + (&3 * MA + MB + MP)) + Cs * max (&1) (inv(sqrt(&2 * c * X0))) pow (1 + LENGTH(l:num list)) * (MT + MZ)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  (* smoothness on t < 1 and the vanishing of the stresses where X < X0 *)
  SUBGOAL_THEN `open {z:real^(3,1)finite_sum | drop(sndcart z) < &1}` ASSUME_TAC THENL [REWRITE_TAC[NS_QSCALE_OPEN_TIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (\z. (A0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z) /\ smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (\z. (B0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z) /\ smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (\z. (p0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (p:num->real^(3,1)finite_sum->real^1) z) /\
    smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (\z. (Tth0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tth:num->real^(3,1)finite_sum->real^1) z) /\ smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (\z. (Tz0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tz:num->real^(3,1)finite_sum->real^1) z)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_P55L54_CUT_SMOOTH_T1 THEN EXISTS_TAC `q0:real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:real^(3,1)finite_sum. y IN {z:real^(3,1)finite_sum | drop(sndcart z) < &1} /\ ns_XX h y < X0
        ==> (\z. (Tth0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tth:num->real^(3,1)finite_sum->real^1) z) y = vec 0 /\ (\z. (Tz0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tz:num->real^(3,1)finite_sum->real^1) z) y = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real^(3,1)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN `(Tth0:real^(3,1)finite_sum->real^1) y = vec 0 /\
                  (Tz0:real^(3,1)finite_sum->real^1) y = vec 0` STRIP_ASSUME_TAC THENL
     [USE_THEN "BV" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_P55L54_CUT_ZERO_X0 THEN EXISTS_TAC `q0:real` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "IV" (MP_TAC o SPEC `y:real^(3,1)finite_sum`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_stress_div (\z. (Tth0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tth:num->real^(3,1)finite_sum->real^1) z) (\z. (Tz0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tz:num->real^(3,1)finite_sum->real^1) z))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L54_SDIV_SMOOTH_X0 THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `X0:real`] THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_residual (&1) (\z. ns_curl (\z. (A0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z) z + (\z. (B0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z) z) (\z. (p0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (p:num->real^(3,1)finite_sum->real^1) z))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_NS_RESIDUAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_NS_CURL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the decomposition *)
  SUBGOAL_THEN
   `ns_p55_Fslow (\z. (A0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z) (\z. (B0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z) (\z. (p0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (p:num->real^(3,1)finite_sum->real^1) z) (\z. (Tth0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tth:num->real^(3,1)finite_sum->real^1) z) (\z. (Tz0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tz:num->real^(3,1)finite_sum->real^1) z) = (\y. ns_residual (&1) (\z. ns_curl (\z. (A0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z) z + (\z. (B0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z) z) (\z. (p0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (p:num->real^(3,1)finite_sum->real^1) z) y - ns_stress_div (\z. (Tth0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tth:num->real^(3,1)finite_sum->real^1) z) (\z. (Tz0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tz:num->real^(3,1)finite_sum->real^1) z) y)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55_Fslow]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`; `ns_residual (&1) (\z. ns_curl (\z. (A0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z) z + (\z. (B0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z) z) (\z. (p0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (p:num->real^(3,1)finite_sum->real^1) z)`; `ns_stress_div (\z. (Tth0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tth:num->real^(3,1)finite_sum->real^1) z) (\z. (Tz0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tz:num->real^(3,1)finite_sum->real^1) z)`]
         TEXT_ITERATED_PARTIAL_SUB_OPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x:real^3) <= a /\ norm(y:real^3) <= b ==> norm(x - y) <= a + b`) THEN
  SUBGOAL_THEN `{z:real^(3,1)finite_sum} SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'}` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SING_SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`LENGTH(l:num list)`; `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`; `(\z. ns_curl (\z. (A0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z) z + (\z. (B0:real^(3,1)finite_sum->real^3) z + ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z) z)`; `(\z. (p0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (p:num->real^(3,1)finite_sum->real^1) z)`; `z:real^(3,1)finite_sum`;
                   `&3 * MA + MB + MP`] NS_P55L54_RESID_JET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_NS_CURL THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `&3 * MA + MB` THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
        ASM_SIMP_TAC[SING_SUBSET; IN_ELIM_THM; SMOOTH_MAP_ON_NS_CURL; ETA_AX] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC NS_PF_SUM_JET_CURL_SUB THEN EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
          ASM_SIMP_TAC[SING_SUBSET; IN_ELIM_THM];
          ALL_TAC] THEN
        MATCH_MP_TAC NS_PF_SUM_JET_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'}` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `MP:real` THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        MATCH_MP_TAC NS_PF_SUM_JET_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'}` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
    DISCH_THEN(MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
    ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_XX h (z:real^(3,1)finite_sum) < X0` THENL
   [SUBGOAL_THEN `iterated_partial l (ns_stress_div (\z. (Tth0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tth:num->real^(3,1)finite_sum->real^1) z) (\z. (Tz0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tz:num->real^(3,1)finite_sum->real^1) z)) z = vec 0` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_P55L54_SDIV_ITER_ZERO THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`; `X0:real`] THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[NORM_0] THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * c * X0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * c * X0 <= fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2 =
                  &2 * ns_qq h z * ns_XX h z` SUBST1_TAC THENL
     [REWRITE_TAC[ns_XX; ns_rr2] THEN UNDISCH_TAC `&0 < ns_qq h z` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2`
  ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "SD" (MP_TAC o SPECL
   [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1} INTER {z:real^(3,1)finite_sum | &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}`;
    `(\z. (Tth0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tth:num->real^(3,1)finite_sum->real^1) z)`; `(\z. (Tz0:real^(3,1)finite_sum->real^1) z + ns_pfs_cut h ns_pfs_chi a (Tz:num->real^(3,1)finite_sum->real^1) z)`; `z:real^(3,1)finite_sum`; `MT + MZ:real`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [ASM_SIMP_TAC[OPEN_INTER; NS_P55L54_RPOS_OPEN] THEN NO_TAC;
           REWRITE_TAC[INTER_SUBSET] THEN NO_TAC;
           ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN NO_TAC;
           MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
           ASM_REWRITE_TAC[INTER_SUBSET] THEN NO_TAC;
           MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `MT:real` THEN
           CONJ_TAC THENL
            [MATCH_MP_TAC NS_PF_SUM_JET_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'}` THEN ASM_REWRITE_TAC[];
             ASM_REAL_ARITH_TAC] THEN NO_TAC;
           MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `MZ:real` THEN
           CONJ_TAC THENL
            [MATCH_MP_TAC NS_PF_SUM_JET_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'}` THEN ASM_REWRITE_TAC[];
             ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> max (&1) x <= max (&1) y`) THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[]]);;

print_string "NS_P55L54_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: (R3) the tail estimate (5.35) in the form of NS_LEMMA_5_4,    *)
(* with ell'(m) = L(m + 1) + 2 (L = ns_pfs_loss ell): the five field tails     *)
(* from the generic tails, and the velocity tail (one more derivative for the *)
(* curl, the factor 4 absorbed by q^-2 since q < 1/(2 a_J) <= 1/2).          *)
(* ========================================================================= *)

let NS_P55L54_CURL_SUB = prove
 (`!(f:real^(3,1)finite_sum->real^3) g z.
     f differentiable at z /\ g differentiable at z
     ==> ns_curl (\z. f z - g z) z = ns_curl f z - ns_curl g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_curl] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_SUB; VECTOR_SUB_COMPONENT] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_SUB_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_P55L54_TAIL_ARITH = prove
 (`!q c y. &0 < q /\ q <= inv(&2) /\ &0 <= c ==> &4 * (c * q rpow y) <= c * q rpow (y - &2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q rpow (y - &2) = q rpow y * inv(q pow 2)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[real_sub; RPOW_ADD; RPOW_NEG; RPOW_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `&4 <= inv(q pow 2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&4 = inv(inv(&2) pow 2)` SUBST1_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= c * q rpow y` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `inv(q pow 2) * (c * q rpow y)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]);;

let NS_P55L54_TAILS = prove
 (`!h q0 (g:num->real) (ell:num->real) (a:num->real)
    (A:num->real^(3,1)finite_sum->real^3) (B:num->real^(3,1)finite_sum->real^3)
    (p:num->real^(3,1)finite_sum->real^1) (Tth:num->real^(3,1)finite_sum->real^1)
    (Tz:num->real^(3,1)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ q0 <= &1 /\ &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     inv(a 1) < q0 /\
     (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (A j) /\
                     smooth_map_on (ns_local_domain h q0) (B j)) /\
     (!J l z. 1 <= J /\ ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= J + 1 /\
              z IN ns_local_domain h q0 /\ ns_qq h z < inv(&2 * a J)
              ==> norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a A z - vsum(1..J) (\j. A j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a B z - vsum(1..J) (\j. B j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a p z - vsum(1..J) (\j. p j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a Tth z - vsum(1..J) (\j. Tth j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a Tz z - vsum(1..J) (\j. Tz j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)))
     ==> (?ell':num->real.
                !J l z. 1 <= J /\ ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= J /\
                        z IN ns_local_domain h q0 /\ ns_qq h z < inv(&2 * a J)
                        ==> norm(iterated_partial l
                                   (\z. ns_pfs_cut h ns_pfs_chi a A z - vsum(1..J) (\j. A j z)) z) <=
                            inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ell'(LENGTH l)) /\
                            norm(iterated_partial l
                                   (\z. ns_pfs_cut h ns_pfs_chi a B z - vsum(1..J) (\j. B j z)) z) <=
                            inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ell'(LENGTH l)) /\
                            norm(iterated_partial l
                                   (\z. ns_pfs_cut h ns_pfs_chi a p z - vsum(1..J) (\j. p j z)) z) <=
                            inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ell'(LENGTH l)) /\
                            norm(iterated_partial l
                                   (\z. ns_pfs_cut h ns_pfs_chi a Tth z - vsum(1..J) (\j. Tth j z)) z) <=
                            inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ell'(LENGTH l)) /\
                            norm(iterated_partial l
                                   (\z. ns_pfs_cut h ns_pfs_chi a Tz z - vsum(1..J) (\j. Tz j z)) z) <=
                            inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ell'(LENGTH l)) /\
                            norm(iterated_partial l
                                   (\z. (ns_curl (ns_pfs_cut h ns_pfs_chi a A) z + ns_pfs_cut h ns_pfs_chi a B z) -
                                        (ns_curl (\z. vsum(1..J) (\j. A j z)) z +
                                         vsum(1..J) (\j. B j z))) z) <=
                            inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ell'(LENGTH l)))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "TL") THEN
  EXISTS_TAC `\m. ns_pfs_loss ell (m + 1) + &2` THEN
  MAP_EVERY X_GEN_TAC [`J:num`; `l:num list`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:real`; `q0:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 < (a:num->real) 1` ASSUME_TAC THENL
   [SUBGOAL_THEN `(a:num->real) 1 * inv(a 1) < a 1 * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= (a:num->real) J` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(a:num->real) 1` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_MONO) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_qq h z <= inv(&2)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `inv(&2 * (a:num->real) J)` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `GA = inv(&2) pow J *
                   ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH(l:num list) + 1))` THEN
  SUBGOAL_THEN `&0 <= GA` ASSUME_TAC THENL
   [EXPAND_TAC "GA" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[REAL_POW_LE; REAL_LE_INV_EQ; REAL_POS] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&4 * GA <= inv(&2) pow J *
               ns_qq h z rpow (g(SUC J) / &2 - (ns_pfs_loss ell (LENGTH(l:num list) + 1) + &2))`
  ASSUME_TAC THENL
   [EXPAND_TAC "GA" THEN
    REWRITE_TAC[REAL_ARITH `g - (L + &2) = (g - L) - &2`] THEN
    MATCH_MP_TAC NS_P55L54_TAIL_ARITH THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_POW_LE; REAL_LE_INV_EQ; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l'. ALL (\i. 1 <= i /\ i <= 4) l' /\ LENGTH l' <= LENGTH(l:num list) + 1
         ==> inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l')) <= GA`
  (LABEL_TAC "MONO") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "GA" THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[REAL_POW_LE; REAL_LE_INV_EQ; REAL_POS] THEN
    MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> g - b <= g - a`) THEN
    MP_TAC(SPECL [`ell:num->real`; `LENGTH(l':num list)`; `LENGTH(l:num list) + 1`]
           NS_PF_SUM_LOSS_MONO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "TL" (MP_TAC o SPECL [`J:num`; `l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH(l:num list))) <= GA`
  ASSUME_TAC THENL
   [USE_THEN "MONO" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
  (* the velocity tail *)
  SUBGOAL_THEN `open(ns_local_domain h q0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_local_domain h q0)
      (\z. ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z -
           vsum(1..J) (\j. A j z)) /\
    smooth_map_on (ns_local_domain h q0)
      (\z. ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z -
           vsum(1..J) (\j. B j z)) /\
    smooth_map_on (ns_local_domain h q0) (ns_pfs_cut h ns_pfs_chi a A) /\
    smooth_map_on (ns_local_domain h q0) (\z. vsum(1..J) (\j. A j z))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC NS_PF_SUM_CHI_PROPS THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L54_TAIL_SMOOTH THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_P55L54_TAIL_SMOOTH THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`h:real`; `q0:real`; `ns_pfs_chi`; `a:num->real`;
                     `A:num->real^(3,1)finite_sum->real^3`] NS_PF_SUM_CUT_SMOOTH) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&4 * GA` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `iterated_partial l
      (\z. (ns_curl (ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3)) z +
            ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z) -
           (ns_curl (\z. vsum(1..J) (\j. A j z)) z + vsum(1..J) (\j. B j z))) z =
    iterated_partial l
      (\z. ns_curl (\z. ns_pfs_cut h ns_pfs_chi a A z - vsum(1..J) (\j. A j z)) z +
           (ns_pfs_cut h ns_pfs_chi a B z - vsum(1..J) (\j. B j z))) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `ns_local_domain h q0` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3)`;
                   `\z. vsum(1..J) (\j. (A:num->real^(3,1)finite_sum->real^3) j z)`;
                   `y:real^(3,1)finite_sum`] NS_P55L54_CURL_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_local_domain h q0` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_jet_bound (SUC(LENGTH(l:num list))) {z}
      (\z. ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z -
           vsum(1..J) (\j. A j z)) GA /\
    ns_jet_bound (LENGTH(l:num list)) {z}
      (\z. ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z -
           vsum(1..J) (\j. B j z)) GA`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`l':num list`; `y:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "TL" (MP_TAC o SPECL [`J:num`; `l':num list`; `z:real^(3,1)finite_sum`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC]) THEN
    STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv(&2) pow J *
                ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH(l':num list)))` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "MONO" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`LENGTH(l:num list)`; `ns_local_domain h q0`; `{z:real^(3,1)finite_sum}`;
                 `\z. ns_curl (\z. ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z -
                                    vsum(1..J) (\j. A j z)) z`;
                 `\z. ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z -
                      vsum(1..J) (\j. B j z)`;
                 `&3 * GA`; `GA:real`] NS_PF_SUM_JET_ADD_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SING_SUBSET; ETA_AX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_NS_CURL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_SUM_JET_CURL_SUB THEN EXISTS_TAC `ns_local_domain h q0` THEN
      ASM_REWRITE_TAC[SING_SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  MATCH_ACCEPT_TAC(REAL_ARITH `!x GA. x <= &3 * GA + GA ==> x <= &4 * GA`));;

print_string "NS_P55L54_F8_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: Lemma 5.4 in the form NS_LEMMA_5_4, assembled from the       *)
(* generic core NS_PF_SUM_GENERIC (one threshold sequence per field), one    *)
(* doubling schedule above the thresholds, the lower bound b and 2/q0,       *)
(* NS_PF_SUM_CUT_DIV (R2), NS_P55L54_TAILS (R3), NS_P55L54_FLAT (R4) and     *)
(* NS_P55L54_COMPACT (R5).                                                   *)
(* ========================================================================= *)

let NS_LEMMA_5_4 = prove
 (`!h q0 (g:num->real) (ell:num->real)
    (A:num->real^(3,1)finite_sum->real^3) (B:num->real^(3,1)finite_sum->real^3)
    (p:num->real^(3,1)finite_sum->real^1) (Tth:num->real^(3,1)finite_sum->real^1)
    (Tz:num->real^(3,1)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < q0 /\ q0 <= &1 /\
     (!j. 1 <= j ==> &0 < g j /\ g j <= g (SUC j)) /\ (!M. ?j. M <= g j) /\
     (!m. &0 <= ell m /\ ell m <= ell (SUC m)) /\
     (!j. 1 <= j
          ==> smooth_map_on (ns_local_domain h q0) (A j) /\
              smooth_map_on (ns_local_domain h q0) (B j) /\
              smooth_map_on (ns_local_domain h q0) (p j) /\
              smooth_map_on (ns_local_domain h q0) (Tth j) /\
              smooth_map_on (ns_local_domain h q0) (Tz j)) /\
     (!j z. 1 <= j /\ z IN ns_local_domain h q0 ==> B j z$3 = &0 /\ ns_div (B j) z = &0) /\
     (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C P. !z. z IN ns_local_domain h q0
                          ==> norm(iterated_partial l (A j) z) <=
                              C * ns_qq h z rpow (g j - ell(LENGTH l)) *
                              (&1 + abs(log(ns_qq h z))) pow P /\
                              norm(iterated_partial l (B j) z) <=
                              C * ns_qq h z rpow (g j - ell(LENGTH l)) *
                              (&1 + abs(log(ns_qq h z))) pow P /\
                              norm(iterated_partial l (p j) z) <=
                              C * ns_qq h z rpow (g j - ell(LENGTH l)) *
                              (&1 + abs(log(ns_qq h z))) pow P /\
                              norm(iterated_partial l (Tth j) z) <=
                              C * ns_qq h z rpow (g j - ell(LENGTH l)) *
                              (&1 + abs(log(ns_qq h z))) pow P /\
                              norm(iterated_partial l (Tz j) z) <=
                              C * ns_qq h z rpow (g j - ell(LENGTH l)) *
                              (&1 + abs(log(ns_qq h z))) pow P)
     ==> !b:num->real.
           ?a:num->real.
             (!j. b j <= a j) /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
             inv(a 1) < q0 /\
             smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_cutsum h a A) /\
             smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_cutsum h a B) /\
             smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_cutsum h a p) /\
             smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_cutsum h a Tth) /\
             smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_cutsum h a Tz) /\
             (!z:real^(3,1)finite_sum.
                 drop(sndcart z) < &1 ==> ns_div (ns_p55_cutsum h a B) z = &0) /\
             (?ell':num->real.
                !J l z. 1 <= J /\ ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= J /\
                        z IN ns_local_domain h q0 /\ ns_qq h z < inv(&2 * a J)
                        ==> norm(iterated_partial l
                                   (\z. ns_p55_cutsum h a A z - vsum(1..J) (\j. A j z)) z) <=
                            inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ell'(LENGTH l)) /\
                            norm(iterated_partial l
                                   (\z. ns_p55_cutsum h a B z - vsum(1..J) (\j. B j z)) z) <=
                            inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ell'(LENGTH l)) /\
                            norm(iterated_partial l
                                   (\z. ns_p55_cutsum h a p z - vsum(1..J) (\j. p j z)) z) <=
                            inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ell'(LENGTH l)) /\
                            norm(iterated_partial l
                                   (\z. ns_p55_cutsum h a Tth z - vsum(1..J) (\j. Tth j z)) z) <=
                            inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ell'(LENGTH l)) /\
                            norm(iterated_partial l
                                   (\z. ns_p55_cutsum h a Tz z - vsum(1..J) (\j. Tz j z)) z) <=
                            inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ell'(LENGTH l)) /\
                            norm(iterated_partial l
                                   (\z. (ns_curl (ns_p55_cutsum h a A) z + ns_p55_cutsum h a B z) -
                                        (ns_curl (\z. vsum(1..J) (\j. A j z)) z +
                                         vsum(1..J) (\j. B j z))) z) <=
                            inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ell'(LENGTH l))) /\
             (!(A0:real^(3,1)finite_sum->real^3) (B0:real^(3,1)finite_sum->real^3)
               (p0:real^(3,1)finite_sum->real^1) (Tth0:real^(3,1)finite_sum->real^1)
               (Tz0:real^(3,1)finite_sum->real^1) W X0 (rho:num->real) (KF:num->real)
               (E:num->(num)list->real^(3,1)finite_sum->real).
                open W /\ W SUBSET ns_local_domain h q0 /\ &0 < X0 /\
                smooth_map_on (ns_local_domain h q0) A0 /\
                smooth_map_on (ns_local_domain h q0) B0 /\
                smooth_map_on (ns_local_domain h q0) p0 /\
                smooth_map_on (ns_local_domain h q0) Tth0 /\
                smooth_map_on (ns_local_domain h q0) Tz0 /\
                (!z. z IN ns_local_domain h q0 /\ ns_XX h z < X0
                     ==> Tth0 z = vec 0 /\ Tz0 z = vec 0 /\
                         !j. 1 <= j ==> Tth j z = vec 0 /\ Tz j z = vec 0) /\
                (!l. ALL (\i. 1 <= i /\ i <= 4) l
                     ==> ?C K P. !z. z IN W
                                     ==> norm(iterated_partial l A0 z) <=
                                         C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P /\
                                         norm(iterated_partial l B0 z) <=
                                         C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P /\
                                         norm(iterated_partial l p0 z) <=
                                         C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P /\
                                         norm(iterated_partial l Tth0 z) <=
                                         C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P /\
                                         norm(iterated_partial l Tz0 z) <=
                                         C * ns_qq h z rpow (--K) * (&1 + abs(log(ns_qq h z))) pow P) /\
                (!M. ?J. !J'. J <= J' ==> M <= rho J') /\
                (!J l. ALL (\i. 1 <= i /\ i <= 4) l
                       ==> ?C P. !z. z IN W
                                     ==> norm(iterated_partial l
                                           (ns_p55_Fslow (\z. A0 z + vsum(1..J) (\j. A j z))
                                                         (\z. B0 z + vsum(1..J) (\j. B j z))
                                                         (\z. p0 z + vsum(1..J) (\j. p j z))
                                                         (\z. Tth0 z + vsum(1..J) (\j. Tth j z))
                                                         (\z. Tz0 z + vsum(1..J) (\j. Tz j z))) z) <=
                                         C * ns_qq h z rpow (rho J - KF(LENGTH l)) *
                                         (&1 + abs(log(ns_qq h z))) pow P + E J l z) /\
                (!J l N. ?C. !z. z IN W ==> abs(E J l z) <= C * ns_qq h z pow N)
                ==> !l M. ALL (\i. 1 <= i /\ i <= 4) l
                          ==> ?d C. &0 < d /\
                                    !z. z IN W /\ ns_qq h z < d
                                        ==> norm(iterated_partial l
                                              (ns_p55_Fslow (\z. A0 z + ns_p55_cutsum h a A z)
                                                            (\z. B0 z + ns_p55_cutsum h a B z)
                                                            (\z. p0 z + ns_p55_cutsum h a p z)
                                                            (\z. Tth0 z + ns_p55_cutsum h a Tth z)
                                                            (\z. Tz0 z + ns_p55_cutsum h a Tz z)) z)
                                            <= C * ns_qq h z pow M) /\
             (!(A0:real^(3,1)finite_sum->real^3) (B0:real^(3,1)finite_sum->real^3)
               (p0:real^(3,1)finite_sum->real^1) (Tth0:real^(3,1)finite_sum->real^1)
               (Tz0:real^(3,1)finite_sum->real^1) K0 c c' X0.
                compact K0 /\ &0 < c /\ c <= c' /\ &0 < X0 /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} A0 /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} B0 /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} p0 /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tth0 /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tz0 /\
                (!z. drop(sndcart z) < &1 /\ ns_XX h z < X0
                     ==> Tth0 z = vec 0 /\ Tz0 z = vec 0) /\
                (!z. z IN ns_local_domain h q0 /\ ns_XX h z < X0
                     ==> !j. 1 <= j ==> Tth j z = vec 0 /\ Tz j z = vec 0) /\
                (!l. ALL (\i. 1 <= i /\ i <= 4) l
                     ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                                 c <= ns_qq h z /\ ns_qq h z <= c'
                                 ==> norm(iterated_partial l A0 z) <= M /\
                                     norm(iterated_partial l B0 z) <= M /\
                                     norm(iterated_partial l p0 z) <= M /\
                                     norm(iterated_partial l Tth0 z) <= M /\
                                     norm(iterated_partial l Tz0 z) <= M) /\
                (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
                       ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                                   c <= ns_qq h z /\ ns_qq h z <= c' /\ ns_qq h z < q0
                                   ==> norm(iterated_partial l (A j) z) <= M /\
                                       norm(iterated_partial l (B j) z) <= M /\
                                       norm(iterated_partial l (p j) z) <= M /\
                                       norm(iterated_partial l (Tth j) z) <= M /\
                                       norm(iterated_partial l (Tz j) z) <= M)
                ==> !l. ALL (\i. 1 <= i /\ i <= 4) l
                        ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                                    c <= ns_qq h z /\ ns_qq h z <= c'
                                    ==> norm(iterated_partial l (\z. A0 z + ns_p55_cutsum h a A z) z) <= M /\
                                        norm(iterated_partial l (\z. B0 z + ns_p55_cutsum h a B z) z) <= M /\
                                        norm(iterated_partial l (\z. p0 z + ns_p55_cutsum h a p z) z) <= M /\
                                        norm(iterated_partial l (\z. Tth0 z + ns_p55_cutsum h a Tth z) z) <= M /\
                                        norm(iterated_partial l (\z. Tz0 z + ns_p55_cutsum h a Tz z) z) <= M /\
                                        norm(iterated_partial l
                                               (ns_p55_Fslow (\z. A0 z + ns_p55_cutsum h a A z)
                                                             (\z. B0 z + ns_p55_cutsum h a B z)
                                                             (\z. p0 z + ns_p55_cutsum h a p z)
                                                             (\z. Tth0 z + ns_p55_cutsum h a Tth z)
                                                             (\z. Tz0 z + ns_p55_cutsum h a Tz z)) z)
                                        <= M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_P55L54_CUTSUM_EQ] THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SM") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "AZ") (LABEL_TAC "BD")) THEN
  X_GEN_TAC `b:num->real` THEN
  MP_TAC NS_PF_SUM_CHI_PROPS THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!j. 1 <= j ==> &0 < (g:num->real) j) /\
                (!i j. 1 <= i /\ i <= j ==> g i <= g j)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[]; MATCH_MP_TAC NS_P55L54_GMONO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the bounds (5.30) in the form of the generic core *)
  SUBGOAL_THEN
   `!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?C b. !z. z IN ns_local_domain h q0
                        ==> norm(iterated_partial l ((A:num->real^(3,1)finite_sum->real^3) j) z) <=
                            C * (&1 + abs(log(ns_qq h z))) pow b * ns_qq h z rpow (g j - ell(LENGTH l)) /\
                            norm(iterated_partial l ((B:num->real^(3,1)finite_sum->real^3) j) z) <=
                            C * (&1 + abs(log(ns_qq h z))) pow b * ns_qq h z rpow (g j - ell(LENGTH l)) /\
                            norm(iterated_partial l ((p:num->real^(3,1)finite_sum->real^1) j) z) <=
                            C * (&1 + abs(log(ns_qq h z))) pow b * ns_qq h z rpow (g j - ell(LENGTH l)) /\
                            norm(iterated_partial l ((Tth:num->real^(3,1)finite_sum->real^1) j) z) <=
                            C * (&1 + abs(log(ns_qq h z))) pow b * ns_qq h z rpow (g j - ell(LENGTH l)) /\
                            norm(iterated_partial l ((Tz:num->real^(3,1)finite_sum->real^1) j) z) <=
                            C * (&1 + abs(log(ns_qq h z))) pow b * ns_qq h z rpow (g j - ell(LENGTH l))`
  (LABEL_TAC "GB") THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `l:num list`] THEN DISCH_TAC THEN
    USE_THEN "BD" (MP_TAC o SPECL [`j:num`; `l:num list`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `P:num` (LABEL_TAC "CP"))) THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `P:num`] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN
    DISCH_TAC THEN USE_THEN "CP" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C b. !z. z IN ns_local_domain h q0
                          ==> norm(iterated_partial l ((A:num->real^(3,1)finite_sum->real^3) j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (g j - ell(LENGTH l))) /\
    (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C b. !z. z IN ns_local_domain h q0
                          ==> norm(iterated_partial l ((B:num->real^(3,1)finite_sum->real^3) j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (g j - ell(LENGTH l))) /\
    (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C b. !z. z IN ns_local_domain h q0
                          ==> norm(iterated_partial l ((p:num->real^(3,1)finite_sum->real^1) j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (g j - ell(LENGTH l))) /\
    (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C b. !z. z IN ns_local_domain h q0
                          ==> norm(iterated_partial l ((Tth:num->real^(3,1)finite_sum->real^1) j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (g j - ell(LENGTH l))) /\
    (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C b. !z. z IN ns_local_domain h q0
                          ==> norm(iterated_partial l ((Tz:num->real^(3,1)finite_sum->real^1) j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (g j - ell(LENGTH l)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`j:num`; `l:num list`] THEN DISCH_TAC THEN
    USE_THEN "GB" (MP_TAC o SPECL [`j:num`; `l:num list`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]);
    ALL_TAC] THEN
  (* thresholds from the generic core, one per field *)
  MP_TAC(ISPECL [`h:real`; `q0:real`; `ns_pfs_chi`; `A:num->real^(3,1)finite_sum->real^3`;
                 `g:num->real`; `ell:num->real`] NS_PF_SUM_GENERIC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `TlA:num->real` (LABEL_TAC "TA")) THEN
  MP_TAC(ISPECL [`h:real`; `q0:real`; `ns_pfs_chi`; `B:num->real^(3,1)finite_sum->real^3`;
                 `g:num->real`; `ell:num->real`] NS_PF_SUM_GENERIC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `TlB:num->real` (LABEL_TAC "TB")) THEN
  MP_TAC(ISPECL [`h:real`; `q0:real`; `ns_pfs_chi`; `p:num->real^(3,1)finite_sum->real^1`;
                 `g:num->real`; `ell:num->real`] NS_PF_SUM_GENERIC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Tlp:num->real` (LABEL_TAC "TP")) THEN
  MP_TAC(ISPECL [`h:real`; `q0:real`; `ns_pfs_chi`; `Tth:num->real^(3,1)finite_sum->real^1`;
                 `g:num->real`; `ell:num->real`] NS_PF_SUM_GENERIC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `TlTth:num->real` (LABEL_TAC "TT")) THEN
  MP_TAC(ISPECL [`h:real`; `q0:real`; `ns_pfs_chi`; `Tz:num->real^(3,1)finite_sum->real^1`;
                 `g:num->real`; `ell:num->real`] NS_PF_SUM_GENERIC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `TlTz:num->real` (LABEL_TAC "TZ")) THEN
  (* the schedule *)
  MP_TAC(SPEC `\j. max ((b:num->real) j)
                   (max ((TlA:num->real) j) (max ((TlB:num->real) j) (max ((Tlp:num->real) j)
                   (max ((TlTth:num->real) j) (max ((TlTz:num->real) j) (&2 / q0))))))`
              NS_PF_SUM_SCHED_EXISTS) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->real` (CONJUNCTS_THEN2 (LABEL_TAC "AM") STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `a:num->real` THEN
  SUBGOAL_THEN `!j. (b:num->real) j <= a j` ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "AM" (MP_TAC o SPEC `j:num`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv((a:num->real) 1) < q0` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 / q0 <= (a:num->real) 1` ASSUME_TAC THENL
     [USE_THEN "AM" (MP_TAC o SPEC `1`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LET_TRANS `inv(&2 / q0)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &2`];
      REWRITE_TAC[REAL_INV_DIV] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "TA" (MP_TAC o SPEC `a:num->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
                  USE_THEN "AM" (MP_TAC o SPEC `j:num`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "TB" (MP_TAC o SPEC `a:num->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
                  USE_THEN "AM" (MP_TAC o SPEC `j:num`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "TP" (MP_TAC o SPEC `a:num->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
                  USE_THEN "AM" (MP_TAC o SPEC `j:num`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "TT" (MP_TAC o SPEC `a:num->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
                  USE_THEN "AM" (MP_TAC o SPEC `j:num`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "TZ" (MP_TAC o SPEC `a:num->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
                  USE_THEN "AM" (MP_TAC o SPEC `j:num`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!J l z. 1 <= J /\ ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= J + 1 /\
              z IN ns_local_domain h q0 /\ ns_qq h z < inv(&2 * a J)
              ==> norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z - vsum(1..J) (\j. A j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z - vsum(1..J) (\j. B j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a (p:num->real^(3,1)finite_sum->real^1) z - vsum(1..J) (\j. p j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a (Tth:num->real^(3,1)finite_sum->real^1) z - vsum(1..J) (\j. Tth j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                    (\z. ns_pfs_cut h ns_pfs_chi a (Tz:num->real^(3,1)finite_sum->real^1) z - vsum(1..J) (\j. Tz j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)))`
  (LABEL_TAC "TL") THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `q0:real`; `ns_pfs_chi`; `a:num->real`;
                   `B:num->real^(3,1)finite_sum->real^3`] NS_PF_SUM_CUT_DIV) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L54_TAILS THEN EXISTS_TAC `ell:num->real` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_P55L54_FLAT THEN
    MAP_EVERY EXISTS_TAC [`g:num->real`; `ell:num->real`] THEN ASM_SIMP_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `l:num list`] THEN DISCH_TAC THEN
    USE_THEN "GB" (MP_TAC o SPECL [`j:num`; `l:num list`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]);
    MATCH_MP_TAC NS_P55L54_COMPACT THEN ASM_SIMP_TAC[]]);;

print_string "NS_P55L54_F9_LOADED\n";;

