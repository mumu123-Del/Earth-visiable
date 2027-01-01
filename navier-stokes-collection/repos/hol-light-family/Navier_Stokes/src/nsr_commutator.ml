(* ========================================================================= *)
(* Unit nsr_commutator, used by nsr_flux for the comparison lemma (paper    *)
(* Lemma 10.5).  The commutator of the regularized second-derivative        *)
(* operators nsr_riesz_e e i j (kernel nsr_K e i j, e > 0) with a bounded   *)
(* Lipschitz multiplier h: the exact identity for the smooth kernel, the    *)
(* majorant nsr_kappa L 1 in L^(6/5), its scaling R^(-1/2), and the         *)
(* pointwise bound by Hoelder (6/5, 6).                                     *)
(* Helper lemmas are prefixed NSR_COMM_.                                    *)
(* ========================================================================= *)

needs "src/ns_m6_base.ml";;
needs "src/nsr_integrability.ml";;
needs "src/nsr_lp_tools.ml";;
needs "src/nsr_kernels.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The majorant kappa L H z = 4 c min(L |z|, H) / |z|^3: measurability,     *)
(* value at 0, pointwise bounds near 0 and at infinity.                     *)
(* ------------------------------------------------------------------------- *)

(* Measurable for every centre y: a continuous numerator over the           *)
(* continuous denominator |y - x|^3, which vanishes only at x = y.          *)
let NSR_COMM_KAPPA_MEASURABLE = prove
 (`!L H (y:real^3). (\x. lift(nsr_kappa L H (y - x))) measurable_on (:real^3)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!x:real^3. nsr_kappa L H (y - x) =
               (&4 * nsr_c * min (L * norm(y - x)) H) / norm(y - x) pow 3`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[nsr_kappa; real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURABLE_ON_LIFT_DIV THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    REWRITE_TAC[LIFT_CMUL] THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_ON_CMUL) THEN
    MATCH_MP_TAC CONTINUOUS_ON_MIN_1 THEN
    REWRITE_TAC[LIFT_CMUL; CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
    SIMP_TAC[CONTINUOUS_ON_SUB; CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
    SIMP_TAC[CONTINUOUS_ON_SUB; CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{y:real^3}` THEN
    REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_ELIM_THM; IN_UNIV; IN_SING;
                REAL_POW_EQ_0; NORM_EQ_0; VECTOR_SUB_EQ] THEN
    MESON_TAC[]]);;

let NSR_COMM_KAPPA_0 = prove
 (`!L H. nsr_kappa L H (vec 0:real^3) = &0`,
  REWRITE_TAC[nsr_kappa; NORM_0; real_div] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_INV_0; REAL_MUL_RZERO]);;

(* Off the origin: kappa <= 4 |c| L |z|^-2 and kappa <= 4 |c| |z|^-3.       *)
let NSR_COMM_KAPPA_BOUNDS = prove
 (`!L (z:real^3). &0 < L /\ ~(z = vec 0)
     ==> abs(nsr_kappa L (&1) z) <= &4 * abs nsr_c * L * inv(norm z pow 2) /\
         abs(nsr_kappa L (&1) z) <= &4 * abs nsr_c * inv(norm z pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < norm(z:real^3)` MP_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LT]; ALL_TAC] THEN
  REWRITE_TAC[nsr_kappa] THEN SPEC_TAC(`norm(z:real^3)`, `t:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(REAL_ARITH
   `&0 < L * t ==> &0 <= min (L * t) (&1) /\ min (L * t) (&1) <= L * t /\
                   min (L * t) (&1) <= &1`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  SPEC_TAC(`min (L * t) (&1)`, `m:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(&4 * nsr_c * m / t pow 3) = (&4 * abs nsr_c * inv(t pow 3)) * m`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NUM; REAL_ABS_POW] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &4 * abs nsr_c * inv(t pow 3)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS; REAL_LE_INV_EQ] THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `&4 * abs nsr_c * L * inv(t pow 2) =
                  (&4 * abs nsr_c * inv(t pow 3)) * (L * t)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC (RAND_CONV) [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

(* The two powers of |z| in the 6/5 power of the bounds.                    *)
let NSR_COMM_POW_RPOW = prove
 (`!t. &0 <= t
       ==> (t pow 2) rpow (&6 / &5) = t rpow (&12 / &5) /\
           (t pow 3) rpow (&6 / &5) = t rpow (&18 / &5)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RPOW_POW] THEN
  ASM_SIMP_TAC[RPOW_RPOW] THEN AP_TERM_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

(* The pointwise majorant of kappa^(6/5), valid at every z (both sides are  *)
(* 0 at the origin by the convention inv 0 = 0).                            *)
let NSR_COMM_KAPPA_POW_BOUND = prove
 (`!L (z:real^3). &0 < L
     ==> abs(nsr_kappa L (&1) z) rpow (&6 / &5) <=
         (&4 * abs nsr_c * L) rpow (&6 / &5) *
         (if norm z <= &1 then inv(norm z rpow (&12 / &5)) else &0) +
         (&4 * abs nsr_c) rpow (&6 / &5) *
         (if &1 <= norm z then inv(norm z rpow (&18 / &5)) else &0)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `z:real^3 = vec 0` THENL
   [ASM_REWRITE_TAC[NSR_COMM_KAPPA_0; NORM_0; REAL_ABS_0; RPOW_ZERO] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_INV_0; REAL_MUL_RZERO; REAL_ADD_RID; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(nsr_kappa L (&1) z) rpow (&6 / &5) <=
    (&4 * abs nsr_c * L) rpow (&6 / &5) * inv(norm(z:real^3) rpow (&12 / &5)) /\
    abs(nsr_kappa L (&1) z) rpow (&6 / &5) <=
    (&4 * abs nsr_c) rpow (&6 / &5) * inv(norm(z:real^3) rpow (&18 / &5))`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&4 * abs nsr_c * L * inv(norm(z:real^3) pow 2)) rpow (&6 / &5)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[REAL_ABS_POS; NSR_COMM_KAPPA_BOUNDS] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        REWRITE_TAC[REAL_MUL_ASSOC; RPOW_MUL; RPOW_INV] THEN
        SIMP_TAC[NSR_COMM_POW_RPOW; NORM_POS_LE; REAL_LE_REFL]];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&4 * abs nsr_c * inv(norm(z:real^3) pow 3)) rpow (&6 / &5)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[REAL_ABS_POS; NSR_COMM_KAPPA_BOUNDS] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        REWRITE_TAC[REAL_MUL_ASSOC; RPOW_MUL; RPOW_INV] THEN
        SIMP_TAC[NSR_COMM_POW_RPOW; NORM_POS_LE; REAL_LE_REFL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (&4 * abs nsr_c * L) rpow (&6 / &5) * inv(norm(z:real^3) rpow (&12 / &5)) /\
    &0 <= (&4 * abs nsr_c) rpow (&6 / &5) * inv(norm(z:real^3) rpow (&18 / &5))`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[RPOW_POS_LE; REAL_LE_INV_EQ; NORM_POS_LE] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* NSR_KAPPA_L65: kappa L 1 is in L^(6/5) (|z|^(-12/5) near 0, |z|^(-18/5)  *)
(* at infinity, by the radial integrability of unit nsr_integrability).     *)
(* ------------------------------------------------------------------------- *)

let NSR_KAPPA_L65 = prove
 (`!L. &0 < L ==> (\z. lift(nsr_kappa L (&1) z)) IN lspace (:real^3) (&6 / &5)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lspace; IN_ELIM_THM; NORM_LIFT] THEN
  SUBGOAL_THEN `(\z:real^3. lift(nsr_kappa L (&1) z)) measurable_on (:real^3)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:real`; `&1`; `vec 0:real^3`] NSR_COMM_KAPPA_MEASURABLE) THEN
    REWRITE_TAC[nsr_kappa; VECTOR_SUB_LZERO; NORM_NEG];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
  EXISTS_TAC
   `\z:real^3. lift((&4 * abs nsr_c * L) rpow (&6 / &5) *
                    (if norm z <= &1 then inv(norm z rpow (&12 / &5)) else &0) +
                    (&4 * abs nsr_c) rpow (&6 / &5) *
                    (if &1 <= norm z then inv(norm z rpow (&18 / &5)) else &0))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURABLE_ON_LIFT_RPOW THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURABLE_ON_LIFT_ABS THEN ASM_REWRITE_TAC[];
      CONV_TAC REAL_RAT_REDUCE_CONV];
    REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN MATCH_MP_TAC INTEGRABLE_ADD THEN
    CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THENL
     [MATCH_MP_TAC NSR_RPOW_INTEGRABLE_NEAR0;
      MATCH_MP_TAC NSR_RPOW_INTEGRABLE_AT_INFINITY] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN
    REWRITE_TAC[NORM_LIFT; LIFT_DROP; REAL_ABS_RPOW; REAL_ABS_ABS] THEN
    ASM_SIMP_TAC[NSR_COMM_KAPPA_POW_BOUND]]);;

(* ------------------------------------------------------------------------- *)
(* NSR_KAPPA_SCALING: kappa (L/R) 1 z = R^-3 kappa L 1 (z/R), so the        *)
(* L^(6/5) norm scales by (R^(-18/5) R^3)^(5/6) = R^(-1/2).                 *)
(* ------------------------------------------------------------------------- *)

let NSR_COMM_KAPPA_SCALE = prove
 (`!L R (z:real^3). &0 < R
     ==> nsr_kappa (L / R) (&1) z = inv(R pow 3) * nsr_kappa L (&1) (inv R % z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_kappa; NORM_MUL; REAL_ABS_INV] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < R ==> abs R = R`] THEN
  SUBGOAL_THEN `L * inv R * norm(z:real^3) = L / R * norm z` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SPEC_TAC(`min (L / R * norm(z:real^3)) (&1)`, `m:real`) THEN
  SPEC_TAC(`norm(z:real^3)`, `t:real`) THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `t = &0` THENL
   [ASM_REWRITE_TAC[real_div; REAL_MUL_RZERO] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_INV_0; REAL_MUL_RZERO];
    UNDISCH_TAC `&0 < R` THEN UNDISCH_TAC `~(t = &0)` THEN CONV_TAC REAL_FIELD]);;

(* The scale factor of the L^(6/5) norm.                                    *)
let NSR_COMM_SCALE_CONST = prove
 (`!R. &0 < R
       ==> (inv(R pow 3) rpow (&6 / &5) * R pow 3) rpow inv(&6 / &5) = inv(sqrt R)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `inv(R pow 3) rpow (&6 / &5) * R pow 3 = R rpow (--(&3 / &5))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RPOW_POW; RPOW_INV] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE; GSYM RPOW_NEG] THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `--(&3 / &5) * inv(&6 / &5) = --(&1 / &2)` SUBST1_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG] THEN ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE]);;

let NSR_KAPPA_SCALING = prove
 (`!L R. &0 < L /\ &0 < R
        ==> lnorm (:real^3) (&6 / &5) (\z. lift(nsr_kappa (L / R) (&1) z)) =
            inv(sqrt R) * lnorm (:real^3) (&6 / &5) (\z. lift(nsr_kappa L (&1) z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `L:real` NSR_KAPPA_L65) THEN
  ASM_REWRITE_TAC[LSPACE_ALT; IN_ELIM_THM; NORM_LIFT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^3. lift(abs(nsr_kappa L (&1) z) rpow (&6 / &5))`; `R:real`]
    NSR_INTEGRAL_SCALING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[lnorm; NORM_LIFT] THEN
  SUBGOAL_THEN
   `(\x:real^3. lift(abs(nsr_kappa (L / R) (&1) x) rpow (&6 / &5))) =
    (\x. inv(R pow 3) rpow (&6 / &5) %
         lift(abs(nsr_kappa L (&1) (inv R % x)) rpow (&6 / &5)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
    ASM_SIMP_TAC[NSR_COMM_KAPPA_SCALE] THEN
    REWRITE_TAC[REAL_ABS_MUL; RPOW_MUL; LIFT_CMUL; REAL_ABS_INV; REAL_ABS_POW] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < R ==> abs R = R`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  ASM_SIMP_TAC[GSYM NSR_COMM_SCALE_CONST] THEN
  REWRITE_TAC[GSYM RPOW_MUL; DROP_CMUL; REAL_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The commutator for the smooth kernel (e > 0): exact identity by          *)
(* linearity of the integral, then the bound by the majorant kappa and      *)
(* Hoelder (6/5, 6) with translation invariance.                            *)
(* ------------------------------------------------------------------------- *)

(* A continuous scalar times a test field is absolutely integrable.         *)
let NSR_COMM_TEST_INTEGRABLE = prove
 (`!(a:real^3->real) (phi:real^3->real^1).
     (\x. lift(a x)) continuous_on (:real^3) /\ nsr_test phi
     ==> (\x. a x % phi x) absolutely_integrable_on (:real^3)`,
  REWRITE_TAC[nsr_test] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LSPACE_1] THEN MATCH_MP_TAC NSR_LSPACE_COMPACT_SUPPORT THEN
  REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF] THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `{x:real^3 | ~((phi:real^3->real^1) x = vec 0)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[VECTOR_MUL_RZERO]]);;

(* The reflected smooth kernel x -> K^e_ij(y - x) is continuous (e > 0).    *)
let NSR_COMM_KERNEL_CONTINUOUS = prove
 (`!e i j (y:real^3). &0 < e
     ==> (\x. lift(nsr_K e i j (y - x))) continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_LP_CONTINUOUS_REFLECT THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_SIMP_TAC[NSR_NEWTON_DERIVS]);;

let NSR_COMMUTATOR_IDENTITY = prove
 (`!e i j (h:real^3->real) (phi:real^3->real^1) y.
     &0 < e /\ nsr_test phi /\ (\x. lift(h x)) continuous_on (:real^3)
     ==> nsr_riesz_e e i j (\x. h x % phi x) y - h y % nsr_riesz_e e i j phi y =
         integral (:real^3) (\x. (nsr_K e i j (y - x) * (h x - h y)) % phi x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`i:num`; `j:num`; `y:real^3`] o
    MATCH_MP NSR_COMM_KERNEL_CONTINUOUS) THEN
  SUBGOAL_THEN
   `(\x:real^3. (nsr_K e i j (y - x) * h x) % (phi:real^3->real^1) x)
    absolutely_integrable_on (:real^3) /\
    (\x:real^3. nsr_K e i j (y - x) % (phi:real^3->real^1) x)
    absolutely_integrable_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSR_COMM_TEST_INTEGRABLE THEN
    ASM_REWRITE_TAC[LIFT_CMUL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  REWRITE_TAC[nsr_riesz_e; nsr_conv; VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `!x:real^3. (nsr_K e i j (y - x) * (h x - h y)) % (phi:real^3->real^1) x =
               (nsr_K e i j (y - x) * h x) % phi x -
               h y % nsr_K e i j (y - x) % phi x`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[VECTOR_MUL_ASSOC; GSYM VECTOR_SUB_RDISTRIB] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_SUB; INTEGRAL_CMUL; INTEGRABLE_CMUL;
               ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]);;

(* Pointwise: |K^e_ij(y - x) (h x - h y)| <= |kappa L 1 (y - x)|.           *)
let NSR_COMM_POINTWISE = prove
 (`!e i j (h:real^3->real) L x y.
     &0 <= e /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ &0 < L /\
     (!x x'. abs(h x - h x') <= min (L * norm(x - x')) (&1))
     ==> abs(nsr_K e i j (y - x) * (h x - h y)) <= abs(nsr_kappa L (&1) (y - x))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x:real^3 = y` THENL
   [ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; REAL_ABS_0; REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y - x:real^3 = vec 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[VECTOR_SUB_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`e:real`; `i:num`; `j:num`; `y - x:real^3`] NSR_KERNEL_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real^3`; `y:real^3`]) THEN
  ONCE_REWRITE_TAC[NORM_SUB] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&4 * nsr_c / norm(y - x:real^3) pow 3) * min (L * norm(y - x)) (&1)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= abs b`) THEN
    REWRITE_TAC[nsr_kappa; real_div] THEN REAL_ARITH_TAC]);;

let NSR_COMMUTATOR_BOUND = prove
 (`!e i j (h:real^3->real) (phi:real^3->real^1) L y.
     &0 < e /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi /\ &0 < L /\
     (\x. lift(h x)) continuous_on (:real^3) /\
     (!x x'. abs(h x - h x') <= min (L * norm(x - x')) (&1))
     ==> norm(nsr_riesz_e e i j (\x. h x % phi x) y - h y % nsr_riesz_e e i j phi y) <=
         lnorm (:real^3) (&6 / &5) (\z. lift(nsr_kappa L (&1) z)) *
         lnorm (:real^3) (&6) phi`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NSR_COMMUTATOR_IDENTITY] THEN
  (* the integrand is absolutely integrable *)
  SUBGOAL_THEN
   `(\x:real^3. (nsr_K e i j (y - x) * (h x - h y)) % (phi:real^3->real^1) x)
    absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_COMM_TEST_INTEGRABLE THEN ASM_REWRITE_TAC[LIFT_CMUL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    ASM_SIMP_TAC[o_DEF; NSR_COMM_KERNEL_CONTINUOUS; LIFT_SUB] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[CONTINUOUS_ON_CONST];
    ALL_TAC] THEN
  (* the 6/5 power of the reflected majorant *)
  MP_TAC(SPEC `L:real` NSR_KAPPA_L65) THEN
  ASM_REWRITE_TAC[LSPACE_ALT; IN_ELIM_THM; NORM_LIFT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^3. lift(abs(nsr_kappa L (&1) z) rpow (&6 / &5))`; `y:real^3`]
    NSR_INTEGRAL_REFLECT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* phi in L6 *)
  SUBGOAL_THEN `(phi:real^3->real^1) IN lspace (:real^3) (&6)` MP_TAC THENL
   [MATCH_MP_TAC NSR_LSPACE_COMPACT_SUPPORT THEN
    RULE_ASSUM_TAC(REWRITE_RULE[nsr_test]) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[lspace; IN_ELIM_THM] THEN STRIP_TAC THEN
  (* Hoelder (6/5, 6) *)
  MP_TAC(ISPECL [`\x:real^3. abs(nsr_kappa L (&1) (y - x))`;
                 `\x:real^3. norm((phi:real^3->real^1) x)`; `&6 / &5`; `&6`]
    NSR_HOELDER_REAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV;
      CONV_TAC REAL_RAT_REDUCE_CONV;
      CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC MEASURABLE_ON_LIFT_ABS THEN
      REWRITE_TAC[NSR_COMM_KAPPA_MEASURABLE];
      MATCH_MP_TAC MEASURABLE_ON_NORM THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `drop(integral (:real^3)
      (\x. lift(abs(nsr_kappa L (&1) (y - x)) * norm((phi:real^3->real^1) x))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; LIFT_DROP; IN_UNIV] THEN
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC NSR_COMM_POINTWISE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH `a <= b ==> b = c ==> a <= c`)) THEN
    ASM_REWRITE_TAC[lnorm; NORM_LIFT]]);;

