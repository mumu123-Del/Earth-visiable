(* ========================================================================= *)
(* Unit nsr_kernels: the regularized Newtonian kernels N_e, D_e, K_e and the *)
(* approximate identity rho_e (positivity of c, integrals, derivatives,      *)
(* uniform bounds, scaling, the L1 convergence of D_e to D_0), the cutoff    *)
(* psi_R and its derivative constants nsr_C1, nsr_C2, the first-order Green  *)
(* identity at the origin, and the radial mollifiers theta, rho and their    *)
(* rescalings.                                                               *)
(* Fragment f0: header, the constant c, kernel algebra (scaling, bounds).   *)
(* ========================================================================= *)

needs "src/ns_m6_base.ml";;
needs "src/ns_smooth_elem.ml";;
needs "src/nsr_integrability.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The constant c is positive: its defining integral is at least 3/32 on    *)
(* the unit cube.                                                            *)
(* ------------------------------------------------------------------------- *)

let NSR_KERN_C_INTEGRAND_ABSINT = prove
 (`(\z:real^3. lift(&3 / ((&1 + norm z pow 2) pow 2 * sqrt(&1 + norm z pow 2))))
   absolutely_integrable_on (:real^3)`,
  MP_TAC(ISPECL [`\z:real^3. lift(&1 / ((&1 + norm z pow 2) pow 2 * sqrt(&1 + norm z pow 2)))`;
                 `(:real^3)`; `&3`] ABSOLUTELY_INTEGRABLE_CMUL) THEN
  REWRITE_TAC[NSR_INTEGRABLE_POW52; GSYM LIFT_CMUL] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NSR_KERN_C_INTEGRAL_POS = prove
 (`&0 < drop(integral (:real^3)
          (\z. lift(&3 / ((&1 + norm z pow 2) pow 2 * sqrt(&1 + norm z pow 2)))))`,
  ABBREV_TAC `f = \z:real^3. lift(&3 / ((&1 + norm z pow 2) pow 2 * sqrt(&1 + norm z pow 2)))` THEN
  SUBGOAL_THEN `(f:real^3->real^1) integrable_on (:real^3)` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    REWRITE_TAC[NSR_KERN_C_INTEGRAND_ABSINT]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^3->real^1) integrable_on interval[vec 0,vec 1]` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC `(:real^3)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:real^3. &0 <= drop(f z)` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC[LIFT_DROP] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN MP_TAC(ISPEC `norm(z:real^3) pow 2` REAL_LE_POW_2) THEN
      MP_TAC(ISPECL [`norm(z:real^3)`; `2`] REAL_POW_LE) THEN
      REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LE THEN
      MP_TAC(ISPECL [`norm(z:real^3)`; `2`] REAL_POW_LE) THEN
      REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:real^3. z IN interval[vec 0,vec 1] ==> &3 / &32 <= drop(f z)` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; VEC_COMPONENT] THEN
    DISCH_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC[LIFT_DROP] THEN
    SUBGOAL_THEN `norm(z:real^3) pow 2 <= &3` ASSUME_TAC THENL
     [REWRITE_TAC[NORM_POW_2; DOT_3] THEN
      FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN
                              MP_TAC(SPEC `3` th)) THEN
      REWRITE_TAC[ARITH] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `a <= &1 /\ b <= &1 /\ c <= &1 ==> a + b + c <= &3`) THEN
      REPEAT CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `x * x <= &1 * &1 ==> x * x <= &1`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `a = &1 + norm(z:real^3) pow 2` THEN
    SUBGOAL_THEN `&1 <= a /\ a <= &4` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN MP_TAC(ISPECL [`norm(z:real^3)`; `2`] REAL_POW_LE) THEN
      REWRITE_TAC[NORM_POS_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sqrt a /\ sqrt a <= &2` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LSQRT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < a pow 2 * sqrt a /\ a pow 2 * sqrt a <= &32` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= &16 * &2 ==> x <= &32`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_ARITH `&16 = &4 pow 2`] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
        ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= &3 / &32 * (&32 - x) ==> &3 / &32 * x <= &3`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `drop(integral (interval[vec 0:real^3,vec 1]) f)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `drop(integral (interval[vec 0:real^3,vec 1]) (\z. lift(&3 / &32)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[INTEGRAL_CONST; CONTENT_UNIT; VECTOR_MUL_LID; LIFT_DROP] THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DROP_LE THEN ASM_REWRITE_TAC[INTEGRABLE_CONST; LIFT_DROP];
    MATCH_MP_TAC INTEGRAL_SUBSET_DROP_LE THEN ASM_REWRITE_TAC[SUBSET_UNIV]]);;

let NSR_C_POS = prove
 (`&0 < nsr_c`,
  REWRITE_TAC[nsr_c] THEN MATCH_MP_TAC REAL_LT_INV THEN
  REWRITE_TAC[NSR_KERN_C_INTEGRAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* s = |z|^2 + e^2 and its square root are positive off (e, z) = (0, 0);    *)
(* the scaling identities (K3).                                              *)
(* ------------------------------------------------------------------------- *)

let NSR_KERN_S_POS = prove
 (`!e (z:real^3). ~(z = vec 0) \/ ~(e = &0) ==> &0 < norm z pow 2 + e pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `e:real` REAL_LE_POW_2) THEN
  MP_TAC(ISPEC `norm(z:real^3)` REAL_LE_POW_2) THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [SUBGOAL_THEN `&0 < norm(z:real^3) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[NORM_POS_LT]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < e pow 2` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_2; REAL_LT_SQUARE]; ALL_TAC] THEN
    REAL_ARITH_TAC]);;

let NSR_KERN_SQRT_S_POS = prove
 (`!e (z:real^3). ~(z = vec 0) \/ ~(e = &0)
     ==> &0 < sqrt(norm z pow 2 + e pow 2)`,
  SIMP_TAC[SQRT_POS_LT; NSR_KERN_S_POS]);;

let NSR_KERN_SQRT_SCALE = prove
 (`!t s. &0 < t ==> sqrt(t pow 2 * s) = t * sqrt s`,
  SIMP_TAC[SQRT_MUL; POW_2_SQRT; REAL_LT_IMP_LE]);;

let NSR_KERN_SCALE_S1 = prove
 (`!e (z:real^3). &0 < e
     ==> norm(inv e % z) pow 2 + &1 pow 2 = inv e pow 2 * (norm z pow 2 + e pow 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> abs e = e`] THEN
  UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD);;

let NSR_KERN_SCALE_S0 = prove
 (`!e (z:real^3). &0 < e
     ==> norm(inv e % z) pow 2 + &0 pow 2 = inv e pow 2 * (norm z pow 2 + &0 pow 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> abs e = e`] THEN
  UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD);;

let NSR_KERNEL_SCALING = prove
 (`!e i j z. &0 < e
            ==> nsr_D e i z = inv(e pow 2) * nsr_D (&1) i (inv e % z) /\
                nsr_D (&0) i z = inv(e pow 2) * nsr_D (&0) i (inv e % z) /\
                nsr_K e i j z = inv(e pow 3) * nsr_K (&1) i j (inv e % z) /\
                nsr_rhoe e z = inv(e pow 3) * nsr_rhoe (&1) (inv e % z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < inv e` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  REWRITE_TAC[nsr_D; nsr_K; nsr_rhoe; VECTOR_MUL_COMPONENT] THEN
  ASM_SIMP_TAC[NSR_KERN_SCALE_S1; NSR_KERN_SCALE_S0; NSR_KERN_SQRT_SCALE] THEN
  SUBGOAL_THEN `&0 < norm(z:real^3) pow 2 + e pow 2 /\
                &0 < sqrt(norm(z:real^3) pow 2 + e pow 2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_KERN_S_POS; NSR_KERN_SQRT_S_POS; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `&0 < e` THEN
    UNDISCH_TAC `&0 < norm(z:real^3) pow 2 + e pow 2` THEN
    UNDISCH_TAC `&0 < sqrt(norm(z:real^3) pow 2 + e pow 2)` THEN
    CONV_TAC REAL_FIELD;
    ASM_CASES_TAC `z:real^3 = vec 0` THENL
     [ASM_REWRITE_TAC[VECTOR_MUL_RZERO; VEC_COMPONENT; REAL_MUL_RZERO; REAL_NEG_0;
                      real_div; REAL_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < norm(z:real^3) pow 2 + &0 pow 2 /\
                  &0 < sqrt(norm(z:real^3) pow 2 + &0 pow 2)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NSR_KERN_S_POS; NSR_KERN_SQRT_S_POS]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < e` THEN
    UNDISCH_TAC `&0 < norm(z:real^3) pow 2 + &0 pow 2` THEN
    UNDISCH_TAC `&0 < sqrt(norm(z:real^3) pow 2 + &0 pow 2)` THEN
    CONV_TAC REAL_FIELD;
    ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < e` THEN
    UNDISCH_TAC `&0 < norm(z:real^3) pow 2 + e pow 2` THEN
    UNDISCH_TAC `&0 < sqrt(norm(z:real^3) pow 2 + e pow 2)` THEN
    CONV_TAC REAL_FIELD;
    UNDISCH_TAC `&0 < e` THEN
    UNDISCH_TAC `&0 < norm(z:real^3) pow 2 + e pow 2` THEN
    UNDISCH_TAC `&0 < sqrt(norm(z:real^3) pow 2 + e pow 2)` THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Uniform bounds (K2): with r = |z| <= sqrt s and r^2 <= s,               *)
(* |N_e| <= c/r, |D_e| <= c/r^2, |K_e| <= 4c/r^3.                           *)
(* ------------------------------------------------------------------------- *)

let NSR_KERN_INV_BOUNDS = prove
 (`!r s q. &0 < r /\ r pow 2 <= s /\ r <= q
           ==> &0 <= inv q /\ inv q <= inv r /\
               &0 <= inv(s * q) /\ inv(s * q) <= inv(r pow 3) /\
               &0 <= inv(s pow 2 * q) /\ inv(s pow 2 * q) <= inv(r pow 5)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < r pow 2 /\ &0 < r pow 3 /\ &0 < r pow 5` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `(r pow 2) pow 2 <= s pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `r pow 3 <= s * q /\ r pow 5 <= s pow 2 * q` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `r pow 3 = r pow 2 * r /\ r pow 5 = (r pow 2) pow 2 * r`] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC);;

let NSR_KERN_BOUNDS_UVW = prove
 (`!c r a b d w u v.
     &0 <= c /\ &0 < r /\ abs a <= r /\ abs b <= r /\ abs d <= &1 /\
     &0 <= w /\ w <= inv r /\ &0 <= u /\ u <= inv(r pow 3) /\
     &0 <= v /\ v <= inv(r pow 5)
     ==> abs(c * w) <= c * inv r /\
         abs(--(c * a) * u) <= c * r * inv(r pow 3) /\
         abs(c * (&3 * a * b * v - d * u)) <=
         c * (&3 * r * r * inv(r pow 5) + &1 * inv(r pow 3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= abs a /\ &0 <= abs b /\ &0 <= abs d /\ &0 <= r`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `abs x <= x' /\ abs y <= y' ==> abs(x - y) <= x' + y'`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`; REAL_POS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]]]);;

let NSR_KERN_BOUNDS_ALG = prove
 (`!c r s q a b d.
     &0 <= c /\ &0 < r /\ r pow 2 <= s /\ r <= q /\
     abs a <= r /\ abs b <= r /\ abs d <= &1
     ==> abs(c / q) <= c / r /\
         abs(--(c * a) / (s * q)) <= c / r pow 2 /\
         abs(c * (&3 * a * b / (s pow 2 * q) - d / (s * q))) <= &4 * c / r pow 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `s:real`; `q:real`] NSR_KERN_INV_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[real_div] THEN
  SUBGOAL_THEN `c * inv(r pow 2) = c * r * inv(r pow 3) /\
                &4 * c * inv(r pow 3) =
                c * (&3 * r * r * inv(r pow 5) + &1 * inv(r pow 3))`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC NSR_KERN_BOUNDS_UVW THEN ASM_REWRITE_TAC[]);;
let NSR_KERNEL_BOUNDS = prove
 (`!e i j z. &0 <= e /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ ~(z = vec 0)
            ==> abs(nsr_N e z) <= nsr_c / norm z /\
                abs(nsr_D e i z) <= nsr_c / norm z pow 2 /\
                abs(nsr_K e i j z) <= &4 * nsr_c / norm z pow 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[nsr_N; nsr_D; nsr_K] THEN
  MATCH_MP_TAC NSR_KERN_BOUNDS_ALG THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; NSR_C_POS; NORM_POS_LT; COMPONENT_LE_NORM] THEN
  SUBGOAL_THEN `norm(z:real^3) pow 2 <= norm z pow 2 + e pow 2` ASSUME_TAC THENL
   [MP_TAC(ISPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RSQRT] THEN
  COND_CASES_TAC THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Unit nsr_kernels, fragment f1: derivatives of the kernels (K1).  The     *)
(* chain rule for a real profile of s = |y|^2 + e^2, the 1D derivatives of   *)
(* c / sqrt t and 1 / (t sqrt t), the Frechet derivatives of N_e and D_e    *)
(* wherever s > 0 (e > 0, or e = 0 and z /= 0), lifted-real smoothness      *)
(* rules, and the two theorems NSR_NEWTON_DERIVS, NSR_NEWTON0_DERIVS.        *)
(* ========================================================================= *)

let NSR_KERN_CHAIN_REAL = prove
 (`!(g:real->real) g' (f:real^N->real^1) f' (z:real^N).
     (f has_derivative f') (at z) /\
     (g has_real_derivative g') (atreal (drop(f z)))
     ==> ((\y. lift(g(drop(f y)))) has_derivative (\h. g' % f' h)) (at z)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HAS_REAL_FRECHET_DERIVATIVE_AT]) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:real^N->real^1`; `lift o (g:real->real) o drop`;
                 `f':real^N->real^1`; `\x:real^1. g' % x`; `z:real^N`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let NSR_KERN_HAS_DERIV_S = prove
 (`!e (z:real^3).
     ((\y. lift(norm y pow 2 + e pow 2)) has_derivative
      (\h. lift(&2 * (z dot h)))) (at z)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `z:real^3` HAS_DERIVATIVE_SQNORM_AT) THEN
  DISCH_THEN(MP_TAC o C CONJ
    (ISPECL [`lift(e pow 2)`; `at (z:real^3)`] HAS_DERIVATIVE_CONST)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_DERIVATIVE_ADD) THEN
  REWRITE_TAC[GSYM LIFT_ADD; VECTOR_ADD_RID; LIFT_CMUL]);;

let NSR_KERN_RADIAL_DERIV = prove
 (`!(g:real->real) g' e (z:real^3).
     (g has_real_derivative g') (atreal (norm z pow 2 + e pow 2))
     ==> ((\y. lift(g(norm y pow 2 + e pow 2))) has_derivative
          (\h. lift(&2 * g' * (z dot h)))) (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `g':real`; `\y:real^3. lift(norm y pow 2 + e pow 2)`;
                 `\h:real^3. lift(&2 * (z dot h))`; `z:real^3`] NSR_KERN_CHAIN_REAL) THEN
  ASM_REWRITE_TAC[NSR_KERN_HAS_DERIV_S; LIFT_DROP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL] THEN GEN_TAC THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

let NSR_KERN_G1_DERIV = prove
 (`!c t. &0 < t
         ==> ((\t. c / sqrt t) has_real_derivative (--c / (&2 * t * sqrt t))) (atreal t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt t /\ sqrt t pow 2 = t` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(DISCH_ALL(REAL_DIFF_CONV
    `((\t. c / sqrt t) has_real_derivative f') (atreal t)`)) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `&0 < t` THEN UNDISCH_TAC `&0 < sqrt t` THEN
  UNDISCH_TAC `sqrt t pow 2 = t` THEN CONV_TAC REAL_FIELD);;

let NSR_KERN_G2_DERIV = prove
 (`!t. &0 < t
       ==> ((\t. inv(t * sqrt t)) has_real_derivative
            (--(&3) / (&2 * t pow 2 * sqrt t))) (atreal t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt t /\ sqrt t pow 2 = t` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t * sqrt t` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  MP_TAC(DISCH_ALL(REAL_DIFF_CONV
    `((\t. inv(t * sqrt t)) has_real_derivative f') (atreal t)`)) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `&0 < t` THEN UNDISCH_TAC `&0 < sqrt t` THEN
  UNDISCH_TAC `sqrt t pow 2 = t` THEN CONV_TAC REAL_FIELD);;

let NSR_KERN_N_HAS_DERIV = prove
 (`!e (z:real^3). ~(z = vec 0) \/ ~(e = &0)
     ==> ((\y. lift(nsr_N e y)) has_derivative
          (\h. lift(sum(1..3) (\k. nsr_D e k z * h$k)))) (at z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < norm(z:real^3) pow 2 + e pow 2 /\
                &0 < sqrt(norm(z:real^3) pow 2 + e pow 2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_KERN_S_POS; NSR_KERN_SQRT_S_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. nsr_c / sqrt t`;
                 `--nsr_c / (&2 * (norm(z:real^3) pow 2 + e pow 2) *
                             sqrt(norm(z:real^3) pow 2 + e pow 2))`;
                 `e:real`; `z:real^3`] NSR_KERN_RADIAL_DERIV) THEN
  ASM_SIMP_TAC[NSR_KERN_G1_DERIV] THEN
  REWRITE_TAC[nsr_N] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; nsr_D; SUM_3; DOT_3] THEN GEN_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `&0 < norm(z:real^3) pow 2 + e pow 2` THEN
  UNDISCH_TAC `&0 < sqrt(norm(z:real^3) pow 2 + e pow 2)` THEN
  CONV_TAC REAL_FIELD);;

let NSR_KERN_LINEAR_COORD = prove
 (`!c i. linear (\y:real^3. lift(--(c * y$i)))`,
  REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
  REAL_ARITH_TAC);;

let NSR_KERN_D_HAS_DERIV = prove
 (`!e i (z:real^3). 1 <= i /\ i <= 3 /\ (~(z = vec 0) \/ ~(e = &0))
     ==> ((\y. lift(nsr_D e i y)) has_derivative
          (\h. lift(sum(1..3) (\k. nsr_K e i k z * h$k)))) (at z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  (SUBGOAL_THEN `&0 < norm(z:real^3) pow 2 + e pow 2 /\
                 &0 < sqrt(norm(z:real^3) pow 2 + e pow 2)` STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[NSR_KERN_S_POS; NSR_KERN_SQRT_S_POS]; ALL_TAC]) THEN
  MP_TAC(ISPECL [`\t. inv(t * sqrt t)`;
                 `--(&3) / (&2 * (norm(z:real^3) pow 2 + e pow 2) pow 2 *
                            sqrt(norm(z:real^3) pow 2 + e pow 2))`;
                 `e:real`; `z:real^3`] NSR_KERN_RADIAL_DERIV) THEN
  ASM_SIMP_TAC[NSR_KERN_G2_DERIV] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\y:real^3. --(nsr_c * y$i)`; `\h:real^3. --(nsr_c * h$i)`;
                 `\y:real^3. lift(inv((norm y pow 2 + e pow 2) *
                                       sqrt(norm y pow 2 + e pow 2)))`;
                 `\h:real^3. lift(&2 * --(&3) / (&2 * (norm(z:real^3) pow 2 + e pow 2) pow 2 *
                            sqrt(norm(z:real^3) pow 2 + e pow 2)) * (z dot h))`;
                 `z:real^3`] HAS_DERIVATIVE_MUL_AT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[NSR_KERN_LINEAR_COORD]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; nsr_D; nsr_K; real_div; GSYM LIFT_CMUL; GSYM LIFT_ADD] THEN
  GEN_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[SUM_3; DOT_3] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
  UNDISCH_TAC `&0 < norm(z:real^3) pow 2 + e pow 2` THEN
  UNDISCH_TAC `&0 < sqrt(norm(z:real^3) pow 2 + e pow 2)` THEN
  CONV_TAC REAL_FIELD);;

(* Lifted-real closure rules for smooth_map_on, in the higher-order-matching *)
(* form lift(f x) (pattern of NS_BP_SL_ADD etc. in ns_t46_asm.ml).          *)

let NSR_KERN_SL_CONST = prove
 (`!s c. smooth_map_on s (\x:real^M. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NSR_KERN_SL_COORD = prove
 (`!s k. open s ==> smooth_map_on s (\x:real^M. lift(x$k))`,
  REWRITE_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;

let NSR_KERN_SL_NORMSQ = prove
 (`!s. open s ==> smooth_map_on s (\x:real^M. lift(norm x pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. x`] SMOOTH_MAP_ON_NORM_POW2_OPEN) THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID]);;

let NSR_KERN_SL_ADD = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NSR_KERN_SL_SUB = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_SUB) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NSR_KERN_SL_MUL = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NSR_KERN_SL_NEG = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NSR_KERN_SL_POW = prove
 (`!s (f:real^M->real) n.
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `n:num`]
    SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NSR_KERN_SL_INV = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> ~(f x = &0))
     ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NSR_KERN_SL_DIV = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
     (!x. x IN s ==> ~(g x = &0))
     ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_DIV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NSR_KERN_SL_SQRT = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_SQRT) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NSR_KERN_SL_SSTEP = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(smooth_step(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`]
    SMOOTH_MAP_ON_SMOOTH_STEP_COMPOSE) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

(* Tactic for smoothness of lifted real expressions; side conditions of     *)
(* inv, / and sqrt are left as goals.                                       *)
let NSR_KERN_SMOOTH_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC NSR_KERN_SL_CONST;
    MATCH_MP_TAC NSR_KERN_SL_COORD THEN REWRITE_TAC[OPEN_UNIV];
    MATCH_MP_TAC NSR_KERN_SL_NORMSQ THEN REWRITE_TAC[OPEN_UNIV];
    MATCH_MP_TAC NSR_KERN_SL_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC;
    MATCH_MP_TAC NSR_KERN_SL_SUB THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC;
    MATCH_MP_TAC NSR_KERN_SL_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC;
    MATCH_MP_TAC NSR_KERN_SL_NEG THEN REWRITE_TAC[OPEN_UNIV];
    MATCH_MP_TAC NSR_KERN_SL_POW THEN REWRITE_TAC[OPEN_UNIV];
    MATCH_MP_TAC NSR_KERN_SL_INV THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC;
    MATCH_MP_TAC NSR_KERN_SL_DIV THEN REWRITE_TAC[OPEN_UNIV] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NSR_KERN_SL_SQRT THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC;
    MATCH_MP_TAC NSR_KERN_SL_SSTEP THEN REWRITE_TAC[OPEN_UNIV]]);;

let NSR_KERN_DENOM_NZ = prove
 (`!e (z:real^3). ~(z = vec 0) \/ ~(e = &0)
     ==> &0 < norm z pow 2 + e pow 2 /\
         &0 < sqrt(norm z pow 2 + e pow 2) /\
         ~(sqrt(norm z pow 2 + e pow 2) = &0) /\
         ~((norm z pow 2 + e pow 2) * sqrt(norm z pow 2 + e pow 2) = &0) /\
         ~((norm z pow 2 + e pow 2) pow 2 * sqrt(norm z pow 2 + e pow 2) = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < norm(z:real^3) pow 2 + e pow 2 /\
                &0 < sqrt(norm(z:real^3) pow 2 + e pow 2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_KERN_S_POS; NSR_KERN_SQRT_S_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ENTIRE; REAL_POW_EQ_0; REAL_LT_IMP_NZ]);;

let NSR_KERN_SUM_BASIS = prove
 (`!(a:num->real) i. 1 <= i /\ i <= 3
     ==> sum(1..3) (\k. a k * (basis i:real^3)$k) = a i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[SUM_3; BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

let NSR_KERN_SIDE_TAC =
  REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `x:real^3` THEN
  MP_TAC(SPECL [`e:real`; `x:real^3`] NSR_KERN_DENOM_NZ) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ];;

let NSR_NEWTON_DERIVS = prove
 (`!e. &0 < e
      ==> smooth_map_on (:real^3) (\z. lift(nsr_N e z)) /\
          (!i. smooth_map_on (:real^3) (\z. lift(nsr_D e i z))) /\
          (!i j. smooth_map_on (:real^3) (\z. lift(nsr_K e i j z))) /\
          (!i z. 1 <= i /\ i <= 3
                 ==> partial_derivative i (\z. lift(nsr_N e z)) z = lift(nsr_D e i z)) /\
          (!i j z. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
                   ==> partial_derivative j (\z. lift(nsr_D e i z)) z =
                       lift(nsr_K e i j z)) /\
          (!z. sum(1..3) (\i. nsr_K e i i z) = --(nsr_rhoe e z))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(e = &0)` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[nsr_N] THEN NSR_KERN_SMOOTH_TAC THEN NSR_KERN_SIDE_TAC;
    GEN_TAC THEN REWRITE_TAC[nsr_D] THEN NSR_KERN_SMOOTH_TAC THEN NSR_KERN_SIDE_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[nsr_K] THEN NSR_KERN_SMOOTH_TAC THEN
    NSR_KERN_SIDE_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`e:real`; `z:real^3`] NSR_KERN_N_HAS_DERIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_EQ] THEN
    MP_TAC(ISPECL [`\k. nsr_D e k (z:real^3)`; `i:num`] NSR_KERN_SUM_BASIS) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`e:real`; `i:num`; `z:real^3`] NSR_KERN_D_HAS_DERIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_EQ] THEN
    MP_TAC(ISPECL [`\k. nsr_K e i k (z:real^3)`; `j:num`] NSR_KERN_SUM_BASIS) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[NSR_K_TRACE]]);;

let NSR_NEWTON0_DERIVS = prove
 (`!i z. 1 <= i /\ i <= 3 /\ ~(z = vec 0)
        ==> ((\y. lift(nsr_N (&0) y)) has_derivative
             (\h. lift(sum(1..3) (\k. nsr_D (&0) k z * h$k)))) (at z) /\
            ((\y. lift(nsr_D (&0) i y)) has_derivative
             (\h. lift(sum(1..3) (\k. nsr_K (&0) i k z * h$k)))) (at z) /\
            sum(1..3) (\k. nsr_K (&0) k k z) = &0`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NSR_KERN_N_HAS_DERIV; NSR_KERN_D_HAS_DERIV] THEN
  REWRITE_TAC[nsr_K; SUM_3] THEN
  MP_TAC(ISPECL [`(z:real^3)$1`; `(z:real^3)$2`; `(z:real^3)$3`; `&0`;
                 `norm(z:real^3) pow 2 + &0 pow 2`;
                 `sqrt(norm(z:real^3) pow 2 + &0 pow 2)`; `nsr_c`] NSR_K_TRACE_ALG) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`&0`; `z:real^3`] NSR_KERN_DENOM_NZ) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN DISCH_TAC THEN
    REWRITE_TAC[NORM_POW_2; DOT_3] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_POW_ZERO; ARITH; real_div; REAL_MUL_LZERO; REAL_MUL_RZERO;
              REAL_NEG_0]);;

(* ========================================================================= *)
(* Unit nsr_kernels, fragment f2: integrability (K4).  rho_1 = c (3 / P)    *)
(* with P = (1 + |z|^2)^2 sqrt(1 + |z|^2), so its integral is 1 by the     *)
(* choice of c; rho_e and |z| rho_e by scaling; the far bound               *)
(* |D_1 - D_0| <= (3/2) c |z|^-4 from a^2 = r^2 + 1 (no mean value theorem);  *)
(* D_1 - D_0 in L1 by the majorant lemma of nsr_integrability, and the       *)
(* L1 identity for D_e - D_0 by scaling; D_0 is L1 near 0 and L2 at          *)
(* infinity (measurable and dominated).                                      *)
(* ========================================================================= *)

let NSR_KERN_RHOE_NONNEG = prove
 (`!e (z:real^3). &0 <= nsr_rhoe e z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nsr_rhoe] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[NSR_C_POS; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  MATCH_MP_TAC SQRT_POS_LE THEN
  MP_TAC(ISPEC `e:real` REAL_LE_POW_2) THEN
  MP_TAC(ISPEC `norm(z:real^3)` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

let NSR_KERN_RHOE1_EQ = prove
 (`!z:real^3. nsr_rhoe (&1) z =
              nsr_c * (&3 / ((&1 + norm z pow 2) pow 2 * sqrt(&1 + norm z pow 2)))`,
  GEN_TAC THEN
  REWRITE_TAC[nsr_rhoe; REAL_ARITH `n pow 2 + &1 pow 2 = &1 + n pow 2`] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NSR_KERN_RHOE1_INTEGRAL = prove
 (`(\z:real^3. lift(nsr_rhoe (&1) z)) absolutely_integrable_on (:real^3) /\
   drop(integral (:real^3) (\z. lift(nsr_rhoe (&1) z))) = &1`,
  REWRITE_TAC[NSR_KERN_RHOE1_EQ; LIFT_CMUL] THEN
  SIMP_TAC[ABSOLUTELY_INTEGRABLE_CMUL; NSR_KERN_C_INTEGRAND_ABSINT] THEN
  SIMP_TAC[INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
           NSR_KERN_C_INTEGRAND_ABSINT; DROP_CMUL] THEN
  REWRITE_TAC[nsr_c] THEN MATCH_MP_TAC REAL_MUL_LINV THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN REWRITE_TAC[NSR_KERN_C_INTEGRAL_POS]);;

let NSR_KERN_SCALE_ABSINT = prove
 (`!(g:real^3->real^1) e c.
     &0 < e /\ g absolutely_integrable_on (:real^3)
     ==> (\z. c % g(inv e % z)) absolutely_integrable_on (:real^3) /\
         drop(integral (:real^3) (\z. c % g(inv e % z))) =
         c * e pow 3 * drop(integral (:real^3) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^3->real^1`; `e:real`] NSR_INTEGRAL_SCALING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CMUL; INTEGRAL_CMUL;
               ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; DROP_CMUL]);;

let NSR_RHOE_INTEGRAL = prove
 (`!e. &0 < e
      ==> (\z. lift(nsr_rhoe e z)) absolutely_integrable_on (:real^3) /\
          drop(integral (:real^3) (\z. lift(nsr_rhoe e z))) = &1 /\
          (!z. &0 <= nsr_rhoe e z)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[NSR_KERN_RHOE_NONNEG] THEN
  SUBGOAL_THEN `(\z. lift(nsr_rhoe e z)) =
                (\z:real^3. inv(e pow 3) % lift(nsr_rhoe (&1) (inv e % z)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL] THEN ASM_MESON_TAC[NSR_KERNEL_SCALING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z:real^3. lift(nsr_rhoe (&1) z)`; `e:real`; `inv(e pow 3)`]
    NSR_KERN_SCALE_ABSINT) THEN
  ASM_REWRITE_TAC[NSR_KERN_RHOE1_INTEGRAL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD);;

let NSR_KERN_MOMENT1_ABSINT = prove
 (`(\z:real^3. lift(norm z * nsr_rhoe (&1) z)) absolutely_integrable_on (:real^3)`,
  MP_TAC(ISPECL [`\z:real^3. lift(norm z / ((&1 + norm z pow 2) pow 2 *
                                            sqrt(&1 + norm z pow 2)))`;
                 `(:real^3)`; `&3 * nsr_c`] ABSOLUTELY_INTEGRABLE_CMUL) THEN
  REWRITE_TAC[NSR_INTEGRABLE_NORM_POW52; GSYM LIFT_CMUL] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; NSR_KERN_RHOE1_EQ] THEN GEN_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NSR_RHOE_MOMENT = prove
 (`!e. &0 < e
      ==> (\z. lift(norm z * nsr_rhoe e z)) absolutely_integrable_on (:real^3) /\
          drop(integral (:real^3) (\z. lift(norm z * nsr_rhoe e z))) =
          e * drop(integral (:real^3) (\z. lift(norm z * nsr_rhoe (&1) z)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\z. lift(norm z * nsr_rhoe e z)) =
                (\z:real^3. (e * inv(e pow 3)) %
                            lift(norm(inv e % z) * nsr_rhoe (&1) (inv e % z)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL] THEN X_GEN_TAC `z:real^3` THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`e:real`; `1`; `1`; `z:real^3`] NSR_KERNEL_SCALING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> abs e = e`] THEN
    UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z:real^3. lift(norm z * nsr_rhoe (&1) z)`; `e:real`;
                 `e * inv(e pow 3)`] NSR_KERN_SCALE_ABSINT) THEN
  ASM_REWRITE_TAC[NSR_KERN_MOMENT1_ABSINT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD);;

let NSR_KERN_CUBE_DIFF = prove
 (`!r a. &0 < r /\ &0 < a /\ a pow 2 = r pow 2 + &1
         ==> &0 <= inv(r pow 3) - inv(a pow 3) /\
             inv(r pow 3) - inv(a pow 3) <= &3 / &2 * inv(r pow 5)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `r < a` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `a pow 2 <= r pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `r pow 3 < a pow 3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < r pow 3 /\ &0 < a pow 3 /\ &0 < r pow 2 /\ r pow 2 <= a pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv(r pow 3) - inv(a pow 3) =
                (a pow 3 - r pow 3) * (inv(r pow 3) * inv(a pow 3))` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < r pow 3` THEN UNDISCH_TAC `&0 < a pow 3` THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(r pow 3) * inv(a pow 3)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_LT_INV]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `a pow 3 - r pow 3 <= &3 / &2 * a` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= r * (&1 - &2 * r * (a - r))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      SUBGOAL_THEN `&1 - &2 * r * (a - r) = (a - r) pow 2` SUBST1_TAC THENL
       [UNDISCH_TAC `a pow 2 = r pow 2 + &1` THEN CONV_TAC REAL_RING;
        REWRITE_TAC[REAL_LE_POW_2]];
      ALL_TAC] THEN
    SUBGOAL_THEN `a pow 3 = a * r pow 2 + a` SUBST1_TAC THENL
     [UNDISCH_TAC `a pow 2 = r pow 2 + &1` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&3 / &2 * a) * (inv(r pow 3) * inv(a pow 3))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `(&3 / &2 * a) * (inv(r pow 3) * inv(a pow 3)) =
                &3 / &2 * inv(r pow 3) * inv(a pow 2)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `inv(r pow 5) = inv(r pow 3) * inv(r pow 2)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_INV_MUL; GSYM REAL_POW_ADD; ARITH]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_INV; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC);;

let NSR_KERN_D_DIFF_FAR = prove
 (`!i (z:real^3). ~(z = vec 0)
     ==> abs(nsr_D (&1) i z - nsr_D (&0) i z) <= &3 / &2 * nsr_c * inv(norm z pow 4)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `r = norm(z:real^3)` THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REWRITE_TAC[NORM_POS_LT]; ALL_TAC] THEN
  ABBREV_TAC `a = sqrt(r pow 2 + &1)` THEN
  SUBGOAL_THEN `&0 < a /\ a pow 2 = r pow 2 + &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POW_2] THEN
    MP_TAC(ISPEC `r:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nsr_D (&1) i z - nsr_D (&0) i z =
                nsr_c * (z:real^3)$i * (inv(r pow 3) - inv(a pow 3))` SUBST1_TAC THENL
   [REWRITE_TAC[nsr_D] THEN
    ASM_REWRITE_TAC[REAL_POW_ONE; REAL_POW_ZERO; ARITH_EQ; REAL_ADD_RID] THEN
    ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `r pow 2 + &1 = a pow 2` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < a` THEN UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:real`; `a:real`] NSR_KERN_CUBE_DIFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`; NSR_C_POS; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `nsr_c * r * (&3 / &2 * inv(r pow 5))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[NSR_C_POS; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    EXPAND_TAC "r" THEN REWRITE_TAC[COMPONENT_LE_NORM];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD]);;

let NSR_KERN_D_CONT = prove
 (`!e i (z:real^3). 1 <= i /\ i <= 3 /\ (~(z = vec 0) \/ ~(e = &0))
     ==> (\y. lift(nsr_D e i y)) continuous at z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  REWRITE_TAC[differentiable] THEN
  EXISTS_TAC `\h:real^3. lift(sum(1..3) (\k. nsr_K e i k z * h$k))` THEN
  MATCH_MP_TAC NSR_KERN_D_HAS_DERIV THEN ASM_REWRITE_TAC[]);;

let NSR_KERN_D1_MAJORANT_ABSINT = prove
 (`(\z:real^3. lift(&2 * nsr_c * (if norm z <= &1 then inv(norm z rpow &2) else &0) +
                    &3 / &2 * nsr_c * (if &1 <= norm z then inv(norm z rpow &4) else &0)))
   absolutely_integrable_on (:real^3)`,
  REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ADD THEN CONJ_TAC THEN
  REPEAT(MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL) THENL
   [MATCH_MP_TAC NSR_RPOW_INTEGRABLE_NEAR0; MATCH_MP_TAC NSR_RPOW_INTEGRABLE_AT_INFINITY] THEN
  REAL_ARITH_TAC);;

let NSR_KERN_D1_ABSINT = prove
 (`!i. 1 <= i /\ i <= 3
       ==> (\z:real^3. lift(nsr_D (&1) i z - nsr_D (&0) i z))
           absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_ABSINT_MAJORANT_OFF0 THEN
  EXISTS_TAC `\z:real^3. &2 * nsr_c * (if norm z <= &1 then inv(norm z rpow &2) else &0) +
                    &3 / &2 * nsr_c * (if &1 <= norm z then inv(norm z rpow &4) else &0)` THEN
  REWRITE_TAC[NSR_KERN_D1_MAJORANT_ABSINT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[LIFT_SUB] THEN MATCH_MP_TAC CONTINUOUS_SUB THEN
    CONJ_TAC THEN MATCH_MP_TAC NSR_KERN_D_CONT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN REWRITE_TAC[NORM_LIFT; RPOW_POW] THEN
  SUBGOAL_THEN `&0 <= nsr_c * inv(norm(z:real^3) pow 2) /\
                &0 <= nsr_c * inv(norm(z:real^3) pow 4)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[NSR_C_POS; REAL_LT_IMP_LE; REAL_LE_INV_EQ; REAL_POW_LE; NORM_POS_LE];
    ALL_TAC] THEN
  ASM_CASES_TAC `norm(z:real^3) <= &1` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`&1`; `i:num`; `i:num`; `z:real^3`] NSR_KERNEL_BOUNDS) THEN
    MP_TAC(ISPECL [`&0`; `i:num`; `i:num`; `z:real^3`] NSR_KERNEL_BOUNDS) THEN
    ASM_REWRITE_TAC[REAL_POS] THEN REWRITE_TAC[real_div] THEN
    COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_ARITH `~(x <= &1) ==> &1 <= x`] THEN
    MP_TAC(ISPECL [`i:num`; `z:real^3`] NSR_KERN_D_DIFF_FAR) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let NSR_D_L1_CONVERGENCE = prove
 (`!e i. &0 < e /\ 1 <= i /\ i <= 3
        ==> (\z. lift(nsr_D e i z - nsr_D (&0) i z)) absolutely_integrable_on (:real^3) /\
            drop(integral (:real^3) (\z. lift(abs(nsr_D e i z - nsr_D (&0) i z)))) =
            e * drop(integral (:real^3) (\z. lift(abs(nsr_D (&1) i z - nsr_D (&0) i z))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:real^3. nsr_D e i z - nsr_D (&0) i z =
               inv(e pow 2) * (nsr_D (&1) i (inv e % z) - nsr_D (&0) i (inv e % z))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`e:real`; `i:num`; `i:num`; `z:real^3`]
      NSR_KERNEL_SCALING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < inv(e pow 2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_POW_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < x ==> abs x = x`; LIFT_CMUL] THEN
  MP_TAC(ISPECL [`\z:real^3. lift(nsr_D (&1) i z - nsr_D (&0) i z)`; `e:real`;
                 `inv(e pow 2)`] NSR_KERN_SCALE_ABSINT) THEN
  ASM_SIMP_TAC[NSR_KERN_D1_ABSINT] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`\z:real^3. lift(abs(nsr_D (&1) i z - nsr_D (&0) i z))`; `e:real`;
                 `inv(e pow 2)`] NSR_KERN_SCALE_ABSINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\z:real^3. lift(nsr_D (&1) i z - nsr_D (&0) i z)`; `(:real^3)`]
      ABSOLUTELY_INTEGRABLE_ABS_1) THEN
    ASM_SIMP_TAC[NSR_KERN_D1_ABSINT; LIFT_DROP];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD);;

let NSR_KERN_MEAS_OFF0 = prove
 (`!f:real^3->real^N. f continuous_on ((:real^3) DIFF {vec 0})
                      ==> f measurable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] MEASURABLE_ON_SPIKE_SET) THEN
  EXISTS_TAC `(:real^3) DIFF {vec 0}` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{vec 0:real^3}` THEN
    REWRITE_TAC[NEGLIGIBLE_SING] THEN SET_TAC[];
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
    SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING]]);;

let NSR_KERN_D0_MEAS = prove
 (`!i. 1 <= i /\ i <= 3
       ==> (\z:real^3. lift(nsr_D (&0) i z)) measurable_on (:real^3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_KERN_MEAS_OFF0 THEN
  MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NSR_KERN_D_CONT THEN ASM_REWRITE_TAC[]);;

let NSR_KERN_D0_ORIGIN = prove
 (`!i. nsr_D (&0) i (vec 0:real^3) = &0`,
  REWRITE_TAC[nsr_D; VEC_COMPONENT; REAL_MUL_RZERO; REAL_NEG_0; real_div;
              REAL_MUL_LZERO]);;

let NSR_D0_SPLIT = prove
 (`!i r. 1 <= i /\ i <= 3 /\ &0 < r
        ==> (\z. lift(if norm z <= r then nsr_D (&0) i z else &0))
              absolutely_integrable_on (:real^3) /\
            (\z. lift(if r <= norm z then nsr_D (&0) i z pow 2 else &0))
              absolutely_integrable_on (:real^3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THENL
   [EXISTS_TAC `\z:real^3. lift(nsr_c * (if norm z <= r then inv(norm z rpow &2) else &0))`;
    EXISTS_TAC `\z:real^3. lift(nsr_c pow 2 *
                                (if r <= norm z then inv(norm z rpow &4) else &0))`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COND_RAND] THEN MATCH_MP_TAC MEASURABLE_ON_CASES THEN
    ASM_SIMP_TAC[NSR_KERN_D0_MEAS; MEASURABLE_ON_CONST] THEN
    SUBGOAL_THEN `{x:real^3 | norm x <= r} = cball(vec 0,r)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CBALL_0];
      REWRITE_TAC[LEBESGUE_MEASURABLE_CBALL]];
    REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN
    MATCH_MP_TAC NSR_RPOW_INTEGRABLE_NEAR0 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    X_GEN_TAC `z:real^3` THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[NORM_LIFT; LIFT_DROP; RPOW_POW] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_ABS_0; REAL_MUL_RZERO; REAL_LE_REFL] THEN
    ASM_CASES_TAC `z:real^3 = vec 0` THENL
     [ASM_REWRITE_TAC[NSR_KERN_D0_ORIGIN; REAL_ABS_0; NORM_0] THEN
      REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_INV_0; REAL_MUL_RZERO; REAL_LE_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`&0`; `i:num`; `i:num`; `z:real^3`] NSR_KERNEL_BOUNDS) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; real_div] THEN REAL_ARITH_TAC;
    REWRITE_TAC[COND_RAND] THEN MATCH_MP_TAC MEASURABLE_ON_CASES THEN
    REWRITE_TAC[MEASURABLE_ON_CONST; REAL_POW_2] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `{x:real^3 | r <= norm x} = (:real^3) DIFF ball(vec 0,r)`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_BALL_0; REAL_NOT_LT];
        SIMP_TAC[LEBESGUE_MEASURABLE_DIFF; LEBESGUE_MEASURABLE_UNIV;
                 LEBESGUE_MEASURABLE_BALL]];
      MATCH_MP_TAC MEASURABLE_ON_LIFT_MUL THEN ASM_SIMP_TAC[NSR_KERN_D0_MEAS]];
    REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN
    MATCH_MP_TAC NSR_RPOW_INTEGRABLE_AT_INFINITY THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `z:real^3` THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[NORM_LIFT; LIFT_DROP; RPOW_POW] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_ABS_0; REAL_MUL_RZERO; REAL_LE_REFL] THEN
    SUBGOAL_THEN `~(z:real^3 = vec 0)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM NORM_POS_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`&0`; `i:num`; `i:num`; `z:real^3`] NSR_KERNEL_BOUNDS) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_ABS_POW] THEN
    SUBGOAL_THEN `nsr_c pow 2 * inv(norm(z:real^3) pow 4) = (nsr_c / norm z pow 2) pow 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_POW_MUL; REAL_POW_INV; REAL_POW_POW; ARITH];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

(* ========================================================================= *)
(* Unit nsr_kernels, fragment f3: the cutoff psi_R = smooth_bump R (2R).    *)
(* Scaling of partial derivatives under x -> a x, psi_R(x) = psi_1(x/R), so  *)
(* |grad psi_R|^2 (x) = R^-2 |grad psi_1|^2 (x/R) and likewise R^-4 for the   *)
(* Hessian; psi_1 is flat outside the ball of radius 2, so both are bounded  *)
(* by compactness, which gives the existence of the constants of nsr_C1,     *)
(* nsr_C2 for all R at once; the Lipschitz bound of psi^2 by                *)
(* DIFFERENTIABLE_BOUND with onorm <= |grad|.                                *)
(* ========================================================================= *)

let NSR_KERN_PD_SCALE = prove
 (`!(f:real^3->real^N) a k (x:real^3).
     f differentiable (at (a % x))
     ==> partial_derivative k (\y. f(a % y)) x = a % partial_derivative k f (a % x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:real^3. a % y`; `f:real^3->real^N`; `\y:real^3. a % y`;
                 `frechet_derivative (f:real^3->real^N) (at (a % x))`; `x:real^3`]
    DIFF_CHAIN_AT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_SCALING];
      ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[partial_derivative] THEN
  MATCH_MP_TAC LINEAR_CMUL THEN MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN
  ASM_REWRITE_TAC[]);;

let NSR_CUT_FACTS = prove
 (`!R. &0 < R
      ==> smooth_map_on (:real^3) (\x. lift(nsr_cut R x)) /\
          (!x. &0 <= nsr_cut R x /\ nsr_cut R x <= &1) /\
          (!x. norm x <= R ==> nsr_cut R x = &1) /\
          (!x. &2 * R <= norm x ==> nsr_cut R x = &0) /\
          (!x. nsr_cut R x = nsr_cut (&1) (inv R % x))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= R /\ R < &2 * R` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[nsr_cut] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_BUMP_SMOOTH THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SMOOTH_BUMP_BOUNDS];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_BUMP_1 THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_BUMP_0 THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN REWRITE_TAC[smooth_bump; NORM_MUL; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < R ==> abs R = R`] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < R` THEN CONV_TAC REAL_FIELD]);;

let NSR_KERN_CUT1_SMOOTH = prove
 (`smooth_map_on (:real^3) (\y. lift(nsr_cut (&1) y)) /\
   (!k. smooth_map_on (:real^3) (partial_derivative k (\y. lift(nsr_cut (&1) y)))) /\
   (!j k. smooth_map_on (:real^3)
            (partial_derivative j (partial_derivative k (\y. lift(nsr_cut (&1) y)))))`,
  SUBGOAL_THEN `smooth_map_on (:real^3) (\y. lift(nsr_cut (&1) y))` ASSUME_TAC THENL
   [MP_TAC(SPEC `&1` NSR_CUT_FACTS) THEN REWRITE_TAC[REAL_LT_01] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV]);;

let NSR_KERN_CUT_PD1 = prove
 (`!R k (x:real^3). &0 < R
     ==> partial_derivative k (\y. lift(nsr_cut R y)) x =
         inv R % partial_derivative k (\y. lift(nsr_cut (&1) y)) (inv R % x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y:real^3. lift(nsr_cut R y)) = (\y. lift(nsr_cut (&1) (inv R % y)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[NSR_CUT_FACTS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real^3. lift(nsr_cut (&1) y)`; `inv R`; `k:num`; `x:real^3`]
    NSR_KERN_PD_SCALE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; NSR_KERN_CUT1_SMOOTH]);;

let NSR_KERN_CUT_PD2 = prove
 (`!R j k (x:real^3). &0 < R
     ==> partial_derivative j (partial_derivative k (\y. lift(nsr_cut R y))) x =
         (inv R * inv R) %
         partial_derivative j (partial_derivative k (\y. lift(nsr_cut (&1) y))) (inv R % x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `partial_derivative k (\y:real^3. lift(nsr_cut R y)) =
                (\y. (\z. inv R % partial_derivative k (\y. lift(nsr_cut (&1) y)) z)
                     (inv R % y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[NSR_KERN_CUT_PD1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\z:real^3. inv R % partial_derivative k (\y. lift(nsr_cut (&1) y)) z`;
                 `inv R`; `j:num`; `x:real^3`] NSR_KERN_PD_SCALE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    REWRITE_TAC[OPEN_UNIV; NSR_KERN_CUT1_SMOOTH; ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`j:num`; `inv R`;
                 `partial_derivative k (\y:real^3. lift(nsr_cut (&1) y))`;
                 `inv R % x:real^3`] PARTIAL_DERIVATIVE_CMUL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV; NSR_KERN_CUT1_SMOOTH];
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC]);;

let NSR_KERN_CUT1_PD_ZERO = prove
 (`!j k (y:real^3). &2 < norm y
     ==> partial_derivative k (\y. lift(nsr_cut (&1) y)) y = vec 0 /\
         partial_derivative j (partial_derivative k (\y. lift(nsr_cut (&1) y))) y = vec 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `U = (:real^3) DIFF cball(vec 0,&2)` THEN
  SUBGOAL_THEN `open (U:real^3->bool) /\ (y:real^3) IN U /\
                (!w:real^3. w IN U ==> &2 < norm w)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN
    SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_CBALL; IN_DIFF; IN_UNIV; IN_CBALL_0] THEN
    ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^3. w IN U
                  ==> partial_derivative k (\y. lift(nsr_cut (&1) y)) w = vec 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `\y:real^3. lift(nsr_cut (&1) y)`; `\y:real^3. lift(&0)`;
                   `U:real^3->bool`; `w:real^3`] PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
    ASM_REWRITE_TAC[PARTIAL_DERIVATIVE_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPEC `&1` NSR_CUT_FACTS) THEN REWRITE_TAC[REAL_LT_01] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC[REAL_MUL_RID] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`j:num`; `partial_derivative k (\y:real^3. lift(nsr_cut (&1) y))`;
                 `\y:real^3. vec 0:real^1`; `U:real^3->bool`; `y:real^3`]
    PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CONST]);;

let NSR_KERN_BOUNDED_SUPPORT = prove
 (`!(f:real^3->real) r.
     (\x. lift(f x)) continuous_on (:real^3) /\ (!x. r < norm x ==> f x = &0)
     ==> ?B. &0 < B /\ !x. abs(f x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^3. lift(f x)`; `cball(vec 0:real^3,r)`]
    COMPACT_CONTINUOUS_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_CBALL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_CBALL_0; NORM_LIFT] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^3` THEN
  ASM_CASES_TAC `norm(x:real^3) <= r` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(f:real^3->real) x = &0` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NSR_KERN_SL_SUM = prove
 (`!s (f:num->real^M->real) k.
     open s /\ FINITE k /\ (!i. i IN k ==> smooth_map_on s (\x. lift(f i x)))
     ==> smooth_map_on s (\x. lift(sum k (\i. f i x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\(i:num) (x:real^M). lift(f i x)`; `k:num->bool`]
    SMOOTH_MAP_ON_LIFT_SUM) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let NSR_KERN_CUT_G1 = prove
 (`smooth_map_on (:real^3) (\y. lift(nsr_gradsq (\y. lift(nsr_cut (&1) y)) y)) /\
   (!y:real^3. &2 < norm y ==> nsr_gradsq (\y. lift(nsr_cut (&1) y)) y = &0) /\
   (!R x:real^3. &0 < R
      ==> nsr_gradsq (\y. lift(nsr_cut R y)) x =
          inv R pow 2 * nsr_gradsq (\y. lift(nsr_cut (&1) y)) (inv R % x))`,
  REWRITE_TAC[nsr_gradsq] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NSR_KERN_SL_SUM THEN REWRITE_TAC[OPEN_UNIV; FINITE_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(:real^3)`;
                   `partial_derivative j (\y:real^3. lift(nsr_cut (&1) y))`]
      SMOOTH_MAP_ON_NORM_POW2_OPEN) THEN
    REWRITE_TAC[OPEN_UNIV; NSR_KERN_CUT1_SMOOTH];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NSR_KERN_CUT1_PD_ZERO; NORM_0] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NSR_KERN_CUT_PD1; NORM_MUL; REAL_POW_MUL; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < R ==> abs R = R`]]);;

let NSR_KERN_CUT_G2 = prove
 (`smooth_map_on (:real^3)
     (\y. lift(sum(1..3) (\k. nsr_gradsq
            (partial_derivative k (\y. lift(nsr_cut (&1) y))) y))) /\
   (!y:real^3. &2 < norm y
      ==> sum(1..3) (\k. nsr_gradsq
            (partial_derivative k (\y. lift(nsr_cut (&1) y))) y) = &0) /\
   (!R x:real^3. &0 < R
      ==> sum(1..3) (\k. nsr_gradsq (partial_derivative k (\y. lift(nsr_cut R y))) x) =
          (inv R * inv R) pow 2 *
          sum(1..3) (\k. nsr_gradsq
            (partial_derivative k (\y. lift(nsr_cut (&1) y))) (inv R % x)))`,
  REWRITE_TAC[nsr_gradsq] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NSR_KERN_SL_SUM THEN REWRITE_TAC[OPEN_UNIV; FINITE_NUMSEG] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC NSR_KERN_SL_SUM THEN REWRITE_TAC[OPEN_UNIV; FINITE_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(:real^3)`;
                   `partial_derivative j (partial_derivative k
                      (\y:real^3. lift(nsr_cut (&1) y)))`]
      SMOOTH_MAP_ON_NORM_POW2_OPEN) THEN
    REWRITE_TAC[OPEN_UNIV; NSR_KERN_CUT1_SMOOTH];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_EQ_0 THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NSR_KERN_CUT1_PD_ZERO; NORM_0] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NSR_KERN_CUT_PD2; NORM_MUL; REAL_POW_MUL; REAL_ABS_INV; REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < R ==> abs R = R`]]);;

let NSR_KERN_C1_EXISTS = prove
 (`?C. &1 <= C /\
       !R x. &0 < R ==> sqrt(nsr_gradsq (\y. lift(nsr_cut R y)) x) <= C / R`,
  MP_TAC(ISPECL [`\y:real^3. nsr_gradsq (\y. lift(nsr_cut (&1) y)) y`; `&2`]
    NSR_KERN_BOUNDED_SUPPORT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[NSR_KERN_CUT_G1; SMOOTH_MAP_ON_CONTINUOUS_ON]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `max (&1) (sqrt B)` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `x:real^3`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[NSR_KERN_CUT_G1] THEN REWRITE_TAC[SQRT_MUL] THEN
  ASM_SIMP_TAC[POW_2_SQRT; REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[real_div] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= max (&1) y`) THEN
  MATCH_MP_TAC SQRT_MONO_LE THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `inv R % x:real^3`) THEN REAL_ARITH_TAC);;

let NSR_KERN_C2_EXISTS = prove
 (`?C. &1 <= C /\
       !R x. &0 < R
             ==> sqrt(sum(1..3) (\k. nsr_gradsq
                       (partial_derivative k (\y. lift(nsr_cut R y))) x))
                 <= C / R pow 2`,
  MP_TAC(ISPECL [`\y:real^3. sum(1..3) (\k. nsr_gradsq
                   (partial_derivative k (\y. lift(nsr_cut (&1) y))) y)`; `&2`]
    NSR_KERN_BOUNDED_SUPPORT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[NSR_KERN_CUT_G2; SMOOTH_MAP_ON_CONTINUOUS_ON]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `max (&1) (sqrt B)` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `x:real^3`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[NSR_KERN_CUT_G2] THEN REWRITE_TAC[SQRT_MUL] THEN
  SUBGOAL_THEN `&0 <= inv R * inv R` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POW_2_SQRT] THEN
  SUBGOAL_THEN `max (&1) (sqrt B) / R pow 2 = (inv R * inv R) * max (&1) (sqrt B)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < R` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= max (&1) y`) THEN
  MATCH_MP_TAC SQRT_MONO_LE THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `inv R % x:real^3`) THEN REAL_ARITH_TAC);;

let NSR_CUT_DERIV_BOUNDS = prove
 (`&1 <= nsr_C1 /\ &1 <= nsr_C2 /\
  !R x. &0 < R
        ==> sqrt(nsr_gradsq (\y. lift(nsr_cut R y)) x) <= nsr_C1 / R /\
            sqrt(sum(1..3) (\k. nsr_gradsq (partial_derivative k (\y. lift(nsr_cut R y))) x))
            <= nsr_C2 / R pow 2`,
  MP_TAC(SELECT_RULE NSR_KERN_C1_EXISTS) THEN REWRITE_TAC[GSYM nsr_C1] THEN
  MP_TAC(SELECT_RULE NSR_KERN_C2_EXISTS) THEN REWRITE_TAC[GSYM nsr_C2] THEN
  MESON_TAC[]);;

let NSR_KERN_FRECHET_GRAD = prove
 (`!(f:real^3->real^1) x h.
     f differentiable (at x)
     ==> frechet_derivative f (at x) h =
         lift(sum(1..3) (\k. h$k * drop(partial_derivative k f x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `linear(frechet_derivative (f:real^3->real^1) (at x))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LINEAR_FRECHET_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN `h:real^3 = vsum(1..3) (\k. h$k % basis k)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [MP_TAC(ISPEC `h:real^3` BASIS_EXPANSION) THEN REWRITE_TAC[DIMINDEX_3] THEN
    SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG; o_DEF; LINEAR_CMUL] THEN
  REWRITE_TAC[LIFT_SUM; o_DEF; LIFT_CMUL; LIFT_DROP; partial_derivative]);;

let NSR_KERN_ONORM_GRAD = prove
 (`!(f:real^3->real^1) x B.
     f differentiable (at x) /\ sqrt(nsr_gradsq f x) <= B
     ==> onorm(frechet_derivative f (at x)) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `frechet_derivative (f:real^3->real^1) (at x)` ONORM) THEN
  ASM_SIMP_TAC[LINEAR_FRECHET_DERIVATIVE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN X_GEN_TAC `h:real^3` THEN
  ASM_SIMP_TAC[NSR_KERN_FRECHET_GRAD; NORM_LIFT] THEN
  SUBGOAL_THEN `sum(1..3) (\k. h$k * drop(partial_derivative k (f:real^3->real^1) x)) =
                h dot nsr_grad f x` SUBST1_TAC THENL
   [REWRITE_TAC[nsr_grad; DOT_3; SUM_3] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(h:real^3) * norm(nsr_grad (f:real^3->real^1) x)` THEN
  REWRITE_TAC[NORM_CAUCHY_SCHWARZ_ABS] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[NORM_POS_LE] THEN
  SUBGOAL_THEN `norm(nsr_grad (f:real^3->real^1) x) = sqrt(nsr_gradsq f x)`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_REWRITE_TAC LAND_CONV [vector_norm] THEN AP_TERM_TAC THEN
  REWRITE_TAC[nsr_gradsq; nsr_grad; DOT_3; SUM_3; NORM_1; REAL_POW2_ABS] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH] THEN
  REWRITE_TAC[REAL_POW_2]);;

let NSR_CUT_LIPSCHITZ = prove
 (`!R x y. &0 < R
          ==> abs(nsr_cut R x pow 2 - nsr_cut R y pow 2) <=
              min (&2 * nsr_C1 / R * norm(x - y)) (&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\x. lift(nsr_cut R x)) /\
                (!x:real^3. &0 <= nsr_cut R x /\ nsr_cut R x <= &1)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_CUT_FACTS]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(nsr_cut R x - nsr_cut R y) <= nsr_C1 / R * norm(x - y:real^3)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\y:real^3. lift(nsr_cut R y)`;
                   `\x:real^3. frechet_derivative (\y. lift(nsr_cut R y)) (at x)`;
                   `(:real^3)`; `nsr_C1 / R`] DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN ANTS_TAC THENL
     [SUBGOAL_THEN `!z:real^3. (\y. lift(nsr_cut R y)) differentiable at z`
      ASSUME_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
        EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
      X_GEN_TAC `z:real^3` THEN MATCH_MP_TAC NSR_KERN_ONORM_GRAD THEN
      ASM_SIMP_TAC[NSR_CUT_DERIV_BOUNDS];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:real^3`; `y:real^3`]) THEN
    REWRITE_TAC[GSYM LIFT_SUB; NORM_LIFT];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_MIN] THEN
  SUBGOAL_THEN `&0 <= nsr_cut R x /\ nsr_cut R x <= &1 /\
                &0 <= nsr_cut R y /\ nsr_cut R y <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `nsr_cut R x pow 2 - nsr_cut R y pow 2 =
                  (nsr_cut R x - nsr_cut R y) * (nsr_cut R x + nsr_cut R y)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(nsr_cut R x - nsr_cut R y) * &2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `&0 <= nsr_cut R x pow 2 /\ nsr_cut R x pow 2 <= &1 /\
                  &0 <= nsr_cut R y pow 2 /\ nsr_cut R y pow 2 <= &1`
    MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Unit nsr_kernels, fragment f4: the first-order Green identity at the     *)
(* origin (K5g): zeta(0) = sum_j int D0_j d_j zeta for every test zeta.     *)
(* For e > 0, integration by parts against the smooth kernel gives          *)
(* int rho_e zeta = sum_j int D_e,j d_j zeta (since sum_j K_e,jj = -rho_e);  *)
(* the approximate identity gives |zeta(0) - int rho_e zeta| <= C e, and    *)
(* the L1 identity for D_e - D_0 gives |int (D_e - D_0) d_j zeta| <= C e.    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Generic tools copied from unit nsr_energy_w (lemmas NSR_EW_SMOOTH_LINE    *)
(* ... NSR_EW_IBP_UNIV), renamed with the prefix NSR_KERN_; proofs           *)
(* unchanged.                                                                *)
(* ------------------------------------------------------------------------- *)

let NSR_KERN_SMOOTH_LINE = prove
 (`!(f:real^3->real^N) j k x.
     smooth_map_on (:real^3) f
     ==> ((\s. f(x + s % basis j)$k) has_real_derivative
          partial_derivative j f x$k) (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:real^3->real^N) differentiable (at x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real^3. lift((f:real^3->real^N) y$k)`;
                 `frechet_derivative (\y:real^3. lift((f:real^3->real^N) y$k)) (at x)`;
                 `x:real^3`; `basis j:real^3`; `&0`] HAS_REAL_DERIVATIVE_ALONG_LINE) THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID; LIFT_DROP] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
    MATCH_MP_TAC NSE_LIFT_COMPONENT_DIFFERENTIABLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM partial_derivative] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT; LIFT_DROP]);;

let NSR_KERN_SMOOTH_RCONT = prove
 (`!(f:real^3->real^N) k x.
     smooth_map_on (:real^3) f ==> (\y. f y$k) real_continuous (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_LIFT_COMPONENT_COMPOSE THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV; ETA_AX]);;

let NSR_KERN_VANISH_OPEN = prove
 (`!(g:real^3->real^N) w.
     open w /\ (!z. z IN w ==> g z = vec 0)
     ==> !z. z IN w
             ==> g z = vec 0 /\
                 (!j. partial_derivative j g z = vec 0) /\
                 (!j k. partial_derivative k (partial_derivative j g) z = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL [`[j:num]`; `g:real^3->real^N`; `w:real^3->bool`]
                  ITERATED_PARTIAL_VANISH_OPEN) THEN
    ASM_SIMP_TAC[iterated_partial];
    MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN
    MP_TAC(ISPECL [`[k:num; j]`; `g:real^3->real^N`; `w:real^3->bool`]
                  ITERATED_PARTIAL_VANISH_OPEN) THEN
    ASM_SIMP_TAC[iterated_partial]]);;

let NSR_KERN_VANISH_BALL = prove
 (`!(g:real^3->real^N) B.
     (!z. B < norm z ==> g z = vec 0)
     ==> !z. B < norm z
             ==> g z = vec 0 /\
                 (!j. partial_derivative j g z = vec 0) /\
                 (!j k. partial_derivative k (partial_derivative j g) z = vec 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`g:real^3->real^N`; `(:real^3) DIFF cball(vec 0,B)`]
                NSR_KERN_VANISH_OPEN) THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_CBALL_0; REAL_NOT_LE] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_CBALL]; SIMP_TAC[]]);;

let NSR_KERN_TEST_SUPPORT = prove
 (`!(phi:real^3->real^N).
     nsr_test phi
     ==> ?r. &0 < r /\
             !x. r <= norm x
                 ==> phi x = vec 0 /\
                     (!j. partial_derivative j phi x = vec 0) /\
                     (!j k. partial_derivative k (partial_derivative j phi) x = vec 0)`,
  GEN_TAC THEN REWRITE_TAC[nsr_test; bounded; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real` o CONJUNCT2) THEN
  EXISTS_TAC `abs B + &1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`phi:real^3->real^N`; `abs B`] NSR_KERN_VANISH_BALL) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:real^3`) THEN
    ASM_CASES_TAC `(phi:real^3->real^N) z = vec 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

let NSR_KERN_OUTSIDE_BOX = prove
 (`!(x:real^3) r.
     ~(x IN interval[--(abs r + &1) % vec 1,(abs r + &1) % vec 1])
     ==> r <= norm x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_INTERVAL; NOT_FORALL_THM; NOT_IMP; DIMINDEX_3] THEN
  REWRITE_TAC[VECTOR_MUL_COMPONENT; VECTOR_NEG_COMPONENT; VEC_COMPONENT;
              REAL_MUL_RID] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`x:real^3`; `i:num`] COMPONENT_LE_NORM) THEN
  ASM_REWRITE_TAC[DIMINDEX_3] THEN ASM_REAL_ARITH_TAC);;

let NSR_KERN_UNIV_BOX = prove
 (`!(g:real^3->real) r.
     (!x. g real_continuous (at x)) /\ (!x. r <= norm x ==> g x = &0)
     ==> (\x. lift(g x)) integrable_on (:real^3) /\
         integral (:real^3) (\x. lift(g x)) =
         integral (interval[--(abs r + &1) % vec 1,(abs r + &1) % vec 1])
                  (\x. lift(g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NSE_INTEGRAL_UNIV_BOX THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC NSR_KERN_OUTSIDE_BOX THEN ASM_REWRITE_TAC[]);;

let NSR_KERN_CS_INTEGRABLE = prove
 (`!(g:real^3->real) r.
     (!x. g real_continuous (at x)) /\ (!x. r <= norm x ==> g x = &0)
     ==> (\x. lift(g x)) integrable_on (:real^3)`,
  MESON_TAC[NSR_KERN_UNIV_BOX]);;

let NSR_KERN_IBP_UNIV = prove
 (`!(g:real^3->real) g' j r.
     1 <= j /\ j <= 3 /\
     (!x. g real_continuous (at x)) /\ (!x. g' real_continuous (at x)) /\
     (!x. ((\s. g(x + s % basis j)) has_real_derivative g' x) (atreal (&0))) /\
     (!x. r <= norm x ==> g x = &0 /\ g' x = &0)
     ==> (\x. lift(g' x)) integrable_on (:real^3) /\
         integral (:real^3) (\x. lift(g' x)) = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g':real^3->real`; `r:real`] NSR_KERN_UNIV_BOX) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NSE_INTEGRAL_DERIVATIVE_COMPACT THEN
  EXISTS_TAC `g:real^3->real` THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[DIMINDEX_3] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC NSR_KERN_OUTSIDE_BOX THEN ASM_REWRITE_TAC[]);;

let NSR_KERN_SMOOTH_RCONT1 = prove
 (`!(f:real^3->real) x.
     smooth_map_on (:real^3) (\y. lift(f y)) ==> f real_continuous (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]);;

let NSR_KERN_RHOE_SMOOTH = prove
 (`!e. &0 < e ==> smooth_map_on (:real^3) (\z. lift(nsr_rhoe e z))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(e = &0)` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  REWRITE_TAC[nsr_rhoe] THEN NSR_KERN_SMOOTH_TAC THEN NSR_KERN_SIDE_TAC);;

let NSR_KERN_TEST_SMOOTH = prove
 (`!(zeta:real^3->real^1). nsr_test zeta
     ==> smooth_map_on (:real^3) zeta /\
         smooth_map_on (:real^3) (\x. lift(drop(zeta x))) /\
         (!j. smooth_map_on (:real^3) (\x. lift(drop(partial_derivative j zeta x))))`,
  GEN_TAC THEN REWRITE_TAC[nsr_test] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV]);;

let NSR_KERN_TEST_BOUNDS = prove
 (`!(zeta:real^3->real^1). nsr_test zeta
     ==> ?L. &0 < L /\
             (!x j. 1 <= j /\ j <= 3 ==> abs(drop(partial_derivative j zeta x)) <= L) /\
             (!x y. abs(drop(zeta x) - drop(zeta y)) <= L * norm(x - y))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_KERN_TEST_SMOOTH) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o MATCH_MP NSR_KERN_TEST_SUPPORT) THEN
  MP_TAC(ISPECL [`\x:real^3. nsr_gradsq (zeta:real^3->real^1) x`; `r:real`]
    NSR_KERN_BOUNDED_SUPPORT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[nsr_gradsq] THEN
      MATCH_MP_TAC NSR_KERN_SL_SUM THEN REWRITE_TAC[OPEN_UNIV; FINITE_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`(:real^3)`; `partial_derivative j (zeta:real^3->real^1)`]
        SMOOTH_MAP_ON_NORM_POW2_OPEN) THEN
      ASM_SIMP_TAC[OPEN_UNIV; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN REWRITE_TAC[nsr_gradsq] THEN
      MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `partial_derivative j (zeta:real^3->real^1) x = vec 0` SUBST1_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN ANTS_TAC THENL
         [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        REWRITE_TAC[NORM_0] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `sqrt B + &1` THEN
  SUBGOAL_THEN `&0 <= sqrt B` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^3. sqrt(nsr_gradsq (zeta:real^3->real^1) x) <= sqrt B`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`x:real^3`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= b + &1`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sqrt(nsr_gradsq (zeta:real^3->real^1) x)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RSQRT THEN REWRITE_TAC[nsr_gradsq; NORM_1; REAL_POW2_ABS] THEN
    REWRITE_TAC[SUM_3; REAL_POW2_ABS] THEN
    SUBGOAL_THEN `j = 1 \/ j = 2 \/ j = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPEC `drop(partial_derivative 1 (zeta:real^3->real^1) x)` REAL_LE_POW_2) THEN
    MP_TAC(ISPEC `drop(partial_derivative 2 (zeta:real^3->real^1) x)` REAL_LE_POW_2) THEN
    MP_TAC(ISPEC `drop(partial_derivative 3 (zeta:real^3->real^1) x)` REAL_LE_POW_2) THEN
    REWRITE_TAC[REAL_POW2_ABS] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`x:real^3`; `y:real^3`] THEN
    MP_TAC(ISPECL [`zeta:real^3->real^1`;
                   `\x:real^3. frechet_derivative (zeta:real^3->real^1) (at x)`;
                   `(:real^3)`; `sqrt B`] DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN ANTS_TAC THENL
     [SUBGOAL_THEN `!z:real^3. (zeta:real^3->real^1) differentiable at z` ASSUME_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
        EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
      X_GEN_TAC `z:real^3` THEN MATCH_MP_TAC NSR_KERN_ONORM_GRAD THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:real^3`; `y:real^3`]) THEN
    REWRITE_TAC[NORM_1; DROP_SUB] THEN
    MP_TAC(ISPEC `x - y:real^3` NORM_POS_LE) THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN REAL_ARITH_TAC]);;

let NSR_KERN_GREEN_IBP = prove
 (`!e (zeta:real^3->real^1) j.
     &0 < e /\ nsr_test zeta /\ 1 <= j /\ j <= 3
     ==> (\x. lift(nsr_D e j x * drop(partial_derivative j zeta x)))
           integrable_on (:real^3) /\
         (\x. lift(nsr_K e j j x * drop(zeta x))) integrable_on (:real^3) /\
         integral (:real^3) (\x. lift(nsr_D e j x * drop(partial_derivative j zeta x))) =
         --(integral (:real^3) (\x. lift(nsr_K e j j x * drop(zeta x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_KERN_TEST_SMOOTH) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp")) o
              MATCH_MP NSR_KERN_TEST_SUPPORT) THEN
  SUBGOAL_THEN
   `!x:real^3. r <= norm x
      ==> nsr_D e j x * drop(partial_derivative j (zeta:real^3->real^1) x) = &0 /\
          nsr_K e j j x * drop((zeta:real^3->real^1) x) = &0 /\
          nsr_D e j x * drop((zeta:real^3->real^1) x) = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "supp" (fun th -> MP_TAC(MATCH_MP th (ASSUME `r <= norm(x:real^3)`))) THEN
    SIMP_TAC[DROP_VEC; REAL_MUL_RZERO];
    ALL_TAC] THEN
  REMOVE_THEN "supp" (K ALL_TAC) THEN
  MP_TAC(SPEC `e:real` NSR_NEWTON_DERIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. (\x. nsr_D e j x * drop(partial_derivative j (zeta:real^3->real^1) x))
           real_continuous (at x)) /\
    (!x. (\x. nsr_K e j j x * drop((zeta:real^3->real^1) x)) real_continuous (at x)) /\
    (!x. (\x. nsr_D e j x * drop((zeta:real^3->real^1) x)) real_continuous (at x))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC NSR_KERN_SMOOTH_RCONT1 THEN BETA_TAC THEN
    MATCH_MP_TAC NSR_KERN_SL_MUL THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN
    REWRITE_TAC[LIFT_DROP; ETA_AX] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(nsr_D e j x * drop(partial_derivative j (zeta:real^3->real^1) x)))
      integrable_on (:real^3) /\
    (\x. lift(nsr_K e j j x * drop((zeta:real^3->real^1) x))) integrable_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSR_KERN_CS_INTEGRABLE THEN EXISTS_TAC `r:real` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\x:real^3. nsr_D e j x * drop((zeta:real^3->real^1) x)`;
                 `\x:real^3. nsr_K e j j x * drop((zeta:real^3->real^1) x) +
                             nsr_D e j x * drop(partial_derivative j zeta x)`;
                 `j:num`; `r:real`] NSR_KERN_IBP_UNIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:real^3` THEN
      MP_TAC(ISPECL [`\s. nsr_D e j (x + s % basis j)`; `nsr_K e j j x`;
                     `\s. drop((zeta:real^3->real^1) (x + s % basis j))`;
                     `drop(partial_derivative j (zeta:real^3->real^1) x)`; `&0`]
        HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
      REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(ISPECL [`\y:real^3. lift(nsr_D e j y)`;
                         `\h:real^3. lift(sum(1..3) (\k. nsr_K e j k x * h$k))`;
                         `x:real^3`; `basis j:real^3`; `&0`]
            HAS_REAL_DERIVATIVE_ALONG_LINE) THEN
          REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID; LIFT_DROP] THEN
          ANTS_TAC THENL
           [MATCH_MP_TAC NSR_KERN_D_HAS_DERIV THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
            ALL_TAC] THEN
          MP_TAC(ISPECL [`\k. nsr_K e j k (x:real^3)`; `j:num`] NSR_KERN_SUM_BASIS) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
          MP_TAC(ISPECL [`zeta:real^3->real^1`; `j:num`; `1`; `x:real^3`]
            NSR_KERN_SMOOTH_LINE) THEN
          ASM_REWRITE_TAC[GSYM drop]];
        ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN
      ASM_SIMP_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_ADD] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  VECTOR_ARITH_TAC);;

let NSR_KERN_GREEN_SUM = prove
 (`!e (zeta:real^3->real^1). &0 < e /\ nsr_test zeta
     ==> (\x. lift(nsr_rhoe e x * drop(zeta x))) integrable_on (:real^3) /\
         sum(1..3) (\j. drop(integral (:real^3)
                  (\x. lift(nsr_D e j x * drop(partial_derivative j zeta x))))) =
         drop(integral (:real^3) (\x. lift(nsr_rhoe e x * drop(zeta x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:real`; `zeta:real^3->real^1`; `1`] NSR_KERN_GREEN_IBP) THEN
  MP_TAC(ISPECL [`e:real`; `zeta:real^3->real^1`; `2`] NSR_KERN_GREEN_IBP) THEN
  MP_TAC(ISPECL [`e:real`; `zeta:real^3->real^1`; `3`] NSR_KERN_GREEN_IBP) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(\x. lift(nsr_rhoe e x * drop((zeta:real^3->real^1) x))) =
    (\x:real^3. --((lift(nsr_K e 1 1 x * drop(zeta x)) +
                    lift(nsr_K e 2 2 x * drop(zeta x))) +
                   lift(nsr_K e 3 3 x * drop(zeta x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
    MP_TAC(ISPECL [`e:real`; `x:real^3`] NSR_K_TRACE) THEN ASM_REWRITE_TAC[SUM_3] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_NEG; LIFT_EQ] THEN
    MATCH_MP_TAC(REAL_RING
     `a + b + c = --r ==> r * z = --((a * z + b * z) + c * z)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRABLE_NEG; INTEGRABLE_ADD; INTEGRAL_NEG; INTEGRAL_ADD] THEN
  ASM_REWRITE_TAC[SUM_3; DROP_NEG; DROP_ADD] THEN REAL_ARITH_TAC);;

let NSR_KERN_GREEN_APPROX = prove
 (`!zeta:real^3->real^1. nsr_test zeta
     ==> ?C. &0 <= C /\
             !e. &0 < e
                 ==> abs(drop(zeta(vec 0)) -
                         drop(integral (:real^3)
                                (\x. lift(nsr_rhoe e x * drop(zeta x))))) <= C * e`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `L:real` STRIP_ASSUME_TAC o MATCH_MP NSR_KERN_TEST_BOUNDS) THEN
  EXISTS_TAC `L * drop(integral (:real^3) (\z. lift(norm z * nsr_rhoe (&1) z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC INTEGRAL_DROP_POS THEN REWRITE_TAC[LIFT_DROP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      REWRITE_TAC[NSR_KERN_MOMENT1_ABSINT];
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[NORM_POS_LE; NSR_KERN_RHOE_NONNEG]];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` NSR_RHOE_INTEGRAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NSR_RHOE_MOMENT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:real`; `zeta:real^3->real^1`] NSR_KERN_GREEN_SUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^3. lift(drop((zeta:real^3->real^1)(vec 0)) * nsr_rhoe e x)) integrable_on (:real^3) /\
                drop(integral (:real^3) (\x:real^3. lift(drop((zeta:real^3->real^1)(vec 0)) * nsr_rhoe e x))) =
                drop(zeta(vec 0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN
    SUBGOAL_THEN `(\x:real^3. lift(nsr_rhoe e x)) integrable_on (:real^3)` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRABLE_CMUL; INTEGRAL_CMUL; DROP_CMUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `drop((zeta:real^3->real^1)(vec 0)) -
    drop(integral (:real^3) (\x. lift(nsr_rhoe e x * drop((zeta:real^3->real^1) x)))) =
    drop(integral (:real^3)
      (\x. lift(drop((zeta:real^3->real^1)(vec 0)) * nsr_rhoe e x) - lift(nsr_rhoe e x * drop(zeta x))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_SUB; DROP_SUB]; ALL_TAC] THEN
  REWRITE_TAC[GSYM NORM_1] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^3) (\x:real^3. L % lift(norm x * nsr_rhoe e x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGRABLE_SUB];
      MATCH_MP_TAC INTEGRABLE_CMUL THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM LIFT_SUB; NORM_LIFT; LIFT_DROP; DROP_CMUL] THEN
      REWRITE_TAC[REAL_ARITH `c0 * r - r * z = r * (c0 - z)`; REAL_ABS_MUL] THEN
      SIMP_TAC[NSR_KERN_RHOE_NONNEG; REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `L * (n * r) = r * (L * n)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NSR_KERN_RHOE_NONNEG] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`vec 0:real^3`; `x:real^3`]) THEN
      REWRITE_TAC[VECTOR_SUB_LZERO; NORM_NEG]];
    SUBGOAL_THEN `(\x:real^3. lift(norm x * nsr_rhoe e x)) integrable_on (:real^3)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MATCH_ACCEPT_TAC(REAL_ARITH `!L e M:real. L * e * M = (L * M) * e`)]);;

let NSR_KERN_GREEN_DIFF = prove
 (`!(zeta:real^3->real^1) j. nsr_test zeta /\ 1 <= j /\ j <= 3
     ==> ?C. &0 <= C /\
             !e. &0 < e
                 ==> (\x. lift((nsr_D e j x - nsr_D (&0) j x) *
                               drop(partial_derivative j zeta x)))
                       absolutely_integrable_on (:real^3) /\
                     abs(drop(integral (:real^3)
                       (\x. lift((nsr_D e j x - nsr_D (&0) j x) *
                                 drop(partial_derivative j zeta x))))) <= C * e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `L:real` STRIP_ASSUME_TAC o MATCH_MP NSR_KERN_TEST_BOUNDS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_KERN_TEST_SMOOTH) THEN
  EXISTS_TAC `L * drop(integral (:real^3)
                         (\z. lift(abs(nsr_D (&1) j z - nsr_D (&0) j z))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC INTEGRAL_DROP_POS THEN REWRITE_TAC[LIFT_DROP; REAL_ABS_POS] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MP_TAC(ISPECL [`\z:real^3. lift(nsr_D (&1) j z - nsr_D (&0) j z)`; `(:real^3)`]
      ABSOLUTELY_INTEGRABLE_ABS_1) THEN
    ASM_SIMP_TAC[NSR_KERN_D1_ABSINT; LIFT_DROP];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`e:real`; `j:num`] NSR_D_L1_CONVERGENCE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^3. lift(abs(nsr_D e j x - nsr_D (&0) j x))) integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MP_TAC(ISPECL [`\z:real^3. lift(nsr_D e j z - nsr_D (&0) j z)`; `(:real^3)`]
      ABSOLUTELY_INTEGRABLE_ABS_1) THEN
    ASM_SIMP_TAC[LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^3. norm(lift((nsr_D e j x - nsr_D (&0) j x) *
                         drop(partial_derivative j (zeta:real^3->real^1) x))) <=
               drop(L % lift(abs(nsr_D e j x - nsr_D (&0) j x)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^3` THEN
    REWRITE_TAC[NORM_LIFT; DROP_CMUL; LIFT_DROP; REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift((nsr_D e j x - nsr_D (&0) j x) *
              drop(partial_derivative j (zeta:real^3->real^1) x)))
      absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `\x:real^3. L % lift(abs(nsr_D e j x - nsr_D (&0) j x))` THEN
    ASM_SIMP_TAC[INTEGRABLE_CMUL] THEN
    MATCH_MP_TAC MEASURABLE_ON_LIFT_MUL THEN CONJ_TAC THENL
     [UNDISCH_TAC `(\z:real^3. lift(nsr_D e j z - nsr_D (&0) j z))
                     absolutely_integrable_on (:real^3)` THEN
      SIMP_TAC[ABSOLUTELY_INTEGRABLE_MEASURABLE];
      MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM NORM_1] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^3)
                 (\x:real^3. L % lift(abs(nsr_D e j x - nsr_D (&0) j x))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
    ASM_SIMP_TAC[INTEGRABLE_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MATCH_ACCEPT_TAC(REAL_ARITH `!L e M:real. L * e * M = (L * M) * e`)]);;

let NSR_KERN_ZERO_BY_EPS = prove
 (`!a C. &0 <= C /\ (!e. &0 < e ==> abs a <= C * e) ==> a = &0`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_ABS_ZERO] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
  REWRITE_TAC[REAL_ABS_POS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < C + &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `abs a / (C + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  SUBGOAL_THEN `C * (abs a / (C + &1)) = abs a - abs a / (C + &1)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < C + &1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abs a / (C + &1)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV]; REAL_ARITH_TAC]);;

let NSR_KERN_GREEN_SPLIT = prove
 (`!e (zeta:real^3->real^1) j.
     &0 < e /\ nsr_test zeta /\ 1 <= j /\ j <= 3 /\
     (\x. lift((nsr_D e j x - nsr_D (&0) j x) * drop(partial_derivative j zeta x)))
       absolutely_integrable_on (:real^3)
     ==> drop(integral (:real^3)
               (\x. lift(nsr_D (&0) j x * drop(partial_derivative j zeta x)))) =
         drop(integral (:real^3)
               (\x. lift(nsr_D e j x * drop(partial_derivative j zeta x)))) -
         drop(integral (:real^3)
               (\x. lift((nsr_D e j x - nsr_D (&0) j x) *
                         drop(partial_derivative j zeta x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:real`; `zeta:real^3->real^1`; `j:num`] NSR_KERN_GREEN_IBP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. lift(nsr_D (&0) j x * drop(partial_derivative j (zeta:real^3->real^1) x))) =
    (\x. lift(nsr_D e j x * drop(partial_derivative j zeta x)) -
         lift((nsr_D e j x - nsr_D (&0) j x) * drop(partial_derivative j zeta x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_SUB; LIFT_EQ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_SUB; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; DROP_SUB]);;

let NSR_GREEN_AT_0 = prove
 (`!(zeta:real^3->real^1).
     nsr_test zeta
     ==> drop(zeta(vec 0)) =
         sum(1..3) (\j. drop(integral (:real^3)
                               (\x. nsr_D (&0) j x % partial_derivative j zeta x)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j x. nsr_D (&0) j x % partial_derivative j (zeta:real^3->real^1) x =
          lift(nsr_D (&0) j x * drop(partial_derivative j zeta x))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[LIFT_CMUL; LIFT_DROP]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  MATCH_MP_TAC NSR_KERN_ZERO_BY_EPS THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a0")) o
              MATCH_MP NSR_KERN_GREEN_APPROX) THEN
  MP_TAC(ISPECL [`zeta:real^3->real^1`; `1`] NSR_KERN_GREEN_DIFF) THEN
  MP_TAC(ISPECL [`zeta:real^3->real^1`; `2`] NSR_KERN_GREEN_DIFF) THEN
  MP_TAC(ISPECL [`zeta:real^3->real^1`; `3`] NSR_KERN_GREEN_DIFF) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d3"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d2"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1"))) THEN
  EXISTS_TAC `C0 + C1 + C2 + C3` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "a0" (ASSUME_TAC o C MATCH_MP (ASSUME `&0 < e`) o SPEC `e:real`) THEN
  REMOVE_THEN "d1" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `&0 < e`) o SPEC `e:real`) THEN
  REMOVE_THEN "d2" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `&0 < e`) o SPEC `e:real`) THEN
  REMOVE_THEN "d3" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `&0 < e`) o SPEC `e:real`) THEN
  MP_TAC(ISPECL [`e:real`; `zeta:real^3->real^1`] NSR_KERN_GREEN_SUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:real`; `zeta:real^3->real^1`; `1`] NSR_KERN_GREEN_SPLIT) THEN
  MP_TAC(ISPECL [`e:real`; `zeta:real^3->real^1`; `2`] NSR_KERN_GREEN_SPLIT) THEN
  MP_TAC(ISPECL [`e:real`; `zeta:real^3->real^1`; `3`] NSR_KERN_GREEN_SPLIT) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[SUM_3] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `sum(1..3) (\j. drop(integral (:real^3)
                 (\x. lift(nsr_D e j x * drop(partial_derivative j (zeta:real^3->real^1) x))))) =
    drop(integral (:real^3) (\x. lift(nsr_rhoe e x * drop(zeta x))))` THEN
  REWRITE_TAC[SUM_3] THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Unit nsr_kernels, fragment f5: the radial mollifiers.                    *)
(* theta = c q(|x|^2) is smooth (sigma(2s-1)/sqrt s = sigma(2s-1)/sqrt(g s)  *)
(* with g s = s + 1 - sigma(4s-1) > 0) and equals N_0 for |x| >= 1, so       *)
(* rho = -Lap theta vanishes for |x| > 1 (N_0 is harmonic off 0) and, by     *)
(* continuity, for |x| = 1.  Its integral is 1: with the test zeta = psi_2,  *)
(* int rho = int rho zeta = sum_j int d_j theta d_j zeta = sum_j int D0_j     *)
(* d_j zeta = zeta(0) = 1 (NSR_GREEN_AT_0).  The rescalings theta_ep, rho_ep  *)
(* by the chain rule under x -> x/ep and the change of variables.            *)
(* ========================================================================= *)

let NSR_KERN_G_POS = prove
 (`!s. &0 <= s ==> &0 < s + (&1 - smooth_step(&4 * s - &1))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s = &0` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `smooth_step(&4 * &0 - &1) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC SMOOTH_STEP_0 THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    MP_TAC(SPEC `&4 * s - &1` SMOOTH_STEP_BOUNDS) THEN ASM_REAL_ARITH_TAC]);;

let NSR_KERN_Q_ALT = prove
 (`!s. &0 <= s
       ==> nsr_q s = (&1 - smooth_step(&2 * s - &1)) * &2 +
                     smooth_step(&2 * s - &1) *
                     inv(sqrt(s + (&1 - smooth_step(&4 * s - &1))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_q] THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `&2 * s - &1 <= &0` THENL
   [ASM_SIMP_TAC[SMOOTH_STEP_0; REAL_MUL_LZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_step(&4 * s - &1) = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC SMOOTH_STEP_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_ADD_RID]);;

let NSR_KERN_THETA_SMOOTH = prove
 (`smooth_map_on (:real^3) (\x. lift(nsr_theta x))`,
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC
   `\x:real^3. lift(nsr_c * ((&1 - smooth_step(&2 * norm x pow 2 - &1)) * &2 +
                    smooth_step(&2 * norm x pow 2 - &1) *
                    inv(sqrt(norm x pow 2 +
                             (&1 - smooth_step(&4 * norm x pow 2 - &1))))))` THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[nsr_theta] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSR_KERN_Q_ALT THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  NSR_KERN_SMOOTH_TAC THEN REWRITE_TAC[IN_UNIV] THEN
  X_GEN_TAC `x:real^3` THEN
  MP_TAC(SPEC `norm(x:real^3) pow 2` NSR_KERN_G_POS) THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SQRT_POS_LT; REAL_LT_IMP_NZ]);;

let NSR_KERN_THETA_N0 = prove
 (`!x:real^3. &1 <= norm x ==> nsr_theta x = nsr_N (&0) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_theta; nsr_q; nsr_N] THEN
  SUBGOAL_THEN `smooth_step(&2 * norm(x:real^3) pow 2 - &1) = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC SMOOTH_STEP_1 THEN
    SUBGOAL_THEN `&1 pow 2 <= norm(x:real^3) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_ADD_RID; real_div] THEN REAL_ARITH_TAC);;

let NSR_KERN_OPEN_OUT = prove
 (`!r. open {y:real^3 | r < norm y}`,
  GEN_TAC THEN
  SUBGOAL_THEN `{y:real^3 | r < norm y} = (:real^3) DIFF cball(vec 0,r)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_CBALL_0; REAL_NOT_LE];
    SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_CBALL]]);;

let NSR_KERN_N0_PD = prove
 (`!j (x:real^3). 1 <= j /\ j <= 3 /\ ~(x = vec 0)
     ==> partial_derivative j (\y. lift(nsr_N (&0) y)) x = lift(nsr_D (&0) j x) /\
         partial_derivative j (\y. lift(nsr_D (&0) j y)) x = lift(nsr_K (&0) j j x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:num`; `x:real^3`] NSR_NEWTON0_DERIVS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "n")
               (CONJUNCTS_THEN2 (LABEL_TAC "d") (K ALL_TAC))) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "n" (MP_TAC o SPEC `j:num` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_EQ] THEN
    MP_TAC(ISPECL [`\k. nsr_D (&0) k (x:real^3)`; `j:num`] NSR_KERN_SUM_BASIS) THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "d" (MP_TAC o SPEC `j:num` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_EQ] THEN
    MP_TAC(ISPECL [`\k. nsr_K (&0) j k (x:real^3)`; `j:num`] NSR_KERN_SUM_BASIS) THEN
    ASM_REWRITE_TAC[]]);;

let NSR_KERN_THETA_PD1 = prove
 (`!j (x:real^3). 1 <= j /\ j <= 3 /\ &1 < norm x
     ==> partial_derivative j (\y. lift(nsr_theta y)) x = lift(nsr_D (&0) j x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:num`; `\y:real^3. lift(nsr_theta y)`; `\y:real^3. lift(nsr_N (&0) y)`;
                 `{y:real^3 | &1 < norm y}`; `x:real^3`] PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
  ASM_REWRITE_TAC[NSR_KERN_OPEN_OUT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC NSR_KERN_THETA_N0 THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`j:num`; `x:real^3`] NSR_KERN_N0_PD) THEN
  ASM_REWRITE_TAC[GSYM NORM_POS_LT] THEN ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

let NSR_KERN_THETA_PD2 = prove
 (`!j (x:real^3). 1 <= j /\ j <= 3 /\ &1 < norm x
     ==> partial_derivative j (partial_derivative j (\y. lift(nsr_theta y))) x =
         lift(nsr_K (&0) j j x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:num`; `partial_derivative j (\y:real^3. lift(nsr_theta y))`;
                 `\y:real^3. lift(nsr_D (&0) j y)`;
                 `{y:real^3 | &1 < norm y}`; `x:real^3`] PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
  ASM_REWRITE_TAC[NSR_KERN_OPEN_OUT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_KERN_THETA_PD1 THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`j:num`; `x:real^3`] NSR_KERN_N0_PD) THEN
  ASM_REWRITE_TAC[GSYM NORM_POS_LT] THEN ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

let NSR_KERN_RHO_ZERO_OUT = prove
 (`!x:real^3. &1 < norm x ==> nsr_rho x = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_rho; nsr_lap; VSUM_3] THEN
  SIMP_TAC[NSR_KERN_THETA_PD2; ARITH; ASSUME `&1 < norm(x:real^3)`] THEN
  REWRITE_TAC[DROP_ADD; LIFT_DROP] THEN
  MP_TAC(ISPECL [`1`; `x:real^3`] NSR_NEWTON0_DERIVS) THEN
  REWRITE_TAC[ARITH; GSYM NORM_POS_LT] THEN ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUM_3] THEN REAL_ARITH_TAC);;

let NSR_KERN_RHO_SMOOTH = prove
 (`smooth_map_on (:real^3) (\x. lift(nsr_rho x))`,
  REWRITE_TAC[nsr_rho; nsr_lap; LIFT_NEG; LIFT_DROP] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_NEG_OPEN THEN REWRITE_TAC[OPEN_UNIV] THEN
  MP_TAC(ISPECL [`(:real^3)`;
                 `\j:num. partial_derivative j (partial_derivative j
                            (\y:real^3. lift(nsr_theta y)))`;
                 `1..3`] SMOOTH_MAP_ON_VSUM_OPEN) THEN
  REWRITE_TAC[OPEN_UNIV; FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN REWRITE_TAC[OPEN_UNIV]) THEN
  REWRITE_TAC[NSR_KERN_THETA_SMOOTH]);;

let NSR_KERN_RHO_ZERO = prove
 (`!x:real^3. &1 <= norm x ==> nsr_rho x = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^3. lift(nsr_rho x)`; `{y:real^3 | &1 < norm y}`; `vec 0:real^1`]
    CONTINUOUS_CONSTANT_ON_CLOSURE) THEN
  SUBGOAL_THEN `closure {y:real^3 | &1 < norm y} = {y | &1 <= norm y}` SUBST1_TAC THENL
   [SUBGOAL_THEN `{y:real^3 | &1 < norm y} = (:real^3) DIFF cball(vec 0,&1)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_CBALL_0; REAL_NOT_LE];
      REWRITE_TAC[CLOSURE_COMPLEMENT; INTERIOR_CBALL] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_BALL_0; REAL_NOT_LT]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM DROP_EQ; LIFT_DROP; DROP_VEC] THEN
  ANTS_TAC THENL
   [SIMP_TAC[NSR_KERN_RHO_ZERO_OUT] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    REWRITE_TAC[NSR_KERN_RHO_SMOOTH];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NSR_KERN_RHO_TEST = prove
 (`nsr_test (\x:real^3. lift(nsr_rho x))`,
  REWRITE_TAC[nsr_test; NSR_KERN_RHO_SMOOTH] THEN
  MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,&1)` THEN
  REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
  X_GEN_TAC `x:real^3` THEN REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP; DROP_VEC] THEN
  MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN DISCH_TAC THEN
  MATCH_MP_TAC NSR_KERN_RHO_ZERO THEN ASM_REAL_ARITH_TAC);;

let NSR_KERN_IBP_SMOOTH_TEST = prove
 (`!(w:real^3->real^1) (zeta:real^3->real^1) j.
     smooth_map_on (:real^3) w /\ nsr_test zeta /\ 1 <= j /\ j <= 3
     ==> (\x. lift(drop(w x) * drop(partial_derivative j zeta x)))
           integrable_on (:real^3) /\
         (\x. lift(drop(partial_derivative j w x) * drop(zeta x)))
           integrable_on (:real^3) /\
         integral (:real^3) (\x. lift(drop(partial_derivative j w x) * drop(zeta x))) =
         --(integral (:real^3) (\x. lift(drop(w x) * drop(partial_derivative j zeta x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_KERN_TEST_SMOOTH) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp")) o
              MATCH_MP NSR_KERN_TEST_SUPPORT) THEN
  SUBGOAL_THEN
   `!x:real^3. r <= norm x
      ==> drop((w:real^3->real^1) x) * drop(partial_derivative j (zeta:real^3->real^1) x) = &0 /\
          drop(partial_derivative j w x) * drop(zeta x) = &0 /\
          drop(w x) * drop(zeta x) = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "supp" (fun th -> MP_TAC(MATCH_MP th (ASSUME `r <= norm(x:real^3)`))) THEN
    SIMP_TAC[DROP_VEC; REAL_MUL_RZERO];
    ALL_TAC] THEN
  REMOVE_THEN "supp" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `smooth_map_on (:real^3) (\x. lift(drop((w:real^3->real^1) x))) /\
    smooth_map_on (:real^3) (\x. lift(drop(partial_derivative j (w:real^3->real^1) x)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LIFT_DROP; ETA_AX; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. (\x. drop((w:real^3->real^1) x) *
              drop(partial_derivative j (zeta:real^3->real^1) x))
           real_continuous (at x)) /\
    (!x. (\x. drop(partial_derivative j w x) * drop(zeta x)) real_continuous (at x)) /\
    (!x. (\x. drop(w x) * drop(zeta x)) real_continuous (at x))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC NSR_KERN_SMOOTH_RCONT1 THEN
    BETA_TAC THEN MATCH_MP_TAC NSR_KERN_SL_MUL THEN ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(drop((w:real^3->real^1) x) *
              drop(partial_derivative j (zeta:real^3->real^1) x)))
      integrable_on (:real^3) /\
    (\x. lift(drop(partial_derivative j w x) * drop(zeta x))) integrable_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSR_KERN_CS_INTEGRABLE THEN EXISTS_TAC `r:real` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\x:real^3. drop((w:real^3->real^1) x) * drop((zeta:real^3->real^1) x)`;
                 `\x:real^3. drop(partial_derivative j (w:real^3->real^1) x) *
                             drop((zeta:real^3->real^1) x) +
                             drop(w x) * drop(partial_derivative j zeta x)`;
                 `j:num`; `r:real`] NSR_KERN_IBP_UNIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:real^3` THEN
      MP_TAC(ISPECL [`\s. drop((w:real^3->real^1) (x + s % basis j))`;
                     `drop(partial_derivative j (w:real^3->real^1) x)`;
                     `\s. drop((zeta:real^3->real^1) (x + s % basis j))`;
                     `drop(partial_derivative j (zeta:real^3->real^1) x)`; `&0`]
        HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
      REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(ISPECL [`w:real^3->real^1`; `j:num`; `1`; `x:real^3`]
            NSR_KERN_SMOOTH_LINE) THEN
          ASM_REWRITE_TAC[GSYM drop];
          MP_TAC(ISPECL [`zeta:real^3->real^1`; `j:num`; `1`; `x:real^3`]
            NSR_KERN_SMOOTH_LINE) THEN
          ASM_REWRITE_TAC[GSYM drop]];
        ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN
      ASM_SIMP_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_ADD] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  VECTOR_ARITH_TAC);;

let NSR_KERN_CUT_BASIC = prove
 (`!R. &0 < R
       ==> smooth_map_on (:real^3) (\x. lift(nsr_cut R x)) /\
           (!x:real^3. &0 <= nsr_cut R x /\ nsr_cut R x <= &1) /\
           (!x:real^3. norm x <= R ==> nsr_cut R x = &1) /\
           (!x:real^3. &2 * R <= norm x ==> nsr_cut R x = &0)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `R:real` NSR_CUT_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th);
     CONJUNCT1(CONJUNCT2(CONJUNCT2 th)); CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))]));;

let NSR_KERN_CUT_TEST = prove
 (`!R. &0 < R
       ==> nsr_test (\x:real^3. lift(nsr_cut R x)) /\
           drop((\x:real^3. lift(nsr_cut R x)) (vec 0)) = &1 /\
           (!j x:real^3. norm x < R
                ==> partial_derivative j (\x. lift(nsr_cut R x)) x = vec 0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\x. lift(nsr_cut R x)) /\
                (!x:real^3. norm x <= R ==> nsr_cut R x = &1) /\
                (!x:real^3. &2 * R <= norm x ==> nsr_cut R x = &0)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_KERN_CUT_BASIC]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[nsr_test] THEN
    MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,&2 * R)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP; DROP_VEC] THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[LIFT_DROP] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NORM_0] THEN ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`j:num`; `\x:real^3. lift(nsr_cut R x)`; `\x:real^3. lift(&1)`;
                   `ball(vec 0:real^3,R)`; `x:real^3`] PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
    ASM_REWRITE_TAC[OPEN_BALL; IN_BALL_0; PARTIAL_DERIVATIVE_CONST] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

let NSR_KERN_RHO_INTEGRAL = prove
 (`drop(integral (:real^3) (\x. lift(nsr_rho x))) = &1`,
  MP_TAC(SPEC `&2` NSR_KERN_CUT_TEST) THEN REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
  ABBREV_TAC `zeta = \x:real^3. lift(nsr_cut (&2) x)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "flat"))) THEN
  SUBGOAL_THEN `drop((zeta:real^3->real^1)(vec 0)) = &1` ASSUME_TAC THENL
   [EXPAND_TAC "zeta" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^3. norm x <= &1 ==> drop(zeta x) = &1` ASSUME_TAC THENL
   [EXPAND_TAC "zeta" THEN REWRITE_TAC[LIFT_DROP] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `&2` NSR_CUT_FACTS) THEN REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= 3
        ==> integral (:real^3)
              (\x. lift(drop(partial_derivative j (partial_derivative j
                                (\y. lift(nsr_theta y))) x) * drop((zeta:real^3->real^1) x))) =
            --(integral (:real^3) (\x. nsr_D (&0) j x % partial_derivative j zeta x)) /\
            (\x. lift(drop(partial_derivative j (partial_derivative j
                     (\y. lift(nsr_theta y))) x) * drop((zeta:real^3->real^1) x)))
              integrable_on (:real^3)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`partial_derivative j (\y:real^3. lift(nsr_theta y))`;
                   `zeta:real^3->real^1`; `j:num`] NSR_KERN_IBP_SMOOTH_TEST) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV; NSR_KERN_THETA_SMOOTH] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; LIFT_CMUL; LIFT_DROP] THEN X_GEN_TAC `x:real^3` THEN
    ASM_CASES_TAC `&1 < norm(x:real^3)` THENL
     [ASM_SIMP_TAC[NSR_KERN_THETA_PD1; LIFT_DROP];
      USE_THEN "flat" (MP_TAC o SPECL [`j:num`; `x:real^3`]) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[DROP_VEC; REAL_MUL_RZERO; VECTOR_MUL_RZERO; LIFT_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(nsr_rho x)) =
    (\x:real^3. --((lift(drop(partial_derivative 1 (partial_derivative 1
                       (\y. lift(nsr_theta y))) x) * drop((zeta:real^3->real^1) x)) +
                    lift(drop(partial_derivative 2 (partial_derivative 2
                       (\y. lift(nsr_theta y))) x) * drop(zeta x))) +
                   lift(drop(partial_derivative 3 (partial_derivative 3
                       (\y. lift(nsr_theta y))) x) * drop(zeta x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_ADD; GSYM LIFT_NEG; LIFT_EQ] THEN
    X_GEN_TAC `x:real^3` THEN
    ASM_CASES_TAC `&1 <= norm(x:real^3)` THENL
     [ASM_SIMP_TAC[NSR_KERN_RHO_ZERO] THEN
      SUBGOAL_THEN `&1 < norm(x:real^3) \/ norm x = &1` STRIP_ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[NSR_KERN_THETA_PD2; ARITH; LIFT_DROP] THEN
        MP_TAC(ISPECL [`1`; `x:real^3`] NSR_NEWTON0_DERIVS) THEN
        REWRITE_TAC[ARITH; GSYM NORM_POS_LT] THEN ANTS_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[SUM_3] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
        CONV_TAC REAL_RING;
        ALL_TAC] THEN
      MP_TAC(ISPEC `x:real^3` NSR_KERN_RHO_ZERO) THEN ASM_SIMP_TAC[REAL_LE_REFL] THEN
      REWRITE_TAC[nsr_rho; nsr_lap; VSUM_3; DROP_ADD] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_ARITH `~(&1 <= x) ==> x <= &1`; REAL_MUL_RID] THEN
      REWRITE_TAC[nsr_rho; nsr_lap; VSUM_3; DROP_ADD] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(CONJ (SPEC `1` th) (CONJ (SPEC `2` th) (SPEC `3` th)))) THEN
  REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_NEG; INTEGRAL_ADD; INTEGRABLE_ADD; DROP_NEG; DROP_ADD] THEN
  MP_TAC(ISPEC `zeta:real^3->real^1` NSR_GREEN_AT_0) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUM_3] THEN REAL_ARITH_TAC);;

let NSR_THETA_FACTS = prove
 (`smooth_map_on (:real^3) (\x. lift(nsr_theta x)) /\
  (!x. &1 <= norm x ==> nsr_theta x = nsr_N (&0) x) /\
  nsr_test (\x. lift(nsr_rho x)) /\ (!x. &1 <= norm x ==> nsr_rho x = &0) /\
  drop(integral (:real^3) (\x. lift(nsr_rho x))) = &1`,
  REWRITE_TAC[NSR_KERN_THETA_SMOOTH; NSR_KERN_THETA_N0; NSR_KERN_RHO_TEST;
              NSR_KERN_RHO_ZERO; NSR_KERN_RHO_INTEGRAL]);;

let NSR_KERN_SMOOTH_SCALE = prove
 (`!(h:real^3->real^N) a b.
     smooth_map_on (:real^3) h ==> smooth_map_on (:real^3) (\x. b % h(a % x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^3)`; `b:real`; `(h:real^3->real^N) o (\x:real^3. a % x)`]
    SMOOTH_MAP_ON_CMUL_OPEN) THEN
  REWRITE_TAC[OPEN_UNIV; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^3)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  MP_TAC(ISPECL [`(:real^3)`; `a:real`; `\x:real^3. x`] SMOOTH_MAP_ON_CMUL_OPEN) THEN
  REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_ID]);;

let NSR_KERN_PD1_SCALE = prove
 (`!(h:real^3->real^N) a b k.
     smooth_map_on (:real^3) h
     ==> partial_derivative k (\y. b % h(a % y)) =
         (\y. (b * a) % partial_derivative k h (a % y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
  SUBGOAL_THEN `!z:real^3. (h:real^3->real^N) differentiable at z /\
                           (\y. h(a % y)) differentiable at z` ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^3)` THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real^3->real^N`; `a:real`; `&1`] NSR_KERN_SMOOTH_SCALE) THEN
    ASM_REWRITE_TAC[VECTOR_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `b:real`; `\y:real^3. (h:real^3->real^N)(a % y)`; `y:real^3`]
    PARTIAL_DERIVATIVE_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NSR_KERN_PD_SCALE; VECTOR_MUL_ASSOC]);;

let NSR_KERN_PD2_SCALE = prove
 (`!(h:real^3->real^N) a b j k x.
     smooth_map_on (:real^3) h
     ==> partial_derivative j (partial_derivative k (\y. b % h(a % y))) x =
         (b * a * a) % partial_derivative j (partial_derivative k h) (a % x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NSR_KERN_PD1_SCALE] THEN
  MP_TAC(ISPECL [`partial_derivative k (h:real^3->real^N)`; `a:real`; `b * a`; `j:num`]
    NSR_KERN_PD1_SCALE) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC]);;

let NSR_KERN_RHO_ABSINT = prove
 (`(\x:real^3. lift(nsr_rho x)) absolutely_integrable_on (:real^3)`,
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\x:real^3. lift(abs(nsr_rho x))` THEN
  REWRITE_TAC[NORM_LIFT; LIFT_DROP; REAL_LE_REFL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[NSR_KERN_RHO_SMOOTH];
    MATCH_MP_TAC NSR_KERN_CS_INTEGRABLE THEN EXISTS_TAC `&2` THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ABS THEN
      MATCH_MP_TAC NSR_KERN_SMOOTH_RCONT1 THEN REWRITE_TAC[NSR_KERN_RHO_SMOOTH];
      REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_ZERO] THEN
      MATCH_MP_TAC NSR_KERN_RHO_ZERO THEN ASM_REAL_ARITH_TAC]]);;

let NSR_THETA_SCALED = prove
 (`!ep. &0 < ep
       ==> smooth_map_on (:real^3) (\x. lift(nsr_theta_s ep x)) /\
           (!x. ep <= norm x ==> nsr_theta_s ep x = nsr_N (&0) x) /\
           (!x. nsr_rho_s ep x = --(drop(nsr_lap (\y. lift(nsr_theta_s ep y)) x))) /\
           nsr_test (\x. lift(nsr_rho_s ep x)) /\
           (!x. ep <= norm x ==> nsr_rho_s ep x = &0) /\
           drop(integral (:real^3) (\x. lift(nsr_rho_s ep x))) = &1`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < inv ep` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^3. ep <= norm x ==> &1 <= norm(inv ep % x)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> abs e = e`] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\x. lift(nsr_rho_s ep x))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\y:real^3. lift(nsr_rho y)`; `inv ep`; `inv(ep pow 3)`]
      NSR_KERN_SMOOTH_SCALE) THEN
    REWRITE_TAC[NSR_KERN_RHO_SMOOTH] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; nsr_rho_s; LIFT_CMUL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\y:real^3. lift(nsr_theta y)`; `inv ep`; `inv ep`]
      NSR_KERN_SMOOTH_SCALE) THEN
    REWRITE_TAC[NSR_KERN_THETA_SMOOTH] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; nsr_theta_s; LIFT_CMUL];
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN REWRITE_TAC[nsr_theta_s] THEN
    ASM_SIMP_TAC[NSR_KERN_THETA_N0] THEN REWRITE_TAC[nsr_N] THEN
    ASM_SIMP_TAC[NSR_KERN_SCALE_S0; NSR_KERN_SQRT_SCALE] THEN
    SUBGOAL_THEN `&0 < sqrt(norm(x:real^3) pow 2 + &0 pow 2)` MP_TAC THENL
     [MATCH_MP_TAC NSR_KERN_SQRT_S_POS THEN REWRITE_TAC[GSYM NORM_POS_LT] THEN
      ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < ep` THEN CONV_TAC REAL_FIELD;
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[nsr_rho_s; nsr_rho; nsr_lap] THEN
    SUBGOAL_THEN `(\y:real^3. lift(nsr_theta_s ep y)) =
                  (\y. inv ep % lift(nsr_theta(inv ep % y)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; nsr_theta_s; LIFT_CMUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. partial_derivative j (partial_derivative j
            (\y:real^3. inv ep % lift(nsr_theta(inv ep % y)))) x =
          (inv ep * inv ep * inv ep) %
          partial_derivative j (partial_derivative j (\y. lift(nsr_theta y))) (inv ep % x)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`\y:real^3. lift(nsr_theta y)`; `inv ep`; `inv ep`;
                     `j:num`; `j:num`; `x:real^3`] NSR_KERN_PD2_SCALE) THEN
      REWRITE_TAC[NSR_KERN_THETA_SMOOTH];
      ALL_TAC] THEN
    REWRITE_TAC[VSUM_LMUL; DROP_CMUL; GSYM REAL_POW_INV] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[nsr_test] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,ep)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP; DROP_VEC] THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN DISCH_TAC THEN
    REWRITE_TAC[nsr_rho_s] THEN
    SUBGOAL_THEN `nsr_rho(inv ep % x:real^3) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC NSR_KERN_RHO_ZERO THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_RZERO]];
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN REWRITE_TAC[nsr_rho_s] THEN
    ASM_SIMP_TAC[NSR_KERN_RHO_ZERO; REAL_MUL_RZERO];
    MP_TAC(ISPECL [`\y:real^3. lift(nsr_rho y)`; `ep:real`; `inv(ep pow 3)`]
      NSR_KERN_SCALE_ABSINT) THEN
    ASM_REWRITE_TAC[NSR_KERN_RHO_ABSINT; NSR_KERN_RHO_INTEGRAL] THEN
    REWRITE_TAC[nsr_rho_s; LIFT_CMUL] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `&0 < ep` THEN CONV_TAC REAL_FIELD]);;

