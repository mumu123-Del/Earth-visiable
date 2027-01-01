(* ========================================================================= *)
(* Unit ns_t46_p410d: the real-variable toolbox of Prop B.2 (Appendix B of   *)
(* the paper). Results:                                                      *)
(*   (A) NS_T46P410D_F0_SUMS, NS_T46P410D_F0_SMOOTH, NS_T46P410D_F0_POS:     *)
(*       the comparison function f0 of (B.11), proved in                     *)
(*       ns_t46_p410d_a.ml, which this unit loads;                           *)
(*   (B) NS_T46P410D_FAM_SCALE, NS_T46P410D_RR_SCALE: radial rescaling X ->  *)
(*       Lam X of the ns_p55_l51 families (fragment f1);                     *)
(*   (C) NS_T46P410D_PHIS_SMOOTH, NS_T46P410D_PHIS_DERIV: the axis           *)
(*       amplitude phi_s of (B.3) (fragment f2).                             *)
(* ========================================================================= *)

needs "src/ns_t46_p410_base.ml";;
needs "src/ns_p55_l51.ml";;
needs "src/ns_t46_p410d_a.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f1, group (B): the rescaled family X -> Fm(Lam X) on [0,B/Lam] *)
(* is again a smooth family (p51_fam), its radial derivative is Lam times  *)
(* the rescaled derivative, and realness on the real segment (p51_rr) is    *)
(* preserved.                                                               *)
(* ========================================================================= *)

let NS_T46P410D_IN_SCALED = prove
 (`!B Lam X. &0 < Lam /\ X IN interval[vec 0,lift(B / Lam)]
             ==> Lam % X IN interval[vec 0,lift B]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_P55L51_IN_IB; DROP_CMUL] THEN STRIP_TAC THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `drop(X:real^1) <= B / Lam` THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  REAL_ARITH_TAC);;

let NS_T46P410D_IMAGE_SCALED = prove
 (`!B Lam. &0 < Lam
           ==> IMAGE (\x:real^1. Lam % x) (interval[vec 0,lift(B / Lam)]) SUBSET
               interval[vec 0,lift B]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[NS_T46P410D_IN_SCALED]);;

let NS_T46P410D_FCONT_SCALE = prove
 (`!B O Lam (Fm:real^1->complex->complex).
     &0 < Lam /\ p51_fcont B O Fm ==> p51_fcont (B / Lam) O (\X z. Fm (Lam % X) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p51_fcont] THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\p:real^(1,2)finite_sum. (Fm:real^1->complex->complex) (Lam % fstcart p) (sndcart p)) =
      (\p. Fm (fstcart p) (sndcart p)) o
      (\p:real^(1,2)finite_sum. pastecart (Lam % fstcart p) (sndcart p))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
        SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART];
        SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART]];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[vec 0,lift B] PCROSS (O:complex->bool)` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS; FSTCART_PASTECART;
                      SNDCART_PASTECART; PASTECART_IN_PCROSS] THEN
      ASM_MESON_TAC[NS_T46P410D_IN_SCALED]];
    X_GEN_TAC `X:real^1` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[NS_T46P410D_IN_SCALED]]);;

let NS_T46P410D_DERIV_SCALE = prove
 (`!B Lam (Fm:real^1->complex->complex) X z d.
     &0 < Lam /\ X IN interval[vec 0,lift(B / Lam)] /\
     ((\x. Fm x z) has_vector_derivative d) (at (Lam % X) within interval[vec 0,lift B])
     ==> ((\x. Fm (Lam % x) z) has_vector_derivative (Cx Lam * d))
         (at X within interval[vec 0,lift(B / Lam)])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (Fm:real^1->complex->complex) (Lam % x) z) =
                (\x. Fm x z) o (\x:real^1. Lam % x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `Cx Lam * d = drop(lift Lam) % d` SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_DROP; COMPLEX_CMUL]; ALL_TAC] THEN
  MATCH_MP_TAC VECTOR_DIFF_CHAIN_WITHIN THEN CONJ_TAC THENL
   [REWRITE_TAC[has_vector_derivative] THEN
    SUBGOAL_THEN `(\t:real^1. drop t % lift Lam) = (\t. Lam % t)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_SCALING]];
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_WITHIN_SUBSET THEN
    EXISTS_TAC `interval[vec 0,lift B]` THEN
    ASM_SIMP_TAC[NS_T46P410D_IMAGE_SCALED]]);;

let NS_T46P410D_FD_SCALE = prove
 (`!B Lam (Fm:real^1->complex->complex) X z.
     &0 < B /\ &0 < Lam /\ X IN interval[vec 0,lift(B / Lam)] /\
     ((\x. Fm x z) has_vector_derivative p51_fD B Fm (Lam % X) z)
       (at (Lam % X) within interval[vec 0,lift B])
     ==> p51_fD (B / Lam) (\X z. Fm (Lam % X) z) X z = Cx Lam * p51_fD B Fm (Lam % X) z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FD_UNIQUE THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN BETA_TAC THEN
  MATCH_MP_TAC NS_T46P410D_DERIV_SCALE THEN ASM_REWRITE_TAC[]);;

let NS_T46P410D_FC_SCALE = prove
 (`!j B O Lam (Fm:real^1->complex->complex).
     &0 < B /\ &0 < Lam /\ p51_fC j B O Fm
     ==> p51_fC j (B / Lam) O (\X z. Fm (Lam % X) z)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[p51_fC] THEN MESON_TAC[NS_T46P410D_FCONT_SCALE]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `p51_fC (SUC j) B O (Fm:real^1->complex->complex)` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[p51_fC]) THEN
  MATCH_MP_TAC NS_P55L51_FC_SUC_INTRO THEN
  EXISTS_TAC `\X z. Cx Lam * p51_fD B (Fm:real^1->complex->complex) (Lam % X) z` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV];
    MATCH_MP_TAC NS_T46P410D_FCONT_SCALE THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC NS_T46P410D_DERIV_SCALE THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[NS_T46P410D_IN_SCALED];
    SUBGOAL_THEN `p51_fC j B O (\X:real^1 z:complex. Cx Lam)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`j:num`; `B:real`; `O:complex->bool`; `\z:complex. Cx Lam`]
                    NS_P55L51_FC_CONST) THEN
      ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`j:num`; `B:real`; `O:complex->bool`; `\X:real^1 z:complex. Cx Lam`;
                   `p51_fD B (Fm:real^1->complex->complex)`] NS_P55L51_FC_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`B:real`; `O:complex->bool`; `Lam:real`;
      `\X:real^1 z:complex. Cx Lam * p51_fD B (Fm:real^1->complex->complex) X z`]) THEN
    ASM_REWRITE_TAC[]]);;

let NS_T46P410D_FAM_SCALE = prove
 (`!B O Lam (Fm:real^1->complex->complex). &0 < B /\ &0 < Lam /\ open O /\ p51_fam B O Fm ==> p51_fam (B / Lam) O (\X z. Fm (Lam % X) z) /\ (!X z. X IN interval[vec 0,lift(B / Lam)] /\ z IN O ==> p51_fD (B / Lam) (\X z. Fm (Lam % X) z) X z = Cx Lam * p51_fD B Fm (Lam % X) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `p51_fam B O (Fm:real^1->complex->complex)` THEN
    REWRITE_TAC[p51_fam] THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN
    MATCH_MP_TAC NS_T46P410D_FC_SCALE THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410D_FD_SCALE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `Fm:real^1->complex->complex`]
                  NS_P55L51_FAM_FD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_MESON_TAC[NS_T46P410D_IN_SCALED]]);;

let NS_T46P410D_RR_SCALE = prove
 (`!B Lam (Fm:real^1->complex->complex). &0 < Lam /\ p51_rr B Fm ==> p51_rr (B / Lam) (\X z. Fm (Lam % X) z)`,
  REWRITE_TAC[p51_rr] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[NS_T46P410D_IN_SCALED]);;

(* ========================================================================= *)
(* Fragment f2, group (C): the axis amplitude phi_s of (B.3),              *)
(* phi_s(eta) = exp(Lam G(eta)) with G(eta) = eta int_0^1 zeta(s eta) ds,  *)
(* the oriented primitive int_0^eta zeta.  zeta is a rational function     *)
(* with denominator H_s^2 + sg^2 > 0, hence smooth on R; G' = zeta by the  *)
(* fundamental theorem of calculus along the ray s -> s eta; so G and      *)
(* phi_s are smooth and phi_s' = Lam zeta phi_s.                            *)
(* ========================================================================= *)

(* Verbatim from ns_t46_p410b_core.ml (NS_T46P410B_SMOOTH_REAL_CONT),        *)
(* renamed.                                                                  *)
let NS_T46P410D_SMOOTH_REAL_CONT = prove
 (`!(g:real->real) s. smooth_map_on (:real^1) (lift o g o drop) ==> g real_continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; SUBSET_UNIV]);;

(* A local primitive: u -> int_{-R}^u g has derivative g y for abs y < R.   *)
let NS_T46P410D_LOCAL_PRIM = prove
 (`!(g:real->real) R y.
     g real_continuous_on (:real) /\ abs y < R
     ==> ((\u. real_integral (real_interval[--R,u]) g) has_real_derivative g y) (atreal y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `--R:real`; `R:real`] REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:real`) THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `real_interval(--R,R)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_DERIVATIVE_WITHIN_SUBSET)) THEN
  REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\u. real_integral (real_interval[--R,u]) (g:real->real)`; `(g:real->real) y`;
                 `y:real`; `real_interval(--R,R)`] HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
  REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

(* The ray identity y int_0^1 g(s y) ds = int_{-R}^y g - int_{-R}^0 g.     *)
let NS_T46P410D_RAY_PRIM_EQ = prove
 (`!(g:real->real) R y.
     g real_continuous_on (:real) /\ abs y < R
     ==> y * real_integral (real_interval[&0,&1]) (\s. g(s * y)) =
         real_integral (real_interval[--R,y]) g - real_integral (real_interval[--R,&0]) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\s. real_integral (real_interval[--R,s * y]) (g:real->real)`;
                 `\s. (g:real->real)(s * y) * y`; `&0`; `&1`]
                REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[REAL_POS] THEN ANTS_TAC THENL
   [X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN `(\s. real_integral (real_interval[--R,s * y]) (g:real->real)) =
                  (\u. real_integral (real_interval[--R,u]) g) o (\s. s * y)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\s:real. s`; `&1`; `y:real`; `s:real`] HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_LID];
      BETA_TAC THEN MATCH_MP_TAC NS_T46P410D_LOCAL_PRIM THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `abs y` THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID] THEN DISCH_TAC THEN
  ASM_CASES_TAC `y = &0` THENL [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_REFL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `inv y` o MATCH_MP HAS_REAL_INTEGRAL_RMUL) THEN
  ASM_SIMP_TAC[REAL_FIELD `~(y = &0) ==> (a * y) * inv y = a`] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD);;

(* Generic: G(y) = y int_0^1 g(s y) ds is a primitive of g on R.           *)
let NS_T46P410D_RAY_PRIM_DERIV = prove
 (`!(g:real->real) t.
     g real_continuous_on (:real)
     ==> ((\y. y * real_integral (real_interval[&0,&1]) (\s. g(s * y))) has_real_derivative g t)
         (atreal t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC
   [`\u. real_integral (real_interval[--(abs t + &1),u]) (g:real->real) -
         real_integral (real_interval[--(abs t + &1),&0]) g`; `&1`] THEN
  REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_T46P410D_RAY_PRIM_EQ THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`\u. real_integral (real_interval[--(abs t + &1),u]) (g:real->real)`;
                   `(g:real->real) t`;
                   `\u:real. real_integral (real_interval[--(abs t + &1),&0]) (g:real->real)`;
                   `&0`; `atreal t`] HAS_REAL_DERIVATIVE_SUB) THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_SUB_RZERO] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC NS_T46P410D_LOCAL_PRIM THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      SIMP_TAC[]]]);;

(* zeta is smooth on R (positive denominator).                              *)
let NS_T46P410D_ZETA_SMOOTH = prove
 (`!h j0 sg. &0 < sg ==> smooth_map_on (:real^1) (lift o p410_zeta h j0 sg o drop)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[o_DEF; p410_zeta; ns_Lh; p410_Hs; ns_dd; p410_Us; drop] THEN
  ASSUME_TAC(INST_TYPE [`:1`,`:N`] OPEN_UNIV) THEN
  MATCH_MP_TAC NS_T46P410_SL_DIV THEN ASM_REWRITE_TAC[IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [NS_T46P410_SMOOTH_LIFT_TAC;
    NS_T46P410_SMOOTH_LIFT_TAC;
    X_GEN_TAC `x:real^1` THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 < b ==> ~(a + b = &0)`) THEN
    ASM_SIMP_TAC[REAL_LE_POW_2; REAL_POW_LT]]);;

let NS_T46P410D_PHIS_PRIM = prove
 (`!h j0 sg t.
     &0 < sg
     ==> ((\eta. eta * real_integral (real_interval[&0,&1]) (\s. p410_zeta h j0 sg (s * eta)))
          has_real_derivative p410_zeta h j0 sg t) (atreal t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410D_RAY_PRIM_DERIV THEN
  MATCH_MP_TAC NS_T46P410D_SMOOTH_REAL_CONT THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[NS_T46P410D_ZETA_SMOOTH]);;

let NS_T46P410D_PHIS_DERIV = prove
 (`!h j0 sg Lam t. &0 < sg ==> (p410_phis h j0 sg Lam has_real_derivative (Lam * p410_zeta h j0 sg t * p410_phis h j0 sg Lam t)) (atreal t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `p410_phis h j0 sg Lam =
    exp o (\eta. Lam * eta * real_integral (real_interval[&0,&1]) (\s. p410_zeta h j0 sg (s * eta)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; p410_phis]; ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `Lam * p410_zeta h j0 sg t *
    exp(Lam * t * real_integral (real_interval[&0,&1]) (\s. p410_zeta h j0 sg (s * t))) =
    exp(Lam * t * real_integral (real_interval[&0,&1]) (\s. p410_zeta h j0 sg (s * t))) *
    (Lam * p410_zeta h j0 sg t)`
  SUBST1_TAC THENL [REWRITE_TAC[REAL_MUL_AC]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    ASM_SIMP_TAC[NS_T46P410D_PHIS_PRIM];
    BETA_TAC THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_EXP]]);;

let NS_T46P410D_PHIS_SMOOTH = prove
 (`!h j0 sg Lam. &0 < sg ==> smooth_map_on (:real^1) (lift o p410_phis h j0 sg Lam o drop)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on (:real^1)
      (lift o (\eta. eta * real_integral (real_interval[&0,&1])
                             (\s. p410_zeta h j0 sg (s * eta))) o drop)`
  MP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_REAL_DERIVATIVE_1D THEN
    EXISTS_TAC `p410_zeta h j0 sg` THEN
    ASM_SIMP_TAC[OPEN_UNIV; NS_T46P410D_ZETA_SMOOTH; NS_T46P410D_PHIS_PRIM];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF; p410_phis] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46P410_SL_EXP THEN REWRITE_TAC[OPEN_UNIV] THEN
  MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST]);;

