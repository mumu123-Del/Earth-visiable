(* ========================================================================= *)
(* File ns_t46_p410b.ml: Propositions B.3-B.6 (Group B of Proposition 4.10), *)
(* NS_T46P410_B3B6.  Builds on ns_t46_p410b_core.ml (fragments f0-f19: the   *)
(* construction and the first collar), ns_t46_p410b_core2.ml (fragment f20:  *)
(* the interface p410b_nh, p410b_ce and the barrier) and the six pieces CE,  *)
(* LATE, P3, FACTOR, NATPKG and COLLAR_CONN (ns_t46_p410ce.ml,               *)
(* ns_t46_p410late.ml, ns_t46_p410p3.ml, ns_t46_p410fac.ml,                  *)
(* ns_t46_p410natpkg.ml, ns_t46_p410colconn.ml).                             *)
(* ========================================================================= *)

needs "src/ns_t46_p410b_core2.ml";;
needs "src/ns_t46_p410ce.ml";;
needs "src/ns_t46_p410late.ml";;
needs "src/ns_t46_p410p3.ml";;
needs "src/ns_t46_p410fac.ml";;
needs "src/ns_t46_p410natpkg.ml";;
needs "src/ns_t46_p410colconn.ml";;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f21: natural estimates (uniform in Lam, C and the profile).     *)
(* ========================================================================= *)

let NS_T46P410B_PHIS_BOUNDS = prove
 (`!h j0 sg Lam eta.
     &0 < sg /\ &0 <= h /\ h < &1 / &2 /\ &0 < Lam /\ abs eta <= &1
     ==> exp(--(Lam / sg)) <= p410_phis h j0 sg Lam eta /\
         p410_phis h j0 sg Lam eta <= exp(Lam / sg)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p410_phis; REAL_EXP_MONO_LE] THEN
  ABBREV_TAC `I0 = real_integral (real_interval[&0,&1]) (\s. p410_zeta h j0 sg (s * eta))` THEN
  SUBGOAL_THEN `abs I0 <= &1 / sg` ASSUME_TAC THENL
   [EXPAND_TAC "I0" THEN
    MP_TAC(ISPECL [`\s. p410_zeta h j0 sg (s * eta)`; `&0`; `&1`;
                   `real_integral (real_interval[&0,&1]) (\s. p410_zeta h j0 sg (s * eta))`;
                   `&1 / sg`] HAS_REAL_INTEGRAL_BOUND) THEN
    REWRITE_TAC[REAL_MUL_RID; REAL_SUB_RZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      SUBGOAL_THEN `(\s. p410_zeta h j0 sg (s * eta)) = p410_zeta h j0 sg o (\s. s * eta)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
        MATCH_MP_TAC NS_T46P410B_SMOOTH_REAL_CONT THEN
        MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`] NS_T46P410B_ZETA_SMOOTH) THEN
        ASM_SIMP_TAC[]];
      X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `s * eta:real`] NS_T46P410B_CHI_ZETA) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
        MATCH_MP_TAC(REAL_ARITH `abs s * abs eta <= &1 * &1 ==> abs s * abs eta <= &1`) THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
        SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(Lam * eta * I0) <= Lam / sg` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs eta * abs I0 <= &1 * (&1 / sg)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `abs Lam = Lam` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `Lam * (abs eta * abs I0) <= Lam * (&1 * (&1 / sg))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_T46P410B_NAT_PTW = prove
 (`!h (Pi0:real->real) j0 sg O.
     &0 < h /\ h < &1 / &100 /\ &0 < sg /\ open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
     smooth_map_on O (lift o Pi0 o drop)
     ==> ?M Z. &1 <= M /\ &1 <= Z /\
           (!eta. abs eta <= &1
                  ==> abs(p410_Zs h j0 Pi0 eta) <= Z /\ abs(p410b_zl h j0 Pi0 eta) <= Z /\
                      abs(Pi0 eta) <= Z /\ abs(real_derivative Pi0 eta) <= Z /\
                      abs(ns_peta (\w:real^2. lift(p410_Zs h j0 Pi0 (w$2))) (&0) eta) <= Z) /\
           !Lam C (Cf:num list->real) (Phi:real^2->real^1) (u:real^2->real^1) X eta.
             &0 < Lam /\ &0 < C /\
             (abs(Cf []) + abs(Cf [1]) + abs(Cf [2]) + abs(Cf [2;1])) / Lam <= &1 / &5000 /\
             p410_natprof h Pi0 j0 sg Lam C Cf Phi u /\
             &0 <= X /\ Lam * X <= &41 / &10 /\ abs eta <= &1
             ==> &1 / &5 <= ns_pv Phi (Lam * X) eta /\
                 &0 < ns_pv (p410_natF h j0 sg Lam C Phi) X eta /\
                 ns_pv (p410_natF h j0 sg Lam C Phi) X eta <= &21 / &20 * exp(Lam / sg) / C /\
                 exp(--(Lam / sg)) / (&5 * C) <= ns_pv (p410_natF h j0 sg Lam C Phi) X eta /\
                 abs(ns_peta (p410_natF h j0 sg Lam C Phi) X eta /
                     ns_pv (p410_natF h j0 sg Lam C Phi) X eta - Lam * p410_zeta h j0 sg eta)
                 <= &5 * (M + &1) /\
                 ns_profa (p410_natF h j0 sg Lam C Phi) X eta <= &11 * p410_chi h j0 sg eta + &1 / &100 /\
                 ns_profa (p410_natF h j0 sg Lam C Phi) X eta <= &12 /\
                 abs(ns_pv (p410_natU j0 Lam u) X eta - p410_Us j0 eta) <= &9 * (M + &1) * Z / Lam /\
                 abs(ns_peta (p410_natU j0 Lam u) X eta - &4) <= &9 * (M + &1) * Z / Lam /\
                 abs(X * ns_pX (p410_natU j0 Lam u) X eta) <= &9 * (M + &1) * Z / Lam /\
                 abs(X * drop(iterated_partial [2;1] (p410_natU j0 Lam u) (vector[X; eta])))
                 <= &9 * (M + &1) * Z / Lam /\
                 abs(X * drop(iterated_partial [2;1] (p410_natF h j0 sg Lam C Phi) (vector[X; eta])))
                 <= &5 * exp(Lam / sg) * (Lam / sg + M + &1) / C /\
                 abs(ns_pX (p410_natU j0 Lam u) X eta + p410b_zl h j0 Pi0 eta) <= Cf [1] / Lam /\
                 abs(ns_pX (p410_natU j0 Lam u) X eta) <= &2 * Z /\
                 (Lam * X = &4 /\ &99 / &100 <= p410_chi h j0 sg eta
                  ==> &23 / &10 <= ns_profa (p410_natF h j0 sg Lam C Phi) X eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `O:real^1->bool`] NS_T46P410B_B13) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Pi0:real->real`; `O:real^1->bool`] NS_T46P410B_DATA_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Z:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`M0 + &1`; `Z:real`] THEN
  REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Lam:real`; `C:real`; `Cf:num list->real`; `Phi:real^2->real^1`;
                       `u:real^2->real^1`; `X:real`; `eta:real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[p410_natprof] o check (fun th ->
    can (find_term ((=) `p410_natprof`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `vector[Lam * X; eta]:real^2 IN V` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[NS_T46P410_IN_CSTRIP] THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Lam:real`; `C:real`; `Cf:num list->real`; `Phi:real^2->real^1`;
                                `u:real^2->real^1`] o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `p410_natprof`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`Lam * X`; `eta:real`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `Lam:real`; `Cf:num list->real`;
                `Phi:real^2->real^1`; `u:real^2->real^1`; `M0 + &1`; `Z:real`; `Lam * X`; `eta:real`]
               NS_T46P410B_NAT_PT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `Phi:real^2->real^1`;
                `u:real^2->real^1`; `V:real^2->bool`; `X:real`; `eta:real`] NS_T46P410B_NAT_PD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `Phi:real^2->real^1`;
                `u:real^2->real^1`; `V:real^2->bool`; `X:real`; `eta:real`] NS_T46P410B_NAT_PD21) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `eta:real`] NS_T46P410B_PHIS_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `eta:real`] NS_T46P410B_CHI_ZETA) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `drop(iterated_partial [2;1] (p410_natU j0 Lam u) (vector[X;eta])) =
    ns_peta (partial_derivative 1 (p410_natU j0 Lam u)) X eta /\
    drop(iterated_partial [2;1] (p410_natF h j0 sg Lam C Phi) (vector[X;eta])) =
    ns_peta (partial_derivative 1 (p410_natF h j0 sg Lam C Phi)) X eta`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ns_peta; iterated_partial]; ALL_TAC] THEN
  REWRITE_TAC[ns_profa] THEN
  ABBREV_TAC `Fv = ns_pv (p410_natF h j0 sg Lam C Phi) X eta` THEN
  ABBREV_TAC `FX = ns_pX (p410_natF h j0 sg Lam C Phi) X eta` THEN
  ABBREV_TAC `Fe = ns_peta (p410_natF h j0 sg Lam C Phi) X eta` THEN
  ABBREV_TAC `F21 = ns_peta (partial_derivative 1 (p410_natF h j0 sg Lam C Phi)) X eta` THEN
  ABBREV_TAC `Uv = ns_pv (p410_natU j0 Lam u) X eta` THEN
  ABBREV_TAC `UX = ns_pX (p410_natU j0 Lam u) X eta` THEN
  ABBREV_TAC `Ue = ns_peta (p410_natU j0 Lam u) X eta` THEN
  ABBREV_TAC `U21 = ns_peta (partial_derivative 1 (p410_natU j0 Lam u)) X eta` THEN
  ABBREV_TAC `ph = p410_phis h j0 sg Lam eta` THEN
  ABBREV_TAC `P = ns_pv Phi (Lam * X) eta` THEN
  ABBREV_TAC `PY = ns_pX Phi (Lam * X) eta` THEN
  ABBREV_TAC `Pe = ns_peta Phi (Lam * X) eta` THEN
  ABBREV_TAC `P21 = drop(iterated_partial [2;1] (Phi:real^2->real^1) (vector[Lam * X; eta]))` THEN
  ABBREV_TAC `uv = ns_pv u (Lam * X) eta` THEN
  ABBREV_TAC `uY = ns_pX u (Lam * X) eta` THEN
  ABBREV_TAC `ue = ns_peta u (Lam * X) eta` THEN
  ABBREV_TAC `u21 = drop(iterated_partial [2;1] (u:real^2->real^1) (vector[Lam * X; eta]))` THEN
  ABBREV_TAC `ze = p410_zeta h j0 sg eta` THEN
  ABBREV_TAC `Y = Lam * X` THEN
  SUBGOAL_THEN `&0 < exp(Lam / sg) /\ &0 < exp(--(Lam / sg))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ph /\ &0 < P` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `exp(--(Lam / sg)) <= ph` THEN UNDISCH_TAC `&1 / &5 <= P` THEN
    UNDISCH_TAC `&0 < exp(--(Lam / sg))` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Y` ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `abs Y <= &41 / &10` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 <= Y` THEN UNDISCH_TAC `Y <= &41 / &10` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `X = Y / Lam` ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `abs(Y * uY) <= &41 / &10 * (&2 * Z) /\ abs(Y * u21) <= &41 / &10 * ((M0 + &1) + &1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&41 / &10 * (&2 * Z) <= &9 * ((M0 + &1) + &1) * Z /\
                &41 / &10 * ((M0 + &1) + &1) <= &9 * ((M0 + &1) + &1) * Z /\
                &5 * Z <= &9 * ((M0 + &1) + &1) * Z /\
                (M0 + &1) + &1 <= &9 * ((M0 + &1) + &1) * Z` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 * Z <= ((M0 + &1) + &1) * Z /\ ((M0 + &1) + &1) * &1 <= ((M0 + &1) + &1) * Z`
    MP_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
      UNDISCH_TAC `&0 < M0` THEN UNDISCH_TAC `&1 <= Z` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < M0` THEN UNDISCH_TAC `&1 <= Z` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a <= &9 * ((M0 + &1) + &1) * Z ==> a / Lam <= &9 * ((M0 + &1) + &1) * Z / Lam`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x <= (&9 * ((M0 + &1) + &1) * Z) / Lam ==> x <= &9 * ((M0 + &1) + &1) * Z / Lam`) THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs Lam = Lam /\ abs C = C` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < Lam` THEN UNDISCH_TAC `&0 < C` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `--(&2 * X * FX / Fv) = --(&2 * Y * PY / P)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < ph` THEN UNDISCH_TAC `&0 < P` THEN UNDISCH_TAC `&0 < C` THEN
    UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv C` ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_LT_MUL];
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `(ph * P) * inv C <= (exp(Lam / sg) * &21 / &20) * inv C
                             ==> ph * P / C <= &21 / &20 * exp(Lam / sg) / C`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `exp(--(Lam / sg)) / (&5 * C) = (exp(--(Lam / sg)) * &1 / &5) * inv C` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `(exp(--(Lam / sg)) * &1 / &5) * inv C <= (ph * P) * inv C
                             ==> (exp(--(Lam / sg)) * &1 / &5) * inv C <= ph * P / C`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `Fe / Fv - Lam * ze = Pe / P` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < ph` THEN UNDISCH_TAC `&0 < P` THEN UNDISCH_TAC `&0 < C` THEN
      CONV_TAC REAL_FIELD;
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `Uv - p410_Us j0 eta = uv / Lam` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ABS_DIV] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&5 * Z` THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `Ue - &4 = ue / Lam` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ABS_DIV] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(M0 + &1) + &1` THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `X * UX = (Y * uY) / Lam` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ABS_DIV] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&41 / &10 * (&2 * Z)` THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `X * U21 = (Y * u21) / Lam` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ABS_DIV] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&41 / &10 * ((M0 + &1) + &1)` THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `X * F21 = (ph * Y * (Lam * ze * PY + P21)) * inv C` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < Lam` THEN UNDISCH_TAC `&0 < C` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs ph = ph /\ abs Y = Y /\ abs(inv C) = inv C` (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `&0 < inv C` THEN UNDISCH_TAC `&0 < ph` THEN UNDISCH_TAC `&0 <= Y` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x * inv C <= (&5 * exp(Lam / sg) * (Lam / sg + (M0 + &1) + &1)) * inv C
                             ==> x * inv C <= &5 * exp(Lam / sg) * (Lam / sg + (M0 + &1) + &1) / C`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `abs(Lam * ze * PY + P21) <= Lam / sg + (M0 + &1) + &1` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `abs a <= A /\ abs b <= B ==> abs(a + b) <= A + B`) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_ABS_MUL] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `abs ze * abs PY <= &1 / sg * &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
        UNDISCH_TAC `abs PY <= &1 / &2` THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `Lam * (abs ze * abs PY) <= Lam * (&1 / sg * &1)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < Lam` THEN REAL_ARITH_TAC;
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `ph * Y * abs(Lam * ze * PY + P21) <=
                  exp(Lam / sg) * &41 / &10 * (Lam / sg + (M0 + &1) + &1)` MP_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_PROD3_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
      UNDISCH_TAC `&0 < ph` THEN UNDISCH_TAC `&0 <= Y` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= exp(Lam / sg) * (Lam / sg + (M0 + &1) + &1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 < exp(Lam / sg)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 < b ==> &0 <= a + b`) THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN UNDISCH_TAC `&0 < Lam` THEN UNDISCH_TAC `&0 < sg` THEN
        REAL_ARITH_TAC;
        UNDISCH_TAC `&0 < M0` THEN REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN REWRITE_TAC[ASSUME `--(&2 * X * FX / Fv) = --(&2 * Y * PY / P)`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;


let NS_T46P410B_SQ_LB = prove
 (`!h j0 sg Lam (Fp:real^2->real^1) (U:real^2->real^1) X eta dU Q.
     &0 < h /\ h < &1 / &100 /\ &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\ &0 < Lam /\ abs eta <= &1 /\
     &0 <= dU /\ dU <= &1 / &100 /\ &0 <= Q /\
     abs(ns_pv U X eta - p410_Us j0 eta) <= dU /\
     abs(ns_avg U X eta - p410_Us j0 eta) <= dU /\
     abs(ns_avg_eta U X eta - &4) <= dU /\
     abs(ns_peta Fp X eta / ns_pv Fp X eta - Lam * p410_zeta h j0 sg eta) <= Q /\
     ns_profa Fp X eta <= &11 * p410_chi h j0 sg eta + &1 / &100 /\
     &341 <= Lam * ns_Lh h eta /\
     Lam * ns_Lh h eta * dU pow 2 / (&1 / &10 * sg pow 2) +
     Q pow 2 * (&5 pow 2 + sg pow 2) / (&1 / &10 * Lam * ns_Lh h eta) + dU * Q <= &1 / &20
     ==> &13 / &5 + &9 / &10 * Lam * ns_Lh h eta * p410_chi h j0 sg eta <= ns_profSq h Fp U X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = ns_peta Fp X eta / ns_pv Fp X eta` THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `eta:real`; `ns_pv U X eta`;
                `ns_avg U X eta`; `ns_avg_eta U X eta`; `ns_profl Fp X eta`; `r:real`;
                `r - Lam * p410_zeta h j0 sg eta`; `dU:real`; `Q:real`] NS_T46P410B_SQ_ALG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_profSq h Fp U X eta =
                --((&1 - &2 * (&1 / &2 - h) * eta * ns_avg U X eta - ns_dd eta * ns_avg_eta U X eta) *
                   ns_profl Fp X eta) -
                h * (&1 - &2 * eta * ns_pv U X eta) -
                ((&1 / &2 - h) * eta + ns_dd eta * ns_pv U X eta) * r` SUBST1_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[ns_profSq; ns_profW; ns_profHc] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `W = &1 - &2 * (&1 / &2 - h) * eta * ns_avg U X eta - ns_dd eta * ns_avg_eta U X eta` THEN
  ABBREV_TAC `lv = ns_profl Fp X eta` THEN
  ABBREV_TAC `E = Lam * ns_Lh h eta * dU pow 2 / (&1 / &10 * sg pow 2) +
                  Q pow 2 * (&5 pow 2 + sg pow 2) / (&1 / &10 * Lam * ns_Lh h eta) + dU * Q` THEN
  ABBREV_TAC `chi = p410_chi h j0 sg eta` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= chi /\ &199 / &200 - &11 / &2 * chi <= lv` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "chi" THEN MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `eta:real`] NS_T46P410B_CHI_ZETA) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      EXPAND_TAC "lv" THEN REWRITE_TAC[NS_T46P410B_L_A] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2786 / &1000 - &1705 / &100 * chi <= --W * lv` ASSUME_TAC THENL
   [ASM_CASES_TAC `&0 <= lv` THENL
     [SUBGOAL_THEN `&14 / &5 * lv <= --W * lv` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&199 / &200 - &11 / &2 * chi <= lv` THEN UNDISCH_TAC `&0 <= chi` THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `&31 / &10 * lv <= --W * lv` MP_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `--W * --lv <= &31 / &10 * --lv ==> &31 / &10 * lv <= --W * lv`) THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC `&199 / &200 - &11 / &2 * chi <= lv` THEN UNDISCH_TAC `&0 <= chi` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1705 / &100 * chi <= &1 / &20 * Lam * ns_Lh h eta * chi` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&1705 / &100 * chi <= (&1 / &20 * Lam * ns_Lh h eta) * chi
                             ==> &1705 / &100 * chi <= &1 / &20 * Lam * ns_Lh h eta * chi`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `--W * lv - &1 / &10 + &19 / &20 * Lam * ns_Lh h eta * chi - E <=
               --(W * lv) - h * (&1 - &2 * eta * ns_pv U X eta) -
               ((&1 / &2 - h) * eta + ns_dd eta * ns_pv U X eta) * r` THEN
  UNDISCH_TAC `E <= &1 / &20` THEN
  UNDISCH_TAC `&2786 / &1000 - &1705 / &100 * chi <= --W * lv` THEN
  UNDISCH_TAC `&1705 / &100 * chi <= &1 / &20 * Lam * ns_Lh h eta * chi` THEN
  REAL_ARITH_TAC);;

let NS_T46P410B_AVG_CLOSE = prove
 (`!V (U:real^2->real^1) X eta c d.
     open V /\ smooth_map_on V U /\ &0 <= X /\
     (!x. &0 <= x /\ x <= X ==> vector[x;eta]:real^2 IN V) /\
     (!x. &0 <= x /\ x <= X ==> abs(ns_pv U x eta - c) <= d)
     ==> abs(ns_avg U X eta - c) <= d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_avg] THEN
  SUBGOAL_THEN `(\s. ns_pv U (s * X) eta) real_continuous_on real_interval[&0,&1]` ASSUME_TAC THENL
   [SUBGOAL_THEN `(\s. ns_pv U (s * X) eta) = (\t. ns_pv U t eta) o (\s. s * X)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID]; ALL_TAC] THEN
    MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `V:real^2->bool`)) (concl th) &&
      is_forall(concl th))) THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REAL_ARITH `s * X <= &1 * X ==> s * X <= X`) THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,&1]) (\s. ns_pv U (s * X) eta) - c =
                real_integral (real_interval[&0,&1]) (\s. ns_pv U (s * X) eta - c)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\s. ns_pv (U:real^2->real^1) (s * X) eta`; `\s:real. c:real`; `real_interval[&0,&1]`]
                  REAL_INTEGRAL_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_CONST];
      DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    SIMP_TAC[REAL_INTEGRAL_CONST; REAL_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. ns_pv (U:real^2->real^1) (s * X) eta - c`; `&0`; `&1`;
                 `real_integral (real_interval[&0,&1]) (\s. ns_pv (U:real^2->real^1) (s * X) eta - c)`;
                 `d:real`] HAS_REAL_INTEGRAL_BOUND) THEN
  REWRITE_TAC[REAL_SUB_RZERO; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs(ns_pv (U:real^2->real^1) (&0) eta - c)` THEN
    REWRITE_TAC[REAL_ABS_POS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    REAL_ARITH_TAC;
    REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_CONST];
    X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REAL_ARITH `s * X <= &1 * X ==> s * X <= X`) THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[]]]);;

let NS_T46P410B_AVGE_CLOSE = prove
 (`!V (U:real^2->real^1) X eta c d.
     open V /\ smooth_map_on V U /\ &0 <= X /\
     (!x. &0 <= x /\ x <= X ==> vector[x;eta]:real^2 IN V) /\
     (!x. &0 <= x /\ x <= X ==> abs(ns_peta U x eta - c) <= d)
     ==> abs(ns_avg_eta U X eta - c) <= d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_AVG_ETA_EQ] THEN
  MATCH_MP_TAC NS_T46P410B_AVG_CLOSE THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> can (find_term ((=) `ns_peta (U:real^2->real^1) x eta`)) (concl th))) THEN
  ASM_REWRITE_TAC[ns_peta; ns_pv]);;

let NS_T46P410B_APOS = prove
 (`!h (Pi0:real->real) V (Fp:real^2->real^1) (U:real^2->real^1) X eta s fm.
     &0 <= h /\ h < &1 / &2 /\ abs eta <= &1 /\ open V /\ ns_bp_star V /\
     smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V (\w:real^2. lift(Pi0(w$2))) /\
     (!w:real^2. w IN V ==> &0 < drop(Fp w)) /\
     &0 < X /\ vector[X;eta]:real^2 IN V /\ ns_bp_T0thm h Fp U X eta = &0 /\
     &0 < s /\ (!x. &0 <= x /\ x <= X ==> s <= ns_profSq h Fp U x eta) /\
     &0 < fm /\ (!x. &0 <= x /\ x <= X ==> fm <= ns_pv Fp x eta)
     ==> &0 < ns_profa Fp X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= X ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410B_SEG_IN THEN EXISTS_TAC `X:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv Fp X eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_profa Fp X eta = ns_bp_ps1m h Fp U X eta` SUBST1_TAC THENL
   [UNDISCH_TAC `ns_bp_T0thm h Fp U X eta = &0` THEN REWRITE_TAC[ns_bp_T0thm; REAL_ENTIRE] THEN
    UNDISCH_TAC `&0 < ns_pv Fp X eta` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `X:real`; `eta:real`] NS_T46P410B_INT_FORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN REWRITE_TAC[ns_pv] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  ABBREV_TAC `g = \x. ns_profH Fp x eta * ns_profSq h Fp U x eta` THEN
  SUBGOAL_THEN `g real_continuous_on real_interval[&0,X]` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                   `Fp:real^2->real^1`] NS_T46P410B_HSQ_SN_SMOOTH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN ASM_SIMP_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    EXPAND_TAC "g" THEN
    MP_TAC(ISPECL [`V:real^2->bool`;
      `\w:real^2. lift(ns_profH Fp (w$1) (w$2) * ns_profSq h Fp U (w$1) (w$2))`;
      `eta:real`; `real_interval[&0,X]`] NSMF_PV_CONT) THEN
    ASM_SIMP_TAC[IN_REAL_INTERVAL; ns_pv; VECTOR_2; LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `fm * s * X pow 2 <= real_integral (real_interval[&0,X]) g` ASSUME_TAC THENL
   [SUBGOAL_THEN `((\x. fm * s * (&2 * x)) has_real_integral (fm * s * X pow 2)) (real_interval[&0,X])`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `fm * s * X pow 2 = (\x. fm * s * x pow 2) X - (\x. fm * s * x pow 2) (&0)`
      SUBST1_TAC THENL [REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
    MATCH_MP_TAC REAL_INTEGRAL_LE THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC `fm * s * X pow 2` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      EXPAND_TAC "g" THEN REWRITE_TAC[ns_profH] THEN
      SUBGOAL_THEN `fm <= ns_pv Fp x eta /\ s <= ns_profSq h Fp U x eta` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `(&2 * x) * fm * s <= (&2 * x) * ns_pv Fp x eta * q
                               ==> fm * s * (&2 * x) <= (&2 * x * ns_pv Fp x eta) * q`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `fm * s * X pow 2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[ns_profH] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]]);;

let NS_T46P410B_NAT_GOODBOX = prove
 (`!h (Pi0:real->real) j0 sg O Lam C (Cf:num list->real) (Phi:real^2->real^1) (u:real^2->real^1).
     &0 < sg /\ open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ &0 < Lam /\ &0 < C /\
     p410_natprof h Pi0 j0 sg Lam C Cf Phi u /\
     (!X eta. &0 <= X /\ Lam * X <= &41 / &10 /\ abs eta <= &1 ==> &0 < ns_pv Phi (Lam * X) eta)
     ==> ?e. &0 < e /\ e <= &1 /\
             smooth_map_on (ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)) (p410_natF h j0 sg Lam C Phi) /\
             smooth_map_on (ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)) (p410_natU j0 Lam u) /\
             (!w. w IN ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)
                  ==> &0 < drop(p410_natF h j0 sg Lam C Phi w)) /\
             (!t. abs t < &1 + e ==> lift t IN O)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[p410_natprof] o check (fun th ->
    can (find_term ((=) `p410_natprof`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `Phi:real^2->real^1`;
                `u:real^2->real^1`; `V:real^2->bool`] NS_T46P410B_NAT_BOX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `O:real^1->bool` NS_T46P410_LINE_THICK) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `B1 = ns_bp_box (&0 - e1) (&41 / &10 / Lam + e1) (&1 + e1)` THEN
  ABBREV_TAC `W = {w:real^2 | w IN B1 /\ p410_natF h j0 sg Lam C Phi w IN {y:real^1 | &0 < drop y}} INTER
                  {w:real^2 | abs(w$2) < &1 + e2}` THEN
  SUBGOAL_THEN `open (W:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[ETA_AX];
        EXPAND_TAC "B1" THEN REWRITE_TAC[NS_T46P410_BOX_OPEN];
        REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
      SUBGOAL_THEN `{w:real^2 | abs(w$2) < &1 + e2} = {w | w$2 < &1 + e2} INTER {w | w$2 > --(&1 + e2)}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_cstrip (&0) (&41 / &10 / Lam) SUBSET W` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "B1" THEN ASM SET_TAC[];
      MP_TAC(ISPEC `w:real^2` NS_T46P410_VECTOR2_ETA) THEN DISCH_THEN(fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[GSYM ns_pv] THEN
      MATCH_MP_TAC NS_T46P410B_NATF_POS THEN ASM_REWRITE_TAC[GSYM ns_pv] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(w:real^2) IN ns_bp_cstrip (&0) (&41 / &10 / Lam)` THEN
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC;
      UNDISCH_TAC `(w:real^2) IN ns_bp_cstrip (&0) (&41 / &10 / Lam)` THEN
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`W:real^2->bool`; `&0`; `&41 / &10 / Lam`] NS_T46P410_CSTRIP_BOX2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e3:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e3:real` THEN ASM_REWRITE_TAC[REAL_ARITH `&0 - e = --e`] THEN
  SUBGOAL_THEN `ns_bp_box (--e3) (&41 / &10 / Lam + e3) (&1 + e3) SUBSET W` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM(REAL_ARITH `&0 - e = --e`)]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_box (--e3) (&41 / &10 / Lam + e3) (&1 + e3) SUBSET B1` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_bp_box (--e3) (&41 / &10 / Lam + e3) (&1 + e3) SUBSET W` THEN
    EXPAND_TAC "W" THEN SET_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `B1:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `B1:real^2->bool` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN W` MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "W" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN SIMP_TAC[];
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `vector[&0; t]:real^2 IN W` MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        can (find_term ((=) `W:real^2->bool`)) (concl th) && is_comb(concl th) &&
        fst(strip_comb(concl th)) = `(SUBSET):(real^2->bool)->(real^2->bool)->bool`)) THEN
      REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN
      SUBGOAL_THEN `&0 < &41 / &10 / Lam` MP_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      EXPAND_TAC "W" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM; VECTOR_2] THEN SIMP_TAC[]]]);;

let NS_T46P410B_E_BOUND = prove
 (`!M Z sg Lam L.
     &1 <= M /\ &1 <= Z /\ &0 < sg /\ &0 < Lam /\ &49 / &50 <= L /\ L <= &1 /\
     &20 * (&810 * (M + &1) pow 2 * Z pow 2 / sg pow 2 + &256 * (M + &1) pow 2 * (&25 + sg pow 2) +
            &45 * (M + &1) pow 2 * Z) <= Lam
     ==> Lam * L * (&9 * (M + &1) * Z / Lam) pow 2 / (&1 / &10 * sg pow 2) +
         (&5 * (M + &1)) pow 2 * (&5 pow 2 + sg pow 2) / (&1 / &10 * Lam * L) +
         (&9 * (M + &1) * Z / Lam) * (&5 * (M + &1)) <= &1 / &20`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `A1 = &810 * (M + &1) pow 2 * Z pow 2 / sg pow 2` THEN
  ABBREV_TAC `A2 = &256 * (M + &1) pow 2 * (&25 + sg pow 2)` THEN
  ABBREV_TAC `A3 = &45 * (M + &1) pow 2 * Z` THEN
  SUBGOAL_THEN `&0 <= A1 /\ &0 <= A2 /\ &0 <= A3` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A1"; "A2"; "A3"] THEN REPEAT CONJ_TAC THEN
    REPEAT(FIRST [MATCH_MP_TAC REAL_LE_ADD; MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_DIV;
                  MATCH_MP_TAC REAL_POW_LE] THEN TRY CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Lam * L * (&9 * (M + &1) * Z / Lam) pow 2 / (&1 / &10 * sg pow 2) = L * A1 / Lam`
  SUBST1_TAC THENL
   [EXPAND_TAC "A1" THEN UNDISCH_TAC `&0 < Lam` THEN UNDISCH_TAC `&0 < sg` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&5 * (M + &1)) pow 2 * (&5 pow 2 + sg pow 2) / (&1 / &10 * Lam * L) =
                (&250 / &256 / L) * A2 / Lam` SUBST1_TAC THENL
   [EXPAND_TAC "A2" THEN UNDISCH_TAC `&0 < Lam` THEN UNDISCH_TAC `&49 / &50 <= L` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&9 * (M + &1) * Z / Lam) * (&5 * (M + &1)) = A3 / Lam` SUBST1_TAC THENL
   [EXPAND_TAC "A3" THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&250 / &256 / L <= &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < L` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `L * A1 <= A1 /\ (&250 / &256 / L) * A2 <= A2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `x * a <= &1 * a ==> x * a <= a`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `L * A1 / Lam + (&250 / &256 / L) * A2 / Lam + A3 / Lam =
                (L * A1 + (&250 / &256 / L) * A2 + A3) / Lam` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410B_NAT_EST = prove
 (`!h (Pi0:real->real) j0 sg O.
     &0 < h /\ h < &1 / &100 /\ &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\ open O /\
     (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pi0 o drop)
     ==> ?M Z Lam1. &1 <= M /\ &1 <= Z /\ &0 < Lam1 /\
           (!eta. abs eta <= &1
                  ==> abs(p410_Zs h j0 Pi0 eta) <= Z /\ abs(p410b_zl h j0 Pi0 eta) <= Z /\
                      abs(Pi0 eta) <= Z /\ abs(real_derivative Pi0 eta) <= Z /\
                      abs(ns_peta (\w:real^2. lift(p410_Zs h j0 Pi0 (w$2))) (&0) eta) <= Z) /\
           !Lam C (Cf:num list->real) (Phi:real^2->real^1) (u:real^2->real^1).
             Lam1 <= Lam /\ &0 < C /\
             (abs(Cf []) + abs(Cf [1]) + abs(Cf [2]) + abs(Cf [2;1])) / Lam <= &1 / &5000 /\
             p410_natprof h Pi0 j0 sg Lam C Cf Phi u
             ==> p410b_nh h j0 sg Lam (p410_natF h j0 sg Lam C Phi) (p410_natU j0 Lam u) (&41 / &10 / Lam)
                   (&9 * (M + &1) * Z / Lam) (&5 * (M + &1)) (&21 / &20 * exp(Lam / sg) / C)
                   (&5 * exp(Lam / sg) * (Lam / sg + M + &1) / C) /\
                 (!X eta. &0 < X /\ X <= &41 / &10 / Lam /\ abs eta <= &1
                          ==> &0 < ns_profa (p410_natF h j0 sg Lam C Phi) X eta) /\
                 (!X eta. &0 <= X /\ X <= &41 / &10 / Lam /\ abs eta <= &1
                          ==> &13 / &5 + &9 / &10 * Lam * ns_Lh h eta * p410_chi h j0 sg eta <=
                              ns_profSq h (p410_natF h j0 sg Lam C Phi) (p410_natU j0 Lam u) X eta /\
                              &1 / &5 <= ns_pv Phi (Lam * X) eta /\
                              exp(--(Lam / sg)) / (&5 * C) <= ns_pv (p410_natF h j0 sg Lam C Phi) X eta /\
                              ns_profa (p410_natF h j0 sg Lam C Phi) X eta <= &12 /\
                              abs(ns_pX (p410_natU j0 Lam u) X eta + p410b_zl h j0 Pi0 eta) <= Cf [1] / Lam /\
                              abs(ns_pX (p410_natU j0 Lam u) X eta) <= &2 * Z /\
                              (Lam * X = &4 /\ &99 / &100 <= p410_chi h j0 sg eta
                               ==> &23 / &10 <= ns_profa (p410_natF h j0 sg Lam C Phi) X eta))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `O:real^1->bool`] NS_T46P410B_NAT_PTW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` (X_CHOOSE_THEN `Z:real` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `K1 = &810 * (M + &1) pow 2 * Z pow 2 / sg pow 2 + &256 * (M + &1) pow 2 * (&25 + sg pow 2) +
                   &45 * (M + &1) pow 2 * Z` THEN
  SUBGOAL_THEN `&0 <= K1` ASSUME_TAC THENL
   [EXPAND_TAC "K1" THEN
    REPEAT(FIRST [MATCH_MP_TAC REAL_LE_ADD; MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_DIV;
                  MATCH_MP_TAC REAL_POW_LE] THEN TRY CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`M:real`; `Z:real`; `&348 + &900 * (M + &1) * Z + &20 * K1`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 <= b ==> &0 < &348 + a + b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Lam:real`; `C:real`; `Cf:num list->real`; `Phi:real^2->real^1`;
                       `u:real^2->real^1`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&348 <= Lam /\ &0 < Lam /\ &900 * (M + &1) * Z <= Lam /\ &20 * K1 <= Lam`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= &900 * (M + &1) * Z` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Lam:real`; `C:real`; `Cf:num list->real`; `Phi:real^2->real^1`;
                                `u:real^2->real^1`] o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `p410_natprof`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!X. &0 <= X /\ X <= &41 / &10 / Lam <=> &0 <= X /\ Lam * X <= &41 / &10` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `O:real^1->bool`; `Lam:real`; `C:real`;
                `Cf:num list->real`; `Phi:real^2->real^1`; `u:real^2->real^1`] NS_T46P410B_NAT_GOODBOX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&1 / &5`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Bx = ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)` THEN
  SUBGOAL_THEN `open (Bx:real^2->bool) /\ ns_bp_star Bx /\
                smooth_map_on Bx (\w:real^2. lift(Pi0(w$2))) /\
                (!X eta x. &0 <= x /\ x <= X /\ X <= &41 / &10 / Lam /\ abs eta <= &1
                           ==> vector[x;eta]:real^2 IN Bx)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Pi0:real->real`; `O:real^1->bool`] NS_T46P410_LIFT_COMP_SMOOTH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EXPAND_TAC "Bx" THEN REWRITE_TAC[NS_T46P410_BOX_OPEN] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410_BOX_STAR THEN
      SUBGOAL_THEN `&0 < &41 / &10 / Lam` MP_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{w:real^2 | lift(w$2) IN O}` THEN CONJ_TAC THENL
       [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `O:real^1->bool`)) (concl th) &&
        is_forall(concl th))) THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!eta. abs eta <= &1 ==> &49 / &50 <= ns_Lh h eta /\ ns_Lh h eta <= &1`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_Lh] THEN
    SUBGOAL_THEN `&0 <= eta pow 2 /\ eta pow 2 <= &1` MP_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC(REAL_ARITH `abs eta pow 2 <= &1 pow 2 /\ eta pow 2 = abs eta pow 2 ==> eta pow 2 <= &1`) THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
                      REWRITE_TAC[REAL_POW2_ABS]];
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `h * eta pow 2 <= h * &1 /\ &0 <= h * eta pow 2` MP_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL; MATCH_MP_TAC REAL_LE_MUL] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* natural T0 = 0 *)
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`;
                `Cf:num list->real`; `Phi:real^2->real^1`; `u:real^2->real^1`] NS_T46P410B_NAT_T0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`Y:real`; `eta:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`Y / Lam`; `eta:real`] o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `&1 / &5`)) (concl th))) THEN
      SUBGOAL_THEN `Lam * Y / Lam = Y` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN REWRITE_TAC[ns_pv] THEN REAL_ARITH_TAC];
    DISCH_TAC] THEN
  (* the source bound *)
  SUBGOAL_THEN `!X eta. &0 <= X /\ X <= &41 / &10 / Lam /\ abs eta <= &1
                        ==> &13 / &5 + &9 / &10 * Lam * ns_Lh h eta * p410_chi h j0 sg eta <=
                            ns_profSq h (p410_natF h j0 sg Lam C Phi) (p410_natU j0 Lam u) X eta`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&1 / &5`)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC NS_T46P410B_SQ_LB THEN
    MAP_EVERY EXISTS_TAC [`&9 * (M + &1) * Z / Lam`; `&5 * (M + &1)`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `eta:real` (ASSUME `!eta. abs eta <= &1 ==> &49 / &50 <= ns_Lh h eta /\ ns_Lh h eta <= &1`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `&0 < &9 * (M + &1) * Z` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [NS_T46P410B_POS_TAC;
      MATCH_MP_TAC(REAL_ARITH `x <= (&9 * (M + &1) * Z) / Lam /\ (&9 * (M + &1) * Z) / Lam <= &1 / &100
                               ==> x <= &1 / &100`) THEN CONJ_TAC THENL
       [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46P410B_AVG_CLOSE THEN EXISTS_TAC `Bx:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN X_GEN_TAC `x:real` THEN STRIP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `&1 / &5`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_MESON_TAC[REAL_LE_TRANS]; SIMP_TAC[]]];
      MATCH_MP_TAC NS_T46P410B_AVGE_CLOSE THEN EXISTS_TAC `Bx:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN X_GEN_TAC `x:real` THEN STRIP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `&1 / &5`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_MESON_TAC[REAL_LE_TRANS]; SIMP_TAC[]]];
      SUBGOAL_THEN `&348 * &49 / &50 <= Lam * ns_Lh h eta` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MATCH_MP_TAC NS_T46P410B_E_BOUND THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&20 * K1 <= Lam` THEN EXPAND_TAC "K1" THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  (* positivity of the natural shear *)
  SUBGOAL_THEN `!X eta. &0 < X /\ X <= &41 / &10 / Lam /\ abs eta <= &1
                        ==> &0 < ns_profa (p410_natF h j0 sg Lam C Phi) X eta`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_T46P410B_APOS THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `Pi0:real->real`; `Bx:real^2->bool`; `p410_natU j0 Lam u`;
                          `&13 / &5`; `exp(--(Lam / sg)) / (&5 * C)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ns_bp_T0thm`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&13 / &5 + &9 / &10 * Lam * ns_Lh h eta * p410_chi h j0 sg eta` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= c ==> &13 / &5 <= &13 / &5 + c`) THEN
        MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `eta:real`] NS_T46P410B_CHI_ZETA) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
        MP_TAC(SPEC `eta:real` (ASSUME `!eta. abs eta <= &1 ==> &49 / &50 <= ns_Lh h eta /\ ns_Lh h eta <= &1`)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        NS_T46P410B_POS_TAC;
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `&13 / &5`)) (concl th) && can (find_term ((=) `ns_profSq`)) (concl th))) THEN
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL [REWRITE_TAC[REAL_EXP_POS_LT]; ASM_REAL_ARITH_TAC];
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `&1 / &5`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[REAL_LE_TRANS]; SIMP_TAC[]]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[p410b_nh] THEN MAP_EVERY X_GEN_TAC [`s:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`s:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&1 / &5`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `s = &0` THENL
     [ASM_REWRITE_TAC[ns_profa] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&1 / &5`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&13 / &5`)) (concl th) && can (find_term ((=) `ns_profSq`)) (concl th))) THEN
    ASM_REWRITE_TAC[]]);;

(* The v_n margin at X0 (B.19).                                             *)
let NS_T46P410B_NAT_VS0 = prove
 (`!h (Pi0:real->real) j0 sg dls Lam C (Fn:real^2->real^1) (Un:real^2->real^1) (Cf:num list->real) eta.
     &0 < h /\ h < &1 / &100 /\ &0 < sg /\ &0 < dls /\ &4 <= Lam /\ &0 < C /\ abs eta <= &1 /\
     abs(Cf [1]) / Lam <= dls / &4 /\
     &9 * sqrt Lam * exp(Lam / sg) / dls <= C /\
     (abs(p410_Zs h j0 Pi0 eta) <= dls ==> &99 / &100 < p410_chi h j0 sg eta) /\
     &0 < ns_profa Fn (&4 / Lam) eta /\ ns_profa Fn (&4 / Lam) eta <= &12 /\
     (&99 / &100 <= p410_chi h j0 sg eta ==> &23 / &10 <= ns_profa Fn (&4 / Lam) eta) /\
     abs(ns_pX Un (&4 / Lam) eta + p410b_zl h j0 Pi0 eta) <= Cf [1] / Lam /\
     &0 < ns_pv Fn (&4 / Lam) eta /\ ns_pv Fn (&4 / Lam) eta <= &21 / &20 * exp(Lam / sg) / C
     ==> &23 / &10 <= ns_profa Fn (&4 / Lam) eta +
                      ns_profbs Fn Un (&4 / Lam) eta pow 2 / ns_profa Fn (&4 / Lam) eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `a = ns_profa Fn (&4 / Lam) eta` THEN
  ABBREV_TAC `bs = ns_profbs Fn Un (&4 / Lam) eta` THEN
  SUBGOAL_THEN `&0 <= bs pow 2 / a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `&99 / &100 <= p410_chi h j0 sg eta` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `&23 / &10`)) (concl th))) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `dls < abs(p410_Zs h j0 Pi0 eta)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_NOT_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `dls / &2 <= abs(p410b_zl h j0 Pi0 eta)` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_zl; REAL_ABS_DIV; REAL_ABS_MUL; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `abs(ns_Lh h eta) = ns_Lh h eta` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &2 * ns_Lh h eta` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN `dls / &2 * &2 * ns_Lh h eta <= dls` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `dls * L <= dls * &1 ==> dls / &2 * &2 * L <= dls`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `dls / &4 <= abs(ns_pX Un (&4 / Lam) eta)` ASSUME_TAC THENL
   [SUBGOAL_THEN `Cf [1] / Lam <= dls / &4` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs(Cf [1]) / Lam` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `abs(ns_pX Un (&4 / Lam) eta + p410b_zl h j0 Pi0 eta) <= Cf [1] / Lam` THEN
    UNDISCH_TAC `dls / &2 <= abs(p410b_zl h j0 Pi0 eta)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `q = ns_pv Fn (&4 / Lam) eta` THEN
  ABBREV_TAC `u = ns_pX Un (&4 / Lam) eta` THEN
  SUBGOAL_THEN `&0 < Lam /\ &0 < sqrt Lam /\ sqrt Lam pow 2 = Lam /\ &0 < exp(Lam / sg)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_POS_LT] THEN
    SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `bs pow 2 = &8 / Lam * u pow 2 / q pow 2` SUBST1_TAC THENL
   [EXPAND_TAC "bs" THEN REWRITE_TAC[ns_profbs; ns_profE] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `sqrt(&2 * &4 / Lam) pow 2 = &2 * &4 / Lam` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_DIV; REAL_POW_MUL] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(q = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `q <= &21 / &20 * dls / (&9 * sqrt Lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&21 / &20 * exp(Lam / sg) / C` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> &21 / &20 * x <= &21 / &20 * y`) THEN
    SUBGOAL_THEN `&0 < &9 * sqrt Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&9 * sqrt Lam * exp(Lam / sg) <= C * dls` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&9 * sqrt Lam * exp(Lam / sg) / dls) * dls` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < dls` THEN CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `dls / (&9 * sqrt Lam) * C = (dls * C) / (&9 * sqrt Lam)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `q pow 2 <= (&21 / &20) pow 2 * dls pow 2 / (&81 * Lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&21 / &20 * dls / (&9 * sqrt Lam)) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_DIV; REAL_POW_MUL] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `dls pow 2 / &16 <= u pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `(dls / &4) pow 2 <= x ==> dls pow 2 / &16 <= x`) THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&36 <= &8 / Lam * u pow 2 / q pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < q pow 2` ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&8 / Lam * u pow 2 / q pow 2 = (&8 * u pow 2) / (Lam * q pow 2)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN UNDISCH_TAC `&0 < q pow 2` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < Lam * q pow 2` ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN `Lam * q pow 2 <= Lam * ((&21 / &20) pow 2 * dls pow 2 / (&81 * Lam))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `Lam * ((&21 / &20) pow 2 * dls pow 2 / (&81 * Lam)) = (&441 / &32400) * dls pow 2` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MP_TAC(SPEC `dls:real` REAL_LE_POW_2) THEN UNDISCH_TAC `dls pow 2 / &16 <= u pow 2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&8 / Lam * u pow 2 / q pow 2) / &12 <= (&8 / Lam * u pow 2 / q pow 2) / a` MP_TAC THENL
   [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [UNDISCH_TAC `&36 <= &8 / Lam * u pow 2 / q pow 2` THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `&36 <= &8 / Lam * u pow 2 / q pow 2` THEN UNDISCH_TAC `&0 < a` THEN
  REAL_ARITH_TAC);;


(* ========================================================================= *)
(* Fragment f22: the composite profile at and near X0 (stage-2 clauses).    *)
(* ========================================================================= *)

let NS_T46P410B_COMP_X0 = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b
     ==> (!eta. ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&0) eta = ns_pv Un (&0) eta) /\
         (!X eta. &0 < X /\ X <= &4 / Lam /\ abs eta <= &1
                  ==> ns_bp_T0thm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta = &0 /\
                      ns_bp_T0zm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                        (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta = &0) /\
         (!eta. abs eta <= &1
                ==> ns_pv (p410b_cF t1 k0 Lam Fn) (&4 / Lam) eta = ns_pv Fn (&4 / Lam) eta /\
                    ns_profa (p410b_cF t1 k0 Lam Fn) (&4 / Lam) eta = ns_profa Fn (&4 / Lam) eta /\
                    ns_profbs (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&4 / Lam) eta =
                    ns_profbs Fn Un (&4 / Lam) eta)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`] NS_T46P410B_CONS_AGREE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Fc = p410b_cF t1 k0 Lam Fn` THEN
  ABBREV_TAC `Uc = p410b_cU t1 k0 tau Lam K Zs Fn Un` THEN
  ABBREV_TAC `Bx = ns_bp_box (--e) b (&1 + e)` THEN
  (* the open set for the local moment form *)
  ABBREV_TAC `V = Bx INTER {w:real^2 | &0 < w$1}` THEN
  SUBGOAL_THEN `open (V:real^2->bool) /\ V SUBSET p410b_H e` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Bx:real^2->bool`; `Fn:real^2->real^1`; `Un:real^2->real^1`] NS_T46P410B_MOM_SMOOTH_DETA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`p410b_H e`; `Fc:real^2->real^1`; `Uc:real^2->real^1`] NS_T46P410B_MOM_SMOOTH_DETA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!X eta. &0 < X /\ X <= &4 / Lam /\ abs eta <= &1
            ==> ns_profa Fc X eta = ns_profa Fn X eta /\
                ns_profbs Fc Uc X eta = ns_profbs Fn Un X eta /\
                ns_bp_T0thm h Fc Uc X eta = ns_bp_T0thm h Fn Un X eta /\
                ns_bp_T0zm h Fc Uc (ns_bp_press Pi0 Fc) X eta = ns_bp_T0zm h Fn Un (ns_bp_press Pi0 Fn) X eta`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Fc:real^2->real^1`; `Uc:real^2->real^1`; `Fn:real^2->real^1`;
                   `Un:real^2->real^1`; `Pi0:real->real`; `&4 / Lam`; `X:real`; `eta:real`;
                   `V:real^2->bool`] NS_T46P410B_LOCAL_MOMENT_FORM_CLOSED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `Fc:real^2->real^1`)) (concl th) &&
          can (find_term ((=) `&4 / Lam`)) (concl th))) THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "V" THEN EXPAND_TAC "Bx" THEN
        REWRITE_TAC[IN_INTER; IN_ELIM_THM; ns_bp_box; VECTOR_2] THEN
        SUBGOAL_THEN `&4 / Lam <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))` MP_TAC THENL
         [MATCH_MP_TAC(REAL_ARITH `x * &1 <= x * y ==> x <= x * y`) THEN MATCH_MP_TAC REAL_LE_LMUL THEN
          ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC NS_T46P410B_EXP_GE1 THEN
          MATCH_MP_TAC REAL_LE_ADD THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_MUL THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= x + &1`) THEN
          MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `p410b_H e` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `p410b_H e` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Bx:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "V" THEN SET_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Bx:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "V" THEN SET_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `p410b_H e INTER {w:real^2 | &0 < w$1}` THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `V SUBSET p410b_H e` THEN EXPAND_TAC "V" THEN SET_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `p410b_H e INTER {w:real^2 | &0 < w$1}` THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `V SUBSET p410b_H e` THEN EXPAND_TAC "V" THEN SET_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `p410b_H e INTER {w:real^2 | &0 < w$1}` THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `V SUBSET p410b_H e` THEN EXPAND_TAC "V" THEN SET_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `p410b_H e INTER {w:real^2 | &0 < w$1}` THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `V SUBSET p410b_H e` THEN EXPAND_TAC "V" THEN SET_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `p410b_H e INTER {w:real^2 | &0 < w$1}` THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `V SUBSET p410b_H e` THEN EXPAND_TAC "V" THEN SET_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Bx:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "V" THEN SET_TAC[]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_pv] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[&0; eta]:real^2` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `Uc:real^2->real^1`)) (concl th) &&
      can (find_term ((=) `&4 / Lam`)) (concl th) && not(can (find_term ((=) `ns_profa`)) (concl th)))) THEN
    REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ns_profa`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x * &1 <= x * y ==> x <= x * y`) THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC NS_T46P410B_EXP_GE1 THEN
    MATCH_MP_TAC REAL_LE_ADD THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= x + &1`) THEN
    MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
    GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_pv] THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `vector[&4 / Lam; eta]:real^2` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `Uc:real^2->real^1`)) (concl th) &&
        can (find_term ((=) `&4 / Lam`)) (concl th) && not(can (find_term ((=) `ns_profa`)) (concl th)))) THEN
      REWRITE_TAC[VECTOR_2; REAL_LE_REFL] THEN SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPECL [`&4 / Lam`; `eta:real`] o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ns_profa`)) (concl th))) THEN
      ASM_REWRITE_TAC[REAL_LE_REFL] THEN SIMP_TAC[]]]);;

let NS_T46P410B_VS_AN = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b X eta Mb c.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ k0 < &1 /\
     &4 / Lam < X /\ X <= &4 / Lam * exp t1 /\ abs eta <= &1 /\ &0 < c /\ c <= &1 / &2 /\
     &0 < ns_pv Fn (p410b_psi t1 k0 Lam X) eta /\
     &0 < ns_profa Fn (p410b_psi t1 k0 Lam X) eta /\
     &2 + &2 * c <= ns_profa Fn (p410b_psi t1 k0 Lam X) eta +
                   ns_profbs Fn Un (p410b_psi t1 k0 Lam X) eta pow 2 /
                   ns_profa Fn (p410b_psi t1 k0 Lam X) eta /\
     abs(ns_profbs Fn Un (p410b_psi t1 k0 Lam X) eta /
         ns_profa Fn (p410b_psi t1 k0 Lam X) eta) <= Mb /\
     ns_profa Fn (p410b_psi t1 k0 Lam X) eta <= Mb /\ &0 <= Mb /\
     t1 * Mb pow 3 <= c /\ p410b_lg Lam (p410b_ea t1 k0 Lam) X <= c / &5
     ==> &2 < ns_profa (p410b_cF t1 k0 Lam Fn) X eta +
              ns_profbs (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta pow 2 /
              ns_profa (p410b_cF t1 k0 Lam Fn) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `X:real`; `eta:real`]
               NS_T46P410B_P1_AB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    SUBGOAL_THEN `&0 < &4 / Lam` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `X:real`] NS_T46P410B_EA_P1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EAX_PROPS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < Lam /\ &0 < X` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &4 / Lam` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam X` THEN
  ABBREV_TAC `ea = p410b_lg Lam (p410b_ea t1 k0 Lam) X` THEN
  ABBREV_TAC `an = ns_profa Fn p eta` THEN
  ABBREV_TAC `bs = ns_profbs Fn Un p eta` THEN
  SUBGOAL_THEN `&0 < p /\ &1 - t1 <= p / X /\ p / X <= &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[p410b_psi] THEN
    SUBGOAL_THEN `(X * exp(--(p410b_lg Lam (p410b_Ea t1 k0 Lam) X))) / X =
                  exp(--(p410b_lg Lam (p410b_Ea t1 k0 Lam) X))` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `p410b_lg Lam (p410b_Ea t1 k0 Lam) X <= t1` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `log(X * Lam / &4) * p410b_lg Lam (p410b_ea t1 k0 Lam) X` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `log(X * Lam / &4) * p410b_lg Lam (p410b_ea t1 k0 Lam) X`)) (concl th))) THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 <= log(X * Lam / &4) /\ log(X * Lam / &4) <= t1` STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `&1 <= X * Lam / &4 /\ X * Lam / &4 <= exp t1` STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[NS_T46P410B_XL] THEN
          REWRITE_TAC[REAL_ARITH `&4 * &1 / Lam = &4 / Lam`] THEN ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
          GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
          ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `y * ea <= t1 * &1 ==> y * ea <= t1`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      MP_TAC(SPEC `--(p410b_lg Lam (p410b_Ea t1 k0 Lam) X)` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> --x <= &0`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(p / X) pow 2 = p / X` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 - ea` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - ea) * an + ((&1 - ea) * bs * sqrt(p / X)) pow 2 / ((&1 - ea) * an) =
                (&1 - ea) * ((an + bs pow 2 / an) - (bs pow 2 / an) * (&1 - p / X))` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < &1 - ea` THEN UNDISCH_TAC `&0 < an` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `bs pow 2 / an <= Mb pow 3` ASSUME_TAC THENL
   [SUBGOAL_THEN `bs pow 2 / an = (bs / an) pow 2 * an` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < an` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `Mb pow 3 = Mb pow 2 * Mb`] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      REWRITE_TAC[REAL_ABS_POS] THEN
      UNDISCH_TAC `abs(bs / an) <= Mb` THEN UNDISCH_TAC `&0 <= Mb` THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(bs pow 2 / an) * (&1 - p / X) <= Mb pow 3 * t1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 + c <= (an + bs pow 2 / an) - (bs pow 2 / an) * (&1 - p / X)` ASSUME_TAC THENL
   [UNDISCH_TAC `t1 * Mb pow 3 <= c` THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `(&1 - c / &5) * (&2 + c)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < c * (&3 - c) ==> &2 < (&1 - c / &5) * (&2 + c)`) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410B_ST_SMALL = prove
 (`!c. &0 < c ==> ?s0. &0 < s0 /\ s0 <= &1 / &2 /\ !s. s <= s0 ==> p410b_st s <= c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p410b_st real_continuous (atreal (&0))` MP_TAC THENL
   [MP_TAC(ISPECL [`p410b_st`; `(:real)`] NS_T46P410B_SMOOTH_REAL_CONT) THEN
    REWRITE_TAC[NS_T46P410B_ST_SMOOTH] THEN
    SIMP_TAC[REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT; REAL_OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_CONTINUOUS_ATREAL; REALLIM_ATREAL] THEN
  DISCH_THEN(MP_TAC o SPEC `c:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (d / &2) (&1 / &2)` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN ASM_CASES_TAC `s <= &0` THENL
     [ASM_SIMP_TAC[NS_T46P410B_ST_0] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN
    REWRITE_TAC[REAL_SUB_RZERO] THEN SIMP_TAC[NS_T46P410B_ST_0; REAL_LE_REFL; REAL_SUB_RZERO] THEN
    ANTS_TAC THENL [UNDISCH_TAC `s <= min (d / &2) (&1 / &2)` THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;


(* The exit region: p410b_vm vanishes beyond X = 12 e.                      *)
let NS_T46P410B_VM_LATE_ZERO = prove
 (`!t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) w.
     &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &12 * exp(&1) <= w$1
     ==> p410b_vm t1 k0 tau Lam K Zs Fn Un w = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`] NS_T46P410B_C12_PROPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_PROPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < Lam /\ &0 < (w:real^2)$1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `&1` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p410b_ea t1 k0 Lam (log((w:real^2)$1 * Lam / &4)) = &1` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `log(&3 * Lam) + &1`)) (concl th) &&
      not (can (find_term ((=) `p410b_st`)) (concl th)))) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN
    SUBGOAL_THEN `exp(log(&3 * Lam) + &1) = (&12 * exp(&1)) * Lam / &4` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_EXP_ADD] THEN
      SUBGOAL_THEN `exp(log(&3 * Lam)) = &3 * Lam` SUBST1_TAC THENL
       [MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[p410b_vm] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(w:real^2)$1` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `p410b_c1 t1 k0 tau Lam X`)) (concl th) &&
    can (find_term ((=) `&0 < X`)) (concl th))) THEN
  ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_MUL_RZERO; real_div] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0; REAL_ADD_LID; LIFT_NUM]);;

let NS_T46P410B_INT_TAIL0 = prove
 (`!f a X. &0 <= a /\ a <= X /\ f real_integrable_on real_interval[&0,X] /\
           (!s. a <= s /\ s <= X ==> f s = &0)
           ==> real_integral (real_interval[&0,X]) f = real_integral (real_interval[&0,a]) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `&0`; `X:real`; `a:real`] REAL_INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(REAL_ARITH `y = &0 ==> x + y = x`) THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `real_integral (real_interval[a,X]) (\s:real. &0)` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_MESON_TAC[]);;

let NS_T46P410B_AX_TAIL = prove
 (`!Lam X1 X2. &1 < &3 * Lam /\ &12 * exp(&1) <= X1 /\ &12 * exp(&1) <= X2
               ==> exp(--(p410b_lg Lam (p410b_Ax Lam) X1)) =
                   (X1 / X2) rpow --(&2 / &5) * exp(--(p410b_lg Lam (p410b_Ax Lam) X2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Lam:real` NS_T46P410B_AX_PROPS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < Lam /\ &0 < X1 /\ &0 < X2` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `&1` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Lam:real`; `p410b_Ax Lam`] NS_T46P410B_LG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p410b_Ax Lam y = &0`)) (concl th))) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN `!X. &12 * exp(&1) <= X ==> log(&3 * Lam) + &1 <= log(X * Lam / &4)` ASSUME_TAC THENL
   [X_GEN_TAC `X:real` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN
    SUBGOAL_THEN `exp(log(&3 * Lam) + &1) = (&12 * exp(&1)) * Lam / &4` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_EXP_ADD] THEN
      SUBGOAL_THEN `exp(log(&3 * Lam)) = &3 * Lam` SUBST1_TAC THENL
       [MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410b_lg Lam (p410b_Ax Lam) X1 - p410b_lg Lam (p410b_Ax Lam) X2 =
                &2 / &5 * log(X1 / X2)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `p410b_Ax Lam (log (X * Lam / &4))`)) (concl th)
      then REWRITE_TAC[MATCH_MP th (ASSUME `&0 < X1`); MATCH_MP th (ASSUME `&0 < X2`)] else NO_TAC) THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `p410b_Ax Lam (log (&3 * Lam) + &1)`)) (concl th)
      then REWRITE_TAC[MATCH_MP th (MATCH_MP (ASSUME `!X. &12 * exp(&1) <= X ==> log(&3 * Lam) + &1 <= log(X * Lam / &4)`) (ASSUME `&12 * exp(&1) <= X1`));
                       MATCH_MP th (MATCH_MP (ASSUME `!X. &12 * exp(&1) <= X ==> log(&3 * Lam) + &1 <= log(X * Lam / &4)`) (ASSUME `&12 * exp(&1) <= X2`))]
      else NO_TAC) THEN
    SUBGOAL_THEN `log(X1 * Lam / &4) = log(X1 / X2) + log(X2 * Lam / &4)` SUBST1_TAC THENL
     [SUBGOAL_THEN `X1 * Lam / &4 = (X1 / X2) * (X2 * Lam / &4)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < X2` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      MATCH_MP_TAC LOG_MUL THEN CONJ_TAC THEN
      REPEAT(FIRST [MATCH_MP_TAC REAL_LT_MUL; MATCH_MP_TAC REAL_LT_DIV] THEN TRY CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X1 / X2` ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[rpow; ASSUME `&0 < X1 / X2`] THEN REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN
  UNDISCH_TAC `p410b_lg Lam (p410b_Ax Lam) X1 - p410b_lg Lam (p410b_Ax Lam) X2 = &2 / &5 * log(X1 / X2)` THEN
  REAL_ARITH_TAC);;

let NS_T46P410B_EXIT_FROZEN = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b
     ==> !w:real^2. w IN p410b_H e /\ &12 * exp(&1) <= w$1
                    ==> p410b_cU t1 k0 tau Lam K Zs Fn Un w =
                        p410b_cU t1 k0 tau Lam K Zs Fn Un (vector[&110; w$2]) /\
                        p410b_cF t1 k0 Lam Fn w =
                        (w$1 / &110) rpow --(&2 / &5) % p410b_cF t1 k0 Lam Fn (vector[&110; w$2])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&12 * exp(&1) <= &110` ASSUME_TAC THENL
   [MP_TAC E_APPROX_32 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p410b_psi t1 k0 Lam ((w:real^2)$1) = p410b_psi t1 k0 Lam (&110)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `p410b_psi t1 k0 Lam (&12 * exp (&1))`)) (concl th)
      then MP_TAC(SPEC `(w:real^2)$1` th) THEN MP_TAC(SPEC `&110` th) else NO_TAC) THEN
    REWRITE_TAC[ASSUME `&12 * exp (&1) <= &110`; ASSUME `&12 * exp (&1) <= (w:real^2)$1`] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[p410b_cU; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ABBREV_TAC `vm = p410b_vm t1 k0 tau Lam K Zs Fn Un` THEN
    SUBGOAL_THEN `!X. &12 * exp(&1) <= X /\ vector[X; (w:real^2)$2] IN p410b_H e
                      ==> X * ns_avg vm X ((w:real^2)$2) =
                          real_integral (real_interval[&0,&12 * exp(&1)]) (\s. ns_pv vm s ((w:real^2)$2))`
    ASSUME_TAC THENL
     [X_GEN_TAC `X:real` THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 < &12 * exp(&1)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`p410b_H e`; `vm:real^2->real^1`; `X:real`; `(w:real^2)$2`] NS_T46P410B_AVG_INT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      MATCH_MP_TAC NS_T46P410B_INT_TAIL0 THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC NSMF_PV_CONT THEN
        EXISTS_TAC `p410b_H e` THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
        X_GEN_TAC `s:real` THEN STRIP_TAC THEN
        UNDISCH_TAC `vector[X; (w:real^2)$2] IN p410b_H e` THEN
        REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
        X_GEN_TAC `s:real` THEN STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN EXPAND_TAC "vm" THEN
        MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                      `Fn:real^2->real^1`; `Un:real^2->real^1`; `vector[s; (w:real^2)$2]:real^2`]
                     NS_T46P410B_VM_LATE_ZERO) THEN
        REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[DROP_VEC]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `vector[(w:real^2)$1; w$2] IN p410b_H e /\ vector[&110; (w:real^2)$2] IN p410b_H e`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(w:real^2) IN p410b_H e` THEN REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `ns_avg (vm:real^2->real^1)`)) (concl th)
      then MP_TAC(SPEC `(w:real^2)$1` th) THEN MP_TAC(SPEC `&110` th) else NO_TAC) THEN
    REWRITE_TAC[ASSUME `&12 * exp (&1) <= &110`; ASSUME `&12 * exp (&1) <= (w:real^2)$1`;
                ASSUME `vector[(w:real^2)$1; w$2] IN p410b_H e`;
                ASSUME `vector[&110; (w:real^2)$2] IN p410b_H e`] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[p410b_cF; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM LIFT_CMUL] THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`Lam:real`; `(w:real^2)$1`; `&110`] NS_T46P410B_AX_TAIL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REAL_ARITH_TAC]);;


(* The exit bounds at X = 110 from C-uniform field bounds.                  *)
let NS_T46P410B_INT_ABS_LE = prove
 (`!f X c. &0 <= X /\ f real_continuous_on real_interval[&0,X] /\
           (!x. &0 <= x /\ x <= X ==> abs(f x) <= c)
           ==> abs(real_integral (real_interval[&0,X]) f) <= c * X`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `&0`; `X:real`; `real_integral (real_interval[&0,X]) f`; `c:real`]
                HAS_REAL_INTEGRAL_BOUND) THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((f:real->real) (&0))` THEN
    REWRITE_TAC[REAL_ABS_POS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_MESON_TAC[]]);;

let NS_T46P410B_EXIT_BOUNDS = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) C m0 M0 eta.
     open V /\ ns_bp_star V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     vector[&110; eta]:real^2 IN V /\ &1 <= C /\ &0 < m0 /\ m0 <= M0 /\
     (!x. &0 <= x /\ x <= &110
          ==> m0 <= C * ns_pv Fp x eta /\ C * ns_pv Fp x eta <= M0 /\
              abs(C * ns_peta Fp x eta) <= M0 /\
              abs(ns_pv U x eta) <= M0 /\ abs(ns_peta U x eta) <= M0)
     ==> let B = &100000 * (M0 + &1) pow 2 * (&1 + &1 / m0) + abs(log m0) + abs(log M0) + &20 in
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
         C pow 2 * abs(ns_bp_deta (ns_momCp Fp) (&110) eta) <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `B = &100000 * (M0 + &1) pow 2 * (&1 + &1 / m0) + abs(log m0) + abs(log M0) + &20` THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= &110 ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410B_SEG_IN THEN EXISTS_TAC `&110` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. ns_pv Fp x eta) real_continuous_on real_interval[&0,&110] /\
                (\x. ns_peta Fp x eta) real_continuous_on real_interval[&0,&110] /\
                (\x. ns_pv U x eta) real_continuous_on real_interval[&0,&110] /\
                (\x. ns_peta U x eta) real_continuous_on real_interval[&0,&110] /\
                (\x. x) real_continuous_on real_interval[&0,&110]` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN REWRITE_TAC[ns_peta; GSYM ns_pv] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; IN_REAL_INTERVAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`] NS_T46P410B_MOM_SMOOTH_DETA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`&110`; `eta:real`] o last o CONJUNCTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
  SUBGOAL_THEN `&0 < C` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= &110
                    ==> &0 < ns_pv Fp x eta /\ ns_pv Fp x eta <= M0 / C /\
                        abs(ns_peta Fp x eta) <= M0 / C /\
                        abs(ns_pv U x eta) <= M0 /\ abs(ns_peta U x eta) <= M0`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `m0:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `&0 < C * ns_pv Fp x eta` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_POS_LT] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `abs(C * ns_peta Fp x eta) <= M0` THEN REWRITE_TAC[REAL_ABS_MUL] THEN
      SUBGOAL_THEN `abs C = C` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f K. f real_continuous_on real_interval[&0,&110] /\
                      (!x. &0 <= x /\ x <= &110 ==> abs(f x) <= K / C)
                      ==> C * abs(real_integral (real_interval[&0,&110]) f) <= K * &110`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:real->real`; `&110`; `K / C`] NS_T46P410B_INT_ABS_LE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `C * abs(real_integral (real_interval[&0,&110]) f) <= C * ((K / C) * &110)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
    UNDISCH_TAC `&0 < C` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `M0 <= B /\ &110 * M0 <= B /\ &24200 * M0 <= B /\ &48400 * M0 pow 2 <= B /\
                &24420 * M0 pow 2 <= B /\ M0 / m0 <= B /\ abs(log m0) + abs(log M0) + &20 <= B`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    SUBGOAL_THEN `&0 <= M0 /\ &1 <= &1 + &1 / m0 /\ M0 <= (M0 + &1) pow 2 /\ M0 pow 2 <= (M0 + &1) pow 2 /\
                  M0 / m0 <= (M0 + &1) pow 2 * &1 / m0 /\ &0 <= &1 / m0`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 <= &1 + x`) THEN MATCH_MP_TAC REAL_LE_DIV THEN
        ASM_REAL_ARITH_TAC;
        MP_TAC(SPEC `M0:real` REAL_LE_POW_2) THEN UNDISCH_TAC `&0 < m0` THEN UNDISCH_TAC `m0 <= M0` THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
         [MP_TAC(SPEC `M0:real` REAL_LE_POW_2) THEN UNDISCH_TAC `&0 < m0` THEN UNDISCH_TAC `m0 <= M0` THEN
          REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(M0 + &1) pow 2 <= (M0 + &1) pow 2 * (&1 + &1 / m0) /\
                  (M0 + &1) pow 2 * &1 / m0 <= (M0 + &1) pow 2 * (&1 + &1 / m0) /\
                  &0 <= (M0 + &1) pow 2` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `x * &1 <= x * y ==> x <= x * y`) THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REWRITE_TAC[REAL_LE_POW_2];
        REWRITE_TAC[REAL_ARITH `x * &1 / m = x * (&1 / m)`] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_LE_POW_2]];
      ALL_TAC] THEN
    MP_TAC(SPEC `m0:real` REAL_ABS_POS) THEN MP_TAC(SPEC `M0:real` REAL_ABS_POS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!f K. f real_continuous_on real_interval[&0,&110] /\
                      (!x. &0 <= x /\ x <= &110 ==> abs(f x) <= K / C pow 2)
                      ==> C pow 2 * abs(real_integral (real_interval[&0,&110]) f) <= K * &110`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:real->real`; `&110`; `K / C pow 2`] NS_T46P410B_INT_ABS_LE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `C pow 2 * abs(real_integral (real_interval[&0,&110]) f) <= C pow 2 * ((K / C pow 2) * &110)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
    UNDISCH_TAC `&0 < C` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `M0 / C <= M0 /\ &0 <= M0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `M0 * &1 <= M0 * C ==> M0 <= M0 * C`) THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* log of C E(110) *)
    FIRST_X_ASSUM(MP_TAC o SPEC `&110` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `m0:real`)) (concl th) && can (find_term ((=) `abs(C * ns_peta Fp x eta)`)) (concl th))) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN ANTS_TAC THENL [REAL_ARITH_TAC; STRIP_TAC] THEN
    REWRITE_TAC[ns_profE] THEN
    SUBGOAL_THEN `&1 <= sqrt(&2 * &110) /\ sqrt(&2 * &110) <= &15` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LSQRT THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `C * sqrt(&2 * &110) * ns_pv Fp (&110) eta = sqrt(&2 * &110) * (C * ns_pv Fp (&110) eta)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < C * ns_pv Fp (&110) eta` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `log(sqrt(&2 * &110) * (C * ns_pv Fp (&110) eta)) =
                  log(sqrt(&2 * &110)) + log(C * ns_pv Fp (&110) eta)` SUBST1_TAC THENL
     [MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= log(sqrt(&2 * &110)) /\ log(sqrt(&2 * &110)) <= &15` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
        EXISTS_TAC `sqrt(&2 * &110)` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LOG_LT_X THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `log m0 <= log(C * ns_pv Fp (&110) eta) /\ log(C * ns_pv Fp (&110) eta) <= log M0`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `abs(log m0) + abs(log M0) + &20 <= B` THEN ASM_REAL_ARITH_TAC;
    (* F_eta / F at 110 *)
    FIRST_X_ASSUM(MP_TAC o SPEC `&110` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `m0:real`)) (concl th) && can (find_term ((=) `abs(C * ns_peta Fp x eta)`)) (concl th))) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN ANTS_TAC THENL [REAL_ARITH_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `M0 / m0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_peta Fp (&110) eta / ns_pv Fp (&110) eta =
                  (C * ns_peta Fp (&110) eta) / (C * ns_pv Fp (&110) eta)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < C` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410B_DIV_BOUND THEN ASM_REWRITE_TAC[];
    (* int U *)
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `M0 * &110` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_INT_ABS_LE THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ASM_SIMP_TAC[]];
      ASM_REAL_ARITH_TAC];
    (* int U_eta *)
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `M0 * &110` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_INT_ABS_LE THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ASM_SIMP_TAC[]];
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&220 * M0) * &110` THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `C * abs(real_integral (real_interval[&0,&110]) f)`)) (concl th))) THEN CONJ_TAC THENL
       [REWRITE_TAC[ns_profH] THEN
       REPEAT(FIRST [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD; MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL; MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_POW] THEN TRY CONJ_TAC) THEN
       ASM_REWRITE_TAC[];
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `ns_pv Fp x eta <= M0 / C`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[ns_profH] THEN
        MATCH_MP_TAC(REAL_ARITH `abs(x * ff) <= &110 * (M0 / C) ==> abs(&2 * x * ff) <= (&220 * M0) / C`) THEN
        MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&220 * M0) * &110` THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `C * abs(real_integral (real_interval[&0,&110]) f)`)) (concl th))) THEN CONJ_TAC THENL
       [REWRITE_TAC[ns_profH] THEN
       REPEAT(FIRST [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD; MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL; MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_POW] THEN TRY CONJ_TAC) THEN
       ASM_REWRITE_TAC[];
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `ns_pv Fp x eta <= M0 / C`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC(REAL_ARITH `abs(x * ff) <= &110 * (M0 / C) ==> abs(&2 * x * ff) <= (&220 * M0) / C`) THEN
        MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&220 * M0 pow 2) * &110` THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `C * abs(real_integral (real_interval[&0,&110]) f)`)) (concl th))) THEN CONJ_TAC THENL
       [REWRITE_TAC[ns_profH] THEN
       REPEAT(FIRST [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD; MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL; MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_POW] THEN TRY CONJ_TAC) THEN
       ASM_REWRITE_TAC[];
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `ns_pv Fp x eta <= M0 / C`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[ns_profH] THEN
        MATCH_MP_TAC(REAL_ARITH `abs(u * (x * ff)) <= M0 * (&110 * (M0 / C))
                                 ==> abs(u * &2 * x * ff) <= (&220 * M0 pow 2) / C`) THEN
        MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&440 * M0 pow 2) * &110` THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `C * abs(real_integral (real_interval[&0,&110]) f)`)) (concl th))) THEN CONJ_TAC THENL
       [REWRITE_TAC[ns_profH] THEN
       REPEAT(FIRST [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD; MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL; MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_POW] THEN TRY CONJ_TAC) THEN
       ASM_REWRITE_TAC[];
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `ns_pv Fp x eta <= M0 / C`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[ns_profH] THEN
        MATCH_MP_TAC(REAL_ARITH `abs(ue * (x * ff)) <= M0 * (&110 * (M0 / C)) /\
                                 abs(u * (x * ffe)) <= M0 * (&110 * (M0 / C))
                                 ==> abs(ue * &2 * x * ff + u * &2 * x * ffe) <= (&440 * M0 pow 2) / C`) THEN
        CONJ_TAC THEN MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `real_integral (real_interval[&0,&110])
                    (\x. ns_pv U x eta pow 2 - ns_profE Fp x eta pow 2 / &2) =
                  real_integral (real_interval[&0,&110])
                    (\x. ns_pv U x eta pow 2 - x * ns_pv Fp x eta pow 2)` SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL; ns_profE] THEN
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN REWRITE_TAC[REAL_POW_MUL] THEN
      SUBGOAL_THEN `sqrt(&2 * x) pow 2 = &2 * x` SUBST1_TAC THENL
       [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&111 * M0 pow 2) * &110` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_INT_ABS_LE THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
       [REWRITE_TAC[ns_profH] THEN
       REPEAT(FIRST [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD; MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL; MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_POW] THEN TRY CONJ_TAC) THEN
       ASM_REWRITE_TAC[];
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `ns_pv Fp x eta <= M0 / C`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        SUBGOAL_THEN `abs(ns_pv U x eta pow 2) <= M0 pow 2 /\ abs(x * ns_pv Fp x eta pow 2) <= &110 * M0 pow 2`
        MP_TAC THENL
         [REWRITE_TAC[REAL_POW_2] THEN CONJ_TAC THENL
           [MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[];
            MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
            MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
          REAL_ARITH_TAC]];
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&222 * M0 pow 2) * &110` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_INT_ABS_LE THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
       [REWRITE_TAC[ns_profH] THEN
       REPEAT(FIRST [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD; MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL; MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_POW] THEN TRY CONJ_TAC) THEN
       ASM_REWRITE_TAC[];
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `ns_pv Fp x eta <= M0 / C`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN BETA_TAC THEN
        SUBGOAL_THEN `abs(ns_pv U x eta * ns_peta U x eta) <= M0 * M0 /\
                      abs(x * ns_pv Fp x eta * ns_peta Fp x eta) <= &110 * M0 * M0` MP_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[];
            MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
            MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
          REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC]];
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(M0 pow 2) * &110` THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `C pow 2 * abs(real_integral (real_interval[&0,&110]) f)`)) (concl th))) THEN CONJ_TAC THENL
       [REWRITE_TAC[ns_profH] THEN
       REPEAT(FIRST [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD; MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL; MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_POW] THEN TRY CONJ_TAC) THEN
       ASM_REWRITE_TAC[];
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `ns_pv Fp x eta <= M0 / C`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[REAL_POW_2] THEN
        SUBGOAL_THEN `(M0 * M0) / (C * C) = (M0 / C) * (M0 / C)` SUBST1_TAC THENL
         [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * M0 pow 2) * &110` THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `C pow 2 * abs(real_integral (real_interval[&0,&110]) f)`)) (concl th))) THEN CONJ_TAC THENL
       [REWRITE_TAC[ns_profH] THEN
       REPEAT(FIRST [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD; MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL; MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL;
                     MATCH_MP_TAC REAL_CONTINUOUS_ON_POW] THEN TRY CONJ_TAC) THEN
       ASM_REWRITE_TAC[];
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `ns_pv Fp x eta <= M0 / C`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[REAL_POW_2] THEN
        SUBGOAL_THEN `(&2 * M0 * M0) / (C * C) = &2 * ((M0 / C) * (M0 / C))` SUBST1_TAC THENL
         [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; GSYM REAL_MUL_ASSOC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[GSYM REAL_ABS_MUL] THEN
        MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC]]);;


(* ========================================================================= *)
(* Fragment f23: assembly helpers.                                          *)
(* ========================================================================= *)

let NS_T46P410B_NB_MONO = prove
 (`!h (Pi0:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) X X' eta Mb fm.
     p410b_nb h Pi0 Fn Un X' eta Mb fm /\ X <= X' ==> p410b_nb h Pi0 Fn Un X eta Mb fm`,
  REWRITE_TAC[p410b_nb] THEN MESON_TAC[REAL_LE_TRANS]);;

let NS_T46P410B_CE_MONO = prove
 (`!h (Pi0:real->real) j0 sg Lam (Fp:real^2->real^1) (U:real^2->real^1) Xm dU dU' Q Fmax.
     p410b_ce h Pi0 j0 sg Lam Fp U Xm dU Q Fmax /\ dU <= dU'
     ==> p410b_ce h Pi0 j0 sg Lam Fp U Xm dU' Q Fmax`,
  REWRITE_TAC[p410b_ce] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46P410B_AX_BOUND = prove
 (`!Lam X. &1 < &3 * Lam /\ &0 < X
           ==> &0 <= p410b_lg Lam (p410b_Ax Lam) X /\
               p410b_lg Lam (p410b_Ax Lam) X <= &2 / &5 * abs(log(X * Lam / &4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `Lam:real` NS_T46P410B_AX_PROPS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Lam:real`; `p410b_Ax Lam`] NS_T46P410B_LG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p410b_Ax Lam y = &0`)) (concl th))) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[]];
    STRIP_TAC] THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `p410b_Ax Lam (log (X * Lam / &4))`)) (concl th)
      then REWRITE_TAC[MATCH_MP th (ASSUME `&0 < X`)] else NO_TAC) THEN
  ABBREV_TAC `y = log(X * Lam / &4)` THEN
  ASM_CASES_TAC `y <= log(&3 * Lam)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p410b_Ax Lam y = &0`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(&3 * Lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p410b_Ax Lam (log(&3 * Lam)) = &0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `log(&3 * Lam)` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p410b_Ax Lam y = &0`)) (concl th))) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`p410b_Ax Lam`; `\y. &2 / &5 * p410b_st (y - log (&3 * Lam))`;
                   `log(&3 * Lam)`; `y:real`] NS_T46P410B_MONO_DERIV) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    MP_TAC(ISPECL [`p410b_Ax Lam`; `\y. &2 / &5 * p410b_st (y - log (&3 * Lam))`;
                   `log(&3 * Lam)`; `y:real`; `&2 / &5`] NS_T46P410B_DERIV_BOUND) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let NS_T46P410B_NAT_SET = prove
 (`!h (Pi0:real->real) j0 sg O Lam C (Cf:num list->real) (Phi:real^2->real^1) (u:real^2->real^1)
    e t1 k0 tau.
     &0 < h /\ h < &1 / &100 /\ &0 < sg /\ open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
     smooth_map_on O (lift o Pi0 o drop) /\ &0 < Lam /\ &0 < C /\
     p410_natprof h Pi0 j0 sg Lam C Cf Phi u /\
     (!X eta. &0 <= X /\ Lam * X <= &41 / &10 /\ abs eta <= &1 ==> &0 < ns_pv Phi (Lam * X) eta) /\
     &0 < e /\
     smooth_map_on (ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)) (p410_natF h j0 sg Lam C Phi) /\
     smooth_map_on (ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)) (p410_natU j0 Lam u) /\
     (!w. w IN ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)
          ==> &0 < drop(p410_natF h j0 sg Lam C Phi w)) /\
     (!t. abs t < &1 + e ==> lift t IN O) /\
     &0 < t1 /\ t1 <= &1 / &100 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\
     t1 <= log(&3 * Lam) /\
     &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < &41 / &10 / Lam
     ==> p410b_set h Pi0 t1 k0 tau Lam (p410_Zs h j0 Pi0) (p410_natF h j0 sg Lam C Phi)
           (p410_natU j0 Lam u) e (&41 / &10 / Lam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p410b_set] THEN
  ABBREV_TAC `Bx = ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)` THEN
  SUBGOAL_THEN `ns_bp_box (--e) (&41 / &10 / Lam) (&1 + e) SUBSET Bx` ASSUME_TAC THENL
   [EXPAND_TAC "Bx" THEN REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p410b_H e SUBSET {w:real^2 | lift(w$2) IN O}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; p410b_H; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&1 + e`)) (concl th) && can (find_term ((=) `O:real^1->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `Pi0:real->real`; `O:real^1->bool`] NS_T46P410B_ZS_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`p410_Zs h j0 Pi0`; `O:real^1->bool`] NS_T46P410_LIFT_COMP_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `O:real^1->bool`] NS_T46P410_LIFT_COMP_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `O:real^1->bool`] NS_T46P410B_RDERIV_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`;
                `Cf:num list->real`; `Phi:real^2->real^1`; `u:real^2->real^1`] NS_T46P410B_NAT_T0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`Y:real`; `eta:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`Y / Lam`; `eta:real`] o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ns_pv (Phi:real^2->real^1) (Lam * X) eta`)) (concl th))) THEN
      SUBGOAL_THEN `Lam * Y / Lam = Y` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN REWRITE_TAC[ns_pv]];
    DISCH_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY ASM_REAL_ARITH_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Bx:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Bx:real^2->bool` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `Bx:real^2->bool`)) (concl th) && can (find_term ((=) `drop`)) (concl th))) THEN
    ASM SET_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | lift(w$2) IN O}` THEN
    ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | lift(w$2) IN O}` THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

let NS_T46P410B_COMP_CUNIF = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b dU Q Fmax C fm.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\
     p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) dU Q Fmax /\
     &0 <= dU /\ dU <= &1 / &100 /\ &0 <= Q /\ &0 < C /\ &0 < fm /\
     (!s eta. &0 <= s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> fm <= ns_pv Fn s eta)
     ==> !x eta. &0 <= x /\ x <= &110 /\ abs eta <= &1
                 ==> C * fm * exp(--(&2 / &5 * abs(log(&110 * Lam / &4)))) <=
                     C * ns_pv (p410b_cF t1 k0 Lam Fn) x eta /\
                     C * ns_pv (p410b_cF t1 k0 Lam Fn) x eta <= C * Fmax /\
                     abs(C * ns_peta (p410b_cF t1 k0 Lam Fn) x eta) <= C * Fmax * (Lam / sg + Q) /\
                     abs(ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) x eta) <= &5 /\
                     abs(ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) x eta) <= &5`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`x:real`; `eta:real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o REWRITE_RULE[p410b_ce] o check (fun th ->
    can (find_term ((=) `p410b_ce`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `eta:real`] NS_T46P410B_ETA_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `eta:real`] NS_T46P410B_CHI_ZETA) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Fc = p410b_cF t1 k0 Lam Fn` THEN
  ABBREV_TAC `Uc = p410b_cU t1 k0 tau Lam K Zs Fn Un` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "Fc" THEN REWRITE_TAC[p410b_cF; ns_pv; LIFT_DROP; VECTOR_2] THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPEC `Lam:real` NS_T46P410B_AX_PROPS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `&0 <= p410b_psi t1 k0 Lam x /\
                  p410b_psi t1 k0 Lam x <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `&4 / Lam <= x` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `p410b_psi t1 k0 Lam x = x` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam` THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `x * &1 <= x * y ==> x <= x * y`) THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46P410B_EXP_GE1 THEN MATCH_MP_TAC REAL_LE_ADD THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= x + &1`) THEN MATCH_MP_TAC LOG_POS THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `p410b_lg Lam (p410b_Ax Lam) x <= &2 / &5 * abs(log(&110 * Lam / &4))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `p410b_lg Lam (p410b_Ax Lam) (&110)` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`p410b_lg Lam (p410b_Ax Lam)`; `p410b_axd Lam`; `x:real`; `&110`]
                      NS_T46P410B_MONO_DERIV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`Lam:real`; `&110`] NS_T46P410B_AX_BOUND) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ns_pv] o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `fm:real`)) (concl th))) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC[REAL_EXP_POS_LT];
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs C = C` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_peta Fc x eta = (ns_peta Fc x eta / ns_pv Fc x eta) * ns_pv Fc x eta` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < ns_pv Fc x eta` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs(ns_pv Fc x eta) = ns_pv Fc x eta` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a * b <= c * d ==> a * b <= d * c`) THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `abs(r - Lam * p410_zeta h j0 sg eta) <= Q /\
                             abs(Lam * p410_zeta h j0 sg eta) <= Z0 ==> abs r <= Z0 + Q`) THEN
    ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs Lam = Lam` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `Lam * abs(p410_zeta h j0 sg eta) <= Lam * (&1 / sg)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;


(* ========================================================================= *)
(* Fragment f24: thresholds and glue lemmas for the assembly of B3-B6.      *)
(* ========================================================================= *)

(* The bundle of natural estimates provided by NS_T46P410B_NAT_EST.         *)
let p410b_natest = new_definition
 `p410b_natest h (Pi0:real->real) j0 sg Lam C (Cf:num list->real) (Phi:real^2->real^1) (u:real^2->real^1) M Z <=>
    p410b_nh h j0 sg Lam (p410_natF h j0 sg Lam C Phi) (p410_natU j0 Lam u) (&41 / &10 / Lam)
      (&9 * (M + &1) * Z / Lam) (&5 * (M + &1)) (&21 / &20 * exp(Lam / sg) / C)
      (&5 * exp(Lam / sg) * (Lam / sg + M + &1) / C) /\
    (!X eta. &0 < X /\ X <= &41 / &10 / Lam /\ abs eta <= &1
             ==> &0 < ns_profa (p410_natF h j0 sg Lam C Phi) X eta) /\
    (!X eta. &0 <= X /\ X <= &41 / &10 / Lam /\ abs eta <= &1
             ==> &13 / &5 + &9 / &10 * Lam * ns_Lh h eta * p410_chi h j0 sg eta <=
                 ns_profSq h (p410_natF h j0 sg Lam C Phi) (p410_natU j0 Lam u) X eta /\
                 &1 / &5 <= ns_pv Phi (Lam * X) eta /\
                 exp(--(Lam / sg)) / (&5 * C) <= ns_pv (p410_natF h j0 sg Lam C Phi) X eta /\
                 ns_profa (p410_natF h j0 sg Lam C Phi) X eta <= &12 /\
                 abs(ns_pX (p410_natU j0 Lam u) X eta + p410b_zl h j0 Pi0 eta) <= Cf [1] / Lam /\
                 abs(ns_pX (p410_natU j0 Lam u) X eta) <= &2 * Z /\
                 (Lam * X = &4 /\ &99 / &100 <= p410_chi h j0 sg eta
                  ==> &23 / &10 <= ns_profa (p410_natF h j0 sg Lam C Phi) X eta))`;;

(* The explicit threshold for Lam beyond the Lam1 of NAT_EST.               *)
let p410b_L2 = new_definition
 `p410b_L2 j0 sg dls dl (Cf:num list->real) M Z =
    &400 + &5000 * (abs(Cf []) + abs(Cf [1]) + abs(Cf [2]) + abs(Cf [2;1])) + &4 * abs(Cf [1]) / dls +
    &18 * (M + &1) * Z / j0 + &1800 * (M + &1) * Z + &81000 * (M + &1) * Z / dls +
    &11 * (&324 * (M + &1) pow 2 * Z pow 2 / sg pow 2 + &25 * (M + &1) pow 2 * (&25 + sg pow 2) +
           &90 * (M + &1) pow 2 * Z) * (&1 / dl + &20)`;;

(* The explicit threshold for the amplitude C.                              *)
let p410b_C2 = new_definition
 `p410b_C2 sg dls Lam M Z =
    &1 + &9 * sqrt Lam * exp(Lam / sg) / dls +
    &21 / &20 * exp(Lam / sg) *
      sqrt(&440 * (&1 + Lam / sg + &5 * (M + &1)) / (&9 * (M + &1) * Z / Lam)) +
    &21 / &20 * exp(Lam / sg) * (&5 / dls pow 2) * Z * sqrt Lam +
    &21 / &20 * exp(Lam / sg)`;;

(* The lower bound m0 of C F on [0, 110] (natural bound times the decay of  *)
(* the late X power), the upper bound M0, and the exit bound B.            *)
let p410b_m0 = new_definition
 `p410b_m0 sg Lam = exp(--(Lam / sg)) / &5 * exp(--(&2 / &5 * abs(log(&110 * Lam / &4))))`;;

let p410b_M0 = new_definition
 `p410b_M0 sg Lam M = &21 / &20 * exp(Lam / sg) * (&1 + Lam / sg + &5 * (M + &1)) + &5`;;

let p410b_B = new_definition
 `p410b_B sg Lam M =
    &100000 * (p410b_M0 sg Lam M + &1) pow 2 * (&1 + &1 / p410b_m0 sg Lam) +
    abs(log(p410b_m0 sg Lam)) + abs(log(p410b_M0 sg Lam M)) + &20`;;

(* A positive bound below which A t <= r (used to pick t1 and k0).          *)
let NS_T46P410B_LIN_SMALL = prove
 (`!A r. &0 <= A /\ &0 < r ==> &0 < r / (A + &1) /\ !t. &0 <= t /\ t <= r / (A + &1) ==> A * t <= r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(A + &1) * t` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= t ==> A * t <= (A + &1) * t`) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `&0 < A + &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `t <= r / (A + &1)` THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC]);;

(* The natural estimates restrict to a smaller interval [0, b0].           *)
let NS_T46P410B_NH_MONO = prove
 (`!h j0 sg Lam (Fn:real^2->real^1) (Un:real^2->real^1) b0 b1 dU Q Fmax D1.
     p410b_nh h j0 sg Lam Fn Un b1 dU Q Fmax D1 /\ b0 <= b1
     ==> p410b_nh h j0 sg Lam Fn Un b0 dU Q Fmax D1`,
  REWRITE_TAC[p410b_nh] THEN MESON_TAC[REAL_LE_TRANS]);;

(* The real derivative of Zs as the eta-partial of the profile lift.       *)
let NS_T46P410B_ZS_RDERIV = prove
 (`!h j0 (Pi0:real->real) O eta.
     open O /\ smooth_map_on O (lift o Pi0 o drop) /\ lift eta IN O
     ==> real_derivative (p410_Zs h j0 Pi0) eta =
         ns_peta (\w:real^2. lift(p410_Zs h j0 Pi0 (w$2))) (&0) eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `Pi0:real->real`; `O:real^1->bool`] NS_T46P410B_ZS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p410_Zs h j0 Pi0`; `O:real^1->bool`] NS_T46P410B_RDERIV_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `eta:real` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p410_Zs h j0 Pi0`; `real_derivative (p410_Zs h j0 Pi0) eta`; `vector[&0; eta]:real^2`]
                NS_T46P410B_PD_W2) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_peta; LIFT_DROP]);;

(* ea is small near X0: ea(log(X Lam / 4)) <= c for X <= X0 exp(s0 t1).     *)
let NS_T46P410B_EA_SMALL = prove
 (`!t1 k0 Lam X s0 c.
     &0 < t1 /\ &0 < k0 /\ k0 < &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < s0 /\ s0 <= &1 /\ (!s. s <= s0 ==> p410b_st s <= c) /\
     &4 / Lam < X /\ X <= &4 / Lam * exp(s0 * t1)
     ==> p410b_lg Lam (p410b_ea t1 k0 Lam) X <= c`,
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
  SUBGOAL_THEN `log(X * Lam / &4) <= s0 * t1` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < X * Lam / &4 /\ X * Lam / &4 <= exp(s0 * t1)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NS_T46P410B_XL] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `X <= &4 / Lam * exp(s0 * t1)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s0 * t1 <= t1` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `s0 * t1 <= &1 * t1 ==> s0 * t1 <= t1`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p410b_ea t1 k0 Lam (log(X * Lam / &4)) = (&1 - k0) * p410b_st(log(X * Lam / &4) / t1)`
  SUBST1_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p410b_st(log(X * Lam / &4) / t1) <= c` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ]; ALL_TAC] THEN
  MP_TAC(SPEC `log(X * Lam / &4) / t1` NS_T46P410B_ST_BOUNDS) THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `p410b_st(log(X * Lam / &4) / t1)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= k0 * s ==> (&1 - k0) * s <= s`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC);;

(* X0 <= psi(X) <= X for X >= X0.                                          *)
let NS_T46P410B_PSI_RANGE = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b X.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &4 / Lam <= X
     ==> &4 / Lam <= p410b_psi t1 k0 Lam X /\ p410b_psi t1 k0 Lam X <= X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&4 / Lam <= X`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&0 <= X`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

(* The relaxed cone on the first collar (X0, X0 exp t1] from P1_RELM, with  *)
(* the profile-dependent constants of NATPKG.                               *)
let NS_T46P410B_P1_RANGE = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b Mb fm c d0.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ k0 < &1 /\
     &4 / Lam * exp t1 <= &2 /\ t1 <= d0 /\ &1 <= Mb /\ &0 < fm /\ &0 < c /\
     (!eta. abs eta <= &1 ==> p410b_nb h Pi0 Fn Un (&4 / Lam * exp d0) eta Mb fm) /\
     (!p eta. &4 / Lam <= p /\ p <= &4 / Lam * exp d0 /\ abs eta <= &1
              ==> &0 < ns_profa Fn p eta /\ ns_profa Fn p eta <= Mb /\
                  &2 + &2 * c <= ns_profa Fn p eta + ns_profbs Fn Un p eta pow 2 / ns_profa Fn p eta /\
                  abs(ns_profbs Fn Un p eta / ns_profa Fn p eta) <= Mb) /\
     (&1 + Mb) * (&70 * Mb pow 3 / fm) * t1 <= &1 / &2 /\
     (&1 + Mb) * (&70 * Mb pow 3 / fm) * t1 <= c / &2 /\
     t1 * Mb pow 3 <= c
     ==> !X eta. &4 / Lam < X /\ X <= &4 / Lam * exp t1 /\ abs eta <= &1
                 ==> ns_bp_relm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                       (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
      can (find_term ((=) `p410b_set`)) (concl th))) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam * exp t1 <= &4 / Lam * exp d0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `X:real`]
               NS_T46P410B_PSI_RANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p410b_psi t1 k0 Lam X`; `eta:real`] o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `&2 + &2 * c`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `p410b_nb h Pi0 Fn Un X eta Mb fm` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_NB_MONO THEN EXISTS_TAC `&4 / Lam * exp d0` THEN
    CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`; `Mb:real`; `fm:real`; `c:real`] NS_T46P410B_P1_RELM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;

(* vs > 2 on (X0, X0 exp(s0 t1)] from VS_AN.                               *)
let NS_T46P410B_VS_RANGE = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b Mb fm c d0 s0.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ k0 < &1 /\
     t1 <= d0 /\ &1 <= Mb /\ &0 < fm /\ &0 < c /\ c <= &1 / &2 /\ t1 * Mb pow 3 <= c /\
     &0 < s0 /\ s0 <= &1 /\ (!s. s <= s0 ==> p410b_st s <= c / &5) /\
     (!eta. abs eta <= &1 ==> p410b_nb h Pi0 Fn Un (&4 / Lam * exp d0) eta Mb fm) /\
     (!p eta. &4 / Lam <= p /\ p <= &4 / Lam * exp d0 /\ abs eta <= &1
              ==> &0 < ns_profa Fn p eta /\ ns_profa Fn p eta <= Mb /\
                  &2 + &2 * c <= ns_profa Fn p eta + ns_profbs Fn Un p eta pow 2 / ns_profa Fn p eta /\
                  abs(ns_profbs Fn Un p eta / ns_profa Fn p eta) <= Mb)
     ==> !X eta. &4 / Lam < X /\ X <= &4 / Lam * exp(s0 * t1) /\ abs eta <= &1
                 ==> &2 < ns_profa (p410b_cF t1 k0 Lam Fn) X eta +
                          ns_profbs (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta pow 2 /
                          ns_profa (p410b_cF t1 k0 Lam Fn) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &4 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s0 * t1 <= t1` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `s0 * t1 <= &1 * t1 ==> s0 * t1 <= t1`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam * exp(s0 * t1) <= &4 / Lam * exp t1 /\ &4 / Lam * exp t1 <= &4 / Lam * exp d0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `X:real`]
               NS_T46P410B_PSI_RANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p410b_psi t1 k0 Lam X`; `eta:real`] o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `&2 + &2 * c`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv Fn (p410b_psi t1 k0 Lam X) eta` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p410b_nb`)) (concl th))) THEN
    ASM_REWRITE_TAC[p410b_nb] THEN DISCH_THEN(MP_TAC o SPEC `p410b_psi t1 k0 Lam X`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p410b_lg Lam (p410b_ea t1 k0 Lam) X <= c / &5` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_EA_SMALL THEN EXISTS_TAC `s0:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`; `Mb:real`; `c:real`] NS_T46P410B_VS_AN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;

(* The three cone ranges P1, P3 and P4-P7 cover (X0, 110).                 *)
let NS_T46P410B_RELM_GLUE = prove
 (`!h (Pi0:real->real) t1 tau Lam (Fp:real^2->real^1) (U:real^2->real^1).
     (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp t1 /\ abs eta <= &1
              ==> ns_bp_relm h Fp U (ns_bp_press Pi0 Fp) X eta) /\
     (!X eta. &4 / Lam * exp t1 < X /\ X <= &4 / Lam * exp(t1 + tau) /\ abs eta <= &1
              ==> ns_bp_relm h Fp U (ns_bp_press Pi0 Fp) X eta) /\
     (!X eta. &4 / Lam * exp(t1 + tau) <= X /\ X < &110 /\ abs eta <= &1
              ==> ns_bp_relm h Fp U (ns_bp_press Pi0 Fp) X eta)
     ==> !X eta. &4 / Lam < X /\ X < &110 /\ abs eta <= &1
                 ==> ns_bp_relm h Fp U (ns_bp_press Pi0 Fp) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `X <= &4 / Lam * exp t1` THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `&4 / Lam < X`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `X <= &4 / Lam * exp(t1 + tau)` THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `&4 / Lam * exp t1 < X`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `&4 / Lam * exp(t1 + tau) <= X`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* Assembly of p410_stage2: the first collar of width eps from FACTOR,     *)
(* Xan = X0 exp eps, vs > 2 there, the margin at X0, the axis value and    *)
(* the uniform collar.                                                      *)
let NS_T46P410B_STAGE2_GLUE = prove
 (`!h (Pi0:real->real) j0 t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b Mb fm c d0 s0.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ k0 < &1 /\
     &4 / Lam * exp t1 <= &41 / &10 / Lam /\ &41 / &10 / Lam < &110 /\
     (!eta. abs eta <= &1 ==> ns_pv Un (&0) eta = &4 * eta + j0) /\
     (!X eta. &4 / Lam < X /\ X < &110 /\ abs eta <= &1
              ==> ns_bp_relm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                    (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta) /\
     t1 <= d0 /\ &1 <= Mb /\ &0 < fm /\ &0 < c /\ c <= &1 / &2 /\ t1 * Mb pow 3 <= c /\
     &0 < s0 /\ s0 <= &1 / &2 /\ (!s. s <= s0 ==> p410b_st s <= c / &5) /\
     (!eta. abs eta <= &1 ==> p410b_nb h Pi0 Fn Un (&4 / Lam * exp d0) eta Mb fm) /\
     (!p eta. &4 / Lam <= p /\ p <= &4 / Lam * exp d0 /\ abs eta <= &1
              ==> &0 < ns_profa Fn p eta /\ ns_profa Fn p eta <= Mb /\
                  &2 + &2 * c <= ns_profa Fn p eta + ns_profbs Fn Un p eta pow 2 / ns_profa Fn p eta /\
                  abs(ns_profbs Fn Un p eta / ns_profa Fn p eta) <= Mb) /\
     (!Xan. &0 < Xan /\ Xan < &4 / Lam * exp t1 /\ Lam * Xan <= &41 / &10
            ==> ns_p55_uniform_collar h Xan (p410b_cF t1 k0 Lam Fn)
                  (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)))
     ==> ?Xan. p410_stage2 h Pi0 j0 Lam t1 Xan (p410b_cF t1 k0 Lam Fn)
                 (p410b_cU t1 k0 tau Lam K Zs Fn Un)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t1 /\ &0 < Lam` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
      can (find_term ((=) `p410b_set`)) (concl th))) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam <= &4 / Lam * exp d0` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x * &1 <= x * y ==> x <= x * y`) THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    MP_TAC(SPEC `d0:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!eta. abs eta <= &1
                      ==> &0 < ns_profa Fn (&4 / Lam) eta /\
                          &2 + &2 * c <= ns_profa Fn (&4 / Lam) eta +
                                         ns_profbs Fn Un (&4 / Lam) eta pow 2 / ns_profa Fn (&4 / Lam) eta`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`&4 / Lam`; `eta:real`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&2 + &2 * c`)) (concl th) && can (find_term ((=) `p:real`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < s0 * t1` ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!eta. abs eta <= &1
                      ==> ~(ns_profa Fn (&4 / Lam) eta = &0 /\ ns_profbs Fn Un (&4 / Lam) eta = &0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&2 + &2 * c`)) (concl th) && not(can (find_term ((=) `p:real`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `s0 * t1`]
               NS_T46P410B_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `eps:real` (X_CHOOSE_THEN `ga:real^1->real^1`
    (X_CHOOSE_THEN `Ba:real^2->real^2` (X_CHOOSE_THEN `cf:real` (LABEL_TAC "fac"))))) THEN
  USE_THEN "fac" (fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 3 ths]) THEN
  SUBGOAL_THEN `s0 * t1 < t1` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `s0 * t1 <= (&1 / &2) * t1 /\ &0 < t1 ==> s0 * t1 < t1`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam < &4 / Lam * exp eps /\
                &4 / Lam * exp eps <= &4 / Lam * exp(s0 * t1) /\
                &4 / Lam * exp eps < &4 / Lam * exp t1` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x * &1 < x * y ==> x < x * y`) THEN MATCH_MP_TAC REAL_LT_LMUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_EXP_LT_1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_EXP_MONO_LE; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam * exp eps < &110 /\ &0 < &4 / Lam * exp eps /\
                Lam * (&4 / Lam * exp eps) <= &41 / &10` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `Lam * &41 / &10 / Lam = &41 / &10` (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THENL
       [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `Mb:real`; `fm:real`; `c:real`; `d0:real`; `s0:real`] NS_T46P410B_VS_RANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&4 / Lam * exp eps` o check (fun th ->
    can (find_term ((=) `ns_p55_uniform_collar`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_COMP_X0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `&4 / Lam * exp eps` THEN REWRITE_TAC[p410_stage2] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&4 / Lam * exp(s0 * t1)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ns_profbs (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                             (&4 / Lam) eta`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    FIRST_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&2 + &2 * c`)) (concl th) && not(can (find_term ((=) `p:real`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < c` THEN REAL_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`eps:real`; `ga:real^1->real^1`; `Ba:real^2->real^2`; `cf:real`] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ASM_REWRITE_TAC[]]);;

(* Assembly of p410_exit: the exit form of the fields beyond 12 e (U         *)
(* independent of X, Fp a power of X), positivity, LATE exit clauses and the *)
(* twelve B-bounds from COMP_CUNIF and EXIT_BOUNDS.                          *)
let NS_T46P410B_EXIT_GLUE = prove
 (`!h (Pi0:real->real) j0 sg ep dl t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax C M fm.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\
     p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) dU Q Fmax /\
     &0 <= dU /\ dU <= &1 / &100 /\ &0 <= Q /\ Q <= &5 * (M + &1) /\ &1 <= C /\
     C * Fmax <= &21 / &20 * exp(Lam / sg) /\ exp(--(Lam / sg)) / &5 <= C * fm /\ &0 < fm /\
     (!s eta. &0 <= s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> fm <= ns_pv Fn s eta) /\
     (!eta. abs eta <= &1
            ==> &2 < ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta /\
                ns_bp_Wm h (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta <= --(&27 / &10) /\
                --dl <= --(((&1 / &2 - h) * eta +
                            ns_dd eta * ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta) *
                           ns_peta (p410b_cF t1 k0 Lam Fn) (&110) eta /
                           ns_pv (p410b_cF t1 k0 Lam Fn) (&110) eta) /\
                abs(ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta - &4 * eta) <= ep /\
                abs(ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta - &4) <= ep)
     ==> p410_exit h ep dl (p410b_B sg Lam M) C (p410b_cF t1 k0 Lam Fn)
           (p410b_cU t1 k0 tau Lam K Zs Fn Un)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_EXIT_FROZEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < C` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `tau:real`;
                `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`; `C:real`; `fm:real`]
               NS_T46P410B_COMP_CUNIF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `&0 <= Lam / sg /\ &0 <= &5 * (M + &1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < p410b_m0 sg Lam /\ p410b_m0 sg Lam <= &1 / &5` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[p410b_m0] THEN
    SUBGOAL_THEN `exp(--(Lam / sg)) <= &1 /\ exp(--(&2 / &5 * abs(log(&110 * Lam / &4)))) <= &1`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN
      MP_TAC(SPEC `log(&110 * Lam / &4)` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `--(Lam / sg)` REAL_EXP_POS_LT) THEN
    MP_TAC(SPEC `--(&2 / &5 * abs(log(&110 * Lam / &4)))` REAL_EXP_POS_LT) THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `x / &5 * y <= (&1 / &5) * &1 ==> x / &5 * y <= &1 / &5`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410b_m0 sg Lam <= C * fm * exp(--(&2 / &5 * abs(log(&110 * Lam / &4))))` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_m0; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `C * Fmax * (Lam / sg + Q) <= p410b_M0 sg Lam M /\ C * Fmax <= p410b_M0 sg Lam M /\
                &5 <= p410b_M0 sg Lam M` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(C * Fmax) * (Lam / sg + Q) <= (&21 / &20 * exp(Lam / sg)) * (Lam / sg + Q)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `exp(Lam / sg) * Q <= exp(Lam / sg) * (&5 * (M + &1))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= exp(Lam / sg) * (Lam / sg) /\ &0 <= exp(Lam / sg) * (&5 * (M + &1)) /\
                  &0 < exp(Lam / sg)` MP_TAC THENL
     [REWRITE_TAC[REAL_EXP_POS_LT] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      ALL_TAC] THEN
    REWRITE_TAC[p410b_M0] THEN UNDISCH_TAC `C * Fmax <= &21 / &20 * exp(Lam / sg)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &12 * exp(&1) /\ &12 * exp(&1) < &110` STRIP_ASSUME_TAC THENL
   [MP_TAC E_APPROX_32 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv (p410b_cF t1 k0 Lam Fn) X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p410b_H e`)) (concl th) &&
      can (find_term ((=) `drop(p410b_cF t1 k0 Lam Fn w)`)) (concl th))) THEN
    REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p410_exit] THEN MAP_EVERY EXISTS_TAC [`p410b_H e`; `&12 * exp(&1)`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `--(&27 / &10)`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  SUBGOAL_THEN `vector[&110; eta]:real^2 IN p410b_H e` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p410b_m0 sg Lam <= p410b_M0 sg Lam M` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 <= x /\ x <= &110
        ==> p410b_m0 sg Lam <= C * ns_pv (p410b_cF t1 k0 Lam Fn) x eta /\
            C * ns_pv (p410b_cF t1 k0 Lam Fn) x eta <= p410b_M0 sg Lam M /\
            abs(C * ns_peta (p410b_cF t1 k0 Lam Fn) x eta) <= p410b_M0 sg Lam M /\
            abs(ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) x eta) <= p410b_M0 sg Lam M /\
            abs(ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) x eta) <= p410b_M0 sg Lam M`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `C * Fmax * (Lam / sg + Q)`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p410b_H e`; `p410b_cF t1 k0 Lam Fn`; `p410b_cU t1 k0 tau Lam K Zs Fn Un`; `C:real`;
                `p410b_m0 sg Lam`; `p410b_M0 sg Lam M`; `eta:real`] NS_T46P410B_EXIT_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN REWRITE_TAC[p410b_B] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* Fragment f25: the assembly and the theorem NS_T46P410_B3B6.              *)
(* ========================================================================= *)

(* The closeness dU = 2 dUn of the composite profile meets the LATE        *)
(* requirements once Lam >= p410b_L2.                                       *)
let NS_T46P410B_DU_ARITH = prove
 (`!j0 sg dls dl M Z Lam dUn Q K2.
     &0 < j0 /\ &0 < sg /\ &0 < dls /\ &0 < dl /\ &1 <= M /\ &1 <= Z /\ &0 < Lam /\
     &9 * (M + &1) * Z / Lam = dUn /\ &5 * (M + &1) = Q /\
     &324 * (M + &1) pow 2 * Z pow 2 / sg pow 2 + &25 * (M + &1) pow 2 * (&25 + sg pow 2) +
     &90 * (M + &1) pow 2 * Z = K2 /\ &0 <= K2 /\
     &18 * (M + &1) * Z / j0 <= Lam /\ &1800 * (M + &1) * Z <= Lam /\
     &81000 * (M + &1) * Z / dls <= Lam /\ &11 * K2 * (&1 / dl + &20) <= Lam
     ==> &2 * dUn <= j0 /\ &2 * dUn <= &1 / &100 /\ &45 * (&2 * dUn) <= dls / &100 /\
         &11 * (Lam * (&2 * dUn) pow 2 / sg pow 2 + Q pow 2 * (&25 + sg pow 2) / Lam + (&2 * dUn) * Q)
         <= min dl (&1 / &20)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 * dUn = (&18 * (M + &1) * Z) / Lam` ASSUME_TAC THENL
   [EXPAND_TAC "dUn" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&18 * (M + &1) * Z <= Lam * j0 /\ &81000 * (M + &1) * Z <= Lam * dls` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `&18 * (M + &1) * Z / j0 <= Lam` THEN
      REWRITE_TAC[REAL_ARITH `&18 * a * b / c = (&18 * a * b) / c`] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ];
      UNDISCH_TAC `&81000 * (M + &1) * Z / dls <= Lam` THEN
      REWRITE_TAC[REAL_ARITH `&81000 * a * b / c = (&81000 * a * b) / c`] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[REAL_ARITH `&45 * x / l = (&45 * x) / l`] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Lam * (&2 * dUn) pow 2 / sg pow 2 + Q pow 2 * (&25 + sg pow 2) / Lam + (&2 * dUn) * Q =
                K2 / Lam` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Q" THEN EXPAND_TAC "K2" THEN
    MAP_EVERY UNDISCH_TAC [`&0 < Lam`; `&0 < sg`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_MIN] THEN
  SUBGOAL_THEN `&11 * K2 * (&1 / dl) <= Lam /\ &220 * K2 <= Lam` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= K2 * (&1 / dl)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POS]; ALL_TAC] THEN
    UNDISCH_TAC `&11 * K2 * (&1 / dl + &20) <= Lam` THEN UNDISCH_TAC `&0 <= K2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&11 * k / l = (&11 * k) / l`] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `&11 * K2 = (&11 * K2 * (&1 / dl)) * dl` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < dl` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x * dl <= Lam * dl ==> x * dl <= dl * Lam`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_REAL_ARITH_TAC]);;

(* The assembly for one natural pair (Fn, Un): choice of s0, ep0 (P3), t1,  *)
(* tau and k0, then CE, LATE, P3, P1, the glue lemmas.                      *)
let NS_T46P410B_ASSEMBLE = prove
 (`!h (Pi0:real->real) j0 sg dls ep dl Lam C M Z (Fn:real^2->real^1) (Un:real^2->real^1) e
    dUn dU Q Fmax D1 K Mb fmb cm d0.
     &0 < h /\ h < &1 / &100 /\ &0 < j0 /\ j0 <= &1 / &20 /\ &2 * j0 <= ep /\
     &0 < dl /\ &0 < sg /\ &0 < dls /\ &400 <= Lam /\ &1 <= C /\ &0 <= Z /\
     &5 / dls pow 2 = K /\
     &0 < dUn /\ &2 * dUn <= dU /\ dU <= j0 /\ dU <= &1 / &100 /\ &45 * dU <= dls / &100 /\
     &11 * (Lam * dU pow 2 / sg pow 2 + Q pow 2 * (&25 + sg pow 2) / Lam + dU * Q) <= min dl (&1 / &20) /\
     &0 <= Q /\ Q <= &5 * (M + &1) /\ &0 < Fmax /\ Fmax <= &1 /\
     C * Fmax <= &21 / &20 * exp(Lam / sg) /\ K * Z * Fmax * sqrt Lam <= &1 /\
     &220 * Fmax pow 2 * (&1 + Lam / sg + Q) <= dUn / &2 /\ &0 <= D1 /\
     (!eta. abs eta <= &1
            ==> abs(p410_Zs h j0 Pi0 eta) <= Z /\ abs(real_derivative (p410_Zs h j0 Pi0) eta) <= Z) /\
     (!eta. abs eta <= &1 /\ abs(p410_Zs h j0 Pi0 eta) <= dls ==> &99 / &100 < p410_chi h j0 sg eta) /\
     p410b_nh h j0 sg Lam Fn Un (&41 / &10 / Lam) dUn Q Fmax D1 /\
     (!X eta. &0 < X /\ X <= &41 / &10 / Lam /\ abs eta <= &1 ==> &0 < ns_profa Fn X eta) /\
     (!eta. abs eta <= &1 /\ &99 / &100 <= p410_chi h j0 sg eta
            ==> &23 / &10 <= ns_profa Fn (&4 / Lam) eta) /\
     (!X eta. &0 <= X /\ X <= &41 / &10 / Lam /\ abs eta <= &1
              ==> exp(--(Lam / sg)) / (&5 * C) <= ns_pv Fn X eta) /\
     (!eta. abs eta <= &1 ==> ns_pv Un (&0) eta = &4 * eta + j0) /\
     &1 <= Mb /\ &0 < fmb /\ &0 < cm /\ cm <= &1 / &20 /\ &0 < d0 /\
     &4 / Lam * exp d0 <= &41 / &10 / Lam /\
     (!eta. abs eta <= &1 ==> p410b_nb h Pi0 Fn Un (&4 / Lam * exp d0) eta Mb fmb) /\
     (!p q eta. &4 / Lam <= p /\ p <= q /\ q <= &4 / Lam * exp d0 /\ abs eta <= &1
                ==> abs(ns_pv Fn q eta - ns_pv Fn p eta) <= Mb * (q - p) /\
                    abs(ns_profa Fn q eta - ns_profa Fn p eta) <= Mb * (q - p) /\
                    abs(q * ns_pX Un q eta - p * ns_pX Un p eta) <= Mb * (q - p)) /\
     (!p eta. &4 / Lam <= p /\ p <= &4 / Lam * exp d0 /\ abs eta <= &1
              ==> &0 < ns_profa Fn p eta /\ ns_profa Fn p eta <= Mb /\
                  &2 + &2 * cm <= ns_profa Fn p eta + ns_profbs Fn Un p eta pow 2 / ns_profa Fn p eta /\
                  abs(ns_profbs Fn Un p eta / ns_profa Fn p eta) <= Mb) /\
     (!t1 k0 tau. &0 < t1 /\ t1 <= &1 / &100 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\
                  &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < &41 / &10 / Lam
                  ==> p410b_set h Pi0 t1 k0 tau Lam (p410_Zs h j0 Pi0) Fn Un e (&41 / &10 / Lam)) /\
     (!t1 k0 tau Xan. &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ t1 <= log(&3 * Lam) /\
                      &0 < Xan /\ Xan < &4 / Lam * exp t1 /\ Lam * Xan <= &41 / &10
                      ==> ns_p55_uniform_collar h Xan (p410b_cF t1 k0 Lam Fn)
                            (p410b_cU t1 k0 tau Lam K (p410_Zs h j0 Pi0) Fn Un)
                            (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)))
     ==> ?t1 Xan (Fp:real^2->real^1) (U:real^2->real^1).
           p410_stage2 h Pi0 j0 Lam t1 Xan Fp U /\ p410_exit h ep dl (p410b_B sg Lam M) C Fp U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam /\ &4 <= Lam /\ &1 < &3 * Lam /\ &0 < &4 / Lam /\ &41 / &10 / Lam <= &2 /\
                &41 / &10 / Lam < &110 /\ &0 < K /\ &0 <= K /\ &0 <= dU /\ cm <= &1 / &2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < K` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th = `&5 / dls pow 2 = K`)) THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &4`; REAL_LE_LDIV_EQ; REAL_LT_LDIV_EQ; REAL_LT_IMP_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= log(&3 * Lam)` ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(&1) <= &3 * Lam` ASSUME_TAC THENL
     [MP_TAC E_APPROX_32 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  (* the smooth-step threshold and the P3 constant *)
  MP_TAC(SPEC `cm / &5` NS_T46P410B_ST_SMALL) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `Lam:real`; `K:real`; `Mb:real`;
                `fmb:real`; `cm:real`; `dU:real`; `Q:real`; `Fmax:real`; `Z:real`] NS_T46P410B_P3) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ep0:real` STRIP_ASSUME_TAC) THEN
  (* t1 *)
  MP_TAC(SPECL [`(&1 + Mb) * (&70 * Mb pow 3 / fmb)`; `min (&1 / &2) (cm / &2)`] NS_T46P410B_LIN_SMALL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
     [REPEAT(FIRST [MATCH_MP_TAC REAL_LE_ADD; MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_DIV;
                     MATCH_MP_TAC REAL_POW_LE] THEN TRY CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ls1"))] THEN
  MP_TAC(SPECL [`Mb pow 3`; `cm:real`] NS_T46P410B_LIN_SMALL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ls2"))] THEN
  ABBREV_TAC `t1 = min (&1 / &100) (min ep0 (min (d0 / &2)
                    (min (min (&1 / &2) (cm / &2) / ((&1 + Mb) * (&70 * Mb pow 3 / fmb) + &1))
                         (cm / (Mb pow 3 + &1)))))` THEN
  SUBGOAL_THEN `&0 < t1 /\ t1 <= &1 / &100 /\ t1 <= ep0 /\ t1 <= d0 / &2 /\
                t1 <= min (&1 / &2) (cm / &2) / ((&1 + Mb) * (&70 * Mb pow 3 / fmb) + &1) /\
                t1 <= cm / (Mb pow 3 + &1)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t1" THEN REWRITE_TAC[REAL_LT_MIN] THEN
    REPEAT CONJ_TAC THEN TRY REAL_ARITH_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + Mb) * (&70 * Mb pow 3 / fmb) * t1 <= &1 / &2 /\
                (&1 + Mb) * (&70 * Mb pow 3 / fmb) * t1 <= cm / &2 /\ t1 * Mb pow 3 <= cm`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ls1" (MP_TAC o SPEC `t1:real`) THEN ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    USE_THEN "ls2" (MP_TAC o SPEC `t1:real`) THEN ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* tau *)
  ABBREV_TAC `tau = min ep0 (d0 / &2)` THEN
  SUBGOAL_THEN `&0 < tau /\ tau <= ep0 /\ tau <= d0 / &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tau" THEN REWRITE_TAC[REAL_LT_MIN] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < ep0`; `&0 < d0`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* k0 *)
  MP_TAC(SPECL [`(log(&3 * Lam) + &2) *
                 (dUn + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q)))`;
                `dUn / &2`] NS_T46P410B_LIN_SMALL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(FIRST [MATCH_MP_TAC REAL_LE_ADD; MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_DIV;
                  MATCH_MP_TAC REAL_POW_LE] THEN TRY CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ls3"))] THEN
  MP_TAC(SPECL [`log(&3 * Lam) + &1`; `d0 / &4`] NS_T46P410B_LIN_SMALL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ls4"))] THEN
  ABBREV_TAC `k0 = min (&1 / &1000) (min ep0
                    (min (dUn / &2 / ((log(&3 * Lam) + &2) *
                           (dUn + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q))) + &1))
                         (d0 / &4 / ((log(&3 * Lam) + &1) + &1))))` THEN
  SUBGOAL_THEN `&0 < k0 /\ k0 <= &1 / &1000 /\ k0 <= ep0 /\
                k0 <= dUn / &2 / ((log(&3 * Lam) + &2) *
                       (dUn + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q))) + &1) /\
                k0 <= d0 / &4 / ((log(&3 * Lam) + &1) + &1)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k0" THEN REWRITE_TAC[REAL_LT_MIN] THEN
    REPEAT CONJ_TAC THEN TRY REAL_ARITH_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((log(&3 * Lam) + &2) *
                 (dUn + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q)))) * k0 <= dUn / &2 /\
                (log(&3 * Lam) + &1) * k0 <= d0 / &4` STRIP_ASSUME_TAC THENL
   [USE_THEN "ls3" (MP_TAC o SPEC `k0:real`) THEN ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    USE_THEN "ls4" (MP_TAC o SPEC `k0:real`) THEN ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* derived parameter facts *)
  SUBGOAL_THEN `&0 < C /\ k0 < &1 /\ &0 <= k0 /\ k0 <= &1 /\ t1 <= log(&3 * Lam) /\ t1 <= d0 /\
                t1 + k0 * (log(&3 * Lam) + &1) < d0 /\ t1 + tau <= d0 /\ Fmax <= Mb`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&1 <= C`; `&0 < k0`; `k0 <= &1 / &1000`; `t1 <= &1 / &100`;
                           `&1 <= log(&3 * Lam)`; `t1 <= d0 / &2`; `tau <= d0 / &2`;
                           `(log(&3 * Lam) + &1) * k0 <= d0 / &4`; `&0 < d0`; `Fmax <= &1`; `&1 <= Mb`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < &4 / Lam * exp d0 /\
                &4 / Lam * exp(t1 + tau) <= &4 / Lam * exp d0 /\
                &4 / Lam * exp t1 <= &4 / Lam * exp d0` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LT];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_EXP_MONO_LE; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_EXP_MONO_LE; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < &41 / &10 / Lam /\
                &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) <= &41 / &10 / Lam /\
                &4 / Lam * exp t1 <= &41 / &10 / Lam /\ &4 / Lam * exp t1 <= &2 /\
                &4 / Lam * exp(t1 + tau) <= &4` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < &4 / Lam * exp d0`;
                           `&4 / Lam * exp(t1 + tau) <= &4 / Lam * exp d0`;
                           `&4 / Lam * exp t1 <= &4 / Lam * exp d0`;
                           `&4 / Lam * exp d0 <= &41 / &10 / Lam`; `&41 / &10 / Lam <= &2`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the construction setting *)
  FIRST_X_ASSUM(MP_TAC o SPECL [`t1:real`; `k0:real`; `tau:real`] o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `p410b_set`)) (concl th) &&
    can (find_term ((=) `&41 / &10 / Lam`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* natural facts on the reparametrised range *)
  SUBGOAL_THEN `p410b_nh h j0 sg Lam Fn Un (&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))) dUn Q Fmax D1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_NH_MONO THEN EXISTS_TAC `&41 / &10 / Lam` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!eta. abs eta <= &1 ==> abs(p410_Zs h j0 Pi0 eta) <= Z` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `real_derivative (p410_Zs h j0 Pi0)`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!s eta. &0 <= s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
                         ==> ns_profa Fn s eta <= &11 * p410_chi h j0 sg eta + &1 / &100) /\
                (!s eta. &0 < s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
                         ==> &0 < ns_profa Fn s eta) /\
                (!s eta. &0 <= s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
                         ==> exp(--(Lam / sg)) / (&5 * C) <= ns_pv Fn s eta)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`s:real`; `eta:real`] THEN STRIP_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`s:real`; `eta:real`] o REWRITE_RULE[p410b_nh] o check (fun th ->
        can (find_term ((=) `p410b_nh`)) (concl th) && can (find_term ((=) `&41 / &10 / Lam`)) (concl th))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))` THEN ASM_REWRITE_TAC[];
        DISCH_THEN(fun th -> REWRITE_TAC[th])];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `&0 < ns_profa Fn X eta`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `exp(--(Lam / sg)) / (&5 * C)`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!eta. abs eta <= &1 ==> p410b_nb h Pi0 Fn Un (&4 / Lam * exp(t1 + tau)) eta Mb fmb) /\
    (!p q eta. &4 / Lam <= p /\ p <= q /\ q <= &4 / Lam * exp(t1 + tau) /\ abs eta <= &1
               ==> abs(ns_pv Fn q eta - ns_pv Fn p eta) <= Mb * (q - p) /\
                   abs(ns_profa Fn q eta - ns_profa Fn p eta) <= Mb * (q - p) /\
                   abs(q * ns_pX Un q eta - p * ns_pX Un p eta) <= Mb * (q - p)) /\
    (!p eta. &4 / Lam <= p /\ p <= &4 / Lam * exp(t1 + tau) /\ abs eta <= &1
             ==> &0 < ns_profa Fn p eta /\
                 &2 + &2 * cm <= ns_profa Fn p eta + ns_profbs Fn Un p eta pow 2 / ns_profa Fn p eta /\
                 abs(ns_profbs Fn Un p eta / ns_profa Fn p eta) <= Mb)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46P410B_NB_MONO THEN
      EXISTS_TAC `&4 / Lam * exp d0` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `p410b_nb`)) (concl th))) THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`p:real`; `q:real`; `eta:real`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `Mb * (q - p)`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`p:real`; `eta:real`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`p:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
        fst(dest_forall(concl th)) = `p:real` &&
        can (find_term ((=) `&2 + &2 * cm`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  (* closeness of the composite profile *)
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `tau:real`;
                `Lam:real`; `K:real`; `p410_Zs h j0 Pi0`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                `e:real`; `&41 / &10 / Lam`; `dUn:real`; `Q:real`; `Fmax:real`; `D1:real`; `Z:real`]
               NS_T46P410B_CE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn)
                  (p410b_cU t1 k0 tau Lam K (p410_Zs h j0 Pi0) Fn Un) (&110) dU Q Fmax` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_CE_MONO THEN
    EXISTS_TAC `dUn + k0 * (log(&3 * Lam) + &2) *
                      (dUn + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q))) +
                &220 * Fmax pow 2 * (&1 + Lam / sg + Q)` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`((log(&3 * Lam) + &2) *
        (dUn + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q)))) * k0 <= dUn / &2`;
      `&220 * Fmax pow 2 * (&1 + Lam / sg + Q) <= dUn / &2`; `&2 * dUn <= dU`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the late phases *)
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `dls:real`; `ep:real`; `dl:real`;
                `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `p410_Zs h j0 Pi0`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `&41 / &10 / Lam`; `dU:real`; `Q:real`;
                `Fmax:real`; `Z:real`] NS_T46P410B_LATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!X eta. &4 / Lam <= X /\ X <= &4 / Lam * exp(t1 + tau) /\ abs eta <= &1
            ==> &2 + cm <=
                ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K (p410_Zs h j0 Pi0) Fn Un) X eta +
                K * p410_Zs h j0 Pi0 eta *
                ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K (p410_Zs h j0 Pi0) Fn Un)
                  (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta / ns_Lh h eta`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&11 / &5 <= x /\ cm <= &1 / &20 ==> &2 + cm <= x`) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&11 / &5`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the theta-transition *)
  FIRST_X_ASSUM(MP_TAC o SPECL [`t1:real`; `k0:real`; `tau:real`; `p410_Zs h j0 Pi0`; `Fn:real^2->real^1`;
                                `Un:real^2->real^1`; `e:real`; `&41 / &10 / Lam`] o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `p410b_set`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the first collar *)
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `p410_Zs h j0 Pi0`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `&41 / &10 / Lam`;
                `Mb:real`; `fmb:real`; `cm:real`; `d0:real`] NS_T46P410B_P1_RANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `t1:real`; `tau:real`; `Lam:real`; `p410b_cF t1 k0 Lam Fn`;
                 `p410b_cU t1 k0 tau Lam K (p410_Zs h j0 Pi0) Fn Un`] NS_T46P410B_RELM_GLUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `!Xan. &0 < Xan /\ Xan < &4 / Lam * exp t1 /\ Lam * Xan <= &41 / &10
                      ==> ns_p55_uniform_collar h Xan (p410b_cF t1 k0 Lam Fn)
                            (p410b_cU t1 k0 tau Lam K (p410_Zs h j0 Pi0) Fn Un)
                            (p410_press Pi0 (p410b_cF t1 k0 Lam Fn))` ASSUME_TAC THENL
   [X_GEN_TAC `Xan:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ns_p55_uniform_collar`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `K:real`; `p410_Zs h j0 Pi0`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`;
                `&41 / &10 / Lam`; `Mb:real`; `fmb:real`; `cm:real`; `d0:real`; `s0:real`]
               NS_T46P410B_STAGE2_GLUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `Xan:real`)] THEN
  (* the exit data *)
  SUBGOAL_THEN `&0 < exp(--(Lam / sg)) / (&5 * C) /\
                exp(--(Lam / sg)) / &5 <= C * exp(--(Lam / sg)) / (&5 * C)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < C` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `ep:real`; `dl:real`; `t1:real`;
                `k0:real`; `tau:real`; `Lam:real`; `K:real`; `p410_Zs h j0 Pi0`; `Fn:real^2->real^1`;
                `Un:real^2->real^1`; `e:real`; `&41 / &10 / Lam`; `dU:real`; `Q:real`; `Fmax:real`;
                `C:real`; `M:real`; `exp(--(Lam / sg)) / (&5 * C)`] NS_T46P410B_EXIT_GLUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`t1:real`; `Xan:real`; `p410b_cF t1 k0 Lam Fn`;
                        `p410b_cU t1 k0 tau Lam K (p410_Zs h j0 Pi0) Fn Un`] THEN
  ASM_REWRITE_TAC[]);;

(* One natural profile at (Lam, C) above the thresholds: NATPKG, the facts  *)
(* required by ASSEMBLE, the setting NAT_SET and the collar COLLAR_CONN.    *)
let NS_T46P410B_PROFILE = prove
 (`!h (Pi0:real->real) j0 sg dls (Cf:num list->real) ep dl O M Z Lam C (Phi:real^2->real^1) (u:real^2->real^1).
     &0 < h /\ h < &1 / &100 /\ &0 < j0 /\ j0 <= &1 / &20 /\ &2 * j0 <= ep /\
     &0 < dl /\ &0 < sg /\ &0 < dls /\
     open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pi0 o drop) /\
     (?Om G. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\ G holomorphic_on Om /\
             (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(Pi0 eta))) /\
     (!eta. abs eta <= &1 /\ abs(p410_Zs h j0 Pi0 eta) <= dls ==> &99 / &100 < p410_chi h j0 sg eta) /\
     &1 <= M /\ &1 <= Z /\
     (!eta. abs eta <= &1
            ==> abs(p410_Zs h j0 Pi0 eta) <= Z /\ abs(p410b_zl h j0 Pi0 eta) <= Z /\
                abs(Pi0 eta) <= Z /\ abs(real_derivative Pi0 eta) <= Z /\
                abs(ns_peta (\w:real^2. lift(p410_Zs h j0 Pi0 (w$2))) (&0) eta) <= Z) /\
     p410b_L2 j0 sg dls dl Cf M Z <= Lam /\ p410b_C2 sg dls Lam M Z <= C /\
     p410_natprof h Pi0 j0 sg Lam C Cf Phi u /\
     p410b_natest h Pi0 j0 sg Lam C Cf Phi u M Z
     ==> ?t1 Xan (Fp:real^2->real^1) (U:real^2->real^1).
           p410_stage2 h Pi0 j0 Lam t1 Xan Fp U /\ p410_exit h ep dl (p410b_B sg Lam M) C Fp U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* numeric consequences of the thresholds *)
  ABBREV_TAC `K2 = &324 * (M + &1) pow 2 * Z pow 2 / sg pow 2 + &25 * (M + &1) pow 2 * (&25 + sg pow 2) +
                   &90 * (M + &1) pow 2 * Z` THEN
  SUBGOAL_THEN `&0 <= K2` ASSUME_TAC THENL
   [EXPAND_TAC "K2" THEN
    REPEAT(FIRST [MATCH_MP_TAC REAL_LE_ADD; MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_DIV;
                  MATCH_MP_TAC REAL_POW_LE] THEN TRY CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&400 <= Lam /\
                &5000 * (abs(Cf []) + abs(Cf [1]) + abs(Cf [2]) + abs(Cf [2;1])) <= Lam /\
                &4 * abs(Cf [1]) / dls <= Lam /\ &18 * (M + &1) * Z / j0 <= Lam /\
                &1800 * (M + &1) * Z <= Lam /\ &81000 * (M + &1) * Z / dls <= Lam /\
                &11 * K2 * (&1 / dl + &20) <= Lam` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p410b_L2 j0 sg dls dl Cf M Z <= Lam` THEN REWRITE_TAC[p410b_L2] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= &5000 * (abs(Cf []) + abs(Cf [1]) + abs(Cf [2]) + abs(Cf [2;1])) /\
                  &0 <= &4 * abs(Cf [1]) / dls /\ &0 <= &18 * (M + &1) * Z / j0 /\
                  &0 <= &1800 * (M + &1) * Z /\ &0 <= &81000 * (M + &1) * Z / dls /\
                  &0 <= &11 * K2 * (&1 / dl + &20)` MP_TAC THENL
     [REPEAT CONJ_TAC THEN
      REPEAT(FIRST [MATCH_MP_TAC REAL_LE_ADD; MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_DIV] THEN
             TRY CONJ_TAC) THEN
      TRY(REWRITE_TAC[REAL_ABS_POS] THEN NO_TAC) THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `dUn = &9 * (M + &1) * Z / Lam` THEN
  ABBREV_TAC `Q = &5 * (M + &1)` THEN
  ABBREV_TAC `Fmax = &21 / &20 * exp(Lam / sg) / C` THEN
  ABBREV_TAC `K = &5 / dls pow 2` THEN
  SUBGOAL_THEN `&0 < Lam /\ &1 < &3 * Lam /\ &0 < dUn /\ &0 <= Q /\ &0 < K /\ &0 < exp(Lam / sg)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_POS_LT] THEN MAP_EVERY EXPAND_TAC ["dUn"; "Q"; "K"] THEN
    REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    REPEAT(FIRST [MATCH_MP_TAC REAL_LT_MUL; MATCH_MP_TAC REAL_LT_DIV; MATCH_MP_TAC REAL_POW_LT] THEN
           TRY CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= C /\ &9 * sqrt Lam * exp(Lam / sg) / dls <= C /\
                &21 / &20 * exp(Lam / sg) * sqrt(&440 * (&1 + Lam / sg + Q) / dUn) <= C /\
                &21 / &20 * exp(Lam / sg) * K * Z * sqrt Lam <= C /\
                &21 / &20 * exp(Lam / sg) <= C` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p410b_C2 sg dls Lam M Z <= C` THEN REWRITE_TAC[p410b_C2] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= &9 * sqrt Lam * exp(Lam / sg) / dls /\
                  &0 <= &21 / &20 * exp(Lam / sg) * sqrt(&440 * (&1 + Lam / sg + Q) / dUn) /\
                  &0 <= &21 / &20 * exp(Lam / sg) * K * Z * sqrt Lam /\
                  &0 <= &21 / &20 * exp(Lam / sg)` MP_TAC THENL
     [SUBGOAL_THEN `&0 <= sqrt Lam /\ &0 <= sqrt(&440 * (&1 + Lam / sg + Q) / dUn)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LE THENL
         [ASM_REAL_ARITH_TAC;
          REPEAT(FIRST [MATCH_MP_TAC REAL_LE_ADD; MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_DIV] THEN
                 TRY CONJ_TAC) THEN
          ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THEN
      REPEAT(FIRST [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_DIV] THEN TRY CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < C` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Fmax` ASSUME_TAC THENL
   [EXPAND_TAC "Fmax" THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. &21 / &20 * exp(Lam / sg) * y <= C ==> Fmax * y <= &1` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "Fmax" THEN
    SUBGOAL_THEN `(&21 / &20 * exp(Lam / sg) / C) * y = (&21 / &20 * exp(Lam / sg) * y) / C` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < C` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Fmax <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `Fmax * &1 <= &1 ==> Fmax <= &1`) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `K * Z * Fmax * sqrt Lam <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `Fmax * (K * Z * sqrt Lam) <= &1 ==> K * Z * Fmax * sqrt Lam <= &1`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&220 * Fmax pow 2 * (&1 + Lam / sg + Q) <= dUn / &2` ASSUME_TAC THENL
   [ABBREV_TAC `BB = &1 + Lam / sg + Q` THEN
    SUBGOAL_THEN `&0 < BB` ASSUME_TAC THENL
     [EXPAND_TAC "BB" THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 <= q ==> &0 < &1 + x + q`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `A = &440 * BB / dUn` THEN
    SUBGOAL_THEN `&0 < A` ASSUME_TAC THENL
     [EXPAND_TAC "A" THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `sqrt A pow 2 = A /\ &0 <= sqrt A` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POW_2; SQRT_POS_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `Fmax * sqrt A <= &1` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `Fmax pow 2 * A <= &1` ASSUME_TAC THENL
     [SUBGOAL_THEN `Fmax pow 2 * A = (Fmax * sqrt A) pow 2` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_POW_MUL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `x pow 2 <= &1 pow 2 ==> x pow 2 <= &1`) THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `&220 * Fmax pow 2 * BB = (Fmax pow 2 * A) * (dUn / &2)` SUBST1_TAC THENL
     [REWRITE_TAC[SYM(ASSUME `&440 * BB / dUn = A`)] THEN UNDISCH_TAC `&0 < dUn` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x * y <= &1 * y ==> x * y <= y`) THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the natural bundle *)
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_natest] o check (fun th ->
    can (find_term ((=) `p410b_natest`)) (concl th))) THEN
  ABBREV_TAC `Fn = p410_natF h j0 sg Lam C Phi` THEN
  ABBREV_TAC `Un = p410_natU j0 Lam u` THEN
  (* the good box *)
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `O:real^1->bool`; `Lam:real`; `C:real`;
                `Cf:num list->real`; `Phi:real^2->real^1`; `u:real^2->real^1`] NS_T46P410B_NAT_GOODBOX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&1 / &5`)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Bx = ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)` THEN
  SUBGOAL_THEN `smooth_map_on Bx (\w:real^2. lift(Pi0(w$2)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Pi0:real->real`; `O:real^1->bool`] NS_T46P410_LIFT_COMP_SMOOTH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | lift(w$2) IN O}` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    EXPAND_TAC "Bx" THEN REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&1 + e`)) (concl th) && can (find_term ((=) `O:real^1->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the v_n margin at X0 *)
  SUBGOAL_THEN `&0 < &4 / Lam /\ &4 / Lam <= &41 / &10 / Lam /\ Lam * &4 / Lam = &4` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(Cf [1]) / Lam <= dls / &4` ASSUME_TAC THENL
   [UNDISCH_TAC `&4 * abs(Cf [1]) / dls <= Lam` THEN
    REWRITE_TAC[REAL_ARITH `&4 * x / d = (&4 * x) / d`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!eta. abs eta <= &1
                      ==> &23 / &10 <= ns_profa Fn (&4 / Lam) eta +
                                       ns_profbs Fn Un (&4 / Lam) eta pow 2 / ns_profa Fn (&4 / Lam) eta`
  ASSUME_TAC THENL
   [X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`&4 / Lam`; `eta:real`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&1 / &5`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`&4 / Lam`; `eta:real`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&0 < ns_profa Fn X eta`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`&4 / Lam`; `eta:real`] o REWRITE_RULE[p410b_nh] o check (fun th ->
      can (find_term ((=) `p410b_nh`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; STRIP_TAC] THEN
    MATCH_MP_TAC NS_T46P410B_NAT_VS0 THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `dls:real`; `C:real`;
                          `Cf:num list->real`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST
     [ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `dls:real`)) (concl th) && can (find_term ((=) `&99 / &100`)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
        can (find_term ((=) `&23 / &10`)) (concl th))) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the profile-dependent constants of the natural pair near X0 *)
  SUBGOAL_THEN `&4 <= Lam /\ &0 <= Z /\ &1 <= log(&3 * Lam)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(UNDISCH_TAC `&400 <= Lam` THEN REAL_ARITH_TAC) THEN
    TRY(UNDISCH_TAC `&1 <= Z` THEN REAL_ARITH_TAC) THEN
    SUBGOAL_THEN `exp(&1) <= &3 * Lam` ASSUME_TAC THENL
     [MP_TAC E_APPROX_32 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN UNDISCH_TAC `&400 <= Lam` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `Lam:real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`]
               NS_T46P410B_NATPKG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Mb:real` (X_CHOOSE_THEN `fmb:real` (X_CHOOSE_THEN `cm:real`
    (X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC)))) THEN
  (* the facts needed by the assembly *)
  FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `p410b_nh`)) (concl th))) THEN
  REWRITE_TAC[ASSUME `&9 * (M + &1) * Z / Lam = dUn`; ASSUME `&5 * (M + &1) = Q`;
              ASSUME `&21 / &20 * exp (Lam / sg) / C = Fmax`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= &5 * exp(Lam / sg) * (Lam / sg + M + &1) / C` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &1 <= M ==> &0 <= x + M + &1`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `C * Fmax <= &21 / &20 * exp(Lam / sg)` ASSUME_TAC THENL
   [EXPAND_TAC "Fmax" THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < C` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`j0:real`; `sg:real`; `dls:real`; `dl:real`; `M:real`; `Z:real`; `Lam:real`; `dUn:real`;
                `Q:real`; `K2:real`] NS_T46P410B_DU_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!eta. abs eta <= &1
                      ==> abs(p410_Zs h j0 Pi0 eta) <= Z /\
                          abs(real_derivative (p410_Zs h j0 Pi0) eta) <= Z` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `real_derivative Pi0 eta`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`h:real`; `j0:real`; `Pi0:real->real`; `O:real^1->bool`; `eta:real`]
                 NS_T46P410B_ZS_RDERIV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th = `!eta. abs eta <= &1 ==> lift eta IN O`)) THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!eta. abs eta <= &1 /\ &99 / &100 <= p410_chi h j0 sg eta
                      ==> &23 / &10 <= ns_profa Fn (&4 / Lam) eta` ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`&4 / Lam`; `eta:real`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&1 / &5`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `&23 / &10`)) (concl th))) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. &0 <= X /\ X <= &41 / &10 / Lam /\ abs eta <= &1
                        ==> exp(--(Lam / sg)) / (&5 * C) <= ns_pv Fn X eta` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&1 / &5`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. &0 <= X /\ Lam * X <= &41 / &10 /\ abs eta <= &1
                        ==> &0 < ns_pv Phi (Lam * X) eta` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&1 / &5`)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      UNDISCH_TAC `Lam * X <= &41 / &10` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!eta. abs eta <= &1 ==> ns_pv Un (&0) eta = &4 * eta + j0` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `eta:real` o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[p410_natprof] o
      check (fun th -> can (find_term ((=) `p410_natprof`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EXPAND_TAC "Un" THEN REWRITE_TAC[ns_pv; p410_natU; p410_Us; VECTOR_2; REAL_MUL_RZERO; LIFT_DROP] THEN
    ASM_REWRITE_TAC[DROP_VEC] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!t1 k0 tau. &0 < t1 /\ t1 <= &1 / &100 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\
                            &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < &41 / &10 / Lam
                            ==> p410b_set h Pi0 t1 k0 tau Lam (p410_Zs h j0 Pi0) Fn Un e (&41 / &10 / Lam)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `t1 <= log(&3 * Lam)` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`t1 <= &1 / &100`; `&1 <= log(&3 * Lam)`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `O:real^1->bool`; `Lam:real`; `C:real`;
                  `Cf:num list->real`; `Phi:real^2->real^1`; `u:real^2->real^1`; `e:real`; `t1:real`;
                  `k0:real`; `tau:real`] NS_T46P410B_NAT_SET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
                     smooth_map_on O (lift o Pi0 o drop)) /\
                (?Om G. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\ G holomorphic_on Om /\
                        (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(Pi0 eta)))` ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`Om:complex->bool`; `G:complex->complex`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t1 k0 tau Xan. &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ t1 <= log(&3 * Lam) /\
                                &0 < Xan /\ Xan < &4 / Lam * exp t1 /\ Lam * Xan <= &41 / &10
                                ==> ns_p55_uniform_collar h Xan (p410b_cF t1 k0 Lam Fn)
                                      (p410b_cU t1 k0 tau Lam K (p410_Zs h j0 Pi0) Fn Un)
                                      (p410_press Pi0 (p410b_cF t1 k0 Lam Fn))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `Cf:num list->real`;
                  `Phi:real^2->real^1`; `u:real^2->real^1`; `t1:real`; `k0:real`; `tau:real`; `K:real`;
                  `p410_Zs h j0 Pi0`; `Xan:real`] NS_T46P410B_COLLAR_CONN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `dls:real`; `ep:real`; `dl:real`; `Lam:real`;
                `C:real`; `M:real`; `Z:real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `dUn:real`;
                `&2 * dUn`; `Q:real`; `Fmax:real`; `&5 * exp(Lam / sg) * (Lam / sg + M + &1) / C`; `K:real`;
                `Mb:real`; `fmb:real`; `cm:real`; `d0:real`] NS_T46P410B_ASSEMBLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; SIMP_TAC[]]);;

(* NS_T46P410_B3B6: Props B.3-B.6 (Group B of Prop 4.10).                   *)
let NS_T46P410_B3B6 = prove
 (`!h (Pi0:real->real) j0 sg dls (Cf:num list->real) ep dl.
     &0 < h /\ h < &1 / &100 /\ &0 < j0 /\ j0 <= &1 / &20 /\ &2 * j0 <= ep /\
     &0 < dl /\ &0 < sg /\ &0 < dls /\
     (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
          smooth_map_on O (lift o Pi0 o drop)) /\
     (?Om G. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\ G holomorphic_on Om /\
             (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(Pi0 eta))) /\
     (!eta. abs eta <= &1 /\ abs(p410_Zs h j0 Pi0 eta) <= dls
            ==> &99 / &100 < p410_chi h j0 sg eta)
     ==> ?Lam2. &0 < Lam2 /\
           !Lam. Lam2 <= Lam
                 ==> ?B C2. &0 < C2 /\
                       !C (Phi:real^2->real^1) (u:real^2->real^1).
                         C2 <= C /\ p410_natprof h Pi0 j0 sg Lam C Cf Phi u
                         ==> ?t1 Xan (Fp:real^2->real^1) (U:real^2->real^1).
                               p410_stage2 h Pi0 j0 Lam t1 Xan Fp U /\
                               p410_exit h ep dl B C Fp U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `O:real^1->bool`] NS_T46P410B_NAT_EST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` (X_CHOOSE_THEN `Z:real` (X_CHOOSE_THEN `Lam1:real` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `&400 + &5000 * (abs(Cf []) + abs(Cf [1]) + abs(Cf [2]) + abs(Cf [2;1])) <=
                p410b_L2 j0 sg dls dl Cf M Z` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_L2] THEN
    SUBGOAL_THEN `&0 <= &4 * abs(Cf [1]) / dls /\ &0 <= &18 * (M + &1) * Z / j0 /\
                  &0 <= &1800 * (M + &1) * Z /\ &0 <= &81000 * (M + &1) * Z / dls /\
                  &0 <= &11 * (&324 * (M + &1) pow 2 * Z pow 2 / sg pow 2 +
                               &25 * (M + &1) pow 2 * (&25 + sg pow 2) +
                               &90 * (M + &1) pow 2 * Z) * (&1 / dl + &20)` MP_TAC THENL
     [REPEAT CONJ_TAC THEN
      REPEAT(FIRST [MATCH_MP_TAC REAL_LE_ADD; MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_DIV;
                    MATCH_MP_TAC REAL_POW_LE] THEN TRY CONJ_TAC) THEN
      TRY(REWRITE_TAC[REAL_ABS_POS] THEN NO_TAC) THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `Lam1 + p410b_L2 j0 sg dls dl Cf M Z` THEN
  SUBGOAL_THEN `&0 <= &5000 * (abs(Cf []) + abs(Cf [1]) + abs(Cf [2]) + abs(Cf [2;1]))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `Cf ([]:num list):real` REAL_ABS_POS) THEN MP_TAC(SPEC `Cf [1]:real` REAL_ABS_POS) THEN
    MP_TAC(SPEC `Cf [2]:real` REAL_ABS_POS) THEN MP_TAC(SPEC `Cf [2;1]:real` REAL_ABS_POS) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `Lam:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Lam /\ Lam1 <= Lam /\ p410b_L2 j0 sg dls dl Cf M Z <= Lam` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(abs(Cf []) + abs(Cf [1]) + abs(Cf [2]) + abs(Cf [2;1])) / Lam <= &1 / &5000` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`p410b_B sg Lam M`; `p410b_C2 sg dls Lam M Z`] THEN
  SUBGOAL_THEN `&1 <= p410b_C2 sg dls Lam M Z` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_C2] THEN
    SUBGOAL_THEN `&0 <= sqrt Lam /\
                  &0 <= sqrt(&440 * (&1 + Lam / sg + &5 * (M + &1)) / (&9 * (M + &1) * Z / Lam))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LE THENL
       [ASM_REAL_ARITH_TAC;
        REPEAT(FIRST [MATCH_MP_TAC REAL_LE_ADD; MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_DIV] THEN
               TRY CONJ_TAC) THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= &9 * sqrt Lam * exp(Lam / sg) / dls /\
                  &0 <= &21 / &20 * exp(Lam / sg) *
                        sqrt(&440 * (&1 + Lam / sg + &5 * (M + &1)) / (&9 * (M + &1) * Z / Lam)) /\
                  &0 <= &21 / &20 * exp(Lam / sg) * (&5 / dls pow 2) * Z * sqrt Lam /\
                  &0 <= &21 / &20 * exp(Lam / sg)` MP_TAC THENL
     [REPEAT CONJ_TAC THEN
      REPEAT(FIRST [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_DIV; MATCH_MP_TAC REAL_POW_LE] THEN
             TRY CONJ_TAC) THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`C:real`; `Phi:real^2->real^1`; `u:real^2->real^1`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < C` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p410b_natest h Pi0 j0 sg Lam C Cf Phi u M Z` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_natest] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p410b_nh`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?Om G. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\ G holomorphic_on Om /\
                       (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(Pi0 eta))` ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`Om:complex->bool`; `G:complex->complex`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `dls:real`; `Cf:num list->real`;
                `ep:real`; `dl:real`; `O:real^1->bool`; `M:real`; `Z:real`; `Lam:real`; `C:real`;
                `Phi:real^2->real^1`; `u:real^2->real^1`] NS_T46P410B_PROFILE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

