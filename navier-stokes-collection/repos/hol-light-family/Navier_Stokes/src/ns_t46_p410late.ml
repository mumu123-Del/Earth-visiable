(* ========================================================================= *)
(* Unit ns_t46_p410late: the late phases P4-P7 of the construction of App B *)
(* (paper Lemma B.4 / Prop B.5), theorem NS_T46P410B_LATE: the relaxed cone *)
(* on [X0 e^(t1+tau), 110), the alternative 11/5 <= ps1 + K Zs Nm / L on    *)
(* [X0, 4] and the exit inequalities at X = 110.                            *)
(*   f0: header.                                                            *)
(*   f1: generic helpers (e < 2.72, a continuity sign lemma, algebra).     *)
(*   f2: the construction for y >= t1 + tau (theta = 1): the fields,      *)
(*       a = kappa a_n(psi) + 2 X axd, bs = -a ts, F decreasing.            *)
(*   f3: the source bounds Sq >= 3/2 + .9 Lam L chi and |Nm - Zs| <= 45 dU. *)
(*   f4: ps1 at X0 and the two barrier applications.                       *)
(*   f5: the alternative on [X0,4], the cone, the exit and                  *)
(*       NS_T46P410B_LATE.                                                  *)
(* ========================================================================= *)

needs "src/ns_t46_p410b_core2.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* f1: generic helpers.                                                     *)
(* ========================================================================= *)

let NS_T46P410LATE_E_LE = prove
 (`exp(&1) <= &272 / &100`,
  MP_TAC E_APPROX_32 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

(* A function continuous on [0,X] and nonpositive on (0,X] is nonpositive  *)
(* on [0,X].                                                                *)
let NS_T46P410LATE_CONT_NONPOS = prove
 (`!(g:real->real) X.
     &0 < X /\ g real_continuous_on real_interval[&0,X] /\
     (!x. &0 < x /\ x <= X ==> g x <= &0)
     ==> !x. &0 <= x /\ x <= X ==> g x <= &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0 < x` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `x = &0` SUBST_ALL_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `(g:real->real)(&0) <= &0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?d. &0 < d /\
                    !x'. (&0 <= x' /\ x' <= X) /\ abs(x' - &0) < d
                         ==> abs((g:real->real) x' - g(&0)) < g(&0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(g:real->real) real_continuous_on real_interval[&0,X]` THEN
    REWRITE_TAC[real_continuous_on; IN_REAL_INTERVAL] THEN
    DISCH_THEN(MP_TAC o SPEC `&0`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `min (d / &2) X`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `min (d / &2) X`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* The relaxed cone when the swirl ratio is ts = T (bs = -a T) and         *)
(* vs = a (1 + T^2) < 2: only a > 0 and Pc = ps1 + T ps2 > 2 are needed.   *)
let NS_T46P410LATE_CONE_TS = prove
 (`!a bs ps1 ps2 tq.
     &0 < a /\ bs = --(a * tq) /\ a * (&1 + tq pow 2) < &2 /\ &2 < ps1 + tq * ps2
     ==> ns_relaxed_cone a bs ps1 ps2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[ns_relaxed_cone] THEN
  SUBGOAL_THEN `--(--(a * tq)) / a = tq` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `a + (--(a * tq)) pow 2 / a = a * (&1 + tq pow 2)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&2` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC NS_CONE_U_GT_2 THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* f2: the construction for y = log(X/X0) >= t1 + tau (theta = 1).          *)
(* ========================================================================= *)

(* Logarithm facts for y = log(X Lam / 4).                                 *)
let NS_T46P410LATE_LOGS = prove
 (`!Lam X s.
     &0 < Lam /\ &0 < X
     ==> (&4 / Lam * exp s <= X ==> s <= log(X * Lam / &4)) /\
         (X <= &4 ==> log(X * Lam / &4) - log Lam <= &0) /\
         (&4 * exp(&1) <= X ==> &1 <= log(X * Lam / &4) - log Lam) /\
         (X <= &12 ==> log(X * Lam / &4) <= log(&3 * Lam)) /\
         (&12 < X ==> log(&3 * Lam) < log(X * Lam / &4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X * Lam / &4` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_T46P410B_XL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`exp s`; `X * Lam / &4`] LOG_MONO_LE_IMP) THEN
    REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `exp s = (&4 / Lam * exp s) * Lam / &4` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> x - y <= &0`) THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[NS_T46P410B_XL] THEN
    SUBGOAL_THEN `&4 * Lam / Lam = &4` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `log(exp(&1) * Lam) = &1 + log Lam` MP_TAC THENL
     [ASM_SIMP_TAC[LOG_MUL; REAL_EXP_POS_LT; LOG_EXP]; ALL_TAC] THEN
    SUBGOAL_THEN `log(exp(&1) * Lam) <= log(X * Lam / &4)` MP_TAC THENL
     [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT; NS_T46P410B_XL] THEN
    SUBGOAL_THEN `&4 * (exp(&1) * Lam) / Lam = &4 * exp(&1)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ASM_REWRITE_TAC[]];
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_SIMP_TAC[NS_T46P410B_XL] THEN
    SUBGOAL_THEN `&4 * (&3 * Lam) / Lam = &12` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ASM_REWRITE_TAC[]];
    MATCH_MP_TAC LOG_MONO_LT_IMP THEN ASM_SIMP_TAC[NS_T46P410B_XL] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&4 * (&3 * Lam) / Lam = &12` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ASM_REWRITE_TAC[]]]);;

(* The switches theta = st((y - t1)/tau) and theta2 = st(y - log Lam).      *)
let NS_T46P410LATE_THETA = prove
 (`!t1 tau Lam X.
     &0 < tau /\ &0 < Lam /\ &0 < X
     ==> (&4 / Lam * exp(t1 + tau) <= X
          ==> p410b_st((log(X * Lam / &4) - t1) / tau) = &1) /\
         (X <= &4 ==> p410b_st(log(X * Lam / &4) - log Lam) = &0) /\
         (&4 * exp(&1) <= X ==> p410b_st(log(X * Lam / &4) - log Lam) = &1) /\
         &0 <= p410b_st(log(X * Lam / &4) - log Lam) /\
         p410b_st(log(X * Lam / &4) - log Lam) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Lam:real`; `X:real`; `t1 + tau`] NS_T46P410LATE_LOGS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[NS_T46P410B_ST_BOUNDS] THEN REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_ST_1 THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `t1 + tau`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_T46P410B_ST_0 THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_T46P410B_ST_1 THEN ASM_SIMP_TAC[]]);;
(* kappa = 1 - ea(y): bounds, and kappa <= k0 after t1, kappa >= k0 before X = 12. *)
let NS_T46P410LATE_KAPPA = prove
 (`!t1 k0 Lam X.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\ &0 < X
     ==> p410b_lg Lam (p410b_ea t1 k0 Lam) X = p410b_ea t1 k0 Lam (log(X * Lam / &4)) /\
         &0 <= p410b_lg Lam (p410b_ea t1 k0 Lam) X /\
         p410b_lg Lam (p410b_ea t1 k0 Lam) X <= &1 /\
         (&4 / Lam * exp t1 <= X ==> &1 - k0 <= p410b_lg Lam (p410b_ea t1 k0 Lam) X) /\
         (X <= &12 ==> p410b_lg Lam (p410b_ea t1 k0 Lam) X <= &1 - k0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Lam:real`; `p410b_ea t1 k0 Lam`] NS_T46P410B_LG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `X:real` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Lam:real`; `X:real`; `t1:real`] NS_T46P410LATE_LOGS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `p410b_ea t1 k0 Lam t1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `&1 - k0`)) (concl th) &&
        can (find_term ((=) `log(&3 * Lam) + &1`)) (concl th) = false)) THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `p410b_ea t1 k0 Lam x <= p410b_ea t1 k0 Lam y`)) (concl th))) THEN
      ASM_SIMP_TAC[]];
    SUBGOAL_THEN `p410b_ea t1 k0 Lam (log(X * Lam / &4)) =
                  (&1 - k0) * p410b_st(log(X * Lam / &4) / t1)` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `p410b_st(y / t1)`)) (concl th))) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `log(X * Lam / &4) / t1` NS_T46P410B_ST_BOUNDS) THEN
    SUBGOAL_THEN `&0 <= &1 - k0` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `st = p410b_st(log(X * Lam / &4) / t1)` THEN
    ABBREV_TAC `c = &1 - k0` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `c * st <= c * &1 ==> c * st <= c`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

(* The range of psi.                                                         *)
let NS_T46P410LATE_PSI_RANGE = prove
 (`!t1 k0 Lam X.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\ &0 < X
     ==> &0 < p410b_psi t1 k0 Lam X /\ p410b_psi t1 k0 Lam X <= X /\
         p410b_psi t1 k0 Lam X <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[p410b_psi] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th ->
      can (find_term ((=) `&0 <= p410b_psi t1 k0 Lam X`)) (concl th))) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_CASES_TAC `&4 / Lam <= X` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `p410b_psi t1 k0 Lam X = X` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `p410b_psi t1 k0 Lam X = X`)) (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= exp(t1 + k0 * (log(&3 * Lam) + &1))` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_EXP_GE1 THEN
      SUBGOAL_THEN `&0 < log(&3 * Lam)` ASSUME_TAC THENL
       [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < t1 /\ &0 <= k * l ==> &0 <= t1 + k * l`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x * &1 <= y ==> x <= y`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]);;
(* Unpack the p410b_set assumption (keeping it).                             *)
let NS_T46P410LATE_SET_TAC : tactic =
  FIRST_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "p410b_set" with Failure _ -> false)
    then STRIP_ASSUME_TAC(REWRITE_RULE[p410b_set] th) else NO_TAC);;

(* The fields of the constructed profile at X > 0 in terms of (Fn, Un) at psi. *)
let NS_T46P410LATE_FIELDS = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < X /\ abs eta <= &1
     ==> ns_pv (p410b_cF t1 k0 Lam Fn) X eta =
         ns_pv Fn (p410b_psi t1 k0 Lam X) eta * exp(--(p410b_lg Lam (p410b_Ax Lam) X)) /\
         ns_pX (p410b_cF t1 k0 Lam Fn) X eta =
         (p410b_psid t1 k0 Lam X * ns_pX Fn (p410b_psi t1 k0 Lam X) eta -
          ns_pv Fn (p410b_psi t1 k0 Lam X) eta * p410b_axd Lam X) *
         exp(--(p410b_lg Lam (p410b_Ax Lam) X)) /\
         ns_pX (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta =
         p410b_psid t1 k0 Lam X * ns_pX Un (p410b_psi t1 k0 Lam X) eta +
         (--(p410b_c1 t1 k0 tau Lam X * p410b_psi t1 k0 Lam X *
             ns_pX Un (p410b_psi t1 k0 Lam X) eta) +
          &2 * K * p410b_c2 t1 k0 tau Lam X * p410b_psi t1 k0 Lam X *
          ns_pX Fn (p410b_psi t1 k0 Lam X) eta * ns_pv Fn (p410b_psi t1 k0 Lam X) eta * Zs eta) /\
         &0 < ns_pv Fn (p410b_psi t1 k0 Lam X) eta /\
         &0 <= p410b_psid t1 k0 Lam X /\
         X * p410b_psid t1 k0 Lam X =
         (&1 - p410b_lg Lam (p410b_ea t1 k0 Lam) X) * p410b_psi t1 k0 Lam X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  SUBGOAL_THEN `vector[X;eta]:real^2 IN p410b_H e` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `Fn:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_CF_PD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vector[X;eta]:real^2`) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`] NS_T46P410B_CU_PD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vector[X;eta]:real^2`) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e:real`; `b:real`] NS_T46P410B_PSI_IN_BOX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vector[X;eta]:real^2`) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_pv; ns_pX] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p410b_vm; LIFT_DROP; VECTOR_2] THEN
  MATCH_MP_TAC(ASSUME `!w:real^2. w IN ns_bp_box (--e) b (&1 + e) ==> &0 < drop((Fn:real^2->real^1) w)`) THEN
  ASM_REWRITE_TAC[]);;
(* The natural shear at psi(X).                                             *)
let NS_T46P410LATE_AN = prove
 (`!h j0 sg t1 k0 Lam (Fn:real^2->real^1) X eta.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < X /\ abs eta <= &1 /\
     (!s eta. &0 <= s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> ns_profa Fn s eta <= &11 * p410_chi h j0 sg eta + &1 / &100) /\
     (!s eta. &0 < s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> &0 < ns_profa Fn s eta)
     ==> &0 < ns_profa Fn (p410b_psi t1 k0 Lam X) eta /\
         ns_profa Fn (p410b_psi t1 k0 Lam X) eta <= &11 * p410_chi h j0 sg eta + &1 / &100`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `X:real`] NS_T46P410LATE_PSI_RANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* a = kappa a_n(psi) + 2 X axd.                                             *)
let NS_T46P410LATE_A_FORM = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < X /\ abs eta <= &1
     ==> ns_profa (p410b_cF t1 k0 Lam Fn) X eta =
         (&1 - p410b_lg Lam (p410b_ea t1 k0 Lam) X) * ns_profa Fn (p410b_psi t1 k0 Lam X) eta +
         &2 * X * p410b_axd Lam X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `&0`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`] NS_T46P410LATE_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_profa] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam X` THEN
  ABBREV_TAC `pvn = ns_pv (Fn:real^2->real^1) p eta` THEN
  ABBREV_TAC `pXn = ns_pX (Fn:real^2->real^1) p eta` THEN
  ABBREV_TAC `ps = p410b_psid t1 k0 Lam X` THEN
  ABBREV_TAC `ea = p410b_lg Lam (p410b_ea t1 k0 Lam) X` THEN
  ABBREV_TAC `ax = p410b_axd Lam X` THEN
  ABBREV_TAC `ex = exp(--(p410b_lg Lam (p410b_Ax Lam) X))` THEN
  SUBGOAL_THEN `&0 < ex` ASSUME_TAC THENL
   [EXPAND_TAC "ex" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `ps = (&1 - ea) * p / X` SUBST1_TAC THENL
   [UNDISCH_TAC `X * ps = (&1 - ea) * p` THEN UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < pvn` THEN UNDISCH_TAC `&0 < ex` THEN UNDISCH_TAC `&0 < X` THEN
  CONV_TAC REAL_FIELD);;

(* axd > 0 beyond X = 12.                                                     *)
let NS_T46P410LATE_AXD_POS = prove
 (`!Lam X. &1 < &3 * Lam /\ &12 < X ==> &0 < p410b_axd Lam X`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p410b_axd; p410b_lg] THEN
  SUBGOAL_THEN `~(X <= &2 / Lam)` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[REAL_NOT_LE] THEN MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `&12` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  BETA_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410B_ST_POS THEN
  MP_TAC(SPECL [`Lam:real`; `X:real`; `&0`] NS_T46P410LATE_LOGS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term ((=) `&12 < X`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_T46P410LATE_ALG_PXU = prove
 (`!X ps pXu c1 p K c2 pXn pvn z ea th2.
     &0 < X /\ X * ps = (&1 - ea) * p /\ X * c1 = &1 - ea /\
     X * c2 = (&1 - ea) * (&1 - th2)
     ==> ps * pXu + (--(c1 * p * pXu) + &2 * K * c2 * p * pXn * pvn * z) =
         &2 * K * (&1 - ea) * (&1 - th2) * p * pXn * pvn * z / X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ps = (&1 - ea) * p / X /\ c1 = (&1 - ea) / X /\
                c2 = (&1 - ea) * (&1 - th2) / X`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD]);;

(* For y >= t1 + tau: U_X = 2 K kappa (1 - theta2) psi Fn_X Fn Zs / X.        *)
let NS_T46P410LATE_PXU = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     &4 / Lam * exp(t1 + tau) <= X /\ abs eta <= &1
     ==> ns_pX (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta =
         &2 * K * (&1 - p410b_lg Lam (p410b_ea t1 k0 Lam) X) *
         (&1 - p410b_st(log(X * Lam / &4) - log Lam)) *
         p410b_psi t1 k0 Lam X * ns_pX Fn (p410b_psi t1 k0 Lam X) eta *
         ns_pv Fn (p410b_psi t1 k0 Lam X) eta * Zs eta / X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&4 / Lam * exp(t1 + tau)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[REAL_EXP_POS_LT; REAL_LT_DIV; REAL_ARITH `&0 < &4`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `X * p410b_c1 t1 k0 tau Lam X = &1 - p410b_lg Lam (p410b_ea t1 k0 Lam) X /\
    X * p410b_c2 t1 k0 tau Lam X = (&1 - p410b_lg Lam (p410b_ea t1 k0 Lam) X) *
                                   (&1 - p410b_st(log(X * Lam / &4) - log Lam))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`] NS_T46P410B_C12_PROPS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `X:real` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    MP_TAC(SPECL [`t1:real`; `tau:real`; `Lam:real`; `X:real`] NS_T46P410LATE_THETA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `X:real`] NS_T46P410LATE_KAPPA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`] NS_T46P410LATE_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46P410LATE_ALG_PXU THEN ASM_REWRITE_TAC[]);;
let NS_T46P410LATE_ALG_BS = prove
 (`!X s ps pXn pvn p K ea th2 z.
     &0 < X /\ &0 < s /\ s pow 2 = &2 * X /\ &0 < pvn /\ X * ps = (&1 - ea) * p
     ==> &2 * X * (&2 * K * (&1 - ea) * (&1 - th2) * p * pXn * pvn * z / X) / (s * pvn) =
         --(--(&2 * X * (ps * pXn) / pvn) * ((&1 - th2) * K * z * (s * pvn) / X))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ps = (&1 - ea) * p / X` SUBST1_TAC THENL
   [UNDISCH_TAC `X * ps = (&1 - ea) * p` THEN UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  UNDISCH_TAC `s pow 2 = &2 * X` THEN UNDISCH_TAC `&0 < pvn` THEN UNDISCH_TAC `&0 < s` THEN
  UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD);;

(* For y >= t1 + tau: bs = -a ts with ts = (1 - theta2) K Zs E / X.          *)
let NS_T46P410LATE_BS_FORM = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     &4 / Lam * exp(t1 + tau) <= X /\ abs eta <= &1
     ==> ns_profbs (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta =
         --(ns_profa (p410b_cF t1 k0 Lam Fn) X eta *
            ((&1 - p410b_st(log(X * Lam / &4) - log Lam)) * K * Zs eta *
             ns_profE (p410b_cF t1 k0 Lam Fn) X eta / X))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&4 / Lam * exp(t1 + tau)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[REAL_EXP_POS_LT; REAL_LT_DIV; REAL_ARITH `&0 < &4`];
    ALL_TAC] THEN
  REWRITE_TAC[ns_profbs] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`] NS_T46P410LATE_PXU) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `X <= &12` THENL
   [ALL_TAC;
    MP_TAC(SPECL [`t1:real`; `tau:real`; `Lam:real`; `X:real`] NS_T46P410LATE_THETA) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `p410b_st(log(X * Lam / &4) - log Lam) = &1` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN MP_TAC NS_T46P410LATE_E_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_MUL_RZERO; real_div; REAL_NEG_0]]] THEN
  SUBGOAL_THEN `p410b_lg Lam (p410b_Ax Lam) X = &0 /\ p410b_axd Lam X = &0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_AX_ZERO THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `Lam:real` NS_T46P410B_AX_PROPS) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`] NS_T46P410LATE_FIELDS) THEN
  ASM_REWRITE_TAC[REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID; REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  STRIP_TAC THEN
  REWRITE_TAC[ns_profa; ns_profE] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46P410LATE_ALG_BS THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC]);;
let NS_T46P410LATE_A_ARITH = prove
 (`!ea an ax X k0 chi.
     &0 < k0 /\ k0 <= &1 / &1000 /\ &0 < an /\ an <= &11 * chi + &1 / &100 /\ chi < &1 /\
     &1 - k0 <= ea /\ ea <= &1 /\ &0 <= ax /\ &2 * X * ax <= &4 / &5 /\ &0 < X /\
     (ea <= &1 - k0 \/ &0 < ax)
     ==> &0 < (&1 - ea) * an + &2 * X * ax /\ (&1 - ea) * an + &2 * X * ax <= &82 / &100`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(&1 - ea) * an <= &1 / &1000 * (&11 + &1 / &100)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 - ea) * an` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 * X * ax` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < x /\ &0 <= y ==> &0 < x + y`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 < y ==> &0 < x + y`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC]]);;

(* For y >= t1 + tau: 0 < a <= 0.82.                                          *)
let NS_T46P410LATE_A_LATE = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ k0 <= &1 / &1000 /\ &0 < sg /\
     (!s eta. &0 <= s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> ns_profa Fn s eta <= &11 * p410_chi h j0 sg eta + &1 / &100) /\
     (!s eta. &0 < s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> &0 < ns_profa Fn s eta) /\
     &4 / Lam * exp(t1 + tau) <= X /\ abs eta <= &1
     ==> &0 < ns_profa (p410b_cF t1 k0 Lam Fn) X eta /\
         ns_profa (p410b_cF t1 k0 Lam Fn) X eta <= &82 / &100`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam * exp t1 <= X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam * exp(t1 + tau)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_EXP_MONO_LE; REAL_LE_DIV; REAL_LT_IMP_LE; REAL_ARITH `&0 <= &4`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&4 / Lam * exp t1` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[REAL_EXP_POS_LT; REAL_LT_DIV; REAL_ARITH `&0 < &4`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`] NS_T46P410LATE_A_FORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NS_T46P410LATE_A_ARITH THEN
  EXISTS_TAC `k0:real` THEN EXISTS_TAC `p410_chi h j0 sg eta` THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `Lam:real`;
                `Fn:real^2->real^1`; `X:real`; `eta:real`] NS_T46P410LATE_AN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `eta:real`] NS_T46P410B_CHI_ZETA) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `X:real`] NS_T46P410LATE_KAPPA) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(SPEC `Lam:real` NS_T46P410B_AX_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `X <= &12` THEN ASM_SIMP_TAC[] THEN
  DISJ2_TAC THEN MATCH_MP_TAC NS_T46P410LATE_AXD_POS THEN ASM_REAL_ARITH_TAC);;
(* a <= 11 chi + 0.81 for X >= 0.                                              *)
let NS_T46P410LATE_A_UPPER = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < sg /\
     (!s eta. &0 <= s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> ns_profa Fn s eta <= &11 * p410_chi h j0 sg eta + &1 / &100) /\
     (!s eta. &0 < s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> &0 < ns_profa Fn s eta) /\
     &0 <= X /\ abs eta <= &1
     ==> ns_profa (p410b_cF t1 k0 Lam Fn) X eta <= &11 * p410_chi h j0 sg eta + &81 / &100`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `eta:real`] NS_T46P410B_CHI_ZETA) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_CASES_TAC `X = &0` THENL
   [ASM_REWRITE_TAC[ns_profa; REAL_MUL_LZERO; REAL_MUL_RZERO; real_div; REAL_NEG_0] THEN
    UNDISCH_TAC `&0 <= p410_chi h j0 sg eta` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`] NS_T46P410LATE_A_FORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `Lam:real`;
                `Fn:real^2->real^1`; `X:real`; `eta:real`] NS_T46P410LATE_AN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `X:real`] NS_T46P410LATE_KAPPA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(SPEC `Lam:real` NS_T46P410B_AX_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= p410b_lg Lam (p410b_ea t1 k0 Lam) X *
                      ns_profa Fn (p410b_psi t1 k0 Lam X) eta` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * X * p410b_axd Lam X <= &4 / &5` MP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ns_profa Fn (p410b_psi t1 k0 Lam X) eta <= &11 * p410_chi h j0 sg eta + &1 / &100` THEN
  REAL_ARITH_TAC);;

let NS_T46P410LATE_ALG_PXF = prove
 (`!ps pXn pvn ax ex p.
     &0 <= ps /\ &0 < pvn /\ &0 <= ax /\ &0 < ex /\ &0 < p /\ &0 < --(&2 * p * pXn / pvn)
     ==> (ps * pXn - pvn * ax) * ex <= &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `pXn <= &0` ASSUME_TAC THENL
   [ASM_CASES_TAC `pXn <= &0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= &2 * p * pXn / pvn` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ps * --pXn /\ &0 <= pvn * ax` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= --(ps * pXn - pvn * ax) * ex` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [UNDISCH_TAC `&0 <= ps * --pXn` THEN UNDISCH_TAC `&0 <= pvn * ax` THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

(* F is decreasing in X on [0,X].                                             *)
let NS_T46P410LATE_PXF_NONPOS = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     (!s eta. &0 < s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> &0 < ns_profa Fn s eta) /\
     &0 < X /\ abs eta <= &1
     ==> !x. &0 <= x /\ x <= X ==> ns_pX (p410b_cF t1 k0 Lam Fn) x eta <= &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  MP_TAC(ISPECL [`\t. ns_pX (p410b_cF t1 k0 Lam Fn) t eta`; `X:real`]
                NS_T46P410LATE_CONT_NONPOS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSMF_PX_CONT THEN EXISTS_TAC `p410b_H e` THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `&0`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
                 NS_T46P410B_SET_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_REAL_INTERVAL; p410b_H; IN_ELIM_THM; VECTOR_2] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `&0`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `x:real`; `eta:real`] NS_T46P410LATE_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `x:real`] NS_T46P410LATE_PSI_RANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_profa Fn (p410b_psi t1 k0 Lam x) eta` MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_profa] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46P410LATE_ALG_PXF THEN EXISTS_TAC `p410b_psi t1 k0 Lam x` THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN
  MP_TAC(SPEC `Lam:real` NS_T46P410B_AX_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* f3: the source bounds on [0, 110]: Sq >= 3/2 + 0.9 Lam L chi and         *)
(* |Nm - Zs| <= 45 dU.                                                      *)
(* ========================================================================= *)

let NS_T46P410LATE_SQ_NUM = prove
 (`!mW lv err Lam L chi S.
     &14 / &5 <= mW /\ mW <= &31 / &10 /\ &59 / &100 - &11 / &2 * chi <= lv /\
     &0 <= chi /\ &392 <= Lam * L /\ err <= &1 / &20 /\
     mW * lv - &1 / &10 + &19 / &20 * (Lam * L * chi) - err <= S
     ==> &3 / &2 + &9 / &10 * Lam * L * chi <= S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= mW * (lv - (&59 / &100 - &11 / &2 * chi))` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&31 / &10 - mW) * chi` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (Lam * L - &341) * chi` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `mW * lv - &1 / &10 + &19 / &20 * (Lam * L * chi) - err <= S` THEN
  UNDISCH_TAC `err <= &1 / &20` THEN UNDISCH_TAC `&14 / &5 <= mW` THEN
  REAL_ARITH_TAC);;

let NS_T46P410LATE_ERR_SQ = prove
 (`!Lam L dU sg Q.
     &0 < Lam /\ &49 / &50 <= L /\ L <= &1 /\ &0 < sg /\ &0 <= dU /\ &0 <= Q
     ==> Lam * L * dU pow 2 / (&1 / &10 * sg pow 2) +
         Q pow 2 * (&5 pow 2 + sg pow 2) / (&1 / &10 * Lam * L) + dU * Q <=
         &11 * (Lam * dU pow 2 / sg pow 2 + Q pow 2 * (&25 + sg pow 2) / Lam + dU * Q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sg pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Lam * dU pow 2 / sg pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Q pow 2 * (&25 + sg pow 2) / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `A1 = Lam * dU pow 2 / sg pow 2` THEN
  ABBREV_TAC `A2 = Q pow 2 * (&25 + sg pow 2) / Lam` THEN
  SUBGOAL_THEN `Lam * L * dU pow 2 / (&1 / &10 * sg pow 2) = &10 * L * A1` SUBST1_TAC THENL
   [EXPAND_TAC "A1" THEN UNDISCH_TAC `&0 < sg pow 2` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `Q pow 2 * (&5 pow 2 + sg pow 2) / (&1 / &10 * Lam * L) = &10 * A2 / L`
  SUBST1_TAC THENL
   [EXPAND_TAC "A2" THEN UNDISCH_TAC `&0 < Lam` THEN UNDISCH_TAC `&49 / &50 <= L` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 - L) * A1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &11 * A2 - &10 * A2 / L` ASSUME_TAC THENL
   [SUBGOAL_THEN `&11 * A2 - &10 * A2 / L = (A2 * (&11 * L - &10)) / L` SUBST1_TAC THENL
     [UNDISCH_TAC `&49 / &50 <= L` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= dU * Q` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&0 <= (&1 - L) * A1` THEN UNDISCH_TAC `&0 <= &11 * A2 - &10 * A2 / L` THEN
  UNDISCH_TAC `&0 <= A1` THEN UNDISCH_TAC `&0 <= A2` THEN REAL_ARITH_TAC);;
(* The ce facts at one point (X, eta), with 0 <= X <= 110.                    *)
let NS_T46P410LATE_CE_AT = prove
 (`!h (Pi0:real->real) j0 sg Lam (Fp:real^2->real^1) (U:real^2->real^1) dU Q Fmax X eta.
     p410b_ce h Pi0 j0 sg Lam Fp U (&110) dU Q Fmax /\ &0 <= X /\ X <= &110 /\ abs eta <= &1
     ==> &0 < ns_pv Fp X eta /\ ns_pv Fp X eta <= Fmax /\
         abs(ns_peta Fp X eta / ns_pv Fp X eta - Lam * p410_zeta h j0 sg eta) <= Q /\
         abs(ns_pv U X eta - p410_Us j0 eta) <= dU /\
         abs(ns_peta U X eta - &4) <= dU /\
         abs(X * ns_pX U X eta) <= dU /\
         abs(ns_avg U X eta - p410_Us j0 eta) <= dU /\
         abs(ns_avg_eta U X eta - &4) <= dU /\
         abs(ns_pv (p410_press Pi0 Fp) X eta - Pi0 eta) <= dU /\
         abs(ns_peta (p410_press Pi0 Fp) X eta - real_derivative Pi0 eta) <= dU /\
         abs(X * ns_pX (p410_press Pi0 Fp) X eta) <= dU`,
  REWRITE_TAC[p410b_ce] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* Sq >= 3/2 + 0.9 Lam L chi on [0, 110].                                     *)
let NS_T46P410LATE_SQ_LB = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax dl X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\
     p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
       (&110) dU Q Fmax /\
     (!s eta. &0 <= s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> ns_profa Fn s eta <= &11 * p410_chi h j0 sg eta + &1 / &100) /\
     (!s eta. &0 < s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> &0 < ns_profa Fn s eta) /\
     &400 <= Lam /\ &0 <= dU /\ dU <= &1 / &100 /\ &0 <= Q /\
     &11 * (Lam * dU pow 2 / sg pow 2 + Q pow 2 * (&25 + sg pow 2) / Lam + dU * Q) <=
     min dl (&1 / &20) /\
     &0 <= X /\ X <= &110 /\ abs eta <= &1
     ==> &3 / &2 + &9 / &10 * Lam * ns_Lh h eta * p410_chi h j0 sg eta <=
         ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `Lam:real`;
                 `p410b_cF t1 k0 Lam Fn`; `p410b_cU t1 k0 tau Lam K Zs Fn Un`;
                 `dU:real`; `Q:real`; `Fmax:real`; `X:real`; `eta:real`] NS_T46P410LATE_CE_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `eta:real`] NS_T46P410B_ETA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `eta:real`] NS_T46P410B_CHI_ZETA) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `tau:real`;
                `Lam:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`;
                `b:real`; `X:real`; `eta:real`] NS_T46P410LATE_A_UPPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&59 / &100 - &11 / &2 * p410_chi h j0 sg eta <=
                ns_profl (p410b_cF t1 k0 Lam Fn) X eta` ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46P410B_L_A] THEN
    UNDISCH_TAC `ns_profa (p410b_cF t1 k0 Lam Fn) X eta <= &11 * p410_chi h j0 sg eta + &81 / &100` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&392 <= Lam * ns_Lh h eta` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&400 * &49 / &50` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Lam:real`; `ns_Lh h eta`; `dU:real`; `sg:real`; `Q:real`] NS_T46P410LATE_ERR_SQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `eta:real`;
                `ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`;
                `ns_avg (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`;
                `ns_avg_eta (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`;
                `ns_profl (p410b_cF t1 k0 Lam Fn) X eta`;
                `ns_peta (p410b_cF t1 k0 Lam Fn) X eta / ns_pv (p410b_cF t1 k0 Lam Fn) X eta`;
                `ns_peta (p410b_cF t1 k0 Lam Fn) X eta / ns_pv (p410b_cF t1 k0 Lam Fn) X eta -
                 Lam * p410_zeta h j0 sg eta`;
                `dU:real`; `Q:real`] NS_T46P410B_SQ_ALG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[ns_profSq; ns_profW; ns_profHc] THEN
  MATCH_MP_TAC NS_T46P410LATE_SQ_NUM THEN
  EXISTS_TAC `--(&1 - &2 * (&1 / &2 - h) * eta * ns_avg (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta -
                 ns_dd eta * ns_avg_eta (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta)` THEN
  EXISTS_TAC `ns_profl (p410b_cF t1 k0 Lam Fn) X eta` THEN
  EXISTS_TAC `Lam * ns_Lh h eta * dU pow 2 / (&1 / &10 * sg pow 2) +
              Q pow 2 * (&5 pow 2 + sg pow 2) / (&1 / &10 * Lam * ns_Lh h eta) + dU * Q` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `Lam * ns_Lh h eta * dU pow 2 / (&1 / &10 * sg pow 2) +
               Q pow 2 * (&5 pow 2 + sg pow 2) / (&1 / &10 * Lam * ns_Lh h eta) + dU * Q <=
               &11 * (Lam * dU pow 2 / sg pow 2 + Q pow 2 * (&25 + sg pow 2) / Lam + dU * Q)` THEN
  UNDISCH_TAC `&11 * (Lam * dU pow 2 / sg pow 2 + Q pow 2 * (&25 + sg pow 2) / Lam + dU * Q) <=
               min dl (&1 / &20)` THEN
  REAL_ARITH_TAC);;
(* |Sn - Zs| <= 45 dU on [0, 110].                                            *)
let NS_T46P410LATE_SN_PT = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\
     p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
       (&110) dU Q Fmax /\
     &0 <= dU /\ dU <= &1 / &100 /\ &0 <= Q /\
     &0 <= X /\ X <= &110 /\ abs eta <= &1
     ==> abs(ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un)
               (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta - p410_Zs h j0 Pi0 eta)
         <= &45 * dU`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `dU <= &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `Lam:real`;
                 `p410b_cF t1 k0 Lam Fn`; `p410b_cU t1 k0 tau Lam K Zs Fn Un`;
                 `dU:real`; `Q:real`; `Fmax:real`; `X:real`; `eta:real`] NS_T46P410LATE_CE_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `eta:real`;
                `ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`;
                `ns_avg (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`;
                `ns_avg_eta (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`;
                `&0`; `Lam * p410_zeta h j0 sg eta`; `&0`; `dU:real`; `Q:real`] NS_T46P410B_SQ_ALG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_0] THEN REAL_ARITH_TAC;
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)))] THEN
  SUBGOAL_THEN `abs(ns_profW h (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta) <= &4` ASSUME_TAC THENL
   [REWRITE_TAC[ns_profW] THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_profSn; ns_profHc] THEN
  MATCH_MP_TAC NS_T46P410B_SN_ALG THEN ASM_REWRITE_TAC[]);;

(* X Nm = int_0^X Sn, and Sn is integrable.                                  *)
let NS_T46P410LATE_XNM = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < X /\ abs eta <= &1
     ==> X * ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
               (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta =
         real_integral (real_interval[&0,X])
           (\x. ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                  (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) x eta) /\
         (\x. ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) x eta)
           real_integrable_on real_interval[&0,X]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= X ==> vector[x;eta]:real^2 IN p410b_H e` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= X ==> &0 < ns_pv (p410b_cF t1 k0 Lam Fn) x eta` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `p410b_cF t1 k0 Lam Fn`)) (concl th) && is_forall(concl th) &&
      can (find_term ((=) `drop`)) (concl th))) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `p410b_H e`; `p410b_cF t1 k0 Lam Fn`;
                   `p410b_cU t1 k0 tau Lam K Zs Fn Un`; `X:real`; `eta:real`]
                  NS_T46P410B_INT_FORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        X_GEN_TAC `x:real` THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[ns_bp_ps2m] THEN
    SUBGOAL_THEN `&0 < ns_Lh h eta * ns_profE (p410b_cF t1 k0 Lam Fn) X eta` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[ns_profE] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `D = ns_Lh h eta * ns_profE (p410b_cF t1 k0 Lam Fn) X eta` THEN
    ABBREV_TAC `Nm = ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                       (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta` THEN
    ABBREV_TAC `In = real_integral (real_interval[&0,X])
           (\x. ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                  (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) x eta)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  MP_TAC(ISPECL [`h:real`; `p410b_H e`; `p410b_cF t1 k0 Lam Fn`;
                 `p410b_cU t1 k0 tau Lam K Zs Fn Un`; `p410_press Pi0 (p410b_cF t1 k0 Lam Fn)`]
                NS_T46P410B_HSQ_SN_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`p410b_H e`;
                 `\w:real^2. lift(ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                                    (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) (w$1) (w$2))`;
                 `eta:real`; `real_interval[&0,X]`] NSMF_PV_CONT) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL; ns_pv; VECTOR_2; LIFT_DROP; ETA_AX]);;
(* |Nm - Zs| <= 45 dU on (0, 110].                                            *)
let NS_T46P410LATE_NM_BOUND = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\
     p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
       (&110) dU Q Fmax /\
     &0 <= dU /\ dU <= &1 / &100 /\ &0 <= Q /\
     &0 < X /\ X <= &110 /\ abs eta <= &1
     ==> abs(ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
               (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta - p410_Zs h j0 Pi0 eta)
         <= &45 * dU`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`] NS_T46P410LATE_XNM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Sn = \x. ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                         (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) x eta` THEN
  ABBREV_TAC `z = p410_Zs h j0 Pi0 eta` THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= X ==> abs((Sn:real->real) x - z) <= &45 * dU` ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN EXPAND_TAC "Sn" THEN EXPAND_TAC "z" THEN
    BETA_TAC THEN MATCH_MP_TAC NS_T46P410LATE_SN_PT THEN
    MAP_EVERY EXISTS_TAC [`sg:real`; `e:real`; `b:real`; `Q:real`; `Fmax:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. (Sn:real->real) x - z`; `&0`; `&0`; `X:real`; `&45 * dU`]
                NS_T46P410B_INT_SPLIT_BOUND0) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_LE_REFL] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST];
      REAL_ARITH_TAC;
      BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,X]) (\x. (Sn:real->real) x - z) =
                real_integral (real_interval[&0,X]) Sn - z * (X - &0)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`Sn:real->real`; `\x:real. (z:real)`; `real_interval[&0,X]`] REAL_INTEGRAL_SUB) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC REAL_INTEGRAL_CONST THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,X]) (Sn:real->real) =
                X * ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                      (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta` SUBST1_TAC THENL
   [EXPAND_TAC "Sn" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Nm = ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                     (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta` THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN
  SUBGOAL_THEN `X * Nm - z * X = X * (Nm - z)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&45 * dU) * X = X * (&45 * dU)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs X = X` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ]);;

(* ========================================================================= *)
(* f4: ps1 at X0 = 4 / Lam and the barrier applications.                   *)
(* ========================================================================= *)

let NS_T46P410LATE_EXP_X0 = prove
 (`!t1 Lam. &0 < t1 /\ &0 < Lam ==> &4 / Lam <= &4 / Lam * exp t1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(REAL_ARITH `x * &1 <= y ==> x <= y`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_T46P410B_EXP_GE1 THEN ASM_REAL_ARITH_TAC]);;

(* On [0, X0] the integrand H Sq of the constructed profile is the natural one. *)
let NS_T46P410LATE_HSQ_AGREE = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax t eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
       (&110) dU Q Fmax /\
     &400 <= Lam /\ &0 <= t /\ t <= &4 / Lam /\ abs eta <= &1
     ==> ns_profH (p410b_cF t1 k0 Lam Fn) t eta *
         ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta =
         ns_profH Fn t eta * ns_profSq h Fn Un t eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam <= &1 / &100` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `t = &0` THENL
   [ASM_REWRITE_TAC[ns_profH; REAL_MUL_LZERO; REAL_MUL_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `Lam:real`] NS_T46P410LATE_EXP_X0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s. &0 <= s /\ s <= t
                    ==> abs(ns_pv Un s eta) <= abs(p410_Us j0 eta) + dU /\
                        abs(ns_peta Un s eta) <= &4 + dU` ASSUME_TAC THENL
   [X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                  `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `s:real`; `eta:real`]
                 NS_T46P410B_P1_FIELDS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `p410b_psi t1 k0 Lam s = s` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `p410b_psi t1 k0 Lam X = X`)) (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `Lam:real`;
                   `p410b_cF t1 k0 Lam Fn`; `p410b_cU t1 k0 tau Lam K Zs Fn Un`;
                   `dU:real`; `Q:real`; `Fmax:real`; `s:real`; `eta:real`] NS_T46P410LATE_CE_AT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `ns_pv Un s eta = ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) s eta /\
                  ns_peta Un s eta = ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) s eta`
    (fun th -> REWRITE_TAC[th]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `abs(ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) s eta - p410_Us j0 eta) <= dU` THEN
    UNDISCH_TAC `abs(ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) s eta - &4) <= dU` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p410b_psi t1 k0 Lam t = t /\ p410b_psid t1 k0 Lam t = &1 /\
                p410b_lg Lam (p410b_ea t1 k0 Lam) t = &0 /\
                p410b_lg Lam (p410b_Ea t1 k0 Lam) t = &0` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `t:real`] NS_T46P410B_LGE_ZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `t:real`; `eta:real`; `abs(p410_Us j0 eta) + dU`; `&4 + dU`] NS_T46P410B_P1_G1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_RID; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID;
                  real_div] THEN
  REAL_ARITH_TAC);;
(* ps1 at X0 = 4 / Lam equals the natural shear a_n(X0) (natural T0 = 0).   *)
let NS_T46P410LATE_PS1_X0 = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
       (&110) dU Q Fmax /\
     &400 <= Lam /\ abs eta <= &1
     ==> ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&4 / Lam) eta =
         ns_profa Fn (&4 / Lam) eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam <= &1 / &100` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410b_psi t1 k0 Lam (&4 / Lam) = &4 / Lam` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `p410b_psi t1 k0 Lam X = X`)) (concl th))) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `&4 / Lam`] NS_T46P410LATE_PSI_RANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= &4 / Lam ==> vector[x;eta]:real^2 IN ns_bp_box (--e) b (&1 + e)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= &4 / Lam ==> vector[x;eta]:real^2 IN p410b_H e`
  ASSUME_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv Fn (&4 / Lam) eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pv] THEN
    MATCH_MP_TAC(ASSUME `!w:real^2. w IN ns_bp_box (--e) b (&1 + e) ==> &0 < drop((Fn:real^2->real^1) w)`) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `ns_bp_box (--e) b (&1 + e)`)) (concl th) && is_forall(concl th) &&
      can (find_term ((=) `vector[x;eta]:real^2`)) (concl th))) THEN
    ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pv (p410b_cF t1 k0 Lam Fn) (&4 / Lam) eta = ns_pv Fn (&4 / Lam) eta` ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `&4 / Lam`; `eta:real`] NS_T46P410LATE_FIELDS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `p410b_lg Lam (p410b_Ax Lam) (&4 / Lam) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_AX_ZERO THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `p410b_H e`; `p410b_cF t1 k0 Lam Fn`;
                 `p410b_cU t1 k0 tau Lam K Zs Fn Un`; `&4 / Lam`; `eta:real`]
                NS_T46P410B_INT_FORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_IMP_LE];
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN REWRITE_TAC[ns_pv] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `p410b_cF t1 k0 Lam Fn`)) (concl th) && is_forall(concl th) &&
        can (find_term ((=) `drop`)) (concl th))) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `ns_bp_T0thm h Fn Un (&4 / Lam) eta = &0 /\
                ns_bp_T0zm h Fn Un (ns_bp_press Pi0 Fn) (&4 / Lam) eta = &0` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `ns_bp_T0thm`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `ns_bp_box (--e) b (&1 + e)`; `Fn:real^2->real^1`;
                 `Un:real^2->real^1`; `&4 / Lam`; `eta:real`] NS_T46P410B_T0_INT_ID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_IMP_LE];
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN REWRITE_TAC[ns_pv] THEN
      MATCH_MP_TAC(ASSUME `!w:real^2. w IN ns_bp_box (--e) b (&1 + e) ==> &0 < drop((Fn:real^2->real^1) w)`) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `ns_bp_box (--e) b (&1 + e)`)) (concl th) && is_forall(concl th) &&
        can (find_term ((=) `vector[x;eta]:real^2`)) (concl th))) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,&4 / Lam])
      (\x. ns_profH (p410b_cF t1 k0 Lam Fn) x eta *
           ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) x eta) =
    real_integral (real_interval[&0,&4 / Lam]) (\x. ns_profH Fn x eta * ns_profSq h Fn Un x eta)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC NS_T46P410LATE_HSQ_AGREE THEN
    MAP_EVERY EXISTS_TAC [`Pi0:real->real`; `j0:real`; `sg:real`; `e:real`; `b:real`;
                          `dU:real`; `Q:real`; `Fmax:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_profH] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < ns_pv Fn (&4 / Lam) eta` THEN UNDISCH_TAC `&0 < ns_Lh h eta` THEN
  UNDISCH_TAC `&0 < &4 / Lam` THEN
  ABBREV_TAC `X0 = &4 / Lam` THEN ABBREV_TAC `L = ns_Lh h eta` THEN
  ABBREV_TAC `pv = ns_pv (Fn:real^2->real^1) X0 eta` THEN
  ABBREV_TAC `an = ns_profa (Fn:real^2->real^1) X0 eta` THEN
  CONV_TAC REAL_FIELD);;
(* The standing hypotheses of NS_T46P410B_LATE (without the conclusions-only *)
(* data).                                                                     *)
let p410late_hyp = new_definition
 `p410late_hyp h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
               (Un:real^2->real^1) e b dU Q Fmax dl <=>
    p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\
    &0 < k0 /\ k0 <= &1 / &1000 /\
    p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
      (&110) dU Q Fmax /\
    (!s eta. &0 <= s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
             ==> ns_profa Fn s eta <= &11 * p410_chi h j0 sg eta + &1 / &100) /\
    (!s eta. &0 < s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
             ==> &0 < ns_profa Fn s eta) /\
    &400 <= Lam /\ &0 <= dU /\ dU <= &1 / &100 /\ &0 <= Q /\
    &11 * (Lam * dU pow 2 / sg pow 2 + Q pow 2 * (&25 + sg pow 2) / Lam + dU * Q) <=
    min dl (&1 / &20)`;;

(* Unpack the p410late_hyp assumption (keeping it).                          *)
let NS_T46P410LATE_HYP_TAC : tactic =
  FIRST_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "p410late_hyp" with Failure _ -> false)
    then STRIP_ASSUME_TAC(REWRITE_RULE[p410late_hyp] th) else NO_TAC);;

(* The barrier for the constructed profile.                                  *)
let NS_T46P410LATE_BAR = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b X1 X eta sq.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     (!s eta. &0 < s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> &0 < ns_profa Fn s eta) /\
     &0 <= X1 /\ X1 <= X /\ &0 < X /\ abs eta <= &1 /\
     (&0 < X1 ==> &0 <= ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn)
                          (p410b_cU t1 k0 tau Lam K Zs Fn Un) X1 eta) /\
     &0 <= sq /\
     (!x. X1 <= x /\ x <= X
          ==> sq <= ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) x eta)
     ==> ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X1 eta * X1 / X +
         sq * (X pow 2 - X1 pow 2) / (&2 * ns_Lh h eta * X)
         <= ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410B_BARRIER THEN
  MAP_EVERY EXISTS_TAC [`Pi0:real->real`; `p410b_H e`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_T46P410LATE_PXF_NONPOS THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `Pi0:real->real`; `tau:real`; `Zs:real->real`;
                          `Un:real^2->real^1`; `e:real`; `b:real`] THEN
    ASM_REWRITE_TAC[]]);;

let NS_T46P410LATE_PS1_ALG = prove
 (`!A X0 X s L.
     &0 < X0 /\ X0 <= X /\ &0 < L /\ &23 / &10 <= A /\ &23 / &10 * L <= s * X0
     ==> &23 / &10 <= A * X0 / X + s * (X pow 2 - X0 pow 2) / (&2 * L * X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `X0:real` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&23 / &10 * L` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `A * X0 / X + s * (X pow 2 - X0 pow 2) / (&2 * L * X) =
                (A * X0 + ((s * X0) / L) * (X - X0) + s * (X - X0) pow 2 / (&2 * L)) / X`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < L` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN `&0 <= (A - &23 / &10) * X0` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ((s * X0) / L - &23 / &10) * (X - X0)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `a <= b ==> &0 <= b - a`) THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= s * (X - X0) pow 2 / (&2 * L)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REAL_ARITH_TAC);;
(* SQ_LB under the standing hypotheses, with the weak form Sq >= 3/2.        *)
let NS_T46P410LATE_SQ_HYP = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax dl X eta.
     p410late_hyp h Pi0 j0 sg t1 k0 tau Lam K Zs Fn Un e b dU Q Fmax dl /\
     &0 <= X /\ X <= &110 /\ abs eta <= &1
     ==> &3 / &2 + &9 / &10 * Lam * ns_Lh h eta * p410_chi h j0 sg eta <=
         ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta /\
         &3 / &2 <= ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_HYP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `tau:real`;
                `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`; `dl:real`; `X:real`; `eta:real`]
               NS_T46P410LATE_SQ_LB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `eta:real`] NS_T46P410B_CHI_ZETA) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= &9 / &10 * Lam * ns_Lh h eta * p410_chi h j0 sg eta` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `&3 / &2 + &9 / &10 * Lam * ns_Lh h eta * p410_chi h j0 sg eta <=
               ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta` THEN
  REAL_ARITH_TAC);;

(* The barrier from 0 with s = 3/2: ps1 >= 3 X / 4 on (0, 110].              *)
let NS_T46P410LATE_PS1_FROM0 = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax dl X eta.
     p410late_hyp h Pi0 j0 sg t1 k0 tau Lam K Zs Fn Un e b dU Q Fmax dl /\
     &0 < X /\ X <= &110 /\ abs eta <= &1
     ==> &3 * X / &4 <=
         ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_HYP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `&0`; `X:real`; `eta:real`; `&3 / &2`] NS_T46P410LATE_BAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_REFL; REAL_LE_REFL] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                    `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`;
                    `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`;
                    `dl:real`; `x:real`; `eta:real`] NS_T46P410LATE_SQ_HYP) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `p0 = ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&0) eta` THEN
  ABBREV_TAC `L = ns_Lh h eta` THEN
  SUBGOAL_THEN `p0 * &0 / X + &3 / &2 * (X pow 2 - &0 pow 2) / (&2 * L * X) =
                &3 * X / &4 + (&3 * X * (&1 - L)) / (&4 * L)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < L` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&3 * X * (&1 - L)) / (&4 * L)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;
(* The barrier from X0 = 4 / Lam where chi >= .99: ps1 >= 2.3 on [X0, 110].  *)
let NS_T46P410LATE_PS1_FROMX0 = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax dl X eta.
     p410late_hyp h Pi0 j0 sg t1 k0 tau Lam K Zs Fn Un e b dU Q Fmax dl /\
     (!eta. abs eta <= &1 /\ &99 / &100 <= p410_chi h j0 sg eta
            ==> &23 / &10 <= ns_profa Fn (&4 / Lam) eta) /\
     &4 / Lam <= X /\ X <= &110 /\ abs eta <= &1 /\ &99 / &100 <= p410_chi h j0 sg eta
     ==> &23 / &10 <=
         ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_HYP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `tau:real`;
                `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`; `eta:real`]
               NS_T46P410LATE_PS1_X0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&23 / &10 <= ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn)
                  (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&4 / Lam) eta` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `&23 / &10`)) (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `sq = &3 / &2 + &9 / &10 * Lam * ns_Lh h eta * p410_chi h j0 sg eta` THEN
  SUBGOAL_THEN `&23 / &10 * ns_Lh h eta <= sq * &4 / Lam` ASSUME_TAC THENL
   [EXPAND_TAC "sq" THEN
    SUBGOAL_THEN `(&3 / &2 + &9 / &10 * Lam * ns_Lh h eta * p410_chi h j0 sg eta) * &4 / Lam =
                  &6 / Lam + &18 / &5 * ns_Lh h eta * p410_chi h j0 sg eta` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= &6 / Lam` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (p410_chi h j0 sg eta - &99 / &100) * ns_Lh h eta` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < ns_Lh h eta` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sq` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `&4 / Lam` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&23 / &10 * ns_Lh h eta` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&23 / &10 * ns_Lh h eta <= sq * &4 / Lam` THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `&4 / Lam`; `X:real`; `eta:real`; `sq:real`] NS_T46P410LATE_BAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN EXPAND_TAC "sq" THEN
      MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                    `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`;
                    `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`;
                    `dl:real`; `x:real`; `eta:real`] NS_T46P410LATE_SQ_HYP) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
  MATCH_MP_TAC NS_T46P410LATE_PS1_ALG THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&23 / &10 * ns_Lh h eta <= sq * &4 / Lam` THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC]);;

(* ========================================================================= *)
(* f5: the alternative on [X0, 4], the cone on [X0 e^(t1+tau), 110), the    *)
(* exit at 110 and the theorem NS_T46P410B_LATE.                            *)
(* ========================================================================= *)

(* K Zs Nm / L >= -1/100, and >= 4.9 where |Zs| > dls.                       *)
let NS_T46P410LATE_KZN_ALG = prove
 (`!z nm dls dU K L.
     &0 < dls /\ K = &5 / dls pow 2 /\ &0 <= dU /\ &45 * dU <= dls / &100 /\
     abs(nm - z) <= &45 * dU /\ &49 / &50 <= L /\ L <= &1
     ==> --(&1 / &100) <= K * z * nm / L /\
         (dls < abs z ==> &49 / &10 <= K * z * nm / L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(z * (nm - z)) <= abs z * (dls / &100)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs z pow 2 = z pow 2` ASSUME_TAC THENL [REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < dls pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `K * dls pow 2 = &5` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < dls pow 2` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `--(dls pow 2 / &40000) <= z * nm` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= (abs z - dls / &200) pow 2` MP_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    UNDISCH_TAC `abs(z * (nm - z)) <= abs z * (dls / &100)` THEN
    UNDISCH_TAC `abs z pow 2 = z pow 2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `dls < abs z ==> &99 / &100 * dls pow 2 <= z * nm` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (abs z - dls) * (abs z + dls - dls / &100)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `abs(z * (nm - z)) <= abs z * (dls / &100)` THEN
    UNDISCH_TAC `abs z pow 2 = z pow 2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `K * z * nm / L = (K * (z * nm)) / L` SUBST1_TAC THENL
   [UNDISCH_TAC `&49 / &50 <= L` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < L` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[REAL_LE_RDIV_EQ; ASSUME `&0 < L`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K * --(dls pow 2 / &40000)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `K * --(dls pow 2 / &40000) = --(&1 / &8000)` SUBST1_TAC THENL
       [UNDISCH_TAC `K * dls pow 2 = &5` THEN UNDISCH_TAC `&0 < dls pow 2` THEN
        CONV_TAC REAL_FIELD;
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K * (&99 / &100 * dls pow 2)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `K * (&99 / &100 * dls pow 2) = &99 / &20` SUBST1_TAC THENL
       [UNDISCH_TAC `K * dls pow 2 = &5` THEN UNDISCH_TAC `&0 < dls pow 2` THEN
        CONV_TAC REAL_FIELD;
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]]]);;

(* ts^2 <= 1/2.                                                               *)
let NS_T46P410LATE_TS_BOUND = prove
 (`!th2 K z E X Fv Z Fmax Lam.
     &0 <= th2 /\ th2 <= &1 /\ &0 <= K /\ abs z <= Z /\ &0 < Fv /\ Fv <= Fmax /\
     E pow 2 = &2 * X * Fv pow 2 /\ &4 / Lam <= X /\ &0 < Lam /\ K * Z * Fmax * sqrt Lam <= &1
     ==> ((&1 - th2) * K * z * E / X) pow 2 <= &1 / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&4 / Lam` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs z pow 2 = z pow 2` ASSUME_TAC THENL [REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
  SUBGOAL_THEN `((&1 - th2) * K * z * E / X) pow 2 =
                (&1 - th2) pow 2 * ((K * abs z * Fv) pow 2 * (&2 / X))` SUBST1_TAC THENL
   [UNDISCH_TAC `E pow 2 = &2 * X * Fv pow 2` THEN UNDISCH_TAC `abs z pow 2 = z pow 2` THEN
    UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(K * abs z * Fv) pow 2 <= (K * Z * Fmax) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 / X <= Lam / &2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `&4 <= X * Lam` MP_TAC THENL
     [UNDISCH_TAC `&4 / Lam <= X` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(K * Z * Fmax) pow 2 * (Lam / &2) <= &1 / &2` ASSUME_TAC THENL
   [SUBGOAL_THEN `(K * Z * Fmax) pow 2 * (Lam / &2) = (K * Z * Fmax * sqrt Lam) pow 2 / &2`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_MUL] THEN
      SUBGOAL_THEN `sqrt Lam pow 2 = Lam` SUBST1_TAC THENL
       [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> x / &2 <= &1 / &2`) THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * ((K * Z * Fmax) pow 2 * (Lam / &2))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2];
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]);;
(* Wm = W for X > 0 (moment form of W).                                       *)
let NS_T46P410LATE_WM_EQ = prove
 (`!h V (Fp:real^2->real^1) (U:real^2->real^1) X eta.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\ ns_bp_star V /\
     &0 < X /\ vector[X;eta]:real^2 IN V
     ==> ns_bp_Wm h U X eta = ns_profW h U X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`]
                NS_T46P410B_MOM_SMOOTH_DETA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`X:real`; `eta:real`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `X:real`; `eta:real`] NSMF_AVG_MOMENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_T46P410B_SEGMENT_IN THEN EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ns_momM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_bp_deta (ns_momM (U:real^2->real^1)) X eta = X * ns_avg_eta U X eta`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_bp_Wm; ns_profW] THEN
  UNDISCH_TAC `ns_bp_deta (ns_momM (U:real^2->real^1)) X eta = X * ns_avg_eta U X eta` THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `X * ns_avg (U:real^2->real^1) X eta = ns_momM U X eta` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD);;

(* All hypotheses of NS_T46P410B_LATE, as one predicate.                      *)
let p410late_all = new_definition
 `p410late_all h (Pi0:real->real) j0 sg dls ep dl t1 k0 tau Lam K (Zs:real->real)
               (Fn:real^2->real^1) (Un:real^2->real^1) e b dU Q Fmax Z <=>
     &0 < j0 /\ j0 <= &1 / &20 /\ &2 * j0 <= ep /\ &0 < dl /\ &0 < sg /\ &0 < dls /\
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ k0 <= &1 / &1000 /\
     (!eta. Zs eta = p410_Zs h j0 Pi0 eta) /\ K = &5 / dls pow 2 /\
     (!eta. abs eta <= &1 ==> abs(p410_Zs h j0 Pi0 eta) <= Z) /\
     (!eta. abs eta <= &1 /\ abs(p410_Zs h j0 Pi0 eta) <= dls ==> &99 / &100 < p410_chi h j0 sg eta) /\
     p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) dU Q Fmax /\
     (!s eta. &0 <= s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> ns_profa Fn s eta <= &11 * p410_chi h j0 sg eta + &1 / &100) /\
     (!s eta. &0 < s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> &0 < ns_profa Fn s eta) /\
     (!eta. abs eta <= &1 /\ &99 / &100 <= p410_chi h j0 sg eta ==> &23 / &10 <= ns_profa Fn (&4 / Lam) eta) /\
     &400 <= Lam /\ &0 <= dU /\ dU <= j0 /\ dU <= &1 / &100 /\ &45 * dU <= dls / &100 /\ &0 <= Q /\
     &11 * (Lam * dU pow 2 / sg pow 2 + Q pow 2 * (&25 + sg pow 2) / Lam + dU * Q) <= min dl (&1 / &20) /\
     K * Z * Fmax * sqrt Lam <= &1`;;

let NS_T46P410LATE_ALL_TAC : tactic =
  FIRST_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "p410late_all" with Failure _ -> false)
    then STRIP_ASSUME_TAC(REWRITE_RULE[p410late_all] th) else NO_TAC);;

let NS_T46P410LATE_ALL_HYP = prove
 (`!h (Pi0:real->real) j0 sg dls ep dl t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax Z.
     p410late_all h Pi0 j0 sg dls ep dl t1 k0 tau Lam K Zs Fn Un e b dU Q Fmax Z
     ==> p410late_hyp h Pi0 j0 sg t1 k0 tau Lam K Zs Fn Un e b dU Q Fmax dl`,
  REWRITE_TAC[p410late_all; p410late_hyp] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
(* K Zs Nm / L at a point of (0, 110].                                        *)
let NS_T46P410LATE_KZN_PT = prove
 (`!h (Pi0:real->real) j0 sg dls ep dl t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax Z X eta.
     p410late_all h Pi0 j0 sg dls ep dl t1 k0 tau Lam K Zs Fn Un e b dU Q Fmax Z /\
     &0 < X /\ X <= &110 /\ abs eta <= &1
     ==> --(&1 / &100) <=
         K * Zs eta * ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                        (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta / ns_Lh h eta /\
         (dls < abs(Zs eta)
          ==> &49 / &10 <=
              K * Zs eta * ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                             (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta / ns_Lh h eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_ALL_TAC THEN NS_T46P410LATE_SET_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `tau:real`;
                `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`; `X:real`; `eta:real`]
               NS_T46P410LATE_NM_BOUND) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `eta:real`] NS_T46P410B_ETA_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(Zs:real->real) eta = p410_Zs h j0 Pi0 eta` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410LATE_KZN_ALG THEN EXISTS_TAC `dU:real` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
(* The alternative 11/5 <= ps1 + K Zs Nm / L on [X0, 110].                    *)
let NS_T46P410LATE_C2_PT = prove
 (`!h (Pi0:real->real) j0 sg dls ep dl t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax Z X eta.
     p410late_all h Pi0 j0 sg dls ep dl t1 k0 tau Lam K Zs Fn Un e b dU Q Fmax Z /\
     &4 / Lam <= X /\ X <= &110 /\ abs eta <= &1
     ==> &11 / &5 <=
         ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta +
         K * Zs eta * ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                        (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta / ns_Lh h eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_T46P410LATE_ALL_HYP) THEN
  NS_T46P410LATE_ALL_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&4 / Lam` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `dls:real`; `ep:real`; `dl:real`;
                `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`;
                `Fmax:real`; `Z:real`; `X:real`; `eta:real`] NS_T46P410LATE_KZN_PT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `tau:real`;
                `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`; `dl:real`; `X:real`; `eta:real`]
               NS_T46P410LATE_PS1_FROM0) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ASM_CASES_TAC `abs((Zs:real->real) eta) <= dls` THENL
   [ALL_TAC;
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &49 / &10 <= y ==> &11 / &5 <= x + y`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * X / &4` THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]] THEN
  SUBGOAL_THEN `&99 / &100 < p410_chi h j0 sg eta` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `&99 / &100 < p410_chi h j0 sg eta`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `p410_Zs h j0 Pi0 eta = (Zs:real->real) eta` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&23 / &10 <= x /\ --(&1 / &100) <= y ==> &11 / &5 <= x + y`) THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MATCH_MP_TAC NS_T46P410LATE_PS1_FROMX0 THEN
  MAP_EVERY EXISTS_TAC [`Pi0:real->real`; `j0:real`; `sg:real`; `e:real`; `b:real`; `dU:real`;
                        `Q:real`; `Fmax:real`; `dl:real`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;
(* Pc = ps1 + ts ps2 with ts = (1 - theta2) K Zs E / X: ts ps2 = (1 - theta2) K Zs Nm / L. *)
let NS_T46P410LATE_ALG_PC = prove
 (`!th2 K z E X Nm L.
     ~(E = &0) /\ &0 < X /\ &0 < L
     ==> ((&1 - th2) * K * z * E / X) * (X * Nm / (L * E)) = (&1 - th2) * (K * z * Nm / L)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~(E = &0)` THEN UNDISCH_TAC `&0 < X` THEN
  UNDISCH_TAC `&0 < L` THEN CONV_TAC REAL_FIELD);;

let NS_T46P410LATE_ALG_PC2 = prove
 (`!ps w th2. &3 <= ps /\ --(&1 / &100) <= w /\ &0 <= th2 /\ th2 <= &1
              ==> &2 < ps + (&1 - th2) * w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (&1 - th2) * (w + &1 / &100)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&3 <= ps` THEN UNDISCH_TAC `&0 <= th2` THEN UNDISCH_TAC `th2 <= &1` THEN
  REAL_ARITH_TAC);;

let NS_T46P410LATE_ALG_VS = prove
 (`!a tq. &0 < a /\ a <= &82 / &100 /\ tq pow 2 <= &1 / &2 ==> a * (&1 + tq pow 2) < &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a * tq pow 2 <= a * (&1 / &2)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `a <= &82 / &100` THEN REAL_ARITH_TAC);;

(* The relaxed cone on [X0 e^(t1+tau), 110).                                  *)
let NS_T46P410LATE_CONE = prove
 (`!h (Pi0:real->real) j0 sg dls ep dl t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax Z X eta.
     p410late_all h Pi0 j0 sg dls ep dl t1 k0 tau Lam K Zs Fn Un e b dU Q Fmax Z /\
     &4 / Lam * exp(t1 + tau) <= X /\ X < &110 /\ abs eta <= &1
     ==> ns_bp_relm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
           (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_T46P410LATE_ALL_HYP) THEN
  NS_T46P410LATE_ALL_TAC THEN NS_T46P410LATE_SET_TAC THEN
  SUBGOAL_THEN `&0 < K` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `K:real`)) THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam <= X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam * exp(t1 + tau)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410LATE_EXP_X0 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&4 / Lam` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `Lam:real`;
                 `p410b_cF t1 k0 Lam Fn`; `p410b_cU t1 k0 tau Lam K Zs Fn Un`;
                 `dU:real`; `Q:real`; `Fmax:real`; `X:real`; `eta:real`] NS_T46P410LATE_CE_AT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)))] THEN
  MP_TAC(SPECL [`t1:real`; `tau:real`; `Lam:real`; `X:real`] NS_T46P410LATE_THETA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `tau:real`;
                `Lam:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`;
                `b:real`; `X:real`; `eta:real`] NS_T46P410LATE_A_LATE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_profE (p410b_cF t1 k0 Lam Fn) X eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_profE] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_bp_relm] THEN MATCH_MP_TAC NS_T46P410LATE_CONE_TS THEN
  EXISTS_TAC `(&1 - p410b_st(log(X * Lam / &4) - log Lam)) * K * Zs eta *
              ns_profE (p410b_cF t1 k0 Lam Fn) X eta / X` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410LATE_BS_FORM THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `Pi0:real->real`; `e:real`; `b:real`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410LATE_ALG_VS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46P410LATE_TS_BOUND THEN
    MAP_EVERY EXISTS_TAC [`ns_pv (p410b_cF t1 k0 Lam Fn) X eta`; `Z:real`; `Fmax:real`; `Lam:real`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE];
      SUBGOAL_THEN `(Zs:real->real) eta = p410_Zs h j0 Pi0 eta` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[ns_profE; REAL_POW_MUL] THEN
      SUBGOAL_THEN `sqrt(&2 * X) pow 2 = &2 * X` SUBST1_TAC THENL
       [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_bp_ps2m] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`p410b_st(log(X * Lam / &4) - log Lam)`; `K:real`;
                       `(Zs:real->real) eta`; `ns_profE (p410b_cF t1 k0 Lam Fn) X eta`; `X:real`;
                       `ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                          (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta`;
                       `ns_Lh h eta`] NS_T46P410LATE_ALG_PC)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `X <= &4` THENL
   [SUBGOAL_THEN `p410b_st(log(X * Lam / &4) - log Lam) = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_SUB_RZERO; REAL_MUL_LID] THEN
    MATCH_MP_TAC(REAL_ARITH `&11 / &5 <= x ==> &2 < x`) THEN
    MATCH_MP_TAC NS_T46P410LATE_C2_PT THEN
    MAP_EVERY EXISTS_TAC [`j0:real`; `sg:real`; `dls:real`; `ep:real`; `dl:real`; `e:real`;
                          `b:real`; `dU:real`; `Q:real`; `Fmax:real`; `Z:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410LATE_ALG_PC2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                  `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`;
                  `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`;
                  `dl:real`; `X:real`; `eta:real`] NS_T46P410LATE_PS1_FROM0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(X <= &4)` THEN REAL_ARITH_TAC;
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `dls:real`; `ep:real`; `dl:real`;
                  `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                  `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`;
                  `Fmax:real`; `Z:real`; `X:real`; `eta:real`] NS_T46P410LATE_KZN_PT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]]);;
let NS_T46P410LATE_ERR_GR = prove
 (`!Lam L dU sg Q.
     &0 < Lam /\ &49 / &50 <= L /\ L <= &1 /\ &0 < sg /\ &0 <= dU /\ &0 <= Q
     ==> Lam * L * dU pow 2 / (&4 * &1 / &4 * sg pow 2) +
         Q pow 2 * (&5 pow 2 + sg pow 2) / (&4 * &1 / &4 * Lam * L) + dU * Q <=
         &11 * (Lam * dU pow 2 / sg pow 2 + Q pow 2 * (&25 + sg pow 2) / Lam + dU * Q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sg pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Lam * dU pow 2 / sg pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Q pow 2 * (&25 + sg pow 2) / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `A1 = Lam * dU pow 2 / sg pow 2` THEN
  ABBREV_TAC `A2 = Q pow 2 * (&25 + sg pow 2) / Lam` THEN
  SUBGOAL_THEN `Lam * L * dU pow 2 / (&4 * &1 / &4 * sg pow 2) = L * A1` SUBST1_TAC THENL
   [EXPAND_TAC "A1" THEN UNDISCH_TAC `&0 < sg pow 2` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `Q pow 2 * (&5 pow 2 + sg pow 2) / (&4 * &1 / &4 * Lam * L) = A2 / L`
  SUBST1_TAC THENL
   [EXPAND_TAC "A2" THEN UNDISCH_TAC `&0 < Lam` THEN UNDISCH_TAC `&49 / &50 <= L` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 - L) * A1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &11 * A2 - A2 / L` ASSUME_TAC THENL
   [SUBGOAL_THEN `&11 * A2 - A2 / L = (A2 * (&11 * L - &1)) / L` SUBST1_TAC THENL
     [UNDISCH_TAC `&49 / &50 <= L` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= dU * Q` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&0 <= (&1 - L) * A1` THEN UNDISCH_TAC `&0 <= &11 * A2 - A2 / L` THEN
  UNDISCH_TAC `&0 <= A1` THEN UNDISCH_TAC `&0 <= A2` THEN REAL_ARITH_TAC);;

(* The gradient bound -dl <= -Hc F_eta / F on [0, 110] (GRAD_ALG, ep = 1/4).   *)
let NS_T46P410LATE_GRAD_PT = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax dl X eta.
     p410late_hyp h Pi0 j0 sg t1 k0 tau Lam K Zs Fn Un e b dU Q Fmax dl /\
     &0 <= X /\ X <= &110 /\ abs eta <= &1
     ==> --dl <= --(((&1 / &2 - h) * eta +
                     ns_dd eta * ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta) *
                    ns_peta (p410b_cF t1 k0 Lam Fn) X eta / ns_pv (p410b_cF t1 k0 Lam Fn) X eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_HYP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `Lam:real`;
                 `p410b_cF t1 k0 Lam Fn`; `p410b_cU t1 k0 tau Lam K Zs Fn Un`;
                 `dU:real`; `Q:real`; `Fmax:real`; `X:real`; `eta:real`] NS_T46P410LATE_CE_AT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `eta:real`] NS_T46P410B_ETA_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  ABBREV_TAC `u = ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta` THEN
  ABBREV_TAC `r = ns_peta (p410b_cF t1 k0 Lam Fn) X eta / ns_pv (p410b_cF t1 k0 Lam Fn) X eta` THEN
  SUBGOAL_THEN `abs(ns_dd eta * (u - p410_Us j0 eta)) <= dU` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs(ns_dd eta) = ns_dd eta` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &1 * d ==> x <= d`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p410_Hs h j0 eta`; `ns_dd eta * (u - p410_Us j0 eta)`; `Lam:real`; `ns_Lh h eta`;
                `sg:real`; `r - Lam * p410_zeta h j0 sg eta`; `Q:real`; `&5`; `&1 / &4`; `dU:real`]
               NS_T46P410B_GRAD_ALG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM p410_zeta] THEN
  SUBGOAL_THEN `p410_Hs h j0 eta + ns_dd eta * (u - p410_Us j0 eta) = (&1 / &2 - h) * eta + ns_dd eta * u /\
                Lam * p410_zeta h j0 sg eta + (r - Lam * p410_zeta h j0 sg eta) = r`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[p410_Hs] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Lam:real`; `ns_Lh h eta`; `dU:real`; `sg:real`; `Q:real`] NS_T46P410LATE_ERR_GR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Lam * ns_Lh h eta * p410_Hs h j0 eta pow 2 / (p410_Hs h j0 eta pow 2 + sg pow 2)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  UNDISCH_TAC `&11 * (Lam * dU pow 2 / sg pow 2 + Q pow 2 * (&25 + sg pow 2) / Lam + dU * Q) <=
               min dl (&1 / &20)` THEN
  REWRITE_TAC[REAL_MUL_LNEG] THEN REAL_ARITH_TAC);;
(* W <= -14/5 on [0, 110].                                                    *)
let NS_T46P410LATE_W_PT = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax dl X eta.
     p410late_hyp h Pi0 j0 sg t1 k0 tau Lam K Zs Fn Un e b dU Q Fmax dl /\
     &0 <= X /\ X <= &110 /\ abs eta <= &1
     ==> ns_profW h (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta <= --(&14 / &5)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_T46P410LATE_HYP_TAC THEN NS_T46P410LATE_SET_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `Lam:real`;
                 `p410b_cF t1 k0 Lam Fn`; `p410b_cU t1 k0 tau Lam K Zs Fn Un`;
                 `dU:real`; `Q:real`; `Fmax:real`; `X:real`; `eta:real`] NS_T46P410LATE_CE_AT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `eta:real`;
                `ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`;
                `ns_avg (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`;
                `ns_avg_eta (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta`;
                `&0`; `Lam * p410_zeta h j0 sg eta`; `&0`; `dU:real`; `Q:real`] NS_T46P410B_SQ_ALG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_0] THEN REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[ns_profW] THEN REAL_ARITH_TAC);;

(* The exit inequalities at X = 110.                                          *)
let NS_T46P410LATE_EXIT = prove
 (`!h (Pi0:real->real) j0 sg dls ep dl t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax Z eta.
     p410late_all h Pi0 j0 sg dls ep dl t1 k0 tau Lam K Zs Fn Un e b dU Q Fmax Z /\
     abs eta <= &1
     ==> &2 < ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta /\
         ns_bp_Wm h (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta <= --(&27 / &10) /\
         --dl <= --(((&1 / &2 - h) * eta +
                     ns_dd eta * ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta) *
                    ns_peta (p410b_cF t1 k0 Lam Fn) (&110) eta /
                    ns_pv (p410b_cF t1 k0 Lam Fn) (&110) eta) /\
         abs(ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta - &4 * eta) <= ep /\
         abs(ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta - &4) <= ep`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_T46P410LATE_ALL_HYP) THEN
  NS_T46P410LATE_ALL_TAC THEN NS_T46P410LATE_SET_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `K:real`)) THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `Lam:real`;
                 `p410b_cF t1 k0 Lam Fn`; `p410b_cU t1 k0 tau Lam K Zs Fn Un`;
                 `dU:real`; `Q:real`; `Fmax:real`; `&110`; `eta:real`] NS_T46P410LATE_CE_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                  `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`;
                  `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`;
                  `dl:real`; `&110`; `eta:real`] NS_T46P410LATE_PS1_FROM0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
                 NS_T46P410B_SET_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `p410b_H e`; `p410b_cF t1 k0 Lam Fn`;
                   `p410b_cU t1 k0 tau Lam K Zs Fn Un`; `&110`; `eta:real`] NS_T46P410LATE_WM_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                  `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`;
                  `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`;
                  `dl:real`; `&110`; `eta:real`] NS_T46P410LATE_W_PT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    MATCH_MP_TAC NS_T46P410LATE_GRAD_PT THEN
    MAP_EVERY EXISTS_TAC [`Pi0:real->real`; `j0:real`; `sg:real`; `e:real`; `b:real`; `dU:real`;
                          `Q:real`; `Fmax:real`] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    UNDISCH_TAC `abs(ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta - p410_Us j0 eta) <= dU` THEN
    REWRITE_TAC[p410_Us] THEN
    UNDISCH_TAC `dU <= j0` THEN UNDISCH_TAC `&2 * j0 <= ep` THEN UNDISCH_TAC `&0 < j0` THEN
    REAL_ARITH_TAC;
    UNDISCH_TAC `abs(ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta - &4) <= dU` THEN
    UNDISCH_TAC `dU <= j0` THEN UNDISCH_TAC `&2 * j0 <= ep` THEN UNDISCH_TAC `&0 < j0` THEN
    REAL_ARITH_TAC]);;
(* The theorem NS_T46P410B_LATE.                                              *)
let NS_T46P410B_LATE = prove
 (`!h (Pi0:real->real) j0 sg dls ep dl t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax Z.
     &0 < j0 /\ j0 <= &1 / &20 /\ &2 * j0 <= ep /\ &0 < dl /\ &0 < sg /\ &0 < dls /\
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ k0 <= &1 / &1000 /\
     (!eta. Zs eta = p410_Zs h j0 Pi0 eta) /\ K = &5 / dls pow 2 /\
     (!eta. abs eta <= &1 ==> abs(p410_Zs h j0 Pi0 eta) <= Z) /\
     (!eta. abs eta <= &1 /\ abs(p410_Zs h j0 Pi0 eta) <= dls ==> &99 / &100 < p410_chi h j0 sg eta) /\
     p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) dU Q Fmax /\
     (!s eta. &0 <= s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> ns_profa Fn s eta <= &11 * p410_chi h j0 sg eta + &1 / &100) /\
     (!s eta. &0 < s /\ s <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) /\ abs eta <= &1
              ==> &0 < ns_profa Fn s eta) /\
     (!eta. abs eta <= &1 /\ &99 / &100 <= p410_chi h j0 sg eta ==> &23 / &10 <= ns_profa Fn (&4 / Lam) eta) /\
     &400 <= Lam /\ &0 <= dU /\ dU <= j0 /\ dU <= &1 / &100 /\ &45 * dU <= dls / &100 /\ &0 <= Q /\
     &11 * (Lam * dU pow 2 / sg pow 2 + Q pow 2 * (&25 + sg pow 2) / Lam + dU * Q) <= min dl (&1 / &20) /\
     K * Z * Fmax * sqrt Lam <= &1
     ==> (!X eta. &4 / Lam * exp(t1 + tau) <= X /\ X < &110 /\ abs eta <= &1
                  ==> ns_bp_relm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                        (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta) /\
         (!X eta. &4 / Lam <= X /\ X <= &4 /\ abs eta <= &1
                  ==> &11 / &5 <=
                      ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta +
                      K * Zs eta *
                      ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                        (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta / ns_Lh h eta) /\
         (!eta. abs eta <= &1
                ==> &2 < ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta /\
                    ns_bp_Wm h (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta <= --(&27 / &10) /\
                    --dl <= --(((&1 / &2 - h) * eta +
                                ns_dd eta * ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta) *
                               ns_peta (p410b_cF t1 k0 Lam Fn) (&110) eta /
                               ns_pv (p410b_cF t1 k0 Lam Fn) (&110) eta) /\
                    abs(ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta - &4 * eta) <= ep /\
                    abs(ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110) eta - &4) <= ep)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `p410late_all h Pi0 j0 sg dls ep dl t1 k0 tau Lam K Zs Fn Un e b dU Q Fmax Z`
  ASSUME_TAC THENL [REWRITE_TAC[p410late_all] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410LATE_CONE THEN
    MAP_EVERY EXISTS_TAC [`j0:real`; `sg:real`; `dls:real`; `ep:real`; `dl:real`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`; `Z:real`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410LATE_C2_PT THEN
    MAP_EVERY EXISTS_TAC [`j0:real`; `sg:real`; `dls:real`; `ep:real`; `dl:real`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`; `Z:real`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `X <= &4` THEN REAL_ARITH_TAC;
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46P410LATE_EXIT THEN
    MAP_EVERY EXISTS_TAC [`Pi0:real->real`; `j0:real`; `sg:real`; `dls:real`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`; `Z:real`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

