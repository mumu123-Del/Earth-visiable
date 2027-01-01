(* ========================================================================= *)
(* Unit ns_t46_p410p3: NS_T46P410B_P3, the relaxed cone on                   *)
(* (X0 e^t1, X0 e^(t1+tau)] of the App B continuation (paper Lemma B.4 /     *)
(* Prop B.5), a piece of NS_T46P410_B3B6.                                    *)
(* Route: on this interval ea = 1 - k0 (kappa = k0), Ax = 0, theta2 = 0 and  *)
(* F = Fn o psi, so a = k0 a_n(psi) and                                      *)
(* ts = -bs/a = (1 - theta) ts_n' + theta ts_f; hence                        *)
(* Pc = (1 - theta)(ps1 + ts_n' ps2) + theta (ps1 + K Zs Nm / L).            *)
(* The first bracket is v_n' + d1 + ts_n' d2 with d1, d2 = O(t1 + tau) from  *)
(* the integral forms between X1 = X0 e^t1 and X (start: P1_D1, P1_D2), the  *)
(* second is >= 2 + c (hypothesis), and vs = k0 a_n (1 + ts^2) < 2.          *)
(* Fragments: f0 header; f1 regime and fields; f2 a, bs, ts; f3 deviations;  *)
(* f4 the cone and NS_T46P410B_P3.                                           *)
(* ========================================================================= *)

needs "src/ns_t46_p410b_core2.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f1: the regime on [X1, X2] = [X0 e^t1, X0 e^(t1+tau)] and the   *)
(* constructed fields there.                                                 *)
(* ========================================================================= *)

let NS_T46P410P3_REG = prove
 (`!t1 k0 tau Lam x.
     &0 < t1 /\ t1 <= &1 / &100 /\ &0 < tau /\ tau <= &1 / &100 /\ &0 <= k0 /\ k0 <= &1 /\
     &4 <= Lam /\ &4 / Lam * exp t1 <= x /\ x <= &4 / Lam * exp(t1 + tau)
     ==> &0 < Lam /\ &0 < &4 / Lam /\ &4 / Lam <= &1 /\ &4 / Lam < x /\ x <= &2 /\
         &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
         t1 <= log(x * Lam / &4) /\ log(x * Lam / &4) <= t1 + tau /\
         p410b_lg Lam (p410b_ea t1 k0 Lam) x = &1 - k0 /\
         p410b_lg Lam (p410b_Ax Lam) x = &0 /\ p410b_axd Lam x = &0 /\
         p410b_c1 t1 k0 tau Lam x = p410b_st((log(x * Lam / &4) - t1) / tau) * k0 / x /\
         p410b_c2 t1 k0 tau Lam x = p410b_st((log(x * Lam / &4) - t1) / tau) * k0 / x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam /\ &0 < &4 / Lam /\ &4 / Lam <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&4 <= Lam ==> &0 < Lam`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(&1 / &50) <= &1 + &2 * (&1 / &50)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_EXP_BOUND_LEMMA THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &50 <= log Lam /\ &1 / &50 <= log(&3 * Lam)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp t1 <= x * Lam / &4 /\ x * Lam / &4 <= exp(t1 + tau)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_T46P410B_XL] THEN
    REWRITE_TAC[REAL_ARITH `&4 * c / Lam = &4 / Lam * c`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `t1 <= log(x * Lam / &4) /\ log(x * Lam / &4) <= t1 + tau` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `t1:real` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam < x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&4 / Lam * exp t1` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
    ASM_SIMP_TAC[REAL_EXP_LT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `x <= &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * exp(&1 / &50)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam * exp(t1 + tau)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 < &3 * Lam /\ t1 <= log(&3 * Lam)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_PROPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `p410b_ea t1 k0 Lam (log(x * Lam / &4)) = &1 - k0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&1 - k0`)) (concl th) &&
      not (can (find_term ((=) `p410b_st`)) (concl th)))) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x <= &2 / Lam)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `&0 < &4 / Lam`) THEN MP_TAC(ASSUME `&4 / Lam < x`) THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`] NS_T46P410B_C12_PROPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real` o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `p410b_st(log(x * Lam / &4) - log Lam) = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_ST_0 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `Lam:real` NS_T46P410B_AX_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[p410b_lg];
    MATCH_MP_TAC NS_T46P410B_AX_ZERO THEN ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* The constructed fields on [X1, X2] in terms of the natural ones at psi.   *)
let NS_T46P410P3_FIELDS = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b x eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &4 <= Lam /\ tau <= &1 / &100 /\
     &4 / Lam * exp t1 <= x /\ x <= &4 / Lam * exp(t1 + tau) /\ abs eta <= &1
     ==> ns_pv (p410b_cF t1 k0 Lam Fn) x eta = ns_pv Fn (p410b_psi t1 k0 Lam x) eta /\
         ns_pX (p410b_cF t1 k0 Lam Fn) x eta =
           p410b_psid t1 k0 Lam x * ns_pX Fn (p410b_psi t1 k0 Lam x) eta /\
         ns_pX (p410b_cU t1 k0 tau Lam K Zs Fn Un) x eta =
           p410b_psid t1 k0 Lam x * ns_pX Un (p410b_psi t1 k0 Lam x) eta +
           (--(p410b_c1 t1 k0 tau Lam x * p410b_psi t1 k0 Lam x *
               ns_pX Un (p410b_psi t1 k0 Lam x) eta) +
            &2 * K * p410b_c2 t1 k0 tau Lam x * p410b_psi t1 k0 Lam x *
            ns_pX Fn (p410b_psi t1 k0 Lam x) eta * ns_pv Fn (p410b_psi t1 k0 Lam x) eta * Zs eta) /\
         x * p410b_psid t1 k0 Lam x = k0 * p410b_psi t1 k0 Lam x /\
         &4 / Lam <= p410b_psi t1 k0 Lam x /\ p410b_psi t1 k0 Lam x <= x /\
         &0 < ns_pv Fn (p410b_psi t1 k0 Lam x) eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `x:real`] NS_T46P410P3_REG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `vector[x;eta]:real^2 IN p410b_H e` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `Fn:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_CF_PD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vector[x;eta]:real^2`) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`] NS_T46P410B_CU_PD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vector[x;eta]:real^2`) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e:real`; `b:real`] NS_T46P410B_PSI_IN_BOX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `vector[x;eta]:real^2`)] THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[ns_pv; REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID];
    ASM_REWRITE_TAC[ns_pX; REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID; REAL_MUL_RZERO; REAL_SUB_RZERO];
    ASM_REWRITE_TAC[ns_pX; ns_pv; p410b_vm; LIFT_DROP; VECTOR_2];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `x * p410b_psid t1 k0 Lam x`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&4 / Lam <= p410b_psi t1 k0 Lam X`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p410b_psi t1 k0 Lam X <= X`)) (concl th) &&
      not (can (find_term ((=) `&4 / Lam <= X`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment f2: a = k0 a_n(psi) and ts = -bs/a = (1 - th) ts_n' + th ts_f on *)
(* [X1, X2], with ts_n' = -bs_n(psi) sqrt(psi/x) / a_n(psi) and              *)
(* ts_f = K Zs E / x.                                                         *)
(* ========================================================================= *)

let NS_T46P410P3_AB = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b x eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ &4 <= Lam /\ tau <= &1 / &100 /\
     &4 / Lam * exp t1 <= x /\ x <= &4 / Lam * exp(t1 + tau) /\ abs eta <= &1 /\
     ~(ns_profa Fn (p410b_psi t1 k0 Lam x) eta = &0)
     ==> ns_profa (p410b_cF t1 k0 Lam Fn) x eta = k0 * ns_profa Fn (p410b_psi t1 k0 Lam x) eta /\
         --(ns_profbs (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) x eta) /
         ns_profa (p410b_cF t1 k0 Lam Fn) x eta =
         (&1 - p410b_st((log(x * Lam / &4) - t1) / tau)) *
         (--(ns_profbs Fn Un (p410b_psi t1 k0 Lam x) eta * sqrt(p410b_psi t1 k0 Lam x / x)) /
          ns_profa Fn (p410b_psi t1 k0 Lam x) eta) +
         p410b_st((log(x * Lam / &4) - t1) / tau) *
         (K * Zs eta * ns_profE (p410b_cF t1 k0 Lam Fn) x eta / x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `x:real`] NS_T46P410P3_REG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `x:real`; `eta:real`] NS_T46P410P3_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam x` THEN
  ABBREV_TAC `th = p410b_st((log(x * Lam / &4) - t1) / tau)` THEN
  SUBGOAL_THEN `~(ns_pX Fn p eta = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(ns_profa Fn p eta = &0)` THEN REWRITE_TAC[ns_profa; CONTRAPOS_THM] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x /\ &0 < p` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt x /\ &0 < sqrt p /\ &0 < sqrt(&2) /\
                sqrt x pow 2 = x /\ sqrt p pow 2 = p /\ sqrt(&2) pow 2 = &2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC SQRT_POS_LT) THEN TRY(MATCH_MP_TAC SQRT_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Fp = ns_pv Fn p eta` THEN
  ABBREV_TAC `FXp = ns_pX Fn p eta` THEN
  ABBREV_TAC `UXp = ns_pX Un p eta` THEN
  ABBREV_TAC `ps = p410b_psid t1 k0 Lam x` THEN
  REWRITE_TAC[ns_profa; ns_profbs; ns_profE] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SQRT_MUL; SQRT_DIV] THEN
  SUBGOAL_THEN `~(Fp = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`x * ps = k0 * p`; `~(Fp = &0)`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`x * ps = k0 * p`; `~(Fp = &0)`; `~(FXp = &0)`; `&0 < k0`;
                         `&0 < sqrt x`; `&0 < sqrt p`; `&0 < sqrt(&2)`; `sqrt x pow 2 = x`;
                         `sqrt p pow 2 = p`; `sqrt(&2) pow 2 = &2`; `&0 < x`; `&0 < p`] THEN
  CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* Fragment f3: bounds of the sources Sq, Sn of the constructed pair on      *)
(* [X1, X2] (from the closeness p410b_ce and the natural sup bounds), and    *)
(* the deviations d1 = ps1 - a_n(psi), d2 = ps2 + bs_n(psi) sqrt(psi / X).   *)
(* ========================================================================= *)

(* |Zs_ref| from the natural source at X = 0 (no bound on Pi0 is assumed).   *)
let NS_T46P410P3_ZS_ALG = prove
 (`!S0 u0 ue0 d eta h Us Hs Mb.
     abs S0 <= Mb /\ abs u0 <= Mb /\ abs ue0 <= Mb /\ abs eta <= &1 /\ &0 <= d /\ d <= &1 /\
     &0 < h /\ h < &1 / &100 /\ abs Us <= &81 / &20 /\ abs Hs <= &5 /\ &1 <= Mb
     ==> abs(S0 + (&1 / &2 + h) * (&1 - &2 * eta * u0) * u0 +
             ((&1 / &2 - h) * eta + d * u0) * ue0 -
             (&1 / &2 + h) * (&1 - &2 * eta * Us) * Us - Hs * &4)
         <= &40 + &3 * Mb + &3 * Mb pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(eta * u0) <= Mb /\ abs(d * u0) <= Mb /\ abs(eta * Us) <= &81 / &20`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= &1 * m ==> abs x <= m`) THEN
    MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs((&1 / &2 + h) * (&1 - &2 * eta * u0) * u0) <= &51 / &100 * ((&1 + &2 * Mb) * Mb) /\
    abs(((&1 / &2 - h) * eta + d * u0) * ue0) <= (&1 / &2 + Mb) * Mb /\
    abs((&1 / &2 + h) * (&1 - &2 * eta * Us) * Us) <= &51 / &100 * ((&91 / &10) * (&81 / &20))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      SUBGOAL_THEN `abs((&1 / &2 - h) * eta) <= &1 / &2` MP_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `abs x <= &1 / &2 * &1 ==> abs x <= &1 / &2`) THEN
        MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `Mb:real` REAL_LE_POW_2) THEN REWRITE_TAC[REAL_POW_2] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46P410P3_ZS = prove
 (`!h (Pi0:real->real) j0 t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b X eta Mb fm.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < j0 /\ j0 <= &1 / &20 /\
     abs eta <= &1 /\ &0 <= X /\ p410b_nb h Pi0 Fn Un X eta Mb fm /\ &1 <= Mb
     ==> abs(p410_Zs h j0 Pi0 eta) <= &40 + &3 * Mb + &3 * Mb pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `&0` o MATCH_MP NS_T46P410B_SET_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&0` o REWRITE_RULE[p410b_nb] o check (fun th ->
    can (find_term ((=) `p410b_nb`)) (concl th))) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[&0;eta]:real^2 IN ns_bp_box (--e) b (&1 + e)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `Fn:real^2->real^1`; `ns_bp_box (--e) b (&1 + e)`;
                 `&0`; `eta:real`] NS_T46P410B_PRESS_PETA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[REAL_INTEGRAL_NULL; REAL_LE_REFL; REAL_ADD_RID] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_pv (p410_press Pi0 Fn) (&0) eta = Pi0 eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pv; p410_press; VECTOR_2; LIFT_DROP; REAL_MUL_LZERO; REAL_ADD_RID];
    ALL_TAC] THEN
  UNDISCH_TAC `abs(ns_profSn h Un (p410_press Pi0 Fn) (&0) eta) <= Mb` THEN
  ASM_REWRITE_TAC[ns_profSn; ns_profHc; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0;
                  REAL_SUB_LZERO; REAL_ADD_RID] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `eta:real`] NS_T46P410B_ETA_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[p410_Zs] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!S0 A B. abs(S0 + A + B - C - Hs * &4) <= M /\
    S0 = --A - B - d * pe + &4 * (&1 / &2 + h) * eta * P
    ==> abs(--C - Hs * &4 - d * pe + &4 * (&1 / &2 + h) * eta * P) <= M`) THEN
  EXISTS_TAC `--((&1 / &2 + h) * (&1 - &2 * eta * ns_pv Un (&0) eta) * ns_pv Un (&0) eta) -
              ((&1 / &2 - h) * eta + ns_dd eta * ns_pv Un (&0) eta) * ns_peta Un (&0) eta -
              ns_dd eta * real_derivative Pi0 eta +
              &4 * (&1 / &2 + h) * eta * Pi0 eta` THEN
  EXISTS_TAC `(&1 / &2 + h) * (&1 - &2 * eta * ns_pv Un (&0) eta) * ns_pv Un (&0) eta` THEN
  EXISTS_TAC `((&1 / &2 - h) * eta + ns_dd eta * ns_pv Un (&0) eta) * ns_peta Un (&0) eta` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NS_T46P410P3_ZS_ALG THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `abs(--((&1 / &2 + h) * (&1 - &2 * eta * ns_pv Un (&0) eta) * ns_pv Un (&0) eta) -
                   ((&1 / &2 - h) * eta + ns_dd eta * ns_pv Un (&0) eta) * ns_peta Un (&0) eta -
                   ns_dd eta * real_derivative Pi0 eta +
                   &4 * (&1 / &2 + h) * eta * Pi0 eta) <= Mb` THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REAL_ARITH_TAC);;

(* |Sq| and |Sn| of the constructed pair on [X1, X2].                          *)
let NS_T46P410P3_SQSN = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b x eta Mb fm dU Q Fmax.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ &4 <= Lam /\ tau <= &1 / &100 /\
     &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\ &0 <= dU /\ dU <= &1 / &100 /\ &0 <= Q /\
     &1 <= Mb /\
     &4 / Lam * exp t1 <= x /\ x <= &4 / Lam * exp(t1 + tau) /\ abs eta <= &1 /\
     p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
       (&110) dU Q Fmax /\
     p410b_nb h Pi0 Fn Un (&4 / Lam * exp(t1 + tau)) eta Mb fm /\
     &0 < ns_profa Fn (p410b_psi t1 k0 Lam x) eta
     ==> abs(ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) x eta)
           <= &5 + &2 * Mb + &5 * (Lam / sg + Q) /\
         abs(ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un)
               (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) x eta)
           <= &41 + &3 * Mb + &3 * Mb pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `x:real`] NS_T46P410P3_REG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `x:real`; `eta:real`] NS_T46P410P3_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `x:real`; `eta:real`] NS_T46P410P3_AB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `t1:real`; `k0:real`; `tau:real`;
                `Lam:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`;
                `b:real`; `&4 / Lam * exp(t1 + tau)`; `eta:real`; `Mb:real`; `fm:real`]
               NS_T46P410P3_ZS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `p410b_psi t1 k0 Lam x` o REWRITE_RULE[p410b_nb] o check (fun th ->
    can (find_term ((=) `p410b_nb`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o REWRITE_RULE[p410b_ce] o check (fun th ->
    can (find_term ((=) `p410b_ce`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `eta:real`] NS_T46P410B_ETA_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `eta:real`] NS_T46P410B_CHI_ZETA) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `cF = p410b_cF t1 k0 Lam Fn` THEN
  ABBREV_TAC `cU = p410b_cU t1 k0 tau Lam K Zs Fn Un` THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `eta:real`;
                `ns_pv cU x eta`; `ns_avg cU x eta`; `ns_avg_eta cU x eta`;
                `ns_profl cF x eta`; `ns_peta cF x eta / ns_pv cF x eta`;
                `ns_peta cF x eta / ns_pv cF x eta - Lam * p410_zeta h j0 sg eta`;
                `dU:real`; `Q:real`] NS_T46P410B_SQ_ALG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(SPECL [`h:real`; `j0:real`; `Pi0:real->real`; `eta:real`; `ns_profW h cU x eta`;
                  `x * ns_pX cU x eta`; `ns_pv cU x eta`; `ns_peta cU x eta`;
                  `ns_pv (p410_press Pi0 cF) x eta`; `ns_peta (p410_press Pi0 cF) x eta`;
                  `x * ns_pX (p410_press Pi0 cF) x eta`; `dU:real`] NS_T46P410B_SN_ALG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_profW] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_profSn; ns_profHc] THEN
    UNDISCH_TAC `abs(p410_Zs h j0 Pi0 eta) <= &40 + &3 * Mb + &3 * Mb pow 2` THEN
    UNDISCH_TAC `dU <= &1 / &100` THEN REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `abs(ns_profa cF x eta) <= Mb` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REAL_ARITH `abs x <= &1 * m ==> abs x <= m`) THEN
    MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_profl cF x eta) <= &1 + Mb / &2` ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46P410B_L_A] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_peta cF x eta / ns_pv cF x eta) <= Lam / sg + Q` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(Lam * p410_zeta h j0 sg eta) <= Lam * (&1 / sg)` MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(ns_profW h cU x eta * ns_profl cF x eta) <= &31 / &10 * (&1 + Mb / &2) /\
    abs(h * (&1 - &2 * eta * ns_pv cU x eta)) <= &1 / &100 * (&1 + &2 * (&1 * (&81 / &20 + &1 / &100))) /\
    abs(ns_profHc h cU x eta * ns_peta cF x eta / ns_pv cF x eta) <=
      (&1 / &2 + &1 * (&81 / &20 + &1 / &100)) * (Lam / sg + Q)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THENL
     [REWRITE_TAC[ns_profW] THEN ASM_REAL_ARITH_TAC;
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `abs y <= c ==> abs(&1 - &2 * y) <= &1 + &2 * c`) THEN
      MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[ns_profHc] THEN
      MATCH_MP_TAC(REAL_ARITH `abs a <= &1 / &2 /\ abs b <= c ==> abs(a + b) <= &1 / &2 + c`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_profSq] THEN ASM_REAL_ARITH_TAC);;

(* The integral forms of ps1m, ps2m split at X1 (INT_FORM at X1 and X).      *)
let NS_T46P410P3_INTS = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b X1 X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < X1 /\ X1 <= X /\ abs eta <= &1
     ==> ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta *
         (ns_Lh h eta * ns_profH (p410b_cF t1 k0 Lam Fn) X eta) =
         ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X1 eta *
         (ns_Lh h eta * ns_profH (p410b_cF t1 k0 Lam Fn) X1 eta) +
         real_integral (real_interval[X1,X])
           (\x. ns_profH (p410b_cF t1 k0 Lam Fn) x eta *
                ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) x eta) /\
         ns_bp_ps2m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
           (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta *
         (ns_Lh h eta * ns_profE (p410b_cF t1 k0 Lam Fn) X eta) =
         ns_bp_ps2m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
           (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X1 eta *
         (ns_Lh h eta * ns_profE (p410b_cF t1 k0 Lam Fn) X1 eta) +
         real_integral (real_interval[X1,X])
           (\x. ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                  (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) x eta) /\
         (\x. ns_profH (p410b_cF t1 k0 Lam Fn) x eta *
              ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) x eta)
           real_integrable_on real_interval[X1,X] /\
         (\x. ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) x eta)
           real_integrable_on real_interval[X1,X]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `K:real` o MATCH_MP NS_T46P410B_SET_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  ABBREV_TAC `cF = p410b_cF t1 k0 Lam Fn` THEN
  ABBREV_TAC `cU = p410b_cU t1 k0 tau Lam K Zs Fn Un` THEN
  ABBREV_TAC `P = p410_press Pi0 cF` THEN
  SUBGOAL_THEN `!x. &0 <= x ==> vector[x;eta]:real^2 IN p410b_H e` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x ==> &0 < ns_pv cF x eta` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `!X'. &0 < X'
                     ==> ns_bp_ps1m h cF cU X' eta * (ns_Lh h eta * ns_profH cF X' eta) =
                         real_integral (real_interval[&0,X'])
                           (\x. ns_profH cF x eta * ns_profSq h cF cU x eta) /\
                         ns_bp_ps2m h cF cU (ns_bp_press Pi0 cF) X' eta *
                         (ns_Lh h eta * ns_profE cF X' eta) =
                         real_integral (real_interval[&0,X'])
                           (\x. ns_profSn h cU P x eta)` ASSUME_TAC THENL
   [X_GEN_TAC `X':real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `p410b_H e`; `cF:real^2->real^1`;
                   `cU:real^2->real^1`; `X':real`; `eta:real`] NS_T46P410B_INT_FORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        X_GEN_TAC `x:real` THEN STRIP_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < ns_profH cF X' eta /\ &0 < ns_profE cF X' eta` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ns_profH; ns_profE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_DIV_RMUL THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `p410b_H e`; `cF:real^2->real^1`; `cU:real^2->real^1`;
                 `P:real^2->real^1`] NS_T46P410B_HSQ_SN_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `drop`)) (concl th) &&
      is_forall(concl th))) THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `(\x. ns_profH cF x eta * ns_profSq h cF cU x eta) real_integrable_on real_interval[&0,X] /\
    (\x. ns_profSn h cU P x eta) real_integrable_on real_interval[&0,X]` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THENL
     [MP_TAC(ISPECL [`p410b_H e`;
        `\w:real^2. lift(ns_profH cF (w$1) (w$2) * ns_profSq h cF cU (w$1) (w$2))`;
        `eta:real`; `real_interval[&0,X]`] NSMF_PV_CONT);
      MP_TAC(ISPECL [`p410b_H e`; `\w:real^2. lift(ns_profSn h cU P (w$1) (w$2))`;
        `eta:real`; `real_interval[&0,X]`] NSMF_PV_CONT)] THEN
    ASM_SIMP_TAC[IN_REAL_INTERVAL; ns_pv; VECTOR_2; LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_interval[X1,X] SUBSET real_interval[&0,X]` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `X:real` th) THEN MP_TAC(SPEC `X1:real` th)) o
    check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_bp_ps1m`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC(REAL_ARITH `a + b = c ==> c = a + b`) THEN
    MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `a + b = c ==> c = a + b`) THEN
    MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
    MAP_EVERY EXISTS_TAC [`&0`; `X:real`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
    MAP_EVERY EXISTS_TAC [`&0`; `X:real`] THEN ASM_REWRITE_TAC[]]);;

(* psi is nondecreasing and 1-Lipschitz.                                        *)
let NS_T46P410P3_PSI_LIP = prove
 (`!t1 k0 Lam a b.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\ a <= b
     ==> p410b_psi t1 k0 Lam a <= p410b_psi t1 k0 Lam b /\
         p410b_psi t1 k0 Lam b - p410b_psi t1 k0 Lam a <= b - a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_MONO_DERIV THEN EXISTS_TAC `p410b_psid t1 k0 Lam` THEN
    ASM_REWRITE_TAC[ETA_AX];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC NS_T46P410B_DERIV_BOUND THEN EXISTS_TAC `p410b_psid t1 k0 Lam` THEN
    ASM_REWRITE_TAC[ETA_AX]]);;

(* bs_n(psi) sqrt(psi / x) E(x) = 2 psi Un_X(psi).                            *)
let NS_T46P410P3_BQ = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b x eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &4 <= Lam /\ tau <= &1 / &100 /\
     &4 / Lam * exp t1 <= x /\ x <= &4 / Lam * exp(t1 + tau) /\ abs eta <= &1
     ==> (ns_profbs Fn Un (p410b_psi t1 k0 Lam x) eta * sqrt(p410b_psi t1 k0 Lam x / x)) *
         ns_profE (p410b_cF t1 k0 Lam Fn) x eta =
         &2 * (p410b_psi t1 k0 Lam x * ns_pX Un (p410b_psi t1 k0 Lam x) eta) /\
         &0 < ns_profE (p410b_cF t1 k0 Lam Fn) x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `x:real`] NS_T46P410P3_REG) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
      can (find_term ((=) `p410b_set`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `&0`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `x:real`; `eta:real`] NS_T46P410P3_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam x` THEN
  SUBGOAL_THEN `&0 < x /\ &0 < p` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt x /\ &0 < sqrt p /\ &0 < sqrt(&2)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_profbs; ns_profE] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SQRT_MUL; SQRT_DIV] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < ns_pv Fn p eta`; `&0 < sqrt x`; `&0 < sqrt p`; `&0 < sqrt(&2)`] THEN
    CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[]]);;

(* The algebra of the deviation increments.                                    *)
let NS_T46P410P3_D1_ALG = prove
 (`!P P1 A A1 rho kap R S T U d0 Mb.
     P = P1 * rho + kap /\ &0 <= rho /\ rho <= R /\ abs(rho - &1) <= S /\
     abs(P1 - A1) <= d0 /\ abs A1 <= Mb /\ abs(A1 - A) <= T /\ abs kap <= U
     ==> abs(P - A) <= d0 * R + Mb * S + T + U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs((P1 - A1) * rho) <= d0 * R /\ abs(A1 * (rho - &1)) <= Mb * S`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `P - A = (P1 - A1) * rho + A1 * (rho - &1) + (A1 - A) + kap` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46P410P3_D2_ALG = prove
 (`!Q B Q1 B1 sg k2 dl R d0 U V.
     Q + B = (Q1 + B1) * sg + k2 + dl /\ &0 <= sg /\ sg <= R /\
     abs(Q1 + B1) <= d0 /\ abs k2 <= U /\ abs dl <= V
     ==> abs(Q + B) <= d0 * R + U + V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs((Q1 + B1) * sg) <= d0 * R` MP_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* The ratio rho = H(X1) / H(X) = X1 F1 / (X FX).                              *)
let NS_T46P410P3_RHO_ALG = prove
 (`!X1 X F1 FX Mb fm Lam.
     &0 < X1 /\ X1 <= X /\ &4 / Lam <= X /\ &0 < Lam /\ &0 < fm /\ fm <= FX /\
     &0 <= F1 /\ F1 <= Mb /\ abs(F1 - FX) <= Mb * (X - X1)
     ==> &0 <= (&2 * X1 * F1) / (&2 * X * FX) /\
         (&2 * X1 * F1) / (&2 * X * FX) <= Mb / fm /\
         abs((&2 * X1 * F1) / (&2 * X * FX) - &1) <= (Mb / fm + Lam / &4) * (X - X1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X /\ &0 < FX` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * X1 * F1) / (&2 * X * FX) = (X1 / X) * (F1 / FX)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < FX` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= X1 / X /\ X1 / X <= &1 /\ &0 <= F1 / FX /\ F1 / FX <= Mb / fm`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46P410B_DIV_MONO2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REAL_ARITH `a * b <= &1 * c ==> a * b <= c`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `X1 / X * F1 / FX - &1 = (X1 / X) * ((F1 - FX) / FX) - (X - X1) / X`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < FX` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `abs((X1 / X) * ((F1 - FX) / FX)) <= &1 * ((Mb * (X - X1)) / fm)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_DIV] THEN
    MATCH_MP_TAC NS_T46P410B_DIV_MONO2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (X - X1) / X /\ (X - X1) / X <= (X - X1) * (Lam / &4)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `&1 <= Lam / &4 * X` MP_TAC THENL
     [UNDISCH_TAC `&4 / Lam <= X` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(X - X1) * &1 <= (X - X1) * (Lam / &4 * X)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN
  MAP_EVERY UNDISCH_TAC [`abs((X1 / X) * ((F1 - FX) / FX)) <= &1 * ((Mb * (X - X1)) / fm)`;
                         `(X - X1) / X <= (X - X1) * (Lam / &4)`; `&0 <= (X - X1) / X`] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_T46P410P3_NB_MONO = prove
 (`!h (Pi0:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) X X' eta Mb fm.
     p410b_nb h Pi0 Fn Un X' eta Mb fm /\ X <= X' ==> p410b_nb h Pi0 Fn Un X eta Mb fm`,
  REWRITE_TAC[p410b_nb] THEN MESON_TAC[REAL_LE_TRANS]);;

(* d1 = ps1 - a_n(psi) on [X1, X2] from its value at X1 (P1_D1).               *)
let NS_T46P410P3_D1 = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b X eta Mb fm dU Q Fmax.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ &4 <= Lam /\ tau <= &1 / &100 /\
     &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\ &0 <= dU /\ dU <= &1 / &100 /\ &0 <= Q /\
     &1 <= Mb /\ &0 < fm /\ abs eta <= &1 /\
     &4 / Lam * exp t1 <= X /\ X <= &4 / Lam * exp(t1 + tau) /\
     p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
       (&110) dU Q Fmax /\
     p410b_nb h Pi0 Fn Un (&4 / Lam * exp(t1 + tau)) eta Mb fm /\
     (!p q. &4 / Lam <= p /\ p <= q /\ q <= &4 / Lam * exp(t1 + tau)
            ==> abs(ns_pv Fn q eta - ns_pv Fn p eta) <= Mb * (q - p) /\
                abs(ns_profa Fn q eta - ns_profa Fn p eta) <= Mb * (q - p)) /\
     (!p. &4 / Lam <= p /\ p <= &4 / Lam * exp(t1 + tau) ==> &0 < ns_profa Fn p eta)
     ==> abs(ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta -
             ns_profa Fn (p410b_psi t1 k0 Lam X) eta) <=
         &70 * Mb pow 4 / fm pow 2 * t1 +
         Mb * (Mb / fm + Lam / &4 + &1 + &2 * (&5 + &2 * Mb + &5 * (Lam / sg + Q)) / fm) *
         (X - &4 / Lam * exp t1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  SUBGOAL_THEN `&0 < &4 / Lam /\ &4 / Lam * exp t1 <= &4 / Lam * exp(t1 + tau)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `&4 / Lam * exp t1`]
               NS_T46P410P3_REG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `X:real`] NS_T46P410P3_REG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `log((&4 / Lam * exp t1) * Lam / &4) = t1` ASSUME_TAC THENL
   [SUBGOAL_THEN `(&4 / Lam * exp t1) * Lam / &4 = exp t1` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; REWRITE_TAC[LOG_EXP]];
    ALL_TAC] THEN
  (* the deviation at X1 *)
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `&4 / Lam * exp t1`; `eta:real`; `Mb:real`; `fm:real`] NS_T46P410B_P1_D1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL] THEN MATCH_MP_TAC NS_T46P410P3_NB_MONO THEN
    EXISTS_TAC `&4 / Lam * exp(t1 + tau)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `d0 = &70 * Mb pow 3 / fm * t1` THEN
  SUBGOAL_THEN `&0 <= d0 /\
                abs(ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                      (&4 / Lam * exp t1) eta -
                    ns_profa Fn (p410b_psi t1 k0 Lam (&4 / Lam * exp t1)) eta) <= d0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= d0` ASSUME_TAC THENL
     [EXPAND_TAC "d0" THEN NS_T46P410B_POS_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&70 * Mb pow 3 / fm * t1 * (&1 - k0)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= d0 * k0` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "d0" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* fields at X1 and X; psi monotone *)
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `&4 / Lam * exp t1`; `eta:real`] NS_T46P410P3_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`] NS_T46P410P3_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `&4 / Lam * exp t1`; `X:real`]
               NS_T46P410P3_PSI_LIP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `X1 = &4 / Lam * exp t1` THEN
  ABBREV_TAC `X2 = &4 / Lam * exp(t1 + tau)` THEN
  ABBREV_TAC `p1 = p410b_psi t1 k0 Lam X1` THEN
  ABBREV_TAC `pX = p410b_psi t1 k0 Lam X` THEN
  (* natural bounds at p1 and pX *)
  FIRST_ASSUM(MP_TAC o SPEC `p1:real` o REWRITE_RULE[p410b_nb] o check (fun th ->
    can (find_term ((=) `p410b_nb`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `pX:real` o REWRITE_RULE[p410b_nb] o check (fun th ->
    can (find_term ((=) `p410b_nb`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`p1:real`; `pX:real`] o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `ns_profa Fn q eta`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  (* the integral identity and the bound of its increment *)
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X1:real`; `X:real`; `eta:real`] NS_T46P410P3_INTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `SqB = &5 + &2 * Mb + &5 * (Lam / sg + Q)` THEN
  SUBGOAL_THEN `&0 <= SqB` ASSUME_TAC THENL
   [EXPAND_TAC "SqB" THEN
    SUBGOAL_THEN `&0 <= Lam / sg` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `J = real_integral (real_interval[X1,X])
                    (\x. ns_profH (p410b_cF t1 k0 Lam Fn) x eta *
                         ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) x eta)` THEN
  SUBGOAL_THEN `abs J <= ((&2 * X * Mb) * SqB) * (X - X1)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN MATCH_MP_TAC NS_T46P410B_INT_SPLIT_BOUND0 THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `t:real`; `eta:real`] NS_T46P410P3_FIELDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `tau:real`;
                  `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                  `e:real`; `b:real`; `t:real`; `eta:real`; `Mb:real`; `fm:real`; `dU:real`; `Q:real`;
                  `Fmax:real`] NS_T46P410P3_SQSN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `&0 < ns_profa Fn p eta`)) (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `p410b_psi t1 k0 Lam t` o REWRITE_RULE[p410b_nb] o check (fun th ->
      can (find_term ((=) `p410b_nb`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[ns_profH] THEN
    SUBGOAL_THEN `&2 * t * ns_pv Fn (p410b_psi t1 k0 Lam t) eta <= &2 * X * Mb` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= &2 * t * ns_pv Fn (p410b_psi t1 k0 Lam t) eta` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the algebra *)
  MP_TAC(SPECL [`h:real`; `j0:real`; `eta:real`] NS_T46P410B_ETA_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  UNDISCH_TAC `ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta *
               (ns_Lh h eta * ns_profH (p410b_cF t1 k0 Lam Fn) X eta) =
               ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X1 eta *
               (ns_Lh h eta * ns_profH (p410b_cF t1 k0 Lam Fn) X1 eta) + J` THEN
  ASM_REWRITE_TAC[ns_profH] THEN DISCH_TAC THEN
  ABBREV_TAC `P = ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta` THEN
  ABBREV_TAC `P1 = ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X1 eta` THEN
  ABBREV_TAC `F1 = ns_pv Fn p1 eta` THEN
  ABBREV_TAC `FX = ns_pv Fn pX eta` THEN
  ABBREV_TAC `L = ns_Lh h eta` THEN
  MP_TAC(SPECL [`X1:real`; `X:real`; `F1:real`; `FX:real`; `Mb:real`; `fm:real`; `Lam:real`]
               NS_T46P410P3_RHO_ALG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Mb * (pX - p1)` THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`P:real`; `P1:real`; `ns_profa Fn pX eta`; `ns_profa Fn p1 eta`;
                `(&2 * X1 * F1) / (&2 * X * FX)`; `J / (L * &2 * X * FX)`;
                `Mb / fm`; `(Mb / fm + Lam / &4) * (X - X1)`; `Mb * (X - X1)`;
                `&2 * Mb * SqB * (X - X1) / fm`; `d0:real`; `Mb:real`] NS_T46P410P3_D1_ALG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `P * L * &2 * X * FX = P1 * L * &2 * X1 * F1 + J` THEN
      SUBGOAL_THEN `&0 < L /\ &0 < X /\ &0 < FX` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Mb * (pX - p1)` THEN CONJ_TAC THENL
       [ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(((&2 * X * Mb) * SqB) * (X - X1)) / ((&49 / &50) * (&2 * X * fm))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410B_DIV_BOUND THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
           [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
            REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
            ASM_REAL_ARITH_TAC]];
        SUBGOAL_THEN `&0 <= Mb * SqB * (X - X1) / fm` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
          ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `(((&2 * X * Mb) * SqB) * (X - X1)) / ((&49 / &50) * (&2 * X * fm)) =
                      &50 / &49 * (Mb * SqB * (X - X1) / fm)` SUBST1_TAC THENL
         [SUBGOAL_THEN `&0 < X` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          UNDISCH_TAC `&0 < fm` THEN CONV_TAC REAL_FIELD;
          REAL_ARITH_TAC]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
  EXPAND_TAC "d0" THEN UNDISCH_TAC `&0 < fm` THEN CONV_TAC REAL_FIELD);;

(* 1 / Lam <= sqrt(2 X) for X >= 4 / Lam, Lam >= 4.                             *)
let NS_T46P410P3_SQRT_LB = prove
 (`!Lam X. &4 <= Lam /\ &4 / Lam <= X ==> &1 / Lam <= sqrt(&2 * X)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
  SUBGOAL_THEN `&0 <= &1 / Lam /\ &1 / Lam <= &8` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&4 <= Lam ==> &0 < Lam`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 / Lam) * (&1 / Lam) <= &8 * (&1 / Lam)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `&4 / Lam <= X` THEN REWRITE_TAC[REAL_POW_2; real_div] THEN REAL_ARITH_TAC);;

(* d2 = ps2 + bs_n(psi) sqrt(psi / X) on [X1, X2] from its value at X1 (P1_D2). *)
let NS_T46P410P3_D2 = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b X eta Mb fm dU Q Fmax.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ &4 <= Lam /\ tau <= &1 / &100 /\
     &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\ &0 <= dU /\ dU <= &1 / &100 /\ &0 <= Q /\
     &1 <= Mb /\ &0 < fm /\ abs eta <= &1 /\
     &4 / Lam * exp t1 <= X /\ X <= &4 / Lam * exp(t1 + tau) /\
     p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
       (&110) dU Q Fmax /\
     p410b_nb h Pi0 Fn Un (&4 / Lam * exp(t1 + tau)) eta Mb fm /\
     (!p q. &4 / Lam <= p /\ p <= q /\ q <= &4 / Lam * exp(t1 + tau)
            ==> abs(q * ns_pX Un q eta - p * ns_pX Un p eta) <= Mb * (q - p)) /\
     (!p. &4 / Lam <= p /\ p <= &4 / Lam * exp(t1 + tau) ==> &0 < ns_profa Fn p eta)
     ==> abs(ns_bp_ps2m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
               (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta +
             ns_profbs Fn Un (p410b_psi t1 k0 Lam X) eta * sqrt(p410b_psi t1 k0 Lam X / X)) <=
         &70 * Mb pow 4 / fm pow 2 * t1 +
         (&2 * (&41 + &3 * Mb + &3 * Mb pow 2) + &2 * Mb) * Lam / fm * (X - &4 / Lam * exp t1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  SUBGOAL_THEN `&0 < &4 / Lam /\ &4 / Lam * exp t1 <= &4 / Lam * exp(t1 + tau)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `&4 / Lam * exp t1`]
               NS_T46P410P3_REG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `X:real`] NS_T46P410P3_REG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `log((&4 / Lam * exp t1) * Lam / &4) = t1` ASSUME_TAC THENL
   [SUBGOAL_THEN `(&4 / Lam * exp t1) * Lam / &4 = exp t1` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; REWRITE_TAC[LOG_EXP]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `&4 / Lam * exp t1`; `eta:real`; `Mb:real`; `fm:real`] NS_T46P410B_P1_D2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL] THEN MATCH_MP_TAC NS_T46P410P3_NB_MONO THEN
    EXISTS_TAC `&4 / Lam * exp(t1 + tau)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `d0 = &70 * Mb pow 3 / fm * t1` THEN
  SUBGOAL_THEN `&0 <= d0 /\
                abs(ns_bp_ps2m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                      (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) (&4 / Lam * exp t1) eta +
                    ns_profbs Fn Un (p410b_psi t1 k0 Lam (&4 / Lam * exp t1)) eta *
                    sqrt(p410b_psi t1 k0 Lam (&4 / Lam * exp t1) / (&4 / Lam * exp t1))) <= d0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= d0` ASSUME_TAC THENL
     [EXPAND_TAC "d0" THEN NS_T46P410B_POS_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&70 * Mb pow 3 / fm * t1 * (&1 - k0)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= d0 * k0` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "d0" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `&4 / Lam * exp t1`; `eta:real`] NS_T46P410P3_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`] NS_T46P410P3_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `&4 / Lam * exp t1`; `eta:real`] NS_T46P410P3_BQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`] NS_T46P410P3_BQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `&4 / Lam * exp t1`; `X:real`]
               NS_T46P410P3_PSI_LIP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Lam:real`; `X:real`] NS_T46P410P3_SQRT_LB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ABBREV_TAC `X1 = &4 / Lam * exp t1` THEN
  ABBREV_TAC `X2 = &4 / Lam * exp(t1 + tau)` THEN
  ABBREV_TAC `p1 = p410b_psi t1 k0 Lam X1` THEN
  ABBREV_TAC `pX = p410b_psi t1 k0 Lam X` THEN
  FIRST_ASSUM(MP_TAC o SPEC `p1:real` o REWRITE_RULE[p410b_nb] o check (fun th ->
    can (find_term ((=) `p410b_nb`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `pX:real` o REWRITE_RULE[p410b_nb] o check (fun th ->
    can (find_term ((=) `p410b_nb`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`p1:real`; `pX:real`] o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `q * ns_pX Un q eta`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X1:real`; `X:real`; `eta:real`] NS_T46P410P3_INTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `SnB = &41 + &3 * Mb + &3 * Mb pow 2` THEN
  SUBGOAL_THEN `&0 <= SnB` ASSUME_TAC THENL
   [EXPAND_TAC "SnB" THEN MP_TAC(SPEC `Mb:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `J = real_integral (real_interval[X1,X])
                    (\x. ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                           (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) x eta)` THEN
  SUBGOAL_THEN `abs J <= SnB * (X - X1)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN MATCH_MP_TAC NS_T46P410B_INT_SPLIT_BOUND0 THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `t:real`; `eta:real`] NS_T46P410P3_FIELDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `tau:real`;
                  `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                  `e:real`; `b:real`; `t:real`; `eta:real`; `Mb:real`; `fm:real`; `dU:real`; `Q:real`;
                  `Fmax:real`] NS_T46P410P3_SQSN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `&0 < ns_profa Fn p eta`)) (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `eta:real`] NS_T46P410B_ETA_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `Q2 = ns_bp_ps2m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                     (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta` THEN
  ABBREV_TAC `Q1 = ns_bp_ps2m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                     (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X1 eta` THEN
  ABBREV_TAC `E = ns_profE (p410b_cF t1 k0 Lam Fn) X eta` THEN
  ABBREV_TAC `E1 = ns_profE (p410b_cF t1 k0 Lam Fn) X1 eta` THEN
  ABBREV_TAC `B = ns_profbs Fn Un pX eta * sqrt(pX / X)` THEN
  ABBREV_TAC `B1 = ns_profbs Fn Un p1 eta * sqrt(p1 / X1)` THEN
  ABBREV_TAC `L = ns_Lh h eta` THEN
  ABBREV_TAC `F1 = ns_pv Fn p1 eta` THEN
  ABBREV_TAC `FX = ns_pv Fn pX eta` THEN
  SUBGOAL_THEN `E = sqrt(&2 * X) * FX /\ E1 = sqrt(&2 * X1) * F1` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["E"; "E1"] THEN REWRITE_TAC[ns_profE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < L /\ &0 < sqrt(&2 * X) /\ fm / Lam <= E /\ &0 < E1` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `fm / Lam = (&1 / Lam) * fm` SUBST1_TAC THENL
       [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < fm / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Q2:real`; `B:real`; `Q1:real`; `B1:real`; `E1 / E`; `J / (L * E)`;
                `&2 * (pX * ns_pX Un pX eta - p1 * ns_pX Un p1 eta) / E`;
                `Mb / fm`; `d0:real`; `&2 * SnB * Lam * (X - X1) / fm`;
                `&2 * Mb * Lam * (X - X1) / fm`] NS_T46P410P3_D2_ALG) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `Q2 * L * E = Q1 * L * E1 + J` THEN
      UNDISCH_TAC `B * E = &2 * (pX * ns_pX Un pX eta)` THEN
      UNDISCH_TAC `B1 * E1 = &2 * (p1 * ns_pX Un p1 eta)` THEN
      SUBGOAL_THEN `&0 < L /\ &0 < E` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(sqrt(&2 * X) * Mb) / (sqrt(&2 * X) * fm)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410B_DIV_MONO2 THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
           [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
          MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
            MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC;
            ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
          MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < sqrt(&2 * X)` THEN
        UNDISCH_TAC `&0 < fm` THEN CONV_TAC REAL_FIELD];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(SnB * (X - X1)) / ((&49 / &50) * (fm / Lam))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410B_DIV_BOUND THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
        SUBGOAL_THEN `&0 <= SnB * Lam * (X - X1) / fm` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
          CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN MATCH_MP_TAC REAL_LE_DIV THEN
          ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `(SnB * (X - X1)) / ((&49 / &50) * (fm / Lam)) =
                      &50 / &49 * (SnB * Lam * (X - X1) / fm)` SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < fm` THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD;
          REAL_ARITH_TAC]];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&2 * (Mb * (X - X1))) / (fm / Lam)` THEN CONJ_TAC THENL
       [SUBGOAL_THEN `&2 * (pX * ns_pX Un pX eta - p1 * ns_pX Un p1 eta) / E =
                      (&2 * (pX * ns_pX Un pX eta - p1 * ns_pX Un p1 eta)) / E` SUBST1_TAC THENL
         [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC NS_T46P410B_DIV_BOUND THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Mb * (pX - p1)` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < fm` THEN UNDISCH_TAC `&0 < Lam` THEN
        CONV_TAC REAL_FIELD]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
  EXPAND_TAC "d0" THEN UNDISCH_TAC `&0 < fm` THEN CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* Fragment f4: the relaxed cone at a point of (X1, X2] and NS_T46P410B_P3.  *)
(* Pc = (1 - th)(ps1 + ts_n' ps2) + th (ps1 + ts_f ps2) > 2 (both brackets  *)
(* > 2) and vs = a (1 + ts^2) <= k0 a_n (1 + T^2) < 2 < U(Pc, Jc).           *)
(* ========================================================================= *)

(* The relaxed cone from a convex decomposition of ts and a small shear.      *)
let NS_T46P410P3_RELAXED = prove
 (`!a bs ps1 ps2 k0 an tn tf th Tb.
     &0 < k0 /\ &0 < an /\ a = k0 * an /\ --bs / a = (&1 - th) * tn + th * tf /\
     &0 <= th /\ th <= &1 /\
     &2 < ps1 + tn * ps2 /\ &2 < ps1 + tf * ps2 /\
     abs tn <= Tb /\ abs tf <= Tb /\ k0 * an * (&1 + Tb pow 2) < &2
     ==> ns_relaxed_cone a bs ps1 ps2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `ts = --bs / a` THEN
  SUBGOAL_THEN `bs = --(a * ts)` ASSUME_TAC THENL
   [EXPAND_TAC "ts" THEN UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&2 < ps1 + ts * ps2` ASSUME_TAC THENL
   [SUBGOAL_THEN `ps1 + ts * ps2 = (&1 - th) * (ps1 + tn * ps2) + th * (ps1 + tf * ps2)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `m = min (ps1 + tn * ps2 - &2) (ps1 + tf * ps2 - &2)` THEN
    SUBGOAL_THEN `&0 < m /\ m <= ps1 + tn * ps2 - &2 /\ m <= ps1 + tf * ps2 - &2`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&1 - th) * m <= (&1 - th) * (ps1 + tn * ps2 - &2) /\
                  th * m <= th * (ps1 + tf * ps2 - &2)` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < m` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs ts <= Tb` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abs((&1 - th) * tn) <= (&1 - th) * Tb /\ abs(th * tf) <= th * Tb`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ts pow 2 <= Tb pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN UNDISCH_TAC `abs ts <= Tb` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_relaxed_cone] THEN REWRITE_TAC[ASSUME `--bs / a = ts`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&2` THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC NS_CONE_U_GT_2 THEN
    FIRST_ASSUM ACCEPT_TAC] THEN
  REWRITE_TAC[ASSUME `bs = --(a * ts)`] THEN
  SUBGOAL_THEN `a + (--(a * ts)) pow 2 / a = a * (&1 + ts pow 2)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `a * (&1 + ts pow 2) <= a * (&1 + Tb pow 2)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `k0 * an * (&1 + Tb pow 2) < &2` THEN UNDISCH_TAC `a = k0 * an` THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN REAL_ARITH_TAC);;

(* The natural bracket: ps1 + ts_n' ps2 > 2.                                  *)
let NS_T46P410P3_PN_ALG = prove
 (`!an bs s d1 d2 Mb c.
     &0 < an /\ an <= Mb /\ abs(bs / an) <= Mb /\ &0 < c /\ &2 + &2 * c <= an + bs pow 2 / an /\
     &0 <= s /\ s <= &1 /\ abs d1 + Mb * abs d2 + Mb pow 3 * (&1 - s) <= c
     ==> &2 < (an + d1) + (--(bs * sqrt s) / an) * (--(bs * sqrt s) + d2) /\
         abs(--(bs * sqrt s) / an) <= Mb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= sqrt s /\ sqrt s <= &1 /\ sqrt s pow 2 = s` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC RAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(--(bs * sqrt s) / an) <= Mb` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `--(x * y) / z = --((x / z) * y)`; REAL_ABS_NEG] THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= Mb * &1 ==> abs x <= Mb`) THEN
    MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= bs pow 2 / an /\ bs pow 2 / an <= Mb pow 3` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `bs pow 2 / an = abs(bs / an) pow 2 * an` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW2_ABS] THEN UNDISCH_TAC `&0 < an` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `Mb pow 3 = Mb pow 2 * Mb`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(bs pow 2 / an) * (&1 - s) <= Mb pow 3 * (&1 - s)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs((--(bs * sqrt s) / an) * d2) <= Mb * abs d2` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(an + d1) + (--(bs * sqrt s) / an) * (--(bs * sqrt s) + d2) =
                (an + bs pow 2 / an) - (bs pow 2 / an) * (&1 - s) + d1 +
                (--(bs * sqrt s) / an) * d2` SUBST1_TAC THENL
   [UNDISCH_TAC `sqrt s pow 2 = s` THEN UNDISCH_TAC `&0 < an` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* 1 - psi(x)/x <= Ea <= t1 + tau on [X1, X2].                                   *)
let NS_T46P410P3_PSI_RATIO = prove
 (`!t1 k0 tau Lam x.
     &0 < t1 /\ t1 <= &1 / &100 /\ &0 < tau /\ tau <= &1 / &100 /\ &0 <= k0 /\ k0 <= &1 /\
     &4 <= Lam /\ &4 / Lam * exp t1 <= x /\ x <= &4 / Lam * exp(t1 + tau)
     ==> &0 < p410b_psi t1 k0 Lam x / x /\ p410b_psi t1 k0 Lam x / x <= &1 /\
         &1 - p410b_psi t1 k0 Lam x / x <= t1 + tau`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `x:real`] NS_T46P410P3_REG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EAX_PROPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p410b_psi t1 k0 Lam x / x = exp(--(p410b_lg Lam (p410b_Ea t1 k0 Lam) x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[p410b_psi] THEN UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ABBREV_TAC `Ex = p410b_lg Lam (p410b_Ea t1 k0 Lam) x` THEN
  SUBGOAL_THEN `&0 <= Ex /\ Ex <= t1 + tau` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Ex" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `log(x * Lam / &4) * p410b_lg Lam (p410b_ea t1 k0 Lam) x` THEN CONJ_TAC THENL
     [EXPAND_TAC "Ex" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `log(x * Lam / &4) * (&1 - k0) <= log(x * Lam / &4) * &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_EXP_POS_LT];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(SPEC `--Ex` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC]);;

(* |ts_f| = K |Zs| E / X <= 2 K Z Mb Lam.                                        *)
let NS_T46P410P3_TF_BOUND = prove
 (`!K Zs Z Mb Lam X Fp.
     &0 <= K /\ abs Zs <= Z /\ &0 < Fp /\ Fp <= Mb /\ &0 < X /\ &0 < Lam /\
     &1 / Lam <= sqrt(&2 * X)
     ==> abs(K * Zs * (sqrt(&2 * X) * Fp) / X) <= &2 * K * Z * Mb * Lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * X) /\ sqrt(&2 * X) pow 2 = &2 * X` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(sqrt(&2 * X) * Fp) / X <= &2 * Mb * Lam /\ &0 <= (sqrt(&2 * X) * Fp) / X`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_LE_DIV THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `&1 <= Lam * sqrt(&2 * X)` ASSUME_TAC THENL
     [UNDISCH_TAC `&1 / Lam <= sqrt(&2 * X)` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `sqrt(&2 * X) * Fp <= sqrt(&2 * X) * Mb` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(Mb * sqrt(&2 * X)) * &1 <= (Mb * sqrt(&2 * X)) * (Lam * sqrt(&2 * X))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(Mb * sqrt(&2 * X)) * (Lam * sqrt(&2 * X)) = (&2 * Mb * Lam) * X` MP_TAC THENL
     [UNDISCH_TAC `sqrt(&2 * X) pow 2 = &2 * X` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `K * Zs * (s * f) / X = (K * Zs) * ((s * f) / X)`] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs K * abs Zs <= K * Z` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `&0 <= K ==> abs K = K`] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abs K * abs Zs) * abs((sqrt(&2 * X) * Fp) / X) <= (K * Z) * (&2 * Mb * Lam)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`];
    REAL_ARITH_TAC]);;

(* The cone at a point of [X1, X2] under explicit smallness conditions.        *)
let NS_T46P410P3_CONE_PT = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b X eta Mb fm c dU Q Fmax Z.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ &4 <= Lam /\ tau <= &1 / &100 /\
     &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\ &0 <= dU /\ dU <= &1 / &100 /\ &0 <= Q /\
     &1 <= Mb /\ &0 < fm /\ &0 < c /\ &0 <= K /\ abs eta <= &1 /\ abs(Zs eta) <= Z /\
     &4 / Lam * exp t1 <= X /\ X <= &4 / Lam * exp(t1 + tau) /\
     p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
       (&110) dU Q Fmax /\
     p410b_nb h Pi0 Fn Un (&4 / Lam * exp(t1 + tau)) eta Mb fm /\
     (!p q. &4 / Lam <= p /\ p <= q /\ q <= &4 / Lam * exp(t1 + tau)
            ==> abs(ns_pv Fn q eta - ns_pv Fn p eta) <= Mb * (q - p) /\
                abs(ns_profa Fn q eta - ns_profa Fn p eta) <= Mb * (q - p) /\
                abs(q * ns_pX Un q eta - p * ns_pX Un p eta) <= Mb * (q - p)) /\
     (!p. &4 / Lam <= p /\ p <= &4 / Lam * exp(t1 + tau)
          ==> &0 < ns_profa Fn p eta /\
              &2 + &2 * c <= ns_profa Fn p eta + ns_profbs Fn Un p eta pow 2 / ns_profa Fn p eta /\
              abs(ns_profbs Fn Un p eta / ns_profa Fn p eta) <= Mb) /\
     &2 + c <=
     ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta +
     K * Zs eta *
     ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
       (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta / ns_Lh h eta /\
     Mb pow 3 * (t1 + tau) +
     (&70 * Mb pow 4 / fm pow 2 * t1 +
      Mb * (Mb / fm + Lam / &4 + &1 + &2 * (&5 + &2 * Mb + &5 * (Lam / sg + Q)) / fm) *
      (X - &4 / Lam * exp t1)) +
     Mb * (&70 * Mb pow 4 / fm pow 2 * t1 +
           (&2 * (&41 + &3 * Mb + &3 * Mb pow 2) + &2 * Mb) * Lam / fm *
           (X - &4 / Lam * exp t1)) <= c /\
     k0 * Mb * (&1 + (Mb + &2 * K * Z * Mb * Lam) pow 2) < &2
     ==> ns_bp_relm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                    (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_bp_relm] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `X:real`] NS_T46P410P3_REG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`] NS_T46P410P3_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `p410b_psi t1 k0 Lam X` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `&2 + &2 * c`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `X:real`; `eta:real`] NS_T46P410P3_AB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(!p q. &4 / Lam <= p /\ p <= q /\ q <= &4 / Lam * exp(t1 + tau)
           ==> abs(ns_pv Fn q eta - ns_pv Fn p eta) <= Mb * (q - p) /\
               abs(ns_profa Fn q eta - ns_profa Fn p eta) <= Mb * (q - p)) /\
    (!p q. &4 / Lam <= p /\ p <= q /\ q <= &4 / Lam * exp(t1 + tau)
           ==> abs(q * ns_pX Un q eta - p * ns_pX Un p eta) <= Mb * (q - p)) /\
    (!p. &4 / Lam <= p /\ p <= &4 / Lam * exp(t1 + tau) ==> &0 < ns_profa Fn p eta)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`p:real`; `q:real`] o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `q * ns_pX Un q eta`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:real`; `q:real`] o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `q * ns_pX Un q eta`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `p:real` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `&2 + &2 * c`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `tau:real`;
                `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                `e:real`; `b:real`; `X:real`; `eta:real`; `Mb:real`; `fm:real`; `dU:real`; `Q:real`;
                `Fmax:real`] NS_T46P410P3_D1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `tau:real`;
                `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                `e:real`; `b:real`; `X:real`; `eta:real`; `Mb:real`; `fm:real`; `dU:real`; `Q:real`;
                `Fmax:real`] NS_T46P410P3_D2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `X:real`] NS_T46P410P3_PSI_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `p410b_psi t1 k0 Lam X` o REWRITE_RULE[p410b_nb] o check (fun th ->
    can (find_term ((=) `p410b_nb`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`Lam:real`; `X:real`] NS_T46P410P3_SQRT_LB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam X` THEN
  ABBREV_TAC `an = ns_profa Fn p eta` THEN
  ABBREV_TAC `bn = ns_profbs Fn Un p eta` THEN
  ABBREV_TAC `ps1 = ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta` THEN
  ABBREV_TAC `ps2 = ns_bp_ps2m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                      (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta` THEN
  ABBREV_TAC `DB1 = &70 * Mb pow 4 / fm pow 2 * t1 +
      Mb * (Mb / fm + Lam / &4 + &1 + &2 * (&5 + &2 * Mb + &5 * (Lam / sg + Q)) / fm) *
      (X - &4 / Lam * exp t1)` THEN
  ABBREV_TAC `DB2 = &70 * Mb pow 4 / fm pow 2 * t1 +
           (&2 * (&41 + &3 * Mb + &3 * Mb pow 2) + &2 * Mb) * Lam / fm *
           (X - &4 / Lam * exp t1)` THEN
  MP_TAC(SPECL [`an:real`; `bn:real`; `p / X`; `ps1 - an`; `ps2 + bn * sqrt(p / X)`;
                `Mb:real`; `c:real`] NS_T46P410P3_PN_ALG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `Mb * abs(ps2 + bn * sqrt(p / X)) <= Mb * DB2 /\
                  Mb pow 3 * (&1 - p / X) <= Mb pow 3 * (t1 + tau)` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    STRIP_TAC] THEN
  MATCH_MP_TAC NS_T46P410P3_RELAXED THEN
  MAP_EVERY EXISTS_TAC [`k0:real`; `an:real`; `--(bn * sqrt(p / X)) / an`;
    `K * Zs eta * ns_profE (p410b_cF t1 k0 Lam Fn) X eta / X`;
    `p410b_st((log(X * Lam / &4) - t1) / tau)`; `Mb + &2 * K * Z * Mb * Lam`] THEN
  SUBGOAL_THEN `&0 <= &2 * K * Z * Mb * Lam` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= Z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    NS_T46P410B_POS_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[NS_T46P410B_ST_BOUNDS];
    REWRITE_TAC[NS_T46P410B_ST_BOUNDS];
    UNDISCH_TAC `&2 < (an + (ps1 - an)) +
                 --(bn * sqrt(p / X)) / an * (--(bn * sqrt(p / X)) + ps2 + bn * sqrt(p / X))` THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `(K * Zs eta * ns_profE (p410b_cF t1 k0 Lam Fn) X eta / X) * ps2 =
                  K * Zs eta *
                  ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                    (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta / ns_Lh h eta`
    SUBST1_TAC THENL
     [EXPAND_TAC "ps2" THEN REWRITE_TAC[ns_bp_ps2m] THEN
      MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      SUBGOAL_THEN `&0 < ns_profE (p410b_cF t1 k0 Lam Fn) X eta` MP_TAC THENL
       [REWRITE_TAC[ns_profE] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < X` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&0 < ns_Lh h eta` THEN CONV_TAC REAL_FIELD;
      ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_profE] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * K * Z * Mb * Lam` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410P3_TF_BOUND THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `k0 * Mb * (&1 + (Mb + &2 * K * Z * Mb * Lam) pow 2)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `Mb + &2 * K * Z * Mb * Lam` REAL_LE_POW_2) THEN REAL_ARITH_TAC]);;

(* X - X1 <= X2 - X1 <= 4 tau.                                                    *)
let NS_T46P410P3_DX = prove
 (`!t1 tau Lam X.
     &0 < t1 /\ t1 <= &1 / &100 /\ &0 < tau /\ tau <= &1 / &100 /\ &4 <= Lam /\
     &4 / Lam * exp t1 <= X /\ X <= &4 / Lam * exp(t1 + tau)
     ==> &0 <= X - &4 / Lam * exp t1 /\ X - &4 / Lam * exp t1 <= &4 * tau`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &4 / Lam /\ &4 / Lam <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&4 <= Lam ==> &0 < Lam`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp t1 <= &2 /\ exp tau - &1 <= &2 * tau` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `t1:real` REAL_EXP_BOUND_LEMMA) THEN ANTS_TAC THENL
       [CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      MP_TAC(SPEC `tau:real` REAL_EXP_BOUND_LEMMA) THEN ANTS_TAC THENL
       [CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam * exp(t1 + tau) - &4 / Lam * exp t1 =
                (&4 / Lam * exp t1) * (exp tau - &1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&4 / Lam * exp t1) * (exp tau - &1) <= (&1 * &2) * (&2 * tau)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      MP_TAC(SPEC `tau:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ASM_REAL_ARITH_TAC]);;

(* The total error is linear in t1, tau, X - X1.                                   *)
let NS_T46P410P3_ERR_ALG = prove
 (`!m3 A1 B1 B2 Mb t1 tau dl ep c.
     &0 <= m3 /\ &0 <= A1 /\ &0 <= B1 /\ &0 <= B2 /\ &0 <= Mb /\
     &0 <= t1 /\ t1 <= ep /\ &0 <= tau /\ tau <= ep /\ &0 <= dl /\ dl <= &4 * ep /\
     (&2 * m3 + A1 * (&1 + Mb) + &4 * B1 + &4 * Mb * B2) * ep <= c
     ==> m3 * (t1 + tau) + (A1 * t1 + B1 * dl) + Mb * (A1 * t1 + B2 * dl) <= c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `m3 * t1 <= m3 * ep /\ m3 * tau <= m3 * ep /\ A1 * t1 <= A1 * ep /\
                B1 * dl <= B1 * (&4 * ep) /\ (Mb * A1) * t1 <= (Mb * A1) * ep /\
                (Mb * B2) * dl <= (Mb * B2) * (&4 * ep)` MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* NS_T46P410B_P3: the relaxed cone on (X0 e^t1, X0 e^(t1+tau)], paper      *)
(* Lemma B.4 and Prop B.5.  ep0 = min(1/100, c / C0, 1 / (Mb (1 + Tb^2)))    *)
(* with the explicit constants C0, Tb below.                                 *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_P3 = prove
 (`!h (Pi0:real->real) j0 sg Lam K Mb fm c dU Q Fmax Z.
     &0 < h /\ h < &1 / &100 /\ &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\ &4 <= Lam /\
     &0 <= K /\ &1 <= Mb /\ &0 < fm /\ &0 < c /\ &0 <= dU /\ dU <= &1 / &100 /\ &0 <= Q /\ &0 <= Z
     ==> ?ep0. &0 < ep0 /\
           !t1 k0 tau (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b.
             p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\
             t1 <= ep0 /\ tau <= ep0 /\ k0 <= ep0 /\
             p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
               (&110) dU Q Fmax /\
             Fmax <= Mb /\
             (!eta. abs eta <= &1 ==> abs(Zs eta) <= Z) /\
             (!eta. abs eta <= &1 ==> p410b_nb h Pi0 Fn Un (&4 / Lam * exp(t1 + tau)) eta Mb fm) /\
             (!p q eta. &4 / Lam <= p /\ p <= q /\ q <= &4 / Lam * exp(t1 + tau) /\ abs eta <= &1
                        ==> abs(ns_pv Fn q eta - ns_pv Fn p eta) <= Mb * (q - p) /\
                            abs(ns_profa Fn q eta - ns_profa Fn p eta) <= Mb * (q - p) /\
                            abs(q * ns_pX Un q eta - p * ns_pX Un p eta) <= Mb * (q - p)) /\
             (!p eta. &4 / Lam <= p /\ p <= &4 / Lam * exp(t1 + tau) /\ abs eta <= &1
                      ==> &0 < ns_profa Fn p eta /\
                          &2 + &2 * c <= ns_profa Fn p eta +
                                         ns_profbs Fn Un p eta pow 2 / ns_profa Fn p eta /\
                          abs(ns_profbs Fn Un p eta / ns_profa Fn p eta) <= Mb) /\
             (!X eta. &4 / Lam <= X /\ X <= &4 / Lam * exp(t1 + tau) /\ abs eta <= &1
                      ==> &2 + c <=
                          ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta +
                          K * Zs eta *
                          ns_bp_Nm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                            (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta / ns_Lh h eta)
             ==> !X eta. &4 / Lam * exp t1 < X /\ X <= &4 / Lam * exp(t1 + tau) /\ abs eta <= &1
                         ==> ns_bp_relm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                               (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Tb = Mb + &2 * K * Z * Mb * Lam` THEN
  ABBREV_TAC `C0 = &2 * Mb pow 3 + (&70 * Mb pow 4 / fm pow 2) * (&1 + Mb) +
                   &4 * (Mb * (Mb / fm + Lam / &4 + &1 + &2 * (&5 + &2 * Mb + &5 * (Lam / sg + Q)) / fm)) +
                   &4 * Mb * ((&2 * (&41 + &3 * Mb + &3 * Mb pow 2) + &2 * Mb) * Lam / fm)` THEN
  SUBGOAL_THEN `&0 <= &70 * Mb pow 4 / fm pow 2 /\
                &0 <= Mb * (Mb / fm + Lam / &4 + &1 + &2 * (&5 + &2 * Mb + &5 * (Lam / sg + Q)) / fm) /\
                &0 <= (&2 * (&41 + &3 * Mb + &3 * Mb pow 2) + &2 * Mb) * Lam / fm`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= Mb pow 2 /\ &0 <= Mb pow 4 /\ &0 < fm pow 2 /\ &0 <= Lam / sg /\
                  &0 <= Mb / fm /\ &0 < Lam` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[REAL_LE_POW_2];
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= (&5 + &2 * Mb + &5 * (Lam / sg + Q)) / fm` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < C0 /\ &0 < Mb * (&1 + Tb pow 2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "C0" THEN
      SUBGOAL_THEN `&1 <= Mb pow 3 /\ &0 <= (&70 * Mb pow 4 / fm pow 2) * (&1 + Mb) /\
                    &0 <= &4 * Mb * ((&2 * (&41 + &3 * Mb + &3 * Mb pow 2) + &2 * Mb) * Lam / fm)`
      MP_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `Tb:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `min (&1 / &100) (min (c / C0) (inv(Mb * (&1 + Tb pow 2))))` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[REAL_LT_INV_EQ]];
    ALL_TAC] THEN
  ABBREV_TAC `ep0 = min (&1 / &100) (min (c / C0) (inv(Mb * (&1 + Tb pow 2))))` THEN
  SUBGOAL_THEN `ep0 <= &1 / &100 /\ C0 * ep0 <= c /\ (Mb * (&1 + Tb pow 2)) * ep0 <= &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ep0" THEN REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C0 * c / C0` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < C0` THEN CONV_TAC REAL_FIELD];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(Mb * (&1 + Tb pow 2)) * inv(Mb * (&1 + Tb pow 2))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t1:real`; `k0:real`; `tau:real`; `Zs:real->real`; `Fn:real^2->real^1`;
                       `Un:real^2->real^1`; `e:real`; `b:real`] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  SUBGOAL_THEN `tau <= &1 / &100 /\ k0 <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `tau:real`; `Lam:real`; `X:real`] NS_T46P410P3_DX) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`; `tau:real`;
                `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                `e:real`; `b:real`; `X:real`; `eta:real`; `Mb:real`; `fm:real`; `c:real`; `dU:real`;
                `Q:real`; `Fmax:real`; `Z:real`] NS_T46P410P3_CONE_PT) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&4 / Lam <= X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam * exp t1` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `t1:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `&2 + c`)) (concl th))) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [
    MP_TAC(SPECL [`Mb pow 3`; `&70 * Mb pow 4 / fm pow 2`;
                  `Mb * (Mb / fm + Lam / &4 + &1 + &2 * (&5 + &2 * Mb + &5 * (Lam / sg + Q)) / fm)`;
                  `(&2 * (&41 + &3 * Mb + &3 * Mb pow 2) + &2 * Mb) * Lam / fm`; `Mb:real`;
                  `t1:real`; `tau:real`; `X - &4 / Lam * exp t1`; `ep0:real`; `c:real`]
                 NS_T46P410P3_ERR_ALG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&1` THEN CONJ_TAC THENL
     [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(Mb * (&1 + Tb pow 2)) * ep0` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `k0 * Mb * (&1 + Tb pow 2) = (Mb * (&1 + Tb pow 2)) * k0` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

