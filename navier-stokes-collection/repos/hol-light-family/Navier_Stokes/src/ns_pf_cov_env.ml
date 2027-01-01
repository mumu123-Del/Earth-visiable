(* ========================================================================= *)
(* Unit ns_pf_cov_env: Gaussian bounds for the pulse envelope (7.12), also   *)
(* used for NS_PF_COV_H_SBOX2 in ns_pf_cov_hsbox.  The net                   *)
(* rate factors as rate(v) = -lambda0 u^2 R (3/2 + v/L) (v - L/2) / L with   *)
(* 3/(4 (1+u^2)^(3/2)) <= R <= 2, so on [0, L]                               *)
(*   exp(-k2 (v-L/2)^2/(2L)) <= P(v) <= exp(-k1 (v-L/2)^2/(2L)),             *)
(* k1 = (9/8) lambda0 u^2 / (1+u^2)^(3/2), k2 = 5 lambda0 u^2.               *)
(* Needs only ns_pf_cov.ml (NS_PF_COV_LRATE_EQ, LRATE_CONT).                 *)
(* ========================================================================= *)

needs "src/ns_pf_cov.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_PF_CE_RATE_FACTOR = prove
 (`!s u. ?R. inv(sqrt(&1 + s pow 2)) - (&1 + s pow 2) / ((&1 + u pow 2) * sqrt(&1 + u pow 2)) =
             (u pow 2 - s pow 2) * R /\
             &3 / (&4 * ((&1 + u pow 2) * sqrt(&1 + u pow 2))) <= R /\ R <= &2`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `a = sqrt(&1 + u pow 2)` THEN ABBREV_TAC `b = sqrt(&1 + s pow 2)` THEN
  SUBGOAL_THEN `&1 <= a /\ &1 <= b /\ a pow 2 = &1 + u pow 2 /\ b pow 2 = &1 + s pow 2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    MP_TAC(SPEC `u:real` REAL_LE_POW_2) THEN MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN
    REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`&1`; `&1 + u pow 2`] SQRT_MONO_LE) THEN REWRITE_TAC[SQRT_1] THEN
      ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`&1`; `&1 + s pow 2`] SQRT_MONO_LE) THEN REWRITE_TAC[SQRT_1] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + u pow 2) * a = a pow 3` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th = `a pow 2 = &1 + u pow 2`)) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `(a pow 2 + a * b + b pow 2) / ((a + b) * a pow 3 * b)` THEN
  SUBGOAL_THEN `&0 < a /\ &0 < b /\ &0 < a + b /\ &0 < a pow 3` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT; REAL_ARITH `&1 <= a ==> &0 < a`] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (a + b) * a pow 3 * b` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a * b /\ &1 <= a pow 3 /\ &1 <= a pow 2 * b` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_POW_LE_1) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `u pow 2 - s pow 2 = a pow 2 - b pow 2` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 + s pow 2 = b pow 2` SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < a`; `&0 < b`; `&0 < a + b`; `&0 < a pow 3`] THEN
    CONV_TAC REAL_FIELD;
    SIMP_TAC[REAL_LE_RDIV_EQ; ASSUME `&0 < (a + b) * a pow 3 * b`] THEN
    SUBGOAL_THEN `&3 / (&4 * a pow 3) * ((a + b) * a pow 3 * b) = (&3 / &4) * (a + b) * b`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < a pow 3` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= a pow 2 /\ &0 <= b pow 2` MP_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    UNDISCH_TAC `&0 <= a * b` THEN REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `((a + b) * (a + b)) / ((a + b) * a pow 3 * b)` THEN CONJ_TAC THENL
     [SIMP_TAC[REAL_LE_DIV2_EQ; ASSUME `&0 < (a + b) * a pow 3 * b`] THEN
      UNDISCH_TAC `&0 <= a * b` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `((a + b) * (a + b)) / ((a + b) * a pow 3 * b) = inv(a pow 2 * b) + inv(a pow 3)`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < a`; `&0 < b`; `&0 < a + b`] THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ y <= &1 ==> x + y <= &2`) THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_INV_LE_1 THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The net rate (7.12) in factored form.                                     *)
let NS_PF_CE_LRATE_FACTOR = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < ns69_h c /\ &0 < ns_llam0 c g lab /\ &0 < ns_Ls c g lab
     ==> ?R. ns_lrate c g us lab v =
             --(ns_llam0 c g lab * us pow 2 * R * (&3 / &2 + v / ns_Ls c g lab) *
                (v - ns_Ls c g lab / &2) / ns_Ls c g lab) /\
             &3 / (&4 * ((&1 + us pow 2) * sqrt(&1 + us pow 2))) <= R /\ R <= &2`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_COV_LRATE_EQ] THEN
  MP_TAC(SPECL [`ns_lslope c g us lab v`; `us:real`] NS_PF_CE_RATE_FACTOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `R:real` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_lslope c g us lab v pow 2 = (us / &2 + us * v / ns_Ls c g lab) pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_lslope; REAL_POW_MUL] THEN
    SUBGOAL_THEN `ns_lsign lab pow 2 = &1` SUBST1_TAC THENL
     [REWRITE_TAC[ns_lsign] THEN COND_CASES_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < ns_Ls c g lab` THEN CONV_TAC REAL_FIELD);;

(* Pointwise: rate(t) = -Q (t - L/2) / L with k1 <= Q <= k2 on [0, L].       *)
let NS_PF_CE_RATE_PT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab t.
     &0 < ns69_h c /\ &0 < ns_llam0 c g lab /\ &0 < ns_Ls c g lab /\
     &0 <= t /\ t <= ns_Ls c g lab
     ==> ?Q. &9 / &8 * ns_llam0 c g lab * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) <= Q /\
             Q <= &5 * ns_llam0 c g lab * us pow 2 /\
             ns_lrate c g us lab t = --(Q * (t - ns_Ls c g lab / &2) / ns_Ls c g lab)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `t:real`]
    NS_PF_CE_LRATE_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ns_llam0 c g lab * us pow 2 * R * (&3 / &2 + t / ns_Ls c g lab)` THEN
  ABBREV_TAC `L = ns_Ls c g lab` THEN ABBREV_TAC `lam = ns_llam0 c g lab` THEN
  ABBREV_TAC `a3 = (&1 + us pow 2) * sqrt(&1 + us pow 2)` THEN
  SUBGOAL_THEN `&0 < a3` ASSUME_TAC THENL
   [EXPAND_TAC "a3" THEN
    SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[SQRT_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= t / L /\ t / L <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lam * us pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &3 / (&4 * a3)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `&9 / &8 * lam * us pow 2 / a3 = (lam * us pow 2) * (&3 / (&4 * a3) * &3 / &2)`
    SUBST1_TAC THENL [UNDISCH_TAC `&0 < a3` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `lam * us pow 2 * R * (&3 / &2 + t / L) = (lam * us pow 2) * (R * (&3 / &2 + t / L))`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&3 / (&4 * a3) * &3 / &2 = &3 / (&4 * a3) * (&3 / &2)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&5 * lam * us pow 2 = (lam * us pow 2) * (&2 * &5 / &2)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `lam * us pow 2 * R * (&3 / &2 + t / L) = (lam * us pow 2) * (R * (&3 / &2 + t / L))`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&2 * &5 / &2 = &2 * (&5 / &2)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < L` THEN CONV_TAC REAL_FIELD]);;

(* Integral of a linear function.                                           *)
let NS_PF_CE_INT_LIN = prove
 (`!k m L a b. a <= b /\ &0 < L
     ==> ((\t. k * (t - m) / L) has_real_integral
          (k * (b - m) pow 2 / (&2 * L) - k * (a - m) pow 2 / (&2 * L))) (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. k * (t - m) pow 2 / (&2 * L)`; `\t. k * (t - m) / L`; `a:real`; `b:real`]
    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  REWRITE_TAC[real_div] THEN REAL_DIFF_TAC THEN
  UNDISCH_TAC `&0 < L` THEN CONV_TAC REAL_FIELD);;

(* Integral bounds from linear pointwise bounds.                             *)
let NS_PF_CE_INT_BOUNDS = prove
 (`!f k1 k2 m L a b.
     a <= b /\ &0 < L /\ f real_continuous_on real_interval[a,b] /\
     (!t. t IN real_interval[a,b] ==> k1 * (t - m) / L <= f t /\ f t <= k2 * (t - m) / L)
     ==> k1 * (b - m) pow 2 / (&2 * L) - k1 * (a - m) pow 2 / (&2 * L)
           <= real_integral (real_interval[a,b]) f /\
         real_integral (real_interval[a,b]) f
           <= k2 * (b - m) pow 2 / (&2 * L) - k2 * (a - m) pow 2 / (&2 * L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f has_real_integral real_integral (real_interval[a,b]) f) (real_interval[a,b])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LE THENL
   [MAP_EVERY EXISTS_TAC [`\t. k1 * (t - m) / L`; `f:real->real`; `real_interval[a,b]`];
    MAP_EVERY EXISTS_TAC [`f:real->real`; `\t. k2 * (t - m) / L`; `real_interval[a,b]`]] THEN
  ASM_SIMP_TAC[NS_PF_CE_INT_LIN]);;

(* Gaussian bounds for the envelope on [0, L_s].                             *)
let NS_PF_CE_LENV_GAUSS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < ns69_h c /\ &0 < ns_llam0 c g lab /\ &0 < ns_Ls c g lab /\
     &0 <= v /\ v <= ns_Ls c g lab
     ==> exp(--(&5 * ns_llam0 c g lab * us pow 2 * (v - ns_Ls c g lab / &2) pow 2 /
                (&2 * ns_Ls c g lab))) <= ns_lenv c g us lab v /\
         ns_lenv c g us lab v <=
         exp(--(&9 / &8 * ns_llam0 c g lab * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) *
                (v - ns_Ls c g lab / &2) pow 2 / (&2 * ns_Ls c g lab)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. &0 <= t /\ t <= ns_Ls c g lab
        ==> ?Q. &9 / &8 * ns_llam0 c g lab * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) <= Q /\
                Q <= &5 * ns_llam0 c g lab * us pow 2 /\
                ns_lrate c g us lab t = --(Q * (t - ns_Ls c g lab / &2) / ns_Ls c g lab)`
  (LABEL_TAC "pt") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CE_RATE_PT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_lenv] THEN
  ABBREV_TAC `L = ns_Ls c g lab` THEN
  ABBREV_TAC `k1 = &9 / &8 * ns_llam0 c g lab * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2))` THEN
  ABBREV_TAC `k2 = &5 * ns_llam0 c g lab * us pow 2` THEN
  SUBGOAL_THEN `&5 * ns_llam0 c g lab * us pow 2 * (v - L / &2) pow 2 / (&2 * L) =
                k2 * (v - L / &2) pow 2 / (&2 * L)` SUBST1_TAC THENL
   [EXPAND_TAC "k2" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&9 / &8 * ns_llam0 c g lab * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) *
                (v - L / &2) pow 2 / (&2 * L) = k1 * (v - L / &2) pow 2 / (&2 * L)` SUBST1_TAC THENL
   [EXPAND_TAC "k1" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!t. &0 <= (t - L / &2) pow 2 / (&2 * L)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_MONO_LE] THENL
   [MP_TAC(ISPECL [`ns_lrate c g us lab`; `--k2`; `--k1`; `L / &2`; `L:real`; `L / &2`; `v:real`]
      NS_PF_CE_INT_BOUNDS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_PF_COV_LRATE_CONT] THEN X_GEN_TAC `t:real` THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      USE_THEN "pt" (MP_TAC o SPEC `t:real`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `Q:real` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 <= (t - L / &2) / L` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `!z. z * (t - L / &2) / L = z * ((t - L / &2) / L)` (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
      SPEC_TAC(`(t - L / &2) / L`, `y:real`) THEN GEN_TAC THEN DISCH_TAC THEN
      CONJ_TAC THEN REWRITE_TAC[REAL_ARITH `--a * y <= --(b * y) <=> b * y <= a * y`;
                                REAL_ARITH `--(b * y) <= --a * y <=> a * y <= b * y`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_SUB_REFL; REAL_POW_ZERO; ARITH_EQ] THEN
    REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
    REAL_ARITH_TAC;
    MP_TAC(ISPECL [`ns_lrate c g us lab`; `--k1`; `--k2`; `L / &2`; `L:real`; `v:real`; `L / &2`]
      NS_PF_CE_INT_BOUNDS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_PF_COV_LRATE_CONT] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `t:real` THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      USE_THEN "pt" (MP_TAC o SPEC `t:real`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `Q:real` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 <= (L / &2 - t) / L` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `!z. z * (t - L / &2) / L = --(z * ((L / &2 - t) / L))` (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      SPEC_TAC(`(L / &2 - t) / L`, `y:real`) THEN GEN_TAC THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_NEG_NEG; REAL_ARITH `--(--a * y) = a * y`] THEN
      CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_SUB_REFL; REAL_POW_ZERO; ARITH_EQ] THEN
    REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_LZERO] THEN
    REAL_ARITH_TAC]);;

print_string "NS_PF_COV_ENV_LOADED\n";;

