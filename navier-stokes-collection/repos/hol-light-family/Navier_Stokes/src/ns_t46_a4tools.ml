(* ========================================================================= *)
(* Unit ns_t46_a4tools: generic tools for the A4 units ns_t46_a4c to        *)
(* ns_t46_a4e (the cones on the stages of the outer profile), taken out of  *)
(* ns_t46_a4c.  Built on ns_t46_a4a.ml (SCHEDULE, MF_ODE and the stage      *)
(* values of the template profile).                                         *)
(*   t0: header and the two definitions (the context of a parameter point,  *)
(*       a bound for sigma');                                                *)
(*   t1: real-analysis tools (numbers, uniqueness of derivatives, partials  *)
(*       from explicit forms, sigma', regime tools, the basic w-bound);     *)
(*   t2: the profile up to y = yps (slope and amplitude on the stages, the  *)
(*       derivatives of A, F and k(log x), window formulas, smoothness).    *)
(* ========================================================================= *)

needs "src/ns_t46_a4a.ml";;

prioritize_real();;

type_invention_error := true;;

(* The context of a parameter point: the basic order of the parameters, the *)
(* hold length T7 >= 4 and the regularity of the specific amplitudes.       *)
let ns_t46a4t_ctx = new_definition
 `ns_t46a4t_ctx Md Pstar lam h e <=>
    &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
    &4 <= ns_l49r_T7 lam h /\
    ns_l49r_ampreg e (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                     (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h)
                     (ns_l49r_a2 Md Pstar lam h)`;;

(* A bound for the derivative of the flat step sigma (it is 8, attained at  *)
(* t = 1/2; only its existence is used).                                     *)
let ns_t46a4t_csig = new_definition
 `ns_t46a4t_csig =
    @C. &0 <= C /\ !t D. (ns_l49_sig has_real_derivative D) (atreal t) ==> abs D <= C`;;

(* ========================================================================= *)
(* Fragment t1: real-analysis tools.                                         *)
(* ========================================================================= *)

let NS_T46A4T_SQ_GE1 = prove
 (`!A. &0 < A /\ &1 <= A pow 2 ==> &1 <= A`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  ASM_REWRITE_TAC[REAL_POW_ONE; ARITH_EQ] THEN ASM_REAL_ARITH_TAC);;

(* Products of bounds for nonnegative quantities.                            *)
let NS_T46A4T_LE_MUL2 = prove
 (`!a b c d. &0 <= a /\ a <= b /\ &0 <= c /\ c <= d ==> a * c <= b * d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]);;

(* Numerical facts about e.                                                   *)
let NS_T46A4T_NUMS = prove
 (`&2 <= exp(&1) /\ exp(&1) <= &3 /\ exp(&5) <= &500 /\ &1 / &500 <= exp(--(&5)) /\
   exp(&1 / &2) <= &17 / &10 /\ &1 / &2 <= exp(--(&1 / &2)) /\
   exp(&1 / &10) <= &6 / &5 /\ exp(&1 / &5) <= &7 / &5`,
  MP_TAC E_APPROX_32 THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 <= exp(&1) /\ exp(&1) <= &3` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `abs(exp(&1) - &5837465777 / &2147483648) <= inv(&2 pow 32)` THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `exp(&5) <= &500` ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(&5) = exp(&1) pow 5` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_N] THEN REWRITE_TAC[REAL_MUL_RID]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 pow 5` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `exp(&1 / &2) <= &17 / &10` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[ARITH_EQ; GSYM REAL_EXP_N] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    UNDISCH_TAC `abs(exp(&1) - &5837465777 / &2147483648) <= inv(&2 pow 32)` THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_EXP_NEG] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&500)` THEN CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&17 / &10)` THEN CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]];
    MP_TAC(SPEC `&1 / &10` REAL_EXP_BOUND_LEMMA) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REAL_ARITH_TAC;
    MP_TAC(SPEC `&1 / &5` REAL_EXP_BOUND_LEMMA) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REAL_ARITH_TAC]);;

let NS_T46A4T_EXP_GE1 = prove
 (`!t. &0 <= t ==> &1 <= exp t`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `t:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4T_LOG_LE = prove
 (`!z. &0 < z ==> log z <= z - &1`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `log z` REAL_EXP_LE_X) THEN
  ASM_SIMP_TAC[EXP_LOG] THEN REAL_ARITH_TAC);;

(* Square roots of the identity B^2 e^z = A1^2 e.                             *)
let NS_T46A4T_SQRT_ID = prove
 (`!B z A1. &0 < B /\ &0 < A1 /\ B pow 2 * exp z = A1 pow 2 * exp(&1)
            ==> B * exp(z / &2) = A1 * exp(&1 / &2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[ARITH_EQ; REAL_POW_MUL; GSYM REAL_EXP_N] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_EXP_POS_LE] THEN
  REWRITE_TAC[REAL_ARITH `&2 * z / &2 = z`] THEN ASM_REWRITE_TAC[]);;

let NS_T46A4T_SQ_EXP = prove
 (`!P t y. (P * exp t) pow 2 * exp y = P pow 2 * exp(&2 * t + y)`,
  REWRITE_TAC[REAL_POW_MUL; REAL_EXP_ADD; REAL_EXP_N] THEN REAL_ARITH_TAC);;

(* L = 1 - 2 h eta^2 lies in [1/2, 1].                                        *)
let NS_T46A4T_LH = prove
 (`!h eta. &0 < h /\ h < &1 / &4 /\ abs eta <= &1
           ==> &1 / &2 <= ns_Lh h eta /\ ns_Lh h eta <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_Lh] THEN
  SUBGOAL_THEN `&0 <= eta pow 2 /\ eta pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_POW_2; ABS_SQUARE_LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h * eta pow 2 /\ h * eta pow 2 <= h` MP_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* w = p2 / p1 = Ns / (E Qs).                                                 *)
let NS_T46A4T_W_EQ = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) x eta.
     &0 < x /\ ~(ns_Lh h eta = &0) /\ ~(ns_bp_Qm h Fp U x eta = &0) /\
     ~(ns_profE Fp x eta = &0)
     ==> ns_bp_ps2m h Fp U Pi x eta / ns_bp_ps1m h Fp U x eta =
         ns_bp_Nm h Fp U Pi x eta / (ns_profE Fp x eta * ns_bp_Qm h Fp U x eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_bp_ps1m; ns_bp_ps2m] THEN
  UNDISCH_TAC `&0 < x` THEN UNDISCH_TAC `~(ns_Lh h eta = &0)` THEN
  UNDISCH_TAC `~(ns_bp_Qm h Fp U x eta = &0)` THEN UNDISCH_TAC `~(ns_profE Fp x eta = &0)` THEN
  CONV_TAC REAL_FIELD);;

(* The basic w-bound: |N / (E Q)| <= 11 K / G when |x N| <= |eta| K,       *)
(* Q >= (eta^2 + 1/x) / 11 and G <= A sqrt x.                               *)
let NS_T46A4T_W_CORE = prove
 (`!x s eta A N Q f K G.
     &0 < x /\ &0 < s /\ s pow 2 = x /\ &0 < A /\ &1 / &2 <= f /\ f <= &1 /\
     (eta pow 2 + inv x) / &11 <= Q /\ abs(x * N) <= abs eta * K /\ &0 <= K /\
     &0 < G /\ G <= A * s
     ==> abs(N / ((A * f) * Q)) <= &11 * K / G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < inv x /\ &0 <= eta pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL
   [UNDISCH_TAC `(eta pow 2 + inv x) / &11 <= Q` THEN UNDISCH_TAC `&0 < inv x` THEN
    UNDISCH_TAC `&0 <= eta pow 2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < A * f * Q` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `A * s * abs eta / &11 <= x * (A * f * Q)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * s * abs eta <= x * eta pow 2 + &1` ASSUME_TAC THENL
     [MP_TAC(SPEC `s * abs eta - &1` REAL_LE_POW_2) THEN
      SUBGOAL_THEN `(s * abs eta - &1) pow 2 = s pow 2 * abs eta pow 2 - &2 * s * abs eta + &1`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_POW2_ABS] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `x * Q >= (x * eta pow 2 + &1) / &11` ASSUME_TAC THENL
     [REWRITE_TAC[real_ge] THEN
      SUBGOAL_THEN `(x * eta pow 2 + &1) / &11 = x * ((eta pow 2 + inv x) / &11)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `A * s * abs eta / &11 <= (A / &2) * ((x * eta pow 2 + &1) / &11)` MP_TAC THENL
     [SUBGOAL_THEN `A * s * abs eta / &11 = (A / &2) * ((&2 * s * abs eta) / &11)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&2 * s * abs eta <= x * eta pow 2 + &1` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(A / &2) * ((x * eta pow 2 + &1) / &11) <= (A * f) * (x * Q)` MP_TAC THENL
     [MATCH_MP_TAC NS_T46A4T_LE_MUL2 THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `A / &2 = A * &1 / &2`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= a ==> &0 <= a + &1`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        UNDISCH_TAC `x * Q >= (x * eta pow 2 + &1) / &11` THEN REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(N / ((A * f) * Q)) = abs N / (A * f * Q)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_DIV; GSYM REAL_MUL_ASSOC] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `x * abs N <= x * ((&11 * K / G) * (A * f * Q))` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs eta * K` THEN CONJ_TAC THENL
     [UNDISCH_TAC `abs(x * N) <= abs eta * K` THEN
      ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < x ==> abs x = x`];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&11 * K / G) * (A * s * abs eta / &11)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(&11 * K / G) * (A * s * abs eta / &11) = (K * abs eta) * ((A * s) / G)`
      SUBST1_TAC THENL [UNDISCH_TAC `&0 < G` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `e * K = (K * e) * &1`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&11 * K / G) * (x * (A * f * Q))` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POS];
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN REAL_ARITH_TAC]);;

(* Regime statements: conjunction (copied from NS_T46L49R_EV_AND of         *)
(* ns_t46_l49r.ml) and monotonicity.                                         *)
let NS_T46A4T_EV_AND = prove
 (`!P Q. ns_l49r_ev P /\ ns_l49r_ev Q
         ==> ns_l49r_ev (\Md Pstar lam h. P Md Pstar lam h /\ Q Md Pstar lam h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49r_ev] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `M1:real`) (X_CHOOSE_TAC `M2:real`)) THEN
  EXISTS_TAC `max M1 M2` THEN X_GEN_TAC `Md:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Md:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Md:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `P1:real`)] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `P2:real`)] THEN
  EXISTS_TAC `max P1 P2` THEN X_GEN_TAC `Pstar:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Pstar:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Pstar:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC;
                  DISCH_THEN(X_CHOOSE_THEN `l1:real` STRIP_ASSUME_TAC)] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC;
                  DISCH_THEN(X_CHOOSE_THEN `l2:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `min l1 l2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `lam:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lam:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lam:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC;
                  DISCH_THEN(X_CHOOSE_THEN `h1:real` STRIP_ASSUME_TAC)] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC;
                  DISCH_THEN(X_CHOOSE_THEN `h2:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `min h1 h2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `h:real` THEN STRIP_TAC THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4T_EV_MONO = prove
 (`!P Q. (!Md Pstar lam h. &0 < lam /\ &0 < h /\ P Md Pstar lam h ==> Q Md Pstar lam h)
         ==> ns_l49r_ev P ==> ns_l49r_ev Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_l49r_ev] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M0:real` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `Md:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `P0:real` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `Pstar:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l0:real` THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `lam:real` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC(MP th (ASSUME `&0 < lam /\ lam < l0`))) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h0:real` THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `h:real` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC(MP th (ASSUME `&0 < h /\ h < h0`))) THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tools for the cone NS_T46L49R_CONE_A.                                     *)
(* ------------------------------------------------------------------------- *)

(* The derivative of a real function as a component of its partial map.     *)
let NS_T46A4T_DERIV_PARTIAL1 = prove
 (`!(g:real->real) t D. (g has_real_derivative D) (atreal t)
                        ==> D = drop(partial_derivative 1 (lift o g o drop) (lift t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[drop; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_1; LE_REFL] THEN
  REAL_ARITH_TAC);;

let NS_T46A4T_CSIG_EXISTS = prove
 (`?C. &0 <= C /\ !t D. (ns_l49_sig has_real_derivative D) (atreal t) ==> abs D <= C`,
  ABBREV_TAC `g = partial_derivative 1 (lift o ns_l49_sig o drop)` THEN
  SUBGOAL_THEN `(g:real^1->real^1) continuous_on (:real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
    REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SIG_SMOOTH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real^1->real^1`; `interval[lift(--(&1)),lift(&2)]`]
                COMPACT_CONTINUOUS_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_INTERVAL] THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:real` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `--(&1) <= t /\ t <= &2` THENL
   [FIRST_ASSUM(SUBST1_TAC o MATCH_MP NS_T46A4T_DERIV_PARTIAL1) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM NORM_1] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `D = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`ns_l49_sig`; `t:real`] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `t < --(&1)` THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
      MAP_EVERY EXISTS_TAC [`\s:real. &0`; `&1`] THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_LT_01] THEN
      X_GEN_TAC `s:real` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4A_SIG0 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
      MAP_EVERY EXISTS_TAC [`\s:real. &1`; `&1`] THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_LT_01] THEN
      X_GEN_TAC `s:real` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4A_SIG1 THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let NS_T46A4T_CSIG = prove
 (`&0 <= ns_t46a4t_csig /\
   (!t D. (ns_l49_sig has_real_derivative D) (atreal t) ==> abs D <= ns_t46a4t_csig)`,
  REWRITE_TAC[ns_t46a4t_csig] THEN CONV_TAC SELECT_CONV THEN
  ACCEPT_TAC NS_T46A4T_CSIG_EXISTS);;

(* Uniqueness of the derivative within a closed interval (real version of   *)
(* VECTOR_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL).                         *)
let NS_T46A4T_DERIV_UNIQUE_WITHIN = prove
 (`!f a b x f' f''.
     a < b /\ x IN real_interval[a,b] /\
     (f has_real_derivative f') (atreal x within real_interval[a,b]) /\
     (f has_real_derivative f'') (atreal x within real_interval[a,b])
     ==> f' = f''`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_WITHIN; IMAGE_LIFT_REAL_INTERVAL] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_EQ] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL THEN
  MAP_EVERY EXISTS_TAC [`lift o f o drop`; `lift a`; `lift b`; `lift x`] THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN
  UNDISCH_TAC `x IN real_interval[a,b]` THEN
  REWRITE_TAC[IN_REAL_INTERVAL; IN_INTERVAL_1; LIFT_DROP]);;

(* Two functions agreeing on a left neighbourhood of x have the same        *)
(* derivative at x.                                                           *)
let NS_T46A4T_DERIV_LEFT_UNIQUE = prove
 (`!f g f' g' x d.
     &0 < d /\ (!t. x - d < t /\ t <= x ==> f t = g t) /\
     (f has_real_derivative f') (atreal x) /\ (g has_real_derivative g') (atreal x)
     ==> f' = g'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4T_DERIV_UNIQUE_WITHIN THEN
  MAP_EVERY EXISTS_TAC [`g:real->real`; `x - d / &2`; `x:real`; `x:real`] THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; REAL_ARITH_TAC;
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`f:real->real`; `d / &2`] THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN ASM_REWRITE_TAC[]]);;

(* The derivative of sigma (the library real_derivative): it exists, it      *)
(* vanishes outside (0, 1) and it is bounded by csig.                         *)
let NS_T46A4T_SIGD = prove
 (`(!t. (ns_l49_sig has_real_derivative real_derivative ns_l49_sig t) (atreal t)) /\
   (!t. t <= &0 \/ &1 <= t ==> real_derivative ns_l49_sig t = &0) /\
   (!t. abs(real_derivative ns_l49_sig t) <= ns_t46a4t_csig)`,
  SUBGOAL_THEN `!t. (ns_l49_sig has_real_derivative real_derivative ns_l49_sig t) (atreal t)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_DIFFERENTIABLE; REAL_DIFFERENTIABLE_AT] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_T46A4A_SIG_SMOOTH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_ZERO_MAXMIN THEN
    MAP_EVERY EXISTS_TAC [`ns_l49_sig`; `t:real`; `(:real)`] THEN
    ASM_REWRITE_TAC[IN_UNIV; REAL_OPEN_UNIV] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC) THENL
     [DISJ2_TAC THEN GEN_TAC THEN ASM_SIMP_TAC[NS_T46A4A_SIG0] THEN
      MP_TAC(SPEC `y:real` NS_T46A4A_SIG_BASIC) THEN REAL_ARITH_TAC;
      DISJ1_TAC THEN GEN_TAC THEN ASM_SIMP_TAC[NS_T46A4A_SIG1] THEN
      MP_TAC(SPEC `y:real` NS_T46A4A_SIG_BASIC) THEN REAL_ARITH_TAC];
    GEN_TAC THEN MP_TAC NS_T46A4T_CSIG THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `t:real` THEN ASM_REWRITE_TAC[]]);;

(* Partial derivatives of a smooth profile from explicit forms along the    *)
(* lines (two-sided or from the left in x, and in eta).                     *)
let NS_T46A4T_PX_FROM = prove
 (`!V (g:real^2->real^1) x eta f d D.
     open V /\ smooth_map_on V g /\ vector[x;eta] IN V /\ &0 < d /\
     (!t. x - d < t /\ t <= x ==> ns_pv g t eta = f t) /\
     (f has_real_derivative D) (atreal x)
     ==> ns_pX g x eta = D`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4T_DERIV_LEFT_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`\t. ns_pv (g:real^2->real^1) t eta`; `f:real->real`; `x:real`; `d:real`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NSMF_PV_DERIV_X THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]);;

let NS_T46A4T_PETA_FROM = prove
 (`!V (g:real^2->real^1) x eta f D.
     open V /\ smooth_map_on V g /\ vector[x;eta] IN V /\
     (!s. ns_pv g x s = f s) /\ (f has_real_derivative D) (atreal eta)
     ==> ns_peta g x eta = D`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\s. ns_pv (g:real^2->real^1) x s`; `eta:real`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(\s. ns_pv (g:real^2->real^1) x s) = f` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]]);;

(* The derivative of f(eta) = 1 / (1 + eta^2).                               *)
let NS_T46A4T_F_DERIV = prove
 (`!eta. (ns_l49r_f has_real_derivative --(&2 * eta) * ns_l49r_f eta pow 2) (atreal eta)`,
  GEN_TAC THEN
  SUBGOAL_THEN `ns_l49r_f = \s. inv(&1 + s pow 2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_l49r_f]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + eta pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_DIFF_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    REWRITE_TAC[] THEN UNDISCH_TAC `&0 < &1 + eta pow 2` THEN CONV_TAC REAL_FIELD]);;

(* REAL_DIFF_TAC with extra differentiation rules (restored afterwards).     *)
let NS_T46A4T_DIFF_TAC (ths:thm list) : tactic = fun g ->
  let save = !real_differentiation_theorems in
  add_real_differentiation_theorems ths;
  let res = try REAL_DIFF_TAC g
            with e -> (real_differentiation_theorems := save; raise e) in
  real_differentiation_theorems := save; res;;

let NS_T46A4T_SIG_CHAIN =
  CONJUNCTS(REWRITE_RULE[FORALL_AND_THM]
    (MATCH_MP HAS_REAL_DERIVATIVE_CHAIN_UNIV (CONJUNCT1 NS_T46A4T_SIGD)));;


(* ========================================================================= *)
(* Fragment t2: the profile up to y = yps.                                   *)
(* ========================================================================= *)

(* S-L0: the slope l0 on the stages of the window.                          *)
let NS_T46A4T_L0BOUNDS = prove
 (`!Md lam h. &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
     ==> (!y. y <= &0 ==> ns_l49r_l0 Md lam h y = &3 / &5) /\
         (!y. &0 <= y /\ y <= &1
              ==> &0 <= ns_l49r_l0 Md lam h y /\ ns_l49r_l0 Md lam h y <= &3 / &5) /\
         (!y. &1 <= y /\ y <= ns_l49r_Td Md + &1 ==> ns_l49r_l0 Md lam h y = &0) /\
         (!y. ns_l49r_Td Md + &1 <= y /\ y <= ns_l49r_yps Md lam
              ==> --lam <= ns_l49r_l0 Md lam h y /\ ns_l49r_l0 Md lam h y <= &0) /\
         (!y. ns_l49r_Td Md + &2 <= y /\ y <= ns_l49r_yps Md lam
              ==> ns_l49r_l0 Md lam h y = --lam)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4A_STAGES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4A_L0_VALUES) THEN
  SUBGOAL_THEN `&0 < &13 / lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `y:real` THEN STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_l49r_l0] THEN
    SUBGOAL_THEN `ns_l49_sig(y - (ns_l49r_Td Md + &1)) = &0 /\
                  ns_l49_sig(y - ns_l49r_yrel Md lam) = &0 /\
                  ns_l49_sig(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)) = &0`
    (fun th -> REWRITE_TAC[th]) THENL [NS_T46A4A_SIG01_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `y:real` NS_T46A4A_SIG_BASIC) THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_l49r_l0] THEN
    SUBGOAL_THEN `ns_l49_sig y = &1 /\
                  ns_l49_sig(y - ns_l49r_yrel Md lam) = &0 /\
                  ns_l49_sig(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)) = &0`
    (fun th -> REWRITE_TAC[th]) THENL [NS_T46A4A_SIG01_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `y - (ns_l49r_Td Md + &1)` NS_T46A4A_SIG_BASIC) THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= lam * ns_l49_sig(y - (ns_l49r_Td Md + &1)) /\
                  lam * ns_l49_sig(y - (ns_l49r_Td Md + &1)) <= lam` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE]];
      REAL_ARITH_TAC];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* Increments of LA from bounds of its derivative l0 - 1/2 (mean values).    *)
let NS_T46A4T_LA_MVT = prove
 (`!Md lam h y1 y2 m M.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\ y1 <= y2 /\
     (!y. y1 <= y /\ y <= y2 ==> m <= ns_l49r_l0 Md lam h y /\ ns_l49r_l0 Md lam h y <= M)
     ==> (m - &1 / &2) * (y2 - y1) <= ns_l49r_LA Md lam h y2 - ns_l49r_LA Md lam h y1 /\
         ns_l49r_LA Md lam h y2 - ns_l49r_LA Md lam h y1 <= (M - &1 / &2) * (y2 - y1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(y1:real) = y2` THENL
   [ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; REAL_LE_REFL]; ALL_TAC] THEN
  MP_TAC(SPECL [`ns_l49r_LA Md lam h`; `\y. ns_l49r_l0 Md lam h y - &1 / &2`;
                `y1:real`; `y2:real`] REAL_MVT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
      EXISTS_TAC `ns_l49r_l0 Md lam h x - &1 / &2` THEN
      MATCH_MP_TAC NS_T46A4A_LA_DERIV THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46A4A_LA_DERIV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:real`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= y2 - y1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC);;

(* S-A: the base amplitude A on the stages of the window.                    *)
let NS_T46A4T_ABOUNDS = prove
 (`!Md Pstar lam h. &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\
                    &2 * h < lam
     ==> (!y. --(&5) <= y /\ y <= &1
              ==> Pstar * exp(--(&1 / &2)) <= ns_l49r_A Md Pstar lam h y) /\
         (!y. y <= &0 ==> ns_l49r_A Md Pstar lam h y <= Pstar) /\
         Pstar * exp(--(&1 / &2)) <= ns_l49r_A Md Pstar lam h (&1) /\
         ns_l49r_A Md Pstar lam h (&1) <= Pstar * exp(&1 / &10) /\
         (!y. &1 <= y /\ y <= ns_l49r_Td Md + &1
              ==> ns_l49r_A Md Pstar lam h y pow 2 * exp y =
                  ns_l49r_A Md Pstar lam h (&1) pow 2 * exp(&1)) /\
         (!y. ns_l49r_Td Md + &1 <= y /\ y <= ns_l49r_yps Md lam
              ==> ns_l49r_A Md Pstar lam h (ns_l49r_Td Md + &1) *
                  exp(--((&1 / &2 + lam) * (y - (ns_l49r_Td Md + &1)))) <=
                  ns_l49r_A Md Pstar lam h y) /\
         (!y. &0 <= y /\ y <= ns_l49r_yps Md lam
              ==> ns_l49r_A Md Pstar lam h y pow 2 * exp y <=
                  ns_l49r_A Md Pstar lam h (&1) pow 2 * exp(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4T_L0BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `LA = ns_l49r_LA Md lam h` THEN
  SUBGOAL_THEN `!y. ns_l49r_A Md Pstar lam h y = Pstar * exp(LA y)` (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "LA" THEN REWRITE_TAC[ns_l49r_A]; ALL_TAC] THEN
  SUBGOAL_THEN `LA(&0) = &0` ASSUME_TAC THENL
   [EXPAND_TAC "LA" THEN REWRITE_TAC[REAL_LE_REFL; NS_T46A4A_LA_IDEAL] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `&0`] NS_T46A4A_LA_IDEAL) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!y1 y2 m M. y1 <= y2 /\
      (!y. y1 <= y /\ y <= y2 ==> m <= ns_l49r_l0 Md lam h y /\ ns_l49r_l0 Md lam h y <= M)
      ==> (m - &1 / &2) * (y2 - y1) <= LA y2 - LA y1 /\
          LA y2 - LA y1 <= (M - &1 / &2) * (y2 - y1)` (LABEL_TAC "mvt") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "LA" THEN MATCH_MP_TAC NS_T46A4T_LA_MVT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* l0 bounds on [0, 1] and on [1, yps] *)
  SUBGOAL_THEN `!y. &0 <= y /\ y <= &1 ==> &0 <= ns_l49r_l0 Md lam h y /\ ns_l49r_l0 Md lam h y <= &3 / &5`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. &1 <= y /\ y <= ns_l49r_yps Md lam
                    ==> --lam <= ns_l49r_l0 Md lam h y /\ ns_l49r_l0 Md lam h y <= &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `y <= ns_l49r_Td Md + &1` THENL
     [SUBGOAL_THEN `ns_l49r_l0 Md lam h y = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the increments *)
  SUBGOAL_THEN `!y. &0 <= y /\ y <= &1 ==> --(y / &2) <= LA y /\ LA y <= y / &10 /\
                                            LA y <= LA(&1) + (&1 - y) / &2`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "mvt" (MP_TAC o SPECL [`&0`; `y:real`; `&0`; `&3 / &5`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      USE_THEN "mvt" (MP_TAC o SPECL [`&0`; `y:real`; `&0`; `&3 / &5`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      USE_THEN "mvt" (MP_TAC o SPECL [`y:real`; `&1`; `&0`; `&3 / &5`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. &1 <= y /\ y <= ns_l49r_yps Md lam
                    ==> --(&1 / &2 + lam) * (y - &1) <= LA y - LA(&1) /\
                        LA y - LA(&1) <= --(&1 / &2) * (y - &1)` ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "mvt" (MP_TAC o SPECL [`&1`; `y:real`; `--lam`; `&0`]) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
       ASM_REAL_ARITH_TAC;
       REAL_ARITH_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. ns_l49r_Td Md + &1 <= y /\ y <= ns_l49r_yps Md lam
                    ==> --(&1 / &2 + lam) * (y - (ns_l49r_Td Md + &1)) <=
                        LA y - LA(ns_l49r_Td Md + &1)` ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "mvt" (MP_TAC o SPECL [`ns_l49r_Td Md + &1`; `y:real`; `--lam`; `&0`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. &1 <= y /\ y <= ns_l49r_Td Md + &1 ==> LA y = LA(&1) - (y - &1) / &2`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "LA" THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `&1`; `y:real`; `&0`] NS_T46A4A_LA_AFFINE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y <= &0 ==> LA y = y / &10` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "LA" THEN
    MATCH_MP_TAC NS_T46A4A_LA_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. a <= b ==> Pstar * exp a <= Pstar * exp b` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `--(&1 / &2) <= LA(&1) /\ LA(&1) <= &1 / &10` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&1` o check (fun th -> can (term_match []
      `!y. &0 <= y /\ y <= &1 ==> a y /\ b y /\ c y`) (concl th))) THEN
    REWRITE_TAC[REAL_POS; REAL_LE_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:real` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_CASES_TAC `y <= &0` THENL
     [ASM_SIMP_TAC[] THEN UNDISCH_TAC `--(&5) <= y` THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th -> can (term_match []
        `!y. &0 <= y /\ y <= &1 ==> a y /\ b y /\ c y`) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    ASM_SIMP_TAC[] THEN UNDISCH_TAC `y <= &0` THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN REWRITE_TAC[NS_T46A4T_SQ_EXP] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `LA y = LA(&1) - (y - &1) / &2` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th -> can (term_match []
      `!y. a <= y /\ y <= b ==> c * (y - d) <= LA y - LA e`) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN REWRITE_TAC[NS_T46A4T_SQ_EXP] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_MONO_LE] THEN
    ASM_CASES_TAC `y <= &1` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th -> can (term_match []
        `!y. &0 <= y /\ y <= &1 ==> a y /\ b y /\ c y`) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th -> can (term_match []
        `!y. &1 <= y /\ y <= b ==> c /\ d`) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]]);;

(* The derivative of the base amplitude A = Pstar exp(LA).                   *)
let NS_T46A4T_ADERIV = prove
 (`!Md Pstar lam h y.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
     ==> (ns_l49r_A Md Pstar lam h has_real_derivative
          ns_l49r_A Md Pstar lam h y * (ns_l49r_l0 Md lam h y - &1 / &2)) (atreal y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_l49r_A Md Pstar lam h = \y. Pstar * exp(ns_l49r_LA Md lam h y)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_A]; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4A_LA_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ns_l49r_LA Md lam h`; `exp`; `ns_l49r_l0 Md lam h y - &1 / &2`;
                 `exp(ns_l49r_LA Md lam h y)`; `y:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_EXP; o_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `Pstar:real` o MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
  REWRITE_TAC[REAL_MUL_ASSOC]);;

(* The X-derivative of F = A(log x) f / sqrt(2x) on (0, e^yend).             *)
let NS_T46A4T_FN_XDERIV = prove
 (`!Md Pstar lam h fe x.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\ &0 < x
     ==> ((\t. ns_l49r_A Md Pstar lam h (log t) * fe / sqrt(&2 * t)) has_real_derivative
          (ns_l49r_A Md Pstar lam h (log x) * fe / sqrt(&2 * x)) *
          (ns_l49r_l0 Md lam h (log x) - &1) / x) (atreal x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `log x`] NS_T46A4T_ADERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`log`; `ns_l49r_A Md Pstar lam h`; `inv x`;
                 `ns_l49r_A Md Pstar lam h (log x) * (ns_l49r_l0 Md lam h (log x) - &1 / &2)`;
                 `x:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_LOG; o_DEF] THEN DISCH_TAC THEN
  SUBGOAL_THEN `((\t. sqrt(&2 * t)) has_real_derivative inv(&2 * sqrt(&2 * x)) * &2) (atreal x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\t:real. &2 * t`; `sqrt`; `&2`; `inv(&2 * sqrt(&2 * x))`; `x:real`]
                  REAL_DIFF_CHAIN_ATREAL) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `atreal x` HAS_REAL_DERIVATIVE_ID) THEN
      DISCH_THEN(MP_TAC o SPEC `&2` o MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
      REWRITE_TAC[REAL_MUL_RID];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_SQRT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * x)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * x) pow 2 = &2 * x` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. ns_l49r_A Md Pstar lam h (log t) * fe`;
                 `ns_l49r_A Md Pstar lam h (log x) * (ns_l49r_l0 Md lam h (log x) - &1 / &2) *
                  inv x * fe`;
                 `\t. sqrt(&2 * t)`;
                 `inv(&2 * sqrt(&2 * x)) * &2`; `x:real`] HAS_REAL_DERIVATIVE_DIV_ATREAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `log`)) (concl th))) THEN
      DISCH_THEN(MP_TAC o SPEC `fe:real` o MATCH_MP HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
      REWRITE_TAC[REAL_MUL_ASSOC];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `sqrt(&2 * x) pow 2 = &2 * x` THEN UNDISCH_TAC `&0 < sqrt(&2 * x)` THEN
  UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD);;

(* The x-derivative of k(log x) beyond x = 1.                                *)
let NS_T46A4T_KX_DERIV = prove
 (`!Md x. &0 < Md /\ &1 < x
          ==> ((\t. ns_l49r_k Md (log t)) has_real_derivative
               --(&4 * real_derivative ns_l49_sig (log(log x) / Md) / (Md * log x * x)))
              (atreal x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log x` ASSUME_TAC THENL [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\t. &4 * (&1 - ns_l49_sig(log(log t) / Md))`; `x - &1`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN `&0 < log t` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_l49r_k] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_l49_sig(log(log t) / Md) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_T46A4A_SIG0 THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LZERO] THEN
      MP_TAC(SPECL [`log t`; `&1`] LOG_MONO_LE_IMP) THEN ASM_REWRITE_TAC[LOG_1];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  NS_T46A4T_DIFF_TAC NS_T46A4T_SIG_CHAIN THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < log x` THEN UNDISCH_TAC `&0 < Md` THEN UNDISCH_TAC `&1 < x` THEN
  CONV_TAC REAL_FIELD);;

(* The template profile on the window: E = A f for y <= yend, U = k eta for  *)
(* y <= yps.                                                                  *)
let NS_T46A4T_ET_WIN = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) y eta.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     &4 <= ns_l49r_T7 lam h /\ y <= ns_l49r_yend Md lam
     ==> ns_l49r_Et Md Pstar lam h a1 a2 y eta = ns_l49r_A Md Pstar lam h y * ns_l49r_f eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4A_BUMPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_B1 Md lam y = &0 /\ ns_l49r_B2 Md lam y = &0` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN DISJ1_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4A_TM_VALUES) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_l49r_Tm Md lam h y = &1` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ns_l49r_ytail] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_l49r_Et; ns_l49r_E0; ns_l49r_Sh] THEN REAL_ARITH_TAC);;

let NS_T46A4T_UT_WIN = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) y eta.
     &0 < lam /\ lam < &1 / &1000 /\ y <= ns_l49r_yps Md lam
     ==> ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta = ns_l49r_k Md y * eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_Ut] THEN
  SUBGOAL_THEN `ns_l49r_Rb lam Amp c1 c2 (y - ns_l49r_yps Md lam) eta = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46A4A_RB_ZERO THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* The specific maps on the window, for every eta.                            *)
let NS_T46A4T_MAPS_WIN = prove
 (`!Md Pstar lam h t s.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     &4 <= ns_l49r_T7 lam h /\ &0 < t
     ==> (log t <= ns_l49r_yend Md lam
          ==> ns_pv (ns_l49r_Fn Md Pstar lam h) t s =
              ns_l49r_A Md Pstar lam h (log t) * ns_l49r_f s / sqrt(&2 * t) /\
              ns_profE (ns_l49r_Fn Md Pstar lam h) t s =
              ns_l49r_A Md Pstar lam h (log t) * ns_l49r_f s) /\
         (log t <= ns_l49r_yps Md lam
          ==> ns_pv (ns_l49r_Un Md Pstar lam h) t s = ns_l49r_k Md (log t) * s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[ns_l49r_Fn; NS_T46A4A_FMAP; ns_l49r_E] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`;
                  `ns_l49r_a1 Md Pstar lam h`; `ns_l49r_a2 Md Pstar lam h`; `log t`; `s:real`]
                 NS_T46A4T_ET_WIN) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[real_div; REAL_MUL_ASSOC];
    REWRITE_TAC[ns_l49r_Un; NS_T46A4A_UMAP; ns_l49r_U] THEN
    MATCH_MP_TAC NS_T46A4T_UT_WIN THEN ASM_REWRITE_TAC[]]);;

(* The smoothness context of a parameter point (SCHEDULE).                    *)
let NS_T46A4T_CTX_SMOOTH = prove
 (`!Md Pstar lam h e.
     ns_t46a4t_ctx Md Pstar lam h e
     ==> &0 < e /\ open {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} /\
         ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
           (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) /\
         (!x eta. &0 <= x /\ abs eta < &1 + e
                  ==> ns_l49r_integ (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta) /\
         (!x eta. &0 < x /\ abs eta <= &1 ==> &0 < ns_pv (ns_l49r_Fn Md Pstar lam h) x eta)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46a4t_ctx] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_Fn Md Pstar lam h =
                ns_l49r_FT Md Pstar lam h (ns_l49r_a1 Md Pstar lam h) (ns_l49r_a2 Md Pstar lam h) /\
                ns_l49r_Un Md Pstar lam h =
                ns_l49r_UT Md Pstar lam h (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                  (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h) (ns_l49r_a2 Md Pstar lam h)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ns_l49r_Fn; ns_l49r_FT; ns_l49r_E; ns_l49r_Un; ns_l49r_UT; ns_l49r_U];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`;
                `ns_l49r_Amp Md Pstar lam h`; `ns_l49r_c1 Md Pstar lam h`;
                `ns_l49r_c2 Md Pstar lam h`; `ns_l49r_a1 Md Pstar lam h`;
                `ns_l49r_a2 Md Pstar lam h`; `e:real`] NS_T46L49R_SCHEDULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[NS_T46A4A_OPEN_STRIPS] THEN
  UNDISCH_TAC `ns_l49r_ampreg e (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                 (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h)
                 (ns_l49r_a2 Md Pstar lam h)` THEN
  SIMP_TAC[ns_l49r_ampreg]);;


