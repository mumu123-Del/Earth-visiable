(* ========================================================================= *)
(* Unit ns_t46_a4c: part (c) of the proof of Prop A.4:                       *)
(*   NS_T46L49R_CONE_A, the normalized cone on [e^-5, e^yps] (reference,     *)
(*   first transition, slow axial drop, ramp to slope -lam, intermediate     *)
(*   hold).  Paper Section A.5 (A.24)-(A.27); Lean OutgoingEntranceCone,     *)
(*   ShapedWaitBounds.                                                       *)
(* Route: on the window x <= e^yps the profile is E = A(log x) f(eta),       *)
(* U = k(log x) eta. Qs (moment form) is explicit for x <= 1 and is          *)
(* propagated by the first ODE of MF_ODE, (x^2 F Qs)' = x F Sq with          *)
(* Sq >= D g - h (g = 2 eta^2/(1 + eta^2)), compared with                    *)
(* Gamma = x^2 F (fragments p4-p7). Ns (moment form) is explicit on the      *)
(* whole window: the moments M, S and the pressure P = Pi0 + Cp are          *)
(* explicit there, with Pi0 + Cp = -(rho2 f^2 + T1 f + T0)/2 and             *)
(* rho2 = 5 Pstar^2 + T2 - 2 Cp0; by the substitution y = log t,             *)
(* rho2 and T1, T0 are half-line tails of (A Tm)^2 w, of order A(log x)^2    *)
(* (fragments p8-p14). The cone constants are explicit: c0 = 2 lam.          *)
(* Fragments: f0 header and constants; p1 regime; p2 window identities; p3   *)
(* reference eta-partials, Qs for x <= 1, M = eta Km; p4-p7 the Qs           *)
(* bounds; p11-p13 K2, IA, S, W and Ns on the window; p14 the Ns bounds; a1  *)
(* the cone assembly and NS_T46L49R_CONE_A. The window-free tools (decay of  *)
(* A, T2, T1, T0, Cp, the pressure, the comparisons) are in ns_t46_a4tools2. *)
(* Uses SCHEDULE (ns_t46_a4a), MF_ODE (ns_t46_mfode) and MOMENTS             *)
(* (ns_t46_a4b: T7 >= 4 and the regularity of the amplitudes).               *)
(* ========================================================================= *)

needs "src/ns_t46_a4tools2.ml";;
needs "src/ns_t46_a4b.ml";;

prioritize_real();;

type_invention_error := true;;

(* The constants of the w-bound beyond x = 1 (B6 = 12 B4 / Pstar with       *)
(* B4 = 50 + 3400 Pstar^2 + Cg e^(Td+1), Cg = 12 csig + 37) and the bound Bw *)
(* of w = Ns / (E Qs) on the whole window.                                   *)
let ns_t46a4c_B6 = new_definition
 `ns_t46a4c_B6 Md Pstar =
    &12 * (&50 + &3400 * Pstar pow 2 +
           (&12 * ns_t46a4t_csig + &37) * exp(ns_l49r_Td Md + &1)) / Pstar`;;

let ns_t46a4c_Bw = new_definition
 `ns_t46a4c_Bw Md Pstar lam =
    &3 * ns_t46a4c_B6 Md Pstar * (ns_l49r_Td Md + &3 + ns_l49r_Tw lam) *
    exp(lam * (&1 + ns_l49r_Tw lam))`;;

(* The quantitative regime of the cone: Md large (the drop margin), Pstar   *)
(* large (A >= 1 on the drop), lam small (lam w^2 <= 1/2 on the hold),      *)
(* h small (Qs stays positive).                                              *)
let ns_t46a4c_reg = new_definition
 `ns_t46a4c_reg Md Pstar lam h <=>
    &1 <= Md /\ &16 * ns_t46a4t_csig <= Md /\
    &704 * ns_t46a4t_csig * (&707 + &12 * ns_t46a4t_csig) <= Md /\
    exp(exp Md + &11) <= Pstar /\ lam < &1 / &1000 /\
    lam * ns_t46a4c_B6 Md Pstar pow 2 * (ns_l49r_Td Md + &3 + ns_l49r_Tw lam) pow 2 *
          exp(&2 * lam * (&1 + ns_l49r_Tw lam)) <= &1 / &2 /\
    &2 * h < lam /\ h <= exp(--(ns_l49r_yps Md lam)) / &40`;;

(* ========================================================================= *)
(* Fragment p1: the regime: a bound for sigma', the slope on the stages and  *)
(* the amplitude A on the stages.                                            *)
(* ========================================================================= *)

(* The hold condition of the regime holds for all small lam.                 *)
let NS_T46A4C_LAM_SMALL = prove
 (`!B TT. &0 <= TT
         ==> ?l0. &0 < l0 /\
                  !lam. &0 < lam /\ lam < l0
                        ==> lam < &1 / &1000 /\
                            lam * B pow 2 * (TT + &3 + &60 * log(inv lam)) pow 2 *
                            exp(&2 * lam * (&1 + &60 * log(inv lam))) <= &1 / &2`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = &2 * B pow 2 * (TT + &243) pow 2 * exp(&482) + &1` THEN
  SUBGOAL_THEN `&1 <= K /\ &2 * B pow 2 * (TT + &243) pow 2 * exp(&482) <= K`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    SUBGOAL_THEN `&0 <= &2 * B pow 2 * (TT + &243) pow 2 * exp(&482)` MP_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `min (&1 / &1000) (inv K pow 2)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `lam:real` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < sqrt(sqrt lam) /\ sqrt(sqrt lam) pow 4 = lam /\
                sqrt(sqrt lam) pow 2 = sqrt lam` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < sqrt lam` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `sqrt(sqrt lam) pow 2 = sqrt lam` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_POS_LT] THEN
    REWRITE_TAC[REAL_ARITH `x pow 4 = (x pow 2) pow 2`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POW_2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `s = sqrt(sqrt lam)` THEN
  SUBGOAL_THEN `s pow 2 <= inv K` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt(inv K pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_MONO_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC POW_2_SQRT THEN
      REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `s <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[ARITH_EQ; REAL_POW_ONE; REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv K` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(inv lam) /\ log(inv lam) <= &4 * inv s` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `inv lam = inv s pow 4` SUBST1_TAC THENL
     [UNDISCH_TAC `s pow 4 = lam` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[REAL_POW_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv s` ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_POW] THEN
    SUBGOAL_THEN `&1 <= inv s` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `inv s` NS_T46A4T_LOG_LE) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= inv s /\ &0 < inv s` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_INV_1_LE]; ALL_TAC] THEN
  (* the polynomial part *)
  SUBGOAL_THEN `lam * (TT + &3 + &60 * log(inv lam)) pow 2 <= (TT + &243) pow 2 * s pow 2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= TT + &3 + &60 * log(inv lam) /\
                  TT + &3 + &60 * log(inv lam) <= (TT + &243) * inv s` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(TT + &3) * &1 <= (TT + &3) * inv s` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `lam * ((TT + &243) * inv s) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `s pow 4 = lam` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  (* the exponential part *)
  SUBGOAL_THEN `exp(&2 * lam * (&1 + &60 * log(inv lam))) <= exp(&482)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `lam * log(inv lam) <= &4` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `lam * (&4 * inv s)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
      UNDISCH_TAC `s pow 4 = lam` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `s pow 4 * &4 * inv s = &4 * s pow 3` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> &4 * x <= &4`) THEN
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* combine *)
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `B pow 2 * ((TT + &243) pow 2 * s pow 2) * exp(&482)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `lam * B pow 2 * (TT + &3 + &60 * log(inv lam)) pow 2 *
                  exp(&2 * lam * (&1 + &60 * log(inv lam))) =
                  B pow 2 * (lam * (TT + &3 + &60 * log(inv lam)) pow 2) *
                  exp(&2 * lam * (&1 + &60 * log(inv lam)))` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC NS_T46A4T_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `B pow 2 * ((TT + &243) pow 2 * s pow 2) * exp(&482) =
                (B pow 2 * (TT + &243) pow 2 * exp(&482)) * s pow 2` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(B pow 2 * (TT + &243) pow 2 * exp(&482)) * inv K` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < K` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC);;
(* The regime: the order of choices (Md, then Pstar, then lam, then h)      *)
(* admits the quantitative thresholds of the cone.                           *)
let NS_T46A4C_REGIME = prove
 (`ns_l49r_ev (\Md Pstar lam h. ns_t46a4c_reg Md Pstar lam h)`,
  REWRITE_TAC[ns_l49r_ev; ns_t46a4c_reg; ns_l49r_Tw] THEN
  EXISTS_TAC `max (&1) (max (&16 * ns_t46a4t_csig)
                       (&704 * ns_t46a4t_csig * (&707 + &12 * ns_t46a4t_csig)))` THEN
  X_GEN_TAC `Md:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  EXISTS_TAC `exp(exp Md + &11)` THEN X_GEN_TAC `Pstar:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ns_t46a4c_B6 Md Pstar`; `ns_l49r_Td Md`] NS_T46A4C_LAM_SMALL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ns_l49r_Td] THEN MP_TAC(SPEC `Md:real` REAL_EXP_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `l0:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `lam:real` THEN STRIP_TAC THEN
  EXISTS_TAC `min (lam / &2) (exp(--(ns_l49r_yps Md lam)) / &40)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `h:real` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lam:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment p2: the profile on the window: derivative uniqueness tools, the  *)
(* derivatives of sigma, A, F = A(log x) f / sqrt(2x) and k(log x), the      *)
(* window formulas of E, U and of the maps, the smoothness context, and      *)
(* NS_T46A4C_WIN.                                                            *)
(* ========================================================================= *)

let NS_T46A4C_WIN = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yps Md lam /\
     abs eta <= &1
     ==> ns_pv (ns_l49r_Fn Md Pstar lam h) x eta =
         ns_l49r_A Md Pstar lam h (log x) * ns_l49r_f eta / sqrt(&2 * x) /\
         ns_profE (ns_l49r_Fn Md Pstar lam h) x eta =
         ns_l49r_A Md Pstar lam h (log x) * ns_l49r_f eta /\
         ns_pv (ns_l49r_Un Md Pstar lam h) x eta = ns_l49r_k Md (log x) * eta /\
         ns_profa (ns_l49r_Fn Md Pstar lam h) x eta = &2 - &2 * ns_l49r_l0 Md lam h (log x) /\
         ns_profl (ns_l49r_Fn Md Pstar lam h) x eta = ns_l49r_l0 Md lam h (log x) /\
         ns_peta (ns_l49r_Fn Md Pstar lam h) x eta / ns_pv (ns_l49r_Fn Md Pstar lam h) x eta =
         --(&2 * eta / (&1 + eta pow 2)) /\
         ns_peta (ns_l49r_Un Md Pstar lam h) x eta = ns_l49r_k Md (log x) /\
         ((log x <= &1 \/ exp Md <= log x) ==> ns_pX (ns_l49r_Un Md Pstar lam h) x eta = &0) /\
         (&1 <= log x
          ==> abs(x * ns_pX (ns_l49r_Un Md Pstar lam h) x eta) * Md * log x <=
              &4 * ns_t46a4t_csig * abs eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN REWRITE_TAC[ns_t46a4t_ctx] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)` THEN
  REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `V = {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
  SUBGOAL_THEN `!t s. &0 < t /\ abs s <= &1 ==> vector[t;s]:real^2 IN V` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log x <= ns_l49r_yend Md lam` ASSUME_TAC THENL
   [UNDISCH_TAC `log x <= ns_l49r_yps Md lam` THEN UNDISCH_TAC `ns_l49r_yps Md lam + &13 / lam = ns_l49r_yend Md lam` THEN
    UNDISCH_TAC `&13000 < &13 / lam` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!t s. &0 < t /\ t <= x
                ==> ns_pv (ns_l49r_Fn Md Pstar lam h) t s =
                    ns_l49r_A Md Pstar lam h (log t) * ns_l49r_f s / sqrt(&2 * t) /\
                    ns_profE (ns_l49r_Fn Md Pstar lam h) t s = ns_l49r_A Md Pstar lam h (log t) * ns_l49r_f s /\
                    ns_pv (ns_l49r_Un Md Pstar lam h) t s = ns_l49r_k Md (log t) * s` (LABEL_TAC "maps") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `log t <= log x` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `log t <= ns_l49r_yend Md lam /\ log t <= ns_l49r_yps Md lam` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `log t <= log x` THEN UNDISCH_TAC `log x <= ns_l49r_yps Md lam` THEN
      UNDISCH_TAC `log x <= ns_l49r_yend Md lam` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `t:real`; `s:real`]
                 NS_T46A4T_MAPS_WIN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "maps" (MP_TAC o SPECL [`x:real`; `eta:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `P = ns_l49r_A Md Pstar lam h (log x) * ns_l49r_f eta / sqrt(&2 * x)` THEN
  SUBGOAL_THEN `&0 < P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_l49r_A] THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[NS_T46A4A_F] THEN
      MATCH_MP_TAC SQRT_POS_LT THEN UNDISCH_TAC `&0 < x` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the x-derivative of F *)
  SUBGOAL_THEN `ns_pX (ns_l49r_Fn Md Pstar lam h) x eta = P * (ns_l49r_l0 Md lam h (log x) - &1) / x` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4T_PX_FROM THEN
    MAP_EVERY EXISTS_TAC [`V:real^2->bool`;
      `\t. ns_l49r_A Md Pstar lam h (log t) * ns_l49r_f eta / sqrt(&2 * t)`; `x:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "maps" (MP_TAC o SPECL [`t:real`; `eta:real`]) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `x - x < t` THEN UNDISCH_TAC `t <= x` THEN REAL_ARITH_TAC; SIMP_TAC[]];
      EXPAND_TAC "P" THEN MATCH_MP_TAC NS_T46A4T_FN_XDERIV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the eta-derivative of F *)
  SUBGOAL_THEN `ns_peta (ns_l49r_Fn Md Pstar lam h) x eta =
                ns_l49r_A Md Pstar lam h (log x) *
                ((--(&2 * eta) * ns_l49r_f eta pow 2) / sqrt(&2 * x))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4T_PETA_FROM THEN
    MAP_EVERY EXISTS_TAC [`V:real^2->bool`;
      `\s. ns_l49r_A Md Pstar lam h (log x) * ns_l49r_f s / sqrt(&2 * x)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `s:real` THEN REWRITE_TAC[] THEN
      USE_THEN "maps" (MP_TAC o SPECL [`x:real`; `s:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; SIMP_TAC[]];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_CDIV_ATREAL THEN
      REWRITE_TAC[ETA_AX; NS_T46A4T_F_DERIV]];
    ALL_TAC] THEN
  (* the values of a, l and the ratio *)
  ASM_REWRITE_TAC[ns_profa; ns_profl] THEN
  SUBGOAL_THEN `&0 < ns_l49r_A Md Pstar lam h (log x) /\ &0 < sqrt(&2 * x) /\
                ns_l49r_f eta = inv(&1 + eta pow 2) /\ &0 < &1 + eta pow 2` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ns_l49r_A] THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      MATCH_MP_TAC SQRT_POS_LT THEN UNDISCH_TAC `&0 < x` THEN REAL_ARITH_TAC;
      REWRITE_TAC[ns_l49r_f];
      MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `&0 < P` THEN UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `&0 < P` THEN UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[ASSUME `ns_l49r_f eta = inv(&1 + eta pow 2)`] THEN
    UNDISCH_TAC `&0 < ns_l49r_A Md Pstar lam h (log x)` THEN
    UNDISCH_TAC `&0 < sqrt(&2 * x)` THEN UNDISCH_TAC `&0 < &1 + eta pow 2` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4T_PETA_FROM THEN
    MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `\s. ns_l49r_k Md (log x) * s`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `s:real` THEN REWRITE_TAC[] THEN
      USE_THEN "maps" (MP_TAC o SPECL [`x:real`; `s:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; SIMP_TAC[]];
      MP_TAC(ISPEC `atreal eta` HAS_REAL_DERIVATIVE_ID) THEN
      DISCH_THEN(MP_TAC o SPEC `ns_l49r_k Md (log x)` o MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
      REWRITE_TAC[REAL_MUL_RID]];
    ALL_TAC] THEN
  (* the x-derivative of U *)
  SUBGOAL_THEN `!t. &0 < t /\ t <= x ==> ns_pv (ns_l49r_Un Md Pstar lam h) t eta = ns_l49r_k Md (log t) * eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "maps" (MP_TAC o SPECL [`t:real`; `eta:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x < exp(&1) ==> ns_pX (ns_l49r_Un Md Pstar lam h) x eta = &0` ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC NS_T46A4T_PX_FROM THEN
    MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `\t. ns_l49r_k Md (log t) * eta`; `x:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `x - x < t` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\t:real. &4 * eta`; `min x (exp(&1) - x)`] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_LT_MIN] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < t /\ t < exp(&1)` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `log t <= &1` ASSUME_TAC THENL
     [MP_TAC(SPECL [`t:real`; `exp(&1)`] LOG_MONO_LE_IMP) THEN
      ASM_REWRITE_TAC[LOG_EXP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ns_l49r_k];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(&1) <= x
                ==> ns_pX (ns_l49r_Un Md Pstar lam h) x eta =
                    --(&4 * real_derivative ns_l49_sig (log(log x) / Md) / (Md * log x * x)) *
                    eta` ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC NS_T46A4T_PX_FROM THEN
    MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `\t. ns_l49r_k Md (log t) * eta`; `x:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `x - x < t` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_ATREAL THEN
    MATCH_MP_TAC NS_T46A4T_KX_DERIV THEN ASM_REWRITE_TAC[] THEN
    MP_TAC NS_T46A4T_NUMS THEN UNDISCH_TAC `exp(&1) <= x` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC NS_T46A4T_SIGD THEN STRIP_TAC THEN
  SUBGOAL_THEN `exp(&1) <= x ==> &1 <= log x` ASSUME_TAC THENL
   [DISCH_TAC THEN MP_TAC(SPECL [`exp(&1)`; `x:real`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= log x ==> exp(&1) <= x` ASSUME_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `x = exp(log x)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[EXP_LOG]; REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC `x < exp(&1)` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `exp(&1) <= x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= log x` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `real_derivative ns_l49_sig (log(log x) / Md) = &0` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
       [DISJ1_TAC THEN SUBGOAL_THEN `log x = &1` SUBST1_TAC THENL
         [ASM_REAL_ARITH_TAC; REWRITE_TAC[LOG_1; real_div; REAL_MUL_LZERO; REAL_LE_REFL]];
        DISJ2_TAC THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
        MP_TAC(SPECL [`exp Md`; `log x`] LOG_MONO_LE_IMP) THEN
        ASM_REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `exp(&1) <= x` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `abs(x * --(&4 * real_derivative ns_l49_sig (log(log x) / Md) / (Md * log x * x)) * eta) *
                Md * log x =
                &4 * abs(real_derivative ns_l49_sig (log(log x) / Md)) * abs eta` SUBST1_TAC THENL
   [SUBGOAL_THEN `x * --(&4 * real_derivative ns_l49_sig (log(log x) / Md) / (Md * log x * x)) * eta =
                  --(&4 * real_derivative ns_l49_sig (log(log x) / Md) * eta) / (Md * log x)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < x` THEN UNDISCH_TAC `&1 <= log x` THEN UNDISCH_TAC `&0 < Md` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < log x` ASSUME_TAC THENL
     [UNDISCH_TAC `&1 <= log x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < Md * log x` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < a ==> abs a = a`; REAL_ABS_NEG; REAL_ABS_MUL;
                 REAL_ABS_NUM] THEN
    UNDISCH_TAC `&0 < log x` THEN UNDISCH_TAC `&0 < Md` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ARITH `&0 <= &4`]);;


(* ========================================================================= *)
(* Fragment p3: the moments on the window: the reference moments for       *)
(* x <= 1 and their eta-partials, Qs in closed form for x <= 1, the axial  *)
(* moment M = eta Km(x) on the window.                                       *)
(* ========================================================================= *)

(* The eta-partials of the moment maps for 0 < x <= 1.                        *)
let NS_T46A4C_REF_DETA = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ x <= &1 /\ abs eta <= &1
     ==> ns_bp_deta (ns_momM (ns_l49r_Un Md Pstar lam h)) x eta = &4 * x /\
         ns_bp_deta (ns_momI (ns_l49r_Fn Md Pstar lam h)) x eta =
         &5 / &8 * sqrt(&2) * Pstar * (--(&2 * eta) * ns_l49r_f eta pow 2) * x rpow (&8 / &5) /\
         ns_bp_deta (ns_momJ (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)) x eta =
         &5 / &2 * sqrt(&2) * Pstar *
         (ns_l49r_f eta + eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) * x rpow (&8 / &5) /\
         ns_bp_deta (ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)) x eta =
         &32 * eta * x -
         &5 / &12 * Pstar pow 2 * (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) *
         x rpow (&6 / &5) /\
         ns_bp_deta (ns_momCp (ns_l49r_Fn Md Pstar lam h)) x eta =
         &5 / &2 * Pstar pow 2 * (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) *
         x rpow (&1 / &5)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  UNDISCH_TAC `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
                 (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)` THEN
  REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[x;eta]:real^2 IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`]
               NS_T46A4C_REF_MOMENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[NS_T46A4C_DETA_PETA] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC NS_T46A4T_PETA_FROM THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THENL
   [EXISTS_TAC `\s. &4 * s * x`;
    EXISTS_TAC `\s. &5 / &8 * sqrt(&2) * Pstar * ns_l49r_f s * x rpow (&8 / &5)`;
    EXISTS_TAC `\s. &5 / &2 * s * sqrt(&2) * Pstar * ns_l49r_f s * x rpow (&8 / &5)`;
    EXISTS_TAC `\s. &16 * s pow 2 * x - &5 / &12 * (Pstar * ns_l49r_f s) pow 2 * x rpow (&6 / &5)`;
    EXISTS_TAC `\s. &5 / &2 * (Pstar * ns_l49r_f s) pow 2 * x rpow (&1 / &5)`] THEN
  ASM_REWRITE_TAC[NS_T46A4C_MMAP_PV] THEN
  NS_T46A4T_DIFF_TAC NS_T46A4C_F_CHAIN THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC);;

(* Qs (moment form) for 0 < x <= 1, in closed form.                           *)
let NS_T46A4C_Q_REF = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ x <= &1 /\ abs eta <= &1
     ==> ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta =
         &9 / &8 - &5 / &8 * h + &2 * h * eta pow 2 +
         &5 / &8 * ((&1 / &2 - h) + &4 * (&1 - eta pow 2)) *
         (&2 * eta pow 2 / (&1 + eta pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_REF_DETA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_REF_MOMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_REF_SPEC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Pstar:real`; `ns_l49r_Fn Md Pstar lam h`; `ns_l49r_Un Md Pstar lam h`;
                 `x:real`; `eta:real`] NS_T46A4A_REF_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_bp_Qm; ns_bp_Wm; ns_dd] THEN
  SUBGOAL_THEN `x rpow (&8 / &5) = x * x rpow (&3 / &5)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD_ALT; REAL_LT_IMP_LE] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM REAL_POW_1] THEN
    ASM_SIMP_TAC[GSYM RPOW_POW; GSYM RPOW_ADD] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x rpow (&3 / &5) /\ &0 < sqrt(&2) /\ &0 < &1 + eta pow 2 /\ &0 < Pstar`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; SQRT_POS_LT; REAL_ARITH `&0 < &2`] THEN
    CONJ_TAC THENL [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_f; RPOW_0] THEN
  UNDISCH_TAC `&0 < x rpow (&3 / &5)` THEN UNDISCH_TAC `&0 < sqrt(&2)` THEN
  UNDISCH_TAC `&0 < &1 + eta pow 2` THEN UNDISCH_TAC `&0 < Pstar` THEN UNDISCH_TAC `&0 < x` THEN
  CONV_TAC REAL_FIELD);;

(* The axial profile on the window, for every eta: U = k(log t) eta.        *)
let NS_T46A4C_U_WIN = prove
 (`!Md Pstar lam h e x t s.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < t /\ t <= x /\ log x <= ns_l49r_yps Md lam
     ==> ns_pv (ns_l49r_Un Md Pstar lam h) t s = ns_l49r_k Md (log t) * s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46a4t_ctx] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `t:real`; `s:real`]
               NS_T46A4T_MAPS_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log x` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]);;

(* The axial moment on the window is linear in eta.                           *)
let NS_T46A4C_KM_LIN = prove
 (`!Md Pstar lam h e x s.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yps Md lam
     ==> ns_momM (ns_l49r_Un Md Pstar lam h) x s =
         s * ns_momM (ns_l49r_Un Md Pstar lam h) x (&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  REWRITE_TAC[ns_momM] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,x]) (\t. ns_pv (ns_l49r_Un Md Pstar lam h) t s) =
                real_integral (real_interval[&0,x])
                  (\t. s * ns_pv (ns_l49r_Un Md Pstar lam h) t (&1))` SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `t:real`]
                 NS_T46A4C_U_WIN) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `&1`] o check (fun th ->
    can (find_term ((=) `ns_l49r_integ`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[ns_l49r_integ]]);;

(* M_eta = Km(x) = M(x, 1) on the window.                                     *)
let NS_T46A4C_KM_DETA = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yps Md lam /\ abs eta <= &1
     ==> ns_bp_deta (ns_momM (ns_l49r_Un Md Pstar lam h)) x eta =
         ns_momM (ns_l49r_Un Md Pstar lam h) x (&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  UNDISCH_TAC `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
                 (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)` THEN
  REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  REWRITE_TAC[NS_T46A4C_DETA_PETA] THEN MATCH_MP_TAC NS_T46A4T_PETA_FROM THEN
  MAP_EVERY EXISTS_TAC [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`;
                        `\s. s * ns_momM (ns_l49r_Un Md Pstar lam h) x (&1)`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    GEN_TAC THEN REWRITE_TAC[NS_T46A4C_MMAP_PV] THEN
    MATCH_MP_TAC NS_T46A4C_KM_LIN THEN EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPEC `atreal eta` HAS_REAL_DERIVATIVE_ID) THEN
    DISCH_THEN(MP_TAC o SPEC `ns_momM (ns_l49r_Un Md Pstar lam h) x (&1)` o
      MATCH_MP HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
    REWRITE_TAC[REAL_MUL_LID]]);;

(* ns_t46_a4c p4: the reference integral Km of Un on the window.             *)

(* Integrals of a function with values in [0, 4].                             *)
let NS_T46A4C_INT04 = prove
 (`!v x. &0 < x /\ v real_integrable_on real_interval[&0,x] /\ (!t. &0 <= v t /\ v t <= &4)
         ==> &0 <= real_integral (real_interval[&0,x]) v /\
             real_integral (real_interval[&0,x]) v <= &4 * x /\
             ((!t. &0 < t /\ t <= x ==> v t = &4) ==> real_integral (real_interval[&0,x]) v = &4 * x) /\
             (!X0. &0 < X0 /\ X0 <= x /\ (!t. X0 <= t /\ t <= x ==> v t = &0)
                   ==> real_integral (real_interval[&0,x]) v <= &4 * X0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a. &0 <= a ==> real_integral (real_interval[&0,a]) (\t:real. &4) = &4 * a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC `x:real` (ASSUME `!a. &0 <= a ==> real_integral (real_interval[&0,a]) (\t:real. &4) = &4 * a`)) THEN
    ANTS_TAC THENL [UNDISCH_TAC `&0 < x` THEN REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST];
    DISCH_TAC THEN
    MP_TAC(SPEC `x:real` (ASSUME `!a. &0 <= a ==> real_integral (real_interval[&0,a]) (\t:real. &4) = &4 * a`)) THEN
    ANTS_TAC THENL [UNDISCH_TAC `&0 < x` THEN REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `&0 <= t` THEN UNDISCH_TAC `~(t = &0)` THEN UNDISCH_TAC `t <= x` THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `X0:real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`v:real->real`; `&0`; `x:real`; `X0:real`] REAL_INTEGRAL_COMBINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < X0` THEN REAL_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `real_integral (real_interval[X0,x]) (v:real->real) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ_0 THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_RID] THEN
    MP_TAC(SPEC `X0:real` (ASSUME `!a. &0 <= a ==> real_integral (real_interval[&0,a]) (\t:real. &4) = &4 * a`)) THEN
    ANTS_TAC THENL [UNDISCH_TAC `&0 < X0` THEN REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
    MAP_EVERY EXISTS_TAC [`&0`; `x:real`] THEN ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
    UNDISCH_TAC `&0 < X0` THEN UNDISCH_TAC `X0 <= x` THEN REAL_ARITH_TAC]);;

(* Bounds for Km(x) = M(x, 1) = int_0^x k(log t) dt on the window.          *)
let NS_T46A4C_KM_BOUNDS = prove
 (`!Md Pstar lam h e x.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yps Md lam
     ==> &0 <= ns_momM (ns_l49r_Un Md Pstar lam h) x (&1) /\
         ns_momM (ns_l49r_Un Md Pstar lam h) x (&1) <= &4 * x /\
         (x <= exp(&1) ==> ns_momM (ns_l49r_Un Md Pstar lam h) x (&1) = &4 * x) /\
         (exp(ns_l49r_Td Md + &1) <= x ==> ns_momM (ns_l49r_Un Md Pstar lam h) x (&1) <= x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  SUBGOAL_THEN `&0 < Md` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\t. ns_pv (ns_l49r_Un Md Pstar lam h) t (&1)) real_integrable_on
                real_interval[&0,x]` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `&1`] o check (fun th ->
      can (find_term ((=) `ns_l49r_integ`)) (concl th))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_ABS_NUM] THEN UNDISCH_TAC `&0 < x` THEN UNDISCH_TAC `&0 < e` THEN
      REAL_ARITH_TAC;
      SIMP_TAC[ns_l49r_integ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. t IN real_interval[&0,x] DIFF {&0}
                    ==> (\t. ns_l49r_k Md (log t)) t = (\t. ns_pv (ns_l49r_Un Md Pstar lam h) t (&1)) t`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `t:real`; `&1`]
                 NS_T46A4C_U_WIN) THEN
    REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 <= t` THEN UNDISCH_TAC `~(t = &0)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_momM (ns_l49r_Un Md Pstar lam h) x (&1) =
                real_integral (real_interval[&0,x]) (\t. ns_l49r_k Md (log t))` SUBST1_TAC THENL
   [REWRITE_TAC[ns_momM] THEN MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
    ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. ns_l49r_k Md (log t)`; `x:real`] NS_T46A4C_INT04) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] REAL_INTEGRABLE_SPIKE) THEN
    MAP_EVERY EXISTS_TAC [`\t. ns_pv (ns_l49r_Un Md Pstar lam h) t (&1)`; `{&0}`] THEN
    ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> concl th = `!y. y <= &1 ==> ns_l49r_k Md y = &4`)) THEN
    MP_TAC(SPECL [`t:real`; `exp(&1)`] LOG_MONO_LE_IMP) THEN REWRITE_TAC[LOG_EXP] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `t <= x` THEN UNDISCH_TAC `x <= exp(&1)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&4 * exp(exp Md) <= x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(ns_l49r_Td Md + &1)` THEN
    ASM_REWRITE_TAC[ns_l49r_Td] THEN
    REWRITE_TAC[REAL_ARITH `(e + &10) + &1 = &11 + e`] THEN REWRITE_TAC[REAL_EXP_ADD] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MP_TAC(SPEC `&11` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 * exp(exp Md)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN CONJ_TAC THENL
   [MP_TAC(SPEC `exp Md` REAL_EXP_POS_LT) THEN UNDISCH_TAC `&4 * exp(exp Md) <= x` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> concl th = `!y. exp Md <= y ==> ns_l49r_k Md y = &0`)) THEN
  MP_TAC(SPECL [`exp(exp Md)`; `t:real`] LOG_MONO_LE_IMP) THEN
  REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ns_t46_a4c p5: Gamma, the comparison principle and the source bound.      *)

(* Pure arithmetic core of the source lower bound.                           *)
let NS_T46A4C_SQ_ARITH = prove
 (`!W l h k eta d G2 D.
     &0 <= --(W * l) /\ &0 <= h /\ &0 <= k /\ &0 <= d /\ &0 <= eta * G2 /\
     D = &1 / &2 - h
     ==> D * (eta * G2) - h <=
         --(W * l) - h * (&1 - &2 * eta * (k * eta)) - (D * eta + d * (k * eta)) * --G2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= h * k * (eta * eta)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_SQUARE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= d * k * (eta * G2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 <= --(W * l)` THEN UNDISCH_TAC `&0 <= h * k * (eta * eta)` THEN
  UNDISCH_TAC `&0 <= d * k * (eta * G2)` THEN UNDISCH_TAC `D = &1 / &2 - h` THEN
  REAL_ARITH_TAC);;

(* The MF_ODE source of Qs is at least D g - h on the window.                 *)
let NS_T46A4C_SQ_LOWER = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yps Md lam /\ abs eta <= &1
     ==> (&1 / &2 - h) * (&2 * eta pow 2 / (&1 + eta pow 2)) - h <=
         --(ns_bp_Wm h (ns_l49r_Un Md Pstar lam h) x eta * ns_profl (ns_l49r_Fn Md Pstar lam h) x eta) -
         h * (&1 - &2 * eta * ns_pv (ns_l49r_Un Md Pstar lam h) x eta) -
         ns_profHc h (ns_l49r_Un Md Pstar lam h) x eta * ns_peta (ns_l49r_Fn Md Pstar lam h) x eta / ns_pv (ns_l49r_Fn Md Pstar lam h) x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`]
               NS_T46A4C_KM_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4T_L0BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_bp_Wm h (ns_l49r_Un Md Pstar lam h) x eta =
                &1 - (ns_momM (ns_l49r_Un Md Pstar lam h) x (&1) * (&1 - &2 * h * eta pow 2)) / x`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_Wm; ns_dd] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
                 NS_T46A4C_KM_LIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
                 NS_T46A4C_KM_DETA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h * eta pow 2 /\ h * eta pow 2 <= h` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= h * (&1 - e) ==> h * e <= h`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `e <= &1 ==> &0 <= &1 - e`) THEN
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
      MATCH_MP_TAC(REAL_ARITH `x * x <= &1 * &1 ==> x pow 2 <= &1`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= --(ns_bp_Wm h (ns_l49r_Un Md Pstar lam h) x eta * ns_profl (ns_l49r_Fn Md Pstar lam h) x eta)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `log x <= &1` THENL
     [SUBGOAL_THEN `x <= exp(&1)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(log x)` THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[EXP_LOG; REAL_LE_REFL]; ASM_REWRITE_TAC[REAL_EXP_MONO_LE]];
        ALL_TAC] THEN
      SUBGOAL_THEN `ns_momM (ns_l49r_Un Md Pstar lam h) x (&1) = &4 * x` SUBST1_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `exp(&1)`)) (concl th) && is_imp (concl th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `((&4 * x) * (&1 - &2 * h * eta pow 2)) / x = &4 * (&1 - &2 * h * eta pow 2)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= ns_l49r_l0 Md lam h (log x)` ASSUME_TAC THENL
       [ASM_CASES_TAC `log x <= &0` THENL
         [MATCH_MP_TAC(REAL_ARITH `y = &3 / &5 ==> &0 <= y`) THEN
          FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            can (find_term ((=) `&3 / &5`)) (concl th) &&
            not (can (find_term ((=) `(/\)`)) (snd(strip_forall(concl th)))))) THEN
          ASM_REWRITE_TAC[];
          FIRST_X_ASSUM(MP_TAC o SPEC `log x` o check (fun th ->
            can (find_term ((=) `&3 / &5`)) (concl th) &&
            can (find_term ((=) `(/\)`)) (snd(strip_forall(concl th))))) THEN
          ANTS_TAC THENL
           [UNDISCH_TAC `~(log x <= &0)` THEN UNDISCH_TAC `log x <= &1` THEN REAL_ARITH_TAC;
            SIMP_TAC[]]];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `--(a * b) = (--a) * b`] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `h * eta pow 2 <= h` THEN
      UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `log x <= ns_l49r_Td Md + &1` THENL
     [SUBGOAL_THEN `ns_l49r_l0 Md lam h (log x) = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `ns_l49r_Td Md + &1`)) (concl th) &&
          (match snd(strip_forall(concl th)) with
             tm -> is_imp tm && (let r = rand tm in is_eq r && rhs r = `&0`)))) THEN
        UNDISCH_TAC `~(log x <= &1)` THEN UNDISCH_TAC `log x <= ns_l49r_Td Md + &1` THEN
        REAL_ARITH_TAC;
        REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0; REAL_LE_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `exp(ns_l49r_Td Md + &1) <= x` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(log x)` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_EXP_MONO_LE] THEN UNDISCH_TAC `~(log x <= ns_l49r_Td Md + &1)` THEN
        REAL_ARITH_TAC;
        ASM_SIMP_TAC[EXP_LOG; REAL_LE_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_l49r_l0 Md lam h (log x) <= &0` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `log x` o check (fun th ->
        (match snd(strip_forall(concl th)) with
           tm -> is_imp tm && (let r = rand tm in is_conj r && can (find_term ((=) `--lam`)) r)
         ))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(log x <= ns_l49r_Td Md + &1)` THEN REAL_ARITH_TAC;
        SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_momM (ns_l49r_Un Md Pstar lam h) x (&1) <= x` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `exp(ns_l49r_Td Md + &1)`)) (concl th) && is_imp (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `--(a * b) = a * --b`] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ALL_TAC; UNDISCH_TAC `ns_l49r_l0 Md lam h (log x) <= &0` THEN REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= &1 ==> &0 <= &1 - y`) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `ns_momM (ns_l49r_Un Md Pstar lam h) x (&1) * &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 <= h * eta pow 2` THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[REAL_MUL_RID]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_profHc] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&2 * eta pow 2 / (&1 + eta pow 2) = eta * (&2 * eta / (&1 + eta pow 2))`
  SUBST1_TAC THENL [REWRITE_TAC[real_div; REAL_POW_2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4C_SQ_ARITH THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `&0 <= --(ns_bp_Wm h (ns_l49r_Un Md Pstar lam h) x eta * ns_profl (ns_l49r_Fn Md Pstar lam h) x eta)` THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_dd] THEN MATCH_MP_TAC(REAL_ARITH `e <= &1 ==> &0 <= &1 - e`) THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC(REAL_ARITH `x * x <= &1 * &1 ==> x pow 2 <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    REWRITE_TAC[real_div; REAL_ARITH `eta * &2 * eta * i = &2 * (eta * eta) * i`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_SQUARE] THEN
    MATCH_MP_TAC REAL_LE_INV THEN MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC]);;

(* The MF_ODE comparison for Qs on a window interval [a,b]: if               *)
(* kap (1 + l0) <= D g - h there, then Gamma (Qs - kap) increases.           *)
let NS_T46A4C_QCOMP = prove
 (`!Md Pstar lam h e a b eta kap.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < a /\ a <= b /\ log b <= ns_l49r_yps Md lam /\ abs eta <= &1 /\
     (!x. a <= x /\ x <= b
          ==> kap * (&1 + ns_l49r_l0 Md lam h (log x)) <=
              (&1 / &2 - h) * (&2 * eta pow 2 / (&1 + eta pow 2)) - h)
     ==> a pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) a eta * (ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) a eta - kap) <=
         b pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) b eta * (ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) b eta - kap)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46A4C_QCOMP_GEN THEN EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN UNDISCH_TAC `a <= x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log x <= ns_l49r_yps Md lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log b` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_SQ_LOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th ->
    can (find_term ((=) `kap:real`)) (concl th) && is_forall (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&1 / &2 - h) * (&2 * eta pow 2 / (&1 + eta pow 2)) - h` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC]);;

(* ns_t46_a4c p6: schedule bounds, exp(16/5) and Gamma on the window.        *)

(* Elementary bounds on the schedule end points.                              *)
let NS_T46A4C_YPS_BOUNDS = prove
 (`!Md lam. &0 < lam /\ lam < &1
     ==> &0 <= ns_l49r_Tw lam /\ ns_l49r_Td Md + &2 <= ns_l49r_yps Md lam /\
         &12 <= ns_l49r_yps Md lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_l49r_Tw lam` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_Tw] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC LOG_POS THEN MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `lam < &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_l49r_yps; ns_l49r_Td] THEN
  MP_TAC(SPEC `Md:real` REAL_EXP_POS_LE) THEN UNDISCH_TAC `&0 <= ns_l49r_Tw lam` THEN
  REAL_ARITH_TAC);;

(* The schedule l0 on the window, in the form used by the Qs comparisons.    *)
let NS_T46A4C_L0_WIN = prove
 (`!Md lam h y.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\ y <= ns_l49r_yps Md lam
     ==> --lam <= ns_l49r_l0 Md lam h y /\ ns_l49r_l0 Md lam h y <= &3 / &5 /\
         (&1 <= y ==> ns_l49r_l0 Md lam h y <= &0) /\
         (y <= &1 ==> &0 <= ns_l49r_l0 Md lam h y) /\
         (&1 <= y /\ y <= ns_l49r_Td Md + &1 ==> ns_l49r_l0 Md lam h y = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4T_L0BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun t -> ASSUME_TAC(SPEC `y:real` t)) (CONJUNCTS th)) THEN
  ASM_CASES_TAC `y <= &0` THENL
   [SUBGOAL_THEN `ns_l49r_l0 Md lam h y = &3 / &5` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
        `y <= &0 ==> ns_l49r_l0 Md lam h y = &3 / &5`)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `y <= &0` THEN UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `y <= &1` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `&0 <= y /\ y <= &1 ==> &0 <= ns_l49r_l0 Md lam h y /\ ns_l49r_l0 Md lam h y <= &3 / &5`)) THEN
    ANTS_TAC THENL [UNDISCH_TAC `~(y <= &0)` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= y ==> ns_l49r_l0 Md lam h y = &0` ASSUME_TAC THENL
     [DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
        `&1 <= y /\ y <= ns_l49r_Td Md + &1 ==> ns_l49r_l0 Md lam h y = &0`)) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `y <= &1` THEN REWRITE_TAC[ns_l49r_Td] THEN
      MP_TAC(SPEC `Md:real` REAL_EXP_POS_LE) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&0 <= ns_l49r_l0 Md lam h y` THEN UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
        `&1 <= y ==> ns_l49r_l0 Md lam h y = &0`)) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
        `&1 <= y ==> ns_l49r_l0 Md lam h y = &0`)) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `y <= ns_l49r_Td Md + &1` THENL
   [SUBGOAL_THEN `ns_l49r_l0 Md lam h y = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
        `&1 <= y /\ y <= ns_l49r_Td Md + &1 ==> ns_l49r_l0 Md lam h y = &0`)) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(y <= &1)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `~(y <= &1)` THEN UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
    `ns_l49r_Td Md + &1 <= y /\ y <= ns_l49r_yps Md lam
     ==> --lam <= ns_l49r_l0 Md lam h y /\ ns_l49r_l0 Md lam h y <= &0`)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(y <= ns_l49r_Td Md + &1)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `~(y <= &1)` THEN UNDISCH_TAC `~(y <= ns_l49r_Td Md + &1)` THEN REAL_ARITH_TAC);;

(* exp(16/5) <= 25, from the library approximation of e.                     *)
let NS_T46A4C_EXP165 = prove
 (`exp(&16 / &5) <= &25`,
  SUBGOAL_THEN `exp(&1) <= &272 / &100` ASSUME_TAC THENL
   [MP_TAC E_APPROX_32 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `5` THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POS] THEN
  REWRITE_TAC[GSYM REAL_EXP_N] THEN
  SUBGOAL_THEN `&5 * &16 / &5 = &16 * &1` SUBST1_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_N] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&272 / &100) pow 16` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

(* Gamma = x^2 F on the window: positive, with Gamma^2 = x^3 A^2 f^2 / 2.     *)
let NS_T46A4C_GAMMA_WIN = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yps Md lam /\ abs eta <= &1
     ==> &0 < x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta /\
         (x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta) pow 2 =
         x pow 3 * ns_l49r_A Md Pstar lam h (log x) pow 2 * ns_l49r_f eta pow 2 / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `(<):real->real->bool`)) (concl th) && is_forall (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])] THEN
  REWRITE_TAC[REAL_POW_MUL; REAL_POW_DIV] THEN
  SUBGOAL_THEN `sqrt(&2 * x) pow 2 = &2 * x` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN UNDISCH_TAC `&0 < x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD);;

(* Gamma increases along the window (1 + l0 >= 1 - lam > 0).                 *)
let NS_T46A4C_GAMMA_MONO = prove
 (`!Md Pstar lam h e a b eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < a /\ a <= b /\ log b <= ns_l49r_yps Md lam /\ abs eta <= &1
     ==> a pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) a eta <= b pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) b eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  MP_TAC(ISPECL [`\x. x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta`; `\x. x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta`;
                 `\x. x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta * (&1 + ns_profl (ns_l49r_Fn Md Pstar lam h) x eta)`;
                 `\x. x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta * (&1 + ns_profl (ns_l49r_Fn Md Pstar lam h) x eta)`;
                 `&0`; `a:real`; `b:real`] NS_T46A4C_COMP) THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN UNDISCH_TAC `a <= x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log x <= ns_l49r_yps Md lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log b` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\x. x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta) has_real_derivative
                 x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta * (&1 + ns_profl (ns_l49r_Fn Md Pstar lam h) x eta)) (atreal x)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4C_GAMMA_DERIV THEN EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `log x`] NS_T46A4C_L0_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [UNDISCH_TAC `&0 < x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o check (fun th ->
      can (find_term ((=) `(<):real->real->bool`)) (concl th) && is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    UNDISCH_TAC `--lam <= ns_l49r_l0 Md lam h (log x)` THEN
    UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC]);;
(* LA(0) = 0 and LA(y) <= y / 10 on [0,1].                                   *)
let NS_T46A4C_LA0 = prove
 (`!Md lam h. ns_l49r_LA Md lam h (&0) = &0`,
  REWRITE_TAC[ns_l49r_LA; REAL_LE_REFL; REAL_INTEGRAL_REFL]);;

let NS_T46A4C_LA_S2 = prove
 (`!Md lam h y.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     &0 <= y /\ y <= &1
     ==> ns_l49r_LA Md lam h y <= y / &10`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `&0`; `y:real`; `&0`; `&3 / &5`]
               NS_T46A4T_LA_MVT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `t:real`] NS_T46A4C_L0_WIN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4C_YPS_BOUNDS) THEN
      ANTS_TAC THENL [UNDISCH_TAC `lam < &1 / &1000` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
                      ALL_TAC] THEN
      UNDISCH_TAC `t <= y` THEN UNDISCH_TAC `y <= &1` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `t <= y` THEN UNDISCH_TAC `y <= &1` THEN
      REAL_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[NS_T46A4C_LA0] THEN REAL_ARITH_TAC]);;

(* Gamma(x) <= 5 Gamma(1) on [1, e].                                          *)
let NS_T46A4C_GAMMA_S2 = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &1 <= x /\ x <= exp(&1) /\ abs eta <= &1
     ==> x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta <= &5 * (&1 pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) (&1) eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 <= x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log x /\ log x <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`x:real`; `exp(&1)`] LOG_MONO_LE_IMP) THEN ASM_REWRITE_TAC[LOG_EXP]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4C_YPS_BOUNDS) THEN
  ANTS_TAC THENL [UNDISCH_TAC `lam < &1 / &1000` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
                  STRIP_TAC] THEN
  ABBREV_TAC `Gx = x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta` THEN
  ABBREV_TAC `G1 = &1 pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) (&1) eta` THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_GAMMA_WIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `log x <= &1` THEN
    UNDISCH_TAC `&12 <= ns_l49r_yps Md lam` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `&1`; `eta:real`]
               NS_T46A4C_GAMMA_WIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LOG_1; REAL_LT_01] THEN
    UNDISCH_TAC `&12 <= ns_l49r_yps Md lam` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `&0 < G1` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&5 * G1) pow 2 = &25 * G1 pow 2` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[LOG_1] THEN
  SUBGOAL_THEN `ns_l49r_A Md Pstar lam h (&0) = Pstar` SUBST1_TAC THENL
   [REWRITE_TAC[ns_l49r_A; NS_T46A4C_LA0; REAL_EXP_0; REAL_MUL_RID]; ALL_TAC] THEN
  SUBGOAL_THEN `x pow 3 * ns_l49r_A Md Pstar lam h (log x) pow 2 <= &25 * Pstar pow 2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `x pow 3 * ns_l49r_A Md Pstar lam h (log x) pow 2 =
                  Pstar pow 2 * exp(&3 * log x + &2 * ns_l49r_LA Md lam h (log x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ns_l49r_A; REAL_EXP_ADD; REAL_EXP_N; REAL_POW_MUL] THEN
      ASM_SIMP_TAC[EXP_LOG] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `p * E <= p * &25 ==> p * E <= &25 * p`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&16 / &5)` THEN
    REWRITE_TAC[NS_T46A4C_EXP165; REAL_EXP_MONO_LE] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `log x`] NS_T46A4C_LA_S2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `log x <= &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x pow 3 * ns_l49r_A Md Pstar lam h (log x) pow 2`; `&25 * Pstar pow 2`;
                `ns_l49r_f eta pow 2 / &2`] REAL_LE_RMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* e Gamma(x) <= x Gamma(e) on [e, exp yps], from A^2 exp y <= A(1)^2 e.      *)
let NS_T46A4C_GAMMA_S3 = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ exp(&1) <= x /\ log x <= ns_l49r_yps Md lam /\ abs eta <= &1
     ==> exp(&1) * (x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta) <=
         x * (exp(&1) pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) (exp(&1)) eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [MP_TAC(SPEC `&1` REAL_EXP_POS_LT) THEN UNDISCH_TAC `exp(&1) <= x` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= log x` ASSUME_TAC THENL
   [MP_TAC(SPECL [`exp(&1)`; `x:real`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ABBREV_TAC `Gx = x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta` THEN
  ABBREV_TAC `Ge = exp(&1) pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) (exp(&1)) eta` THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_GAMMA_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `exp(&1)`; `eta:real`]
               NS_T46A4C_GAMMA_WIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT] THEN
    UNDISCH_TAC `&1 <= log x` THEN UNDISCH_TAC `log x <= ns_l49r_yps Md lam` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LOG_EXP] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    UNDISCH_TAC `&0 < x` THEN UNDISCH_TAC `&0 < Ge` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4T_ABOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `log x` o last o CONJUNCTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&1 <= log x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EXP_LOG] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ns_l49r_A Md Pstar lam h (log x) pow 2 * x`;
                `ns_l49r_A Md Pstar lam h (&1) pow 2 * exp(&1)`;
                `exp(&1) pow 2 * x pow 2 * ns_l49r_f eta pow 2 / &2`] REAL_LE_RMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* ns_t46_a4c p7: the Qs bounds through the MF_ODE comparison.             *)

(* Stage x <= 1 of Qs: from the closed form.                                  *)
let NS_T46A4C_Q_S1 = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ x <= &1 /\ abs eta <= &1
     ==> &9 / &8 - &5 / &8 * h <= ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &2000` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN REWRITE_TAC[ns_t46a4t_ctx] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_Q_REF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `eta pow 2 <= &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC(REAL_ARITH `x * x <= &1 * &1 ==> x pow 2 <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h * eta pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 / &2 - h + &4 * (&1 - eta pow 2)) * &2 * eta pow 2 / (&1 + eta pow 2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [UNDISCH_TAC `eta pow 2 <= &1` THEN UNDISCH_TAC `h < &1 / &2000` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 <= h * eta pow 2` THEN
  UNDISCH_TAC `&0 <= (&1 / &2 - h + &4 * (&1 - eta pow 2)) * &2 * eta pow 2 / (&1 + eta pow 2)` THEN
  REAL_ARITH_TAC);;

(* Arithmetic of the stage [1, e].                                            *)
let NS_T46A4C_S2_ARITH = prove
 (`!G1 Gx Q1 Qx h.
     &0 < G1 /\ &0 < Gx /\ Gx <= &5 * G1 /\ G1 * (Q1 - --h) <= Gx * (Qx - --h) /\
     &9 / &8 - &5 / &8 * h <= Q1 /\ &0 < h /\ h < &1 / &100
     ==> &1 / &5 <= Qx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Gx * (Q1 + h) <= Gx * (&5 * (Qx + h))` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&5 * G1) * (Q1 + h)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&9 / &8 - &5 / &8 * h <= Q1` THEN UNDISCH_TAC `&0 < h` THEN
      UNDISCH_TAC `h < &1 / &100` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `G1 * (Q1 - --h) <= Gx * (Qx - --h)` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN
  UNDISCH_TAC `&9 / &8 - &5 / &8 * h <= Q1` THEN UNDISCH_TAC `&0 < h` THEN
  UNDISCH_TAC `h < &1 / &100` THEN REAL_ARITH_TAC);;

(* Stage [1, e] of Qs.                                                        *)
let NS_T46A4C_Q_S2 = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &1 <= x /\ x <= exp(&1) /\ abs eta <= &1
     ==> &1 / &5 <= ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 <= x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4C_YPS_BOUNDS) THEN
  ANTS_TAC THENL [UNDISCH_TAC `lam < &1 / &1000` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
                  STRIP_TAC] THEN
  SUBGOAL_THEN `log x <= &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:real`; `exp(&1)`] LOG_MONO_LE_IMP) THEN ASM_REWRITE_TAC[LOG_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN `log x <= ns_l49r_yps Md lam` ASSUME_TAC THENL
   [UNDISCH_TAC `log x <= &1` THEN UNDISCH_TAC `&12 <= ns_l49r_yps Md lam` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4C_S2_ARITH THEN
  MAP_EVERY EXISTS_TAC [`&1 pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) (&1) eta`; `x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta`;
                        `ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) (&1) eta`; `h:real`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `&1`; `eta:real`]
                 NS_T46A4C_GAMMA_WIN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LOG_1; REAL_LT_01] THEN
      UNDISCH_TAC `&12 <= ns_l49r_yps Md lam` THEN REAL_ARITH_TAC;
      SIMP_TAC[]];
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
                 NS_T46A4C_GAMMA_WIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MATCH_MP_TAC NS_T46A4C_GAMMA_S2 THEN EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC NS_T46A4C_QCOMP THEN EXISTS_TAC `e:real` THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= log t /\ log t <= &1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log x` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `&1 <= t` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `log t`] NS_T46A4C_L0_WIN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `log t <= &1` THEN
      UNDISCH_TAC `&12 <= ns_l49r_yps Md lam` THEN REAL_ARITH_TAC;
      STRIP_TAC] THEN
    SUBGOAL_THEN `&0 <= ns_l49r_l0 Md lam h (log t)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (&1 / &2 - h) * (&2 * eta pow 2 / (&1 + eta pow 2))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= h * ns_l49r_l0 Md lam h (log t)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `&0 <= h * ns_l49r_l0 Md lam h (log t)` THEN
    UNDISCH_TAC `&0 <= (&1 / &2 - h) * (&2 * eta pow 2 / (&1 + eta pow 2))` THEN
    REAL_ARITH_TAC;
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `&1`; `eta:real`]
                 NS_T46A4C_Q_S1) THEN
    ASM_REWRITE_TAC[REAL_LT_01; REAL_LE_REFL];
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC]);;
(* kap (1 + l) <= c - h for kap = c - 2h, l in [-lam, 0].                     *)
let NS_T46A4C_K_ARITH = prove
 (`!K l lam h c.
     --lam <= l /\ l <= &0 /\ lam <= &1 / &2 /\ &0 <= h /\ &0 <= c /\ K = c - &2 * h
     ==> K * (&1 + l) <= c - h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0 <= K` THENL
   [SUBGOAL_THEN `&0 <= K * --l` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `l <= &0` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `&0 <= K * --l` THEN UNDISCH_TAC `K = c - &2 * h` THEN
    UNDISCH_TAC `&0 <= h` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `--K * --l <= (&2 * h) * lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `~(&0 <= K)` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `K = c - &2 * h` THEN UNDISCH_TAC `&0 <= c` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `l <= &0` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `--lam <= l` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h * (&1 - &2 * lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `lam <= &1 / &2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `--K * --l <= (&2 * h) * lam` THEN UNDISCH_TAC `&0 <= h * (&1 - &2 * lam)` THEN
  UNDISCH_TAC `K = c - &2 * h` THEN REAL_ARITH_TAC);;

(* Arithmetic of the last stage, in terms of theta = Gamma(e) / Gamma(x).     *)
let NS_T46A4C_S3_ARITH_TH = prove
 (`!th Qe Qx K c eta2 h x E.
     E * inv x <= th /\ th <= &1 /\ th * (Qe - K) <= Qx - K /\ &1 / &5 <= Qe /\
     K = c - &2 * h /\ (&1 / &2 - h) * eta2 <= c /\ &0 <= eta2 /\ eta2 <= &1 /\
     &0 < h /\ h <= &1 / &10 /\ &40 * h * x <= &1 /\ &2 <= E /\ &0 < x
     ==> (eta2 + inv x) / &11 <= Qx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && is_var(lhs(concl th)))) THEN
  SUBGOAL_THEN `&0 < inv x` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * inv x <= E * inv x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < inv x` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= th` ASSUME_TAC THENL
   [UNDISCH_TAC `&2 * inv x <= E * inv x` THEN UNDISCH_TAC `E * inv x <= th` THEN
    UNDISCH_TAC `&0 < inv x` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `th * (&1 / &5) <= th * Qe` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `th * eta2 <= th * &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= th * h` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - th) * (eta2 / &10) <= (&1 - th) * c` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [UNDISCH_TAC `th <= &1` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &2 - h) * eta2` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= (&2 / &5 - h) * eta2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `h <= &1 / &10` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `h <= inv x / &40` ASSUME_TAC THENL
   [SUBGOAL_THEN `h = (h * x) * inv x` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a * i <= (&1 / &40) * i ==> a * i <= i / &40`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [UNDISCH_TAC `&40 * h * x <= &1` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < inv x` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `th * (Qe - (c - &2 * h)) <= Qx - (c - &2 * h)` THEN
  UNDISCH_TAC `th * (&1 / &5) <= th * Qe` THEN UNDISCH_TAC `th * eta2 <= th * &1` THEN
  UNDISCH_TAC `&0 <= th * h` THEN
  UNDISCH_TAC `(&1 - th) * (eta2 / &10) <= (&1 - th) * c` THEN
  UNDISCH_TAC `h <= inv x / &40` THEN UNDISCH_TAC `E * inv x <= th` THEN
  UNDISCH_TAC `&2 * inv x <= E * inv x` THEN UNDISCH_TAC `&0 < inv x` THEN
  UNDISCH_TAC `&0 <= eta2` THEN REAL_ARITH_TAC);;

(* The same in terms of Gamma(e) = Ge and Gamma(x) = Gx.                       *)
let NS_T46A4C_S3_ARITH = prove
 (`!Ge Gx Qe Qx K c eta2 h x E.
     &0 < Ge /\ Ge <= Gx /\ E * Gx <= x * Ge /\ Ge * (Qe - K) <= Gx * (Qx - K) /\
     &1 / &5 <= Qe /\ K = c - &2 * h /\ (&1 / &2 - h) * eta2 <= c /\
     &0 <= eta2 /\ eta2 <= &1 /\ &0 < h /\ h <= &1 / &10 /\ &40 * h * x <= &1 /\
     &2 <= E /\ &0 < x
     ==> (eta2 + inv x) / &11 <= Qx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && is_var(lhs(concl th)))) THEN
  SUBGOAL_THEN `&0 < Gx` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < Ge` THEN UNDISCH_TAC `Ge <= Gx` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4C_S3_ARITH_TH THEN
  MAP_EVERY EXISTS_TAC [`Ge / Gx`; `Qe:real`; `c - &2 * h`; `c:real`; `h:real`; `E:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN `(E * inv x) * Gx = (E * Gx) * inv x /\ Ge = (x * Ge) * inv x` (fun th ->
      ONCE_REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[REAL_LT_INV];
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID];
    SUBGOAL_THEN `Ge / Gx * (Qe - (c - &2 * h)) = (Ge * (Qe - (c - &2 * h))) / Gx`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Gx` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    UNDISCH_TAC `Ge * (Qe - (c - &2 * h)) <= Gx * (Qx - (c - &2 * h))` THEN
    REAL_ARITH_TAC]);;
(* Stage [e, exp yps] of Qs.                                                  *)
let NS_T46A4C_Q_S3 = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ h <= exp(--(ns_l49r_yps Md lam)) / &40 /\
     exp(&1) <= x /\ x <= exp(ns_l49r_yps Md lam) /\ abs eta <= &1
     ==> (eta pow 2 + inv x) / &11 <= ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [MP_TAC(SPEC `&1` REAL_EXP_POS_LT) THEN UNDISCH_TAC `exp(&1) <= x` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= log x /\ log x <= ns_l49r_yps Md lam` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`exp(&1)`; `x:real`] LOG_MONO_LE_IMP) THEN
      ASM_REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT];
      MP_TAC(SPECL [`x:real`; `exp(ns_l49r_yps Md lam)`] LOG_MONO_LE_IMP) THEN
      ASM_REWRITE_TAC[LOG_EXP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `eta pow 2 <= &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC(REAL_ARITH `x * x <= &1 * &1 ==> x pow 2 <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `eta pow 2 <= &2 * eta pow 2 / (&1 + eta pow 2)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `&2 * a / b = (&2 * a) / b`] THEN
    SUBGOAL_THEN `&0 < &1 + eta pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN `&0 <= eta pow 2 * (&1 - eta pow 2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      UNDISCH_TAC `eta pow 2 <= &1` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 / &2 - h) * eta pow 2 <= (&1 / &2 - h) * (&2 * eta pow 2 / (&1 + eta pow 2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 / &2 - h) * (&2 * eta pow 2 / (&1 + eta pow 2))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &2 - h) * eta pow 2` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&40 * h * x <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(--(ns_l49r_yps Md lam)) * exp(ns_l49r_yps Md lam)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_EXP_NEG_MUL2; REAL_LE_REFL]] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `h <= exp(--(ns_l49r_yps Md lam)) / &40` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < x` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4C_S3_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`exp(&1) pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) (exp(&1)) eta`; `x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta`;
    `ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) (exp(&1)) eta`;
    `(&1 / &2 - h) * (&2 * eta pow 2 / (&1 + eta pow 2)) - &2 * h`;
    `(&1 / &2 - h) * (&2 * eta pow 2 / (&1 + eta pow 2))`; `h:real`; `exp(&1)`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `exp(&1)`; `eta:real`]
                 NS_T46A4C_GAMMA_WIN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT] THEN
      UNDISCH_TAC `&1 <= log x` THEN UNDISCH_TAC `log x <= ns_l49r_yps Md lam` THEN REAL_ARITH_TAC;
      SIMP_TAC[]];
    MATCH_MP_TAC NS_T46A4C_GAMMA_MONO THEN EXISTS_TAC `e:real` THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    MATCH_MP_TAC NS_T46A4C_GAMMA_S3 THEN EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC NS_T46A4C_QCOMP THEN EXISTS_TAC `e:real` THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= log t /\ log t <= ns_l49r_yps Md lam` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPECL [`exp(&1)`; `t:real`] LOG_MONO_LE_IMP) THEN
        ASM_REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log x` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `&1` REAL_EXP_POS_LT) THEN UNDISCH_TAC `exp(&1) <= t` THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `log t`] NS_T46A4C_L0_WIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC NS_T46A4C_K_ARITH THEN EXISTS_TAC `lam:real` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC];
    MATCH_MP_TAC NS_T46A4C_Q_S2 THEN EXISTS_TAC `e:real` THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    MP_TAC(CONJUNCT1 NS_T46A4T_NUMS) THEN MP_TAC(SPEC `&1` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
    REFL_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[REAL_LE_POW_2];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[NS_T46A4T_NUMS];
    FIRST_ASSUM ACCEPT_TAC]);;

(* The Qs bounds on the window.                                             *)
let NS_T46A4C_QBOUNDS = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ h <= exp(--(ns_l49r_yps Md lam)) / &40 /\
     &0 < x /\ x <= exp(ns_l49r_yps Md lam) /\ abs eta <= &1
     ==> (x <= &1
          ==> &1 <= ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta) /\
         (&1 <= x /\ x <= exp(&1)
          ==> &1 / &5 <=
              ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta) /\
         (exp(&1) <= x
          ==> (eta pow 2 + inv x) / &11 <=
              ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
                 NS_T46A4C_Q_S1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `h < &1 / &2000` MP_TAC THENL
     [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN REWRITE_TAC[ns_t46a4t_ctx] THEN
      REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    MATCH_MP_TAC NS_T46A4C_Q_S2 THEN EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46A4C_Q_S3 THEN EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[]]);;

(* ns_t46_a4c p11: the window integrals K2, IA and the moment Cp.            *)

(* The two window integrals in the moment S: K2 = int k(log t)^2, IA = int A(log t)^2. *)
let ns_t46a4c_K2 = new_definition
 `ns_t46a4c_K2 Md x = real_integral (real_interval[&0,x]) (\t. ns_l49r_k Md (log t) pow 2)`;;

let ns_t46a4c_IA = new_definition
 `ns_t46a4c_IA Md Pstar lam h x =
    real_integral (real_interval[&0,x]) (\t. ns_l49r_A Md Pstar lam h (log t) pow 2)`;;

(* ns_t46_a4c p12: S on the window and the bounds of K2 and IA.             *)

(* S on the window: S(x, s) = s^2 K2 - f(s)^2 IA / 2, with K2, IA integrable.   *)
let NS_T46A4C_S_WIN = prove
 (`!Md Pstar lam h e x.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yps Md lam
     ==> (\t. ns_l49r_k Md (log t) pow 2) real_integrable_on real_interval[&0,x] /\
         (\t. ns_l49r_A Md Pstar lam h (log t) pow 2) real_integrable_on real_interval[&0,x] /\
         (!s. ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x s =
              s pow 2 * ns_t46a4c_K2 Md x - ns_l49r_f s pow 2 * ns_t46a4c_IA Md Pstar lam h x / &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
                &4 <= ns_l49r_T7 lam h`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4C_YPS_BOUNDS) THEN
  ANTS_TAC THENL [UNDISCH_TAC `lam < &1 / &1000` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
                  STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!t s. &0 < t /\ t <= x
                ==> ns_pv (ns_l49r_Un Md Pstar lam h) t s pow 2 - ns_profE (ns_l49r_Fn Md Pstar lam h) t s pow 2 / &2 =
                    s pow 2 * ns_l49r_k Md (log t) pow 2 -
                    ns_l49r_f s pow 2 * ns_l49r_A Md Pstar lam h (log t) pow 2 / &2`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `log t <= ns_l49r_yps Md lam /\ log t <= ns_l49r_yend Md lam` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `log t <= log x` MP_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC [`log x <= ns_l49r_yps Md lam`; `&13000 < &13 / lam`;
        `ns_l49r_yps Md lam + &13 / lam = ns_l49r_yend Md lam`] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `t:real`; `s:real`]
                 NS_T46A4T_MAPS_WIN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. abs s < &1 + e
                ==> (\t. s pow 2 * ns_l49r_k Md (log t) pow 2 -
                         ns_l49r_f s pow 2 * ns_l49r_A Md Pstar lam h (log t) pow 2 / &2)
                    real_integrable_on real_interval[&0,x]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] REAL_INTEGRABLE_SPIKE) THEN
    MAP_EVERY EXISTS_TAC [`\t. ns_pv (ns_l49r_Un Md Pstar lam h) t s pow 2 - ns_profE (ns_l49r_Fn Md Pstar lam h) t s pow 2 / &2`; `{&0}`] THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `ns_profE`)) (concl th) && is_forall (concl th))) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 <= t` THEN UNDISCH_TAC `~(t = &0)` THEN
      REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `s:real`] o check (fun th ->
        can (find_term ((=) `ns_l49r_integ`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [UNDISCH_TAC `&0 < x` THEN REAL_ARITH_TAC; SIMP_TAC[ns_l49r_integ]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\t. ns_l49r_A Md Pstar lam h (log t) pow 2) real_integrable_on real_interval[&0,x]`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
    REWRITE_TAC[REAL_ABS_NUM; NS_T46A4C_F0] THEN
    ANTS_TAC THENL [UNDISCH_TAC `&0 < e` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `--(&2)` o MATCH_MP REAL_INTEGRABLE_LMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\t. ns_l49r_k Md (log t) pow 2) real_integrable_on real_interval[&0,x]`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&1` o check (fun th ->
      can (find_term ((=) `ns_l49r_k`)) (concl th) && is_forall (concl th))) THEN
    REWRITE_TAC[REAL_ABS_NUM] THEN
    ANTS_TAC THENL [UNDISCH_TAC `&0 < e` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`\t. &1 pow 2 * ns_l49r_k Md (log t) pow 2 -
                        ns_l49r_f (&1) pow 2 * ns_l49r_A Md Pstar lam h (log t) pow 2 / &2`;
                   `\t. ns_l49r_f (&1) pow 2 / &2 * ns_l49r_A Md Pstar lam h (log t) pow 2`;
                   `real_interval[&0,x]`] REAL_INTEGRABLE_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:real` THEN
  REWRITE_TAC[ns_momS; ns_t46a4c_K2; ns_t46a4c_IA] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[&0,x])
                (\t. s pow 2 * ns_l49r_k Md (log t) pow 2 -
                     ns_l49r_f s pow 2 / &2 * ns_l49r_A Md Pstar lam h (log t) pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:real`; `s:real`] o check (fun th ->
      can (find_term ((=) `ns_profE`)) (concl th) && is_forall (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 <= t` THEN UNDISCH_TAC `~(t = &0)` THEN
      REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_SUB; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_LMUL] THEN
  REAL_ARITH_TAC);;

(* The eta-partial of S on the window.                                         *)
let NS_T46A4C_DS_WIN = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yps Md lam /\ abs eta <= &1
     ==> ns_bp_deta (ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)) x eta =
         &2 * eta * ns_t46a4c_K2 Md x +
         &2 * eta * ns_l49r_f eta pow 3 * ns_t46a4c_IA Md Pstar lam h x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  UNDISCH_TAC `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)` THEN
  REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[x;eta]:real^2 IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `abs eta <= &1` THEN UNDISCH_TAC `&0 < e` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`]
               NS_T46A4C_S_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[NS_T46A4C_DETA_PETA] THEN
  MATCH_MP_TAC NS_T46A4T_PETA_FROM THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
  EXISTS_TAC `\s. s pow 2 * ns_t46a4c_K2 Md x -
                  ns_l49r_f s pow 2 * ns_t46a4c_IA Md Pstar lam h x / &2` THEN
  ASM_REWRITE_TAC[NS_T46A4C_MMAP_PV] THEN
  NS_T46A4T_DIFF_TAC NS_T46A4C_F_CHAIN THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC);;

(* Bounds on K2 = int_0^x k(log t)^2 dt.                                       *)
let NS_T46A4C_K2_BOUNDS = prove
 (`!Md Pstar lam h e x.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yps Md lam
     ==> &0 <= ns_t46a4c_K2 Md x /\ ns_t46a4c_K2 Md x <= &16 * x /\
         (x <= exp(&1) ==> ns_t46a4c_K2 Md x = &16 * x) /\
         (exp(exp Md) <= x ==> ns_t46a4c_K2 Md x <= &16 * exp(exp Md))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Md` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`]
               NS_T46A4C_S_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. ns_l49r_k Md (log t) pow 2 / &4`; `x:real`] NS_T46A4C_INT04) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_INTEGRABLE_RMUL THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `log t` o check (fun th ->
        can (find_term ((=) `&4`)) (concl th) && is_forall (concl th) &&
        is_conj (snd(dest_forall(concl th))))) THEN
      ABBREV_TAC `k = ns_l49r_k Md (log t)` THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `k * k <= &4 * &4 ==> k pow 2 / &4 <= &4`) THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_t46a4c_K2 Md x =
                &4 * real_integral (real_interval[&0,x]) (\t. ns_l49r_k Md (log t) pow 2 / &4)`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; ns_t46a4c_K2] THEN ASM_SIMP_TAC[REAL_INTEGRAL_RMUL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `&0 <= real_integral (real_interval[&0,x]) (\t. ns_l49r_k Md (log t) pow 2 / &4)` THEN
    REAL_ARITH_TAC;
    UNDISCH_TAC `real_integral (real_interval[&0,x]) (\t. ns_l49r_k Md (log t) pow 2 / &4) <= &4 * x` THEN
    REAL_ARITH_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `real_integral (real_interval[&0,x]) (\t. ns_l49r_k Md (log t) pow 2 / &4) = &4 * x`
    SUBST1_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ns_l49r_k Md (log t) = &4` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th = `!y. y <= &1 ==> ns_l49r_k Md y = &4`)) THEN
      MP_TAC(SPECL [`t:real`; `exp(&1)`] LOG_MONO_LE_IMP) THEN REWRITE_TAC[LOG_EXP] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `t <= x` THEN UNDISCH_TAC `x <= exp(&1)` THEN REAL_ARITH_TAC;
      CONV_TAC REAL_RAT_REDUCE_CONV];
    DISCH_TAC THEN
    SUBGOAL_THEN `real_integral (real_interval[&0,x]) (\t. ns_l49r_k Md (log t) pow 2 / &4) <=
                  &4 * exp(exp Md)` MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ns_l49r_k Md (log t) = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th = `!y. exp Md <= y ==> ns_l49r_k Md y = &0`)) THEN
      MP_TAC(SPECL [`exp(exp Md)`; `t:real`] LOG_MONO_LE_IMP) THEN
      REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      CONV_TAC REAL_RAT_REDUCE_CONV]]);;

(* Bounds on IA = int_0^x A(log t)^2 dt.                                         *)
let NS_T46A4C_IA_BOUNDS = prove
 (`!Md Pstar lam h e x.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yps Md lam
     ==> &0 <= ns_t46a4c_IA Md Pstar lam h x /\
         (x <= &1 ==> ns_t46a4c_IA Md Pstar lam h x <= Pstar pow 2 * x) /\
         (&1 <= x ==> ns_t46a4c_IA Md Pstar lam h x <=
                      Pstar pow 2 + exp(&1) * ns_l49r_A Md Pstar lam h (&1) pow 2 * log x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`]
               NS_T46A4C_S_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4T_ABOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!y. &0 < ns_l49r_A Md Pstar lam h y` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_l49r_A] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. &0 < z /\ z <= x /\ z <= &1
                    ==> real_integral (real_interval[&0,z])
                          (\t. ns_l49r_A Md Pstar lam h (log t) pow 2) <= Pstar pow 2 * z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&0,z]) (\t. Pstar pow 2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4C_INT_LE0 THEN REWRITE_TAC[REAL_INTEGRABLE_CONST] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
        MAP_EVERY EXISTS_TAC [`&0`; `x:real`] THEN ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
        UNDISCH_TAC `&0 < z` THEN UNDISCH_TAC `z <= x` THEN REAL_ARITH_TAC;
        X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          concl th = `!y. y <= &0 ==> ns_l49r_A Md Pstar lam h y <= Pstar`)) THEN
        SUBGOAL_THEN `log t <= log(&1)` MP_TAC THENL
         [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `t <= z` THEN UNDISCH_TAC `z <= &1` THEN REAL_ARITH_TAC;
          REWRITE_TAC[LOG_1]]];
      ASM_SIMP_TAC[REAL_INTEGRAL_CONST; REAL_LT_IMP_LE] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_t46a4c_IA] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`\t. ns_l49r_A Md Pstar lam h (log t) pow 2`; `&0`; `x:real`; `&1`]
                REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_POS]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= p * &1 /\ b <= c ==> a + b <= p + c`) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LT_01; REAL_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `((\t. exp(&1) * ns_l49r_A Md Pstar lam h (&1) pow 2 * inv t) has_real_integral
                 exp(&1) * ns_l49r_A Md Pstar lam h (&1) pow 2 * log x) (real_interval[&1,x])`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`log`; `inv:real->real`; `&1`; `x:real`]
                  REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[LOG_1; REAL_SUB_RZERO] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LOG THEN UNDISCH_TAC `&1 <= x'` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `exp(&1) * ns_l49r_A Md Pstar lam h (&1) pow 2` o
               MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
    REWRITE_TAC[REAL_MUL_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[&1,x])
                (\t. exp(&1) * ns_l49r_A Md Pstar lam h (&1) pow 2 * inv t)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
    MAP_EVERY EXISTS_TAC [`&0`; `x:real`] THEN ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
    UNDISCH_TAC `&1 <= x` THEN REAL_ARITH_TAC;
    REWRITE_TAC[real_integrable_on] THEN
    EXISTS_TAC `exp(&1) * ns_l49r_A Md Pstar lam h (&1) pow 2 * log x` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 <= t` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `log t` o check (fun th ->
    can (find_term ((=) `ns_l49r_A Md Pstar lam h (&1) pow 2 * exp (&1)`)) (concl th) &&
    is_forall (concl th) &&
    (let a = fst(dest_imp(snd(dest_forall(concl th)))) in
     can (find_term ((=) `&0`)) a))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log x` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EXP_LOG] THEN DISCH_TAC THEN
  SUBGOAL_THEN `exp(&1) * ns_l49r_A Md Pstar lam h (&1) pow 2 * inv t =
                (ns_l49r_A Md Pstar lam h (&1) pow 2 * exp(&1)) / t` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  UNDISCH_TAC `ns_l49r_A Md Pstar lam h (log t) pow 2 * t <=
               ns_l49r_A Md Pstar lam h (&1) pow 2 * exp (&1)` THEN
  REAL_ARITH_TAC);;

(* ns_t46_a4c p13: Pi0, the pressure and Ns on the window.                  *)

(* W (moment form) on the window.                                                *)
let NS_T46A4C_WM_WIN = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yps Md lam /\ abs eta <= &1
     ==> ns_bp_Wm h (ns_l49r_Un Md Pstar lam h) x eta = &1 - (ns_momM (ns_l49r_Un Md Pstar lam h) x (&1) * (&1 - &2 * h * eta pow 2)) / x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_bp_Wm; ns_dd] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_KM_LIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_KM_DETA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* Ns (moment form) on the window, explicitly: Nm = eta times (geometric + IA + *)
(* pressure parts).                                                              *)
let NS_T46A4C_NM_WIN = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yps Md lam /\ abs eta <= &1
     ==> ns_bp_Nm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta =
         eta *
         (--((&1 - (ns_momM (ns_l49r_Un Md Pstar lam h) x (&1) * (&1 - &2 * h * eta pow 2)) / x) *
             ns_l49r_k Md (log x)) +
          (&4 * h * eta pow 2 * ns_t46a4c_K2 Md x -
           &2 * h * ns_l49r_f eta pow 2 * ns_t46a4c_IA Md Pstar lam h x -
           &2 * (&1 - eta pow 2) * ns_t46a4c_K2 Md x -
           &2 * (&1 - eta pow 2) * ns_l49r_f eta pow 3 * ns_t46a4c_IA Md Pstar lam h x) / x -
          (&1 + &2 * h) *
          ((&5 * Pstar pow 2 + ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) -
            &2 * ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0)) * ns_l49r_f eta pow 2 +
           ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
           ns_l49r_f eta +
           ns_l49r_Th Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4)) -
          (&1 - eta pow 2) * ns_l49r_f eta pow 2 *
          (&2 * ns_l49r_f eta *
           (&5 * Pstar pow 2 + ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) -
            &2 * ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0)) +
           ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4C_YPS_BOUNDS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN REWRITE_TAC[ns_t46a4t_ctx] THEN
    REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `log x <= ns_l49r_yend Md lam` ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
    STRIP_TAC THEN MAP_EVERY UNDISCH_TAC [`log x <= ns_l49r_yps Md lam`; `&13000 < &13 / lam`;
      `ns_l49r_yps Md lam + &13 / lam = ns_l49r_yend Md lam`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_bp_Nm; ns_dd] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_WM_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_KM_LIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_KM_DETA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`]
               NS_T46A4C_S_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_DS_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_P_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ns_t46_a4c p14: arithmetic of the Ns bounds and NS_T46A4C_NBOUNDS.       *)

(* Arithmetic of the Ns bounds: the geometric part.                             *)
let NS_T46A4C_GB_ARITH = prove
 (`!x K L k K2 h E2 d m.
     &0 <= K /\ K <= &4 * x /\ &0 <= L /\ L <= &1 /\ &0 <= k /\ k <= &4 /\
     &0 <= K2 /\ K2 <= &16 * x /\ &0 <= h /\ h <= &1 / &1000 /\
     &0 <= E2 /\ E2 <= &1 /\ &0 <= d /\ d <= &1 /\ &0 <= x /\ &0 <= m /\
     (x <= m \/ (k = &0 /\ K2 <= &16 * m))
     ==> abs(--((x - K * L) * k) + (&4 * h * E2 * K2 - &2 * d * K2)) <= &36 * min x m`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `&0 <= h * E2 * K2 /\ (h * E2) * K2 <= &1 / &1000 * K2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `h * E2 <= h * &1 /\ h <= c ==> h * E2 <= c`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= d * K2 /\ d * K2 <= K2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REAL_ARITH `d * K2 <= &1 * K2 ==> d * K2 <= K2`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [SUBGOAL_THEN `min x m = x` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[REAL_ARITH `min x m = x <=> x <= m`]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= K * L /\ K * L <= &4 * x` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K * &1` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[REAL_MUL_RID]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x - K * L) * k <= x * &4 /\ --(&3 * x) * &4 <= (x - K * L) * k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `x * k` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `&0 <= K * L` THEN REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `--(&3 * x) * k` THEN CONJ_TAC THENL
         [REWRITE_TAC[REAL_ARITH `--a * b <= --a * c <=> a * c <= a * b`] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `&0 <= x` THEN REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `K * L <= &4 * x` THEN REAL_ARITH_TAC]];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x - K * L) * k <= x * &4`; `--(&3 * x) * &4 <= (x - K * L) * k`;
      `&0 <= h * E2 * K2`; `(h * E2) * K2 <= &1 / &1000 * K2`; `&0 <= d * K2`;
      `d * K2 <= K2`; `K2 <= &16 * x`; `&0 <= x`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `K2 <= &16 * min x m` ASSUME_TAC THENL
   [REWRITE_TAC[real_min] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0; REAL_ADD_LID] THEN
  MAP_EVERY UNDISCH_TAC
   [`&0 <= h * E2 * K2`; `(h * E2) * K2 <= &1 / &1000 * K2`; `&0 <= d * K2`;
    `d * K2 <= K2`; `K2 <= &16 * min x m`; `&0 <= K2`] THEN
  REAL_ARITH_TAC);;

(* The IA part.                                                                  *)
let NS_T46A4C_IB_ARITH = prove
 (`!h f d IA.
     &0 <= h /\ h <= &1 / &1000 /\ &0 < f /\ f <= &1 /\ &0 <= d /\ d <= &1 /\ &0 <= IA
     ==> abs(&2 * h * f pow 2 * IA + &2 * d * f pow 3 * IA) <= &3 * IA`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= f pow 2 /\ f pow 2 <= &1 /\ &0 <= f pow 3 /\ f pow 3 <= &1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < f` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN UNDISCH_TAC `&0 < f` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < f` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h * f pow 2 /\ h * f pow 2 <= &1 / &1000 * &1 /\
                &0 <= d * f pow 3 /\ d * f pow 3 <= &1 * &1` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (h * f pow 2) * IA /\ (h * f pow 2) * IA <= (&1 / &1000 * &1) * IA /\
                &0 <= (d * f pow 3) * IA /\ (d * f pow 3) * IA <= (&1 * &1) * IA`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`&0 <= (h * f pow 2) * IA`; `(h * f pow 2) * IA <= (&1 / &1000 * &1) * IA`;
    `&0 <= (d * f pow 3) * IA`; `(d * f pow 3) * IA <= (&1 * &1) * IA`; `&0 <= IA`] THEN
  REAL_ARITH_TAC);;

(* The pressure part.                                                            *)
let NS_T46A4C_PB_ARITH = prove
 (`!h f d r T1 T0.
     &0 <= h /\ h <= &1 / &1000 /\ &0 < f /\ f <= &1 /\ &0 <= d /\ d <= &1 /\
     &0 <= r /\ &0 <= T1 /\ &0 <= T0
     ==> &0 <= (&1 + &2 * h) * (r * f pow 2 + T1 * f + T0) + d * f pow 2 * (&2 * f * r + T1) /\
         (&1 + &2 * h) * (r * f pow 2 + T1 * f + T0) + d * f pow 2 * (&2 * f * r + T1) <=
         &4 * r + &3 * T1 + &2 * T0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= f pow 2 /\ f pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < f` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= r * f pow 2 /\ r * f pow 2 <= r * &1 /\ &0 <= T1 * f /\ T1 * f <= T1 * &1 /\
                &0 <= f * r /\ f * r <= &1 * r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < f` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < f` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= r * f pow 2 + T1 * f + T0 /\ r * f pow 2 + T1 * f + T0 <= r + T1 + T0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 <= r * f pow 2`; `r * f pow 2 <= r * &1`; `&0 <= T1 * f`;
      `T1 * f <= T1 * &1`; `&0 <= T0`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 * f * r + T1 /\ &2 * f * r + T1 <= &2 * r + T1` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 <= f * r`; `f * r <= &1 * r`; `&0 <= T1`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= d * f pow 2 /\ d * f pow 2 <= &1 * &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (&1 + &2 * h) * (r * f pow 2 + T1 * f + T0) /\
    (&1 + &2 * h) * (r * f pow 2 + T1 * f + T0) <= &2 * (r + T1 + T0) /\
    &0 <= (d * f pow 2) * (&2 * f * r + T1) /\
    (d * f pow 2) * (&2 * f * r + T1) <= (&1 * &1) * (&2 * r + T1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 <= h` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 <= h` THEN UNDISCH_TAC `h <= &1 / &1000` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `d * f pow 2 * (a:real) = (d * f pow 2) * a`] THEN
  MAP_EVERY UNDISCH_TAC
   [`&0 <= (&1 + &2 * h) * (r * f pow 2 + T1 * f + T0)`;
    `(&1 + &2 * h) * (r * f pow 2 + T1 * f + T0) <= &2 * (r + T1 + T0)`;
    `&0 <= (d * f pow 2) * (&2 * f * r + T1)`;
    `(d * f pow 2) * (&2 * f * r + T1) <= (&1 * &1) * (&2 * r + T1)`] THEN
  REAL_ARITH_TAC);;

(* Pulling eta out of the Ns bounds.                                             *)
let NS_T46A4C_NB_ETA = prove
 (`!x eta Phi B. abs(x * Phi) <= B ==> abs(x * (eta * Phi)) <= abs eta * B`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `x * eta * Phi = eta * (x * Phi)`] THEN
  ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

(* The Ns bound for x >= 1, as arithmetic on the window quantities.             *)
let NS_T46A4C_NB2_CORE = prove
 (`!x eta K k K2 IA h f r T1 T0 Pb m X1 cs Ay2 e1 a1sq lg.
     &1 <= x /\ &0 <= K /\ K <= &4 * x /\ &0 <= k /\ k <= &4 /\
     &0 <= K2 /\ K2 <= &16 * x /\ (x <= m \/ (k = &0 /\ K2 <= &16 * m)) /\
     &0 <= m /\ m <= X1 /\ &0 <= h /\ h <= &1 / &1000 /\ abs eta <= &1 /\
     &0 < f /\ f <= &1 /\ &0 <= IA /\ IA <= Pb + e1 * a1sq * lg /\
     &0 <= r /\ r <= &8 * Ay2 /\ &0 <= T1 /\ T1 <= &2 * Ay2 /\ &0 <= T0 /\ T0 <= &2 * Ay2 /\
     &0 <= Ay2 /\ Ay2 * x <= a1sq * e1 /\ e1 * a1sq <= &4 * Pb /\
     &0 <= e1 /\ &0 <= a1sq /\ &0 <= lg /\ &0 <= cs /\ &0 <= Pb
     ==> abs(x *
             (--((&1 - (K * (&1 - &2 * h * eta pow 2)) / x) * k) +
              (&4 * h * eta pow 2 * K2 - &2 * h * f pow 2 * IA -
               &2 * (&1 - eta pow 2) * K2 - &2 * (&1 - eta pow 2) * f pow 3 * IA) / x -
              (&1 + &2 * h) * (r * f pow 2 + T1 * f + T0) -
              (&1 - eta pow 2) * f pow 2 * (&2 * f * r + T1))) <=
         &50 + &310 * Pb + (&12 * cs + &37) * min x X1 + &310 * e1 * a1sq * lg`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 <= x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= eta pow 2 /\ eta pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC(REAL_ARITH `x * x <= &1 * &1 ==> x pow 2 <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x * (--((&1 - (K * (&1 - &2 * h * eta pow 2)) / x) * k) +
         (&4 * h * eta pow 2 * K2 - &2 * h * f pow 2 * IA -
          &2 * (&1 - eta pow 2) * K2 - &2 * (&1 - eta pow 2) * f pow 3 * IA) / x -
         (&1 + &2 * h) * (r * f pow 2 + T1 * f + T0) -
         (&1 - eta pow 2) * f pow 2 * (&2 * f * r + T1)) =
    (--((x - K * (&1 - &2 * h * eta pow 2)) * k) +
     (&4 * h * eta pow 2 * K2 - &2 * (&1 - eta pow 2) * K2)) -
    (&2 * h * f pow 2 * IA + &2 * (&1 - eta pow 2) * f pow 3 * IA) -
    x * ((&1 + &2 * h) * (r * f pow 2 + T1 * f + T0) +
         (&1 - eta pow 2) * f pow 2 * (&2 * f * r + T1))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `K:real`; `&1 - &2 * h * eta pow 2`; `k:real`; `K2:real`; `h:real`;
                `eta pow 2`; `&1 - eta pow 2`; `m:real`] NS_T46A4C_GB_ARITH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `h * eta pow 2 <= h * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= h * eta pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`h <= &1 / &1000`; `eta pow 2 <= &1`; `&0 <= eta pow 2`;
                           `&1 <= x`] THEN
    REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `f:real`; `&1 - eta pow 2`; `IA:real`] NS_T46A4C_IB_ARITH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `eta pow 2 <= &1` THEN UNDISCH_TAC `&0 <= eta pow 2` THEN
    REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `f:real`; `&1 - eta pow 2`; `r:real`; `T1:real`; `T0:real`]
               NS_T46A4C_PB_ARITH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `eta pow 2 <= &1` THEN UNDISCH_TAC `&0 <= eta pow 2` THEN
    REAL_ARITH_TAC;
    STRIP_TAC] THEN
  ABBREV_TAC `G = --((x - K * (&1 - &2 * h * eta pow 2)) * k) +
                  (&4 * h * eta pow 2 * K2 - &2 * (&1 - eta pow 2) * K2)` THEN
  ABBREV_TAC `II = &2 * h * f pow 2 * IA + &2 * (&1 - eta pow 2) * f pow 3 * IA` THEN
  ABBREV_TAC `PP = (&1 + &2 * h) * (r * f pow 2 + T1 * f + T0) +
                   (&1 - eta pow 2) * f pow 2 * (&2 * f * r + T1)` THEN
  SUBGOAL_THEN `x * PP <= &168 * Pb` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `x * (&42 * Ay2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 < x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC [`PP <= &4 * r + &3 * T1 + &2 * T0`; `r <= &8 * Ay2`;
        `T1 <= &2 * Ay2`; `T0 <= &2 * Ay2`] THEN REAL_ARITH_TAC;
      MAP_EVERY UNDISCH_TAC [`Ay2 * x <= a1sq * e1`; `e1 * a1sq <= &4 * Pb`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= x * PP` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < x` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `min x m <= min x X1 /\ &0 <= cs * min x X1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[real_min] THEN REPEAT COND_CASES_TAC THEN
      MAP_EVERY UNDISCH_TAC [`m <= X1`] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[real_min] THEN COND_CASES_TAC THEN
      MAP_EVERY UNDISCH_TAC [`&0 < x`; `&0 <= m`; `m <= X1`] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= e1 * a1sq * lg` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`abs G <= &36 * min x m`; `abs II <= &3 * IA`; `x * PP <= &168 * Pb`; `&0 <= x * PP`;
    `min x m <= min x X1`; `&0 <= cs * min x X1`; `&0 <= e1 * a1sq * lg`;
    `IA <= Pb + e1 * a1sq * lg`; `&0 <= Pb`] THEN
  REAL_ARITH_TAC);;

(* The Ns bound for x <= 1, as arithmetic on the reference values.               *)
let NS_T46A4C_NB1_CORE = prove
 (`!x eta K k K2 IA h f r T1 T0 Pb.
     &0 < x /\ K = &4 * x /\ k = &4 /\ K2 = &16 * x /\
     &0 <= h /\ h <= &1 / &1000 /\ abs eta <= &1 /\ &0 < f /\ f <= &1 /\
     &0 <= IA /\ IA <= Pb * x /\ &0 <= r /\ r <= &13 * Pb /\
     &0 <= T1 /\ T1 <= &2 * Pb /\ &0 <= T0 /\ T0 <= &2 * Pb /\ &0 <= Pb
     ==> abs(--((&1 - (K * (&1 - &2 * h * eta pow 2)) / x) * k) +
             (&4 * h * eta pow 2 * K2 - &2 * h * f pow 2 * IA -
              &2 * (&1 - eta pow 2) * K2 - &2 * (&1 - eta pow 2) * f pow 3 * IA) / x -
             (&1 + &2 * h) * (r * f pow 2 + T1 * f + T0) -
             (&1 - eta pow 2) * f pow 2 * (&2 * f * r + T1)) <= &50 + &310 * Pb`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `&0 <= eta pow 2 /\ eta pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC(REAL_ARITH `x * x <= &1 * &1 ==> x pow 2 <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = t)))
   [`K = &4 * x`; `k = &4`; `K2 = &16 * x`] THEN
  SUBGOAL_THEN
   `--((&1 - ((&4 * x) * (&1 - &2 * h * eta pow 2)) / x) * &4) +
    (&4 * h * eta pow 2 * &16 * x - &2 * h * f pow 2 * IA -
     &2 * (&1 - eta pow 2) * &16 * x - &2 * (&1 - eta pow 2) * f pow 3 * IA) / x -
    (&1 + &2 * h) * (r * f pow 2 + T1 * f + T0) -
    (&1 - eta pow 2) * f pow 2 * (&2 * f * r + T1) =
    (--(&20) + &32 * h * eta pow 2 + &32 * eta pow 2) -
    (&2 * h * f pow 2 * IA + &2 * (&1 - eta pow 2) * f pow 3 * IA) / x -
    ((&1 + &2 * h) * (r * f pow 2 + T1 * f + T0) +
     (&1 - eta pow 2) * f pow 2 * (&2 * f * r + T1))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `f:real`; `&1 - eta pow 2`; `IA:real`] NS_T46A4C_IB_ARITH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `eta pow 2 <= &1` THEN UNDISCH_TAC `&0 <= eta pow 2` THEN
    REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `f:real`; `&1 - eta pow 2`; `r:real`; `T1:real`; `T0:real`]
               NS_T46A4C_PB_ARITH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `eta pow 2 <= &1` THEN UNDISCH_TAC `&0 <= eta pow 2` THEN
    REAL_ARITH_TAC;
    STRIP_TAC] THEN
  ABBREV_TAC `II = &2 * h * f pow 2 * IA + &2 * (&1 - eta pow 2) * f pow 3 * IA` THEN
  ABBREV_TAC `PP = (&1 + &2 * h) * (r * f pow 2 + T1 * f + T0) +
                   (&1 - eta pow 2) * f pow 2 * (&2 * f * r + T1)` THEN
  SUBGOAL_THEN `abs(II / x) <= &3 * Pb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
    MAP_EVERY UNDISCH_TAC [`abs II <= &3 * IA`; `IA <= Pb * x`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h * eta pow 2 /\ h * eta pow 2 <= &1 / &1000` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REAL_ARITH `h * e <= h * &1 /\ h <= c ==> h * e <= c`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`abs(II / x) <= &3 * Pb`; `&0 <= PP`; `PP <= &4 * r + &3 * T1 + &2 * T0`;
    `r <= &13 * Pb`; `T1 <= &2 * Pb`; `T0 <= &2 * Pb`; `&0 <= h * eta pow 2`;
    `h * eta pow 2 <= &1 / &1000`; `&0 <= eta pow 2`; `eta pow 2 <= &1`; `&0 <= Pb`] THEN
  REAL_ARITH_TAC);;

(* Bounds of Ns (moment form) on the window, from its explicit form.        *)
let NS_T46A4C_NBOUNDS = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\
     exp(--(&5)) <= x /\ x <= exp(ns_l49r_yps Md lam) /\ abs eta <= &1
     ==> (x <= &1
          ==> abs(ns_bp_Nm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)
                    (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta) <=
              abs eta * (&50 + &310 * Pstar pow 2)) /\
         (&1 <= x
          ==> abs(x * ns_bp_Nm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)
                        (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h))
                        x eta) <=
              abs eta * (&50 + &310 * Pstar pow 2 +
                         (&12 * ns_t46a4t_csig + &37) * min x (exp(ns_l49r_Td Md + &1)) +
                         &310 * exp(&1) * ns_l49r_A Md Pstar lam h (&1) pow 2 * log x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [MP_TAC(SPEC `--(&5)` REAL_EXP_POS_LT) THEN UNDISCH_TAC `exp(--(&5)) <= x` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log x <= ns_l49r_yps Md lam` ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:real`; `exp(ns_l49r_yps Md lam)`] LOG_MONO_LE_IMP) THEN ASM_REWRITE_TAC[LOG_EXP];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4C_YPS_BOUNDS) THEN
  ANTS_TAC THENL [UNDISCH_TAC `lam < &1 / &1000` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
                  STRIP_TAC] THEN
  SUBGOAL_THEN `ns_l49r_yps Md lam <= ns_l49r_yend Md lam` ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`&13000 < &13 / lam`;
      `ns_l49r_yps Md lam + &13 / lam = ns_l49r_yend Md lam`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_NM_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`]
               NS_T46A4C_KM_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`]
               NS_T46A4C_K2_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`]
               NS_T46A4C_IA_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_l49r_f eta /\ ns_l49r_f eta <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46A4A_F]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h /\ h <= &1 / &1000` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < h` THEN UNDISCH_TAC `&2 * h < lam` THEN
    UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [(* x <= 1: the reference values *)
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `&0`]
                 NS_T46A4C_T_BOUNDS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_LE_REFL] THEN UNDISCH_TAC `&12 <= ns_l49r_yps Md lam` THEN
      UNDISCH_TAC `ns_l49r_yps Md lam <= ns_l49r_yend Md lam` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_INTEGRAL_REFL; REAL_SUB_RZERO] THEN
    SUBGOAL_THEN `ns_l49r_A Md Pstar lam h (&0) = Pstar` SUBST1_TAC THENL
     [REWRITE_TAC[ns_l49r_A; NS_T46A4C_LA0; REAL_EXP_0; REAL_MUL_RID]; ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`]
                 NS_T46A4C_CA_REF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `&0 <= x rpow (&1 / &5) /\ x rpow (&1 / &5) <= &1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LE THEN UNDISCH_TAC `&0 < x` THEN REAL_ARITH_TAC;
        GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `&1 / &5` RPOW_ONE)] THEN
        MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `&0 < x` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= Pstar pow 2 * x rpow (&1 / &5) /\
                  Pstar pow 2 * x rpow (&1 / &5) <= Pstar pow 2 * &1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC NS_T46A4C_NB1_CORE THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(CONJUNCT1 NS_T46A4T_NUMS) THEN UNDISCH_TAC `x <= &1` THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th = `!y. y <= &1 ==> ns_l49r_k Md y = &4`)) THEN
      SUBGOAL_THEN `log x <= log(&1)` MP_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[LOG_1] THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(CONJUNCT1 NS_T46A4T_NUMS) THEN UNDISCH_TAC `x <= &1` THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY UNDISCH_TAC
       [`&0 <= ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)`;
        `&0 <= Pstar pow 2 * x rpow (&1 / &5)`;
        `Pstar pow 2 * x rpow (&1 / &5) <= Pstar pow 2 * &1`] THEN
      REAL_ARITH_TAC;
      MAP_EVERY UNDISCH_TAC
       [`ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) <= &8 * Pstar pow 2`;
        `&0 <= Pstar pow 2 * x rpow (&1 / &5)`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* x >= 1 *)
  MATCH_MP_TAC NS_T46A4C_NB_ETA THEN MATCH_MP_TAC NS_T46A4C_NB2_CORE THEN
  MAP_EVERY EXISTS_TAC [`exp(exp Md)`; `ns_l49r_A Md Pstar lam h (log x) pow 2`] THEN
  SUBGOAL_THEN `&0 <= log x` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `log x`]
               NS_T46A4C_T_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `log x <= ns_l49r_yps Md lam` THEN
    UNDISCH_TAC `ns_l49r_yps Md lam <= ns_l49r_yend Md lam` THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`]
               NS_T46A4C_CA_SUBST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`log x <= ns_l49r_yps Md lam`; `&13000 < &13 / lam`;
      `ns_l49r_yps Md lam + &13 / lam = ns_l49r_yend Md lam`] THEN REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4T_ABOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(CONJUNCT1 NS_T46A4T_CSIG) THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE] THEN REPEAT CONJ_TAC THENL
   [(* the drop alternative *)
    ASM_CASES_TAC `x <= exp(exp Md)` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th = `!y. exp Md <= y ==> ns_l49r_k Md y = &0`)) THEN
      MP_TAC(SPECL [`exp(exp Md)`; `x:real`] LOG_MONO_LE_IMP) THEN
      REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `~(x <= exp(exp Md))` THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `~(x <= exp(exp Md))` THEN REAL_ARITH_TAC];
    REWRITE_TAC[REAL_EXP_MONO_LE; ns_l49r_Td] THEN REAL_ARITH_TAC;
    UNDISCH_TAC `&1 <= x ==> ns_t46a4c_IA Md Pstar lam h x <=
                 Pstar pow 2 + exp(&1) * ns_l49r_A Md Pstar lam h (&1) pow 2 * log x` THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `&2 * ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0) =
                 &5 * Pstar pow 2 +
                 real_integral (real_interval[&0,log x]) (\y. ns_l49r_A Md Pstar lam h y pow 2)` THEN
    UNDISCH_TAC `&0 <= ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) -
                 real_integral (real_interval[&0,log x]) (\y. ns_l49r_A Md Pstar lam h y pow 2)` THEN
    REAL_ARITH_TAC;
    UNDISCH_TAC `&2 * ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0) =
                 &5 * Pstar pow 2 +
                 real_integral (real_interval[&0,log x]) (\y. ns_l49r_A Md Pstar lam h y pow 2)` THEN
    UNDISCH_TAC `ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) -
                 real_integral (real_interval[&0,log x]) (\y. ns_l49r_A Md Pstar lam h y pow 2) <=
                 &8 * ns_l49r_A Md Pstar lam h (log x) pow 2` THEN
    REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `log x` o check (fun th ->
      can (find_term ((=) `ns_l49r_A Md Pstar lam h (&1) pow 2 * exp (&1)`)) (concl th) &&
      is_forall (concl th) &&
      (let a = fst(dest_imp(snd(dest_forall(concl th)))) in
       can (find_term ((=) `&0`)) a))) THEN
    ASM_SIMP_TAC[EXP_LOG];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `exp(&1) * (Pstar * exp(&1 / &10)) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC[ns_l49r_A] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `e * p * q = p * (e * q)`] THEN
      REWRITE_TAC[GSYM REAL_EXP_ADD] THEN
      MATCH_MP_TAC(REAL_ARITH `p * a <= p * b ==> p * a <= b * p`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      SUBGOAL_THEN `&1 + &2 * &1 / &10 = &6 / &5` SUBST1_TAC THENL
       [CONV_TAC REAL_RAT_REDUCE_CONV; REWRITE_TAC[NS_T46A4C_EXP65]]]]);;

(* ========================================================================= *)
(* Fragment a1: the assembly of CONE_A: the arithmetic of the cone at a      *)
(* point of the window (stage by stage), the cone with c0 = 2 lam, and       *)
(* the regime.                                                               *)
(* ========================================================================= *)

(* The drop margin |bs w| <= 1/2, bs^2 <= 1 as an arithmetic consequence of *)
(* the bounds on the window (bs = 2 ux / E, w = N / (E Q), E = A f).        *)
let NS_T46A4C_DROP_ARITH = prove
 (`!x y eta A A1 Pstar N Q f csig Md ux.
     &1 <= y /\ &1 <= x /\ abs eta <= &1 /\ &1 / &2 <= f /\ f <= &1 /\ &1 <= A pow 2 /\
     &0 < A /\ A pow 2 * x = A1 pow 2 * exp(&1) /\ Pstar pow 2 <= exp(&1) * A1 pow 2 /\
     abs ux * Md * y <= &4 * csig * abs eta /\ &0 <= csig /\
     (eta pow 2 + inv x) / &11 <= Q /\
     abs(x * N) <= abs eta * (&50 + &310 * Pstar pow 2 + (&12 * csig + &37) * x +
                              &310 * exp(&1) * A1 pow 2 * y) /\
     &704 * csig * (&707 + &12 * csig) <= Md /\ &16 * csig <= Md /\ &1 <= Md
     ==> abs((&2 * ux / (A * f)) * (N / ((A * f) * Q))) <= &1 / &2 /\
         abs(&2 * ux / (A * f)) <= &1 /\ (&2 * ux / (A * f)) pow 2 <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 < y /\ &0 < f /\ &0 < Md` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv x` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= eta pow 2` ASSUME_TAC THENL [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Q /\ eta pow 2 / &11 <= Q` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(eta pow 2 + inv x) / &11 <= Q` THEN UNDISCH_TAC `&0 < inv x` THEN
    UNDISCH_TAC `&0 <= eta pow 2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= A` ASSUME_TAC THENL [ASM_MESON_TAC[NS_T46A4T_SQ_GE1]; ALL_TAC] THEN
  ABBREV_TAC `E = A * f` THEN
  SUBGOAL_THEN `&1 / &2 <= E /\ &0 < E /\ A pow 2 / &4 <= E pow 2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    SUBGOAL_THEN `&1 * &1 / &2 <= A * f` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46A4T_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `A pow 2 * (&1 / &2) pow 2 <= A pow 2 * f pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN UNDISCH_TAC `&1 * &1 / &2 <= A * f` THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs N <= abs eta * ((&87 + &12 * csig) + &310 * A pow 2 * (&1 + y))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&310 * exp(&1) * A1 pow 2 * y = &310 * (A pow 2 * x) * y` ASSUME_TAC THENL
     [UNDISCH_TAC `A pow 2 * x = A1 pow 2 * exp(&1)` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    SUBGOAL_THEN `&310 * Pstar pow 2 <= &310 * (A pow 2 * x)` ASSUME_TAC THENL
     [UNDISCH_TAC `Pstar pow 2 <= exp(&1) * A1 pow 2` THEN
      UNDISCH_TAC `A pow 2 * x = A1 pow 2 * exp(&1)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `x * abs N <= x * (abs eta * ((&87 + &12 * csig) + &310 * A pow 2 * (&1 + y)))`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs eta * (&50 + &310 * Pstar pow 2 + (&12 * csig + &37) * x +
                             &310 * (A pow 2 * x) * y)` THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `abs(x * N) <= abs eta * (&50 + &310 * Pstar pow 2 + (&12 * csig + &37) * x +
                                              &310 * exp(&1) * A1 pow 2 * y)` THEN
        ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`];
        ALL_TAC] THEN
      SUBGOAL_THEN `abs eta * (&50 + &310 * Pstar pow 2 + (&12 * csig + &37) * x +
                               &310 * (A pow 2 * x) * y) <=
                    abs eta * (x * ((&87 + &12 * csig) + &310 * A pow 2 * (&1 + y)))`
      MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        UNDISCH_TAC `&310 * Pstar pow 2 <= &310 * (A pow 2 * x)` THEN
        UNDISCH_TAC `&1 <= x` THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      ASM_SIMP_TAC[REAL_LE_LMUL_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs ux * Md <= &4 * csig` ASSUME_TAC THENL
   [SUBGOAL_THEN `(abs ux * Md) * &1 <= (abs ux * Md) * y /\ (&4 * csig) * abs eta <= (&4 * csig) * &1`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_LT_IMP_LE; REAL_ARITH `&0 <= &4`];
      UNDISCH_TAC `abs ux * Md * y <= &4 * csig * abs eta` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 * abs ux <= &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `Md * (&4 * abs ux) <= Md * &1` MP_TAC THENL
     [UNDISCH_TAC `abs ux * Md <= &4 * csig` THEN UNDISCH_TAC `&16 * csig <= Md` THEN
      REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LMUL_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * ux / E) <= &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs ux / E <= &1 / &2` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      UNDISCH_TAC `&4 * abs ux <= &1` THEN UNDISCH_TAC `&1 / &2 <= E` THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NUM;
                   REAL_ARITH `&0 < E ==> abs E = E`] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * ux / E) pow 2 <= &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `2` REAL_POW_ONE)] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&87 + &12 * csig) + &310 * A pow 2 * (&1 + y) <=
                (&707 + &12 * csig) * (y * A pow 2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= y * A pow 2 /\ A pow 2 <= y * A pow 2` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1` THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC NS_T46A4T_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&87 + &12 * csig) * &1 <= (&87 + &12 * csig) * (y * A pow 2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `A pow 2 <= y * A pow 2` THEN UNDISCH_TAC `&1 <= y` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * abs ux * abs N) * (Md * y) <= (A pow 2 * eta pow 2 / &88) * (Md * y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&8 * csig * eta pow 2 * ((&87 + &12 * csig) + &310 * A pow 2 * (&1 + y))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * (&4 * csig * abs eta) * abs N` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_ARITH `(&2 * a * n) * (Md * y) = &2 * (a * Md * y) * n`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        ALL_TAC] THEN
      SUBGOAL_THEN `eta pow 2 = abs eta * abs eta` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_POW_2; REAL_POW2_ABS]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&8 * csig * abs eta) *
                  (abs eta * ((&87 + &12 * csig) + &310 * A pow 2 * (&1 + y)))` THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      REWRITE_TAC[REAL_ARITH `&2 * (&4 * c * e) * n = (&8 * c * e) * n`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&8 * csig * eta pow 2) * ((&707 + &12 * csig) * (y * A pow 2))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `&8 * c * e * s = (&8 * c * e) * s`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= eta pow 2 * y * A pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&8 * csig * (&707 + &12 * csig)) * (eta pow 2 * y * A pow 2) <=
                  (Md / &88) * (eta pow 2 * y * A pow 2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&704 * csig * (&707 + &12 * csig) <= Md` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * abs ux * abs N <= A pow 2 * eta pow 2 / &88` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < Md * y` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    UNDISCH_TAC `(&2 * abs ux * abs N) * (Md * y) <= (A pow 2 * eta pow 2 / &88) * (Md * y)` THEN
    ASM_SIMP_TAC[REAL_LE_RMUL_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `A pow 2 * eta pow 2 / &44 <= E * (E * Q)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(A pow 2 / &4) * (eta pow 2 / &11)` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_ASSOC; GSYM REAL_POW_2] THEN
    MATCH_MP_TAC NS_T46A4T_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MP_TAC(SPEC `A:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 <= eta pow 2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < E * (E * Q)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `abs((&2 * ux / E) * N / (E * Q)) = (&2 * abs ux * abs N) / (E * (E * Q))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_NUM; REAL_ARITH `&0 < E ==> abs E = E`;
                 REAL_ARITH `&0 < Q ==> abs Q = Q`] THEN
    UNDISCH_TAC `&0 < E` THEN UNDISCH_TAC `&0 < Q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  UNDISCH_TAC `&2 * abs ux * abs N <= A pow 2 * eta pow 2 / &88` THEN
  UNDISCH_TAC `A pow 2 * eta pow 2 / &44 <= E * (E * Q)` THEN REAL_ARITH_TAC);;


(* The cone inequalities with c0 = 2 lam from the data at a point of the   *)
(* window (three stage cases: bs = 0 and a <= 2; the drop a = 2, |bs w| <=  *)
(* 1/2; beyond the drop bs = 0, a >= 2, (a - 2) w^2 <= 1).                  *)
let NS_T46A4C_CONE_FROM_DATA = prove
 (`!lam a bs p1 w Bw Bd g.
     &0 < lam /\ lam < &1 / &1000 /\ &1 / &500 <= p1 /\ &4 / &5 <= a /\ a <= &3 /\
     abs bs <= &1 /\ abs w <= Bw /\ &3 + Bw <= Bd /\
     ((bs = &0 /\ a <= &2) \/ (a = &2 /\ abs(bs * w) <= &1 / &2) \/
      (bs = &0 /\ &2 <= a /\ (a - &2) * w pow 2 <= &1)) /\
     (g ==> bs = &0 /\ a = &2 + &2 * lam)
     ==> &2 * lam <= p1 /\ &2 * lam <= a /\ abs a <= Bd /\ abs bs <= Bd /\ abs w <= Bd /\
         &2 * lam <= a - bs * w /\
         &2 * lam <= &2 - (&2 * bs * w + bs pow 2 / a + (a - &2) * w pow 2) /\
         (g ==> &2 * lam <= (a + bs pow 2 / a) - &2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `&0 <= Bw` ASSUME_TAC THENL
   [MP_TAC(SPEC `w:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= w pow 2` ASSUME_TAC THENL [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO] THEN ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
      REWRITE_TAC[REAL_ARITH `&0 pow 2 = &0`; real_div; REAL_MUL_LZERO; REAL_ADD_LID] THEN
      SUBGOAL_THEN `(a - &2) * w pow 2 <= &0` MP_TAC THENL
       [REWRITE_TAC[REAL_ARITH `x * y <= &0 <=> &0 <= (--x) * y`] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `bs pow 2 / a <= &1 / &2` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
        SUBGOAL_THEN `bs pow 2 <= &1` MP_TAC THENL
         [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
          GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `2` REAL_POW_ONE)] THEN
          MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
          ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_ADD_RID] THEN
      UNDISCH_TAC `abs(bs * w) <= &1 / &2` THEN UNDISCH_TAC `lam < &1 / &1000` THEN
      REAL_ARITH_TAC;
      ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
      REWRITE_TAC[REAL_ARITH `&0 pow 2 = &0`; real_div; REAL_MUL_LZERO; REAL_ADD_LID] THEN
      ASM_REAL_ARITH_TAC];
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) then MP_TAC(MP th (ASSUME `g:bool`))
                            else failwith "") THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[REAL_ARITH `&0 pow 2 = &0`; real_div; REAL_MUL_LZERO] THEN
    REAL_ARITH_TAC]);;

(* Window facts used by every stage lemma.                                    *)
let NS_T46A4C_WINDOW = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ ns_t46a4c_reg Md Pstar lam h /\
     exp(--(&5)) <= x /\ x <= exp(ns_l49r_yps Md lam) /\ abs eta <= &1
     ==> &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
         &4 <= ns_l49r_T7 lam h /\ &0 < x /\ exp(log x) = x /\
         --(&5) <= log x /\ log x <= ns_l49r_yps Md lam /\
         &60 <= ns_l49r_Tw lam /\ exp Md + &10 = ns_l49r_Td Md /\
         ns_l49r_Td Md + &2 + ns_l49r_Tw lam = ns_l49r_yps Md lam`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46a4t_ctx] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [MP_TAC(SPEC `--(&5)` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EXP_LOG] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`exp(--(&5))`; `x:real`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT];
    MP_TAC(SPECL [`x:real`; `exp(ns_l49r_yps Md lam)`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[LOG_EXP]]);;

(* The values of a on the stages.                                             *)
let NS_T46A4C_SD_A = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ ns_t46a4c_reg Md Pstar lam h /\
     exp(--(&5)) <= x /\ x <= exp(ns_l49r_yps Md lam) /\ abs eta <= &1
     ==> &4 / &5 <= ns_profa (ns_l49r_Fn Md Pstar lam h) x eta /\ ns_profa (ns_l49r_Fn Md Pstar lam h) x eta <= &3 /\
         (log x <= &1 ==> ns_profa (ns_l49r_Fn Md Pstar lam h) x eta <= &2) /\
         (&1 <= log x /\ log x <= ns_l49r_Td Md + &1 ==> ns_profa (ns_l49r_Fn Md Pstar lam h) x eta = &2) /\
         (ns_l49r_Td Md + &1 <= log x ==> &2 <= ns_profa (ns_l49r_Fn Md Pstar lam h) x eta /\ ns_profa (ns_l49r_Fn Md Pstar lam h) x eta <= &2 + &2 * lam) /\
         (ns_l49r_Td Md + &3 <= log x ==> ns_profa (ns_l49r_Fn Md Pstar lam h) x eta = &2 + &2 * lam)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4C_WINDOW) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4T_L0BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `y = log x` THEN
  SUBGOAL_THEN `--lam <= ns_l49r_l0 Md lam h y /\ ns_l49r_l0 Md lam h y <= &3 / &5`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `y <= &0` THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `y <= &1` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th -> can (term_match []
        `!y. &0 <= y /\ y <= &1 ==> P y`) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_CASES_TAC `y <= ns_l49r_Td Md + &1` THENL
     [SUBGOAL_THEN `ns_l49r_l0 Md lam h y = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th -> can (term_match []
      `!y. a <= y /\ y <= b ==> --lam <= l y /\ l y <= &0`) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN ASM_CASES_TAC `y <= &0` THENL [ASM_SIMP_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th -> can (term_match []
      `!y. &0 <= y /\ y <= &1 ==> P y`) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    STRIP_TAC THEN
    SUBGOAL_THEN `ns_l49r_l0 Md lam h y = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th -> can (term_match []
      `!y. a <= y /\ y <= b ==> --lam <= l y /\ l y <= &0`) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `ns_l49r_l0 Md lam h y = --lam` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

(* p1 = x Qs / L >= 1/500 on the window.                                      *)
let NS_T46A4C_SD_P1 = prove
 (`!Md Pstar lam h e x eta. ns_t46a4t_ctx Md Pstar lam h e /\ ns_t46a4c_reg Md Pstar lam h /\
     exp(--(&5)) <= x /\ x <= exp(ns_l49r_yps Md lam) /\ abs eta <= &1 ==> &1 / &500 <= ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4C_WINDOW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_t46a4c_reg] o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_QBOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46A4T_LH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[ns_bp_ps1m] THEN
  ABBREV_TAC `Q = ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta` THEN ABBREV_TAC `L = ns_Lh h eta` THEN
  SUBGOAL_THEN `&1 / &500 <= x * Q` ASSUME_TAC THENL
   [MP_TAC NS_T46A4T_NUMS THEN STRIP_TAC THEN
    ASM_CASES_TAC `x <= &1` THENL
     [SUBGOAL_THEN `x * &1 <= x * Q` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_CASES_TAC `x <= exp(&1)` THENL
     [SUBGOAL_THEN `&1 * &1 / &5 <= x * Q` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(eta pow 2 + inv x) / &11 <= Q` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `x * ((eta pow 2 + inv x) / &11) <= x * Q` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `x * ((eta pow 2 + inv x) / &11) = (x * eta pow 2 + &1) / &11` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= x * eta pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `x * Q <= x * &0` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `Q <= Q / L` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&1 / &2 <= L ==> &0 < L`] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x * Q <= x * (Q / L)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ASM_REAL_ARITH_TAC]);;

(* The w-bounds for x <= 1 and for 1 <= x <= e (E >= Pstar / 4).             *)
let NS_T46A4C_W_S1 = prove
 (`!Pstar A f Q N eta B4.
     &0 < Pstar /\ Pstar / &2 <= A /\ &1 / &2 <= f /\ &1 <= Q /\ abs eta <= &1 /\
     abs N <= abs eta * (&50 + &310 * Pstar pow 2) /\ &50 + &310 * Pstar pow 2 <= B4
     ==> abs(N / ((A * f) * Q)) <= &4 * B4 / Pstar`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Pstar / &4 <= A * f` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(Pstar / &2) * (&1 / &2)` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC NS_T46A4T_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `Pstar / &4 <= (A * f) * Q` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(Pstar / &4) * &1` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC NS_T46A4T_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (A * f) * Q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs N <= B4` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs eta * (&50 + &310 * Pstar pow 2)` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B4:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&4 * B4 / Pstar) * (Pstar / &4)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= a`) THEN UNDISCH_TAC `&0 < Pstar` THEN
    CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(SPEC `N:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC]);;

let NS_T46A4C_W_S2 = prove
 (`!x Pstar A f Q N eta B4 K.
     &1 <= x /\ &0 < Pstar /\ Pstar / &2 <= A /\ &1 / &2 <= f /\ &1 / &5 <= Q /\
     abs eta <= &1 /\ abs(x * N) <= abs eta * K /\ K <= &2 * B4 /\ &0 <= K
     ==> abs(N / ((A * f) * Q)) <= &40 * B4 / Pstar`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Pstar / &20 <= (A * f) * Q` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `((Pstar / &2) * (&1 / &2)) * (&1 / &5)` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46A4T_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC NS_T46A4T_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (A * f) * Q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs N <= &2 * B4` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs N <= x * abs N` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs eta * K <= K` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `abs(x * N) <= abs eta * K` THEN UNDISCH_TAC `K <= &2 * B4` THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs x = x` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * B4` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&40 * B4 / Pstar) * (Pstar / &20)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= a`) THEN UNDISCH_TAC `&0 < Pstar` THEN
    CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(SPEC `N:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC]);;

(* A lower bound for A(y) e^(y/2) beyond y = 1 on the window.                 *)
let NS_T46A4C_AS_LOWER = prove
 (`!y y1 lam Tw A A1 Ay1 Pstar.
     &1 <= y /\ y <= y1 + &1 + Tw /\ &0 <= lam /\ &0 <= &1 + Tw /\ &0 < Pstar /\
     &0 < A /\ &0 < A1 /\ &0 < Ay1 /\
     Pstar * exp(--(&1 / &2)) <= A1 /\
     (y <= y1 ==> A pow 2 * exp y = A1 pow 2 * exp(&1)) /\
     (y1 <= y ==> Ay1 * exp(--((&1 / &2 + lam) * (y - y1))) <= A) /\
     Ay1 pow 2 * exp y1 = A1 pow 2 * exp(&1)
     ==> Pstar * exp(--(lam * (&1 + Tw))) <= A * exp(y / &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Pstar <= A1 * exp(&1 / &2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(Pstar * exp(--(&1 / &2))) * exp(&1 / &2)` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
      REWRITE_TAC[REAL_ARITH `--(&1 / &2) + &1 / &2 = &0`; REAL_EXP_0] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]];
    ALL_TAC] THEN
  ASM_CASES_TAC `y <= y1` THENL
   [SUBGOAL_THEN `A * exp(y / &2) = A1 * exp(&1 / &2)` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_T46A4T_SQRT_ID THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Pstar:real` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `exp(--(lam * (&1 + Tw))) <= exp(&0)` MP_TAC THENL
     [REWRITE_TAC[REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_EXP_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `Ay1 * exp(y1 / &2) = A1 * exp(&1 / &2)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4T_SQRT_ID THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(Ay1 * exp(--((&1 / &2 + lam) * (y - y1)))) * exp(y / &2) <= A * exp(y / &2)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Ay1 * exp(--((&1 / &2 + lam) * (y - y1)))) * exp(y / &2) =
                (Ay1 * exp(y1 / &2)) * exp(--(lam * (y - y1)))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
  MATCH_MP_TAC NS_T46A4T_LE_MUL2 THEN ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REAL_ARITH_TAC);;

(* The bound of x Ns beyond x = 1 by B4 (1 + y).                               *)
let NS_T46A4C_K_BOUND = prove
 (`!x y Pstar A1 csig Td.
     &0 <= y /\ &0 < Pstar /\ &0 <= csig /\ &0 < A1 /\ A1 <= Pstar * exp(&1 / &10)
     ==> &50 + &310 * Pstar pow 2 + (&12 * csig + &37) * min x (exp(Td + &1)) +
         &310 * exp(&1) * A1 pow 2 * y <=
         (&50 + &3400 * Pstar pow 2 + (&12 * csig + &37) * exp(Td + &1)) * (&1 + y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC NS_T46A4T_NUMS THEN STRIP_TAC THEN
  SUBGOAL_THEN `A1 pow 2 <= &7 / &5 * Pstar pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(Pstar * exp(&1 / &10)) pow 2` THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN
    REWRITE_TAC[REAL_ARITH `&2 * &1 / &10 = &1 / &5`] THEN
    MATCH_MP_TAC(REAL_ARITH `e * p <= c * p ==> p * e <= c * p`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&310 * exp(&1) * A1 pow 2 <= &1302 * Pstar pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&310 * &3 * &7 / &5 * Pstar pow 2` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ARITH `&0 <= &310`] THEN
    MATCH_MP_TAC NS_T46A4T_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&12 * csig + &37) * min x (exp(Td + &1)) <= (&12 * csig + &37) * exp(Td + &1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&12 * csig + &37) * exp(Td + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&310 * exp(&1) * A1 pow 2) * y <=
                (&50 + &3400 * Pstar pow 2 + (&12 * csig + &37) * exp(Td + &1)) * y`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN
  UNDISCH_TAC `(&12 * csig + &37) * min x (exp(Td + &1)) <= (&12 * csig + &37) * exp(Td + &1)` THEN
  REAL_ARITH_TAC);;

(* The w-bound beyond x = e.                                                   *)
let NS_T46A4C_W_S3 = prove
 (`!x y eta Pstar A A1 Ay1 f Q N lam Tw Td csig.
     &1 <= y /\ y <= Td + &2 + Tw /\ &0 <= Tw /\ &0 <= Td /\ &0 <= lam /\ &0 < Pstar /\
     &0 <= csig /\ x = exp y /\ &0 < A /\ &0 < A1 /\ &0 < Ay1 /\
     &1 / &2 <= f /\ f <= &1 /\ abs eta <= &1 /\
     (eta pow 2 + inv x) / &11 <= Q /\
     abs(x * N) <= abs eta * (&50 + &310 * Pstar pow 2 +
                              (&12 * csig + &37) * min x (exp(Td + &1)) +
                              &310 * exp(&1) * A1 pow 2 * y) /\
     Pstar * exp(--(&1 / &2)) <= A1 /\ A1 <= Pstar * exp(&1 / &10) /\
     (y <= Td + &1 ==> A pow 2 * exp y = A1 pow 2 * exp(&1)) /\
     (Td + &1 <= y ==> Ay1 * exp(--((&1 / &2 + lam) * (y - (Td + &1)))) <= A) /\
     Ay1 pow 2 * exp(Td + &1) = A1 pow 2 * exp(&1)
     ==> abs(N / ((A * f) * Q)) <=
         (&12 * (&50 + &3400 * Pstar pow 2 + (&12 * csig + &37) * exp(Td + &1)) / Pstar) *
         (Td + &3 + Tw) * exp(lam * (&1 + Tw))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `x = exp y` THEN DISCH_THEN SUBST_ALL_TAC THEN
  ABBREV_TAC `B4 = &50 + &3400 * Pstar pow 2 + (&12 * csig + &37) * exp(Td + &1)` THEN
  SUBGOAL_THEN `&0 <= B4` ASSUME_TAC THENL
   [EXPAND_TAC "B4" THEN MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN
    SUBGOAL_THEN `&0 <= (&12 * csig + &37) * exp(Td + &1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`exp y`; `exp(y / &2)`; `eta:real`; `A:real`; `N:real`; `Q:real`; `f:real`;
                 `B4 * (&1 + y)`; `Pstar * exp(--(lam * (&1 + Tw)))`] NS_T46A4T_W_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs eta * (&50 + &310 * Pstar pow 2 +
                             (&12 * csig + &37) * min (exp y) (exp(Td + &1)) +
                             &310 * exp(&1) * A1 pow 2 * y)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      EXPAND_TAC "B4" THEN MATCH_MP_TAC NS_T46A4C_K_BOUND THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      MATCH_MP_TAC NS_T46A4C_AS_LOWER THEN
      MAP_EVERY EXISTS_TAC [`Td + &1`; `A1:real`; `Ay1:real`] THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN `&11 * (B4 * (&1 + y)) / (Pstar * exp(--(lam * (&1 + Tw)))) =
                (&11 * B4 / Pstar) * (&1 + y) * exp(lam * (&1 + Tw))` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_EXP_NEG] THEN
    SUBGOAL_THEN `&0 < exp(lam * (&1 + Tw))` MP_TAC THENL [REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < Pstar` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B4 / Pstar` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&11 * (&1 + y) <= &12 * (Td + &3 + Tw)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&11 * (&1 + y)) * (B4 / Pstar * exp(lam * (&1 + Tw))) <=
                (&12 * (Td + &3 + Tw)) * (B4 / Pstar * exp(lam * (&1 + Tw)))` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    REAL_ARITH_TAC]);;

(* The w-bound on the whole window, stage by stage.                            *)
let NS_T46A4C_W_ALL = prove
 (`!x y eta Pstar A A1 Ay1 f Q N lam Tw Td csig.
     x = exp y /\ --(&5) <= y /\ y <= Td + &2 + Tw /\ &60 <= Tw /\ &0 <= Td /\
     &0 < lam /\ &0 < Pstar /\ &0 <= csig /\
     &0 < A /\ &0 < A1 /\ &0 < Ay1 /\ &1 / &2 <= f /\ f <= &1 /\ abs eta <= &1 /\
     (y <= &1 ==> Pstar / &2 <= A) /\
     (x <= &1 ==> &1 <= Q) /\ (&1 <= x /\ x <= exp(&1) ==> &1 / &5 <= Q) /\
     (exp(&1) <= x ==> (eta pow 2 + inv x) / &11 <= Q) /\
     (x <= &1 ==> abs N <= abs eta * (&50 + &310 * Pstar pow 2)) /\
     (&1 <= x ==> abs(x * N) <= abs eta * (&50 + &310 * Pstar pow 2 +
                                           (&12 * csig + &37) * min x (exp(Td + &1)) +
                                           &310 * exp(&1) * A1 pow 2 * y)) /\
     Pstar * exp(--(&1 / &2)) <= A1 /\ A1 <= Pstar * exp(&1 / &10) /\
     (&1 <= y /\ y <= Td + &1 ==> A pow 2 * exp y = A1 pow 2 * exp(&1)) /\
     (Td + &1 <= y ==> Ay1 * exp(--((&1 / &2 + lam) * (y - (Td + &1)))) <= A) /\
     Ay1 pow 2 * exp(Td + &1) = A1 pow 2 * exp(&1)
     ==> abs(N / ((A * f) * Q)) <=
         &3 * (&12 * (&50 + &3400 * Pstar pow 2 + (&12 * csig + &37) * exp(Td + &1)) / Pstar) *
         (Td + &3 + Tw) * exp(lam * (&1 + Tw)) /\
         (&1 <= y
          ==> abs(N / ((A * f) * Q)) <=
              (&12 * (&50 + &3400 * Pstar pow 2 + (&12 * csig + &37) * exp(Td + &1)) / Pstar) *
              (Td + &3 + Tw) * exp(lam * (&1 + Tw)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  UNDISCH_TAC `x = exp y` THEN DISCH_THEN SUBST_ALL_TAC THEN
  ABBREV_TAC `B4 = &50 + &3400 * Pstar pow 2 + (&12 * csig + &37) * exp(Td + &1)` THEN
  ABBREV_TAC `Z = (Td + &3 + Tw) * exp(lam * (&1 + Tw))` THEN
  SUBGOAL_THEN `&0 <= B4 /\ &50 + &310 * Pstar pow 2 <= B4` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B4" THEN MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN
    SUBGOAL_THEN `&0 <= (&12 * csig + &37) * exp(Td + &1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      UNDISCH_TAC `&0 <= csig` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&63 <= Z` ASSUME_TAC THENL
   [EXPAND_TAC "Z" THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&63 * &1` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      UNDISCH_TAC `&60 <= Tw` THEN UNDISCH_TAC `&0 <= Td` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4T_EXP_GE1 THEN MATCH_MP_TAC REAL_LE_MUL THEN
      UNDISCH_TAC `&60 <= Tw` THEN UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B4 / Pstar` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  (* the far stage *)
  SUBGOAL_THEN `&1 <= y ==> abs(N / ((A * f) * Q)) <= (&12 * B4 / Pstar) * Z` ASSUME_TAC THENL
   [DISCH_TAC THEN EXPAND_TAC "Z" THEN EXPAND_TAC "B4" THEN
    MATCH_MP_TAC NS_T46A4C_W_S3 THEN
    MAP_EVERY EXISTS_TAC [`exp y`; `y:real`; `eta:real`; `A1:real`; `Ay1:real`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&60 <= Tw` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC NS_T46A4T_EXP_GE1 THEN
      UNDISCH_TAC `&1 <= y` THEN REAL_ARITH_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `&0 <= B4 / Pstar * Z /\ (B4 / Pstar) * &63 <= (B4 / Pstar) * Z`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&63 <= Z` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `&1 <= y` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&12 * B4 / Pstar) * Z` THEN
    CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `&0 <= B4 / Pstar * Z` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `y <= &0` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 * B4 / Pstar` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4C_W_S1 THEN EXISTS_TAC `eta:real` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `~(&1 <= y)` THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `exp y <= &1` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(B4 / Pstar) * &63 <= (B4 / Pstar) * Z` THEN
      UNDISCH_TAC `&0 <= B4 / Pstar` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&40 * B4 / Pstar` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4C_W_S2 THEN
    MAP_EVERY EXISTS_TAC [`exp y`; `eta:real`;
                          `&50 + &310 * Pstar pow 2 +
                           (&12 * csig + &37) * min (exp y) (exp(Td + &1)) +
                           &310 * exp(&1) * A1 pow 2 * y`] THEN
    SUBGOAL_THEN `&1 <= exp y /\ exp y <= exp(&1)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46A4T_EXP_GE1 THEN UNDISCH_TAC `~(y <= &0)` THEN REAL_ARITH_TAC;
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN UNDISCH_TAC `~(&1 <= y)` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `~(&1 <= y)` THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B4 * (&1 + y)` THEN CONJ_TAC THENL
       [EXPAND_TAC "B4" THEN MATCH_MP_TAC NS_T46A4C_K_BOUND THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~(y <= &0)` THEN REAL_ARITH_TAC;
        SUBGOAL_THEN `B4 * (&1 + y) <= B4 * &2` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `~(&1 <= y)` THEN REAL_ARITH_TAC;
          REAL_ARITH_TAC]];
      MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 <= b /\ &0 <= c /\ &0 <= d ==> &0 <= a + b + c + d`) THEN
      REPEAT CONJ_TAC THENL
       [REAL_ARITH_TAC;
        MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [UNDISCH_TAC `&0 <= csig` THEN REAL_ARITH_TAC;
          REWRITE_TAC[real_min] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_POS_LE]];
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ARITH `&0 <= &310`] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        UNDISCH_TAC `~(y <= &0)` THEN REAL_ARITH_TAC]];
    UNDISCH_TAC `(B4 / Pstar) * &63 <= (B4 / Pstar) * Z` THEN
    UNDISCH_TAC `&0 <= B4 / Pstar` THEN REAL_ARITH_TAC]);;

(* The bound of w and the hold condition lam w^2 <= 1/2 on the window.       *)
let NS_T46A4C_SD_W = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ ns_t46a4c_reg Md Pstar lam h /\
     exp(--(&5)) <= x /\ x <= exp(ns_l49r_yps Md lam) /\ abs eta <= &1
     ==> abs(ns_bp_ps2m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta / ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta) <= ns_t46a4c_Bw Md Pstar lam /\
         (ns_l49r_Td Md + &1 <= log x ==> lam * (ns_bp_ps2m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta / ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta) pow 2 <= &1 / &2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4C_WINDOW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_t46a4c_reg] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "ns_t46a4c_reg"
                     with Failure _ -> false)) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_QBOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_NBOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4T_ABOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46A4T_LH) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `&0 < h` THEN UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN
    UNDISCH_TAC `abs eta <= &1` THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(SPEC `eta:real` NS_T46A4A_F_HALF) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(CONJUNCT2 NS_T46A4A_F) THEN DISCH_THEN(MP_TAC o SPEC `eta:real`) THEN STRIP_TAC THEN
  MP_TAC NS_T46A4T_NUMS THEN STRIP_TAC THEN
  MP_TAC NS_T46A4T_CSIG THEN STRIP_TAC THEN
  ABBREV_TAC `y = log x` THEN
  ABBREV_TAC `A1 = ns_l49r_A Md Pstar lam h (&1)` THEN
  ABBREV_TAC `Ay1 = ns_l49r_A Md Pstar lam h (ns_l49r_Td Md + &1)` THEN
  ABBREV_TAC `A = ns_l49r_A Md Pstar lam h y` THEN
  ABBREV_TAC `f = ns_l49r_f eta` THEN
  ABBREV_TAC `Q = ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta` THEN ABBREV_TAC `N = ns_bp_Nm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta` THEN
  SUBGOAL_THEN `!t. &0 < ns_l49r_A Md Pstar lam h t` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_l49r_A] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < A /\ &0 < A1 /\ &0 < Ay1` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "A1"; "Ay1"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL
   [ASM_CASES_TAC `x <= &1` THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `x <= exp(&1)` THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&1 / &5` THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(x <= &1)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `(eta pow 2 + inv x) / &11` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_ARITH `&0 < &11`] THEN
      MATCH_MP_TAC REAL_LET_ADD THEN ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_INV_EQ];
      FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `~(x <= exp(&1))` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_ps2m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta / ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta = N / ((A * f) * Q)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `(ns_l49r_Fn Md Pstar lam h)`; `(ns_l49r_Un Md Pstar lam h)`; `(ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h))`; `x:real`; `eta:real`] NS_T46A4T_W_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&1 / &2 <= ns_Lh h eta` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < Q` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_l49r_Td Md` ASSUME_TAC THENL
   [UNDISCH_TAC `exp Md + &10 = ns_l49r_Td Md` THEN MP_TAC(SPEC `Md:real` REAL_EXP_POS_LE) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `eta:real`; `Pstar:real`; `A:real`; `A1:real`; `Ay1:real`;
                `f:real`; `Q:real`; `N:real`; `lam:real`; `ns_l49r_Tw lam`; `ns_l49r_Td Md`;
                `ns_t46a4t_csig`] NS_T46A4C_W_ALL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `y <= ns_l49r_yps Md lam` THEN UNDISCH_TAC `ns_l49r_Td Md + &2 + ns_l49r_Tw lam = ns_l49r_yps Md lam` THEN
      REAL_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Pstar * exp(--(&1 / &2))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 < p /\ p * (&1 / &2) <= p * e ==> p / &2 <= p * e`) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        EXPAND_TAC "A" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN EXPAND_TAC "A" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN EXPAND_TAC "A" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "Ay1" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `&0 <= ns_l49r_Td Md` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_t46a4c_Bw; ns_t46a4c_B6] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `abs(N / ((A * f) * Q)) <= ns_t46a4c_B6 Md Pstar * (ns_l49r_Td Md + &3 + ns_l49r_Tw lam) *
                                           exp(lam * (&1 + ns_l49r_Tw lam))` MP_TAC THENL
   [REWRITE_TAC[ns_t46a4c_B6] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `ns_l49r_Td Md + &1 <= y` THEN UNDISCH_TAC `&0 <= ns_l49r_Td Md` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `lam * ns_t46a4c_B6 Md Pstar pow 2 * (ns_l49r_Td Md + &3 + ns_l49r_Tw lam) pow 2 *
                exp(&2 * lam * (&1 + ns_l49r_Tw lam))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_t46a4c_B6 Md Pstar pow 2 * (ns_l49r_Td Md + &3 + ns_l49r_Tw lam) pow 2 *
                exp(&2 * lam * (&1 + ns_l49r_Tw lam)) =
                (ns_t46a4c_B6 Md Pstar * (ns_l49r_Td Md + &3 + ns_l49r_Tw lam) *
                 exp(lam * (&1 + ns_l49r_Tw lam))) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `ns_t46a4c_B6 Md Pstar * (ns_l49r_Td Md + &3 + ns_l49r_Tw lam) *
                                            exp(lam * (&1 + ns_l49r_Tw lam))` THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* bs on the window: zero off the drop, |bs| <= 1, and |bs w| <= 1/2 on the  *)
(* drop.                                                                      *)
let NS_T46A4C_SD_BS = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ ns_t46a4c_reg Md Pstar lam h /\
     exp(--(&5)) <= x /\ x <= exp(ns_l49r_yps Md lam) /\ abs eta <= &1
     ==> ((log x <= &1 \/ ns_l49r_Td Md + &1 <= log x) ==> ns_profbs (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta = &0) /\
         abs(ns_profbs (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta) <= &1 /\
         (&1 <= log x /\ log x <= ns_l49r_Td Md + &1 ==> abs(ns_profbs (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta * (ns_bp_ps2m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta / ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta)) <= &1 / &2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4C_WINDOW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_t46a4c_reg] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "ns_t46a4c_reg"
                     with Failure _ -> false)) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_WIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_profbs (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta = &2 * (x * ns_pX (ns_l49r_Un Md Pstar lam h) x eta) / ns_profE (ns_l49r_Fn Md Pstar lam h) x eta` SUBST1_TAC THENL
   [REWRITE_TAC[ns_profbs; real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `(log x <= &1 \/ ns_l49r_Td Md + &1 <= log x) ==> ns_pX (ns_l49r_Un Md Pstar lam h) x eta = &0` ASSUME_TAC THENL
   [STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
     [ASM_REWRITE_TAC[];
      DISJ2_TAC THEN UNDISCH_TAC `ns_l49r_Td Md + &1 <= log x` THEN
      UNDISCH_TAC `exp Md + &10 = ns_l49r_Td Md` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(log x <= &1 \/ ns_l49r_Td Md + &1 <= log x)
                ==> &2 * (x * ns_pX (ns_l49r_Un Md Pstar lam h) x eta) / ns_profE (ns_l49r_Fn Md Pstar lam h) x eta = &0` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(fun th -> if is_imp(concl th) && can (find_term ((=) `ns_pX`) o rand) (concl th) then MP_TAC(MP th (ASSUME `log x <= &1 \/ ns_l49r_Td Md + &1 <= log x`)) else failwith "") THEN
    SIMP_TAC[REAL_MUL_RZERO; real_div; REAL_MUL_LZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&1 <= log x /\ log x <= ns_l49r_Td Md + &1` THENL
   [ALL_TAC;
    SUBGOAL_THEN `log x <= &1 \/ ns_l49r_Td Md + &1 <= log x` ASSUME_TAC THENL
     [UNDISCH_TAC `~(&1 <= log x /\ log x <= ns_l49r_Td Md + &1)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[REAL_MUL_RZERO; real_div; REAL_MUL_LZERO; REAL_ABS_NUM; REAL_POS]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_QBOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_NBOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4T_ABOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46A4T_LH) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `&0 < h` THEN UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN
    UNDISCH_TAC `abs eta <= &1` THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(SPEC `eta:real` NS_T46A4A_F_HALF) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(CONJUNCT2 NS_T46A4A_F) THEN DISCH_THEN(MP_TAC o SPEC `eta:real`) THEN STRIP_TAC THEN
  MP_TAC NS_T46A4T_NUMS THEN STRIP_TAC THEN
  MP_TAC NS_T46A4T_CSIG THEN STRIP_TAC THEN
  ABBREV_TAC `y = log x` THEN
  ABBREV_TAC `A1 = ns_l49r_A Md Pstar lam h (&1)` THEN
  ABBREV_TAC `A = ns_l49r_A Md Pstar lam h y` THEN
  ABBREV_TAC `f = ns_l49r_f eta` THEN
  ABBREV_TAC `Q = ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta` THEN ABBREV_TAC `N = ns_bp_Nm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta` THEN
  ABBREV_TAC `ux = x * ns_pX (ns_l49r_Un Md Pstar lam h) x eta` THEN
  SUBGOAL_THEN `!t. &0 < ns_l49r_A Md Pstar lam h t` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_l49r_A] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < A /\ &0 < A1` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "A1"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `exp(&1) <= x /\ x <= exp(ns_l49r_Td Md + &1) /\ &1 <= x` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `exp y = x` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46A4T_EXP_GE1 THEN UNDISCH_TAC `&1 <= y` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `(eta pow 2 + inv x) / &11` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_ARITH `&0 < &11`] THEN
      MATCH_MP_TAC REAL_LET_ADD THEN ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_INV_EQ];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_ps2m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta / ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta = N / ((A * f) * Q)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `(ns_l49r_Fn Md Pstar lam h)`; `(ns_l49r_Un Md Pstar lam h)`; `(ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h))`; `x:real`; `eta:real`] NS_T46A4T_W_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&1 / &2 <= ns_Lh h eta` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < Q` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `A pow 2 * x = A1 pow 2 * exp(&1)` ASSUME_TAC THENL
   [UNDISCH_TAC `exp y = x` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "A" THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `Pstar pow 2 <= exp(&1) * A1 pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `(Pstar * exp(--(&1 / &2))) pow 2 <= A1 pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN
    REWRITE_TAC[REAL_ARITH `&2 * --(&1 / &2) = --(&1)`; REAL_EXP_NEG] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `Pstar pow 2 = exp(&1) * (Pstar pow 2 * inv(exp(&1)))` SUBST1_TAC THENL
     [MP_TAC(SPEC `&1` REAL_EXP_POS_LT) THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= A pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `x <= Pstar pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(ns_l49r_Td Md + &1)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Pstar:real` THEN CONJ_TAC THENL
       [UNDISCH_TAC `exp(exp Md + &11) <= Pstar` THEN UNDISCH_TAC `exp Md + &10 = ns_l49r_Td Md` THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[REAL_ARITH `(e + &10) + &1 = e + &11`];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_2] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [UNDISCH_TAC `&0 < Pstar` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(exp Md + &11)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46A4T_EXP_GE1 THEN MP_TAC(SPEC `Md:real` REAL_EXP_POS_LE) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `x * &1 <= x * A pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Pstar pow 2` THEN
      CONJ_TAC THENL [UNDISCH_TAC `x <= Pstar pow 2` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `A pow 2 * x = A1 pow 2 * exp(&1)` THEN
      UNDISCH_TAC `Pstar pow 2 <= exp(&1) * A1 pow 2` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 < x /\ (x * &1 <= x * a ==> &1 <= a) ==> x * &1 <= x * a ==> &1 <= a`) THEN
      ASM_SIMP_TAC[REAL_LE_LMUL_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `min x (exp(ns_l49r_Td Md + &1)) = x` ASSUME_TAC THENL
   [REWRITE_TAC[real_min] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `eta:real`; `A:real`; `A1:real`; `Pstar:real`; `N:real`;
                `Q:real`; `f:real`; `ns_t46a4t_csig`; `Md:real`; `ux:real`] NS_T46A4C_DROP_ARITH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&1 <= y ==> abs ux * Md * y <= &4 * ns_t46a4t_csig * abs eta` THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `&1 <= x ==> abs(x * N) <= abs eta * (&50 + &310 * Pstar pow 2 +
                   (&12 * ns_t46a4t_csig + &37) * min x (exp(ns_l49r_Td Md + &1)) +
                   &310 * exp(&1) * A1 pow 2 * y)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SIMP_TAC[]);;

(* The cone on the window [e^-5, e^yps] with c0 = 2 lam, Bd = 3 + Bw.        *)
let NS_T46A4C_CONE_WINDOW = prove
 (`!Md Pstar lam h e.
     ns_t46a4t_ctx Md Pstar lam h e /\ ns_t46a4c_reg Md Pstar lam h
     ==> ns_l49r_cone h (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) (ns_l49r_xgood Md)
                      (exp(--(&5))) (exp(ns_l49r_yps Md lam))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_cone] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MAP_EVERY EXISTS_TAC [`&2 * lam`; `&3 + ns_t46a4c_Bw Md Pstar lam`] THEN
  SUBGOAL_THEN `&0 < lam /\ lam < &1 / &1000` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  CONJ_TAC THENL [UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_t46a4t_ctx Md Pstar lam h e /\ ns_t46a4c_reg Md Pstar lam h /\
     exp(--(&5)) <= x /\ x <= exp(ns_l49r_yps Md lam) /\ abs eta <= &1` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_SD_P1) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_SD_A) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_SD_BS) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_SD_W) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `eta:real`]
               NS_T46A4C_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `a = ns_profa (ns_l49r_Fn Md Pstar lam h) x eta` THEN ABBREV_TAC `bs = ns_profbs (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta` THEN
  ABBREV_TAC `p1 = ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta` THEN ABBREV_TAC `w = ns_bp_ps2m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta / p1` THEN
  ABBREV_TAC `y = log x` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NS_T46A4C_CONE_FROM_DATA THEN EXISTS_TAC `ns_t46a4c_Bw Md Pstar lam` THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `ns_l49r_Td Md + &3 <= y` ASSUME_TAC THENL
     [UNDISCH_TAC `ns_l49r_xgood Md <= x` THEN REWRITE_TAC[ns_l49r_xgood] THEN
      UNDISCH_TAC `exp y = x` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[REAL_EXP_MONO_LE];
      ALL_TAC] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `ns_l49r_Td Md + &3 <= y` THEN REAL_ARITH_TAC] THEN
  ASM_CASES_TAC `y <= &1` THENL
   [DISJ1_TAC THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `y <= ns_l49r_Td Md + &1` THENL
   [DISJ2_TAC THEN DISJ1_TAC THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(y <= &1)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN
  SUBGOAL_THEN `ns_l49r_Td Md + &1 <= y` ASSUME_TAC THENL
   [UNDISCH_TAC `~(y <= ns_l49r_Td Md + &1)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 <= a /\ a <= &2 + &2 * lam` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `bs = &0 /\ lam * w pow 2 <= &1 / &2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a - &2) * w pow 2 <= (&2 * lam) * w pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    UNDISCH_TAC `a <= &2 + &2 * lam` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `lam * w pow 2 <= &1 / &2` THEN REAL_ARITH_TAC]);;

let NS_T46L49R_CONE_A = prove
 (`ns_l49r_ev (\Md Pstar lam h.
     ns_l49r_cone h (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)
                  (ns_l49r_Un Md Pstar lam h) (ns_l49r_xgood Md)
                  (exp(--(&5))) (exp(ns_l49r_yps Md lam)))`,
  MP_TAC(MATCH_MP NS_T46A4T_EV_AND (CONJ NS_T46L49R_MOMENTS NS_T46A4C_REGIME)) THEN
  MATCH_MP_TAC NS_T46A4T_EV_MONO THEN REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46A4C_CONE_WINDOW THEN EXISTS_TAC `e:real` THEN
  ASM_REWRITE_TAC[ns_t46a4t_ctx] THEN
  UNDISCH_TAC `ns_t46a4c_reg Md Pstar lam h` THEN REWRITE_TAC[ns_t46a4c_reg] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `&1 <= Md` THEN REAL_ARITH_TAC;
    MP_TAC(SPEC `exp Md + &11` REAL_EXP_POS_LT) THEN
    UNDISCH_TAC `exp(exp Md + &11) <= Pstar` THEN REAL_ARITH_TAC]);;


