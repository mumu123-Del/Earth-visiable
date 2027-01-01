(* ========================================================================= *)
(* Unit ns_t46_a4b: NS_T46L49R_MOMENTS (Prop A.4 closed-form amplitudes and  *)
(* moment identities), built on ns_t46_a4b_pressure.ml (NS_T46L49R_PRESSURE  *)
(* and fragments f0-f17).  The regularity conjunct uses                      *)
(* NS_T46L49R_AMPREG_COND from the unit ns_t46_a4breg.ml.                    *)
(* ========================================================================= *)

needs "src/ns_t46_a4b_pressure.ml";;
needs "src/ns_t46_a4breg.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f17p: the pulse amplitude integrals P2, P1, P0 (continues f17,  *)
(* which is part of ns_t46_a4b_pressure.ml).                                 *)
(* ========================================================================= *)

(* The pulse amplitude integrals: lam P2 = Kb + O(al), P1 = O(ga / lam),      *)
(* 0 <= P0 = O(ga^2 / lam).                                                  *)
let NS_T46A4B_P_BOUNDS = prove
 (`!Md Pstar lam h.
     &0 < lam /\ lam < &1 / &1000 /\ abs(ns_a4b_al1 lam) + abs(ns_a4b_al2 lam) <= &1
     ==> abs(lam * ns_a4b_P2 lam - ns_a4b_Kb) <=
         &300 * (abs(ns_a4b_al1 lam) + abs(ns_a4b_al2 lam)) /\
         abs(ns_a4b_P1 Md Pstar lam h) <=
         &156 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) / lam /\
         &0 <= ns_a4b_P0 Md Pstar lam h /\
         ns_a4b_P0 Md Pstar lam h <=
         &13 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) pow 2 / lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `al = abs(ns_a4b_al1 lam) + abs(ns_a4b_al2 lam)` THEN
  ABBREV_TAC `ga = abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)` THEN
  SUBGOAL_THEN `&0 <= al /\ &0 <= ga` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al"; "ga"] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &13 / lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!t. abs(ns_l49r_b1 lam t) <= &1 /\ abs(ns_l49r_b2 lam t) <= &1`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_l49r_b1; ns_l49r_b2] THEN
    MP_TAC(SPECL [`&13 / lam - &3`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
    MP_TAC(SPECL [`&13 / lam - &1`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
    REWRITE_TAC[REAL_ARITH `&0 < &3 / &10`] THEN
    DISCH_THEN(MP_TAC o SPEC `t:real` o CONJUNCT2) THEN STRIP_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `t:real` o CONJUNCT2) THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. abs(ns_a4b_al1 lam * ns_l49r_b1 lam t + ns_a4b_al2 lam * ns_l49r_b2 lam t) <= al /\
                    abs(ns_a4b_R Md Pstar lam h t) <= ga`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `t:real`) THEN
    MAP_EVERY EXPAND_TAC ["al"; "ga"] THEN REWRITE_TAC[ns_a4b_R] THEN CONJ_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= a /\ abs y <= b ==> abs(x + y) <= a + b`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. &0 <= t ==> &0 <= exp(--(&2 * lam * t)) /\ exp(--(&2 * lam * t)) <= &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> --x <= &0`) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. abs(ns_l49r_R0(lam * t)) <= &11` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPEC `lam * t` NS_T46A4B_R0_BOUNDS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `ns_l49r_pint lam (\t. exp(--(&2 * lam * t)) * ns_l49r_R0(lam * t) pow 2) =
                  ns_a4b_Kb / lam` ASSUME_TAC THENL
     [REWRITE_TAC[ns_l49r_pint; ns_a4b_Kb] THEN
      MP_TAC(ISPECL [`\s. exp(--(&2 * s)) * ns_l49r_R0 s pow 2`; `&0`; `&13 / lam`; `lam:real`]
                    NS_T46A4B_SCALE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN NS_T46A4B_C_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_RZERO] THEN
      SUBGOAL_THEN `lam * &13 / lam = &13` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
      REWRITE_TAC[real_div; REAL_MUL_SYM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_a4b_P2 lam =
      ns_l49r_pint lam (\t. exp(--(&2 * lam * t)) * ns_l49r_R0(lam * t) pow 2) +
      ns_l49r_pint lam (\t. exp(--(&2 * lam * t)) *
                            (&2 * ns_l49r_R0(lam * t) *
                             (ns_a4b_al1 lam * ns_l49r_b1 lam t + ns_a4b_al2 lam * ns_l49r_b2 lam t) +
                             (ns_a4b_al1 lam * ns_l49r_b1 lam t + ns_a4b_al2 lam * ns_l49r_b2 lam t)
                             pow 2))` SUBST1_TAC THENL
     [REWRITE_TAC[ns_a4b_P2; ns_l49r_pint; ns_a4b_Q] THEN
      MP_TAC(ISPECL [`\t. exp(--(&2 * lam * t)) * ns_l49r_R0(lam * t) pow 2`;
                     `\t. exp(--(&2 * lam * t)) *
                          (&2 * ns_l49r_R0(lam * t) *
                           (ns_a4b_al1 lam * ns_l49r_b1 lam t + ns_a4b_al2 lam * ns_l49r_b2 lam t) +
                           (ns_a4b_al1 lam * ns_l49r_b1 lam t + ns_a4b_al2 lam * ns_l49r_b2 lam t)
                           pow 2)`; `&1`; `&1`; `&0`; `&13 / lam`] NS_T46A4B_INT_LIN2) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN REWRITE_TAC[ns_l49r_b1; ns_l49r_b2] THEN NS_T46A4B_C_TAC THEN
        SIMP_TAC[NS_T46A4B_C_BUMPC0; REAL_ARITH `&0 < &3 / &10`];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `abs(ns_l49r_pint lam (\t. exp(--(&2 * lam * t)) *
                            (&2 * ns_l49r_R0(lam * t) *
                             (ns_a4b_al1 lam * ns_l49r_b1 lam t + ns_a4b_al2 lam * ns_l49r_b2 lam t) +
                             (ns_a4b_al1 lam * ns_l49r_b1 lam t + ns_a4b_al2 lam * ns_l49r_b2 lam t)
                             pow 2))) <= (&23 * al) * (&13 / lam - &0)` ASSUME_TAC THENL
     [REWRITE_TAC[ns_l49r_pint] THEN MATCH_MP_TAC NS_T46A4B_INT_ABS THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
       [REWRITE_TAC[ns_l49r_b1; ns_l49r_b2] THEN NS_T46A4B_C_TAC THEN
        SIMP_TAC[NS_T46A4B_C_BUMPC0; REAL_ARITH `&0 < &3 / &10`];
        ALL_TAC] THEN
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `D = ns_a4b_al1 lam * ns_l49r_b1 lam t + ns_a4b_al2 lam * ns_l49r_b2 lam t` THEN
      ABBREV_TAC `r = ns_l49r_R0(lam * t)` THEN ABBREV_TAC `e = exp(--(&2 * lam * t))` THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
      SUBGOAL_THEN `abs(&2 * r * D + D pow 2) <= &23 * al` ASSUME_TAC THENL
       [SUBGOAL_THEN `abs(r * D) <= &11 * al /\ abs(D pow 2) <= al` STRIP_ASSUME_TAC THENL
         [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
            REWRITE_TAC[REAL_POW_2] THEN
            MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `al * al` THEN CONJ_TAC THENL
             [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
              GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
              MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]];
          ALL_TAC] THEN
        UNDISCH_TAC `abs(r * D) <= &11 * al` THEN UNDISCH_TAC `abs(D pow 2) <= al` THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `lam * (ns_a4b_Kb / lam + ns_l49r_pint lam (\t. exp(--(&2 * lam * t)) *
                            (&2 * ns_l49r_R0(lam * t) *
                             (ns_a4b_al1 lam * ns_l49r_b1 lam t + ns_a4b_al2 lam * ns_l49r_b2 lam t) +
                             (ns_a4b_al1 lam * ns_l49r_b1 lam t + ns_a4b_al2 lam * ns_l49r_b2 lam t)
                             pow 2))) - ns_a4b_Kb =
                  lam * ns_l49r_pint lam (\t. exp(--(&2 * lam * t)) *
                            (&2 * ns_l49r_R0(lam * t) *
                             (ns_a4b_al1 lam * ns_l49r_b1 lam t + ns_a4b_al2 lam * ns_l49r_b2 lam t) +
                             (ns_a4b_al1 lam * ns_l49r_b1 lam t + ns_a4b_al2 lam * ns_l49r_b2 lam t)
                             pow 2))` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs lam = lam` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `lam * (&23 * al) * (&13 / lam - &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `lam * (&23 * al) * (&13 / lam - &0) = &299 * al` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC];
    REWRITE_TAC[ns_a4b_P1; ns_l49r_pint] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&12 * ga) * (&13 / lam - &0)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_INT_ABS THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_QR) THEN
        STRIP_TAC THEN NS_T46A4B_C_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `abs(ns_a4b_Q lam t) <= &12` ASSUME_TAC THENL
       [REWRITE_TAC[ns_a4b_Q] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * (&12 * ga)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
         [REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS];
          MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
        REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD];
    REWRITE_TAC[ns_a4b_P0; ns_l49r_pint] THEN MATCH_MP_TAC NS_T46A4B_INT_POS THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_QR) THEN
      STRIP_TAC THEN NS_T46A4B_C_TAC;
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_POW_2]];
    REWRITE_TAC[ns_a4b_P0; ns_l49r_pint] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(ga pow 2) * (&13 / lam - &0)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_INT_UPPER THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_QR) THEN
        STRIP_TAC THEN NS_T46A4B_C_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
      REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD]]);;

(* ========================================================================= *)
(* Fragment f18: the energy Etot as an explicit polynomial in f, a1, a2:   *)
(* int_0^oo E^2 e^y = TX(th^2) f^2 + TX(th(1-th)) f + TX((1-th)^2/4)         *)
(*                  + 2 a1 XB(B1) + 2 a2 XB(B2) + a1^2 XB(B1^2) + a2^2 XB(B2^2). *)
(* ========================================================================= *)

let ns_a4b_TX = new_definition
 `ns_a4b_TX Md Pstar lam h (w:real->real) =
    real_integral {y | &0 <= y}
      (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 * w y * exp y)`;;

let ns_a4b_XB = new_definition
 `ns_a4b_XB Md Pstar lam h (B:real->real) =
    ns_l49r_wint Md lam (\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2 * B y * exp y)`;;

let NS_T46A4B_E2X_PIECES = prove
 (`!Md Pstar lam h eta.
     ns_a4b_B Md lam h
     ==> (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              ns_l49r_th Md lam y pow 2 * exp y) real_integrable_on {y | &0 <= y} /\
         (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              (ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) * exp y)
           real_integrable_on {y | &0 <= y} /\
         (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              ((&1 - ns_l49r_th Md lam y) pow 2 / &4) * exp y) real_integrable_on {y | &0 <= y} /\
         (!B. ns_a4b_C B /\ (!y. ns_l49r_yrel Md lam - &1 / &2 <= y ==> B y = &0)
              ==> (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * B y * exp y) real_integrable_on
                  {y | &0 <= y} /\
                  real_integral {y | &0 <= y}
                    (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * B y * exp y) =
                  real_integral (real_interval[&0,ns_l49r_yrel Md lam])
                    (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * B y * exp y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. ns_l49r_yend Md lam + &200 <= y ==> ns_l49r_th Md lam y = &0`
  ASSUME_TAC THENL [MESON_TAC[NS_T46A4A_TH_VALUES]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                       ns_l49r_th Md lam y pow 2 * exp y`; `ns_l49r_yend Md lam + &200`]
                 NS_T46A4B_HALF_COMPACT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      SIMP_TAC[]];
    MP_TAC(SPECL [`\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                       (ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) * exp y`;
                  `ns_l49r_yend Md lam + &200`] NS_T46A4B_HALF_COMPACT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      SIMP_TAC[]];
    MP_TAC(SPECL [`\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                       ((&1 - ns_l49r_th Md lam y) pow 2 / &4) * exp y`;
                  `ns_l49r_cex Md Pstar lam h pow 2`; `&2 * h`;
                  `ns_l49r_ytail Md lam h + &3`] NS_T46A4B_HALF_TAIL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `\x:real. &0`;
                    `\x:real. &0`; `y:real`; `eta:real`] NS_T46A4B_E_FAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      SUBGOAL_THEN `ns_l49r_th Md lam y = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN
      SUBGOAL_THEN `exp(&2 * --(&1 / &2 + h) * y) * exp y = exp(--((&2 * h) * y))` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_RING;
      SIMP_TAC[]];
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46A4B_HALF_COMPACT THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46A4B_C_POW THEN REWRITE_TAC[ns_l49r_E0; ns_l49r_Sh] THEN
        NS_T46A4B_C_TAC;
        MATCH_MP_TAC NS_T46A4B_C_MUL THEN ASM_REWRITE_TAC[ETA_AX; NS_T46A4B_C_EXP0]];
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(B:real->real) y = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]]);;

let NS_T46A4B_WINDOW2X = prove
 (`!Md Pstar lam h eta B.
     ns_a4b_B Md lam h /\ ns_a4b_C B /\
     (!y. y <= ns_l49r_yrel Md lam - &4 \/ ns_l49r_yrel Md lam - &1 / &2 <= y ==> B y = &0)
     ==> real_integral (real_interval[&0,ns_l49r_yrel Md lam])
           (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * B y * exp y) =
         ns_l49r_wint Md lam (\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2 * B y * exp y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_wint] THEN
  MP_TAC(ISPECL [`\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * (B:real->real) y * exp y`;
                 `&0`; `ns_l49r_yrel Md lam`; `ns_l49r_yrel Md lam - &4`; `ns_l49r_yrel Md lam`]
                NS_T46A4B_SUPPORT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THENL
     [MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46A4B_C_POW THEN REWRITE_TAC[ns_l49r_E0; ns_l49r_Sh] THEN
        NS_T46A4B_C_TAC;
        MATCH_MP_TAC NS_T46A4B_C_MUL THEN ASM_REWRITE_TAC[ETA_AX; NS_T46A4B_C_EXP0]];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(B:real->real) x = &0`
        (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; REAL_MUL_RZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(B:real->real) x = &0`
        (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; REAL_MUL_RZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`; `eta:real`]
               NS_T46A4B_WINDOW) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`; `&0`]
               NS_T46A4B_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

(* int_0^oo E^2 e^y as a polynomial in f, a1, a2.                             *)
let NS_T46A4B_ETOT_DECOMP = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) eta.
     ns_a4b_B Md lam h
     ==> real_integral {y | &0 <= y} (\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 * exp y) =
         ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) * ns_l49r_f eta pow 2 +
         ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
         ns_l49r_f eta +
         ns_a4b_TX Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4) +
         (&2 * a1 eta * ns_a4b_XB Md Pstar lam h (ns_l49r_B1 Md lam) +
          &2 * a2 eta * ns_a4b_XB Md Pstar lam h (ns_l49r_B2 Md lam) +
          a1 eta pow 2 * ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B1 Md lam y pow 2) +
          a2 eta pow 2 * ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B2 Md lam y pow 2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4A_BUMPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4b_C (ns_l49r_B1 Md lam) /\ ns_a4b_C (ns_l49r_B2 Md lam)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_l49r_B1 Md lam = ns_l49r_bumpc (ns_l49r_yrel Md lam - &3) (&3 / &10) /\
                  ns_l49r_B2 Md lam = ns_l49r_bumpc (ns_l49r_yrel Md lam - &1) (&3 / &10)`
    (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_B1; ns_l49r_B2]; ALL_TAC] THEN
    SIMP_TAC[NS_T46A4B_C_BUMPC0; REAL_ARITH `&0 < &3 / &10`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_E2X_PIECES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!B. ns_a4b_C B /\
        (!y. y <= ns_l49r_yrel Md lam - &4 \/ ns_l49r_yrel Md lam - &1 / &2 <= y ==> B y = &0)
        ==> (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * B y * exp y) real_integrable_on
              {y | &0 <= y} /\
            real_integral {y | &0 <= y} (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * B y * exp y) =
            ns_a4b_XB Md Pstar lam h B`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `B:real->real`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ns_a4b_XB] THEN MATCH_MP_TAC NS_T46A4B_WINDOW2X THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B1 Md lam y * exp y) real_integrable_on
      {y | &0 <= y} /\
    real_integral {y | &0 <= y}
      (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B1 Md lam y * exp y) =
    ns_a4b_XB Md Pstar lam h (ns_l49r_B1 Md lam) /\
    (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B2 Md lam y * exp y) real_integrable_on
      {y | &0 <= y} /\
    real_integral {y | &0 <= y}
      (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B2 Md lam y * exp y) =
    ns_a4b_XB Md Pstar lam h (ns_l49r_B2 Md lam) /\
    (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * (\y. ns_l49r_B1 Md lam y pow 2) y * exp y)
      real_integrable_on {y | &0 <= y} /\
    real_integral {y | &0 <= y}
      (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * (\y. ns_l49r_B1 Md lam y pow 2) y * exp y) =
    ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B1 Md lam y pow 2) /\
    (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * (\y. ns_l49r_B2 Md lam y pow 2) y * exp y)
      real_integrable_on {y | &0 <= y} /\
    real_integral {y | &0 <= y}
      (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * (\y. ns_l49r_B2 Md lam y pow 2) y * exp y) =
    ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B2 Md lam y pow 2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ns_l49r_B1 Md lam`);
      FIRST_X_ASSUM(MP_TAC o SPEC `ns_l49r_B1 Md lam`);
      FIRST_X_ASSUM(MP_TAC o SPEC `ns_l49r_B2 Md lam`);
      FIRST_X_ASSUM(MP_TAC o SPEC `ns_l49r_B2 Md lam`);
      FIRST_X_ASSUM(MP_TAC o SPEC `\y. ns_l49r_B1 Md lam y pow 2`);
      FIRST_X_ASSUM(MP_TAC o SPEC `\y. ns_l49r_B1 Md lam y pow 2`);
      FIRST_X_ASSUM(MP_TAC o SPEC `\y. ns_l49r_B2 Md lam y pow 2`);
      FIRST_X_ASSUM(MP_TAC o SPEC `\y. ns_l49r_B2 Md lam y pow 2`)] THEN
    (ANTS_TAC THENL
      [ASM_SIMP_TAC[NS_T46A4B_C_POW; ETA_AX] THEN
       TRY(MATCH_MP_TAC NS_T46A4B_C_POW THEN ASM_REWRITE_TAC[ETA_AX]) THEN
       REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
       CONV_TAC REAL_RAT_REDUCE_CONV;
       SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 * exp y) =
    (\y. ns_l49r_f eta pow 2 *
         (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              ns_l49r_th Md lam y pow 2 * exp y) y +
         ns_l49r_f eta *
         (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              (ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) * exp y) y +
         &1 * (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              ((&1 - ns_l49r_th Md lam y) pow 2 / &4) * exp y) y +
         (&2 * a1 eta) *
         (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B1 Md lam y * exp y) y +
         (&2 * a2 eta) *
         (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B2 Md lam y * exp y) y +
         (a1 eta pow 2) *
         (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * (\y. ns_l49r_B1 Md lam y pow 2) y * exp y) y +
         (a2 eta pow 2) *
         (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * (\y. ns_l49r_B2 Md lam y pow 2) y * exp y) y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real` THEN
    SUBGOAL_THEN `ns_l49r_B1 Md lam y * ns_l49r_B2 Md lam y = &0` MP_TAC THENL
     [ASM_CASES_TAC `ns_l49r_B1 Md lam y = &0` THEN ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO];
      ALL_TAC] THEN
    REWRITE_TAC[ns_l49r_Et; ns_l49r_E0; ns_l49r_Sh] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) NS_T46A4B_INT_LIN7 (lhand w))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ETA_AX]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[ETA_AX; ns_a4b_TX] THEN NS_T46A4B_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f19: bounds for the energy pieces TX(w) and XB(B).  The         *)
(* exterior (y >= yrel) is controlled by the release lag rint: A^2 e^y =    *)
(* Wrel exp(2 rint(t) - 2t), t = y - yrel, with rint(t) <= min(t, 2) on the *)
(* exterior transition, and A^2 e^y decays at rate 2h on the final hold.    *)
(* ========================================================================= *)

let ns_a4b_Wr = new_definition
 `ns_a4b_Wr Md Pstar lam h =
    ns_l49r_A Md Pstar lam h (ns_l49r_yrel Md lam) pow 2 * exp(ns_l49r_yrel Md lam)`;;

(* LA on the exterior in terms of rint.                                     *)
let NS_T46A4B_EXT_LA = prove
 (`!Md lam h y.
     ns_a4b_B Md lam h /\ ns_l49r_yrel Md lam <= y
     ==> ns_l49r_LA Md lam h y =
         ns_l49r_LA Md lam h (ns_l49r_yrel Md lam) +
         ns_l49r_rint lam h (y - ns_l49r_yrel Md lam) - &3 / &2 * (y - ns_l49r_yrel Md lam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `ns_l49r_yrel Md lam`; `y:real`]
               NS_T46A4B_LA_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ARITH `a + b = a + c - d <=> b = c - d`] THEN
  MP_TAC(ISPECL [`\y. ns_l49r_l0 Md lam h y - &1 / &2`; `&0`; `y - ns_l49r_yrel Md lam`;
                 `ns_l49r_yrel Md lam`] NS_T46A4B_TRANSLATE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; NS_T46A4B_C_TAC];
    REWRITE_TAC[REAL_ADD_LID; REAL_SUB_ADD]] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN `&0 <= y - ns_l49r_yrel Md lam` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_T46A4B_RINT_ALT; REAL_ARITH `(a + b) - b = a:real`] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN ASM_SIMP_TAC[NS_T46A4B_L0_RS]);;

let NS_T46A4B_EXT_A2 = prove
 (`!Md Pstar lam h y.
     ns_a4b_B Md lam h /\ ns_l49r_yrel Md lam <= y
     ==> ns_l49r_A Md Pstar lam h y pow 2 * exp y =
         ns_a4b_Wr Md Pstar lam h *
         exp(&2 * ns_l49r_rint lam h (y - ns_l49r_yrel Md lam) - &2 * (y - ns_l49r_yrel Md lam))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_a4b_Wr; ns_l49r_A; REAL_POW_MUL; GSYM REAL_EXP_N] THEN
  ASM_SIMP_TAC[NS_T46A4B_EXT_LA] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* rint(t) <= t and rint(t) <= 2 on the exterior transition.                 *)
let NS_T46A4B_RINT_LE = prove
 (`!lam h t. &0 < h /\ h < lam /\ lam < &1 /\ &0 < ns_l49r_Tl h /\ &0 <= t
             ==> ns_l49r_rint lam h t <= t /\
                 (t <= &2 + ns_l49r_Tl h ==> ns_l49r_rint lam h t <= &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_C_RS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s. &1 + ns_l49r_rs lam h s <= &1` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPECL [`lam:real`; `h:real`; `s:real`] NS_T46A4B_RS_PIECES) THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `s <= &1 + ns_l49r_Tl h` THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. &0 <= a /\ a <= b
                      ==> real_integral (real_interval[a,b]) (\s. &1 + ns_l49r_rs lam h s) <= b - a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\s. &1 + ns_l49r_rs lam h s`; `a:real`; `b:real`; `&1`] NS_T46A4B_INT_UPPER) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_rint lam h t <= t` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_rint] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `t:real`]) THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`lam:real`; `h:real`; `&1`] NS_T46A4B_RINT_HOLD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_rint lam h (&1) <= &1` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_rint] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `&1`]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `t <= &1` THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `t <= &1 + ns_l49r_Tl h` THENL
   [MP_TAC(SPECL [`lam:real`; `h:real`; `t:real`] NS_T46A4B_RINT_HOLD) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `h:real`; `&1 + ns_l49r_Tl h`] NS_T46A4B_RINT_HOLD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_l49r_rint lam h t =
                ns_l49r_rint lam h (&1 + ns_l49r_Tl h) +
                real_integral (real_interval[&1 + ns_l49r_Tl h,t]) (\s. &1 + ns_l49r_rs lam h s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_l49r_rint] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN
    ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&1 + ns_l49r_Tl h`; `t:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN ASM_REAL_ARITH_TAC);;

(* A^2 e^y on the exterior transition and at its end.                        *)
let NS_T46A4B_EXT_BOUNDS = prove
 (`!Md Pstar lam h y.
     ns_a4b_B Md lam h
     ==> (ns_l49r_yrel Md lam <= y /\ y <= ns_l49r_yrel Md lam + &1
          ==> ns_l49r_A Md Pstar lam h y pow 2 * exp y <= ns_a4b_Wr Md Pstar lam h) /\
         (ns_l49r_yrel Md lam + &1 <= y /\ y <= ns_l49r_yre Md lam h
          ==> ns_l49r_A Md Pstar lam h y pow 2 * exp y <=
              (ns_a4b_Wr Md Pstar lam h * exp(&4)) * exp(--(&2 * (y - ns_l49r_yrel Md lam)))) /\
         ns_l49r_A Md Pstar lam h (ns_l49r_yre Md lam h) pow 2 * exp(ns_l49r_yre Md lam h) <=
         ns_a4b_Wr Md Pstar lam h * exp(--(&2 * ns_l49r_Tl h))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  SUBGOAL_THEN `&0 <= ns_a4b_Wr Md Pstar lam h` ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4b_Wr] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [STRIP_TAC THEN ASM_SIMP_TAC[NS_T46A4B_EXT_A2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN
    MP_TAC(SPECL [`lam:real`; `h:real`; `y - ns_l49r_yrel Md lam`] NS_T46A4B_RINT_LE) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    STRIP_TAC THEN ASM_SIMP_TAC[NS_T46A4B_EXT_A2; REAL_ARITH `a <= b - &1 ==> a <= b`] THEN
    SUBGOAL_THEN `ns_l49r_yrel Md lam <= y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46A4B_EXT_A2] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MP_TAC(SPECL [`lam:real`; `h:real`; `y - ns_l49r_yrel Md lam`] NS_T46A4B_RINT_LE) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_l49r_yrel Md lam <= ns_l49r_yre Md lam h` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46A4B_EXT_A2] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `ns_l49r_yre Md lam h - ns_l49r_yrel Md lam = &2 + ns_l49r_Tl h` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`lam:real`; `h:real`; `&2 + ns_l49r_Tl h`] NS_T46A4B_RINT_LE) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC]);;

(* Wrel <= W e^(-26) and the hold form of A^2 e^y.                          *)
let NS_T46A4B_WR_LE = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h
     ==> (!y. ns_l49r_Td Md + &2 <= y /\ y <= ns_l49r_yrel Md lam
              ==> ns_l49r_A Md Pstar lam h y pow 2 * exp y =
                  ns_l49r_cpatch Md Pstar lam h pow 2 * exp(--(&2 * lam) * y)) /\
         ns_a4b_W Md Pstar lam h =
         ns_l49r_cpatch Md Pstar lam h pow 2 * exp(--(&2 * lam) * ns_l49r_yps Md lam) /\
         ns_a4b_Wr Md Pstar lam h <= ns_a4b_W Md Pstar lam h * exp(--(&26))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  SUBGOAL_THEN `!y. ns_l49r_Td Md + &2 <= y /\ y <= ns_l49r_yrel Md lam
                    ==> ns_l49r_A Md Pstar lam h y pow 2 * exp y =
                        ns_l49r_cpatch Md Pstar lam h pow 2 * exp(--(&2 * lam) * y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_A_HOLD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N; GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_a4b_W Md Pstar lam h =
                ns_l49r_cpatch Md Pstar lam h pow 2 * exp(--(&2 * lam) * ns_l49r_yps Md lam)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4b_W] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_a4b_Wr] THEN
  SUBGOAL_THEN `ns_l49r_A Md Pstar lam h (ns_l49r_yrel Md lam) pow 2 * exp(ns_l49r_yrel Md lam) =
                ns_l49r_cpatch Md Pstar lam h pow 2 * exp(--(&2 * lam) * ns_l49r_yrel Md lam)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `&26 <= &2 * lam * (ns_l49r_yrel Md lam - ns_l49r_yps Md lam)` MP_TAC THENL
   [SUBGOAL_THEN `&13 / lam <= ns_l49r_yrel Md lam - ns_l49r_yps Md lam` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* The leading energy piece: W (1 - e^-26)/(2 lam) <= TX(th^2) <=            *)
(* T2 Pstar^2 e^(6 T2/5) + W e^(2 lam Tw)/(2 lam), T2 = Td + 2.               *)
let NS_T46A4B_TX2_BOUNDS = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> ns_a4b_W Md Pstar lam h * (&1 - exp(--(&26))) / (&2 * lam) <=
         ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) /\
         ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) <=
         (ns_l49r_Td Md + &2) * Pstar pow 2 * exp(&6 / &5 * (ns_l49r_Td Md + &2)) +
         (ns_a4b_W Md Pstar lam h * exp(&2 * lam * ns_l49r_Tw lam)) / (&2 * lam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_WR_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_T7_GE4) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `g = \y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                      ns_l49r_th Md lam y pow 2 * exp y` THEN
  SUBGOAL_THEN `ns_a4b_C g` ASSUME_TAC THENL [EXPAND_TAC "g" THEN NS_T46A4B_C_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) =
                real_integral (real_interval[&0,ns_l49r_yend Md lam + &200]) g` SUBST1_TAC THENL
   [REWRITE_TAC[ns_a4b_TX] THEN EXPAND_TAC "g" THEN
    MP_TAC(SPECL [`\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                       ns_l49r_th Md lam y pow 2 * exp y`; `ns_l49r_yend Md lam + &200`]
                 NS_T46A4B_HALF_COMPACT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ns_l49r_th Md lam y = &0` SUBST1_TAC THENL
       [ASM_MESON_TAC[NS_T46A4A_TH_VALUES]; REAL_ARITH_TAC];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y <= ns_l49r_yrel Md lam ==> ns_l49r_Tm Md lam h y = &1` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`; `&0`] NS_T46A4B_SH_TM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. &0 <= y /\ y <= ns_l49r_yrel Md lam
                    ==> &0 <= g y /\ g y <= ns_l49r_A Md Pstar lam h y pow 2 * exp y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_l49r_Tm Md lam h y = &1` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_MUL_RID] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE];
      REWRITE_TAC[REAL_ARITH `a * t * e = (a * e) * t`] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE];
        MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `cp = ns_l49r_cpatch Md Pstar lam h` THEN
  ABBREV_TAC `T2 = ns_l49r_Td Md + &2` THEN
  ABBREV_TAC `ys = ns_l49r_yps Md lam` THEN
  ABBREV_TAC `ye = ns_l49r_yend Md lam` THEN
  ABBREV_TAC `Y = ns_l49r_yrel Md lam` THEN
  SUBGOAL_THEN `&0 < T2 /\ T2 <= ys /\ ys <= ye /\ ye + &200 <= Y`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(--(&2 * lam) = &0) /\ &0 < &2 * lam` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`g:real->real`; `&0`; `ys:real`; `ye:real`; `ye + &200`] NS_T46A4B_SPLIT3C) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `&0 <= real_integral (real_interval[&0,ys]) g /\
                  &0 <= real_integral (real_interval[ye,ye + &200]) g` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN (MATCH_MP_TAC NS_T46A4B_INT_POS THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);
      ALL_TAC] THEN
    SUBGOAL_THEN `real_integral (real_interval[ys,ye]) g =
                  cp pow 2 * (exp(--(&2 * lam) * ye) - exp(--(&2 * lam) * ys)) / --(&2 * lam)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `!y. ys <= y /\ y <= ye ==> g y = cp pow 2 * exp(--(&2 * lam) * y)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `ns_l49r_Tm Md lam h y = &1 /\ ns_l49r_th Md lam y = &1`
        (fun th -> REWRITE_TAC[th]) THENL
         [CONJ_TAC THENL
           [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
            MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
            ASM_SIMP_TAC[]];
          ALL_TAC] THEN
        REWRITE_TAC[REAL_MUL_RID; REAL_POW_ONE; REAL_MUL_LID] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46A4B_INT_EXP_LE; MATCH_MP_TAC NS_T46A4B_INT_EXP_GE] THEN
      ASM_SIMP_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `exp(--(&2 * lam) * ye) = exp(--(&2 * lam) * ys) * exp(--(&26))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `ys + &13 / lam = ye` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b /\ &0 <= x /\ &0 <= y ==> a <= x + b + y`) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real->real`; `&0`; `ye + &200`; `T2:real`] REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE] THEN ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`g:real->real`; `&0`; `T2:real`; `Pstar pow 2 * exp(&6 / &5 * T2)`]
                  NS_T46A4B_INT_UPPER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN X_GEN_TAC `y:real` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:real`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `ns_l49r_A Md Pstar lam h y pow 2 * exp y` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_LA_BOUNDS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_A_POS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(Pstar * exp(y / &10)) pow 2 * exp y` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N; GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_MONO_LE] THEN
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_SUB_RZERO] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `cp pow 2 * (exp(--(&2 * lam) * (ye + &200)) - exp(--(&2 * lam) * T2)) /
                --(&2 * lam)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_INT_EXP_LE THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `y:real` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:real`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `ns_l49r_A Md Pstar lam h y pow 2 * exp y` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `cp pow 2 * exp(--(&2 * lam) * T2) =
                  (cp pow 2 * exp(--(&2 * lam) * ys)) * exp(&2 * lam * ns_l49r_Tw lam)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `ys = T2 + ns_l49r_Tw lam` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= cp pow 2 * exp(--(&2 * lam) * (ye + &200))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `cp pow 2 * (exp(--(&2 * lam) * (ye + &200)) - exp(--(&2 * lam) * T2)) /
                  --(&2 * lam) =
                  (cp pow 2 * exp(--(&2 * lam) * T2) - cp pow 2 * exp(--(&2 * lam) * (ye + &200))) /
                  (&2 * lam)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ONCE_REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC] THEN
    UNDISCH_TAC `&0 <= cp pow 2 * exp(--(&2 * lam) * (ye + &200))` THEN
    UNDISCH_TAC `cp pow 2 * exp(--(&2 * lam) * T2) =
                 (cp pow 2 * exp(--(&2 * lam) * ys)) * exp(&2 * lam * ns_l49r_Tw lam)` THEN
    UNDISCH_TAC `ns_a4b_W Md Pstar lam h = cp pow 2 * exp(--(&2 * lam) * ys)` THEN
    REAL_ARITH_TAC]);;

(* The pointwise bound for the mixed piece on [yend, yend + 200].             *)
let NS_T46A4B_TX1_PTWISE = prove
 (`!Md Pstar lam h y.
     ns_a4b_B Md lam h /\ &0 < Pstar /\ ns_l49r_yend Md lam <= y /\ y <= ns_l49r_yend Md lam + &200
     ==> (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
         (ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) * exp y <=
         ns_a4b_W Md Pstar lam h * exp(--(&26)) / &4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_WR_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_T7_GE4) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_l49r_Tm Md lam h y = &1` SUBST1_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`; `&0`] NS_T46A4B_SH_TM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_RID] THEN
  SUBGOAL_THEN `ns_l49r_A Md Pstar lam h y pow 2 * exp y =
                ns_l49r_cpatch Md Pstar lam h pow 2 * exp(--(&2 * lam) * y)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_cpatch Md Pstar lam h pow 2 * exp(--(&2 * lam) * y) <=
                ns_a4b_W Md Pstar lam h * exp(--(&26))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `&26 <= &2 * lam * (y - ns_l49r_yps Md lam)` MP_TAC THENL
     [SUBGOAL_THEN `&13 / lam <= y - ns_l49r_yps Md lam` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y) /\
                ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y) <= &1 / &4` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `ns_l49r_th Md lam y - &1 / &2` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_A Md Pstar lam h y pow 2 *
                (ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) * exp y =
                (ns_l49r_A Md Pstar lam h y pow 2 * exp y) *
                (ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y))` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `ns_l49r_A Md Pstar lam h y pow 2 * exp y =
               ns_l49r_cpatch Md Pstar lam h pow 2 * exp(--(&2 * lam) * y)` THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(ns_a4b_W Md Pstar lam h * exp(--(&26))) * (&1 / &4)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE];
    REAL_ARITH_TAC]);;

(* The mixed piece: 0 <= TX(th (1 - th)) <= 50 W e^-26.                       *)
let NS_T46A4B_TX1_BOUNDS = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> &0 <= ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) /\
         ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) <=
         &50 * ns_a4b_W Md Pstar lam h * exp(--(&26))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_T7_GE4) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `g = \y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                      (ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) * exp y` THEN
  SUBGOAL_THEN `ns_a4b_C g` ASSUME_TAC THENL [EXPAND_TAC "g" THEN NS_T46A4B_C_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!y. &0 <= (g:real->real) y` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) =
                real_integral (real_interval[ns_l49r_yend Md lam,ns_l49r_yend Md lam + &200]) g`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_a4b_TX] THEN EXPAND_TAC "g" THEN
    MP_TAC(SPECL [`\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                       (ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) * exp y`;
                  `ns_l49r_yend Md lam + &200`] NS_T46A4B_HALF_COMPACT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ns_l49r_th Md lam y = &0` SUBST1_TAC THENL
       [ASM_MESON_TAC[NS_T46A4A_TH_VALUES]; REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                        (ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) * exp y`;
                   `&0`; `ns_l49r_yend Md lam + &200`; `ns_l49r_yend Md lam`]
                  REAL_INTEGRAL_COMBINE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46A4B_C_INTEGRABLE THEN NS_T46A4B_C_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC(REAL_ARITH `x = &0 ==> x + y = y`) THEN
    MATCH_MP_TAC NS_T46A4B_INT_ZERO THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_l49r_th Md lam x = &1` SUBST1_TAC THENL
     [ASM_MESON_TAC[NS_T46A4A_TH_VALUES]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC NS_T46A4B_INT_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real->real`; `ns_l49r_yend Md lam`; `ns_l49r_yend Md lam + &200`;
                 `ns_a4b_W Md Pstar lam h * exp(--(&26)) / &4`] NS_T46A4B_INT_UPPER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46A4B_TX1_PTWISE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_ARITH `(a + &200) - a = &200`] THEN REAL_ARITH_TAC]);;

let NS_T46A4B_H8 = prove
 (`!h. &0 < h ==> exp(--(&2 * ns_l49r_Tl h)) = h pow 8`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_Tl] THEN ASM_SIMP_TAC[LOG_INV] THEN
  SUBGOAL_THEN `--(&2 * &4 * --log h) = &8 * log h` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG]]);;

(* A^2 e^y <= W e^-26 after the pulse (until the release).                  *)
let NS_T46A4B_A2E_LATE = prove
 (`!Md Pstar lam h y.
     ns_a4b_B Md lam h /\ &0 < Pstar /\ ns_l49r_yend Md lam <= y /\ y <= ns_l49r_yrel Md lam
     ==> &0 <= ns_l49r_A Md Pstar lam h y pow 2 * exp y /\
         ns_l49r_A Md Pstar lam h y pow 2 * exp y <= ns_a4b_W Md Pstar lam h * exp(--(&26))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE]; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_WR_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_A Md Pstar lam h y pow 2 * exp y =
                ns_l49r_cpatch Md Pstar lam h pow 2 * exp(--(&2 * lam) * y)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `ns_a4b_W Md Pstar lam h =
               ns_l49r_cpatch Md Pstar lam h pow 2 * exp(--(&2 * lam) * ns_l49r_yps Md lam)` THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `&26 <= &2 * lam * (y - ns_l49r_yps Md lam)` MP_TAC THENL
   [SUBGOAL_THEN `&13 / lam <= y - ns_l49r_yps Md lam` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* The outer piece on [yend, yrel].                                           *)
let NS_T46A4B_TX0_P1 = prove
 (`!Md Pstar lam h y.
     ns_a4b_B Md lam h /\ &0 < Pstar /\ ns_l49r_yend Md lam <= y /\ y <= ns_l49r_yrel Md lam
     ==> (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
         ((&1 - ns_l49r_th Md lam y) pow 2 / &4) * exp y <=
         ns_a4b_W Md Pstar lam h * exp(--(&26)) / &4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_T7_GE4) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_l49r_Tm Md lam h y = &1` SUBST1_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`; `&0`] NS_T46A4B_SH_TM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_A2E_LATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&1 - ns_l49r_th Md lam y) pow 2 <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(ns_l49r_A Md Pstar lam h y * &1) pow 2 * ((&1 - ns_l49r_th Md lam y) pow 2 / &4) *
                exp y =
                (ns_l49r_A Md Pstar lam h y pow 2 * exp y) * ((&1 - ns_l49r_th Md lam y) pow 2 / &4)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(ns_a4b_W Md Pstar lam h * exp(--(&26))) * (&1 / &4)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
                    ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

(* The outer piece on the exterior transition and the final hold.          *)
let NS_T46A4B_TX0_P234 = prove
 (`!Md Pstar lam h y.
     ns_a4b_B Md lam h /\ &0 < Pstar /\ ns_l49r_yrel Md lam <= y
     ==> (y <= ns_l49r_yrel Md lam + &1
          ==> (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              ((&1 - ns_l49r_th Md lam y) pow 2 / &4) * exp y <= ns_a4b_Wr Md Pstar lam h / &4) /\
         (ns_l49r_yrel Md lam + &1 <= y /\ y <= ns_l49r_yre Md lam h
          ==> (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              ((&1 - ns_l49r_th Md lam y) pow 2 / &4) * exp y <=
              (ns_a4b_Wr Md Pstar lam h * exp(&4) / &4 * exp(&2 * ns_l49r_yrel Md lam)) *
              exp(--(&2) * y)) /\
         (ns_l49r_yre Md lam h <= y
          ==> (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              ((&1 - ns_l49r_th Md lam y) pow 2 / &4) * exp y <=
              (ns_l49r_A Md Pstar lam h (ns_l49r_yre Md lam h) pow 2 * exp(ns_l49r_yre Md lam h) *
               exp(&2 * h * ns_l49r_yre Md lam h)) * exp(--(&2 * h) * y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_T7_GE4) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_l49r_th Md lam y = &0` SUBST1_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`; `&0`] NS_T46A4B_SH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_EXT_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                ((&1 - &0) pow 2 / &4) * exp y =
                (ns_l49r_A Md Pstar lam h y pow 2 * exp y) * (ns_l49r_Tm Md lam h y pow 2 / &4)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_l49r_A Md Pstar lam h y pow 2 * exp y` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `ns_l49r_Tm Md lam h y = &1` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ns_l49r_yrel Md lam <= y /\ y <= ns_l49r_yrel Md lam + &1
                 ==> ns_l49r_A Md Pstar lam h y pow 2 * exp y <= ns_a4b_Wr Md Pstar lam h` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `ns_l49r_Tm Md lam h y = &1` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ns_l49r_yrel Md lam + &1 <= y /\ y <= ns_l49r_yre Md lam h
                 ==> ns_l49r_A Md Pstar lam h y pow 2 * exp y <=
                     (ns_a4b_Wr Md Pstar lam h * exp(&4)) *
                     exp(--(&2 * (y - ns_l49r_yrel Md lam)))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `exp(--(&2 * (y - ns_l49r_yrel Md lam))) =
                  exp(&2 * ns_l49r_yrel Md lam) * exp(--(&2) * y)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_A_TAIL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_l49r_A Md Pstar lam h y pow 2 * exp y =
                  (ns_l49r_A Md Pstar lam h (ns_l49r_yre Md lam h) pow 2 * exp(ns_l49r_yre Md lam h) *
                   exp(&2 * h * ns_l49r_yre Md lam h)) * exp(--(&2 * h) * y)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN
      SUBGOAL_THEN `exp(&2 * --(&1 / &2 + h) * (y - ns_l49r_yre Md lam h)) * exp y =
                    exp(ns_l49r_yre Md lam h) * exp(&2 * h * ns_l49r_yre Md lam h) *
                    exp(--(&2 * h) * y)` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_l49r_Tm Md lam h y pow 2 / &4 <= &1` ASSUME_TAC THENL
     [MP_TAC(SPEC `h:real` NS_T46A4B_RHO_FACTS) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `ns_l49r_Tm Md lam h y <= &2` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&1 - ns_l49r_rho h)` THEN
        ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `&2 = inv(&1 / &2)` SUBST1_TAC THENL
         [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `ns_l49r_Tm Md lam h y pow 2 <= &2 pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `ns_l49r_A Md Pstar lam h y pow 2 * exp y`)) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

(* The outer piece: 0 <= TX((1 - th)^2/4) <= W e^-26 (53 + 8 log(1/lam)).    *)
let NS_T46A4B_TX0_BOUNDS = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> &0 <= ns_a4b_TX Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4) /\
         ns_a4b_TX Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4) <=
         (ns_a4b_W Md Pstar lam h * exp(--(&26))) * (&53 + &8 * log(inv lam))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_T7_GE4) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `g = \y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                      ((&1 - ns_l49r_th Md lam y) pow 2 / &4) * exp y` THEN
  SUBGOAL_THEN `ns_a4b_C g` ASSUME_TAC THENL [EXPAND_TAC "g" THEN NS_T46A4B_C_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!y. &0 <= (g:real->real) y` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `b = ns_l49r_ytail Md lam h + &3` THEN
  SUBGOAL_THEN `ns_a4b_TX Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4) =
                real_integral (real_interval[&0,b]) g +
                ns_l49r_cex Md Pstar lam h pow 2 * exp(--((&2 * h) * b)) / (&2 * h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_a4b_TX] THEN EXPAND_TAC "g" THEN
    MP_TAC(SPECL [`\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                       ((&1 - ns_l49r_th Md lam y) pow 2 / &4) * exp y`;
                  `ns_l49r_cex Md Pstar lam h pow 2`; `&2 * h`; `b:real`] NS_T46A4B_HALF_TAIL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `\x:real. &0`;
                    `\x:real. &0`; `y:real`; `&0`] NS_T46A4B_E_FAR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      SUBGOAL_THEN `ns_l49r_th Md lam y = &0` SUBST1_TAC THENL
       [MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN
      SUBGOAL_THEN `exp(&2 * --(&1 / &2 + h) * y) * exp y = exp(--((&2 * h) * y))` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_RING;
      SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `Y = ns_l49r_yrel Md lam` THEN
  ABBREV_TAC `ye = ns_l49r_yend Md lam` THEN
  ABBREV_TAC `yr = ns_l49r_yre Md lam h` THEN
  ABBREV_TAC `Wr = ns_a4b_Wr Md Pstar lam h` THEN
  ABBREV_TAC `Wre = ns_l49r_A Md Pstar lam h yr pow 2 * exp yr` THEN
  ABBREV_TAC `Q = ns_a4b_W Md Pstar lam h * exp(--(&26))` THEN
  SUBGOAL_THEN `&0 <= ye /\ ye <= Y /\ Y + &1 <= yr /\ yr <= b /\ Y - ye = &200 + &30 * log(inv lam)`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Wr /\ Wr <= Q /\ Wre <= Wr * h pow 8 /\ &0 <= Wre` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_WR_LE) THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Y:real`] NS_T46A4B_EXT_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_T46A4B_H8] THEN REPEAT STRIP_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [EXPAND_TAC "Wr" THEN REWRITE_TAC[ns_a4b_Wr] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE];
      EXPAND_TAC "Wre" THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,ye]) g = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_ZERO THEN REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_l49r_th Md lam x = &1` SUBST1_TAC THENL
     [MP_TAC(SPECL [`Md:real`; `lam:real`; `x:real`] NS_T46A4A_TH_VALUES) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[ye,Y]) g <= (Q / &4) * (Y - ye)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_UPPER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN EXPAND_TAC "g" THEN EXPAND_TAC "Q" THEN
    REWRITE_TAC[REAL_ARITH `(a * b) / &4 = a * b / &4`] THEN
    MATCH_MP_TAC NS_T46A4B_TX0_P1 THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[Y,Y + &1]) g <= (Wr / &4) * ((Y + &1) - Y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_UPPER THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN EXPAND_TAC "g" THEN EXPAND_TAC "Wr" THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_TX0_P234) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[Y + &1,yr]) g <=
                (Wr * exp(&4) / &4 * exp(&2 * Y)) *
                (exp(--(&2) * yr) - exp(--(&2) * (Y + &1))) / --(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_EXP_LE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN EXPAND_TAC "g" THEN EXPAND_TAC "Wr" THEN
    EXPAND_TAC "Y" THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_TX0_P234) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. yr <= y ==> (g:real->real) y <= (Wre * exp(&2 * h * yr)) * exp(--(&2 * h) * y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN EXPAND_TAC "Wre" THEN EXPAND_TAC "yr" THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_TX0_P234) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[yr,b]) g <=
                (Wre * exp(&2 * h * yr)) * (exp(--(&2 * h) * b) - exp(--(&2 * h) * yr)) / --(&2 * h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_EXP_LE THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_cex Md Pstar lam h pow 2 * exp(--((&2 * h) * b)) <=
                (Wre * exp(&2 * h * yr)) * exp(--(&2 * h) * b)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(g:real->real) b` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `\x:real. &0`;
                    `\x:real. &0`; `b:real`; `&0`] NS_T46A4B_E_FAR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      SUBGOAL_THEN `ns_l49r_th Md lam b = &0` SUBST1_TAC THENL
       [MP_TAC(SPECL [`Md:real`; `lam:real`; `b:real`] NS_T46A4A_TH_VALUES) THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN
      SUBGOAL_THEN `exp(&2 * --(&1 / &2 + h) * b) * exp b = exp(--((&2 * h) * b))` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_RING;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < h /\ h <= &1` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(Wr * exp(&4) / &4 * exp(&2 * Y)) *
                (exp(--(&2) * yr) - exp(--(&2) * (Y + &1))) / --(&2) <= &2 * Wr` ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(&2 * Y) * exp(--(&2) * (Y + &1)) = exp(--(&2)) /\
                  &0 <= exp(&2 * Y) * exp(--(&2) * yr) /\
                  exp(&4) * exp(--(&2)) = exp(&1) pow 2` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD; GSYM REAL_EXP_N; REAL_EXP_POS_LE] THEN
      CONJ_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `exp(&1) pow 2 <= &16` ASSUME_TAC THENL
     [SUBGOAL_THEN `&16 = &4 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_EXP_POS_LE; NS_T46A4B_EXP1_LE4];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= Wr * exp(&4) * exp(&2 * Y) * exp(--(&2) * yr) /\
                  Wr * exp(&4) * exp(--(&2)) <= Wr * &16` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
        REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    UNDISCH_TAC `exp(&2 * Y) * exp(--(&2) * (Y + &1)) = exp(--(&2))` THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`exp(&2 * Y)`,`u1:real`) THEN SPEC_TAC(`exp(--(&2) * yr)`,`u2:real`) THEN
    SPEC_TAC(`exp(--(&2) * (Y + &1))`,`u3:real`) THEN SPEC_TAC(`exp(--(&2))`,`u4:real`) THEN
    SPEC_TAC(`exp(&4)`,`u5:real`) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(Wr * u5 / &4 * u1) * (u2 - u3) / --(&2) =
                  (Wr * u5 * (u1 * u3)) / &8 - (Wr * u5 * u1 * u2) / &8` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Wre * exp(&2 * h * yr)) * (exp(--(&2 * h) * b) - exp(--(&2 * h) * yr)) / --(&2 * h) +
                ns_l49r_cex Md Pstar lam h pow 2 * exp(--((&2 * h) * b)) / (&2 * h) <= Wr`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(&2 * h * yr) * exp(--(&2 * h) * yr) = &1` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_ARITH `&2 * h * y + --(&2 * h) * y = &0`; REAL_EXP_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(Wre:real) / h <= Wr` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `Wr * h pow 8` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `h pow 1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_MONO_INV THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
        ARITH_TAC;
        REWRITE_TAC[REAL_POW_1; REAL_LE_REFL]];
      ALL_TAC] THEN
    UNDISCH_TAC `ns_l49r_cex Md Pstar lam h pow 2 * exp(--((&2 * h) * b)) <=
                 (Wre * exp(&2 * h * yr)) * exp(--(&2 * h) * b)` THEN
    UNDISCH_TAC `exp(&2 * h * yr) * exp(--(&2 * h) * yr) = &1` THEN
    UNDISCH_TAC `(Wre:real) / h <= Wr` THEN UNDISCH_TAC `&0 <= (Wre:real)` THEN UNDISCH_TAC `&0 < h` THEN
    SUBGOAL_THEN `&0 <= exp(&2 * h * yr) * exp(--(&2 * h) * b)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE]; ALL_TAC] THEN
    SPEC_TAC(`exp(--((&2 * h) * b))`,`eb:real`) THEN
    SPEC_TAC(`ns_l49r_cex Md Pstar lam h pow 2`,`c2:real`) THEN
    SPEC_TAC(`exp(&2 * h * yr)`,`v1:real`) THEN SPEC_TAC(`exp(--(&2 * h) * b)`,`v2:real`) THEN
    SPEC_TAC(`exp(--(&2 * h) * yr)`,`v3:real`) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(Wre * v1) * (v2 - v3) / --(&2 * h) + c2 * eb / (&2 * h) =
                  (Wre * (v1 * v3) - Wre * (v1 * v2) + c2 * eb) / (&2 * h)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < h ==> &0 < &2 * h`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Wre:real` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(c2:real) * eb <= Wre * v1 * v2` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_MUL_ASSOC]; ALL_TAC] THEN
      REAL_ARITH_TAC;
      UNDISCH_TAC `(Wre:real) / h <= Wr` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      SUBGOAL_THEN `&0 <= Wr * h` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,b]) g =
                real_integral (real_interval[&0,ye]) g + real_integral (real_interval[ye,Y]) g +
                real_integral (real_interval[Y,b]) g /\
                real_integral (real_interval[Y,b]) g =
                real_integral (real_interval[Y,Y + &1]) g + real_integral (real_interval[Y + &1,yr]) g +
                real_integral (real_interval[yr,b]) g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4B_SPLIT3C THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= real_integral (real_interval[&0,b]) g /\
                &0 <= ns_l49r_cex Md Pstar lam h pow 2 * exp(--((&2 * h) * b)) / (&2 * h)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_INT_POS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Q * (log(inv lam) - &1 / &2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `real_integral (real_interval[&0,b]) g =
               real_integral (real_interval[&0,ye]) g + real_integral (real_interval[ye,Y]) g +
               real_integral (real_interval[Y,b]) g` THEN
  UNDISCH_TAC `real_integral (real_interval[Y,b]) g =
               real_integral (real_interval[Y,Y + &1]) g + real_integral (real_interval[Y + &1,yr]) g +
               real_integral (real_interval[yr,b]) g` THEN
  UNDISCH_TAC `real_integral (real_interval[&0,ye]) g = &0` THEN
  UNDISCH_TAC `real_integral (real_interval[ye,Y]) g <= (Q / &4) * (Y - ye)` THEN
  UNDISCH_TAC `real_integral (real_interval[Y,Y + &1]) g <= (Wr / &4) * ((Y + &1) - Y)` THEN
  UNDISCH_TAC `real_integral (real_interval[Y + &1,yr]) g <=
               (Wr * exp(&4) / &4 * exp(&2 * Y)) *
               (exp(--(&2) * yr) - exp(--(&2) * (Y + &1))) / --(&2)` THEN
  UNDISCH_TAC `(Wr * exp(&4) / &4 * exp(&2 * Y)) *
               (exp(--(&2) * yr) - exp(--(&2) * (Y + &1))) / --(&2) <= &2 * Wr` THEN
  UNDISCH_TAC `real_integral (real_interval[yr,b]) g <=
               (Wre * exp(&2 * h * yr)) * (exp(--(&2 * h) * b) - exp(--(&2 * h) * yr)) / --(&2 * h)` THEN
  UNDISCH_TAC `(Wre * exp(&2 * h * yr)) * (exp(--(&2 * h) * b) - exp(--(&2 * h) * yr)) / --(&2 * h) +
               ns_l49r_cex Md Pstar lam h pow 2 * exp(--((&2 * h) * b)) / (&2 * h) <= Wr` THEN
  UNDISCH_TAC `Y - ye = &200 + &30 * log(inv lam)` THEN
  UNDISCH_TAC `(Wr:real) <= Q` THEN UNDISCH_TAC `&0 <= Q * (log(inv lam) - &1 / &2)` THEN
  NS_T46A4B_GEN_INTEGRALS_TAC THEN
  SPEC_TAC(`(Wr * exp(&4) / &4 * exp(&2 * Y)) *
            (exp(--(&2) * yr) - exp(--(&2) * (Y + &1))) / --(&2)`,`k1:real`) THEN
  SPEC_TAC(`(Wre * exp(&2 * h * yr)) * (exp(--(&2 * h) * b) - exp(--(&2 * h) * yr)) / --(&2 * h)`,
           `k2:real`) THEN
  SPEC_TAC(`ns_l49r_cex Md Pstar lam h pow 2 * exp(--((&2 * h) * b)) / (&2 * h)`,`k3:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(Q / &4) * (Y - ye) = Q * (&50 + &15 / &2 * log(inv lam))` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* The bump energies: 0 <= XB(B) <= 2 Wrel for 0 <= B <= 1.                  *)
let NS_T46A4B_XB_BOUNDS = prove
 (`!Md Pstar lam h (B:real->real).
     ns_a4b_B Md lam h /\ &0 < Pstar /\ ns_a4b_C B /\ (!y. &0 <= B y /\ B y <= &1)
     ==> &0 <= ns_a4b_XB Md Pstar lam h B /\
         ns_a4b_XB Md Pstar lam h B <= &2 * ns_a4b_Wr Md Pstar lam h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. ns_l49r_yrel Md lam - &4 <= y /\ y <= ns_l49r_yrel Md lam
                    ==> ns_l49r_E0 Md Pstar lam h y (&0) pow 2 * exp y =
                        ns_a4b_Wr Md Pstar lam h / &4 *
                        exp(--(&2 * lam) * (y - ns_l49r_yrel Md lam))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`; `&0`]
                 NS_T46A4B_WINDOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_ER_ALT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ns_a4b_Wr; REAL_POW_MUL; REAL_POW_DIV; GSYM REAL_EXP_N] THEN
    SUBGOAL_THEN `exp(&2 * --(&1 / &2 + lam) * (y - ns_l49r_yrel Md lam)) * exp y =
                  exp(ns_l49r_yrel Md lam) * exp(--(&2 * lam) * (y - ns_l49r_yrel Md lam))`
    MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_a4b_Wr Md Pstar lam h` ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4b_Wr] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_a4b_C (\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2 * B y * exp y)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_C_POW THEN REWRITE_TAC[ns_l49r_E0; ns_l49r_Sh] THEN NS_T46A4B_C_TAC;
      MATCH_MP_TAC NS_T46A4B_C_MUL THEN ASM_REWRITE_TAC[ETA_AX; NS_T46A4B_C_EXP0]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_a4b_XB; ns_l49r_wint] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_POS THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2 * B y * exp y`;
                 `ns_l49r_yrel Md lam - &4`; `ns_l49r_yrel Md lam`;
                 `ns_a4b_Wr Md Pstar lam h / &2`] NS_T46A4B_INT_UPPER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_l49r_E0 Md Pstar lam h y (&0) pow 2 * B y * exp y =
                  (ns_l49r_E0 Md Pstar lam h y (&0) pow 2 * exp y) * B y` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `exp(--(&2 * lam) * (y - ns_l49r_yrel Md lam)) <= &2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&1 / &2)` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_EXP_MONO_LE] THEN
        SUBGOAL_THEN `--(&2 * lam) * (y - ns_l49r_yrel Md lam) <= &8 * lam` MP_TAC THENL
         [REWRITE_TAC[REAL_ARITH `--(&2 * l) * (y - Y) = &2 * l * (Y - y)`] THEN
          MATCH_MP_TAC(REAL_ARITH `x <= &2 * l * &4 ==> x <= &8 * l`) THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        MP_TAC(SPEC `&1 / &2` REAL_EXP_BOUND_LEMMA) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (B:real->real) y /\ B y <= &1` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(ns_a4b_Wr Md Pstar lam h / &4 * &2) * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f20: the amplitude Amp in normalized form.  With u = W f^2,      *)
(* G2 = u P2, G1 = u mu P1, G0 = u g0, so Amp = (-mu P1 + sqrt((mu P1)^2 -   *)
(* P2 g0)) / P2 with g0 explicit in p = 1 + eta^2 and the angular a_i.       *)
(* ========================================================================= *)

let ns_a4b_bumps = new_definition
 `ns_a4b_bumps Md Pstar lam h eta =
    &2 * ns_l49r_a1 Md Pstar lam h eta * ns_a4b_XB Md Pstar lam h (ns_l49r_B1 Md lam) +
    &2 * ns_l49r_a2 Md Pstar lam h eta * ns_a4b_XB Md Pstar lam h (ns_l49r_B2 Md lam) +
    ns_l49r_a1 Md Pstar lam h eta pow 2 * ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B1 Md lam y pow 2) +
    ns_l49r_a2 Md Pstar lam h eta pow 2 * ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B2 Md lam y pow 2)`;;

let ns_a4b_g0 = new_definition
 `ns_a4b_g0 Md Pstar lam h eta =
    (eta * (&1 + eta pow 2)) pow 2 * ns_a4b_P0 Md Pstar lam h +
    (eta pow 2 * (&1 + eta pow 2) pow 2 * ns_l49r_K2 Md -
     (&5 / &6 * Pstar pow 2 + ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) +
      ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
      (&1 + eta pow 2) +
      ns_a4b_TX Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4) * (&1 + eta pow 2) pow 2 +
      (&1 + eta pow 2) pow 2 * ns_a4b_bumps Md Pstar lam h eta) / &2) / ns_a4b_W Md Pstar lam h`;;

let NS_T46A4B_W_POS = prove
 (`!Md Pstar lam h. ns_a4b_B Md lam h /\ &0 < Pstar ==> &0 < ns_a4b_W Md Pstar lam h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4b_W] THEN MATCH_MP_TAC REAL_LT_MUL THEN
  REWRITE_TAC[REAL_EXP_POS_LT] THEN MATCH_MP_TAC REAL_POW_LT THEN
  ASM_SIMP_TAC[NS_T46A4B_A_POS]);;

let NS_T46A4B_ETOT_FORM = prove
 (`!Md Pstar lam h eta.
     ns_a4b_B Md lam h
     ==> ns_l49r_Etot Md Pstar lam h eta =
         (&5 / &6 * Pstar pow 2 + ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)) *
         ns_l49r_f eta pow 2 +
         ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
         ns_l49r_f eta +
         ns_a4b_TX Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4) +
         ns_a4b_bumps Md Pstar lam h eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_Etot; ns_l49r_E; ns_a4b_bumps] THEN
  ASM_SIMP_TAC[NS_T46A4B_ETOT_DECOMP] THEN REAL_ARITH_TAC);;

let NS_T46A4B_G0_NORM = prove
 (`!Md Pstar lam h eta.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> ns_l49r_G0 Md Pstar lam h eta =
         ns_a4b_W Md Pstar lam h * ns_l49r_f eta pow 2 * ns_a4b_g0 Md Pstar lam h eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_W_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[NS_T46A4B_G_FORMS; ns_a4b_g0] THEN ASM_SIMP_TAC[NS_T46A4B_ETOT_FORM] THEN
  REWRITE_TAC[ns_l49r_f] THEN
  SUBGOAL_THEN `~(&1 + eta pow 2 = &0)` MP_TAC THENL
   [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&0 < ns_a4b_W Md Pstar lam h` THEN
  NS_T46A4B_GEN_INTEGRALS_TAC THEN
  SPEC_TAC(`ns_a4b_W Md Pstar lam h`,`w:real`) THEN
  SPEC_TAC(`ns_a4b_bumps Md Pstar lam h eta`,`bu:real`) THEN
  SPEC_TAC(`ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)`,`t2:real`) THEN
  SPEC_TAC(`ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y))`,
           `t1:real`) THEN
  SPEC_TAC(`ns_a4b_TX Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4)`,`t0:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(w = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(&1 + eta pow 2 = &0)` THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  CONV_TAC REAL_FIELD);;

let NS_T46A4B_AMP_NORM = prove
 (`!Md Pstar lam h eta.
     ns_a4b_B Md lam h /\ &0 < Pstar /\ &0 < ns_a4b_P2 lam
     ==> ns_l49r_Amp Md Pstar lam h eta =
         (--((eta * (&1 + eta pow 2)) * ns_a4b_P1 Md Pstar lam h) +
          sqrt(((eta * (&1 + eta pow 2)) * ns_a4b_P1 Md Pstar lam h) pow 2 -
               ns_a4b_P2 lam * ns_a4b_g0 Md Pstar lam h eta)) / ns_a4b_P2 lam`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_W_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_l49r_Amp] THEN ASM_SIMP_TAC[NS_T46A4B_G0_NORM] THEN
  REWRITE_TAC[NS_T46A4B_G_FORMS] THEN
  ABBREV_TAC `u = ns_a4b_W Md Pstar lam h * ns_l49r_f eta pow 2` THEN
  SUBGOAL_THEN `&0 < u` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[NS_T46A4B_F_BOUNDS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_a4b_W Md Pstar lam h * ns_l49r_f eta pow 2 * ns_a4b_P2 lam = u * ns_a4b_P2 lam /\
                ns_a4b_W Md Pstar lam h * ns_l49r_f eta pow 2 * (eta * (&1 + eta pow 2)) *
                ns_a4b_P1 Md Pstar lam h = u * ((eta * (&1 + eta pow 2)) * ns_a4b_P1 Md Pstar lam h) /\
                ns_a4b_W Md Pstar lam h * ns_l49r_f eta pow 2 * ns_a4b_g0 Md Pstar lam h eta =
                u * ns_a4b_g0 Md Pstar lam h eta`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "u" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `g1 = (eta * (&1 + eta pow 2)) * ns_a4b_P1 Md Pstar lam h` THEN
  ABBREV_TAC `g0 = ns_a4b_g0 Md Pstar lam h eta` THEN
  ABBREV_TAC `c = ns_a4b_P2 lam` THEN
  SUBGOAL_THEN `(u * g1) pow 2 - (u * c) * (u * g0) = u pow 2 * (g1 pow 2 - c * g0)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SQRT_MUL] THEN ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `~(u = &0) /\ ~(c = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_T46A4B_K2_POS = prove
 (`!Md. &0 < Md ==> &16 <= ns_l49r_K2 Md`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_K2] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &16 <= &16 + x`) THEN
  MATCH_MP_TAC NS_T46A4B_INT_POS THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_C_POW THEN ASM_SIMP_TAC[NS_T46A4B_C_K0; ETA_AX];
      REWRITE_TAC[NS_T46A4B_C_EXP0; ETA_AX]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE]]);;

(* The bump energy is small: |bumps| <= 6 (|a1| + |a2|) Wrel when |a_i| <= 1. *)
let NS_T46A4B_BUMPS_BOUND = prove
 (`!Md Pstar lam h eta.
     ns_a4b_B Md lam h /\ &0 < Pstar /\
     abs(ns_l49r_a1 Md Pstar lam h eta) <= &1 /\ abs(ns_l49r_a2 Md Pstar lam h eta) <= &1
     ==> abs(ns_a4b_bumps Md Pstar lam h eta) <=
         &6 * (abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta)) *
         ns_a4b_Wr Md Pstar lam h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4A_BUMPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4b_C (ns_l49r_B1 Md lam) /\ ns_a4b_C (ns_l49r_B2 Md lam)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_l49r_B1 Md lam = ns_l49r_bumpc (ns_l49r_yrel Md lam - &3) (&3 / &10) /\
                  ns_l49r_B2 Md lam = ns_l49r_bumpc (ns_l49r_yrel Md lam - &1) (&3 / &10)`
    (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_B1; ns_l49r_B2]; ALL_TAC] THEN
    SIMP_TAC[NS_T46A4B_C_BUMPC0; REAL_ARITH `&0 < &3 / &10`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_B1 Md lam`]
                NS_T46A4B_XB_BOUNDS) THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_B2 Md lam`]
                NS_T46A4B_XB_BOUNDS) THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `\y. ns_l49r_B1 Md lam y pow 2`]
                NS_T46A4B_XB_BOUNDS) THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `\y. ns_l49r_B2 Md lam y pow 2`]
                NS_T46A4B_XB_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NS_T46A4B_C_POW; ETA_AX; REAL_POW_LE; REAL_POW_1_LE] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4b_bumps] THEN
  ABBREV_TAC `a = ns_l49r_a1 Md Pstar lam h eta` THEN
  ABBREV_TAC `b = ns_l49r_a2 Md Pstar lam h eta` THEN
  ABBREV_TAC `Wr = ns_a4b_Wr Md Pstar lam h` THEN
  ABBREV_TAC `x1 = ns_a4b_XB Md Pstar lam h (ns_l49r_B1 Md lam)` THEN
  ABBREV_TAC `x2 = ns_a4b_XB Md Pstar lam h (ns_l49r_B2 Md lam)` THEN
  ABBREV_TAC `y1 = ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B1 Md lam y pow 2)` THEN
  ABBREV_TAC `y2 = ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B2 Md lam y pow 2)` THEN
  SUBGOAL_THEN `abs(a * x1) <= abs a * (&2 * Wr) /\ abs(b * x2) <= abs b * (&2 * Wr) /\
                abs(a pow 2 * y1) <= abs a * (&2 * Wr) /\ abs(b pow 2 * y2) <= abs b * (&2 * Wr)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    TRY(CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC]) THEN
    TRY(CONJ_TAC THENL
         [REWRITE_TAC[REAL_POW_2] THEN
          MATCH_MP_TAC(REAL_ARITH `u * u <= u * &1 ==> u * u <= u`) THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
          ALL_TAC]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC);;

(* Arithmetic core of the bounds on lam g0 for |eta| < 2.                     *)
let NS_T46A4B_G0_ARITH = prove
 (`!lam W P K2 P0 t2 t1 t0 bu eta L T2E ETw e26 aa ga.
     &0 < lam /\ &0 < W /\ P pow 2 <= &2 * W /\ &0 <= K2 /\
     &0 <= lam * P0 /\ lam * P0 <= &13 * ga pow 2 /\
     W * (&1 - e26) / (&2 * lam) <= t2 /\ t2 <= T2E * P pow 2 + (W * ETw) / (&2 * lam) /\
     &0 <= t1 /\ t1 <= &50 * W * e26 /\ &0 <= t0 /\ t0 <= (W * e26) * (&53 + &8 * L) /\
     abs bu <= &6 * aa * W /\ &0 <= aa /\ abs eta < &2 /\ &0 <= e26 /\ &0 <= T2E /\ &0 <= L
     ==> (&1 - e26) / &4 - &75 * lam * aa - &100 * lam * K2 / W - &1300 * ga pow 2 <=
         --(lam * ((eta * (&1 + eta pow 2)) pow 2 * P0 +
                   (eta pow 2 * (&1 + eta pow 2) pow 2 * K2 -
                    (&5 / &6 * P pow 2 + t2 + t1 * (&1 + eta pow 2) + t0 * (&1 + eta pow 2) pow 2 +
                     (&1 + eta pow 2) pow 2 * bu) / &2) / W)) /\
         --(lam * ((eta * (&1 + eta pow 2)) pow 2 * P0 +
                   (eta pow 2 * (&1 + eta pow 2) pow 2 * K2 -
                    (&5 / &6 * P pow 2 + t2 + t1 * (&1 + eta pow 2) + t0 * (&1 + eta pow 2) pow 2 +
                     (&1 + eta pow 2) pow 2 * bu) / &2) / W)) <=
         &5 / &6 * lam + lam * T2E + ETw / &4 + &125 * lam * e26 +
         &25 / &2 * lam * e26 * (&53 + &8 * L) + &75 * lam * aa`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `p = &1 + eta pow 2` THEN
  SUBGOAL_THEN `&1 <= p /\ p <= &5 /\ eta pow 2 <= &4 /\ &0 <= eta pow 2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    SUBGOAL_THEN `eta pow 2 <= &4` (fun th -> MP_TAC th THEN MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN
                                           REAL_ARITH_TAC) THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    SUBGOAL_THEN `&4 = &2 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p pow 2 <= &25 /\ &0 <= p pow 2 /\ eta pow 2 * p pow 2 <= &100 /\
                &0 <= eta pow 2 * p pow 2` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `p pow 2 <= &5 pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= &4 * &25 ==> x <= &100`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(eta * p) pow 2 = eta pow 2 * p pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL]; ALL_TAC] THEN
  ABBREV_TAC `m = eta pow 2 * p pow 2` THEN
  SUBGOAL_THEN
   `--(lam * (m * P0 + (eta pow 2 * p pow 2 * K2 -
                        (&5 / &6 * P pow 2 + t2 + t1 * p + t0 * p pow 2 + p pow 2 * bu) / &2) /
             W)) =
    --(m * (lam * P0)) - &100 * lam * (m / &100) * K2 / W +
    &5 / &12 * lam * P pow 2 / W + lam * t2 / (&2 * W) + p * (lam * t1 / (&2 * W)) +
    p pow 2 * (lam * t0 / (&2 * W)) + p pow 2 * (lam * bu / (&2 * W))` SUBST1_TAC THENL
   [UNDISCH_TAC `eta pow 2 * p pow 2 = m` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `&0 < W` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= m * (lam * P0) /\ m * (lam * P0) <= &1300 * ga pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &100 * (&13 * g) ==> x <= &1300 * g`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &100 * lam * (m / &100) * K2 / W /\
                &100 * lam * (m / &100) * K2 / W <= &100 * lam * K2 / W` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= lam * K2 / W` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&100 * l * (m / &100) * k / w = m * (l * k / w)`;
                REAL_ARITH `&100 * l * k / w = &100 * (l * k / w)`] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &5 / &12 * lam * P pow 2 / W /\ &5 / &12 * lam * P pow 2 / W <= &5 / &6 * lam`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(ASM_REAL_ARITH_TAC) THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `a * b * c / d = (a * b * c) / d`] THEN
    MATCH_MP_TAC(REAL_ARITH `lam * P2 <= lam * (&2 * W) ==> &5 / &12 * lam * P2 <= (&5 / &6 * lam) * W`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - e26) / &4 <= lam * t2 / (&2 * W) /\
                lam * t2 / (&2 * W) <= lam * T2E + ETw / &4` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &2 * W /\ &0 < &2 * lam` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `lam * ((W * (&1 - e26) / (&2 * lam)) / (&2 * W))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `&0 < W` THEN
        CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_DIV2_EQ]];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `lam * ((T2E * P pow 2 + (W * ETw) / (&2 * lam)) / (&2 * W))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_DIV2_EQ]; ALL_TAC] THEN
      SUBGOAL_THEN `lam * ((T2E * P pow 2 + (W * ETw) / (&2 * lam)) / (&2 * W)) =
                    (lam * T2E) * (P pow 2 / (&2 * W)) + ETw / &4` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `&0 < W` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y ==> x + z <= y + z`) THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= t1 / (&2 * W) /\ t1 / (&2 * W) <= &25 * e26 /\
                &0 <= t0 / (&2 * W) /\ t0 / (&2 * W) <= e26 * (&53 + &8 * L) / &2 /\
                abs(bu / (&2 * W)) <= &3 * aa` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &2 * W` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ; REAL_ABS_DIV;
                 REAL_ARITH `&0 < x ==> abs x = x`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= p * (lam * t1 / (&2 * W)) /\ p * (lam * t1 / (&2 * W)) <= &125 * lam * e26 /\
                &0 <= p pow 2 * (lam * t0 / (&2 * W)) /\
                p pow 2 * (lam * t0 / (&2 * W)) <= &25 / &2 * lam * e26 * (&53 + &8 * L) /\
                abs(p pow 2 * (lam * bu / (&2 * W))) <= &75 * lam * aa` STRIP_ASSUME_TAC THENL
   [ABBREV_TAC `q1 = t1 / (&2 * W)` THEN ABBREV_TAC `q0 = t0 / (&2 * W)` THEN
    ABBREV_TAC `qb = bu / (&2 * W)` THEN
    SUBGOAL_THEN `lam * q1 <= lam * (&25 * e26) /\ lam * q0 <= lam * (e26 * (&53 + &8 * L) / &2) /\
                  abs(lam * qb) <= lam * (&3 * aa) /\ &0 <= lam * q1 /\ &0 <= lam * q0`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN
      SUBGOAL_THEN `abs lam = lam` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LE_LMUL) THEN
      TRY(MATCH_MP_TAC REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&5 * (lam * (&25 * e26))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&25 * (lam * (e26 * (&53 + &8 * L) / &2))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      REWRITE_TAC[REAL_ABS_MUL] THEN
      SUBGOAL_THEN `abs(p pow 2) = p pow 2 /\ abs lam = lam` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&25 * (lam * (&3 * aa))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

(* Two-sided bounds of -lam g0 on |eta| < 2 in the regime.                    *)
let NS_T46A4B_G0_BOUNDS = prove
 (`!Md Pstar lam h eta.
     ns_a4b_B Md lam h /\ &0 < Pstar /\
     Pstar pow 2 <= &2 * ns_a4b_W Md Pstar lam h /\
     abs(ns_a4b_al1 lam) + abs(ns_a4b_al2 lam) <= &1 /\
     abs(ns_l49r_a1 Md Pstar lam h eta) <= &1 /\ abs(ns_l49r_a2 Md Pstar lam h eta) <= &1 /\
     abs eta < &2
     ==> (&1 - exp(--(&26))) / &4 -
         &75 * lam * (abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta)) -
         &100 * lam * ns_l49r_K2 Md / ns_a4b_W Md Pstar lam h -
         &1300 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) pow 2 <=
         --(lam * ns_a4b_g0 Md Pstar lam h eta) /\
         --(lam * ns_a4b_g0 Md Pstar lam h eta) <=
         &5 / &6 * lam +
         lam * ((ns_l49r_Td Md + &2) * exp(&6 / &5 * (ns_l49r_Td Md + &2))) +
         exp(&2 * lam * ns_l49r_Tw lam) / &4 + &125 * lam * exp(--(&26)) +
         &25 / &2 * lam * exp(--(&26)) * (&53 + &8 * log(inv lam)) +
         &75 * lam * (abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_W_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_P_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_TX2_BOUNDS) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_TX1_BOUNDS) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_TX0_BOUNDS) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_BUMPS_BOUND) THEN
  SUBGOAL_THEN `ns_a4b_Wr Md Pstar lam h <= ns_a4b_W Md Pstar lam h * exp(--(&26))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_WR_LE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `Md:real` NS_T46A4B_K2_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ns_a4b_g0] THEN
  MATCH_MP_TAC NS_T46A4B_G0_ARITH THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `lam * (&13 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) pow 2 /
                       lam)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD];
    UNDISCH_TAC `ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) <=
                 (ns_l49r_Td Md + &2) * Pstar pow 2 * exp(&6 / &5 * (ns_l49r_Td Md + &2)) +
                 (ns_a4b_W Md Pstar lam h * exp(&2 * lam * ns_l49r_Tw lam)) / (&2 * lam)` THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&6 * (abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta)) *
                ns_a4b_Wr Md Pstar lam h` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `ns_a4b_W Md Pstar lam h * exp(--(&26))` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    REWRITE_TAC[REAL_EXP_POS_LE];
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* The amplitude range on |eta| < 2 under explicit smallness hypotheses.     *)
let NS_T46A4B_AMP_RANGE = prove
 (`!Md Pstar lam h eta.
     ns_a4b_B Md lam h /\ &0 < Pstar /\ Pstar pow 2 <= &2 * ns_a4b_W Md Pstar lam h /\
     &300 * (abs(ns_a4b_al1 lam) + abs(ns_a4b_al2 lam)) <= &1 / &1000 /\
     &1560 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) <= &1 / &1000 /\
     &75 * lam * (abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta)) <=
     &1 / &1000 /\
     abs(ns_l49r_a1 Md Pstar lam h eta) <= &1 /\ abs(ns_l49r_a2 Md Pstar lam h eta) <= &1 /\
     &100 * lam * ns_l49r_K2 Md / ns_a4b_W Md Pstar lam h <= &1 / &1000 /\
     &5 / &6 * lam + lam * ((ns_l49r_Td Md + &2) * exp(&6 / &5 * (ns_l49r_Td Md + &2))) +
     &125 * lam * exp(--(&26)) + &25 / &2 * lam * exp(--(&26)) * (&53 + &8 * log(inv lam)) <=
     &1 / &100 /\
     exp(&2 * lam * ns_l49r_Tw lam) <= &21 / &20 /\
     abs eta < &2
     ==> &0 < ns_a4b_P2 lam /\ ns_a4b_g0 Md Pstar lam h eta < &0 /\
         &0 < ((eta * (&1 + eta pow 2)) * ns_a4b_P1 Md Pstar lam h) pow 2 -
              ns_a4b_P2 lam * ns_a4b_g0 Md Pstar lam h eta /\
         &9 / &10 <= ns_l49r_Amp Md Pstar lam h eta /\ ns_l49r_Amp Md Pstar lam h eta <= &6 / &5 /\
         sqrt(((eta * (&1 + eta pow 2)) * ns_a4b_P1 Md Pstar lam h) pow 2 -
              ns_a4b_P2 lam * ns_a4b_g0 Md Pstar lam h eta) =
         ns_a4b_P2 lam * ns_l49r_Amp Md Pstar lam h eta +
         (eta * (&1 + eta pow 2)) * ns_a4b_P1 Md Pstar lam h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC NS_T46A4B_KB_BOUNDS THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(ns_a4b_al1 lam) + abs(ns_a4b_al2 lam) <= &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_P_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_G0_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `exp(--(&26)) <= &1 / &27` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_NEG] THEN SUBGOAL_THEN `&1 / &27 = inv(&27)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `&26` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `ga = abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)` THEN
  SUBGOAL_THEN `&0 <= ga /\ &1300 * ga pow 2 <= &1 / &1000` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "ga" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ga <= &1 / &1560000` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1300 * (&1 / &1560000) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  ABBREV_TAC `mu = eta * (&1 + eta pow 2)` THEN
  SUBGOAL_THEN `abs mu <= &10` ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs(&1 + eta pow 2) <= &5` ASSUME_TAC THENL
     [SUBGOAL_THEN `eta pow 2 <= &4` MP_TAC THENL
       [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
        SUBGOAL_THEN `&4 = &2 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &2 * &5 ==> x <= &10`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `g1 = mu * ns_a4b_P1 Md Pstar lam h` THEN
  SUBGOAL_THEN `abs(lam * g1) <= &1560 * ga` ASSUME_TAC THENL
   [EXPAND_TAC "g1" THEN
    SUBGOAL_THEN `lam * mu * ns_a4b_P1 Md Pstar lam h = mu * (lam * ns_a4b_P1 Md Pstar lam h)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs lam * abs(ns_a4b_P1 Md Pstar lam h) <= &156 * ga` ASSUME_TAC THENL
     [SUBGOAL_THEN `abs lam = lam` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `abs(ns_a4b_P1 Md Pstar lam h) <= &156 * ga / lam` THEN
      REWRITE_TAC[REAL_ARITH `&156 * ga / lam = (&156 * ga) / lam`] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &10 * (&156 * ga) ==> x <= &1560 * ga`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  ABBREV_TAC `c = ns_a4b_P2 lam` THEN ABBREV_TAC `g0 = ns_a4b_g0 Md Pstar lam h eta` THEN
  SUBGOAL_THEN `&23 / &100 - &1 / &1000 <= lam * c /\ lam * c <= &1 / &4 + &1 / &1000`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < lam * c` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_POS_LT] THEN ASM_REAL_ARITH_TAC ORELSE
    (DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `~(c <= &0) ==> &0 < c`) THEN DISCH_TAC THEN
     SUBGOAL_THEN `lam * c <= lam * &0` MP_TAC THENL
      [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN `&2377 / &10000 <= --(lam * g0) /\ --(lam * g0) <= &2735 / &10000` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(lam * g1) <= &1 / &1000` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `g0 < &0 /\
                c * (&9 / &10) pow 2 + &2 * (&9 / &10) * g1 <= --g0 /\
                --g0 <= c * (&6 / &5) pow 2 + &2 * (&6 / &5) * g1 /\
                &0 <= c * (&6 / &5) + g1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `lam * g0 < lam * &0 /\
                  lam * (c * (&9 / &10) pow 2 + &2 * (&9 / &10) * g1) <= lam * --g0 /\
                  lam * --g0 <= lam * (c * (&6 / &5) pow 2 + &2 * (&6 / &5) * g1) /\
                  lam * &0 <= lam * (c * (&6 / &5) + g1)` MP_TAC THENL
     [REWRITE_TAC[REAL_MUL_RZERO] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_LMUL_EQ; REAL_LE_LMUL_EQ]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:real`; `g1:real`; `g0:real`; `&9 / &10`; `&6 / &5`; `&0`; `&0`]
               NS_T46A4B_POS_ROOT_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_l49r_Amp Md Pstar lam h eta = (--g1 + sqrt(g1 pow 2 - c * g0)) / c` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["g1"; "c"; "g0"; "mu"] THEN MATCH_MP_TAC NS_T46A4B_AMP_NORM THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "c" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* Fragment f21: the eta-derivative of the amplitude.  g0' in structured    *)
(* form, its bound for |eta| <= 1, and |Amp'| <= 3745 ga + ... .             *)
(* ========================================================================= *)

(* The derivative of the normalized g0, given derivatives of a1, a2.          *)
let NS_T46A4B_G0_DERIV = prove
 (`!Md Pstar lam h eta D1 D2.
     (ns_l49r_a1 Md Pstar lam h has_real_derivative D1) (atreal eta) /\
     (ns_l49r_a2 Md Pstar lam h has_real_derivative D2) (atreal eta)
     ==> (ns_a4b_g0 Md Pstar lam h has_real_derivative
          ((&2 * eta * (&1 + eta pow 2) pow 2 + &4 * eta pow 3 * (&1 + eta pow 2)) *
           ns_a4b_P0 Md Pstar lam h +
           ((&2 * eta * (&1 + eta pow 2) pow 2 + &4 * eta pow 3 * (&1 + eta pow 2)) * ns_l49r_K2 Md -
            (&2 * eta * ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) +
             &4 * eta * (&1 + eta pow 2) *
             ns_a4b_TX Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4) +
             &4 * eta * (&1 + eta pow 2) * ns_a4b_bumps Md Pstar lam h eta +
             (&1 + eta pow 2) pow 2 *
             (&2 * D1 * ns_a4b_XB Md Pstar lam h (ns_l49r_B1 Md lam) +
              &2 * D2 * ns_a4b_XB Md Pstar lam h (ns_l49r_B2 Md lam) +
              &2 * ns_l49r_a1 Md Pstar lam h eta * D1 *
              ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B1 Md lam y pow 2) +
              &2 * ns_l49r_a2 Md Pstar lam h eta * D2 *
              ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B2 Md lam y pow 2))) / &2) /
           ns_a4b_W Md Pstar lam h)) (atreal eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_a4b_g0 Md Pstar lam h =
    (\e. (e * (&1 + e pow 2)) pow 2 * ns_a4b_P0 Md Pstar lam h +
         (e pow 2 * (&1 + e pow 2) pow 2 * ns_l49r_K2 Md -
          (&5 / &6 * Pstar pow 2 + ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) +
           ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
           (&1 + e pow 2) +
           ns_a4b_TX Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4) * (&1 + e pow 2) pow 2 +
           (&1 + e pow 2) pow 2 *
           (&2 * ns_l49r_a1 Md Pstar lam h e * ns_a4b_XB Md Pstar lam h (ns_l49r_B1 Md lam) +
            &2 * ns_l49r_a2 Md Pstar lam h e * ns_a4b_XB Md Pstar lam h (ns_l49r_B2 Md lam) +
            ns_l49r_a1 Md Pstar lam h e pow 2 *
            ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B1 Md lam y pow 2) +
            ns_l49r_a2 Md Pstar lam h e pow 2 *
            ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B2 Md lam y pow 2))) / &2) /
         ns_a4b_W Md Pstar lam h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_a4b_g0; ns_a4b_bumps]; ALL_TAC] THEN
  NS_T46A4B_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1; ns_a4b_bumps] THEN
  NS_T46A4B_GEN_INTEGRALS_TAC THEN
  SPEC_TAC(`ns_a4b_W Md Pstar lam h`,`w:real`) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* Scaling helper: |lam x / (2 W)| <= lam B / 2 from |x| <= B W.            *)
let NS_T46A4B_ABS_SCALE = prove
 (`!lam x W B. &0 < lam /\ &0 < W /\ abs x <= B * W ==> abs(lam * x / (&2 * W)) <= lam * B / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lam * x / (&2 * W) = (lam / (&2 * W)) * x /\ lam * B / &2 = (lam / (&2 * W)) * (B * W)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN UNDISCH_TAC `&0 < W` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lam / (&2 * W)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs(lam / (&2 * W)) = lam / (&2 * W)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

let NS_T46A4B_ABS6 = prove
 (`!a b c d e f A B C D E F.
     abs a <= A /\ abs b <= B /\ abs c <= C /\ abs d <= D /\ abs e <= E /\ abs f <= F
     ==> abs(a + b - c - d - e - f) <= A + B + C + D + E + F`,
  REAL_ARITH_TAC);;

(* Arithmetic core of the bound on lam |g0'| for |eta| <= 1.                  *)
let NS_T46A4B_G0D_ARITH = prove
 (`!lam W K2 P0 t1 t0 bu bd eta L e26 aa dd ga.
     &0 < lam /\ &0 < W /\ &0 <= K2 /\ &0 <= lam * P0 /\ lam * P0 <= &13 * ga pow 2 /\
     &0 <= t1 /\ t1 <= &50 * W * e26 /\ &0 <= t0 /\ t0 <= (W * e26) * (&53 + &8 * L) /\
     abs bu <= &6 * aa * W /\ abs bd <= &8 * dd * W /\ abs eta <= &1 /\ &0 <= e26
     ==> abs(lam * ((&2 * eta * (&1 + eta pow 2) pow 2 + &4 * eta pow 3 * (&1 + eta pow 2)) * P0 +
                    ((&2 * eta * (&1 + eta pow 2) pow 2 + &4 * eta pow 3 * (&1 + eta pow 2)) * K2 -
                     (&2 * eta * t1 + &4 * eta * (&1 + eta pow 2) * t0 +
                      &4 * eta * (&1 + eta pow 2) * bu + (&1 + eta pow 2) pow 2 * bd) / &2) / W)) <=
         &208 * ga pow 2 + &16 * lam * K2 / W + lam * e26 * (&262 + &32 * L) +
         &24 * lam * aa + &16 * lam * dd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `p = &1 + eta pow 2` THEN
  ABBREV_TAC `m = &2 * eta * p pow 2 + &4 * eta pow 3 * p` THEN
  SUBGOAL_THEN `eta pow 2 <= &1 /\ abs eta pow 3 <= &1` STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= p /\ p <= &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= p pow 2 /\ p pow 2 <= &4` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN
    SUBGOAL_THEN `&4 = &2 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs p = p` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * eta) <= &2 /\ abs(&4 * eta * p) <= &8` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `!x. x <= &1 * &2 ==> &4 * x <= &8`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs m <= &16` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    MATCH_MP_TAC(REAL_ARITH `!x y. abs x <= &8 /\ abs y <= &8 ==> abs(x + y) <= &16`) THEN
    ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_POW] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `!x. x <= &1 * &4 ==> &2 * x <= &8`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC REAL_POW_LE) THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `!x. x <= &1 * &2 ==> &4 * x <= &8`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC REAL_POW_LE) THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lam * (m * P0 + (m * K2 - (&2 * eta * t1 + &4 * eta * p * t0 + &4 * eta * p * bu + p pow 2 * bd) /
                     &2) / W) =
    m * (lam * P0) + m * (lam * K2 / W) - (&2 * eta) * (lam * t1 / (&2 * W)) -
    (&4 * eta * p) * (lam * t0 / (&2 * W)) - (&4 * eta * p) * (lam * bu / (&2 * W)) -
    p pow 2 * (lam * bd / (&2 * W))` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < W` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `abs(lam * t1 / (&2 * W)) <= lam * (&50 * e26) / &2 /\
                abs(lam * t0 / (&2 * W)) <= lam * (e26 * (&53 + &8 * L)) / &2 /\
                abs(lam * bu / (&2 * W)) <= lam * (&6 * aa) / &2 /\
                abs(lam * bd / (&2 * W)) <= lam * (&8 * dd) / &2` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46A4B_ABS_SCALE THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lam * K2 / W` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(lam * P0) = lam * P0 /\ abs(lam * K2 / W) = lam * K2 / W /\
                abs(p pow 2) = p pow 2` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&16 * (&13 * ga pow 2) + &16 * (lam * K2 / W) + &2 * (lam * (&50 * e26) / &2) +
              &8 * (lam * (e26 * (&53 + &8 * L)) / &2) + &8 * (lam * (&6 * aa) / &2) +
              &4 * (lam * (&8 * dd) / &2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_ABS6 THEN ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_LE_REFL];
    REAL_ARITH_TAC]);;

(* The derivative of g0 as a named expression.                                *)
let ns_a4b_g0d = new_definition
 `ns_a4b_g0d Md Pstar lam h eta D1 D2 =
    (&2 * eta * (&1 + eta pow 2) pow 2 + &4 * eta pow 3 * (&1 + eta pow 2)) *
    ns_a4b_P0 Md Pstar lam h +
    ((&2 * eta * (&1 + eta pow 2) pow 2 + &4 * eta pow 3 * (&1 + eta pow 2)) * ns_l49r_K2 Md -
     (&2 * eta * ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) +
      &4 * eta * (&1 + eta pow 2) *
      ns_a4b_TX Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4) +
      &4 * eta * (&1 + eta pow 2) * ns_a4b_bumps Md Pstar lam h eta +
      (&1 + eta pow 2) pow 2 *
      (&2 * D1 * ns_a4b_XB Md Pstar lam h (ns_l49r_B1 Md lam) +
       &2 * D2 * ns_a4b_XB Md Pstar lam h (ns_l49r_B2 Md lam) +
       &2 * ns_l49r_a1 Md Pstar lam h eta * D1 *
       ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B1 Md lam y pow 2) +
       &2 * ns_l49r_a2 Md Pstar lam h eta * D2 *
       ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B2 Md lam y pow 2))) / &2) /
    ns_a4b_W Md Pstar lam h`;;

let NS_T46A4B_G0_DERIV2 = prove
 (`!Md Pstar lam h eta D1 D2.
     (ns_l49r_a1 Md Pstar lam h has_real_derivative D1) (atreal eta) /\
     (ns_l49r_a2 Md Pstar lam h has_real_derivative D2) (atreal eta)
     ==> (ns_a4b_g0 Md Pstar lam h has_real_derivative ns_a4b_g0d Md Pstar lam h eta D1 D2)
         (atreal eta)`,
  REWRITE_TAC[ns_a4b_g0d] THEN MATCH_ACCEPT_TAC NS_T46A4B_G0_DERIV);;

(* The four bump integrals are in [0, 2 Wr].                                  *)
let NS_T46A4B_XB4 = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> &0 <= ns_a4b_XB Md Pstar lam h (ns_l49r_B1 Md lam) /\
         ns_a4b_XB Md Pstar lam h (ns_l49r_B1 Md lam) <= &2 * ns_a4b_Wr Md Pstar lam h /\
         &0 <= ns_a4b_XB Md Pstar lam h (ns_l49r_B2 Md lam) /\
         ns_a4b_XB Md Pstar lam h (ns_l49r_B2 Md lam) <= &2 * ns_a4b_Wr Md Pstar lam h /\
         &0 <= ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B1 Md lam y pow 2) /\
         ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B1 Md lam y pow 2) <= &2 * ns_a4b_Wr Md Pstar lam h /\
         &0 <= ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B2 Md lam y pow 2) /\
         ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B2 Md lam y pow 2) <= &2 * ns_a4b_Wr Md Pstar lam h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4A_BUMPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4b_C (ns_l49r_B1 Md lam) /\ ns_a4b_C (ns_l49r_B2 Md lam)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_l49r_B1 Md lam = ns_l49r_bumpc (ns_l49r_yrel Md lam - &3) (&3 / &10) /\
                  ns_l49r_B2 Md lam = ns_l49r_bumpc (ns_l49r_yrel Md lam - &1) (&3 / &10)`
    (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_B1; ns_l49r_B2]; ALL_TAC] THEN
    SIMP_TAC[NS_T46A4B_C_BUMPC0; REAL_ARITH `&0 < &3 / &10`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_B1 Md lam`]
                NS_T46A4B_XB_BOUNDS) THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_B2 Md lam`]
                NS_T46A4B_XB_BOUNDS) THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `\y. ns_l49r_B1 Md lam y pow 2`]
                NS_T46A4B_XB_BOUNDS) THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `\y. ns_l49r_B2 Md lam y pow 2`]
                NS_T46A4B_XB_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NS_T46A4B_C_POW; ETA_AX; REAL_POW_LE; REAL_POW_1_LE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_T46A4B_ABS4 = prove
 (`!u1 u2 u3 u4 A B.
     abs u1 <= A /\ abs u2 <= B /\ abs u3 <= A /\ abs u4 <= B
     ==> abs(&2 * u1 + &2 * u2 + &2 * u3 + &2 * u4) <= &4 * (A + B)`,
  REAL_ARITH_TAC);;

let NS_T46A4B_BD_ARITH = prove
 (`!D1 D2 a1 a2 x1 x2 y1 y2 W.
     abs a1 <= &1 /\ abs a2 <= &1 /\ &0 <= x1 /\ x1 <= &2 * W /\ &0 <= x2 /\ x2 <= &2 * W /\
     &0 <= y1 /\ y1 <= &2 * W /\ &0 <= y2 /\ y2 <= &2 * W
     ==> abs(&2 * D1 * x1 + &2 * D2 * x2 + &2 * a1 * D1 * y1 + &2 * a2 * D2 * y2) <=
         &8 * (abs D1 + abs D2) * W`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(D1 * x1) <= abs D1 * (&2 * W) /\ abs(D2 * x2) <= abs D2 * (&2 * W) /\
                abs(D1 * y1) <= abs D1 * (&2 * W) /\ abs(D2 * y2) <= abs D2 * (&2 * W)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(a1 * D1 * y1) <= abs D1 * (&2 * W) /\ abs(a2 * D2 * y2) <= abs D2 * (&2 * W)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `&1 * abs D1 * (&2 * W)`; EXISTS_TAC `&1 * abs D2 * (&2 * W)`] THEN
    (CONJ_TAC THENL
      [ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
       ASM_REWRITE_TAC[REAL_ABS_POS];
       REAL_ARITH_TAC]);
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 * (abs D1 * (&2 * W) + abs D2 * (&2 * W))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC NS_T46A4B_ABS4 THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

(* lam |g0'| for |eta| <= 1 in the regime.                                    *)
let NS_T46A4B_G0D_BOUND = prove
 (`!Md Pstar lam h eta D1 D2.
     ns_a4b_B Md lam h /\ &0 < Pstar /\
     abs(ns_a4b_al1 lam) + abs(ns_a4b_al2 lam) <= &1 /\
     abs(ns_l49r_a1 Md Pstar lam h eta) <= &1 /\ abs(ns_l49r_a2 Md Pstar lam h eta) <= &1 /\
     abs eta <= &1
     ==> abs(lam * ns_a4b_g0d Md Pstar lam h eta D1 D2) <=
         &208 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) pow 2 +
         &16 * lam * ns_l49r_K2 Md / ns_a4b_W Md Pstar lam h +
         lam * exp(--(&26)) * (&262 + &32 * log(inv lam)) +
         &24 * lam * (abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta)) +
         &16 * lam * (abs D1 + abs D2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_W_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_P_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_TX1_BOUNDS) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_TX0_BOUNDS) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_BUMPS_BOUND) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_XB4) THEN
  MP_TAC(SPEC `Md:real` NS_T46A4B_K2_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ns_a4b_Wr Md Pstar lam h <= ns_a4b_W Md Pstar lam h * exp(--(&26))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_WR_LE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_a4b_Wr Md Pstar lam h <= ns_a4b_W Md Pstar lam h` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `ns_a4b_W Md Pstar lam h * exp(--(&26))` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [UNDISCH_TAC `&0 < ns_a4b_W Md Pstar lam h` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lam * ns_a4b_P0 Md Pstar lam h /\
                lam * ns_a4b_P0 Md Pstar lam h <=
                &13 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `lam * (&13 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) pow 2 /
                         lam)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_a4b_bumps Md Pstar lam h eta) <=
                &6 * (abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta)) *
                ns_a4b_W Md Pstar lam h` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&6 * (abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta)) *
                ns_a4b_Wr Md Pstar lam h` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * D1 * ns_a4b_XB Md Pstar lam h (ns_l49r_B1 Md lam) +
                    &2 * D2 * ns_a4b_XB Md Pstar lam h (ns_l49r_B2 Md lam) +
                    &2 * ns_l49r_a1 Md Pstar lam h eta * D1 *
                    ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B1 Md lam y pow 2) +
                    &2 * ns_l49r_a2 Md Pstar lam h eta * D2 *
                    ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B2 Md lam y pow 2)) <=
                &8 * (abs D1 + abs D2) * ns_a4b_W Md Pstar lam h` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_BD_ARITH THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * ns_a4b_Wr Md Pstar lam h` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_l49r_K2 Md` ASSUME_TAC THENL
   [UNDISCH_TAC `&16 <= ns_l49r_K2 Md` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_a4b_g0d] THEN MATCH_MP_TAC NS_T46A4B_G0D_ARITH THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LE]);;

(* lam s >= 1/5 for s = P2 Amp + mu P1.                                       *)
let NS_T46A4B_S_LOWER = prove
 (`!lam P2 A mu P1 Kb al ga.
     abs(lam * P2 - Kb) <= &300 * al /\ &23 / &100 <= Kb /\ &300 * al <= &1 / &1000 /\
     &9 / &10 <= A /\ abs mu <= &2 /\ abs(lam * P1) <= &156 * ga /\ &1560 * ga <= &1 / &1000
     ==> &1 / &5 <= lam * (P2 * A + mu * P1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lam * (P2 * A + mu * P1) = (lam * P2) * A + mu * (lam * P1)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&229 / &1000) * (&9 / &10) <= (lam * P2) * A` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(mu * (lam * P1)) <= &2 * (&156 * ga)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* lam |g1'| with g1' = (1 + 3 eta^2) P1.                                      *)
let NS_T46A4B_G1D_BOUND = prove
 (`!lam eta P1 ga. abs eta <= &1 /\ abs(lam * P1) <= &156 * ga
                   ==> abs(lam * ((&1 + &3 * eta pow 2) * P1)) <= &624 * ga`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lam * ((&1 + &3 * eta pow 2) * P1) = (&1 + &3 * eta pow 2) * (lam * P1)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `eta pow 2 <= &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 * (&156 * ga)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* The derivative bound in implicit form.                                     *)
let NS_T46A4B_AMPD_ARITH = prove
 (`!lam s A g1d g0d G ga.
     &0 < lam /\ &1 / &5 <= lam * s /\ &0 <= A /\ A <= &6 / &5 /\ &0 <= ga /\
     abs(lam * g1d) <= &624 * ga /\ abs(lam * g0d) <= G
     ==> abs(--(&2 * g1d * A + g0d) / (&2 * s)) <= &3745 * ga + &5 / &2 * G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= lam * --s` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `--(&2 * g1d * A + g0d) / (&2 * s) =
                --(&2 * (lam * g1d) * A + lam * g0d) / (&2 * (lam * s))` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < s` THEN UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ABBREV_TAC `u = lam * g1d` THEN ABBREV_TAC `v = lam * g0d` THEN ABBREV_TAC `t = lam * s` THEN
  REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NEG] THEN
  SUBGOAL_THEN `abs(&2 * t) = &2 * t /\ &0 < &2 * t` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `abs(&2 * u * A + v) <= &2 * (&624 * ga) * (&6 / &5) + G` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `!x y X Y. abs x <= X /\ abs y <= Y ==> abs(x + y) <= X + Y`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= G` ASSUME_TAC THENL
   [MP_TAC(SPEC `v:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&3745 * ga + &5 / &2 * G) * (&2 / &5) <= (&3745 * ga + &5 / &2 * G) * (&2 * t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* The eta-derivative of the amplitude, |eta| <= 1.                           *)
let NS_T46A4B_AMP_DERIV = prove
 (`!Md Pstar lam h eta D1 D2.
     ns_a4b_B Md lam h /\ &0 < Pstar /\ Pstar pow 2 <= &2 * ns_a4b_W Md Pstar lam h /\
     &300 * (abs(ns_a4b_al1 lam) + abs(ns_a4b_al2 lam)) <= &1 / &1000 /\
     &1560 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) <= &1 / &1000 /\
     &75 * lam * (abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta)) <=
     &1 / &1000 /\
     abs(ns_l49r_a1 Md Pstar lam h eta) <= &1 /\ abs(ns_l49r_a2 Md Pstar lam h eta) <= &1 /\
     &100 * lam * ns_l49r_K2 Md / ns_a4b_W Md Pstar lam h <= &1 / &1000 /\
     &5 / &6 * lam + lam * ((ns_l49r_Td Md + &2) * exp(&6 / &5 * (ns_l49r_Td Md + &2))) +
     &125 * lam * exp(--(&26)) + &25 / &2 * lam * exp(--(&26)) * (&53 + &8 * log(inv lam)) <=
     &1 / &100 /\
     exp(&2 * lam * ns_l49r_Tw lam) <= &21 / &20 /\
     abs eta <= &1 /\
     (ns_l49r_a1 Md Pstar lam h has_real_derivative D1) (atreal eta) /\
     (ns_l49r_a2 Md Pstar lam h has_real_derivative D2) (atreal eta)
     ==> ns_l49r_dbound (ns_l49r_Amp Md Pstar lam h) eta
           (&3745 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) +
            &5 / &2 *
            (&208 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) pow 2 +
             &16 * lam * ns_l49r_K2 Md / ns_a4b_W Md Pstar lam h +
             lam * exp(--(&26)) * (&262 + &32 * log(inv lam)) +
             &24 * lam * (abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta)) +
             &16 * lam * (abs D1 + abs D2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_AMP_RANGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `abs eta <= &1` THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC NS_T46A4B_KB_BOUNDS THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(ns_a4b_al1 lam) + abs(ns_a4b_al2 lam) <= &1` ASSUME_TAC THENL
   [UNDISCH_TAC `&300 * (abs(ns_a4b_al1 lam) + abs(ns_a4b_al2 lam)) <= &1 / &1000` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_P_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`; `D1:real`; `D2:real`]
               NS_T46A4B_G0D_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ns_l49r_Amp Md Pstar lam h =
    (\e. (--((e * (&1 + e pow 2)) * ns_a4b_P1 Md Pstar lam h) +
          sqrt(((e * (&1 + e pow 2)) * ns_a4b_P1 Md Pstar lam h) pow 2 -
               ns_a4b_P2 lam * ns_a4b_g0 Md Pstar lam h e)) / ns_a4b_P2 lam)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `e:real` THEN BETA_TAC THEN
    MATCH_MP_TAC NS_T46A4B_AMP_NORM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_dbound] THEN
  MP_TAC(ISPECL [`ns_a4b_P2 lam`; `\e. (e * (&1 + e pow 2)) * ns_a4b_P1 Md Pstar lam h`;
                 `ns_a4b_g0 Md Pstar lam h`; `(&1 + &3 * eta pow 2) * ns_a4b_P1 Md Pstar lam h`;
                 `ns_a4b_g0d Md Pstar lam h eta D1 D2`; `eta:real`] NS_T46A4B_POS_ROOT_DERIV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      NS_T46A4B_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4B_G0_DERIV2 THEN ASM_REWRITE_TAC[];
      BETA_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(fun th -> let th' = BETA_RULE th in
                         EXISTS_TAC (rand(rator(concl th'))) THEN REWRITE_TAC[th'])] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(--((eta * (&1 + eta pow 2)) * ns_a4b_P1 Md Pstar lam h) +
                 (ns_a4b_P2 lam * ns_l49r_Amp Md Pstar lam h eta +
                  (eta * (&1 + eta pow 2)) * ns_a4b_P1 Md Pstar lam h)) / ns_a4b_P2 lam =
                ns_l49r_Amp Md Pstar lam h eta` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < ns_a4b_P2 lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `abs(eta * (&1 + eta pow 2)) <= &2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `eta pow 2 <= &1` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
      UNDISCH_TAC `abs eta <= &1` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(&1 + eta pow 2) = &1 + eta pow 2` SUBST1_TAC THENL
     [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `!x. x <= &1 * &2 ==> x <= &2`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN
    UNDISCH_TAC `abs eta <= &1` THEN UNDISCH_TAC `eta pow 2 <= &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(lam * ns_a4b_P1 Md Pstar lam h) <=
                &156 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h))`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs lam = lam` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `lam * (&156 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) /
                       lam)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &5 <= lam * (ns_a4b_P2 lam * ns_l49r_Amp Md Pstar lam h eta +
                                  (eta * (&1 + eta pow 2)) * ns_a4b_P1 Md Pstar lam h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_S_LOWER THEN
    MAP_EVERY EXISTS_TAC [`ns_a4b_Kb`; `abs(ns_a4b_al1 lam) + abs(ns_a4b_al2 lam)`;
                          `abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `eta:real`; `ns_a4b_P1 Md Pstar lam h`;
                `abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)`]
               NS_T46A4B_G1D_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46A4B_AMPD_ARITH THEN EXISTS_TAC `lam:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(UNDISCH_TAC `&9 / &10 <= ns_l49r_Amp Md Pstar lam h eta`) THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f22: the lam-conditions of the regime (ns_a4b_lamc, eventually  *)
(* true for each Md, Pstar >= 1) and their consequences: B, Pstar^2 <= 2 W, *)
(* K2 / W small, the al, ga bounds, the Amp' bound <= lam^(3/4), and the    *)
(* pointwise bounds of MOMENTS on |eta| <= 1.                                *)
(* ========================================================================= *)

let ns_a4b_lamc = new_definition
 `ns_a4b_lamc Md Pstar lam <=>
    (lam < &1 / &1000 /\
     (&4 * exp(&3)) * lam pow 29 <= (&3 / &160 * exp(--(&33))) * lam pow 21 /\
     (&2 * exp(&3) * (&5 / &8 + (ns_l49r_Td Md + &2) * exp(&8 / &5 * (ns_l49r_Td Md + &2)))) *
       exp(--(&12 / lam)) <= (&3 / &160 * exp(--(&33))) * lam pow 21) /\
    (&1600 * exp(&38)) * exp(--(&1 / lam)) <= lam pow 21 /\
    (&680 * exp(&60) * exp(&3 * (ns_l49r_Td Md + &2)) / Pstar) * exp(--((&13 / &2) / lam)) <=
      lam pow 201 /\
    lam < Pstar pow 2 / (&200000 * ns_l49r_K2 Md) /\
    (&1100 + &100 * (ns_l49r_Td Md + &2) +
     (ns_l49r_Td Md + &2) * exp(&6 / &5 * (ns_l49r_Td Md + &2))) * lam * (&1 + log(inv lam)) <=
      &1 / &100 /\
    (&6000 + &80 * ns_l49r_K2 Md / Pstar pow 2) * lam * (&1 + log(inv lam)) <= lam rpow (&3 / &4)`;;

let NS_T46A4B_EVL_LAMC = prove
 (`!Md Pstar. &1 <= Md /\ &1 <= Pstar ==> ns_a4b_evl (\lam. ns_a4b_lamc Md Pstar lam)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4b_lamc] THEN
  MATCH_MP_TAC NS_T46A4B_EVL_AND THEN REWRITE_TAC[NS_T46A4B_EVL_ANGULAR] THEN
  MATCH_MP_TAC NS_T46A4B_EVL_AND THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_EVL_EXP THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4B_EVL_AND THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_EVL_EXP THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4B_EVL_AND THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_EVL_LT THEN MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `Md:real` NS_T46A4B_K2_POS) THEN ANTS_TAC THENL
       [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4B_EVL_AND THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_EVL_LOG THEN REAL_ARITH_TAC;
    REWRITE_TAC[NS_T46A4B_EVL_RPOW]]);;

let NS_T46A4B_EXP3YPS = prove
 (`!Md lam. &0 < lam
            ==> exp(&3 * ns_l49r_yps Md lam) = exp(&3 * (ns_l49r_Td Md + &2)) * inv lam pow 180`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_yps; ns_l49r_Tw] THEN
  REWRITE_TAC[REAL_ARITH `&3 * (a + &2 + &60 * l) = &3 * (a + &2) + &180 * l`; REAL_EXP_ADD] THEN
  AP_TERM_TAC THEN REWRITE_TAC[REAL_EXP_N] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC EXP_LOG THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ]);;

let NS_T46A4B_POW21 = prove
 (`!x. x pow 21 = x * x pow 20`,
  GEN_TAC THEN SUBST1_TAC(ARITH_RULE `21 = 1 + 20`) THEN REWRITE_TAC[REAL_POW_ADD; REAL_POW_1]);;

let NS_T46A4B_POW21_LE = prove
 (`!lam k. &0 <= lam /\ k * lam <= &1 ==> k * lam pow 21 <= lam pow 20`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46A4B_POW21] THEN
  SUBGOAL_THEN `(k * lam) * lam pow 20 <= &1 * lam pow 20` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE]; REAL_ARITH_TAC]);;

let NS_T46A4B_DBOUND_MONO = prove
 (`!(g:real->real) eta b b'. ns_l49r_dbound g eta b /\ b <= b' ==> ns_l49r_dbound g eta b'`,
  REWRITE_TAC[ns_l49r_dbound] THEN MESON_TAC[REAL_LE_TRANS]);;

let NS_T46A4B_LAMC_B = prove
 (`!Md Pstar lam h.
     &1 <= Md /\ &0 < lam /\ &0 < h /\ &2 * h < lam /\ ns_a4b_lamc Md Pstar lam
     ==> ns_a4b_B Md lam h`,
  REWRITE_TAC[ns_a4b_lamc; ns_a4b_B] THEN REPEAT STRIP_TAC THEN
  TRY(ASM_REAL_ARITH_TAC) THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_T7_GE4) THEN ASM_SIMP_TAC[]);;

(* The log conditions: exp(2 lam yps) <= 2, exp(2 lam Tw) <= 21/20, and the  *)
(* 1/100 condition of AMP_RANGE.                                              *)
let NS_T46A4B_LAMC_LOG = prove
 (`!Md Pstar lam h.
     &1 <= Md /\ &1 <= Pstar /\ &0 < lam /\ &0 < h /\ &2 * h < lam /\ ns_a4b_lamc Md Pstar lam
     ==> exp(&2 * lam * ns_l49r_yps Md lam) <= &2 /\
         exp(&2 * lam * ns_l49r_Tw lam) <= &21 / &20 /\
         &5 / &6 * lam + lam * ((ns_l49r_Td Md + &2) * exp(&6 / &5 * (ns_l49r_Td Md + &2))) +
         &125 * lam * exp(--(&26)) + &25 / &2 * lam * exp(--(&26)) * (&53 + &8 * log(inv lam)) <=
         &1 / &100`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4b_B Md lam h` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_LAMC_B THEN EXISTS_TAC `Pstar:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  UNDISCH_TAC `ns_a4b_lamc Md Pstar lam` THEN REWRITE_TAC[ns_a4b_lamc] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_l49r_Td Md + &2 /\ &0 < exp(&6 / &5 * (ns_l49r_Td Md + &2)) /\
                &0 <= log(inv lam) /\ &0 < exp(--(&26)) /\ exp(--(&26)) <= &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_POS_LT] THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `L = log(inv lam)` THEN
  ABBREV_TAC `Tq = ns_l49r_Td Md + &2` THEN
  ABBREV_TAC `E6 = exp(&6 / &5 * Tq)` THEN
  ABBREV_TAC `e26 = exp(--(&26))` THEN
  SUBGOAL_THEN `&0 <= lam * L /\ &0 <= Tq * lam /\ &0 <= Tq * lam * L /\
                &0 <= Tq * E6 * lam * L /\ lam * e26 <= lam /\ lam * e26 * L <= lam * L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `l * e * x = (l * x) * e`] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * lam * ns_l49r_yps Md lam = &2 * (Tq * lam) + &120 * (lam * L) /\
                &2 * lam * ns_l49r_Tw lam = &120 * (lam * L)` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[ns_l49r_yps; ns_l49r_Tw] THEN
    MAP_EVERY EXPAND_TAC ["Tq"; "L"] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * (Tq * lam) + &120 * (lam * L) <= &1 / &100 /\
                &120 * (lam * L) <= &1 / &40` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(&1100 + &100 * Tq + Tq * E6) * lam * (&1 + L) <= &1 / &100` THEN
    UNDISCH_TAC `&0 <= Tq * E6 * lam * L` THEN UNDISCH_TAC `&0 <= Tq * lam * L` THEN
    UNDISCH_TAC `&0 <= Tq * lam` THEN UNDISCH_TAC `&0 <= lam * L` THEN
    SUBGOAL_THEN `&0 <= Tq * E6 * lam` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 + &2 * (&2 * (Tq * lam) + &120 * (lam * L))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EXP_BOUND_LEMMA THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 + &2 * (&120 * (lam * L))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EXP_BOUND_LEMMA THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `&0 <= Tq * E6 * lam` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `(&1100 + &100 * Tq + Tq * E6) * lam * (&1 + L) <= &1 / &100` THEN
    UNDISCH_TAC `&0 <= Tq * E6 * lam * L` THEN UNDISCH_TAC `&0 <= Tq * lam * L` THEN
    UNDISCH_TAC `&0 <= Tq * lam` THEN UNDISCH_TAC `&0 <= lam * L` THEN
    UNDISCH_TAC `lam * e26 <= lam` THEN UNDISCH_TAC `lam * e26 * L <= lam * L` THEN
    UNDISCH_TAC `&0 <= Tq * E6 * lam` THEN UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC]);;

(* W >= Pstar^2 / 2 and the smallness of lam K2 / W.                          *)
let NS_T46A4B_LAMC_W = prove
 (`!Md Pstar lam h.
     &1 <= Md /\ &1 <= Pstar /\ &0 < lam /\ &0 < h /\ &2 * h < lam /\ ns_a4b_lamc Md Pstar lam
     ==> Pstar pow 2 <= &2 * ns_a4b_W Md Pstar lam h /\
         lam * ns_l49r_K2 Md / ns_a4b_W Md Pstar lam h <= &2 * lam * ns_l49r_K2 Md / Pstar pow 2 /\
         &100 * lam * ns_l49r_K2 Md / ns_a4b_W Md Pstar lam h <= &1 / &1000`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4b_B Md lam h` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_LAMC_B THEN EXISTS_TAC `Pstar:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_LAMC_LOG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Pstar` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_CPATCH_GE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `Md:real` NS_T46A4B_K2_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `Pstar pow 2 <= &2 * ns_a4b_W Md Pstar lam h` ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_WR_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    SUBGOAL_THEN `&1 / &2 <= exp(--(&2 * lam) * ns_l49r_yps Md lam)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_MUL_LNEG; REAL_EXP_NEG; GSYM REAL_MUL_ASSOC] THEN
      SUBGOAL_THEN `&1 / &2 = inv(&2)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `Pstar pow 2 <= ns_l49r_cpatch Md Pstar lam h pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_l49r_cpatch Md Pstar lam h pow 2 * &1 / &2 <=
                  ns_l49r_cpatch Md Pstar lam h pow 2 * exp(--(&2 * lam) * ns_l49r_yps Md lam)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    UNDISCH_TAC `Pstar pow 2 <= ns_l49r_cpatch Md Pstar lam h pow 2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Pstar pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `inv(ns_a4b_W Md Pstar lam h) <= &2 * inv(Pstar pow 2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * inv(Pstar pow 2) = inv(Pstar pow 2 / &2)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INV_DIV] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `lam * ns_l49r_K2 Md / ns_a4b_W Md Pstar lam h <=
                &2 * lam * ns_l49r_K2 Md / Pstar pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `(lam * ns_l49r_K2 Md) * inv(ns_a4b_W Md Pstar lam h) <=
                  (lam * ns_l49r_K2 Md) * (&2 * inv(Pstar pow 2))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `lam * (&200000 * ns_l49r_K2 Md) < Pstar pow 2` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_a4b_lamc Md Pstar lam` THEN REWRITE_TAC[ns_a4b_lamc] THEN STRIP_TAC THEN
    UNDISCH_TAC `lam < Pstar pow 2 / (&200000 * ns_l49r_K2 Md)` THEN
    MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN MATCH_MP_TAC REAL_LT_RDIV_EQ THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(lam * (&200000 * ns_l49r_K2 Md)) * inv(Pstar pow 2) < Pstar pow 2 * inv(Pstar pow 2)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ] THEN
  UNDISCH_TAC `lam * ns_l49r_K2 Md / ns_a4b_W Md Pstar lam h <=
               &2 * lam * ns_l49r_K2 Md / Pstar pow 2` THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* C lam^-180 E / lam <= lam^20 / 8 from 8 C E <= lam^201.                  *)
let NS_T46A4B_GA_SMALL = prove
 (`!C E lam. &0 < lam /\ &0 <= C /\ &0 <= E /\ (&8 * C) * E <= lam pow 201
             ==> C * inv lam pow 180 * E / lam <= lam pow 20 / &8`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `inv lam pow 180 * lam pow 180 = &1 /\ inv lam * lam = &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN `lam pow 201 = lam pow 20 * lam * lam pow 180` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD; GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv lam pow 180 * inv lam / &8` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `C * inv lam pow 180 * E / lam = ((&8 * C) * E) * (inv lam pow 180 * inv lam / &8)`
  SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(lam pow 20 * lam * lam pow 180) * (inv lam pow 180 * inv lam / &8)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  SUBGOAL_THEN `(lam pow 20 * lam * lam pow 180) * (inv lam pow 180 * inv lam / &8) =
                lam pow 20 / &8 * (inv lam * lam) * (inv lam pow 180 * lam pow 180)` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ASM_REWRITE_TAC[REAL_MUL_RID]]);;

(* The al, ga bounds in the regime.                                            *)
let NS_T46A4B_LAMC_ALGA = prove
 (`!Md Pstar lam h.
     &1 <= Md /\ &1 <= Pstar /\ &0 < lam /\ &0 < h /\ &2 * h < lam /\ ns_a4b_lamc Md Pstar lam
     ==> lam pow 20 <= lam pow 2 /\ lam pow 2 <= lam / &1000 /\
         abs(ns_a4b_al1 lam) <= lam pow 20 / &4 /\ abs(ns_a4b_al2 lam) <= lam pow 20 / &4 /\
         abs(ns_a4b_ga1 Md Pstar lam h) <= lam pow 20 / &8 /\
         abs(ns_a4b_ga2 Md Pstar lam h) <= lam pow 20 / &8 /\
         &300 * (abs(ns_a4b_al1 lam) + abs(ns_a4b_al2 lam)) <= &1 / &1000 /\
         &1560 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) <= &1 / &1000`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4b_B Md lam h` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_LAMC_B THEN EXISTS_TAC `Pstar:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  UNDISCH_TAC `ns_a4b_lamc Md Pstar lam` THEN REWRITE_TAC[ns_a4b_lamc] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Pstar` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `lam pow 20 <= lam pow 2 /\ lam pow 2 <= lam / &1000` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN REPEAT CONJ_TAC THEN TRY ARITH_TAC THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_2] THEN
      SUBGOAL_THEN `lam * lam <= lam * (&1 / &1000)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&400 * exp(&38)) * exp(--(&1 / lam)) / lam <= lam pow 20 / &4` ASSUME_TAC THENL
   [SUBGOAL_THEN `(&400 * exp(&38)) * exp(--(&1 / lam)) / lam =
                  ((&400 * exp(&38)) * exp(--(&1 / lam))) / lam` SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `lam pow 20 / &4 * lam = lam pow 21 / &4` SUBST1_TAC THENL
     [REWRITE_TAC[NS_T46A4B_POW21] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(&1600 * exp(&38)) * exp(--(&1 / lam)) <= lam pow 21` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&85 * exp(&60) * exp(&3 * ns_l49r_yps Md lam) / Pstar) *
                exp(--((&13 / &2) / lam)) / lam <= lam pow 20 / &8` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_T46A4B_EXP3YPS] THEN
    SUBGOAL_THEN
     `(&85 * exp(&60) * (exp(&3 * (ns_l49r_Td Md + &2)) * inv lam pow 180) / Pstar) *
      exp(--((&13 / &2) / lam)) / lam =
      (&85 * exp(&60) * exp(&3 * (ns_l49r_Td Md + &2)) / Pstar) * inv lam pow 180 *
      exp(--((&13 / &2) / lam)) / lam` SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46A4B_GA_SMALL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `(&680 * exp(&60) * exp(&3 * (ns_l49r_Td Md + &2)) / Pstar) *
                   exp(--((&13 / &2) / lam)) <= lam pow 201` THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `lam:real` NS_T46A4B_AL_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_GA_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `abs(ns_a4b_al1 lam) <= lam pow 20 / &4 /\ abs(ns_a4b_al2 lam) <= lam pow 20 / &4 /\
                abs(ns_a4b_ga1 Md Pstar lam h) <= lam pow 20 / &8 /\
                abs(ns_a4b_ga2 Md Pstar lam h) <= lam pow 20 / &8` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `lam pow 20 <= lam pow 2` THEN UNDISCH_TAC `lam pow 2 <= lam / &1000` THEN
  UNDISCH_TAC `lam < &1 / &1000` THEN
  UNDISCH_TAC `abs(ns_a4b_al1 lam) <= lam pow 20 / &4` THEN
  UNDISCH_TAC `abs(ns_a4b_al2 lam) <= lam pow 20 / &4` THEN
  UNDISCH_TAC `abs(ns_a4b_ga1 Md Pstar lam h) <= lam pow 20 / &8` THEN
  UNDISCH_TAC `abs(ns_a4b_ga2 Md Pstar lam h) <= lam pow 20 / &8` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REAL_ARITH_TAC);;

(* The amplitude-derivative bound is at most lam^(3/4).                       *)
let NS_T46A4B_AMPB = prove
 (`!lam L ga K2 W P aa dd e26.
     &0 < lam /\ lam < &1 / &1000 /\ &1 <= L /\ &0 <= ga /\ ga <= lam pow 20 / &4 /\
     lam pow 20 <= lam pow 2 /\ lam pow 2 <= lam / &1000 /\ &0 <= K2 /\ &0 < P /\
     lam * K2 / W <= &2 * lam * K2 / P pow 2 /\
     &0 <= e26 /\ e26 <= &1 /\ &0 <= aa /\ aa <= &35 /\ &0 <= dd /\ dd <= &52 /\
     (&6000 + &80 * K2 / P pow 2) * lam * (&1 + L) <= lam rpow (&3 / &4)
     ==> &3745 * ga + &5 / &2 * (&208 * ga pow 2 + &16 * lam * K2 / W +
                                 lam * e26 * (&262 + &32 * L) +
                                 &24 * lam * aa + &16 * lam * dd) <= lam rpow (&3 / &4) /\
         lam rpow (&3 / &4) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC RPOW_1_LE THEN ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `ga <= lam / &4000 /\ ga pow 2 <= ga` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lam * L /\ &0 <= K2 / P pow 2 * lam * L /\
                lam * e26 <= lam /\ lam * e26 * L <= lam * L /\
                lam * aa <= lam * &35 /\ lam * dd <= lam * &52` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= lam * L` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_REWRITE_TAC[REAL_LE_POW_2];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `l * e * x = (l * x) * e`] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `(&6000 + &80 * K2 / P pow 2) * lam * (&1 + L) <= lam rpow (&3 / &4)` THEN
  UNDISCH_TAC `lam * K2 / W <= &2 * lam * K2 / P pow 2` THEN
  REWRITE_TAC[real_div] THEN
  UNDISCH_TAC `&0 <= K2 / P pow 2 * lam * L` THEN REWRITE_TAC[real_div] THEN
  UNDISCH_TAC `&0 <= lam * L` THEN UNDISCH_TAC `lam * e26 <= lam` THEN
  UNDISCH_TAC `lam * e26 * L <= lam * L` THEN UNDISCH_TAC `lam * aa <= lam * &35` THEN
  UNDISCH_TAC `lam * dd <= lam * &52` THEN UNDISCH_TAC `ga <= lam / &4000` THEN
  UNDISCH_TAC `ga pow 2 <= ga` THEN UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `&0 <= ga` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REAL_ARITH_TAC);;

(* The Cramer corrections are small with their derivatives.                  *)
let NS_T46A4B_C_ARITH = prove
 (`!al ga A DA eta l.
     abs eta <= &1 /\ &0 <= A /\ A <= &6 / &5 /\ abs DA <= &2 /\
     abs al <= l / &4 /\ abs ga <= l / &8
     ==> abs(al * A + eta * (&1 + eta pow 2) * ga) <= l /\
         abs(al * DA + (&1 + &3 * eta pow 2) * ga) <= l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `eta pow 2 <= &1 /\ &0 <= eta pow 2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(al * A) <= (l / &4) * (&6 / &5) /\
                abs(eta * (&1 + eta pow 2) * ga) <= &2 * (l / &8) /\
                abs(al * DA) <= (l / &4) * &2 /\
                abs((&1 + &3 * eta pow 2) * ga) <= &4 * (l / &8)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ONCE_REWRITE_TAC[REAL_MUL_ASSOC] THEN ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN
      MATCH_MP_TAC(REAL_ARITH `!x. x <= &1 * &2 ==> x <= &2`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4B_C_BOUNDS = prove
 (`!Md Pstar lam h eta B.
     abs eta <= &1 /\ &0 <= ns_l49r_Amp Md Pstar lam h eta /\
     ns_l49r_Amp Md Pstar lam h eta <= &6 / &5 /\
     ns_l49r_dbound (ns_l49r_Amp Md Pstar lam h) eta B /\ B <= &2 /\
     abs(ns_a4b_al1 lam) <= lam pow 20 / &4 /\ abs(ns_a4b_al2 lam) <= lam pow 20 / &4 /\
     abs(ns_a4b_ga1 Md Pstar lam h) <= lam pow 20 / &8 /\
     abs(ns_a4b_ga2 Md Pstar lam h) <= lam pow 20 / &8
     ==> abs(ns_l49r_c1 Md Pstar lam h eta) <= lam pow 20 /\
         abs(ns_l49r_c2 Md Pstar lam h eta) <= lam pow 20 /\
         ns_l49r_dbound (ns_l49r_c1 Md Pstar lam h) eta (lam pow 20) /\
         ns_l49r_dbound (ns_l49r_c2 Md Pstar lam h) eta (lam pow 20)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49r_dbound] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_c1 Md Pstar lam h =
                (\e. ns_a4b_al1 lam * ns_l49r_Amp Md Pstar lam h e +
                     e * (&1 + e pow 2) * ns_a4b_ga1 Md Pstar lam h) /\
                ns_l49r_c2 Md Pstar lam h =
                (\e. ns_a4b_al2 lam * ns_l49r_Amp Md Pstar lam h e +
                     e * (&1 + e pow 2) * ns_a4b_ga2 Md Pstar lam h)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_l49r_c1; ns_l49r_c2; NS_T46A4B_CC_AFFINE]; ALL_TAC] THEN
  BETA_TAC THEN
  MP_TAC(SPECL [`ns_a4b_al1 lam`; `ns_a4b_ga1 Md Pstar lam h`; `ns_l49r_Amp Md Pstar lam h eta`;
                `D:real`; `eta:real`; `lam pow 20`] NS_T46A4B_C_ARITH) THEN
  MP_TAC(SPECL [`ns_a4b_al2 lam`; `ns_a4b_ga2 Md Pstar lam h`; `ns_l49r_Amp Md Pstar lam h eta`;
                `D:real`; `eta:real`; `lam pow 20`] NS_T46A4B_C_ARITH) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `ns_a4b_al1 lam * D + (&1 + &3 * eta pow 2) * ns_a4b_ga1 Md Pstar lam h`;
    EXISTS_TAC `ns_a4b_al2 lam * D + (&1 + &3 * eta pow 2) * ns_a4b_ga2 Md Pstar lam h`] THEN
  ASM_REWRITE_TAC[] THEN
  NS_T46A4B_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC);;

(* The hypotheses of AMP_RANGE / AMP_DERIV at every eta in the regime.        *)
let NS_T46A4B_MOM_HYPS = prove
 (`!Md Pstar lam h eta.
     &1 <= Md /\ &1 <= Pstar /\ &0 < lam /\ &0 < h /\ &2 * h < lam /\ ns_a4b_lamc Md Pstar lam
     ==> ns_a4b_B Md lam h /\ &0 < Pstar /\ Pstar pow 2 <= &2 * ns_a4b_W Md Pstar lam h /\
         &300 * (abs(ns_a4b_al1 lam) + abs(ns_a4b_al2 lam)) <= &1 / &1000 /\
         &1560 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) <= &1 / &1000 /\
         &75 * lam * (abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta)) <=
         &1 / &1000 /\
         abs(ns_l49r_a1 Md Pstar lam h eta) <= lam pow 20 /\
         abs(ns_l49r_a2 Md Pstar lam h eta) <= lam pow 20 /\
         lam pow 20 <= &1 / &1000000 /\
         &100 * lam * ns_l49r_K2 Md / ns_a4b_W Md Pstar lam h <= &1 / &1000 /\
         &5 / &6 * lam + lam * ((ns_l49r_Td Md + &2) * exp(&6 / &5 * (ns_l49r_Td Md + &2))) +
         &125 * lam * exp(--(&26)) + &25 / &2 * lam * exp(--(&26)) * (&53 + &8 * log(inv lam)) <=
         &1 / &100 /\
         exp(&2 * lam * ns_l49r_Tw lam) <= &21 / &20`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4b_B Md lam h` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_LAMC_B THEN EXISTS_TAC `Pstar:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Pstar /\ lam < &1 / &1000` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_a4b_B Md lam h` THEN REWRITE_TAC[ns_a4b_B] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_LAMC_LOG) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_LAMC_W) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_LAMC_ALGA) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_A_EST) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ns_a4b_lamc Md Pstar lam` THEN REWRITE_TAC[ns_a4b_lamc] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `eta:real` o CONJUNCT2) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&33 * lam pow 21 <= lam pow 20 /\ &2 * lam pow 21 <= lam pow 20`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4B_POW21_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_l49r_a1 Md Pstar lam h eta) <= lam pow 20 /\
                abs(ns_l49r_a2 Md Pstar lam h eta) <= lam pow 20 /\
                lam pow 20 <= &1 / &1000000` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `lam / &1000` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `lam * (abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta)) <=
                lam * (&2 / &1000000)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC);;

(* The pointwise bounds of MOMENTS on |eta| <= 1.                              *)
let NS_T46A4B_MOM_POINT = prove
 (`!Md Pstar lam h eta.
     &1 <= Md /\ &1 <= Pstar /\ &0 < lam /\ &0 < h /\ &2 * h < lam /\ ns_a4b_lamc Md Pstar lam /\
     abs eta <= &1
     ==> &9 / &10 <= ns_l49r_Amp Md Pstar lam h eta /\
         ns_l49r_Amp Md Pstar lam h eta <= &6 / &5 /\
         abs(ns_l49r_c1 Md Pstar lam h eta) <= lam pow 20 /\
         abs(ns_l49r_c2 Md Pstar lam h eta) <= lam pow 20 /\
         abs(ns_l49r_a1 Md Pstar lam h eta) <= lam pow 20 /\
         abs(ns_l49r_a2 Md Pstar lam h eta) <= lam pow 20 /\
         ns_l49r_dbound (ns_l49r_Amp Md Pstar lam h) eta (lam rpow (&3 / &4)) /\
         ns_l49r_dbound (ns_l49r_c1 Md Pstar lam h) eta (lam pow 20) /\
         ns_l49r_dbound (ns_l49r_c2 Md Pstar lam h) eta (lam pow 20) /\
         ns_l49r_dbound (ns_l49r_a1 Md Pstar lam h) eta (lam pow 20) /\
         ns_l49r_dbound (ns_l49r_a2 Md Pstar lam h) eta (lam pow 20)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_MOM_HYPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_LAMC_ALGA) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_LAMC_W) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_A_EST) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ns_a4b_lamc Md Pstar lam` THEN REWRITE_TAC[ns_a4b_lamc] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `eta:real` o CONJUNCT2) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&49 * lam pow 21 <= lam pow 20 /\ &3 * lam pow 21 <= lam pow 20`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4B_POW21_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_dbound (ns_l49r_a1 Md Pstar lam h) eta (lam pow 20) /\
                ns_l49r_dbound (ns_l49r_a2 Md Pstar lam h) eta (lam pow 20)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4B_DBOUND_MONO THENL
     [EXISTS_TAC `&49 * lam pow 21`; EXISTS_TAC `&3 * lam pow 21`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?D1 D2. (ns_l49r_a1 Md Pstar lam h has_real_derivative D1) (atreal eta) /\
                        abs D1 <= lam pow 20 /\
                        (ns_l49r_a2 Md Pstar lam h has_real_derivative D2) (atreal eta) /\
                        abs D2 <= lam pow 20` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_l49r_dbound (ns_l49r_a1 Md Pstar lam h) eta (lam pow 20)` THEN
    UNDISCH_TAC `ns_l49r_dbound (ns_l49r_a2 Md Pstar lam h) eta (lam pow 20)` THEN
    REWRITE_TAC[ns_l49r_dbound] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_l49r_a1 Md Pstar lam h eta) <= &1 /\ abs(ns_l49r_a2 Md Pstar lam h eta) <= &1 /\
                abs eta < &2` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `abs(ns_l49r_a1 Md Pstar lam h eta) <= lam pow 20` THEN
    UNDISCH_TAC `abs(ns_l49r_a2 Md Pstar lam h eta) <= lam pow 20` THEN
    UNDISCH_TAC `lam pow 20 <= &1 / &1000000` THEN UNDISCH_TAC `abs eta <= &1` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_AMP_RANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_l49r_K2 Md /\ exp(--(&26)) <= &1 /\
                (&6000 + &80 * ns_l49r_K2 Md / Pstar pow 2) * lam * (&1 + log(inv lam)) <=
                lam rpow (&3 / &4) /\
                &0 <= abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h) /\
                abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h) <= lam pow 20 / &4 /\
                &0 <= abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta) /\
                abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta) <= &35 /\
                &0 <= abs D1 + abs D2 /\ abs D1 + abs D2 <= &52` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `Md:real` NS_T46A4B_K2_POS) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC;
      UNDISCH_TAC `ns_a4b_lamc Md Pstar lam` THEN REWRITE_TAC[ns_a4b_lamc] THEN STRIP_TAC;
      REAL_ARITH_TAC;
      UNDISCH_TAC `abs(ns_a4b_ga1 Md Pstar lam h) <= lam pow 20 / &8` THEN
      UNDISCH_TAC `abs(ns_a4b_ga2 Md Pstar lam h) <= lam pow 20 / &8` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      UNDISCH_TAC `abs(ns_l49r_a1 Md Pstar lam h eta) <= &1` THEN
      UNDISCH_TAC `abs(ns_l49r_a2 Md Pstar lam h eta) <= &1` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      UNDISCH_TAC `abs D1 <= lam pow 20` THEN UNDISCH_TAC `abs D2 <= lam pow 20` THEN
      UNDISCH_TAC `lam pow 20 <= &1 / &1000000` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_dbound (ns_l49r_Amp Md Pstar lam h) eta (lam rpow (&3 / &4)) /\
                lam rpow (&3 / &4) <= &1` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`lam:real`; `log(inv lam)`;
                  `abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)`;
                  `ns_l49r_K2 Md`; `ns_a4b_W Md Pstar lam h`; `Pstar:real`;
                  `abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta)`;
                  `abs D1 + abs D2`; `exp(--(&26))`] NS_T46A4B_AMPB) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46A4B_DBOUND_MONO THEN
    EXISTS_TAC
     `&3745 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) +
      &5 / &2 *
      (&208 * (abs(ns_a4b_ga1 Md Pstar lam h) + abs(ns_a4b_ga2 Md Pstar lam h)) pow 2 +
       &16 * lam * ns_l49r_K2 Md / ns_a4b_W Md Pstar lam h +
       lam * exp(--(&26)) * (&262 + &32 * log(inv lam)) +
       &24 * lam * (abs(ns_l49r_a1 Md Pstar lam h eta) + abs(ns_l49r_a2 Md Pstar lam h eta)) +
       &16 * lam * (abs D1 + abs D2))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4B_AMP_DERIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`; `lam rpow (&3 / &4)`]
               NS_T46A4B_C_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&9 / &10 <= ns_l49r_Amp Md Pstar lam h eta` THEN
    UNDISCH_TAC `lam rpow (&3 / &4) <= &1` THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f23: the remaining conjuncts of MOMENTS (G2 and the amplitude   *)
(* discriminant nondegenerate, the regularity via NS_T46L49R_AMPREG_COND,   *)
(* M = J = 0 beyond xv, S(oo) = 0, the angular identity) and the theorem.   *)
(* ========================================================================= *)

(* G2 <> 0 and G1^2 - G2 G0 > 0 on |eta| < 2 in the regime.                  *)
let NS_T46A4B_G_NONDEG = prove
 (`!Md Pstar lam h eta.
     &1 <= Md /\ &1 <= Pstar /\ &0 < lam /\ &0 < h /\ &2 * h < lam /\ ns_a4b_lamc Md Pstar lam /\
     abs eta < &2
     ==> ~(ns_l49r_G2 Md Pstar lam h eta = &0) /\
         &0 < ns_l49r_G1 Md Pstar lam h eta pow 2 -
              ns_l49r_G2 Md Pstar lam h eta * ns_l49r_G0 Md Pstar lam h eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_MOM_HYPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_AMP_RANGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `abs(ns_l49r_a1 Md Pstar lam h eta) <= lam pow 20` THEN
    UNDISCH_TAC `abs(ns_l49r_a2 Md Pstar lam h eta) <= lam pow 20` THEN
    UNDISCH_TAC `lam pow 20 <= &1 / &1000000` THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  ASM_SIMP_TAC[NS_T46A4B_G0_NORM] THEN REWRITE_TAC[NS_T46A4B_G_FORMS] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_W_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `eta:real` NS_T46A4B_F_BOUNDS) THEN STRIP_TAC THEN
  ABBREV_TAC `W = ns_a4b_W Md Pstar lam h` THEN
  ABBREV_TAC `f = ns_l49r_f eta` THEN
  ABBREV_TAC `P1 = ns_a4b_P1 Md Pstar lam h` THEN
  ABBREV_TAC `P2 = ns_a4b_P2 lam` THEN
  ABBREV_TAC `g0 = ns_a4b_g0 Md Pstar lam h eta` THEN
  ABBREV_TAC `mu = eta * (&1 + eta pow 2)` THEN
  SUBGOAL_THEN `&0 < W * f pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `(W * f pow 2 * mu * P1) pow 2 - (W * f pow 2 * P2) * (W * f pow 2 * g0) =
                (W * f pow 2) pow 2 * ((mu * P1) pow 2 - P2 * g0) /\
                W * f pow 2 * P2 = (W * f pow 2) * P2` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT]]);;

(* The amplitudes are regular (e = 1) in the regime.                          *)
let NS_T46A4B_AMPREG = prove
 (`!Md Pstar lam h.
     &1 <= Md /\ &1 <= Pstar /\ &0 < lam /\ &0 < h /\ &2 * h < lam /\ ns_a4b_lamc Md Pstar lam
     ==> ns_l49r_ampreg (&1) (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                        (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h)
                        (ns_l49r_a2 Md Pstar lam h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4b_B Md lam h /\ &0 < Pstar` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `&0`] NS_T46A4B_MOM_HYPS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49R_AMPREG_COND THEN
  MAP_EVERY EXISTS_TAC
   [`ns_a4b_D0 Md Pstar lam h`; `ns_a4b_Z1 Md Pstar lam h`;
    `&5 / &6 * Pstar pow 2 + ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)`;
    `ns_a4b_TX Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y))`;
    `ns_a4b_TX Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4)`;
    `ns_a4b_XB Md Pstar lam h (ns_l49r_B1 Md lam)`;
    `ns_a4b_XB Md Pstar lam h (ns_l49r_B2 Md lam)`;
    `ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B1 Md lam y pow 2)`;
    `ns_a4b_XB Md Pstar lam h (\y. ns_l49r_B2 Md lam y pow 2)`] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[NS_T46A4B_IOLD];
    GEN_TAC THEN ASM_SIMP_TAC[NS_T46A4B_ETOT_FORM] THEN REWRITE_TAC[ns_a4b_bumps] THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_G_NONDEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_MOM_HYPS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_A_EST) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `ns_a4b_lamc Md Pstar lam` THEN REWRITE_TAC[ns_a4b_lamc] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `eta:real` o CONJUNCT2) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_NE THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `abs(ns_l49r_a1 Md Pstar lam h eta) <= lam pow 20` THEN
      UNDISCH_TAC `lam pow 20 <= &1 / &1000000` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `abs(ns_l49r_a2 Md Pstar lam h eta) <= lam pow 20` THEN
      UNDISCH_TAC `lam pow 20 <= &1 / &1000000` THEN REAL_ARITH_TAC]]);;

(* The specific maps in template form with the Cramer corrections.            *)
let NS_T46A4B_FN_UN_FORMS = prove
 (`!Md Pstar lam h.
     ns_l49r_Fn Md Pstar lam h =
     ns_l49r_FT Md Pstar lam h (ns_l49r_a1 Md Pstar lam h) (ns_l49r_a2 Md Pstar lam h) /\
     ns_l49r_Un Md Pstar lam h =
     ns_l49r_UT Md Pstar lam h (ns_l49r_Amp Md Pstar lam h)
       (\e. ns_l49r_cc1 Md Pstar lam h (ns_l49r_Amp Md Pstar lam h e) e)
       (\e. ns_l49r_cc2 Md Pstar lam h (ns_l49r_Amp Md Pstar lam h e) e)
       (ns_l49r_a1 Md Pstar lam h) (ns_l49r_a2 Md Pstar lam h)`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_l49r_Fn; ns_l49r_FT; ns_l49r_E]; ALL_TAC] THEN
  SUBGOAL_THEN `(\e. ns_l49r_cc1 Md Pstar lam h (ns_l49r_Amp Md Pstar lam h e) e) =
                ns_l49r_c1 Md Pstar lam h /\
                (\e. ns_l49r_cc2 Md Pstar lam h (ns_l49r_Amp Md Pstar lam h e) e) =
                ns_l49r_c2 Md Pstar lam h` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_l49r_c1; ns_l49r_c2]; ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_Un; ns_l49r_UT; ns_l49r_U]);;

(* M = J = 0 beyond xv.                                                         *)
let NS_T46A4B_MOM_XV = prove
 (`!Md Pstar lam h x eta.
     ns_a4b_B Md lam h /\ &0 < Pstar /\ ns_l49r_xv Md lam <= x
     ==> ns_momM (ns_l49r_Un Md Pstar lam h) x eta = &0 /\
         ns_momJ (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NS_T46A4B_FN_UN_FORMS] THEN
  ASM_SIMP_TAC[NS_T46A4B_M_XV; NS_T46A4B_J_XV]);;

(* S(oo) = 0 and the renormalized angular identity on |eta| <= 1.             *)
let NS_T46A4B_MOM_SANG = prove
 (`!Md Pstar lam h eta.
     &1 <= Md /\ &1 <= Pstar /\ &0 < lam /\ &0 < h /\ &2 * h < lam /\ ns_a4b_lamc Md Pstar lam /\
     abs eta <= &1
     ==> ((\x. ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta) ---> &0)
           at_posinfinity /\
         (\x. ns_profH (ns_l49r_Fn Md Pstar lam h) x eta -
              sqrt(&2 * x) * ns_l49r_cex Md Pstar lam h * x rpow (--(&1 / &2 + h)))
           real_integrable_on {x | &0 <= x} /\
         real_integral {x | &0 <= x}
           (\x. ns_profH (ns_l49r_Fn Md Pstar lam h) x eta -
                sqrt(&2 * x) * ns_l49r_cex Md Pstar lam h * x rpow (--(&1 / &2 + h))) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_MOM_HYPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_S_INF) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_l49r_SA Md Pstar lam h (ns_l49r_Amp Md Pstar lam h eta) eta = &0`
    (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_G_NONDEG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `abs eta <= &1` THEN REAL_ARITH_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC NS_T46A4B_AMP_ROOT THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_NEUTRAL) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ns_a4b_lamc Md Pstar lam` THEN REWRITE_TAC[ns_a4b_lamc] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_T7_GE4) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_a1 Md Pstar lam h`;
                `ns_l49r_a2 Md Pstar lam h`; `eta:real`] NS_T46A4B_ANGULAR_X) THEN
  ASM_REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL NS_T46A4B_FN_UN_FORMS))] THEN
  MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE; REAL_INTEGRAL_UNIQUE]);;

(* ------------------------------------------------------------------------- *)
(* NS_T46L49R_MOMENTS.                                                       *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49R_MOMENTS = prove
 (`ns_l49r_ev (\Md Pstar lam h.
     &4 <= ns_l49r_T7 lam h /\
     (?e. ns_l49r_ampreg e (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                         (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h)
                         (ns_l49r_a2 Md Pstar lam h)) /\
     (!eta. abs eta <= &1
            ==> &9 / &10 <= ns_l49r_Amp Md Pstar lam h eta /\
                ns_l49r_Amp Md Pstar lam h eta <= &6 / &5 /\
                abs(ns_l49r_c1 Md Pstar lam h eta) <= lam pow 20 /\
                abs(ns_l49r_c2 Md Pstar lam h eta) <= lam pow 20 /\
                abs(ns_l49r_a1 Md Pstar lam h eta) <= lam pow 20 /\
                abs(ns_l49r_a2 Md Pstar lam h eta) <= lam pow 20 /\
                ns_l49r_dbound (ns_l49r_Amp Md Pstar lam h) eta (lam rpow (&3 / &4)) /\
                ns_l49r_dbound (ns_l49r_c1 Md Pstar lam h) eta (lam pow 20) /\
                ns_l49r_dbound (ns_l49r_c2 Md Pstar lam h) eta (lam pow 20) /\
                ns_l49r_dbound (ns_l49r_a1 Md Pstar lam h) eta (lam pow 20) /\
                ns_l49r_dbound (ns_l49r_a2 Md Pstar lam h) eta (lam pow 20)) /\
     (!x eta. ns_l49r_xv Md lam <= x /\ abs eta <= &1
              ==> ns_momM (ns_l49r_Un Md Pstar lam h) x eta = &0 /\
                  ns_momJ (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta = &0) /\
     (!eta. abs eta <= &1
            ==> ((\x. ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta)
                 ---> &0) at_posinfinity /\
                (\x. ns_profH (ns_l49r_Fn Md Pstar lam h) x eta -
                     sqrt(&2 * x) * ns_l49r_cex Md Pstar lam h * x rpow (--(&1 / &2 + h)))
                  real_integrable_on {x | &0 <= x} /\
                real_integral {x | &0 <= x}
                  (\x. ns_profH (ns_l49r_Fn Md Pstar lam h) x eta -
                       sqrt(&2 * x) * ns_l49r_cex Md Pstar lam h * x rpow (--(&1 / &2 + h))) =
                &0))`,
  MATCH_MP_TAC NS_T46A4B_EV_INTRO THEN
  MAP_EVERY X_GEN_TAC [`Md:real`; `Pstar:real`] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46A4B_EVL_MONO THEN EXISTS_TAC `\lam. ns_a4b_lamc Md Pstar lam` THEN
  ASM_SIMP_TAC[NS_T46A4B_EVL_LAMC] THEN
  X_GEN_TAC `lam:real` THEN BETA_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `h:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4b_B Md lam h /\ &0 < Pstar` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `&0`] NS_T46A4B_MOM_HYPS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ns_a4b_B Md lam h` THEN SIMP_TAC[ns_a4b_B];
    EXISTS_TAC `&1` THEN MATCH_MP_TAC NS_T46A4B_AMPREG THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46A4B_MOM_POINT THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:real`; `eta:real`] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_T46A4B_MOM_XV THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46A4B_MOM_SANG THEN
    ASM_REWRITE_TAC[]]);;

