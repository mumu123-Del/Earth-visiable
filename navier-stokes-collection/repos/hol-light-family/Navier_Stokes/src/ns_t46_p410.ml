(* ========================================================================= *)
(* Unit ns_t46_p410: the assembly of Proposition 4.10 of the paper (the      *)
(* inner axis profile, Appendix B), NS_PROP_4_10.                            *)
(*                                                                           *)
(* The proof of NS_PROP_4_10 (fragment f4) uses the four component           *)
(* statements of Appendix B:                                                 *)
(*   NS_T46P410_B1, NS_T46P410_B2 (unit ns_t46_p410a: B.1 and Prop B.2),     *)
(*   NS_T46P410_B3B6 (unit ns_t46_p410b: Props B.3-B.6 and (B.32)),          *)
(*   NS_T46P410_B7B8 (unit ns_t46_p410c: (B.33)-(B.34) and Prop B.8).        *)
(* The interface definitions p410_* and the generic tools are in             *)
(* ns_t46_p410_base.ml (fragments f0, f2, f3).                               *)
(* ========================================================================= *)

needs "src/ns_t46_p410_base.ml";;
needs "src/ns_t46_p410a.ml";;
needs "src/ns_t46_p410b.ml";;
needs "src/ns_t46_p410c.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f4: the assembly of Prop 4.10 from the components (Cor B.10 and  *)
(* the proof of Prop 4.10): the inner part (stage2) is unchanged by the      *)
(* continuation of B.7-B.8 beyond Xi = 110 (locality of the moment form),    *)
(* the smooth pressure and V0 / X near [0, Xh] x [-1,1], and the order of    *)
(* choices (B.40).                                                           *)
(* ========================================================================= *)

let NS_T46P410_STAGE2_LOCAL = prove
 (`!h (Pi0:real->real) j0 Lam t1 Xan (Fp:real^2->real^1) (U:real^2->real^1)
    (F2:real^2->real^1) (U2:real^2->real^1).
     (!w:real^2. w$1 < &110 ==> F2 w = Fp w /\ U2 w = U w) /\
     p410_stage2 h Pi0 j0 Lam t1 Xan Fp U
     ==> p410_stage2 h Pi0 j0 Lam t1 Xan F2 U2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410_stage2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &110` ASSUME_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. X < &110
            ==> ns_pv F2 X eta = ns_pv Fp X eta /\ ns_pv U2 X eta = ns_pv U X eta /\
                ns_profa F2 X eta = ns_profa Fp X eta /\
                ns_profbs F2 U2 X eta = ns_profbs Fp U X eta /\
                ns_bp_T0thm h F2 U2 X eta = ns_bp_T0thm h Fp U X eta /\
                ns_bp_T0zm h F2 U2 (ns_bp_press Pi0 F2) X eta =
                ns_bp_T0zm h Fp U (ns_bp_press Pi0 Fp) X eta /\
                (ns_bp_relm h F2 U2 (ns_bp_press Pi0 F2) X eta <=>
                 ns_bp_relm h Fp U (ns_bp_press Pi0 Fp) X eta)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `F2:real^2->real^1`; `U2:real^2->real^1`; `Fp:real^2->real^1`;
                   `U:real^2->real^1`; `Pi0:real->real`; `&110`; `X:real`; `eta:real`]
                  NS_T46P410_LOCAL_MOMENT_FORM) THEN
    MP_TAC(ISPECL [`F2:real^2->real^1`; `Fp:real^2->real^1`; `&110`; `X:real`; `eta:real`]
                  NS_T46P410_LOCAL_PV) THEN
    MP_TAC(ISPECL [`U2:real^2->real^1`; `U:real^2->real^1`; `&110`; `X:real`; `eta:real`]
                  NS_T46P410_LOCAL_PV) THEN
    ASM_SIMP_TAC[ns_bp_relm];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. w$1 < &110
               ==> ns_bp_T0vecm h F2 U2 (ns_bp_press Pi0 F2) w =
                   ns_bp_T0vecm h Fp U (ns_bp_press Pi0 Fp) w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410_T0VECM_LOCAL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l X eta. X < &110
              ==> iterated_partial l (ns_bp_T0vecm h F2 U2 (ns_bp_press Pi0 F2)) (vector[X; eta]) =
                  iterated_partial l (ns_bp_T0vecm h Fp U (ns_bp_press Pi0 Fp)) (vector[X; eta])`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:num list`; `ns_bp_T0vecm h F2 U2 (ns_bp_press Pi0 F2)`;
                   `ns_bp_T0vecm h Fp U (ns_bp_press Pi0 Fp)`; `{w:real^2 | w$1 < &110}`]
                  NS_T46P410_ITERATED_PARTIAL_LOCAL_OPEN) THEN
    ASM_SIMP_TAC[NS_T46P410_HALFPLANE_OPEN; IN_ELIM_THM; VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55_uniform_collar h Xan F2 U2 (p410_press Pi0 F2)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410_COLLAR_TRANSFER THEN
    MAP_EVERY EXISTS_TAC [`Fp:real^2->real^1`; `U:real^2->real^1`;
                          `p410_press Pi0 (Fp:real^2->real^1)`; `&110`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`Pi0:real->real`; `F2:real^2->real^1`; `Fp:real^2->real^1`; `&110`]
                    NS_T46P410_PRESS_LOCAL) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`h:real`; `U2:real^2->real^1`; `U:real^2->real^1`; `&110`]
                    NS_T46P410_V0X_LOCAL) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam < &110` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    (* axis value *)
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    (* T0 = 0 on (0, Xa] *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `X < &110` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    (* relaxed cone *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    (* vs > 2 on the first collar *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `X < &110` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    (* the margin at Xa *)
    EXISTS_TAC `cex:real` THEN ASM_SIMP_TAC[];
    (* the factorization (4.33) *)
    MAP_EVERY EXISTS_TAC [`eps:real`; `ga:real^1->real^1`; `Ba:real^2->real^2`; `c:real`] THEN
    SUBGOAL_THEN `!X. X <= &4 / Lam * exp eps ==> X < &110` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      EXISTS_TAC `W:real^1->bool` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      EXISTS_TAC `W':real^2->bool` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(vector[X; eta]:real^2)$1 < &110` ASSUME_TAC THENL
       [REWRITE_TAC[VECTOR_2] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(vector[X; eta]:real^2)$1 < &110` ASSUME_TAC THENL
       [REWRITE_TAC[VECTOR_2] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ns_bp_T0vecm h F2 U2 (ns_bp_press Pi0 F2) (vector[X; eta]) =
                    ns_bp_T0vecm h Fp U (ns_bp_press Pi0 Fp) (vector[X; eta])`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `rpow`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_TAC `m:num`)) THEN
      MAP_EVERY EXISTS_TAC [`C1:real`; `m:num`] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `X < &110` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    (* the uniform analytic collar *)
    ASM_REWRITE_TAC[]]);;

(* The smooth pressure and V0 / X are smooth near [0, b] x [-1,1] when the  *)
(* profile is, and the pressure equals Pi0 + Cp there.                       *)
let NS_T46P410_SMOOTH_PACK = prove
 (`!h (Pi0:real->real) (Fp:real^2->real^1) (U:real^2->real^1) b V O.
     &0 < h /\ h < &1 / &100 /\ &0 < b /\ open V /\ ns_bp_cstrip (&0) b SUBSET V /\
     smooth_map_on V Fp /\ smooth_map_on V U /\
     open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pi0 o drop)
     ==> ?W. open W /\ ns_bp_cstrip (&0) b SUBSET W /\
             smooth_map_on W Fp /\ smooth_map_on W U /\
             smooth_map_on W (p410_press Pi0 Fp) /\
             smooth_map_on W (\w:real^2. lift(ns_profV0X h U (w$1) (w$2))) /\
             (!X eta. &0 <= X /\ X <= b /\ abs eta <= &1
                      ==> ns_pv (p410_press Pi0 Fp) X eta = Pi0 eta + ns_momCp Fp X eta)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `&0`; `b:real`] NS_T46P410_CSTRIP_BOX2) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `O:real^1->bool` NS_T46P410_LINE_THICK) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `e = min e1 e2` THEN
  SUBGOAL_THEN `&0 < e /\ e <= e1 /\ e <= e2 /\ e <= &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_box (&0 - e) (b + e) (&1 + e) SUBSET V` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_box (&0 - e1) (b + e1) (&1 + e1)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `ns_bp_box (&0 - e) (b + e) (&1 + e)` THEN
  REWRITE_TAC[NS_T46P410_BOX_OPEN] THEN
  SUBGOAL_THEN `ns_bp_cstrip (&0) b SUBSET ns_bp_box (&0 - e) (b + e) (&1 + e)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; ns_bp_cstrip; ns_bp_box; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_bp_box (&0 - e) (b + e) (&1 + e)) (Fp:real^2->real^1) /\
                smooth_map_on (ns_bp_box (&0 - e) (b + e) (&1 + e)) (U:real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. abs t < &1 + e ==> lift t IN O` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 - e < &0 /\ &0 < b + e /\ &1 + e <= &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410_PRESS_SMOOTH THEN EXISTS_TAC `O:real^1->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410_V0X_SMOOTH THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410_PRESS_EQ THEN
    EXISTS_TAC `ns_bp_box (&0 - e) (b + e) (&1 + e)` THEN
    ASM_REWRITE_TAC[NS_T46P410_BOX_OPEN] THEN
    REWRITE_TAC[IN_REAL_INTERVAL; ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410_XH_GT = prove
 (`!C Pstar. &1 <= C /\ exp(&10) < Pstar
             ==> &110 < (&110 * (C * Pstar) pow 10) * exp(--(&5))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `&10` REAL_EXP_LE_X) THEN DISCH_TAC THEN
  SUBGOAL_THEN `exp(&10) <= C * Pstar` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * Pstar` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `C * Pstar <= (C * Pstar) pow 10` ASSUME_TAC THENL
   [SUBGOAL_THEN `(C * Pstar) pow 10 = (C * Pstar) * (C * Pstar) pow 9` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN REWRITE_TAC[ARITH]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(&5) <= (C * Pstar) pow 10 * exp(--(&5))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&10) * exp(--(&5))` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `&5` REAL_EXP_LE_X) THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN ASM_REAL_ARITH_TAC);;

(* Cor B.10: the inner part [0, 110) of stage2 and the continuation of      *)
(* stage3 give the conclusion of Prop 4.10 for one amplitude C, with the    *)
(* pressure Pii = Pi0 + Cp (smooth across the axis).                         *)
let NS_T46P410_FINAL = prove
 (`!h (Pi0:real->real) Pstar j0 Lam C t1 Xan (Fp:real^2->real^1) (U:real^2->real^1)
    (F2:real^2->real^1) (U2:real^2->real^1).
     &0 < h /\ h < &1 / &100 /\ &0 < j0 /\
     &110 < (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
     (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
          smooth_map_on O (lift o Pi0 o drop)) /\
     p410_stage2 h Pi0 j0 Lam t1 Xan Fp U /\ p410_stage3 h Pi0 Pstar C Fp U F2 U2
     ==> ns_bp_inner h Pi0 Pstar Lam C t1 Xan F2 U2 (p410_press Pi0 F2) /\
         ns_bp_inner_x h Xan F2 U2 (p410_press Pi0 F2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410_stage2 h Pi0 j0 Lam t1 Xan F2 U2` MP_TAC THENL
   [MATCH_MP_TAC NS_T46P410_STAGE2_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`Fp:real^2->real^1`; `U:real^2->real^1`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `p410_stage3 h Pi0 Pstar C Fp U F2 U2` THEN REWRITE_TAC[p410_stage3] THEN
    STRIP_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[p410_stage2] th))) THEN
  UNDISCH_TAC `p410_stage3 h Pi0 Pstar C Fp U F2 U2` THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[p410_stage3] th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC o check (fun th ->
    is_exists(concl th) && fst(dest_var(fst(dest_exists(concl th)))) = "V")) THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `F2:real^2->real^1`; `U2:real^2->real^1`;
                 `(&110 * (C * Pstar) pow 10) * exp(--(&5))`; `V:real^2->bool`;
                 `O:real^1->bool`] NS_T46P410_SMOOTH_PACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `&110` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:real^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `Xan < (&110 * (C * Pstar) pow 10) * exp(--(&5))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `&110` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?V. open V /\ ns_bp_cstrip (&0) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) SUBSET V /\
        smooth_map_on V F2 /\ smooth_map_on V U2 /\ smooth_map_on V (p410_press Pi0 F2) /\
        smooth_map_on V (\w:real^2. lift(ns_profV0X h U2 (w$1) (w$2)))`
  ASSUME_TAC THENL
   [EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. &0 <= X /\ X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\ abs eta <= &1
            ==> &0 < ns_pv F2 X eta /\
                ns_pv (p410_press Pi0 F2) X eta = Pi0 eta + ns_momCp F2 X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [UNDISCH_TAC `!X eta. &0 <= X /\ X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
                           abs eta <= &1 ==> &0 < ns_pv F2 X eta` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `!X eta. &0 <= X /\ X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
                           abs eta <= &1
                           ==> ns_pv (p410_press Pi0 F2) X eta = Pi0 eta + ns_momCp F2 X eta` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. &4 / Lam < X /\ X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\ abs eta <= &1
            ==> ns_bp_relm h F2 U2 (ns_bp_press Pi0 F2) X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `X < &110` THENL
     [UNDISCH_TAC `!X eta. &4 / Lam < X /\ X < &110 /\ abs eta <= &1
                           ==> ns_bp_relm h F2 U2 (ns_bp_press Pi0 F2) X eta` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `!X eta. &110 <= X /\ X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
                           abs eta <= &1
                           ==> ns_bp_relm h F2 U2 (ns_bp_press Pi0 F2) X eta` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(X < &110)` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j0. &0 < j0 /\ !eta. abs eta <= &1 ==> ns_pv U2 (&0) eta = &4 * eta + j0`
  ASSUME_TAC THENL
   [EXISTS_TAC `j0:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xan:real`; `F2:real^2->real^1`; `U2:real^2->real^1`;
                 `p410_press Pi0 (F2:real^2->real^1)`] NS_T46P410_UCOLLAR_ANALYTIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_bp_inner; ns_bp_inner_x] THEN ASM_REWRITE_TAC[]);;

(* The order of choices (B.40) and the assembly of the components.          *)
let NS_T46P410_INNERX = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
     ==> ?Lam C0. &0 < Lam /\ &0 < C0 /\
         !C. C0 <= C
             ==> ?t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1).
                   ns_bp_inner h Pi0 Pstar Lam C t1 Xan Fi Ui Pii /\
                   ns_bp_inner_x h Xan Fi Ui Pii`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_outer] THEN STRIP_TAC THEN
  SUBGOAL_THEN `exp(&10) < Pstar /\ &1 < Pstar` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `&10` REAL_EXP_LE_X) THEN
    SUBGOAL_THEN `exp(&10) <= exp(exp Md + &10)` MP_TAC THENL
     [REWRITE_TAC[REAL_EXP_MONO_LE] THEN MP_TAC(SPEC `Md:real` REAL_EXP_POS_LT) THEN
      REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pstar:real`; `Pi0:real->real`] NS_T46P410_B7B8) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ep:real` (X_CHOOSE_THEN `dl:real` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `j0 = min (&1 / &20) (ep / &2)` THEN
  SUBGOAL_THEN `&0 < j0 /\ j0 <= &1 / &20 /\ &2 * j0 <= ep` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j0" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pstar:real`; `Pi0:real->real`; `j0:real`] NS_T46P410_B1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dls:real` (X_CHOOSE_THEN `sg:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`] NS_T46P410_B2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`Om:complex->bool`; `G:complex->complex`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Lam0:real` (X_CHOOSE_THEN `Cf:num list->real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `dls:real`;
                 `Cf:num list->real`; `ep:real`; `dl:real`] NS_T46P410_B3B6) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`Om:complex->bool`; `G:complex->complex`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Lam2:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Lam = max Lam0 Lam2` THEN
  SUBGOAL_THEN `&0 < Lam /\ Lam0 <= Lam /\ Lam2 <= Lam` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Lam" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Lam:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `p410_stage2`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (X_CHOOSE_THEN `C2:real` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Lam:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `p410_natprof`)) (concl th) &&
    not(can (find_term (aconv `p410_stage2`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C01:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `B:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `p410_stage3`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`Lam:real`; `max (max C01 C2) (max C3 (&1))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `C01 <= C /\ C2 <= C /\ C3 <= C /\ &1 <= C` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `C:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `p410_natprof`)) (concl th) &&
    not(can (find_term (aconv `p410_stage2`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Phi:real^2->real^1` (X_CHOOSE_TAC `u:real^2->real^1`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`C:real`; `Phi:real^2->real^1`; `u:real^2->real^1`] o
    check (fun th -> is_forall(concl th) && can (find_term (aconv `p410_stage2`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:real` (X_CHOOSE_THEN `Xan:real`
    (X_CHOOSE_THEN `Fp:real^2->real^1` (X_CHOOSE_THEN `U:real^2->real^1` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`C:real`; `Fp:real^2->real^1`; `U:real^2->real^1`] o
    check (fun th -> is_forall(concl th) && can (find_term (aconv `p410_stage3`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `F2:real^2->real^1` (X_CHOOSE_TAC `U2:real^2->real^1`)) THEN
  MAP_EVERY EXISTS_TAC [`t1:real`; `Xan:real`; `F2:real^2->real^1`; `U2:real^2->real^1`;
                        `p410_press Pi0 (F2:real^2->real^1)`] THEN
  MATCH_MP_TAC NS_T46P410_FINAL THEN
  MAP_EVERY EXISTS_TAC [`j0:real`; `Fp:real^2->real^1`; `U:real^2->real^1`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410_XH_GT THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Proposition 4.10 of the paper.                                            *)
(* ------------------------------------------------------------------------- *)

let NS_PROP_4_10 = prove
 (`!h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo
     ==> ?Lam C0. &0 < Lam /\ &0 < C0 /\
         !C. C0 <= C
             ==> ?t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1).
                   &0 < t1 /\ &4 / Lam < Xan /\
                   Xan < (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
                   (?V. open V /\
                        ns_bp_cstrip (&0) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) SUBSET V /\
                        smooth_map_on V Fi /\ smooth_map_on V Ui /\ smooth_map_on V Pii /\
                        smooth_map_on V (\w:real^2. lift(ns_profV0X h Ui (w$1) (w$2)))) /\
                   (!X eta. &0 <= X /\ X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
                            abs eta <= &1
                            ==> &0 < ns_pv Fi X eta /\
                                ns_pv Pii X eta = Pi0 eta + ns_momCp Fi X eta) /\
                   (?Om. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\
                         !X j g. &0 <= X /\ X <= Xan /\
                                 (g = Fi \/ g = Ui \/ g = Pii \/
                                  g = (\w:real^2. lift(ns_profV0X h Ui (w$1) (w$2))))
                                 ==> ?G. G holomorphic_on Om /\
                                         !eta. abs eta < &1
                                               ==> G(Cx eta) =
                                                   Cx(drop(iterated_partial (REPLICATE j 1) g
                                                                            (vector[X; eta])))) /\
                   (!X eta. &0 < X /\ X <= &4 / Lam /\ abs eta <= &1
                            ==> ns_bp_T0thm h Fi Ui X eta = &0 /\
                                ns_bp_T0zm h Fi Ui (ns_bp_press Pi0 Fi) X eta = &0) /\
                   (!X eta. &4 / Lam < X /\ X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
                            abs eta <= &1
                            ==> ns_bp_relm h Fi Ui (ns_bp_press Pi0 Fi) X eta) /\
                   (!X eta. &4 / Lam < X /\ X <= Xan /\ abs eta <= &1
                            ==> &2 < ns_profa Fi X eta +
                                     ns_profbs Fi Ui X eta pow 2 / ns_profa Fi X eta) /\
                   (?cex. &0 < cex /\
                          !eta. abs eta <= &1
                                ==> &0 < ns_profa Fi (&4 / Lam) eta /\
                                    &2 + cex < ns_profa Fi (&4 / Lam) eta +
                                               ns_profbs Fi Ui (&4 / Lam) eta pow 2 /
                                               ns_profa Fi (&4 / Lam) eta) /\
                   (?eps (ga:real^1->real^1) (Ba:real^2->real^2) c.
                      &0 < eps /\ &4 / Lam * exp eps <= Xan /\ &0 < c /\
                      (?W. open W /\ (!y. &0 <= y /\ y <= eps ==> lift y IN W) /\
                           smooth_map_on W ga) /\
                      &0 < drop(ga(lift(&0))) /\
                      (?W. open W /\ ns_bp_cstrip (&0) eps SUBSET W /\ smooth_map_on W Ba) /\
                      (!eta. abs eta <= &1
                             ==> Ba(vector[&0; eta]) =
                                 ns_pv Fi (&4 / Lam) eta %
                                 vector[ns_profa Fi (&4 / Lam) eta;
                                        --(ns_profbs Fi Ui (&4 / Lam) eta)]) /\
                      (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\ abs eta <= &1
                               ==> ns_bp_T0vecm h Fi Ui (ns_bp_press Pi0 Fi) (vector[X; eta]) =
                                   (exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                                    drop(ga(lift(log(X / (&4 / Lam)))))) %
                                   Ba(vector[log(X / (&4 / Lam)); eta])) /\
                      (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\ abs eta <= &1
                               ==> c * exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) <=
                                   norm(ns_bp_T0vecm h Fi Ui (ns_bp_press Pi0 Fi) (vector[X; eta]))) /\
                      (!l. ALL (\i. 1 <= i /\ i <= 2) l
                           ==> ?C m. !X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\
                                             abs eta < &1
                                             ==> norm(iterated_partial l
                                                          (ns_bp_T0vecm h Fi Ui (ns_bp_press Pi0 Fi))
                                                                       (vector[X; eta])) <=
                                                 C * exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                                                 log(X / (&4 / Lam)) rpow (--(&m)))) /\
                   (?eps. &0 < eps /\
                          !X eta. ((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--eps) <= X /\
                                  X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\ abs eta <= &1
                                  ==> ns_pv Ui X eta = &4 * eta /\
                                      ns_pv Fi X eta =
                                      ns_pv (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) X eta) /\
                   (!eta. abs eta <= &1
                          ==> let XR = &110 * (C * Pstar) pow 10 in
                              let Xh = XR * exp(--(&5)) in
                              ns_momM Ui Xh eta = ns_momM ns_bp_refU Xh eta /\
                              ns_momI Fi Xh eta = ns_momI (ns_bp_refF Pstar XR) Xh eta /\
                              ns_momJ Fi Ui Xh eta = ns_momJ (ns_bp_refF Pstar XR) ns_bp_refU Xh eta /\
                              ns_momS Fi Ui Xh eta = ns_momS (ns_bp_refF Pstar XR) ns_bp_refU Xh eta /\
                              ns_momCp Fi Xh eta = ns_momCp (ns_bp_refF Pstar XR) Xh eta) /\
                   ns_bp_inner_x h Xan Fi Ui Pii`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_T46P410_INNERX) THEN
  REWRITE_TAC[ns_bp_inner; GSYM CONJ_ASSOC]);;

