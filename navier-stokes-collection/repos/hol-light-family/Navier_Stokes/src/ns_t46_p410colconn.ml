(* ========================================================================= *)
(* File ns_t46_p410colconn.ml: the uniform analytic collar of the            *)
(* constructed App B profile (p410b_cF, p410b_cU of ns_t46_p410b_core.ml),   *)
(* NS_T46P410B_COLLAR_CONN.                                                  *)
(*                                                                           *)
(* Route.  NS_T46P410B_COLLAR_REP (ns_t46_p410col.ml) with the               *)
(* reparametrisation g = p410b_psi t1 k0 Lam (smooth, 0 <= psi X <= X, by    *)
(* NS_T46P410B_PSI_PROPS) gives the collar of the natural profile at        *)
(* (psi(X), eta); on X < c = X0 e^t1 (X0 = 4 / Lam, c <= 12) the            *)
(* constructed profile agrees with it (NS_T46P410B_CONS_AGREE), hence so do  *)
(* the pressures and V0 / X (NS_T46P410_PRESS_LOCAL, NS_T46P410_V0X_LOCAL),  *)
(* and NS_T46P410_COLLAR_TRANSFER transfers the collar on [0, Xan],         *)
(* Xan < c.                                                                  *)
(* ========================================================================= *)

needs "src/ns_t46_p410b_core2.ml";;
needs "src/ns_t46_p410col.ml";;

prioritize_real();;

type_invention_error := true;;

(* The first-collar end X0 e^t1 is positive and at most 12.                 *)
let NS_T46P410CC_END = prove
 (`!t1 Lam. &1 < &3 * Lam /\ t1 <= log(&3 * Lam)
            ==> &0 < &4 / Lam * exp t1 /\ &4 / Lam * exp t1 <= &12`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&4 / Lam * exp(log(&3 * Lam))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `exp(log(&3 * Lam)) = &3 * Lam` SUBST1_TAC THENL
     [MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD]);;

let NS_T46P410B_COLLAR_CONN = prove
 (`!h (Pi0:real->real) j0 sg Lam C (Cf:num list->real) (Phi:real^2->real^1) (u:real^2->real^1)
    t1 k0 tau K (Zs:real->real) Xan.
     &0 < h /\ h < &1 / &100 /\ &0 < sg /\ &0 < Lam /\ &0 < C /\
     (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pi0 o drop)) /\
     (?Om G. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\ G holomorphic_on Om /\
             (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(Pi0 eta))) /\
     p410_natprof h Pi0 j0 sg Lam C Cf Phi u /\
     &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < Xan /\ Xan < &4 / Lam * exp t1 /\ Lam * Xan <= &41 / &10
     ==> ns_p55_uniform_collar h Xan
           (p410b_cF t1 k0 Lam (p410_natF h j0 sg Lam C Phi))
           (p410b_cU t1 k0 tau Lam K Zs (p410_natF h j0 sg Lam C Phi) (p410_natU j0 Lam u))
           (p410_press Pi0 (p410b_cF t1 k0 Lam (p410_natF h j0 sg Lam C Phi)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `Lam:real`] NS_T46P410CC_END) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                `p410_natF h j0 sg Lam C Phi`; `p410_natU j0 Lam u`] NS_T46P410B_CONS_AGREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "agF") (CONJUNCTS_THEN2 (LABEL_TAC "agU") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`;
                 `Cf:num list->real`; `Phi:real^2->real^1`; `u:real^2->real^1`;
                 `p410b_psi t1 k0 Lam`; `Xan:real`] NS_T46P410B_COLLAR_REP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `X:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= p410b_psi t1 k0 Lam X /\ p410b_psi t1 k0 Lam X <= X`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN TRANS_TAC REAL_LE_TRANS `Lam * Xan` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MATCH_MP_TAC NS_T46P410_COLLAR_TRANSFER THEN
  MAP_EVERY EXISTS_TAC
   [`\w:real^2. p410_natF h j0 sg Lam C Phi (vector[p410b_psi t1 k0 Lam (w$1); w$2])`;
    `\w:real^2. p410_natU j0 Lam u (vector[p410b_psi t1 k0 Lam (w$1); w$2])`;
    `p410_press Pi0
       (\w:real^2. p410_natF h j0 sg Lam C Phi (vector[p410b_psi t1 k0 Lam (w$1); w$2]))`;
    `&4 / Lam * exp t1`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w:real^2. w$1 < &4 / Lam * exp t1
               ==> p410b_cF t1 k0 Lam (p410_natF h j0 sg Lam C Phi) w =
                   (\w:real^2. p410_natF h j0 sg Lam C Phi
                                 (vector[p410b_psi t1 k0 Lam (w$1); w$2])) w /\
                   p410b_cU t1 k0 tau Lam K Zs (p410_natF h j0 sg Lam C Phi) (p410_natU j0 Lam u) w =
                   (\w:real^2. p410_natU j0 Lam u (vector[p410b_psi t1 k0 Lam (w$1); w$2])) w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN BETA_TAC THEN CONJ_TAC THENL
     [USE_THEN "agF" MATCH_MP_TAC; USE_THEN "agU" MATCH_MP_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `p410b_cF t1 k0 Lam (p410_natF h j0 sg Lam C Phi)`;
                 `\w:real^2. p410_natF h j0 sg Lam C Phi (vector[p410b_psi t1 k0 Lam (w$1); w$2])`;
                 `&4 / Lam * exp t1`] NS_T46P410_PRESS_LOCAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`h:real`;
                 `p410b_cU t1 k0 tau Lam K Zs (p410_natF h j0 sg Lam C Phi) (p410_natU j0 Lam u)`;
                 `\w:real^2. p410_natU j0 Lam u (vector[p410b_psi t1 k0 Lam (w$1); w$2])`;
                 `&4 / Lam * exp t1`] NS_T46P410_V0X_LOCAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[]);;

