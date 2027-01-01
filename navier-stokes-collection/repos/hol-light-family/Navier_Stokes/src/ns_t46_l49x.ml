(* ========================================================================= *)
(* Unit ns_t46_l49x: Group X of Lemma 4.9, the theorems NS_T46L49_HEAT_EXT,  *)
(* NS_T46L49_COLLAR, NS_T46L49_A9, NS_T46L49_A8 and NS_T46L49_A10.           *)
(*                                                                           *)
(* NS_T46L49_HEAT_EXT is proved in the unit ns_t46_l49x_heat.ml and          *)
(* NS_T46L49_A9 in the unit ns_t46_flatprim.ml (both loaded below, the       *)
(* latter also provides the smoothness helpers NS_T46L49X_SL_ lemmas, the    *)
(* flat weight NS_T46L49X_FLATW_SMOOTH and the jet calculus); the fragments  *)
(* f1 onwards prove COLLAR, A8 and A10.                                      *)
(* ========================================================================= *)

needs "src/ns_t46_l49x_heat.ml";;
needs "src/ns_t46_flatprim.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f1: the terminal collar (A.12), theorem NS_T46L49_COLLAR.       *)
(* On [e^2 xt, e^3 xt) (xt = Xtail) the exterior form of ns_l49_ext gives   *)
(* E = Epow H(2d/X) f_o(y) with 1 - f_o = rho (1 - sigma((y - 1) / 2)); in  *)
(* u = log(Xb / X) = 3 - y this is exp(-4/u^2) times rho over the step's    *)
(* denominator at u/2, which is smooth in X once log X is replaced by the   *)
(* log of a smooth positive function equal to X for X >= xt.  (The         *)
(* smoothness helpers and the flat weight are in ns_t46_flatprim.ml.)       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The terminal factor near Xb = e^3 xt in the distance u = log(Xb / X).    *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_FLATW_DENOM_POS = prove
 (`!s. &0 < ns_bp_flatw (&1) (&1 - s) + ns_bp_flatw (&1) s`,
  GEN_TAC THEN REWRITE_TAC[ns_bp_flatw] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[REAL_EXP_POS_LT; REAL_ADD_LID; REAL_ADD_RID] THEN
  TRY(MATCH_MP_TAC REAL_LT_ADD THEN REWRITE_TAC[REAL_EXP_POS_LT]) THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L49X_FO_TERMINAL = prove
 (`!rho u. &0 < u
           ==> ns_l49_fo rho (&3 - u) =
               &1 - exp(--(&4) / u pow 2) *
                    (rho / (ns_bp_flatw (&1) (&1 - u / &2) + ns_bp_flatw (&1) (u / &2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49_fo; ns_l49_sig] THEN
  SUBGOAL_THEN `((&3 - u) - &1) / &2 = &1 - u / &2` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 - (&1 - u / &2) = u / &2` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `u / &2` NS_T46L49X_FLATW_DENOM_POS) THEN
  SUBGOAL_THEN `ns_bp_flatw (&1) (u / &2) = exp(--(&4) / u pow 2)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_bp_flatw] THEN COND_CASES_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    AP_TERM_TAC THEN UNDISCH_TAC `&0 < u` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SPEC_TAC(`exp(--(&4) / u pow 2)`, `E:real`) THEN
  SPEC_TAC(`ns_bp_flatw (&1) (&1 - u / &2)`, `A:real`) THEN
  CONV_TAC REAL_FIELD);;

let NS_T46L49X_LOG_TERMINAL = prove
 (`!xt X. &0 < xt /\ &0 < X ==> log(X / xt) = &3 - log((exp(&3) * xt) / X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < exp(&3) * xt` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_DIV; LOG_MUL; REAL_EXP_POS_LT; LOG_EXP] THEN
  REAL_ARITH_TAC);;

let NS_T46L49X_LOG_TERMINAL_POS = prove
 (`!xt X. &0 < X /\ X < exp(&3) * xt ==> &0 < log((exp(&3) * xt) / X)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]);;

(* A smooth positive function equal to X for X >= 2 a.                      *)
let NS_T46L49X_PSHIFT = prove
 (`!a. &0 < a
       ==> smooth_map_on (:real^1)
             (\x. lift(a + (drop x - a) * smooth_step((drop x - a) / a))) /\
           (!X. &0 < a + (X - a) * smooth_step((X - a) / a)) /\
           (!X. &2 * a <= X ==> a + (X - a) * smooth_step((X - a) / a) = X)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_ADD THEN REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN
    MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN
    SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift(drop x - a))` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_SL_SUB THEN
      REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST; LIFT_DROP; SMOOTH_MAP_ON_ID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_SL_COMP THEN
    REWRITE_TAC[OPEN_UNIV; SMOOTH_STEP_SMOOTH] THEN
    MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
    ASM_SIMP_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST; REAL_LT_IMP_NZ];
    GEN_TAC THEN
    MP_TAC(SPEC `(X - a) / a` SMOOTH_STEP_BOUNDS) THEN
    ASM_CASES_TAC `X <= a` THENL
     [SUBGOAL_THEN `smooth_step((X - a) / a) = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC SMOOTH_STEP_0 THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= (X - a) * smooth_step((X - a) / a)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `smooth_step((X - a) / a) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC SMOOTH_STEP_1 THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

(* The smooth factor g of the collar (A.12): rho over the denominator of    *)
(* the step, at u / 2, u = log(e^3 xt / X), for X >= xt.                     *)
let NS_T46L49X_COLLAR_G = prove
 (`!rho xt. &0 < xt
            ==> ?g:real->real.
                  smooth_map_on (:real^1) (lift o g o drop) /\
                  !X. xt <= X
                      ==> g X = rho / (ns_bp_flatw (&1) (&1 - log((exp(&3) * xt) / X) / &2) +
                                       ns_bp_flatw (&1) (log((exp(&3) * xt) / X) / &2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `xt / &2` NS_T46L49X_PSHIFT) THEN
  ASM_SIMP_TAC[REAL_HALF] THEN
  ABBREV_TAC `p = \X. xt / &2 + (X - xt / &2) * smooth_step((X - xt / &2) / (xt / &2))` THEN
  SUBGOAL_THEN `!X. xt / &2 + (X - xt / &2) * smooth_step((X - xt / &2) / (xt / &2)) = p X`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&2 * xt / &2 = xt`] THEN STRIP_TAC THEN
  EXISTS_TAC `\X:real. rho / (ns_bp_flatw (&1) (&1 - log((exp(&3) * xt) / (p:real->real) X) / &2) +
                              ns_bp_flatw (&1) (log((exp(&3) * xt) / p X) / &2))` THEN
  CONJ_TAC THENL
   [ALL_TAC; REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift(log((exp(&3) * xt) / (p:real->real)(drop x)) / &2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
    REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L49X_SL_LOG THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
      ASM_SIMP_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST; REAL_LT_IMP_NZ];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
  REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN
  SIMP_TAC[NS_T46L49X_FLATW_DENOM_POS; REAL_LT_IMP_NZ] THEN
  MATCH_MP_TAC NS_T46L49X_SL_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_T46L49X_SL_COMP THEN
  SIMP_TAC[OPEN_UNIV; NS_T46L49X_FLATW_SMOOTH; REAL_LT_01] THEN
  TRY(MATCH_MP_TAC NS_T46L49X_SL_SUB THEN REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* NS_T46L49_COLLAR: the terminal collar (A.12) of the exterior family.     *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49_COLLAR = prove
 (`!h Rstar xtail rho (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_l49_ext h Rstar xtail rho cinf Fo Uo ==> ns_bp_outer_term h Rstar xtail cinf Fo`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49_ext; ns_bp_outer_term] THEN STRIP_TAC THEN
  X_GEN_TAC `XR:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `XR:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < XR * xtail` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`rho:real`; `XR * xtail`] NS_T46L49X_COLLAR_G) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real->real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`exp(&2) * XR * xtail`; `g:real->real`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1 < exp(&2) /\ exp(&2) < exp(&3) /\ exp(&1 / &2) <= exp(&2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LT; REAL_EXP_MONO_LE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `XR * xtail <= X /\ &0 < X /\ exp(&1 / &2) * XR * xtail <= X`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 * (XR * xtail) <= exp(&2) * XR * xtail /\
                  exp(&1 / &2) * XR * xtail <= exp(&2) * XR * xtail`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_profE ((Fo:real->real^2->real^1) XR) X eta =
                ns_l49_Eext h rho (cinf XR) (XR * xtail) X eta` SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_l49_Eext] THEN
  REPEAT AP_TERM_TAC THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `XR * xtail <= X`)]) THEN
  MP_TAC(SPECL [`XR * xtail`; `X:real`] NS_T46L49X_LOG_TERMINAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NS_T46L49X_FO_TERMINAL THEN
  MATCH_MP_TAC NS_T46L49X_LOG_TERMINAL_POS THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f2: infrastructure for the exterior analysis (Lemma A.8, Prop  *)
(* A.10).  Copied from ns_t46_asm.ml (its fragment f2, renamed              *)
(* NS_T46L49X_BP_ names): open star boxes, smoothness, eta-derivatives of the *)
(* cumulative integrals (NS_T46L49X_BP_MOM_SMOOTH_DETA), partials of maps   *)
(* agreeing on closed boxes, half-line integrals.  New: iterated partials   *)
(* on closed boxes, a star box around [0, X0] x [-1, 1], the heat factor    *)
(* with a derivative sequence on the line (NS_T46L49X_HEAT_SEQ), and limits *)
(* of eta-derivatives (NS_T46L49X_DERIV_LIMIT).                              *)
(* ========================================================================= *)

let NS_T46L49X_BP_BOX_OPEN = prove
 (`!a b e. open(ns_bp_box a b e)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_bp_box a b e =
                {w:real^2 | w$1 > a} INTER {w | w$1 < b} INTER
                {w | w$2 < e} INTER {w | w$2 > --e}` SUBST1_TAC THENL
   [REWRITE_TAC[ns_bp_box; EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

let NS_T46L49X_BP_SCALE_BETWEEN = prove
 (`!s x. &0 <= s /\ s <= &1 ==> min (&0) x <= s * x /\ s * x <= max (&0) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:real`; `x:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&1 - s`; `x:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`s:real`; `--x`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&1 - s`; `--x`] REAL_LE_MUL) THEN
  ASM_CASES_TAC `&0 <= x` THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L49X_BP_BOX_STAR = prove
 (`!a b e. a < &0 /\ &0 < b ==> ns_bp_star(ns_bp_box a b e)`,
  REWRITE_TAC[ns_bp_star; ns_bp_box; IN_ELIM_THM; VECTOR_2; IN_REAL_INTERVAL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:real`; `(w:real^2)$1`] NS_T46L49X_BP_SCALE_BETWEEN) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49X_BP_CSTRIP_BOX = prove
 (`!W a b. open W /\ ns_bp_cstrip a b SUBSET W /\ a < b
           ==> ?e. &0 < e /\ ns_bp_box (a - e) b (&1 + e) SUBSET W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_cstrip a b`; `W:real^2->bool`] NS_T46L49X_THICKEN) THEN
  ASM_REWRITE_TAC[NS_T46L49X_CSTRIP_COMPACT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `vector[max a (min b ((y:real^2)$1)); max (-- &1) (min (&1) (y$2))]:real^2` THEN
  REWRITE_TAC[NS_T46L49X_IN_CSTRIP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist] THEN
  MP_TAC(ISPEC `vector[max a (min b ((y:real^2)$1));
                       max (-- &1) (min (&1) (y$2))] - y:real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L49X_BP_PD_COORD = prove
 (`!i k w. 1 <= k /\ k <= 2
           ==> drop(partial_derivative i (\y:real^2. lift(y$k)) w) = (basis i:real^2)$k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `linear (\y:real^2. lift(y$k))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LIFT_DROP]);;

let NS_T46L49X_BP_PD_MUL = prove
 (`!V (f:real^2->real^1) (g:real^2->real^1) i w.
     open V /\ smooth_map_on V f /\ smooth_map_on V g /\ w IN V
     ==> drop(partial_derivative i (\y. lift(drop(f y) * drop(g y))) w) =
         drop(f w) * drop(partial_derivative i g w) +
         drop(partial_derivative i f w) * drop(g w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. lift(drop((f:real^2->real^1) y) * drop((g:real^2->real^1) y))) =
                (\y. drop(f y) % g y)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_CMUL; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `f:real^2->real^1`; `g:real^2->real^1`; `w:real^2`]
                PARTIAL_DERIVATIVE_MUL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DROP_ADD; DROP_CMUL] THEN REAL_ARITH_TAC);;

let NS_T46L49X_BP_PD_CMUL = prove
 (`!V (f:real^2->real^1) c i w.
     open V /\ smooth_map_on V f /\ w IN V
     ==> drop(partial_derivative i (\y. lift(c * drop(f y))) w) =
         c * drop(partial_derivative i f w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. lift(c * drop((f:real^2->real^1) y))) = (\y. c % f y)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_CMUL; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `c:real`; `f:real^2->real^1`; `w:real^2`]
                PARTIAL_DERIVATIVE_CMUL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DROP_CMUL]);;

let NS_T46L49X_BP_PD_SUB = prove
 (`!V (f:real^2->real^1) (g:real^2->real^1) i w.
     open V /\ smooth_map_on V f /\ smooth_map_on V g /\ w IN V
     ==> drop(partial_derivative i (\y. lift(drop(f y) - drop(g y))) w) =
         drop(partial_derivative i f w) - drop(partial_derivative i g w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. lift(drop((f:real^2->real^1) y) - drop((g:real^2->real^1) y))) =
                (\y. f y - g y)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_SUB; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `f:real^2->real^1`; `g:real^2->real^1`; `w:real^2`]
                PARTIAL_DERIVATIVE_SUB) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DROP_SUB]);;

let NS_T46L49X_BP_PETA_INTEGRANDS = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) x eta.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\ vector[x;eta] IN V
     ==> ns_peta (\y. lift(&2 * y$1 * drop(Fp y))) x eta = &2 * x * ns_peta Fp x eta /\
         ns_peta (\y. lift(drop(U y) * &2 * y$1 * drop(Fp y))) x eta =
         ns_peta U x eta * ns_profH Fp x eta + ns_pv U x eta * &2 * x * ns_peta Fp x eta /\
         ns_peta (\y. lift(drop(U y) pow 2 - y$1 * drop(Fp y) pow 2)) x eta =
         &2 * ns_pv U x eta * ns_peta U x eta - &2 * x * ns_pv Fp x eta * ns_peta Fp x eta /\
         ns_peta (\y. lift(drop(Fp y) pow 2)) x eta = &2 * ns_pv Fp x eta * ns_peta Fp x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `w:real^2 = vector[x;eta]` THEN
  SUBGOAL_THEN `w$1 = x /\ (w:real^2)$2 = eta` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y:real^2. lift(y$1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]; ALL_TAC] THEN
  SUBGOAL_THEN `drop(partial_derivative 2 (\y:real^2. lift(y$1)) w) = &0` ASSUME_TAC THENL
   [SIMP_TAC[NS_T46L49X_BP_PD_COORD; ARITH; BASIS_COMPONENT; DIMINDEX_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y:real^2. lift(&2 * y$1))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `&2`; `\y:real^2. lift(y$1)`] SMOOTH_MAP_ON_LIFT_CMUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `drop(partial_derivative 2 (\y:real^2. lift(&2 * y$1)) w) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`; `&2`; `2`; `w:real^2`]
                  NS_T46L49X_BP_PD_CMUL) THEN ASM_REWRITE_TAC[LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(&2 * y$1)`; `Fp:real^2->real^1`]
                  SMOOTH_MAP_ON_LIFT_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_peta (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))) x eta =
                &2 * x * ns_peta Fp x eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(&2 * y$1)`; `Fp:real^2->real^1`;
                   `2`; `w:real^2`] NS_T46L49X_BP_PD_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`;
                   `\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                   `2`; `w:real^2`] NS_T46L49X_BP_PD_MUL) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `ns_peta (\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))) x eta =
                 &2 * x * ns_peta Fp x eta` THEN
    REWRITE_TAC[ns_peta; ns_pv; ns_profH] THEN ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN
    DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_peta] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(drop((U:real^2->real^1) y) pow 2)`;
                   `\y. lift((y:real^2)$1 * drop((Fp:real^2->real^1) y) pow 2)`;
                   `2`; `w:real^2`] NS_T46L49X_BP_PD_SUB) THEN
    REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_POW THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`;
                       `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`] SMOOTH_MAP_ON_LIFT_MUL) THEN
        ASM_SIMP_TAC[LIFT_DROP; SMOOTH_MAP_ON_LIFT_POW]];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `!f:real^2->real^1. smooth_map_on V f
                  ==> drop(partial_derivative 2 (\y. lift(drop(f y) pow 2)) w) =
                      &2 * drop(f w) * drop(partial_derivative 2 f w)`
    (fun th -> ASM_SIMP_TAC[th]) THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POW_2] THEN
      MP_TAC(ISPECL [`V:real^2->bool`; `f:real^2->real^1`; `f:real^2->real^1`;
                     `2`; `w:real^2`] NS_T46L49X_BP_PD_MUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(y$1)`;
                   `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`; `2`; `w:real^2`] NS_T46L49X_BP_PD_MUL) THEN
    ASM_SIMP_TAC[LIFT_DROP; SMOOTH_MAP_ON_LIFT_POW] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `drop(partial_derivative 2 (\y. lift(drop((Fp:real^2->real^1) y) pow 2)) w) =
                  &2 * drop(Fp w) * drop(partial_derivative 2 Fp w)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN
      MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`;
                     `2`; `w:real^2`] NS_T46L49X_BP_PD_MUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ns_pv] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_peta; ns_pv; REAL_POW_2] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`;
                   `2`; `w:real^2`] NS_T46L49X_BP_PD_MUL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let NS_T46L49X_BP_MOM_INTEGRAND_EQ = prove
 (`!(Fp:real^2->real^1) (U:real^2->real^1).
     (!X eta. ns_momM U X eta =
              real_integral (real_interval[&0,X]) (\x. ns_pv U x eta)) /\
     (!X eta. ns_momI Fp X eta =
              real_integral (real_interval[&0,X])
                (\x. ns_pv (\y. lift(&2 * y$1 * drop(Fp y))) x eta)) /\
     (!X eta. ns_momJ Fp U X eta =
              real_integral (real_interval[&0,X])
                (\x. ns_pv (\y. lift(drop(U y) * &2 * y$1 * drop(Fp y))) x eta)) /\
     (!X eta. ns_momS Fp U X eta =
              real_integral (real_interval[&0,X])
                (\x. ns_pv (\y. lift(drop(U y) pow 2 - y$1 * drop(Fp y) pow 2)) x eta)) /\
     (!X eta. ns_momCp Fp X eta =
              real_integral (real_interval[&0,X])
                (\x. ns_pv (\y. lift(drop(Fp y) pow 2)) x eta))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN
  REWRITE_TAC[IN_REAL_INTERVAL; ns_pv; ns_profH; ns_profE; VECTOR_2; LIFT_DROP] THEN
  STRIP_TAC THEN TRY REAL_ARITH_TAC THEN REWRITE_TAC[REAL_POW_MUL] THEN
  SUBGOAL_THEN `sqrt(&2 * x) pow 2 = &2 * x` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_T46L49X_BP_MOM_GEN = prove
 (`!V (g:real^2->real^1) (m:real->real->real).
     open V /\ smooth_map_on V g /\ ns_bp_star V /\
     (!X eta. m X eta = real_integral (real_interval[&0,X]) (\x. ns_pv g x eta))
     ==> smooth_map_on (V INTER {w:real^2 | &0 < w$1}) (ns_bp_mmap m) /\
         !X eta. vector[X;eta] IN V /\ &0 < X
                 ==> ns_bp_deta m X eta =
                     real_integral (real_interval[&0,X]) (\x. ns_peta g x eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_bp_deta] THEN
  SUBGOAL_THEN `ns_bp_mmap (m:real->real->real) =
                (\w. lift(real_integral (real_interval[&0,w$1]) (\x. ns_pv g x (w$2))))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[ns_bp_mmap; FUN_EQ_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g:real^2->real^1`] NS_MOM_SMOOTH_POS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_bp_star]) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_bp_deta] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vector[X;eta]:real^2`) THEN
  ASM_SIMP_TAC[VECTOR_2]);;

let NS_T46L49X_BP_SEGMENT_IN = prove
 (`!V X eta x. ns_bp_star V /\ vector[X;eta] IN V /\ &0 < X /\ &0 <= x /\ x <= X
               ==> vector[x;eta]:real^2 IN V`,
  REWRITE_TAC[ns_bp_star] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`vector[X;eta]:real^2`; `x / X`]) THEN
  ASM_SIMP_TAC[VECTOR_2; IN_REAL_INTERVAL; REAL_LE_DIV; REAL_LT_IMP_LE;
               REAL_LE_LDIV_EQ; REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_MUL_LID]);;

let NS_T46L49X_BP_MOM_SMOOTH_DETA = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1).
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\ ns_bp_star V
     ==> smooth_map_on (V INTER {w:real^2 | &0 < w$1}) (ns_bp_mmap (ns_momM U)) /\
         smooth_map_on (V INTER {w:real^2 | &0 < w$1}) (ns_bp_mmap (ns_momI Fp)) /\
         smooth_map_on (V INTER {w:real^2 | &0 < w$1}) (ns_bp_mmap (ns_momJ Fp U)) /\
         smooth_map_on (V INTER {w:real^2 | &0 < w$1}) (ns_bp_mmap (ns_momS Fp U)) /\
         smooth_map_on (V INTER {w:real^2 | &0 < w$1}) (ns_bp_mmap (ns_momCp Fp)) /\
         !X eta. vector[X;eta] IN V /\ &0 < X
           ==> ns_bp_deta (ns_momM U) X eta =
               real_integral (real_interval[&0,X]) (\x. ns_peta U x eta) /\
               ns_bp_deta (ns_momI Fp) X eta =
               real_integral (real_interval[&0,X]) (\x. &2 * x * ns_peta Fp x eta) /\
               ns_bp_deta (ns_momJ Fp U) X eta =
               real_integral (real_interval[&0,X])
                 (\x. ns_peta U x eta * ns_profH Fp x eta +
                      ns_pv U x eta * &2 * x * ns_peta Fp x eta) /\
               ns_bp_deta (ns_momS Fp U) X eta =
               real_integral (real_interval[&0,X])
                 (\x. &2 * ns_pv U x eta * ns_peta U x eta -
                      &2 * x * ns_pv Fp x eta * ns_peta Fp x eta) /\
               ns_bp_deta (ns_momCp Fp) X eta =
               real_integral (real_interval[&0,X])
                 (\x. &2 * ns_pv Fp x eta * ns_peta Fp x eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`]
                NS_MOM_INTEGRANDS_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Fp:real^2->real^1`; `U:real^2->real^1`] NS_T46L49X_BP_MOM_INTEGRAND_EQ) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `ns_momM (U:real^2->real^1)`]
                NS_T46L49X_BP_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                 `ns_momI (Fp:real^2->real^1)`] NS_T46L49X_BP_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `\y. lift(drop((U:real^2->real^1) y) * &2 * y$1 * drop((Fp:real^2->real^1) y))`;
                 `ns_momJ (Fp:real^2->real^1) (U:real^2->real^1)`] NS_T46L49X_BP_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `\y. lift(drop((U:real^2->real^1) y) pow 2 - y$1 * drop((Fp:real^2->real^1) y) pow 2)`;
                 `ns_momS (Fp:real^2->real^1) (U:real^2->real^1)`] NS_T46L49X_BP_MOM_GEN) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\y. lift(drop((Fp:real^2->real^1) y) pow 2)`;
                 `ns_momCp (Fp:real^2->real^1)`] NS_T46L49X_BP_MOM_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `x:real`; `eta:real`]
                NS_T46L49X_BP_PETA_INTEGRANDS) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_BP_SEGMENT_IN THEN
     EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[];
     SIMP_TAC[]]));;

let NS_T46L49X_BP_PARTIAL_LINE_CONST = prove
 (`!i (f:real^M->real^N) x d.
     f differentiable (at x) /\ &0 < d /\ (!t. abs t < d ==> f(x + t % basis i) = f x)
     ==> partial_derivative i f x = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `((\t. (f:real^M->real^N)(x + drop t % basis i)) has_derivative
     (\t. drop t % frechet_derivative f (at x) (basis i))) (at (vec 0))`
  MP_TAC THENL
   [SUBGOAL_THEN `(\t. drop t % frechet_derivative (f:real^M->real^N) (at x) (basis i)) =
                  frechet_derivative f (at x) o (\t. drop t % basis i)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [has_derivative]) THEN
      SIMP_TAC[LINEAR_CMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(\t. (f:real^M->real^N)(x + drop t % basis i)) =
                  f o (\t. x + drop t % basis i)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\t:real^1. x:real^M`; `\t:real^1. vec 0:real^M`;
                     `\t:real^1. drop t % basis i:real^M`;
                     `\t:real^1. drop t % basis i:real^M`;
                     `at (vec 0:real^1)`] HAS_DERIVATIVE_ADD) THEN
      REWRITE_TAC[HAS_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
      REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\t. (f:real^M->real^N)(x + drop t % basis i)) has_derivative (\t. vec 0)) (at (vec 0))`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_AT THEN
    EXISTS_TAC `\t:real^1. (f:real^M->real^N) x` THEN EXISTS_TAC `d:real` THEN
    ASM_REWRITE_TAC[HAS_DERIVATIVE_CONST; DIST_0; NORM_REAL; GSYM drop] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FRECHET_DERIVATIVE_UNIQUE_AT) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(MP_TAC o SPEC `vec 1:real^1`) THEN
  REWRITE_TAC[DROP_VEC; VECTOR_MUL_LID] THEN MESON_TAC[]);;

let NS_T46L49X_BP_VECTOR2_ADD_BASIS2 = prove
 (`!X eta t. vector[X;eta] + t % basis 2 = vector[X; eta + t]:real^2`,
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
           BASIS_COMPONENT; VECTOR_2; ARITH] THEN REAL_ARITH_TAC);;

let NS_T46L49X_BP_DETA_ZERO = prove
 (`!(m:real->real->real) X eta d.
     ns_bp_mmap m differentiable (at (vector[X;eta])) /\ &0 < d /\
     (!e. abs(e - eta) < d ==> m X e = &0)
     ==> ns_bp_deta m X eta = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_deta] THEN
  MP_TAC(ISPECL [`2`; `ns_bp_mmap (m:real->real->real)`; `vector[X;eta]:real^2`; `d:real`]
                NS_T46L49X_BP_PARTIAL_LINE_CONST) THEN
  ASM_REWRITE_TAC[NS_T46L49X_BP_VECTOR2_ADD_BASIS2] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_mmap; VECTOR_2] THEN AP_TERM_TAC THEN
    MP_TAC(SPEC `eta + t` (ASSUME `!e. abs(e - eta) < d ==> (m:real->real->real) X e = &0`)) THEN
    MP_TAC(SPEC `eta:real` (ASSUME `!e. abs(e - eta) < d ==> (m:real->real->real) X e = &0`)) THEN
    REWRITE_TAC[REAL_SUB_REFL; REAL_ABS_0; REAL_ARITH `(eta + t) - eta = t`] THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[DROP_VEC]]);;

let NS_T46L49X_BP_PD_BOX_AGREE = prove
 (`!(f:real^M->real^N) g x a b i.
     (!k. 1 <= k /\ k <= dimindex(:M) ==> a$k < b$k) /\ x IN interval[a,b] /\
     (!y. y IN interval[a,b] ==> f y = g y) /\
     f differentiable (at x) /\ g differentiable (at x)
     ==> partial_derivative i f x = partial_derivative i g x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative] THEN AP_THM_TAC THEN
  MATCH_MP_TAC FRECHET_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL THEN
  MAP_EVERY EXISTS_TAC [`f:real^M->real^N`; `x:real^M`; `a:real^M`; `b:real^M`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`g:real^M->real^N`; `&1`] THEN
    ASM_SIMP_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]]);;

let NS_T46L49X_BP_IN_BOX2 = prove
 (`!a1 a2 b1 b2 (y:real^2).
     y IN interval[vector[a1;a2],vector[b1;b2]] <=>
     a1 <= y$1 /\ y$1 <= b1 /\ a2 <= y$2 /\ y$2 <= b2`,
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN CONV_TAC TAUT);;

let NS_T46L49X_BP_LOCAL_PV_CLOSED = prove
 (`!(f:real^2->real^1) g c x eta.
     (!w:real^2. &0 <= w$1 /\ w$1 <= c /\ abs(w$2) <= &1 ==> f w = g w) /\
     &0 < x /\ x <= c /\ abs eta <= &1 /\
     f differentiable (at (vector[x;eta])) /\ g differentiable (at (vector[x;eta]))
     ==> ns_pv f x eta = ns_pv g x eta /\ ns_pX f x eta = ns_pX g x eta /\
         ns_peta f x eta = ns_peta g x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (f:real^2->real^1) (vector[x;eta]) =
                    partial_derivative i (g:real^2->real^1) (vector[x;eta])`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_T46L49X_BP_PD_BOX_AGREE THEN
    MAP_EVERY EXISTS_TAC [`vector[x / &2; -- &1]:real^2`; `vector[x; &1]:real^2`] THEN
    ASM_REWRITE_TAC[NS_T46L49X_BP_IN_BOX2; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pv; ns_pX; ns_peta] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49X_BP_HALFLINE_SPLIT = prove
 (`!f:real->real a b.
     a <= b /\ f real_integrable_on real_interval[a,b] /\ f real_integrable_on {x | b <= x}
     ==> f real_integrable_on {x | a <= x} /\
         real_integral {x | a <= x} f =
         real_integral (real_interval[a,b]) f + real_integral {x | b <= x} f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f has_real_integral (real_integral (real_interval[a,b]) f +
                         real_integral {x | b <= x} f)) {x | a <= x}`
  MP_TAC THENL
   [SUBGOAL_THEN `{x | a <= x} = real_interval[a,b] UNION {x | b <= x}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN
    ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{b:real}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_INTER; IN_SING; IN_ELIM_THM;
                IN_REAL_INTERVAL] THEN REAL_ARITH_TAC;
    MESON_TAC[real_integrable_on; REAL_INTEGRAL_UNIQUE]]);;

let NS_T46L49X_BP_HALFLINE_EQ = prove
 (`!f g:real->real b.
     (!x. b < x ==> f x = g x) /\ g real_integrable_on {x | b <= x}
     ==> f real_integrable_on {x | b <= x} /\
         real_integral {x | b <= x} f = real_integral {x | b <= x} g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] REAL_INTEGRABLE_SPIKE) THEN
    MAP_EVERY EXISTS_TAC [`g:real->real`; `{b:real}`] THEN
    ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{b:real}` THEN
    ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Iterated partials of two smooth maps agreeing on a closed box with       *)
(* nonempty interior agree on the box (one-sided derivatives at the edges). *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_ITER_BOX_AGREE = prove
 (`!(f:real^M->real^N) g O a b.
     open O /\ smooth_map_on O f /\ smooth_map_on O g /\ interval[a,b] SUBSET O /\
     (!k. 1 <= k /\ k <= dimindex(:M) ==> a$k < b$k) /\
     (!y. y IN interval[a,b] ==> f y = g y)
     ==> !l x. x IN interval[a,b] ==> iterated_partial l f x = iterated_partial l g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[iterated_partial] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46L49X_BP_PD_BOX_AGREE THEN
  MAP_EVERY EXISTS_TAC [`a:real^M`; `b:real^M`] THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `O:real^M->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL] THEN
  ASM SET_TAC[]);;

(* The profile values and first partials of maps agreeing on a closed strip *)
(* box [x0, x1] x [-1, 1] (x0 < x1).                                         *)
let NS_T46L49X_PV_BOX_AGREE = prove
 (`!(f:real^2->real^1) g O x0 x1 X eta.
     open O /\ smooth_map_on O f /\ smooth_map_on O g /\ ns_bp_cstrip x0 x1 SUBSET O /\
     x0 < x1 /\ (!w. w IN ns_bp_cstrip x0 x1 ==> f w = g w) /\
     x0 <= X /\ X <= x1 /\ abs eta <= &1
     ==> ns_pv f X eta = ns_pv g X eta /\ ns_pX f X eta = ns_pX g X eta /\
         ns_peta f X eta = ns_peta g X eta /\
         ns_pX (partial_derivative 1 f) X eta = ns_pX (partial_derivative 1 g) X eta /\
         ns_peta (partial_derivative 1 f) X eta = ns_peta (partial_derivative 1 g) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real^1`; `g:real^2->real^1`; `O:real^2->bool`;
                 `vector[x0; --(&1)]:real^2`; `vector[x1; &1]:real^2`]
    NS_T46L49X_ITER_BOX_AGREE) THEN
  ASM_REWRITE_TAC[GSYM NS_T46L49X_CSTRIP_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`[]:num list`; `vector[X; eta]:real^2`] th) THEN
    MP_TAC(SPECL [`[1]`; `vector[X; eta]:real^2`] th) THEN
    MP_TAC(SPECL [`[2]`; `vector[X; eta]:real^2`] th) THEN
    MP_TAC(SPECL [`[1; 1]`; `vector[X; eta]:real^2`] th) THEN
    MP_TAC(SPECL [`[2; 1]`; `vector[X; eta]:real^2`] th)) THEN
  ASM_REWRITE_TAC[NS_T46L49X_IN_CSTRIP; iterated_partial] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[ns_pv; ns_pX; ns_peta]);;

(* A star-shaped open box inside V around [0, X0] x [-1, 1].                 *)
let NS_T46L49X_STAR_BOX = prove
 (`!V X0. open V /\ ns_bp_chalf (&0) SUBSET V /\ &0 < X0
          ==> ?e. &0 < e /\ ns_bp_box (--e) X0 (&1 + e) SUBSET V /\
                  ns_bp_star(ns_bp_box (--e) X0 (&1 + e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`V:real^2->bool`; `&0`; `X0:real`] NS_T46L49X_BP_CSTRIP_BOX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ns_bp_chalf (&0)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_bp_cstrip; ns_bp_chalf; SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN
  REWRITE_TAC[REAL_SUB_LZERO] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46L49X_BP_BOX_STAR THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The heat factor with an explicit derivative sequence on the whole line,  *)
(* equal to the one-sided jets of H on [0, oo) (Lemma A.6, ns_heat_factor;   *)
(* the extension uses NS_T46L49X_BOREL_1D and NS_T46L49X_GLUE_DERIV_1D).    *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_HEAT_SEQ = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> ?Hs:num->real->real.
             (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\
             (!x. &0 <= x ==> Hs 0 x = ns_heat_H h x) /\
             (!n x. &0 <= x
                    ==> abs(Hs n x) <= product {k | k < n} (\k. h + &k) *
                                       product {k | k < n} (\k. &1 + h + &k)) /\
             (!x. &0 <= x ==> x pow 2 * Hs 2 x + (&1 + &2 * (&1 + h) * x) * Hs 1 x +
                              (&1 + h) * h * Hs 0 x = &0) /\
             (!x. &0 <= x ==> Hs 1 x <= &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Hd = \n:num Z:real. ((-- &1) pow n * product {k | k < n} (\k. h + &k) /
                                   ns_heat_J h 0 (&0)) * ns_heat_J h n Z` THEN
  SUBGOAL_THEN
   `!n x. &0 <= x ==> ((Hd:num->real->real) n has_real_derivative Hd (SUC n) x)
                        (atreal x within {s | &0 <= s})`
  ASSUME_TAC THENL
   [EXPAND_TAC "Hd" THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_HEAT_HD_DERIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `\n:num. (Hd:num->real->real) n (&0)` NS_T46L49X_BOREL_1D) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bb:num->real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Hd:num->real->real`; `bb:num->real->real`] NS_T46L49X_GLUE_DERIV_1D) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC `\n:num t:real. if &0 <= t then (Hd:num->real->real) n t
                             else (bb:num->real->real) n t` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "Hd" THEN
    REWRITE_TAC[NS_HEAT_H_EQ; real_pow; NS_PRODUCT_LT_CLAUSES; real_div] THEN
    REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`n:num`; `x:real`] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "Hd" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_HEAT_HD_BOUND THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "Hd" THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC NS_HEAT_HD_ODE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "Hd" THEN
    REWRITE_TAC[NS_PRODUCT_LT_1; REAL_POW_1; REAL_ADD_RID] THEN
    SUBGOAL_THEN `&0 < ns_heat_J h 0 (&0) /\ &0 < ns_heat_J h 1 x` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_HEAT_J_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `(-- &1 * a) * b = --(a * b)`; REAL_NEG_LE0] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_DIV]]);;

(* ------------------------------------------------------------------------- *)
(* Limits of eta-derivatives: if f(X, .) -> 0 pointwise on [-1, 1] and the  *)
(* eta-derivatives f'(X, .) are uniformly Cauchy as X -> oo, then they tend *)
(* to 0 (via HAS_REAL_DERIVATIVE_SEQUENCE along X0 + n).                     *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_REAL_CAUCHY_CONV = prove
 (`!s:num->real.
     (!e. &0 < e ==> ?N. !m n. N <= m /\ N <= n ==> abs(s m - s n) < e)
     ==> ?l. (s ---> l) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cauchy (lift o (s:num->real))` MP_TAC THENL
   [REWRITE_TAC[cauchy; o_THM; DIST_LIFT; GE] THEN ASM_MESON_TAC[];
    REWRITE_TAC[GSYM CONVERGENT_EQ_CAUCHY]] THEN
  DISCH_THEN(X_CHOOSE_TAC `l:real^1`) THEN EXISTS_TAC `drop l` THEN
  ASM_REWRITE_TAC[TENDSTO_REAL; LIFT_DROP]);;

let NS_T46L49X_UNIF_LIMIT = prove
 (`!(s:num->real->real) S.
     (!e. &0 < e ==> ?N. !m n x. N <= m /\ N <= n /\ x IN S ==> abs(s m x - s n x) <= e)
     ==> ?L. (!x. x IN S ==> ((\n. s n x) ---> L x) sequentially) /\
             (!e. &0 < e ==> ?N. !n x. N <= n /\ x IN S ==> abs(s n x - L x) <= e)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "C") THEN
  SUBGOAL_THEN `?L:real->real. !x. x IN S ==> ((\n. (s:num->real->real) n x) ---> L x) sequentially`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN
    GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_T46L49X_REAL_CAUCHY_CONV THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < e / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "C" (MP_TAC o C MATCH_MP (ASSUME `&0 < e / &2`) o SPEC `e / &2`) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `e / &2` THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `L:real->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  USE_THEN "C" (MP_TAC o C MATCH_MP (ASSUME `&0 < e`) o SPEC `e:real`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `((\m. (s:num->real->real) n x - s m x) ---> s n x - L x) sequentially`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC[REALLIM_CONST] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `--e <= y /\ y <= e ==> abs y <= e`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
    EXISTS_TAC `\m. (s:num->real->real) n x - s m x`;
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
    EXISTS_TAC `\m. (s:num->real->real) n x - s m x`] THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `m:num`; `x:real`] o
    check (fun th -> is_forall(concl th) && can (find_term ((=) `N:num`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_T46L49X_POSINF_SEQ_SHIFT = prove
 (`!(f:real->real) l a. (f ---> l) at_posinfinity ==> ((\n. f(a + &n)) ---> l) sequentially`,
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REALLIM_SEQUENTIALLY; real_ge] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  MP_TAC(SPEC `abs(b - a)` REAL_ARCH_SIMPLE) THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49X_DERIV_LIMIT = prove
 (`!(f:real->real->real) f' X0.
     (!X eta. X0 <= X /\ abs eta <= &1
              ==> ((\s. f X s) has_real_derivative f' X eta)
                  (atreal eta within real_interval[-- &1,&1])) /\
     (!eta. abs eta <= &1 ==> ((\X. f X eta) ---> &0) at_posinfinity) /\
     (!e. &0 < e ==> ?B. !X Y eta. B <= X /\ B <= Y /\ abs eta <= &1
                                   ==> abs(f' X eta - f' Y eta) <= e)
     ==> !eta. abs eta <= &1 ==> ((\X. f' X eta) ---> &0) at_posinfinity`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D") (CONJUNCTS_THEN2 (LABEL_TAC "Z") (LABEL_TAC "C"))) THEN
  ABBREV_TAC `a = max X0 (&0)` THEN
  SUBGOAL_THEN `X0 <= a /\ &0 <= a` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. &0 < e ==> ?N. !m n x. N <= m /\ N <= n /\ x IN real_interval[-- &1,&1]
                               ==> abs((f':real->real->real) (a + &m) x - f' (a + &n) x) <= e`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    USE_THEN "C" (MP_TAC o C MATCH_MP (ASSUME `&0 < e`) o SPEC `e:real`) THEN
    DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    MP_TAC(SPEC `abs B` REAL_ARCH_SIMPLE) THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`; `x:real`] THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_T46L49X_UNIF_LIMIT) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:real->real` (CONJUNCTS_THEN2 (LABEL_TAC "LP") (LABEL_TAC "LU"))) THEN
  SUBGOAL_THEN `!x. x IN real_interval[-- &1,&1] ==> (L:real->real) x = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`real_interval[-- &1,&1]`; `\n:num s. (f:real->real->real) (a + &n) s`;
                   `\n:num x. (f':real->real->real) (a + &n) x`;
                   `L:real->real`] HAS_REAL_DERIVATIVE_SEQUENCE) THEN
    REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`n:num`; `x:real`] THEN
        REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
        USE_THEN "D" MATCH_MP_TAC THEN
        MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
        X_GEN_TAC `e:real` THEN DISCH_TAC THEN
        USE_THEN "LU" (MP_TAC o C MATCH_MP (ASSUME `&0 < e`) o SPEC `e:real`) THEN
        REWRITE_TAC[GE] THEN MESON_TAC[];
        MAP_EVERY EXISTS_TAC [`&0`; `&0`] THEN
        REWRITE_TAC[IN_REAL_INTERVAL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        MP_TAC(ISPECL [`\X. (f:real->real->real) X (&0)`; `&0`; `a:real`]
          NS_T46L49X_POSINF_SEQ_SHIFT) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        USE_THEN "Z" MATCH_MP_TAC THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:real->real` (LABEL_TAC "G")) THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    USE_THEN "G" (MP_TAC o C MATCH_MP (ASSUME `x IN real_interval[-- &1,&1]`) o SPEC `x:real`) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!y. y IN real_interval[-- &1,&1] ==> (g:real->real) y = &0` ASSUME_TAC THENL
     [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
      EXISTS_TAC `\n. (f:real->real->real) (a + &n) y` THEN
      REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
       [USE_THEN "G" (MP_TAC o C MATCH_MP (ASSUME `y IN real_interval[-- &1,&1]`) o SPEC `y:real`) THEN
        SIMP_TAC[];
        MP_TAC(ISPECL [`\X. (f:real->real->real) X y`; `&0`; `a:real`]
          NS_T46L49X_POSINF_SEQ_SHIFT) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN USE_THEN "Z" MATCH_MP_TAC THEN
        UNDISCH_TAC `y IN real_interval[-- &1,&1]` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_REAL_DERIVATIVE_UNIQUE_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`\y:real. &0`; `real_interval[-- &1,&1]`; `x:real`] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`real_interval[-- &1,&1]`; `x:real`] TRIVIAL_LIMIT_WITHIN_REALINTERVAL) THEN
      ASM_REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[EXTENSION; IN_REAL_INTERVAL; IN_SING] THEN
      DISCH_THEN(fun th -> MP_TAC(SPEC `&1` th) THEN MP_TAC(SPEC `-- &1` th)) THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
      MAP_EVERY EXISTS_TAC [`g:real->real`; `&1`] THEN
      ASM_SIMP_TAC[REAL_LT_01];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]];
    ALL_TAC] THEN
  X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `eta IN real_interval[-- &1,&1]` ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; real_ge; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < e / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "C" (MP_TAC o C MATCH_MP (ASSUME `&0 < e / &2`) o SPEC `e / &2`) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (LABEL_TAC "B")) THEN
  SUBGOAL_THEN `((\n. (f':real->real->real) (a + &n) eta) ---> &0) sequentially` MP_TAC THENL
   [SUBGOAL_THEN `&0 = (L:real->real) eta` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "LP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `&0 < e / &2`) o SPEC `e / &2`) THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "N1")) THEN
  MP_TAC(SPEC `abs B` REAL_ARCH_SIMPLE) THEN DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  EXISTS_TAC `B:real` THEN X_GEN_TAC `X:real` THEN DISCH_TAC THEN
  USE_THEN "N1" (MP_TAC o SPEC `N1 + N2:num`) THEN REWRITE_TAC[LE_ADD] THEN DISCH_TAC THEN
  USE_THEN "B" (MP_TAC o SPECL [`X:real`; `a + &(N1 + N2)`; `eta:real`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    MP_TAC(SPEC `N1:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The exterior profile: Fp = kap X^(-1-h) H(2 d / X) phi(X) with           *)
(* kap = cinf / sqrt 2 (Epow H f_o / sqrt(2X)), as a real function of       *)
(* (X, eta) with its first and second X-derivatives and its eta-derivative, *)
(* for a heat derivative sequence Hs and a factor phi with derivatives      *)
(* phi1, phi2 (phi = 1 beyond Xb, phi = f_o(log(X/Xtail)) on the collar).   *)
(* ------------------------------------------------------------------------- *)

let ns_l49x_fe = new_definition
 `ns_l49x_fe kap h (Hs:num->real->real) (phi:real->real) t eta =
    kap * t rpow (--(&1 + h)) * Hs 0 (&2 * ns_dd eta / t) * phi t`;;

let ns_l49x_fex = new_definition
 `ns_l49x_fex kap h (Hs:num->real->real) (phi:real->real) (phi1:real->real) t eta =
    kap * t rpow (--(&2 + h)) *
    (--(&1 + h) * Hs 0 (&2 * ns_dd eta / t) * phi t -
     (&2 * ns_dd eta / t) * Hs 1 (&2 * ns_dd eta / t) * phi t +
     t * Hs 0 (&2 * ns_dd eta / t) * phi1 t)`;;

let ns_l49x_fexx = new_definition
 `ns_l49x_fexx kap h (Hs:num->real->real) (phi:real->real) (phi1:real->real) (phi2:real->real)
               t eta =
    kap * t rpow (--(&3 + h)) *
    ((&2 + h) * (&1 + h) * Hs 0 (&2 * ns_dd eta / t) * phi t +
     &2 * (&2 + h) * (&2 * ns_dd eta / t) * Hs 1 (&2 * ns_dd eta / t) * phi t +
     (&2 * ns_dd eta / t) pow 2 * Hs 2 (&2 * ns_dd eta / t) * phi t -
     (&2 + &2 * h) * t * Hs 0 (&2 * ns_dd eta / t) * phi1 t -
     &2 * t * (&2 * ns_dd eta / t) * Hs 1 (&2 * ns_dd eta / t) * phi1 t +
     t pow 2 * Hs 0 (&2 * ns_dd eta / t) * phi2 t)`;;

let ns_l49x_feeta = new_definition
 `ns_l49x_feeta kap h (Hs:num->real->real) (phi:real->real) t eta =
    kap * t rpow (--(&1 + h)) * Hs 1 (&2 * ns_dd eta / t) * (--(&4) * eta / t) * phi t`;;

(* The X-slice derivative of the heat composition Hs k (2 d / t).            *)
let NS_T46L49X_HS_COMP_DX = prove
 (`!(Hs:num->real->real) k eta t.
     (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\ &0 < t
     ==> ((\t. Hs k (&2 * ns_dd eta / t)) has_real_derivative
          --((&2 * ns_dd eta / t) / t) * Hs (SUC k) (&2 * ns_dd eta / t)) (atreal t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\t. &2 * ns_dd eta / t) has_real_derivative --((&2 * ns_dd eta / t) / t))
                (atreal t)` ASSUME_TAC THENL
   [REAL_DIFF_TAC THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. &2 * ns_dd eta / t`; `(Hs:num->real->real) k`;
                 `--((&2 * ns_dd eta / t) / t)`;
                 `(Hs:num->real->real) (SUC k) (&2 * ns_dd eta / t)`; `t:real`]
    REAL_DIFF_CHAIN_ATREAL) THEN
  ASM_REWRITE_TAC[o_DEF] THEN REWRITE_TAC[REAL_MUL_SYM]);;

let NS_T46L49X_RPOW_STEP = prove
 (`!t a. &0 < t ==> t rpow a = t * t rpow (a - &1)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [REAL_ARITH `a = (a - &1) + &1`] THEN
  ASM_SIMP_TAC[RPOW_ADD; RPOW_POW; REAL_POW_1] THEN REAL_ARITH_TAC);;

let NS_T46L49X_FE_DX = prove
 (`!kap h (Hs:num->real->real) (phi:real->real) phi1 eta t.
     (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\ &0 < t /\
     (phi has_real_derivative phi1 t) (atreal t)
     ==> ((\t. ns_l49x_fe kap h Hs phi t eta) has_real_derivative
          ns_l49x_fex kap h Hs phi phi1 t eta) (atreal t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49x_fe; ns_l49x_fex] THEN
  MP_TAC(SPECL [`t:real`; `--(&1 + h)`] HAS_REAL_DERIVATIVE_RPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Hs:num->real->real`; `0`; `eta:real`; `t:real`] NS_T46L49X_HS_COMP_DX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\t. kap * t rpow (--(&1 + h)) * (Hs:num->real->real) 0 (&2 * ns_dd eta / t) *
          (phi:real->real) t) has_real_derivative
     kap * (t rpow (--(&1 + h)) *
            (Hs 0 (&2 * ns_dd eta / t) * phi1 t +
             (--((&2 * ns_dd eta / t) / t) * Hs (SUC 0) (&2 * ns_dd eta / t)) * phi t) +
            (--(&1 + h) * t rpow (--(&1 + h) - &1)) * (Hs 0 (&2 * ns_dd eta / t) * phi t)))
    (atreal t)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM ONE] THEN
  REWRITE_TAC[REAL_ARITH `--(&1 + h) - &1 = --(&2 + h)`] THEN
  MP_TAC(SPECL [`t:real`; `--(&1 + h)`] NS_T46L49X_RPOW_STEP) THEN
  ASM_REWRITE_TAC[REAL_ARITH `--(&1 + h) - &1 = --(&2 + h)`] THEN
  DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD);;

let NS_T46L49X_FE_DETA = prove
 (`!kap h (Hs:num->real->real) (phi:real->real) eta t.
     (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\ &0 < t
     ==> ((\s. ns_l49x_fe kap h Hs phi t s) has_real_derivative
          ns_l49x_feeta kap h Hs phi t eta) (atreal eta)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49x_fe; ns_l49x_feeta] THEN
  SUBGOAL_THEN `((\s. &2 * ns_dd s / t) has_real_derivative (--(&4) * eta / t)) (atreal eta)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_dd] THEN REAL_DIFF_TAC THEN UNDISCH_TAC `&0 < t` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. &2 * ns_dd s / t`; `(Hs:num->real->real) 0`; `--(&4) * eta / t`;
                 `(Hs:num->real->real) 1 (&2 * ns_dd eta / t)`; `eta:real`]
    REAL_DIFF_CHAIN_ATREAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `&2 * ns_dd eta / t`]) THEN
    REWRITE_TAC[ONE];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `kap * t rpow (--(&1 + h))` o MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
  DISCH_THEN(MP_TAC o SPEC `(phi:real->real) t` o MATCH_MP HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;
(* Forward combination of derivative facts (products, sums, differences).   *)
let NS_T46L49X_DMUL = MATCH_MP HAS_REAL_DERIVATIVE_MUL_ATREAL o uncurry CONJ;;
let NS_T46L49X_DADD = MATCH_MP HAS_REAL_DERIVATIVE_ADD o uncurry CONJ;;
let NS_T46L49X_DSUB = MATCH_MP HAS_REAL_DERIVATIVE_SUB o uncurry CONJ;;

let NS_T46L49X_FE_DXX = prove
 (`!kap h (Hs:num->real->real) (phi:real->real) phi1 phi2 eta t.
     (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\ &0 < t /\
     (phi has_real_derivative phi1 t) (atreal t) /\
     (phi1 has_real_derivative phi2 t) (atreal t)
     ==> ((\t. ns_l49x_fex kap h Hs phi phi1 t eta) has_real_derivative
          ns_l49x_fexx kap h Hs phi phi1 phi2 t eta) (atreal t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Hs:num->real->real`; `0`; `eta:real`; `t:real`] NS_T46L49X_HS_COMP_DX) THEN
  MP_TAC(SPECL [`Hs:num->real->real`; `1`; `eta:real`; `t:real`] NS_T46L49X_HS_COMP_DX) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_SUC_CONV) THEN
  DISCH_THEN(LABEL_TAC "H1") THEN DISCH_THEN(LABEL_TAC "H0") THEN
  SUBGOAL_THEN `((\t. &2 * ns_dd eta / t) has_real_derivative --((&2 * ns_dd eta / t) / t))
                (atreal t)` (LABEL_TAC "Z") THENL
   [REAL_DIFF_TAC THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MP_TAC(SPECL [`t:real`; `--(&2 + h)`] HAS_REAL_DERIVATIVE_RPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "R") THEN
  MP_TAC(ISPEC `atreal t` HAS_REAL_DERIVATIVE_ID) THEN DISCH_THEN(LABEL_TAC "I") THEN
  MP_TAC(SPECL [`--(&1 + h)`; `atreal t`] HAS_REAL_DERIVATIVE_CONST) THEN
  DISCH_THEN(LABEL_TAC "C") THEN
  MP_TAC(SPECL [`kap:real`; `atreal t`] HAS_REAL_DERIVATIVE_CONST) THEN
  DISCH_THEN(LABEL_TAC "K") THEN
  REMOVE_THEN "C" (fun c -> REMOVE_THEN "H0" (fun h0 -> REMOVE_THEN "H1" (fun h1 ->
  REMOVE_THEN "Z" (fun z -> REMOVE_THEN "R" (fun r -> REMOVE_THEN "I" (fun i ->
  REMOVE_THEN "K" (fun k ->
   let ph = ASSUME `((phi:real->real) has_real_derivative phi1 t) (atreal t)`
   and ph1 = ASSUME `((phi1:real->real) has_real_derivative phi2 t) (atreal t)` in
   let a1 = NS_T46L49X_DMUL(c, NS_T46L49X_DMUL(h0, ph)) in
   let a2 = NS_T46L49X_DMUL(z, NS_T46L49X_DMUL(h1, ph)) in
   let a3 = NS_T46L49X_DMUL(i, NS_T46L49X_DMUL(h0, ph1)) in
   let aa = NS_T46L49X_DADD(NS_T46L49X_DSUB(a1, a2), a3) in
   let tot = NS_T46L49X_DMUL(k, NS_T46L49X_DMUL(r, aa)) in
   MP_TAC(BETA_RULE tot)))))))) THEN
  REWRITE_TAC[ns_l49x_fex; ns_l49x_fexx] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `--(&2 + h) - &1 = --(&3 + h)`] THEN
  MP_TAC(SPECL [`t:real`; `--(&2 + h)`] NS_T46L49X_RPOW_STEP) THEN
  ASM_REWRITE_TAC[REAL_ARITH `--(&2 + h) - &1 = --(&3 + h)`] THEN
  DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD);;
(* The angular residual of the pure heat profile vanishes (ODE (A.37)).      *)
let NS_T46L49X_HEAT_RESID_G = prove
 (`!kap h (Hs:num->real->real) t eta.
     &0 < t /\
     (&2 * ns_dd eta / t) pow 2 * Hs 2 (&2 * ns_dd eta / t) +
     (&1 + &2 * (&1 + h) * (&2 * ns_dd eta / t)) * Hs 1 (&2 * ns_dd eta / t) +
     (&1 + h) * h * Hs 0 (&2 * ns_dd eta / t) = &0
     ==> (&1 - h) * ns_l49x_fe kap h Hs (\x. &1) t eta -
         (&1 / &2 - h) * eta * ns_l49x_feeta kap h Hs (\x. &1) t eta -
         &2 * ns_l49x_fe kap h Hs (\x. &1) t eta -
         t * ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta +
         &4 * ns_Lh h eta * ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta +
         &2 * ns_Lh h eta * t * ns_l49x_fexx kap h Hs (\x. &1) (\x. &0) (\x. &0) t eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_l49x_fe; ns_l49x_feeta; ns_l49x_fex; ns_l49x_fexx; ns_Lh; ns_dd] THEN
  MP_TAC(SPECL [`t:real`; `--(&1 + h)`] NS_T46L49X_RPOW_STEP) THEN
  MP_TAC(SPECL [`t:real`; `--(&2 + h)`] NS_T46L49X_RPOW_STEP) THEN
  ASM_REWRITE_TAC[REAL_ARITH `--(&1 + h) - &1 = --(&2 + h)`;
                  REAL_ARITH `--(&2 + h) - &1 = --(&3 + h)`] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(&2 * ns_dd eta / t) pow 2 * Hs 2 (&2 * ns_dd eta / t) +
     (&1 + &2 * (&1 + h) * (&2 * ns_dd eta / t)) * Hs 1 (&2 * ns_dd eta / t) +
     (&1 + h) * h * Hs 0 (&2 * ns_dd eta / t) = &0` THEN
  REWRITE_TAC[ns_dd] THEN
  SPEC_TAC(`(Hs:num->real->real) 0 (&2 * (&1 - eta pow 2) / t)`, `a0:real`) THEN
  SPEC_TAC(`(Hs:num->real->real) 1 (&2 * (&1 - eta pow 2) / t)`, `a1:real`) THEN
  SPEC_TAC(`(Hs:num->real->real) 2 (&2 * (&1 - eta pow 2) / t)`, `a2:real`) THEN
  SPEC_TAC(`t rpow (--(&3 + h))`, `q:real`) THEN
  UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD);;

(* The axial residual of the pure heat profile vanishes identically.         *)
let NS_T46L49X_HEAT_RESID_K = prove
 (`!kap h (Hs:num->real->real) t eta.
     &0 < t
     ==> (&2 + &2 * h) * eta * ns_l49x_fe kap h Hs (\x. &1) t eta +
         &2 * eta * t * ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta -
         ns_dd eta * ns_l49x_feeta kap h Hs (\x. &1) t eta = &0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_l49x_fe; ns_l49x_feeta; ns_l49x_fex; ns_dd] THEN
  MP_TAC(SPECL [`t:real`; `--(&1 + h)`] NS_T46L49X_RPOW_STEP) THEN
  ASM_REWRITE_TAC[REAL_ARITH `--(&1 + h) - &1 = --(&2 + h)`] THEN
  DISCH_THEN SUBST1_TAC THEN
  SPEC_TAC(`(Hs:num->real->real) 0 (&2 * (&1 - eta pow 2) / t)`, `a0:real`) THEN
  SPEC_TAC(`(Hs:num->real->real) 1 (&2 * (&1 - eta pow 2) / t)`, `a1:real`) THEN
  SPEC_TAC(`t rpow (--(&2 + h))`, `q:real`) THEN
  UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD);;
(* The exterior profile as a map on the half-plane X > 0, its smoothness and *)
(* its partials there.                                                       *)
let NS_T46L49X_FE_PARTIALS = prove
 (`!kap h (Hs:num->real->real) (phi:real->real) phi1 phi2.
     (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\
     (!t. &0 < t ==> (phi has_real_derivative phi1 t) (atreal t)) /\
     (!t. &0 < t ==> (phi1 has_real_derivative phi2 t) (atreal t)) /\
     smooth_map_on {x:real^1 | &0 < drop x} (lift o phi o drop)
     ==> smooth_map_on {w:real^2 | &0 < w$1}
           (\w. lift(ns_l49x_fe kap h Hs phi (w$1) (w$2))) /\
         !X eta. &0 < X
                 ==> ns_pv (\w. lift(ns_l49x_fe kap h Hs phi (w$1) (w$2))) X eta =
                     ns_l49x_fe kap h Hs phi X eta /\
                     ns_pX (\w. lift(ns_l49x_fe kap h Hs phi (w$1) (w$2))) X eta =
                     ns_l49x_fex kap h Hs phi phi1 X eta /\
                     ns_peta (\w. lift(ns_l49x_fe kap h Hs phi (w$1) (w$2))) X eta =
                     ns_l49x_feeta kap h Hs phi X eta /\
                     ns_pX (partial_derivative 1
                              (\w. lift(ns_l49x_fe kap h Hs phi (w$1) (w$2)))) X eta =
                     ns_l49x_fexx kap h Hs phi phi1 phi2 X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Fe = \w:real^2. lift(ns_l49x_fe kap h Hs phi (w$1) (w$2))` THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1}` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w:real^2 | &0 < w$1} (Fe:real^2->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "Fe" THEN REWRITE_TAC[ns_l49x_fe] THEN
    MP_TAC(ISPEC `Hs:num->real->real` TEXT_SMOOTH_REAL_SEQUENCE_UNIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[NS_T46L49X_SL_CONST] THEN
    MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_SL_RPOW THEN
      ASM_SIMP_TAC[NS_T46L49X_SL_COORD; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_SL_COMP THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[NS_T46L49X_SL_CONST] THEN
      MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
      ASM_SIMP_TAC[NS_T46L49X_SL_COORD; IN_ELIM_THM; REAL_LT_IMP_NZ] THEN
      REWRITE_TAC[ns_dd] THEN
      MATCH_MP_TAC NS_T46L49X_SL_SUB THEN ASM_REWRITE_TAC[NS_T46L49X_SL_CONST] THEN
      MATCH_MP_TAC NS_T46L49X_SL_POW THEN ASM_SIMP_TAC[NS_T46L49X_SL_COORD];
      MP_TAC(ISPECL [`{w:real^2 | &0 < w$1}`; `{x:real^1 | &0 < drop x}`;
                     `\w:real^2. lift(w$1)`; `phi:real->real`] SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
      ASM_SIMP_TAC[OPEN_DROP_POSITIVE; SMOOTH_MAP_ON_LIFT_COORDINATE; IN_ELIM_THM; LIFT_DROP]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!X eta. &0 < X ==> ns_pX (Fe:real^2->real^1) X eta =
                                    ns_l49x_fex kap h Hs phi phi1 X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    EXISTS_TAC `\t. ns_pv (Fe:real^2->real^1) t eta` THEN EXISTS_TAC `X:real` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `{w:real^2 | &0 < w$1}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2];
      EXPAND_TAC "Fe" THEN REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN
      MATCH_MP_TAC NS_T46L49X_FE_DX THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THENL
   [EXPAND_TAC "Fe" THEN REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP];
    MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    EXISTS_TAC `\s. ns_pv (Fe:real^2->real^1) X s` THEN EXISTS_TAC `eta:real` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `{w:real^2 | &0 < w$1}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2];
      EXPAND_TAC "Fe" THEN REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN
      MATCH_MP_TAC NS_T46L49X_FE_DETA THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    EXISTS_TAC `\t. ns_pX (Fe:real^2->real^1) t eta` THEN EXISTS_TAC `X:real` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSMF_PX_DERIV_X THEN EXISTS_TAC `{w:real^2 | &0 < w$1}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
      MAP_EVERY EXISTS_TAC [`\t. ns_l49x_fex kap h (Hs:num->real->real) phi phi1 t eta`;
                            `X:real`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `y:real` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_T46L49X_FE_DXX THEN ASM_SIMP_TAC[]]]]);;
(* ------------------------------------------------------------------------- *)
(* The exterior stress in terms of G and N (where U = M = J = 0):           *)
(* T0_theta = F G / (H L), T0_z = F N / (L E), with                          *)
(*   G = (1-h) I - D eta I_eta - X H + 4 L X^2 F_X,                          *)
(*   N = 4 h eta S - d S_eta + X (4 A eta Pi - d Pi_eta).                    *)
(* ------------------------------------------------------------------------- *)

let ns_l49x_G = new_definition
 `ns_l49x_G h (Fp:real^2->real^1) X eta =
    (&1 - h) * ns_momI Fp X eta - (&1 / &2 - h) * eta * ns_bp_deta (ns_momI Fp) X eta -
    X * ns_profH Fp X eta + &4 * ns_Lh h eta * X pow 2 * ns_pX Fp X eta`;;

let ns_l49x_N = new_definition
 `ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta =
    &4 * h * eta * ns_momS Fp U X eta - ns_dd eta * ns_bp_deta (ns_momS Fp U) X eta +
    X * (&4 * (&1 / &2 + h) * eta * ns_pv Pi X eta - ns_dd eta * ns_peta Pi X eta)`;;

let NS_T46L49X_ETA2_LE1 = prove
 (`!eta. abs eta <= &1 ==> eta pow 2 <= &1 /\ &0 <= ns_dd eta /\ ns_dd eta <= &1`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `eta pow 2 <= &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_dd] THEN MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49X_LH_BOUNDS = prove
 (`!h eta. &0 < h /\ h < &1 / &100 /\ abs eta <= &1
           ==> &1 - &2 * h <= ns_Lh h eta /\ ns_Lh h eta <= &1 /\ &0 < ns_Lh h eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `eta:real` NS_T46L49X_ETA2_LE1) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= h * eta pow 2 /\ h * eta pow 2 <= h` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    REWRITE_TAC[ns_Lh] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L49X_T0_EXT_FORM = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta.
     &0 < h /\ h < &1 / &100 /\ &0 < X /\ abs eta <= &1 /\ &0 < ns_pv Fp X eta /\
     ns_pv U X eta = &0 /\ ns_pX U X eta = &0 /\
     ns_momM U X eta = &0 /\ ns_momJ Fp U X eta = &0 /\
     ns_bp_deta (ns_momM U) X eta = &0 /\ ns_bp_deta (ns_momJ Fp U) X eta = &0
     ==> ns_bp_T0thm h Fp U X eta =
         ns_pv Fp X eta * ns_l49x_G h Fp X eta / (ns_profH Fp X eta * ns_Lh h eta) /\
         ns_bp_T0zm h Fp U Pi X eta =
         ns_pv Fp X eta * ns_l49x_N h Fp U Pi X eta / (ns_Lh h eta * ns_profE Fp X eta) /\
         ns_profbs Fp U X eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_Lh h eta` ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46L49X_LH_BOUNDS) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_profH Fp X eta /\ &0 < ns_profE Fp X eta` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_profH; ns_profE] THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_bp_T0thm; ns_bp_T0zm; ns_bp_ps1m; ns_bp_ps2m; ns_bp_Qm; ns_bp_Nm;
              ns_bp_Wm; ns_profa; ns_profbs; ns_l49x_G; ns_l49x_N] THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_SUB_RZERO; real_div; REAL_MUL_LZERO;
                  REAL_MUL_RZERO; REAL_ADD_LID; REAL_NEG_0; REAL_SUB_LZERO] THEN
  UNDISCH_TAC `&0 < ns_profH Fp X eta` THEN REWRITE_TAC[ns_profH] THEN
  UNDISCH_TAC `&0 < ns_Lh h eta` THEN UNDISCH_TAC `&0 < ns_pv Fp X eta` THEN
  UNDISCH_TAC `&0 < ns_profE Fp X eta` THEN UNDISCH_TAC `&0 < X` THEN
  CONV_TAC REAL_FIELD);;
(* A neighbourhood of a point of an open set along the X-line.               *)
let NS_T46L49X_SLICE_EXT = prove
 (`!B X eta. open B /\ vector[X; eta] IN B
             ==> ?d. &0 < d /\ !t. abs(t - X) < d ==> vector[t; eta]:real^2 IN B`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vector[X; eta]:real^2` o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[SUBSET; IN_BALL] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `d:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[dist] THEN MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `sum(1..dimindex(:2)) (\i. abs((vector[X; eta] - vector[t; eta]:real^2)$i))` THEN
  REWRITE_TAC[NORM_LE_L1; DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

(* The fundamental theorem for a cumulative integral along an X-line.        *)
let NS_T46L49X_MOM_FTC = prove
 (`!B (g:real^2->real^1) X eta.
     open B /\ ns_bp_star B /\ smooth_map_on B g /\ vector[X; eta] IN B /\ &0 < X
     ==> ((\t. real_integral (real_interval[&0,t]) (\x. ns_pv g x eta)) has_real_derivative
          ns_pv g X eta) (atreal X)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`B:real^2->bool`; `X:real`; `eta:real`] NS_T46L49X_SLICE_EXT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `vector[X + d / &2; eta]:real^2 IN B` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN real_interval[&0,X + d / &2] ==> vector[x; eta]:real^2 IN B`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_T46L49X_BP_SEGMENT_IN THEN EXISTS_TAC `X + d / &2` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. ns_pv (g:real^2->real^1) x eta`; `&0`; `X + d / &2`]
    REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `B:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `X:real`) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `real_interval(&0,X + d / &2)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_DERIVATIVE_WITHIN_SUBSET)) THEN
  REWRITE_TAC[REAL_INTERVAL_OPEN_SUBSET_CLOSED] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN THEN
  REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49X_G_DERIV = prove
 (`!h (Fp:real^2->real^1) B X eta.
     open B /\ ns_bp_star B /\ smooth_map_on B Fp /\ vector[X; eta] IN B /\ &0 < X
     ==> ((\t. ns_l49x_G h Fp t eta) has_real_derivative
          &2 * X * ((&1 - h) * ns_pv Fp X eta - (&1 / &2 - h) * eta * ns_peta Fp X eta -
                    &2 * ns_pv Fp X eta - X * ns_pX Fp X eta +
                    &4 * ns_Lh h eta * ns_pX Fp X eta +
                    &2 * ns_Lh h eta * X * ns_pX (partial_derivative 1 Fp) X eta))
         (atreal X)`,
  REPEAT STRIP_TAC THEN
  (* I *)
  SUBGOAL_THEN `((\t. ns_momI Fp t eta) has_real_derivative &2 * X * ns_pv Fp X eta) (atreal X)`
  (LABEL_TAC "I") THENL
   [MP_TAC(ISPECL [`B:real^2->bool`; `\y:real^2. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                   `X:real`; `eta:real`] NS_T46L49X_MOM_FTC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_SL_MUL THEN
      ASM_REWRITE_TAC[NS_T46L49X_SL_CONST] THEN MATCH_MP_TAC NS_T46L49X_SL_MUL THEN
      ASM_SIMP_TAC[NS_T46L49X_SL_COORD; LIFT_DROP; ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(SPEC_ALL NS_T46L49X_BP_MOM_INTEGRAND_EQ))] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(SPEC_ALL NS_T46L49X_BP_MOM_INTEGRAND_EQ)))] THEN
    REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  (* I_eta *)
  SUBGOAL_THEN `((\t. ns_bp_deta (ns_momI Fp) t eta) has_real_derivative
                 &2 * X * ns_peta Fp X eta) (atreal X)` (LABEL_TAC "IE") THENL
   [MP_TAC(SPECL [`B:real^2->bool`; `X:real`; `eta:real`] NS_T46L49X_SLICE_EXT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\t. real_integral (real_interval[&0,t])
                     (\x. ns_pv (\y:real^2. lift(&2 * y$1 *
                              drop(partial_derivative 2 (Fp:real^2->real^1) y))) x eta)` THEN
    EXISTS_TAC `min d X` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`B:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`]
        NS_T46L49X_BP_MOM_SMOOTH_DETA) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`t:real`; `eta:real`] o
        last o CONJUNCTS) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
                        ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
      MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[ns_pv; ns_peta; VECTOR_2; LIFT_DROP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`B:real^2->bool`;
                   `\y:real^2. lift(&2 * y$1 * drop(partial_derivative 2 (Fp:real^2->real^1) y))`;
                   `X:real`; `eta:real`] NS_T46L49X_MOM_FTC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_SL_MUL THEN
      ASM_REWRITE_TAC[NS_T46L49X_SL_CONST] THEN MATCH_MP_TAC NS_T46L49X_SL_MUL THEN
      ASM_SIMP_TAC[NS_T46L49X_SL_COORD; LIFT_DROP; ETA_AX; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
      REWRITE_TAC[ns_pv; ns_peta; VECTOR_2; LIFT_DROP]];
    ALL_TAC] THEN
  (* H and F_X *)
  SUBGOAL_THEN `((\t. ns_pv Fp t eta) has_real_derivative ns_pX Fp X eta) (atreal X)`
  (LABEL_TAC "F") THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `B:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t. ns_pX Fp t eta) has_real_derivative ns_pX (partial_derivative 1 Fp) X eta)
                (atreal X)` (LABEL_TAC "FX") THENL
   [MATCH_MP_TAC NSMF_PX_DERIV_X THEN EXISTS_TAC `B:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "I" (fun i -> REMOVE_THEN "IE" (fun ie -> REMOVE_THEN "F" (fun f ->
  REMOVE_THEN "FX" (fun fx ->
   let idt = SPEC `atreal X` HAS_REAL_DERIVATIVE_ID in
   let cst c = SPECL [c; `atreal X`] HAS_REAL_DERIVATIVE_CONST in
   let t1 = NS_T46L49X_DMUL(cst `&1 - h`, i) in
   let t2 = NS_T46L49X_DMUL(cst `(&1 / &2 - h) * eta`, ie) in
   let hh = NS_T46L49X_DMUL(cst `&2`, NS_T46L49X_DMUL(idt, f)) in
   let t3 = NS_T46L49X_DMUL(idt, hh) in
   let t4 = NS_T46L49X_DMUL(cst `&4 * ns_Lh h eta`,
              NS_T46L49X_DMUL(NS_T46L49X_DMUL(idt, idt), fx)) in
   let tot = NS_T46L49X_DADD(NS_T46L49X_DSUB(NS_T46L49X_DSUB(t1, t2), t3), t4) in
   MP_TAC(BETA_RULE tot))))) THEN
  REWRITE_TAC[ns_l49x_G; ns_profH] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;
let ns_l49x_K = new_definition
 `ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1) X eta =
    &2 * eta * X * ns_pv Fp X eta pow 2 + &4 * (&1 / &2 + h) * eta * ns_pv Pi X eta -
    ns_dd eta * ns_peta Pi X eta`;;

let NS_T46L49X_N_DERIV = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) B X eta.
     open B /\ ns_bp_star B /\ smooth_map_on B Fp /\ smooth_map_on B U /\
     smooth_map_on B Pi /\ vector[X; eta] IN B /\ &0 < X /\
     ns_pv U X eta = &0 /\ ns_pX Pi X eta = ns_pv Fp X eta pow 2 /\
     ns_pX (partial_derivative 2 Pi) X eta = &2 * ns_pv Fp X eta * ns_peta Fp X eta
     ==> ((\t. ns_l49x_N h Fp U Pi t eta) has_real_derivative ns_l49x_K h Fp Pi X eta)
         (atreal X)`,
  REPEAT STRIP_TAC THEN
  (* S *)
  SUBGOAL_THEN `((\t. ns_momS Fp U t eta) has_real_derivative
                 --(X * ns_pv Fp X eta pow 2)) (atreal X)` (LABEL_TAC "S") THENL
   [MP_TAC(ISPECL [`B:real^2->bool`;
                   `\y:real^2. lift(drop((U:real^2->real^1) y) pow 2 -
                                    y$1 * drop((Fp:real^2->real^1) y) pow 2)`;
                   `X:real`; `eta:real`] NS_T46L49X_MOM_FTC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_SL_SUB THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[] THEN
                      ASM_SIMP_TAC[NS_T46L49X_SL_COORD]] THEN
      MATCH_MP_TAC NS_T46L49X_SL_POW THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(SPEC_ALL NS_T46L49X_BP_MOM_INTEGRAND_EQ))))] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(SPEC_ALL NS_T46L49X_BP_MOM_INTEGRAND_EQ)))))] THEN
    REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN
    UNDISCH_TAC `ns_pv (U:real^2->real^1) X eta = &0` THEN REWRITE_TAC[ns_pv] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* S_eta *)
  SUBGOAL_THEN `((\t. ns_bp_deta (ns_momS Fp U) t eta) has_real_derivative
                 --(&2 * X * ns_pv Fp X eta * ns_peta Fp X eta)) (atreal X)` (LABEL_TAC "SE") THENL
   [MP_TAC(SPECL [`B:real^2->bool`; `X:real`; `eta:real`] NS_T46L49X_SLICE_EXT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\t. real_integral (real_interval[&0,t])
                     (\x. ns_pv (\y:real^2. lift(&2 * drop((U:real^2->real^1) y) *
                                    drop(partial_derivative 2 U y) -
                                    &2 * y$1 * drop((Fp:real^2->real^1) y) *
                                    drop(partial_derivative 2 Fp y))) x eta)` THEN
    EXISTS_TAC `min d X` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`B:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`]
        NS_T46L49X_BP_MOM_SMOOTH_DETA) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`t:real`; `eta:real`] o
        last o CONJUNCTS) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
                        ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))]) THEN
      MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[ns_pv; ns_peta; VECTOR_2; LIFT_DROP] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`B:real^2->bool`;
                   `\y:real^2. lift(&2 * drop((U:real^2->real^1) y) *
                                    drop(partial_derivative 2 U y) -
                                    &2 * y$1 * drop((Fp:real^2->real^1) y) *
                                    drop(partial_derivative 2 Fp y))`;
                   `X:real`; `eta:real`] NS_T46L49X_MOM_FTC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_SL_SUB THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN REPEAT(MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[NS_T46L49X_SL_CONST; NS_T46L49X_SL_COORD; LIFT_DROP; ETA_AX;
                   SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
      REWRITE_TAC[ns_pv; ns_peta; VECTOR_2; LIFT_DROP] THEN
      UNDISCH_TAC `ns_pv (U:real^2->real^1) X eta = &0` THEN REWRITE_TAC[ns_pv] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* Pi and Pi_eta *)
  SUBGOAL_THEN `((\t. ns_pv Pi t eta) has_real_derivative ns_pX Pi X eta) (atreal X)`
  (LABEL_TAC "P") THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `B:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t. ns_peta Pi t eta) has_real_derivative ns_pX (partial_derivative 2 Pi) X eta)
                (atreal X)` (LABEL_TAC "PE") THENL
   [MATCH_MP_TAC NSMF_PETA_DERIV_X THEN EXISTS_TAC `B:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "S" (fun sd -> REMOVE_THEN "SE" (fun se -> REMOVE_THEN "P" (fun p ->
  REMOVE_THEN "PE" (fun pe ->
   let idt = SPEC `atreal X` HAS_REAL_DERIVATIVE_ID in
   let cst c = SPECL [c; `atreal X`] HAS_REAL_DERIVATIVE_CONST in
   let t1 = NS_T46L49X_DMUL(cst `&4 * h * eta`, sd) in
   let t2 = NS_T46L49X_DMUL(cst `ns_dd eta`, se) in
   let inner = NS_T46L49X_DSUB(NS_T46L49X_DMUL(cst `&4 * (&1 / &2 + h) * eta`, p),
                               NS_T46L49X_DMUL(cst `ns_dd eta`, pe)) in
   let t3 = NS_T46L49X_DMUL(idt, inner) in
   let tot = NS_T46L49X_DADD(NS_T46L49X_DSUB(t1, t2), t3) in
   MP_TAC(BETA_RULE tot))))) THEN
  ASM_REWRITE_TAC[ns_l49x_N; ns_l49x_K] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let NS_T46L49X_K_DERIV = prove
 (`!h (Fp:real^2->real^1) (Pi:real^2->real^1) B X eta.
     open B /\ smooth_map_on B Fp /\ smooth_map_on B Pi /\ vector[X; eta] IN B /\
     ns_pX Pi X eta = ns_pv Fp X eta pow 2 /\
     ns_pX (partial_derivative 2 Pi) X eta = &2 * ns_pv Fp X eta * ns_peta Fp X eta
     ==> ((\t. ns_l49x_K h Fp Pi t eta) has_real_derivative
          &2 * ns_pv Fp X eta *
          ((&2 + &2 * h) * eta * ns_pv Fp X eta + &2 * eta * X * ns_pX Fp X eta -
           ns_dd eta * ns_peta Fp X eta)) (atreal X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\t. ns_pv Fp t eta) has_real_derivative ns_pX Fp X eta) (atreal X)`
  (LABEL_TAC "F") THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `B:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t. ns_pv Pi t eta) has_real_derivative ns_pX Pi X eta) (atreal X)`
  (LABEL_TAC "P") THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `B:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t. ns_peta Pi t eta) has_real_derivative ns_pX (partial_derivative 2 Pi) X eta)
                (atreal X)` (LABEL_TAC "PE") THENL
   [MATCH_MP_TAC NSMF_PETA_DERIV_X THEN EXISTS_TAC `B:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "F" (fun f -> REMOVE_THEN "P" (fun p -> REMOVE_THEN "PE" (fun pe ->
   let idt = SPEC `atreal X` HAS_REAL_DERIVATIVE_ID in
   let cst c = SPECL [c; `atreal X`] HAS_REAL_DERIVATIVE_CONST in
   let t1 = NS_T46L49X_DMUL(cst `&2 * eta`, NS_T46L49X_DMUL(idt, NS_T46L49X_DMUL(f, f))) in
   let t2 = NS_T46L49X_DMUL(cst `&4 * (&1 / &2 + h) * eta`, p) in
   let t3 = NS_T46L49X_DMUL(cst `ns_dd eta`, pe) in
   MP_TAC(BETA_RULE(NS_T46L49X_DSUB(NS_T46L49X_DADD(t1, t2), t3)))))) THEN
  ASM_REWRITE_TAC[ns_l49x_K] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; REAL_POW_2] THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemma A.8, exterior identification: f_o = 1 beyond Xb, the profile is    *)
(* the explicit heat profile beyond e^(1/2) Xtail, and the partials agree    *)
(* on closed strips by box agreement.                                        *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_FO_ONE = prove
 (`!rho y. &3 <= y ==> ns_l49_fo rho y = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49_fo; ns_l49_sig] THEN
  SUBGOAL_THEN `ns_bp_flatw (&1) (&1 - (y - &1) / &2) = &0` SUBST1_TAC THENL
   [REWRITE_TAC[ns_bp_flatw] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bp_flatw (&1) ((y - &1) / &2)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_flatw] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ADD_RID; REAL_DIV_REFL; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC);;

let NS_T46L49X_EXP_HALF_GE1 = prove
 (`&1 <= exp(&1 / &2)`,
  MP_TAC(SPEC `&1 / &2` REAL_EXP_LE_X) THEN REAL_ARITH_TAC);;

let NS_T46L49X_RPOW_SQRT2X = prove
 (`!X h. &0 < X
         ==> X rpow (--(&1 / &2 + h)) / sqrt(&2 * X) = X rpow (--(&1 + h)) / sqrt(&2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--(&1 / &2 + h) = --(&1 + h) + &1 / &2` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_ADD; SQRT_MUL; RPOW_SQRT; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `&0 < sqrt X /\ &0 < sqrt(&2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL] THEN
  SUBGOAL_THEN `sqrt X * inv(sqrt X) = &1` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  CONV_TAC REAL_RING);;

let NS_T46L49X_EXT_FE = prove
 (`!h rho c xt (Hs:num->real->real) (Fo:real^2->real^1) (Fp:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < xt /\
     (!x. &0 <= x ==> Hs 0 x = ns_heat_H h x) /\
     (!X eta. xt <= X /\ abs eta <= &1 ==> ns_pv Fp X eta = ns_pv Fo X eta) /\
     (!X eta. exp(&1 / &2) * xt <= X /\ abs eta <= &1
              ==> ns_profE Fo X eta = ns_l49_Eext h rho c xt X eta)
     ==> !X eta. exp(&1 / &2) * xt <= X /\ abs eta <= &1
                 ==> ns_pv Fp X eta =
                     ns_l49x_fe (c / sqrt(&2)) h Hs (\t. ns_l49_fo rho (log(t / xt))) X eta`,
  REPEAT GEN_TAC THEN INTRO_TAC "h0 h1 xt H0 FO E" THEN REPEAT GEN_TAC THEN
  INTRO_TAC "X e1" THEN
  SUBGOAL_THEN `xt <= X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&1 / &2) * xt` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (e - &1) * xt ==> xt <= e * xt`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN MP_TAC NS_T46L49X_EXP_HALF_GE1 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "FO" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ (ASSUME `xt <= X`) (ASSUME `abs eta <= &1`))]) THEN
  REMOVE_THEN "E" (MP_TAC o SPECL [`X:real`; `eta:real`]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_profE; ns_l49_Eext; ns_l49x_fe] THEN
  SUBGOAL_THEN `&0 <= &2 * ns_dd eta / X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MP_TAC(SPEC `eta:real` NS_T46L49X_ETA2_LE1) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * X)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\z. z / sqrt(&2 * X)`) THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_FIELD `&0 < s ==> (s * p) / s = p`] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`X:real`; `h:real`] NS_T46L49X_RPOW_SQRT2X) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[real_div] THEN
  DISCH_THEN(fun th -> MP_TAC th THEN CONV_TAC REAL_RING));;

let NS_T46L49X_FE_AGREE = prove
 (`!kap h (Hs:num->real->real) (phi:real->real) phi1 phi2 (Fp:real^2->real^1) V x0.
     (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\
     (!t. &0 < t ==> (phi has_real_derivative phi1 t) (atreal t)) /\
     (!t. &0 < t ==> (phi1 has_real_derivative phi2 t) (atreal t)) /\
     smooth_map_on {x:real^1 | &0 < drop x} (lift o phi o drop) /\
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ &0 < x0 /\
     (!X eta. x0 <= X /\ abs eta <= &1 ==> ns_pv Fp X eta = ns_l49x_fe kap h Hs phi X eta)
     ==> !X eta. x0 <= X /\ abs eta <= &1
                 ==> ns_pX Fp X eta = ns_l49x_fex kap h Hs phi phi1 X eta /\
                     ns_peta Fp X eta = ns_l49x_feeta kap h Hs phi X eta /\
                     ns_pX (partial_derivative 1 Fp) X eta =
                     ns_l49x_fexx kap h Hs phi phi1 phi2 X eta`,
  REPEAT GEN_TAC THEN INTRO_TAC "hs p1 p2 psm oV chV smF x0 agree" THEN
  REPEAT GEN_TAC THEN INTRO_TAC "X e1" THEN
  MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`] NS_T46L49X_FE_PARTIALS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "smE pE" THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1}` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_cstrip x0 (X + &1) SUBSET (V INTER {w:real^2 | &0 < w$1})`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET_INTER] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_chalf (&0)` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_bp_cstrip; ns_bp_chalf; SUBSET; IN_ELIM_THM] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ns_bp_cstrip; SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN ns_bp_cstrip x0 (X + &1)
                    ==> (Fp:real^2->real^1) w =
                        (\w. lift(ns_l49x_fe kap h Hs phi (w$1) (w$2))) w`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_VECTOR_2; NS_T46L49X_IN_CSTRIP; VECTOR_2] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN
    REWRITE_TAC[GSYM ns_pv] THEN REMOVE_THEN "agree" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fp:real^2->real^1`; `\w:real^2. lift(ns_l49x_fe kap h Hs phi (w$1) (w$2))`;
                 `V INTER {w:real^2 | &0 < w$1}`; `x0:real`; `X + &1`; `X:real`; `eta:real`]
    NS_T46L49X_PV_BOX_AGREE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_INTER] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | &0 < w$1}` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "pE" (MP_TAC o SPECL [`X:real`; `eta:real`]) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

let NS_T46L49X_PI_MIXED_CLOSED = prove
 (`!V (Fp:real^2->real^1) (Pi:real^2->real^1) X eta.
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V Pi /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> ns_pX Pi X eta = ns_pv Fp X eta pow 2) /\
     &0 <= X /\ abs eta <= &1
     ==> ns_pX (partial_derivative 2 Pi) X eta = &2 * ns_pv Fp X eta * ns_peta Fp X eta`,
  REPEAT GEN_TAC THEN INTRO_TAC "oV chV smF smP PX X e1" THEN
  SUBGOAL_THEN `vector[X;eta] IN (V:real^2->bool)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pX (partial_derivative 2 Pi) X eta =
    ns_peta (partial_derivative 1 (Pi:real^2->real^1)) X eta`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pX; ns_peta] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_SYM THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    UNDISCH_TAC `smooth_map_on V (Pi:real^2->real^1)` THEN SIMP_TAC[smooth_map_on];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y:real^2. lift(drop((Fp:real^2->real^1) y) * drop(Fp y)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_cstrip (&0) (X + &1) SUBSET (V:real^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_chalf (&0)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_bp_cstrip; ns_bp_chalf; SUBSET; IN_ELIM_THM] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN ns_bp_cstrip (&0) (X + &1)
                    ==> partial_derivative 1 (Pi:real^2->real^1) w =
                        (\y:real^2. lift(drop((Fp:real^2->real^1) y) * drop(Fp y))) w`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_VECTOR_2; NS_T46L49X_IN_CSTRIP] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN REWRITE_TAC[GSYM ns_pX] THEN
    REWRITE_TAC[GSYM ns_pv; GSYM REAL_POW_2] THEN
    REMOVE_THEN "PX" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`partial_derivative 1 (Pi:real^2->real^1)`;
                 `\y:real^2. lift(drop((Fp:real^2->real^1) y) * drop(Fp y))`;
                 `V:real^2->bool`; `&0`; `X + &1`; `X:real`; `eta:real`]
    NS_T46L49X_PV_BOX_AGREE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
  REWRITE_TAC[ns_peta] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Fp:real^2->real^1`; `2`;
                 `vector[X;eta]:real^2`] NS_T46L49X_BP_PD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ns_pv; ns_peta] THEN
  REAL_ARITH_TAC);;

let NS_T46L49X_EVENTUALLY_CONST_LIM = prove
 (`!f:real->real c a l. (!x. a <= x ==> f x = c) /\ (f ---> l) at_posinfinity ==> c = l`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_UNIQUE) THEN
  EXISTS_TAC `f:real->real` THEN ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN EXISTS_TAC `\x:real. c:real` THEN
  REWRITE_TAC[REALLIM_CONST; EVENTUALLY_AT_POSINFINITY] THEN
  EXISTS_TAC `a:real` THEN ASM_SIMP_TAC[real_ge]);;
(* ------------------------------------------------------------------------- *)
(* Power-rate tools at infinity: X^(-p) tends to 0, integral bounds for     *)
(* integrands O(x^(-1-p)), uniform Cauchy and pointwise rates.               *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_RPOW_NULL = prove
 (`!p c. &0 < p ==> ((\X. c * X rpow (--p)) ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_NULL_LMUL THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `inv e rpow inv p + &1` THEN X_GEN_TAC `x:real` THEN
  REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= inv e rpow inv p` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv e < x rpow p` ASSUME_TAC THENL
   [SUBGOAL_THEN `inv e = (inv e rpow inv p) rpow p` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RPOW_RPOW; REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_MUL_LINV;
                   REAL_LT_IMP_NZ] THEN
      REWRITE_TAC[RPOW_POW; REAL_POW_1];
      MATCH_MP_TAC RPOW_LT2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv e` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG] THEN
  SUBGOAL_THEN `&0 < x rpow p` ASSUME_TAC THENL [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(x rpow p)` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < a ==> abs a = a`] THEN
  MP_TAC(SPECL [`inv e`; `x rpow p`] REAL_LT_INV2) THEN ASM_REWRITE_TAC[REAL_INV_INV]);;

let NS_T46L49X_POW_INT_BOUND = prove
 (`!f c p X Y. &0 < p /\ &0 < X /\ X <= Y /\ &0 <= c /\
               f real_integrable_on real_interval[X,Y] /\
               (!x. X <= x /\ x <= Y ==> abs(f x) <= c * x rpow (--(&1 + p)))
               ==> abs(real_integral (real_interval[X,Y]) f) <= c / p * X rpow (--p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\x. c * x rpow (--(&1 + p))) has_real_integral
                 ((--(c / p) * Y rpow (--p)) - (--(c / p) * X rpow (--p))))
                (real_interval[X,Y])`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\x. --(c / p) * x rpow (--p)`; `\x. c * x rpow (--(&1 + p))`;
                   `X:real`; `Y:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`\x. x rpow (--p)`; `--p * x rpow (--p - &1)`; `--(c / p)`; `x:real`]
      HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_RPOW] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `--p - &1 = --(&1 + p)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < p` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[X,Y]) (\x. c * x rpow (--(&1 + p)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE];
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
    SUBGOAL_THEN `&0 <= c / p * Y rpow (--p)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]]);;

let NS_T46L49X_POW_CAUCHY = prove
 (`!(g:real->real->real) c p X0.
     &0 < p /\
     (!X Y eta. X0 <= X /\ X <= Y /\ abs eta <= &1
                ==> abs(g X eta - g Y eta) <= c * X rpow (--p))
     ==> !e. &0 < e ==> ?B. !X Y eta. B <= X /\ B <= Y /\ abs eta <= &1
                                      ==> abs(g X eta - g Y eta) <= e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:real`; `c:real`] NS_T46L49X_RPOW_NULL) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[real_ge] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `max b X0` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `X <= Y` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c * X rpow (--p)` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `abs a < e ==> a <= e`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c * Y rpow (--p)` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `abs a < e ==> a <= e`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]]);;

let NS_T46L49X_RATE_FROM_LIMIT = prove
 (`!(g:real->real) b X.
     (g ---> &0) at_posinfinity /\ (!Y. X <= Y ==> abs(g X - g Y) <= b)
     ==> abs(g X) <= b`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_UBOUND) THEN
  EXISTS_TAC `\Y. abs((g:real->real) X - g Y)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY; EVENTUALLY_AT_POSINFINITY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_ABS THEN
    SUBGOAL_THEN `((\Y. (g:real->real) X - g Y) ---> g X - &0) at_posinfinity` MP_TAC THENL
     [MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC[REALLIM_CONST; ETA_AX];
      REWRITE_TAC[REAL_SUB_RZERO]];
    EXISTS_TAC `X:real` THEN ASM_SIMP_TAC[real_ge]]);;

let NS_T46L49X_NULL_BOUND = prove
 (`!(f:real->real) g c p a.
     &0 < p /\ (!X. a <= X ==> abs(f X - g X) <= c * X rpow (--p)) /\
     (g ---> &0) at_posinfinity
     ==> (f ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\X. (f X - (g:real->real) X) + g X) ---> &0) at_posinfinity` MP_TAC THENL
   [MATCH_MP_TAC REALLIM_NULL_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
    EXISTS_TAC `\X. c * X rpow (--p)` THEN ASM_SIMP_TAC[NS_T46L49X_RPOW_NULL] THEN
    REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `a:real` THEN
    ASM_SIMP_TAC[real_ge];
    REWRITE_TAC[REAL_SUB_ADD; ETA_AX]]);;
(* ------------------------------------------------------------------------- *)
(* Moment maps near a point of the closed half-strip, and the vanishing of   *)
(* U, its partials, M, J and their eta-partials beyond Xtail.                *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_MMAP_ETA_DERIV = prove
 (`!B (m:real->real->real) X eta.
     open B /\ smooth_map_on B (ns_bp_mmap m) /\ vector[X;eta] IN B
     ==> ((\e. m X e) has_real_derivative ns_bp_deta m X eta) (atreal eta)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `ns_bp_mmap (m:real->real->real)`; `X:real`; `eta:real`]
    NSMF_PV_DERIV_ETA) THEN
  ASM_REWRITE_TAC[ns_pv; ns_peta; ns_bp_deta] THEN
  REWRITE_TAC[ns_bp_mmap; VECTOR_2; LIFT_DROP]);;

let NS_T46L49X_MOM_GLOBAL = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) X eta.
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     &0 < X /\ abs eta <= &1
     ==> ?B. open B /\ vector[X;eta] IN B /\
             smooth_map_on B (ns_bp_mmap (ns_momM U)) /\
             smooth_map_on B (ns_bp_mmap (ns_momI Fp)) /\
             smooth_map_on B (ns_bp_mmap (ns_momJ Fp U)) /\
             smooth_map_on B (ns_bp_mmap (ns_momS Fp U)) /\
             ns_bp_deta (ns_momI Fp) X eta =
             real_integral (real_interval[&0,X]) (\x. &2 * x * ns_peta Fp x eta) /\
             ns_bp_deta (ns_momS Fp U) X eta =
             real_integral (real_interval[&0,X])
               (\x. &2 * ns_pv U x eta * ns_peta U x eta -
                    &2 * x * ns_pv Fp x eta * ns_peta Fp x eta)`,
  REPEAT GEN_TAC THEN INTRO_TAC "oV chV smF smU X e1" THEN
  MP_TAC(SPECL [`V:real^2->bool`; `X + &1`] NS_T46L49X_STAR_BOX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ns_bp_box (--e) (X + &1) (&1 + e)`; `Fp:real^2->real^1`;
                 `U:real^2->real^1`] NS_T46L49X_BP_MOM_SMOOTH_DETA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_T46L49X_BP_BOX_OPEN] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[X;eta] IN ns_bp_box (--e) (X + &1) (&1 + e)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  EXISTS_TAC `ns_bp_box (--e) (X + &1) (&1 + e) INTER {w:real^2 | &0 < w$1}` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[NS_T46L49X_BP_BOX_OPEN] THEN
    REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; VECTOR_2]]);;

let NS_T46L49X_MOM_CONST_BEYOND = prove
 (`!V (g:real^2->real^1) xt eta X.
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V g /\ &0 <= xt /\
     abs eta <= &1 /\ (!x. xt <= x ==> ns_pv g x eta = &0) /\ xt <= X
     ==> real_integral (real_interval[&0,X]) (\x. ns_pv g x eta) =
         real_integral (real_interval[&0,xt]) (\x. ns_pv g x eta)`,
  REPEAT GEN_TAC THEN INTRO_TAC "oV chV smg xt e1 zero X" THEN
  SUBGOAL_THEN `(\x. ns_pv (g:real^2->real^1) x eta) real_integrable_on real_interval[&0,X]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
    USE_THEN "chV" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. ns_pv (g:real^2->real^1) x eta`; `&0`; `X:real`; `xt:real`]
    REAL_INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(REAL_ARITH `b = &0 ==> a + b = a`) THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `real_integral (real_interval[xt,X]) (\x:real. &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN REMOVE_THEN "zero" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_INTEGRAL_0]]);;

let NS_T46L49X_EXT_ZERO = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) xt.
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     &0 < xt /\
     (!X eta. xt <= X /\ abs eta <= &1 ==> ns_pv U X eta = &0) /\
     (!eta. abs eta <= &1 ==> ((\X. ns_momM U X eta) ---> &0) at_posinfinity /\
                              ((\X. ns_momJ Fp U X eta) ---> &0) at_posinfinity)
     ==> !X eta. xt <= X /\ abs eta <= &1
                 ==> ns_pX U X eta = &0 /\ ns_peta U X eta = &0 /\
                     ns_momM U X eta = &0 /\ ns_momJ Fp U X eta = &0 /\
                     ns_bp_deta (ns_momM U) X eta = &0 /\
                     ns_bp_deta (ns_momJ Fp U) X eta = &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "oV chV smF smU xt U0 lim" THEN
  ABBREV_TAC `gJ = \y:real^2. lift(drop((U:real^2->real^1) y) * &2 * y$1 *
                                   drop((Fp:real^2->real^1) y))` THEN
  SUBGOAL_THEN `smooth_map_on V (gJ:real^2->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "gJ" THEN NS_T46L49X_SL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. ns_momJ Fp U X eta =
                        real_integral (real_interval[&0,X]) (\x. ns_pv (gJ:real^2->real^1) x eta)`
  (LABEL_TAC "Jint") THENL
   [EXPAND_TAC "gJ" THEN REWRITE_TAC[NS_T46L49X_BP_MOM_INTEGRAND_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. xt <= X /\ abs eta <= &1 ==> ns_pv (gJ:real^2->real^1) X eta = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "gJ" THEN
    REWRITE_TAC[ns_pv; LIFT_DROP; VECTOR_2] THEN REWRITE_TAC[GSYM ns_pv] THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. xt <= X /\ abs eta <= &1
                        ==> ns_momM U X eta = &0 /\ ns_momJ Fp U X eta = &0`
  (LABEL_TAC "MJ") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "lim" (MP_TAC o C MATCH_MP (ASSUME `abs eta <= &1`) o SPEC `eta:real`) THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\X. ns_momM (U:real^2->real^1) X eta`;
                     `ns_momM (U:real^2->real^1) xt eta`; `xt:real`; `&0`]
        NS_T46L49X_EVENTUALLY_CONST_LIM) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_momM] THEN
        MATCH_MP_TAC NS_T46L49X_MOM_CONST_BEYOND THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        DISCH_TAC THEN REWRITE_TAC[ns_momM] THEN
        MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `xt:real`; `eta:real`; `X:real`]
          NS_T46L49X_MOM_CONST_BEYOND) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[GSYM ns_momM]];
      MP_TAC(ISPECL [`\X. ns_momJ (Fp:real^2->real^1) (U:real^2->real^1) X eta`;
                     `ns_momJ (Fp:real^2->real^1) (U:real^2->real^1) xt eta`; `xt:real`; `&0`]
        NS_T46L49X_EVENTUALLY_CONST_LIM) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        MATCH_MP_TAC NS_T46L49X_MOM_CONST_BEYOND THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        DISCH_TAC THEN
        MP_TAC(ISPECL [`V:real^2->bool`; `gJ:real^2->real^1`; `xt:real`; `eta:real`; `X:real`]
          NS_T46L49X_MOM_CONST_BEYOND) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE]]];
    ALL_TAC] THEN
  REMOVE_THEN "Jint" (K ALL_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* U partials *)
  SUBGOAL_THEN `ns_bp_cstrip xt (X + &1) SUBSET (V:real^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_chalf (&0)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_bp_cstrip; ns_bp_chalf; SUBSET; IN_ELIM_THM] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN ns_bp_cstrip xt (X + &1)
                    ==> (U:real^2->real^1) w = (\w:real^2. vec 0:real^1) w`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_VECTOR_2; NS_T46L49X_IN_CSTRIP] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_VEC] THEN REWRITE_TAC[GSYM ns_pv] THEN
    USE_THEN "U0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`U:real^2->real^1`; `(\w. vec 0):real^2->real^1`; `V:real^2->bool`;
                 `xt:real`; `X + &1`; `X:real`; `eta:real`] NS_T46L49X_PV_BOX_AGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_pX; ns_peta; PARTIAL_DERIVATIVE_CONST; DROP_VEC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "MJ" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ (ASSUME `xt <= X`) (ASSUME `abs eta <= &1`))]) THEN
  (* eta-partials of M and J *)
  MP_TAC(SPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `X:real`; `eta:real`]
    NS_T46L49X_MOM_GLOBAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B:real^2->bool` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ns_bp_deta] THEN
  SUBGOAL_THEN `!m:real->real->real.
                  smooth_map_on B (ns_bp_mmap m) /\
                  (!x e. xt <= x /\ abs e <= &1 ==> m x e = &0)
                  ==> drop(partial_derivative 2 (ns_bp_mmap m) (vector[X;eta])) = &0`
  (fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
             REPEAT STRIP_TAC THEN USE_THEN "MJ" (MP_TAC o SPECL [`x:real`; `e:real`]) THEN
             ASM_SIMP_TAC[]) THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(MESON[DROP_VEC] `x = vec 0 ==> drop x = &0`) THEN
  MP_TAC(ISPECL [`ns_bp_mmap (m:real->real->real)`; `(\w. vec 0):real^2->real^1`;
                 `vector[X;eta]:real^2`; `vector[xt; -- &1]:real^2`; `vector[X + &1; &1]:real^2`;
                 `2`] NS_T46L49X_BP_PD_BOX_AGREE) THEN
  REWRITE_TAC[PARTIAL_DERIVATIVE_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[NS_T46L49X_BP_IN_BOX2; DIMINDEX_2; FORALL_2; VECTOR_2; DIFFERENTIABLE_CONST] THEN
  SUBGOAL_THEN `ns_bp_mmap (m:real->real->real) differentiable (at (vector[X;eta]))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `B:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:real^2. xt <= y$1 /\ y$1 <= X + &1 /\ -- &1 <= y$2 /\ y$2 <= &1
                           ==> ns_bp_mmap (m:real->real->real) y = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN REWRITE_TAC[ns_bp_mmap] THEN
    SUBGOAL_THEN `(m:real->real->real) ((y:real^2)$1) ((y:real^2)$2) = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[LIFT_NUM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;
(* ------------------------------------------------------------------------- *)
(* Bounds for the explicit heat profile, integrability along lines.          *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_RPOW_NEG_N = prove
 (`!t h n. &0 < t ==> t rpow (--(&n + h)) = t rpow (--h) / t pow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--(&n + h) = --h - &n` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_SUB; RPOW_POW]);;

let NS_T46L49X_ABS_MUL_LE = prove
 (`!a b x y. &0 <= a /\ abs x <= a /\ abs y <= b ==> abs(x * y) <= a * b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_T46L49X_FE_BOUNDS = prove
 (`!kap h (Hs:num->real->real) C1 t eta.
     &0 <= kap /\ &0 < h /\ h < &1 /\ &1 <= t /\ abs eta <= &1 /\
     (!x. &0 <= x ==> abs(Hs 0 x) <= &1 /\ abs(Hs 1 x) <= C1)
     ==> abs(ns_l49x_fe kap h Hs (\x. &1) t eta) <= kap * t rpow (--h) / t /\
         abs(&2 * t * ns_l49x_feeta kap h Hs (\x. &1) t eta) <=
         &8 * kap * C1 * t rpow (--h) / t /\
         abs(t pow 2 * ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta) <=
         kap * (&2 + &2 * C1) * t rpow (--h)`,
  REPEAT GEN_TAC THEN INTRO_TAC "k h0 h1 t e1 HB" THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_l49x_fe; ns_l49x_feeta; ns_l49x_fex] THEN
  MP_TAC(SPEC `eta:real` NS_T46L49X_ETA2_LE1) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_dd eta / t /\ ns_dd eta / t <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Z = &2 * ns_dd eta / t` THEN
  SUBGOAL_THEN `&0 <= Z /\ Z <= &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Z" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "HB" (MP_TAC o C MATCH_MP (ASSUME `&0 <= Z`) o SPEC `Z:real`) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= C1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((Hs:num->real->real) 1 Z)` THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_T46L49X_RPOW_NEG_N] THEN
  SUBGOAL_THEN `&0 < t rpow (--h)` MP_TAC THENL [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SPEC_TAC(`t rpow (--h)`, `tau:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `kap * tau / t pow 1 * (Hs:num->real->real) 0 Z * &1 =
                  (kap * tau / t) * Hs 0 Z` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC NS_T46L49X_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= kap * tau / t` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&2 * t * kap * tau / t pow 1 * (Hs:num->real->real) 1 Z *
                  (--(&4) * eta / t) * &1 =
                  (&8 * kap * tau / t) * --(eta * Hs 1 Z)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_1] THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&8 * kap * C1 * tau / t = (&8 * kap * tau / t) * C1` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L49X_ABS_MUL_LE THEN
    SUBGOAL_THEN `&0 <= &8 * kap * tau / t` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    SUBGOAL_THEN `t pow 2 * kap * tau / t pow 2 *
                  (--(&1 + h) * (Hs:num->real->real) 0 Z * &1 - Z * Hs 1 Z * &1 +
                   t * Hs 0 Z * &0) =
                  (kap * tau) * (--(&1 + h) * Hs 0 Z - Z * Hs 1 Z)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `kap * (&2 + &2 * C1) * tau = (kap * tau) * (&2 + &2 * C1)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L49X_ABS_MUL_LE THEN
    SUBGOAL_THEN `&0 <= kap * tau` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs(Z * (Hs:num->real->real) 1 Z) <= &2 * C1` MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `abs((&1 + h) * (Hs:num->real->real) 0 Z) <= &2` MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `&2 = &2 * &1`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REAL_ARITH_TAC]);;

let NS_T46L49X_LINE_INTEGRABLE = prove
 (`!V (g:real^2->real^1) X eta.
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V g /\ abs eta <= &1
     ==> (\x. ns_pv g x eta) real_integrable_on real_interval[&0,X] /\
         (\x. ns_peta g x eta) real_integrable_on real_interval[&0,X] /\
         (\x. &2 * x * ns_peta g x eta) real_integrable_on real_interval[&0,X]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN real_interval[&0,X] ==> vector[x;eta] IN (V:real^2->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. ns_peta (g:real^2->real^1) x eta) real_continuous_on real_interval[&0,X]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSMF_PETA_CONT THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THENL
   [MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_ID]]);;

let NS_T46L49X_HPOW_INT = prove
 (`!c h X. &0 < h /\ h < &1 /\ &0 <= X
           ==> ((\x. sqrt(&2 * x) * c * x rpow (--(&1 / &2 + h))) has_real_integral
                (sqrt(&2) * c * X rpow (&1 - h) / (&1 - h))) (real_interval[&0,X])`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
  EXISTS_TAC `\x. sqrt(&2) * c * x rpow (--h)` THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    ASM_CASES_TAC `x = &0` THENL
     [SUBGOAL_THEN `~(--h = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[RPOW_ZERO; REAL_MUL_RZERO; REAL_MUL_LZERO; SQRT_0];
      SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `--h = --(&1 / &2 + h) + &1 / &2` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RPOW_ADD; SQRT_MUL; RPOW_SQRT; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. sqrt(&2) * c * x rpow (&1 - h) / (&1 - h)`;
                 `\x. sqrt(&2) * c * x rpow (--h)`; `&0`; `X:real`]
    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 rpow (&1 - h) = &0` SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_ZERO] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\x. x rpow (&1 - h)`; `(&1 - h) * x rpow ((&1 - h) - &1)`;
                   `sqrt(&2) * c * inv(&1 - h)`; `x:real`] HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_RPOW] THEN
    SUBGOAL_THEN `(&1 - h) - &1 = --h` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP (MESON[]
      `(f has_real_derivative a) net ==> (a = b /\ f = g) ==> (g has_real_derivative b) net`) th)) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THENL
     [UNDISCH_TAC `h < &1` THEN CONV_TAC REAL_FIELD; REAL_ARITH_TAC]]);;
(* ------------------------------------------------------------------------- *)
(* Lemma A.8, angular part: G is constant beyond Xb (heat ODE) and tends to *)
(* 0 at infinity (the renormalized angular identity), hence G = 0 there.     *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_DERIV_EQ = prove
 (`!f a b net. (f has_real_derivative a) net ==> a = b ==> (f has_real_derivative b) net`,
  MESON_TAC[]);;

let NS_T46L49X_HPOW_DIFF_BOUND = prove
 (`!c h (Hs:num->real->real) C1 X eta.
     &0 < c /\ &0 < h /\ &0 < X /\ abs eta <= &1 /\
     (!x. &0 <= x ==> abs(Hs 0 x - &1) <= C1 * x)
     ==> abs(sqrt(&2) * c * X rpow (&1 - h) -
             X * (&2 * X * ns_l49x_fe (c / sqrt(&2)) h Hs (\x. &1) X eta)) <=
         &2 * sqrt(&2) * c * C1 * X rpow (--h)`,
  REPEAT GEN_TAC THEN INTRO_TAC "c h0 X e1 H01" THEN
  REWRITE_TAC[ns_l49x_fe] THEN ASM_SIMP_TAC[NS_T46L49X_RPOW_NEG_N] THEN
  SUBGOAL_THEN `X rpow (&1 - h) = X * X rpow (--h)` SUBST1_TAC THENL
   [SUBGOAL_THEN `&1 - h = &1 + --h` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_ADD] THEN REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X rpow (--h)` MP_TAC THENL [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SPEC_TAC(`X rpow (--h)`, `tau:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `eta:real` NS_T46L49X_ETA2_LE1) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= &2 * ns_dd eta / X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Z = &2 * ns_dd eta / X` THEN
  SUBGOAL_THEN `X * Z <= &2` ASSUME_TAC THENL
   [EXPAND_TAC "Z" THEN
    SUBGOAL_THEN `X * &2 * ns_dd eta / X = &2 * ns_dd eta` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2) /\ sqrt(&2) pow 2 = &2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
                    MATCH_MP_TAC SQRT_POW_2 THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sqrt(&2) * c * X * tau -
    X * (&2 * X * c / sqrt(&2) * tau / X pow 1 * (Hs:num->real->real) 0 Z * &1) =
    (sqrt(&2) * c * tau) * (X * --(Hs 0 Z - &1))` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_1] THEN
    UNDISCH_TAC `sqrt(&2) pow 2 = &2` THEN UNDISCH_TAC `&0 < sqrt(&2)` THEN
    UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * sqrt(&2) * c * C1 * tau = (sqrt(&2) * c * tau) * (&2 * C1)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_ABS_MUL_LE THEN
  SUBGOAL_THEN `&0 <= sqrt(&2) * c * tau` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG] THEN
  USE_THEN "H01" (MP_TAC o C MATCH_MP (ASSUME `&0 <= Z`) o SPEC `Z:real`) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `X * C1 * Z` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `&0 < X ==> abs X = X`; REAL_LE_LMUL_EQ];
    SUBGOAL_THEN `&0 <= C1` ASSUME_TAC THENL
     [UNDISCH_TAC `abs((Hs:num->real->real) 0 Z - &1) <= C1 * Z` THEN
      MP_TAC(SPECL [`&1`] (ASSUME `!x. &0 <= x ==> abs((Hs:num->real->real) 0 x - &1) <= C1 * x`)) THEN
      REWRITE_TAC[REAL_POS; REAL_MUL_RID] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `X * C1 * Z = C1 * (X * Z)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

let NS_T46L49X_G_CONST = prove
 (`!h kap V (Fp:real^2->real^1) (Hs:num->real->real) Xb eta.
     &0 < Xb /\ open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\
     abs eta <= &1 /\
     (!x. &0 <= x ==> x pow 2 * Hs 2 x + (&1 + &2 * (&1 + h) * x) * Hs 1 x +
                      (&1 + h) * h * Hs 0 x = &0) /\
     (!X. Xb <= X
          ==> ns_pv Fp X eta = ns_l49x_fe kap h Hs (\x. &1) X eta /\
              ns_pX Fp X eta = ns_l49x_fex kap h Hs (\x. &1) (\x. &0) X eta /\
              ns_peta Fp X eta = ns_l49x_feeta kap h Hs (\x. &1) X eta /\
              ns_pX (partial_derivative 1 Fp) X eta =
              ns_l49x_fexx kap h Hs (\x. &1) (\x. &0) (\x. &0) X eta)
     ==> !X. Xb <= X ==> ns_l49x_G h Fp X eta = ns_l49x_G h Fp Xb eta`,
  REPEAT GEN_TAC THEN INTRO_TAC "Xb oV chV smF e1 ode fe" THEN
  MP_TAC(ISPECL [`\X. ns_l49x_G h (Fp:real^2->real^1) X eta`; `{x:real | Xb <= x}`]
    HAS_REAL_DERIVATIVE_ZERO_CONSTANT) THEN
  REWRITE_TAC[IS_REALINTERVAL_CLAUSES; IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `X:real` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`V:real^2->bool`; `X + &1`] NS_T46L49X_STAR_BOX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `ns_bp_box (--e) (X + &1) (&1 + e)`;
                   `X:real`; `eta:real`] NS_T46L49X_G_DERIV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_T46L49X_BP_BOX_OPEN] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_T46L49X_DERIV_EQ) THEN
    USE_THEN "fe" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `Xb <= X`)]) THEN
    MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `X:real`; `eta:real`]
      NS_T46L49X_HEAT_RESID_G) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "ode" MATCH_MP_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN
      MP_TAC(SPEC `eta:real` NS_T46L49X_ETA2_LE1) THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_RZERO]];
    DISCH_THEN(X_CHOOSE_TAC `cc:real`) THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[REAL_LE_REFL]]);;
let NS_T46L49X_PROFH_INTEGRABLE = prove
 (`!V (Fp:real^2->real^1) X eta.
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ abs eta <= &1
     ==> (\x. ns_profH Fp x eta) real_integrable_on real_interval[&0,X]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\y:real^2. lift(&2 * y$1 * drop((Fp:real^2->real^1) y))`;
                 `X:real`; `eta:real`] NS_T46L49X_LINE_INTEGRABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NS_T46L49X_SL_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP; ns_profH] THEN SIMP_TAC[]);;

let NS_T46L49X_IETA_LIM = prove
 (`!h c V (Fp:real^2->real^1) (U:real^2->real^1) (Hs:num->real->real) Xb C1.
     &0 < h /\ h < &1 / &100 /\ &0 < c /\ &1 <= Xb /\
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     (!x. &0 <= x ==> abs(Hs 0 x) <= &1 /\ abs(Hs 1 x) <= C1) /\
     (!X eta. Xb <= X /\ abs eta <= &1
              ==> ns_peta Fp X eta = ns_l49x_feeta (c / sqrt(&2)) h Hs (\x. &1) X eta) /\
     (!eta. abs eta <= &1
            ==> (\X. ns_profH Fp X eta - sqrt(&2 * X) * c * X rpow (--(&1 / &2 + h)))
                  real_integrable_on {X | &0 <= X} /\
                real_integral {X | &0 <= X}
                  (\X. ns_profH Fp X eta - sqrt(&2 * X) * c * X rpow (--(&1 / &2 + h))) = &0)
     ==> !eta. abs eta <= &1
               ==> ((\X. ns_bp_deta (ns_momI Fp) X eta) ---> &0) at_posinfinity`,
  REPEAT GEN_TAC THEN INTRO_TAC "h0 h1 c Xb oV chV smF smU HB feta int" THEN
  ABBREV_TAC `kap = c / sqrt(&2)` THEN
  SUBGOAL_THEN `&0 < kap` ASSUME_TAC THENL
   [EXPAND_TAC "kap" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C1` ASSUME_TAC THENL
   [USE_THEN "HB" (MP_TAC o SPEC `&0`) THEN REWRITE_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
    [`\X s. real_integral (real_interval[&0,X])
              (\x. ns_profH (Fp:real^2->real^1) x s - sqrt(&2 * x) * c * x rpow (--(&1 / &2 + h)))`;
     `ns_bp_deta (ns_momI (Fp:real^2->real^1))`; `Xb:real`] NS_T46L49X_DERIV_LIMIT)) THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `X:real`; `eta:real`]
      NS_T46L49X_MOM_GLOBAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B:real^2->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    EXISTS_TAC `\s. ns_momI (Fp:real^2->real^1) X s -
                    real_integral (real_interval[&0,X])
                      (\x. sqrt(&2 * x) * c * x rpow (--(&1 / &2 + h)))` THEN
    EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; IN_REAL_INTERVAL] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [X_GEN_TAC `s:real` THEN STRIP_TAC THEN REWRITE_TAC[ns_momI] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46L49X_PROFH_INTEGRABLE THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN
        EXISTS_TAC `sqrt(&2) * c * X rpow (&1 - h) / (&1 - h)` THEN
        MATCH_MP_TAC NS_T46L49X_HPOW_INT THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MP_TAC(ISPECL [`\s. ns_momI (Fp:real^2->real^1) X s`;
                     `ns_bp_deta (ns_momI (Fp:real^2->real^1)) X eta`;
                     `\s:real. real_integral (real_interval[&0,X])
                                 (\x. sqrt(&2 * x) * c * x rpow (--(&1 / &2 + h)))`;
                     `&0`; `atreal eta`] HAS_REAL_DERIVATIVE_SUB) THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_SUB_RZERO] THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC NS_T46L49X_MMAP_ETA_DERIV THEN EXISTS_TAC `B:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN MATCH_ACCEPT_TAC]];
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    USE_THEN "int" (MP_TAC o C MATCH_MP (ASSUME `abs eta <= &1`) o SPEC `eta:real`) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`\X. ns_profH (Fp:real^2->real^1) X eta -
                        sqrt(&2 * X) * c * X rpow (--(&1 / &2 + h))`; `&0`]
      NS_REAL_INTEGRAL_HALFLINE_LIM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_ACCEPT_TAC;
    MATCH_MP_TAC NS_T46L49X_POW_CAUCHY THEN
    MAP_EVERY EXISTS_TAC [`(&8 * kap * C1) / h`; `h:real`; `Xb:real`] THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`X:real`; `Y:real`; `eta:real`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < X /\ &0 < Y` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `X:real`; `eta:real`]
      NS_T46L49X_MOM_GLOBAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B1:real^2->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `Y:real`; `eta:real`]
      NS_T46L49X_MOM_GLOBAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B2:real^2->bool` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\x. &2 * x * ns_peta (Fp:real^2->real^1) x eta) real_integrable_on
                  real_interval[&0,Y]` ASSUME_TAC THENL
     [MP_TAC(SPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Y:real`; `eta:real`]
        NS_T46L49X_LINE_INTEGRABLE) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x. &2 * x * ns_peta (Fp:real^2->real^1) x eta`; `&0`; `Y:real`; `X:real`]
      REAL_INTEGRAL_COMBINE) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_ARITH `a - (a + b) = --b`; REAL_ABS_NEG] THEN
    SUBGOAL_THEN `(\x. &2 * x * ns_peta (Fp:real^2->real^1) x eta) real_integrable_on
                  real_interval[X,Y]` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
      MAP_EVERY EXISTS_TAC [`&0`; `Y:real`] THEN ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= &8 * kap * C1` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L49X_POW_INT_BOUND THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `Xb <= x /\ &0 < x` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "feta" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `Xb <= x`) (ASSUME `abs eta <= &1`))]) THEN
    MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `C1:real`; `x:real`; `eta:real`]
      NS_T46L49X_FE_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[NS_T46L49X_RPOW_NEG_N; REAL_POW_1] THEN REAL_ARITH_TAC]);;
let NS_T46L49X_G_LIM = prove
 (`!h c V (Fp:real^2->real^1) (U:real^2->real^1) (Hs:num->real->real) Xb C1.
     &0 < h /\ h < &1 / &100 /\ &0 < c /\ &1 <= Xb /\
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     (!x. &0 <= x ==> abs(Hs 0 x) <= &1 /\ abs(Hs 1 x) <= C1) /\
     (!x. &0 <= x ==> abs(Hs 0 x - &1) <= C1 * x) /\
     (!X eta. Xb <= X /\ abs eta <= &1
              ==> ns_pv Fp X eta = ns_l49x_fe (c / sqrt(&2)) h Hs (\x. &1) X eta /\
                  ns_pX Fp X eta = ns_l49x_fex (c / sqrt(&2)) h Hs (\x. &1) (\x. &0) X eta /\
                  ns_peta Fp X eta = ns_l49x_feeta (c / sqrt(&2)) h Hs (\x. &1) X eta) /\
     (!eta. abs eta <= &1
            ==> (\X. ns_profH Fp X eta - sqrt(&2 * X) * c * X rpow (--(&1 / &2 + h)))
                  real_integrable_on {X | &0 <= X} /\
                real_integral {X | &0 <= X}
                  (\X. ns_profH Fp X eta - sqrt(&2 * X) * c * X rpow (--(&1 / &2 + h))) = &0)
     ==> !eta. abs eta <= &1 ==> ((\X. ns_l49x_G h Fp X eta) ---> &0) at_posinfinity`,
  REPEAT GEN_TAC THEN INTRO_TAC "h0 h1 c Xb oV chV smF smU HB H01 fe int" THEN
  X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `c:real`; `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                `Hs:num->real->real`; `Xb:real`; `C1:real`] NS_T46L49X_IETA_LIM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `eta:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "int" (MP_TAC o C MATCH_MP (ASSUME `abs eta <= &1`) o SPEC `eta:real`) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`\X. ns_profH (Fp:real^2->real^1) X eta -
                      sqrt(&2 * X) * c * X rpow (--(&1 / &2 + h))`; `&0`]
    NS_REAL_INTEGRAL_HALFLINE_LIM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= C1` ASSUME_TAC THENL
   [USE_THEN "HB" (MP_TAC o SPEC `&0`) THEN REWRITE_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c / sqrt(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_NULL_BOUND THEN
  EXISTS_TAC `\X. (&1 - h) * real_integral (real_interval[&0,X])
                    (\x. ns_profH (Fp:real^2->real^1) x eta -
                         sqrt(&2 * x) * c * x rpow (--(&1 / &2 + h))) -
                  (&1 / &2 - h) * eta * ns_bp_deta (ns_momI Fp) X eta` THEN
  MAP_EVERY EXISTS_TAC [`&2 * sqrt(&2) * c * C1 + &4 * (c / sqrt(&2) * (&2 + &2 * C1))`;
                        `h:real`; `Xb:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `((\X. (&1 - h) * real_integral (real_interval[&0,X])
              (\x. ns_profH (Fp:real^2->real^1) x eta -
                   sqrt(&2 * x) * c * x rpow (--(&1 / &2 + h))) -
            (&1 / &2 - h) * eta * ns_bp_deta (ns_momI Fp) X eta) --->
       (&1 - h) * &0 - (&1 / &2 - h) * eta * &0) at_posinfinity` MP_TAC THENL
     [MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THEN REPEAT(MATCH_MP_TAC REALLIM_LMUL) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_REFL]]] THEN
  X_GEN_TAC `X:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_l49x_G] THEN
  SUBGOAL_THEN
   `ns_momI (Fp:real^2->real^1) X eta =
    real_integral (real_interval[&0,X])
      (\x. ns_profH Fp x eta - sqrt(&2 * x) * c * x rpow (--(&1 / &2 + h))) +
    sqrt(&2) * c * X rpow (&1 - h) / (&1 - h)` SUBST1_TAC THENL
   [MP_TAC(SPECL [`c:real`; `h:real`; `X:real`] NS_T46L49X_HPOW_INT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
    REWRITE_TAC[ns_momI] THEN
    MP_TAC(ISPECL [`\x. ns_profH (Fp:real^2->real^1) x eta`;
                   `\x. sqrt(&2 * x) * c * x rpow (--(&1 / &2 + h))`;
                   `real_interval[&0,X]`] REAL_INTEGRAL_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46L49X_PROFH_INTEGRABLE THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE]];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - h) * (sqrt(&2) * c * X rpow (&1 - h) / (&1 - h)) =
                sqrt(&2) * c * X rpow (&1 - h)` ASSUME_TAC THENL
   [UNDISCH_TAC `h < &1 / &100` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  USE_THEN "fe" (MP_TAC o C MATCH_MP (CONJ (ASSUME `Xb <= X`) (ASSUME `abs eta <= &1`)) o
                 SPECL [`X:real`; `eta:real`]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ns_profH (Fp:real^2->real^1) X eta =
                &2 * X * ns_l49x_fe (c / sqrt(&2)) h Hs (\x. &1) X eta` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_profH]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:real`; `h:real`; `Hs:num->real->real`; `C1:real`; `X:real`; `eta:real`]
    NS_T46L49X_HPOW_DIFF_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> rand(concl th) =
    `&2 * X * ns_l49x_fe (c / sqrt(&2)) h Hs (\x. &1) X eta`)) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`c / sqrt(&2)`; `h:real`; `Hs:num->real->real`; `C1:real`; `X:real`; `eta:real`]
    NS_T46L49X_FE_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> rand(concl th) =
    `ns_l49x_fex (c / sqrt(&2)) h Hs (\x. &1) (\x. &0) X eta`)) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46L49X_LH_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `abs(&4 * ns_Lh h eta * X pow 2 * ns_pX (Fp:real^2->real^1) X eta) <=
                &4 * (c / sqrt(&2) * (&2 + &2 * C1)) * X rpow (--h)` MP_TAC THENL
   [SUBGOAL_THEN `&4 * ns_Lh h eta * X pow 2 * ns_pX (Fp:real^2->real^1) X eta =
                  (&4 * ns_Lh h eta) * (X pow 2 * ns_pX Fp X eta)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&4 * (c / sqrt(&2) * (&2 + &2 * C1)) * X rpow (--h) =
                  &4 * (c / sqrt(&2) * (&2 + &2 * C1) * X rpow (--h))` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L49X_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `abs(sqrt(&2) * c * X rpow (&1 - h) - X * ns_profH (Fp:real^2->real^1) X eta) <=
               &2 * sqrt(&2) * c * C1 * X rpow (--h)` THEN
  UNDISCH_TAC `(&1 - h) * (sqrt(&2) * c * X rpow (&1 - h) / (&1 - h)) =
               sqrt(&2) * c * X rpow (&1 - h)` THEN
  REAL_ARITH_TAC);;
let NS_T46L49X_G_ZERO = prove
 (`!h c V (Fp:real^2->real^1) (U:real^2->real^1) (Hs:num->real->real) Xb C1.
     &0 < h /\ h < &1 / &100 /\ &0 < c /\ &1 <= Xb /\
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     (!x. &0 <= x ==> abs(Hs 0 x) <= &1 /\ abs(Hs 1 x) <= C1) /\
     (!x. &0 <= x ==> abs(Hs 0 x - &1) <= C1 * x) /\
     (!x. &0 <= x ==> x pow 2 * Hs 2 x + (&1 + &2 * (&1 + h) * x) * Hs 1 x +
                      (&1 + h) * h * Hs 0 x = &0) /\
     (!X eta. Xb <= X /\ abs eta <= &1
              ==> ns_pv Fp X eta = ns_l49x_fe (c / sqrt(&2)) h Hs (\x. &1) X eta /\
                  ns_pX Fp X eta = ns_l49x_fex (c / sqrt(&2)) h Hs (\x. &1) (\x. &0) X eta /\
                  ns_peta Fp X eta = ns_l49x_feeta (c / sqrt(&2)) h Hs (\x. &1) X eta /\
                  ns_pX (partial_derivative 1 Fp) X eta =
                  ns_l49x_fexx (c / sqrt(&2)) h Hs (\x. &1) (\x. &0) (\x. &0) X eta) /\
     (!eta. abs eta <= &1
            ==> (\X. ns_profH Fp X eta - sqrt(&2 * X) * c * X rpow (--(&1 / &2 + h)))
                  real_integrable_on {X | &0 <= X} /\
                real_integral {X | &0 <= X}
                  (\X. ns_profH Fp X eta - sqrt(&2 * X) * c * X rpow (--(&1 / &2 + h))) = &0)
     ==> !X eta. Xb <= X /\ abs eta <= &1 ==> ns_l49x_G h Fp X eta = &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "h0 h1 c Xb oV chV smF smU HB H01 ode fe int" THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `c / sqrt(&2)`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `Hs:num->real->real`; `Xb:real`; `eta:real`] NS_T46L49X_G_CONST) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `c:real`; `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                `Hs:num->real->real`; `Xb:real`; `C1:real`] NS_T46L49X_G_LIM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `eta:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\X. ns_l49x_G h (Fp:real^2->real^1) X eta`;
                 `ns_l49x_G h (Fp:real^2->real^1) Xb eta`; `Xb:real`; `&0`]
    NS_T46L49X_EVENTUALLY_CONST_LIM) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma A.8, axial part: tails, FTC along lines, decay of Pi and Pi_eta.   *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_TAIL_LIM = prove
 (`!f:real->real.
     f real_integrable_on {x | &0 <= x} /\
     (!X. &0 <= X ==> f real_integrable_on {x | X <= x})
     ==> ((\X. real_integral {x | X <= x} f) ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\X. real_integral {x | &0 <= x} f - real_integral (real_interval[&0,X]) f` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&0` THEN
    X_GEN_TAC `X:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:real->real`; `&0`; `X:real`] NS_T46L49X_BP_HALFLINE_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN
      EXISTS_TAC `{x:real | &0 <= x}` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[REAL_ADD_SUB]];
    SUBGOAL_THEN `((\X. real_integral {x | &0 <= x} f - real_integral (real_interval[&0,X]) f)
                   ---> real_integral {x | &0 <= x} f - real_integral {x | &0 <= x} f)
                  at_posinfinity` MP_TAC THENL
     [MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC[REALLIM_CONST] THEN
      MATCH_MP_TAC NS_REAL_INTEGRAL_HALFLINE_LIM THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_SUB_REFL]]]);;

let NS_T46L49X_FTC_LINE = prove
 (`!V (g:real^2->real^1) X Y eta.
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V g /\ &0 <= X /\ X <= Y /\
     abs eta <= &1
     ==> ((\t. ns_pX g t eta) has_real_integral (ns_pv g Y eta - ns_pv g X eta))
           (real_interval[X,Y]) /\
         ((\t. ns_pX (partial_derivative 2 g) t eta) has_real_integral
            (ns_peta g Y eta - ns_peta g X eta)) (real_interval[X,Y])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. t IN real_interval[X,Y] ==> vector[t;eta] IN (V:real^2->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\t. ns_pv (g:real^2->real^1) t eta`; `\t. ns_pX (g:real^2->real^1) t eta`;
                   `X:real`; `Y:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`\t. ns_peta (g:real^2->real^1) t eta`;
                   `\t. ns_pX (partial_derivative 2 (g:real^2->real^1)) t eta`;
                   `X:real`; `Y:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NSMF_PETA_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[]]);;

let NS_T46L49X_RPOW_FORMS = prove
 (`!x h. &0 < x
         ==> x rpow (--(&1 + (&1 + &2 * h))) = (x rpow (--h)) pow 2 / x pow 2 /\
             x rpow (--(&1 + &1)) = inv(x pow 2) /\
             x rpow (--(&1 + &2)) = inv(x pow 3)`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `--(&1 + (&1 + &2 * h)) = (--h + --h) - &2` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_SUB; RPOW_ADD; RPOW_POW] THEN REWRITE_TAC[REAL_POW_2];
    REWRITE_TAC[REAL_ARITH `&1 + &1 = &2`; RPOW_NEG; RPOW_POW];
    REWRITE_TAC[REAL_ARITH `&1 + &2 = &3`; RPOW_NEG; RPOW_POW]]);;
let NS_T46L49X_FE_SQ_BOUNDS = prove
 (`!kap h (Hs:num->real->real) C1 x eta.
     &0 <= kap /\ &0 < h /\ h < &1 /\ &1 <= x /\ abs eta <= &1 /\
     (!x. &0 <= x ==> abs(Hs 0 x) <= &1 /\ abs(Hs 1 x) <= C1)
     ==> ns_l49x_fe kap h Hs (\x. &1) x eta pow 2 <=
         kap pow 2 * x rpow (--(&1 + (&1 + &2 * h))) /\
         abs(&2 * x * ns_l49x_fe kap h Hs (\x. &1) x eta *
             ns_l49x_feeta kap h Hs (\x. &1) x eta) <=
         (&8 * kap pow 2 * C1) * x rpow (--(&1 + &1)) /\
         abs(&2 * ns_l49x_fe kap h Hs (\x. &1) x eta *
             ns_l49x_feeta kap h Hs (\x. &1) x eta) <=
         (&8 * kap pow 2 * C1) * x rpow (--(&1 + &2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C1` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `&0`) THEN REWRITE_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_T46L49X_RPOW_FORMS] THEN
  SUBGOAL_THEN `&0 < x rpow (--h) /\ x rpow (--h) <= &1` MP_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT] THEN
    MP_TAC(SPECL [`--h`; `&0`; `x:real`] RPOW_MONO_LE) THEN
    ASM_REWRITE_TAC[RPOW_0] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `C1:real`; `x:real`; `eta:real`]
    NS_T46L49X_FE_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT1(CONJUNCT2 th)) THEN MP_TAC(CONJUNCT1 th)) THEN
  SPEC_TAC(`ns_l49x_feeta kap h Hs (\x. &1) x eta`, `b:real`) THEN
  SPEC_TAC(`ns_l49x_fe kap h Hs (\x. &1) x eta`, `a:real`) THEN
  SPEC_TAC(`x rpow (--h)`, `tau:real`) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 <= kap * tau / x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * x * a * b) <= (kap * tau / x) * (&8 * kap * C1 * tau / x)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * x * a * b = a * (&2 * x * b)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L49X_ABS_MUL_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(kap * tau / x) * (&8 * kap * C1 * tau / x) <=
                (&8 * kap pow 2 * C1) * inv(x pow 2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(kap * tau / x) * (&8 * kap * C1 * tau / x) =
                  ((&8 * kap pow 2 * C1) * inv(x pow 2)) * tau pow 2` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POS; REAL_LE_MUL; REAL_POW_LE];
        MATCH_MP_TAC REAL_LE_INV THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]];
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW2_ABS] THEN
    SUBGOAL_THEN `kap pow 2 * tau pow 2 / x pow 2 = (kap * tau / x) pow 2` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&2 * a * b = (&2 * x * a * b) / x` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&8 * kap pow 2 * C1) * inv(x pow 2)` THEN
    CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD]]);;
let NS_T46L49X_PI_RATES = prove
 (`!h kap V (Fp:real^2->real^1) (Pi:real^2->real^1) (Hs:num->real->real) Xb C1.
     &0 < h /\ h < &1 / &100 /\ &0 <= kap /\ &1 <= Xb /\
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V Pi /\
     (!x. &0 <= x ==> abs(Hs 0 x) <= &1 /\ abs(Hs 1 x) <= C1) /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> ns_pX Pi X eta = ns_pv Fp X eta pow 2) /\
     (!X eta. &0 <= X /\ abs eta <= &1
              ==> (\x. ns_pv Fp x eta pow 2) real_integrable_on {x | X <= x} /\
                  ns_pv Pi X eta = --(real_integral {x | X <= x} (\x. ns_pv Fp x eta pow 2))) /\
     (!X eta. Xb <= X /\ abs eta <= &1
              ==> ns_pv Fp X eta = ns_l49x_fe kap h Hs (\x. &1) X eta /\
                  ns_peta Fp X eta = ns_l49x_feeta kap h Hs (\x. &1) X eta)
     ==> !eta. abs eta <= &1
               ==> ((\X. ns_pv Pi X eta) ---> &0) at_posinfinity /\
                   (!X. Xb <= X ==> abs(ns_pv Pi X eta) <=
                                    kap pow 2 / (&1 + &2 * h) * X rpow (--(&1 + &2 * h))) /\
                   ((\X. ns_peta Pi X eta) ---> &0) at_posinfinity /\
                   (!X. Xb <= X ==> abs(ns_peta Pi X eta) <=
                                    (&8 * kap pow 2 * C1) / &2 * X rpow (--(&2)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "h0 h1 k Xb oV chV smF smP HB PX PI fe" THEN
  SUBGOAL_THEN `!X eta. &0 <= X /\ abs eta <= &1 ==> vector[X;eta] IN (V:real^2->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "chV" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* Pi tends to 0 *)
  SUBGOAL_THEN `!eta. abs eta <= &1 ==> ((\X. ns_pv (Pi:real^2->real^1) X eta) ---> &0)
                                        at_posinfinity` (LABEL_TAC "L1") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\X. --(real_integral {x | X <= x} (\x. ns_pv (Fp:real^2->real^1) x eta pow 2))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&0` THEN
      X_GEN_TAC `X:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
      CONV_TAC SYM_CONV THEN
      USE_THEN "PI" (MP_TAC o C MATCH_MP (CONJ (ASSUME `&0 <= X`) (ASSUME `abs eta <= &1`)) o
                     SPECL [`X:real`; `eta:real`]) THEN
      SIMP_TAC[];
      ONCE_REWRITE_TAC[GSYM REAL_NEG_0] THEN MATCH_MP_TAC REALLIM_NEG THEN
      REWRITE_TAC[REAL_NEG_0] THEN MATCH_MP_TAC NS_T46L49X_TAIL_LIM THEN CONJ_TAC THENL
       [USE_THEN "PI" (MP_TAC o C MATCH_MP (CONJ (REAL_ARITH `&0 <= &0`)
                                                  (ASSUME `abs eta <= &1`)) o
                       SPECL [`&0`; `eta:real`]) THEN SIMP_TAC[];
        REPEAT STRIP_TAC THEN
        USE_THEN "PI" (MP_TAC o C MATCH_MP (CONJ (ASSUME `&0 <= X`) (ASSUME `abs eta <= &1`)) o
                       SPECL [`X:real`; `eta:real`]) THEN SIMP_TAC[]]];
    ALL_TAC] THEN
  (* the two Cauchy bounds *)
  SUBGOAL_THEN `!X Y eta. Xb <= X /\ X <= Y /\ abs eta <= &1
                          ==> abs(ns_pv (Pi:real^2->real^1) X eta - ns_pv Pi Y eta) <=
                              kap pow 2 / (&1 + &2 * h) * X rpow (--(&1 + &2 * h)) /\
                              abs(ns_peta Pi X eta - ns_peta Pi Y eta) <=
                              (&8 * kap pow 2 * C1) / &2 * X rpow (--(&2))`
  (LABEL_TAC "C") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`V:real^2->bool`; `Pi:real^2->real^1`; `X:real`; `Y:real`; `eta:real`]
      NS_T46L49X_FTC_LINE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "I1") (LABEL_TAC "I2")) THEN
    ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN CONJ_TAC THENL
     [USE_THEN "I1" (SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
      MATCH_MP_TAC NS_T46L49X_POW_INT_BOUND THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        USE_THEN "I1" (ACCEPT_TAC o MATCH_MP HAS_REAL_INTEGRAL_INTEGRABLE);
        X_GEN_TAC `x:real` THEN STRIP_TAC THEN
        SUBGOAL_THEN `Xb <= x /\ &0 <= x /\ &1 <= x` STRIP_ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        USE_THEN "PX" (fun th -> REWRITE_TAC[MATCH_MP th
          (CONJ (ASSUME `&0 <= x`) (ASSUME `abs eta <= &1`))]) THEN
        USE_THEN "fe" (fun th -> REWRITE_TAC[MATCH_MP th
          (CONJ (ASSUME `Xb <= x`) (ASSUME `abs eta <= &1`))]) THEN
        REWRITE_TAC[REAL_ABS_POW; REAL_POW2_ABS] THEN
        MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `C1:real`; `x:real`;
                      `eta:real`] NS_T46L49X_FE_SQ_BOUNDS) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
      USE_THEN "I2" (SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
      SUBGOAL_THEN `--(&2) = --(&2)` (K ALL_TAC) THENL [REFL_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46L49X_POW_INT_BOUND THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        USE_THEN "HB" (MP_TAC o SPEC `&0`) THEN REWRITE_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC;
        USE_THEN "I2" (ACCEPT_TAC o MATCH_MP HAS_REAL_INTEGRAL_INTEGRABLE);
        X_GEN_TAC `x:real` THEN STRIP_TAC THEN
        SUBGOAL_THEN `Xb <= x /\ &0 <= x /\ &1 <= x` STRIP_ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `Pi:real^2->real^1`;
                      `x:real`; `eta:real`] NS_T46L49X_PI_MIXED_CLOSED) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "fe" (fun th -> REWRITE_TAC[MATCH_MP th
          (CONJ (ASSUME `Xb <= x`) (ASSUME `abs eta <= &1`))]) THEN
        MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `C1:real`; `x:real`;
                      `eta:real`] NS_T46L49X_FE_SQ_BOUNDS) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]]]];
    ALL_TAC] THEN
  (* Pi_eta tends to 0 *)
  SUBGOAL_THEN `!eta. abs eta <= &1 ==> ((\X. ns_peta (Pi:real^2->real^1) X eta) ---> &0)
                                        at_posinfinity` (LABEL_TAC "L2") THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL [`\X s. ns_pv (Pi:real^2->real^1) X s`;
                                   `ns_peta (Pi:real^2->real^1)`; `Xb:real`]
      NS_T46L49X_DERIV_LIMIT)) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      USE_THEN "L1" ACCEPT_TAC;
      MATCH_MP_TAC NS_T46L49X_POW_CAUCHY THEN
      MAP_EVERY EXISTS_TAC [`(&8 * kap pow 2 * C1) / &2`; `&2`; `Xb:real`] THEN
      REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN REPEAT STRIP_TAC THEN
      USE_THEN "C" (MP_TAC o SPECL [`X:real`; `Y:real`; `eta:real`]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
  USE_THEN "L1" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `abs eta <= &1`)]) THEN
  USE_THEN "L2" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `abs eta <= &1`)]) THEN
  CONJ_TAC THEN X_GEN_TAC `X:real` THEN DISCH_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPEC `\X. ns_pv (Pi:real^2->real^1) X eta`
      NS_T46L49X_RATE_FROM_LIMIT));
    MATCH_MP_TAC(BETA_RULE(ISPEC `\X. ns_peta (Pi:real^2->real^1) X eta`
      NS_T46L49X_RATE_FROM_LIMIT))] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `Y:real` THEN DISCH_TAC THEN
  USE_THEN "C" (MP_TAC o SPECL [`X:real`; `Y:real`; `eta:real`]) THEN ASM_SIMP_TAC[]);;
let NS_T46L49X_K_CONST = prove
 (`!h kap V (Fp:real^2->real^1) (Pi:real^2->real^1) (Hs:num->real->real) Xb eta.
     &0 < Xb /\ open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\
     smooth_map_on V Pi /\ abs eta <= &1 /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> ns_pX Pi X eta = ns_pv Fp X eta pow 2) /\
     (!X. Xb <= X
          ==> ns_pv Fp X eta = ns_l49x_fe kap h Hs (\x. &1) X eta /\
              ns_pX Fp X eta = ns_l49x_fex kap h Hs (\x. &1) (\x. &0) X eta /\
              ns_peta Fp X eta = ns_l49x_feeta kap h Hs (\x. &1) X eta)
     ==> !X. Xb <= X ==> ns_l49x_K h Fp Pi X eta = ns_l49x_K h Fp Pi Xb eta`,
  REPEAT GEN_TAC THEN INTRO_TAC "Xb oV chV smF smP e1 PX fe" THEN
  MP_TAC(ISPECL [`\X. ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1) X eta`;
                 `{x:real | Xb <= x}`] HAS_REAL_DERIVATIVE_ZERO_CONSTANT) THEN
  REWRITE_TAC[IS_REALINTERVAL_CLAUSES; IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `X:real` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `vector[X;eta] IN (V:real^2->bool)` ASSUME_TAC THENL
     [USE_THEN "chV" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `Pi:real^2->real^1`; `V:real^2->bool`;
                   `X:real`; `eta:real`] NS_T46L49X_K_DERIV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "PX" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_T46L49X_PI_MIXED_CLOSED THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_T46L49X_DERIV_EQ) THEN
    USE_THEN "fe" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `Xb <= X`)]) THEN
    MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `X:real`; `eta:real`]
      NS_T46L49X_HEAT_RESID_K) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_RZERO];
    DISCH_THEN(X_CHOOSE_TAC `cc:real`) THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[REAL_LE_REFL]]);;

let NS_T46L49X_K_LIM = prove
 (`!h kap (Fp:real^2->real^1) (Pi:real^2->real^1) (Hs:num->real->real) Xb C1 eta.
     &0 < h /\ h < &1 / &100 /\ &0 <= kap /\ &1 <= Xb /\ abs eta <= &1 /\
     (!x. &0 <= x ==> abs(Hs 0 x) <= &1 /\ abs(Hs 1 x) <= C1) /\
     ((\X. ns_pv Pi X eta) ---> &0) at_posinfinity /\
     ((\X. ns_peta Pi X eta) ---> &0) at_posinfinity /\
     (!X. Xb <= X ==> ns_pv Fp X eta = ns_l49x_fe kap h Hs (\x. &1) X eta)
     ==> ((\X. ns_l49x_K h Fp Pi X eta) ---> &0) at_posinfinity`,
  REPEAT GEN_TAC THEN INTRO_TAC "h0 h1 k Xb e1 HB L1 L2 fe" THEN
  MATCH_MP_TAC NS_T46L49X_NULL_BOUND THEN
  EXISTS_TAC `\X. &4 * (&1 / &2 + h) * eta * ns_pv (Pi:real^2->real^1) X eta -
                  ns_dd eta * ns_peta Pi X eta` THEN
  MAP_EVERY EXISTS_TAC [`&2 * kap pow 2`; `&1`; `Xb:real`] THEN
  REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `X:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < X /\ &1 <= X` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_l49x_K] THEN
    USE_THEN "fe" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `Xb <= X`)]) THEN
    MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `C1:real`; `X:real`; `eta:real`]
      NS_T46L49X_FE_SQ_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[NS_T46L49X_RPOW_FORMS] THEN
    SUBGOAL_THEN `&0 < X rpow (--h) /\ X rpow (--h) <= &1` MP_TAC THENL
     [ASM_SIMP_TAC[RPOW_POS_LT] THEN
      MP_TAC(SPECL [`--h`; `&0`; `X:real`] RPOW_MONO_LE) THEN
      ASM_REWRITE_TAC[RPOW_0] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `X rpow (--(&1)) = inv X` SUBST1_TAC THENL
     [REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
    SPEC_TAC(`X rpow (--h)`, `tau:real`) THEN
    SPEC_TAC(`ns_l49x_fe kap h Hs (\x. &1) X eta`, `a:real`) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `a pow 2 * X <= kap pow 2 * inv X` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(kap pow 2 * tau pow 2 / X pow 2) * X` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
      SUBGOAL_THEN `(kap pow 2 * tau pow 2 / X pow 2) * X = (kap pow 2 * inv X) * tau pow 2`
      SUBST1_TAC THENL [UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= a pow 2 * X` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `abs(&2 * eta * X * a pow 2) <= &2 * (a pow 2 * X)` MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
      SUBGOAL_THEN `abs(X) * abs(a pow 2) = a pow 2 * X` (fun th -> REWRITE_TAC[GSYM th]) THENL
       [ASM_SIMP_TAC[REAL_ABS_POW; REAL_POW2_ABS; REAL_ARITH `&0 < X ==> abs X = X`] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `a pow 2 * X <= kap pow 2 * inv X` THEN REAL_ARITH_TAC;
    SUBGOAL_THEN
     `((\X. &4 * (&1 / &2 + h) * eta * ns_pv (Pi:real^2->real^1) X eta -
            ns_dd eta * ns_peta Pi X eta) --->
       &4 * (&1 / &2 + h) * eta * &0 - ns_dd eta * &0) at_posinfinity` MP_TAC THENL
     [MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THEN REPEAT(MATCH_MP_TAC REALLIM_LMUL) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_REFL]]]);;
let NS_T46L49X_K_ZERO = prove
 (`!h kap V (Fp:real^2->real^1) (Pi:real^2->real^1) (Hs:num->real->real) Xb C1.
     &0 < h /\ h < &1 / &100 /\ &0 <= kap /\ &1 <= Xb /\
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V Pi /\
     (!x. &0 <= x ==> abs(Hs 0 x) <= &1 /\ abs(Hs 1 x) <= C1) /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> ns_pX Pi X eta = ns_pv Fp X eta pow 2) /\
     (!X eta. &0 <= X /\ abs eta <= &1
              ==> (\x. ns_pv Fp x eta pow 2) real_integrable_on {x | X <= x} /\
                  ns_pv Pi X eta = --(real_integral {x | X <= x} (\x. ns_pv Fp x eta pow 2))) /\
     (!X eta. Xb <= X /\ abs eta <= &1
              ==> ns_pv Fp X eta = ns_l49x_fe kap h Hs (\x. &1) X eta /\
                  ns_pX Fp X eta = ns_l49x_fex kap h Hs (\x. &1) (\x. &0) X eta /\
                  ns_peta Fp X eta = ns_l49x_feeta kap h Hs (\x. &1) X eta)
     ==> !X eta. Xb <= X /\ abs eta <= &1 ==> ns_l49x_K h Fp Pi X eta = &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "h0 h1 k Xb oV chV smF smP HB PX PI fe" THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `Pi:real^2->real^1`; `Hs:num->real->real`; `Xb:real`; `C1:real`]
    NS_T46L49X_PI_RATES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `eta:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `Pi:real^2->real^1`; `Hs:num->real->real`; `Xb:real`; `eta:real`]
    NS_T46L49X_K_CONST) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `Fp:real^2->real^1`; `Pi:real^2->real^1`;
                `Hs:num->real->real`; `Xb:real`; `C1:real`; `eta:real`] NS_T46L49X_K_LIM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`\X. ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1) X eta`;
                 `ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1) Xb eta`; `Xb:real`; `&0`]
    NS_T46L49X_EVENTUALLY_CONST_LIM) THEN
  ASM_SIMP_TAC[]);;

let NS_T46L49X_SETA_LIM = prove
 (`!h kap V (Fp:real^2->real^1) (U:real^2->real^1) (Hs:num->real->real) Xb C1.
     &0 < h /\ h < &1 / &100 /\ &0 <= kap /\ &1 <= Xb /\
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     (!x. &0 <= x ==> abs(Hs 0 x) <= &1 /\ abs(Hs 1 x) <= C1) /\
     (!X eta. Xb <= X /\ abs eta <= &1 ==> ns_pv U X eta = &0) /\
     (!eta. abs eta <= &1 ==> ((\X. ns_momS Fp U X eta) ---> &0) at_posinfinity) /\
     (!X eta. Xb <= X /\ abs eta <= &1
              ==> ns_pv Fp X eta = ns_l49x_fe kap h Hs (\x. &1) X eta /\
                  ns_peta Fp X eta = ns_l49x_feeta kap h Hs (\x. &1) X eta)
     ==> !eta. abs eta <= &1
               ==> ((\X. ns_bp_deta (ns_momS Fp U) X eta) ---> &0) at_posinfinity`,
  REPEAT GEN_TAC THEN INTRO_TAC "h0 h1 k Xb oV chV smF smU HB U0 Slim fe" THEN
  SUBGOAL_THEN `&0 <= C1` ASSUME_TAC THENL
   [USE_THEN "HB" (MP_TAC o SPEC `&0`) THEN REWRITE_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
    [`\X s. ns_momS (Fp:real^2->real^1) (U:real^2->real^1) X s`;
     `ns_bp_deta (ns_momS (Fp:real^2->real^1) (U:real^2->real^1))`; `Xb:real`]
    NS_T46L49X_DERIV_LIMIT)) THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `X:real`; `eta:real`]
      NS_T46L49X_MOM_GLOBAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real^2->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NS_T46L49X_MMAP_ETA_DERIV THEN EXISTS_TAC `B:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    USE_THEN "Slim" ACCEPT_TAC;
    MATCH_MP_TAC NS_T46L49X_POW_CAUCHY THEN
    MAP_EVERY EXISTS_TAC [`(&8 * kap pow 2 * C1) / &1`; `&1`; `Xb:real`] THEN
    REWRITE_TAC[REAL_LT_01] THEN MAP_EVERY X_GEN_TAC [`X:real`; `Y:real`; `eta:real`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < X /\ &0 < Y` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `X:real`; `eta:real`]
      NS_T46L49X_MOM_GLOBAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B1:real^2->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `Y:real`; `eta:real`]
      NS_T46L49X_MOM_GLOBAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B2:real^2->bool` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `gS = \y:real^2. lift(&2 * drop((U:real^2->real^1) y) *
                                     drop(partial_derivative 2 U y) -
                                     &2 * y$1 * drop((Fp:real^2->real^1) y) *
                                     drop(partial_derivative 2 Fp y))` THEN
    SUBGOAL_THEN `!x. ns_pv (gS:real^2->real^1) x eta =
                      &2 * ns_pv U x eta * ns_peta U x eta -
                      &2 * x * ns_pv Fp x eta * ns_peta Fp x eta` ASSUME_TAC THENL
     [EXPAND_TAC "gS" THEN REWRITE_TAC[ns_pv; ns_peta; LIFT_DROP; VECTOR_2]; ALL_TAC] THEN
    SUBGOAL_THEN `(\x. &2 * ns_pv (U:real^2->real^1) x eta * ns_peta U x eta -
                       &2 * x * ns_pv (Fp:real^2->real^1) x eta * ns_peta Fp x eta)
                  real_integrable_on real_interval[&0,Y]` ASSUME_TAC THENL
     [MP_TAC(SPECL [`V:real^2->bool`; `gS:real^2->real^1`; `Y:real`; `eta:real`]
        NS_T46L49X_LINE_INTEGRABLE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "gS" THEN NS_T46L49X_SL_TAC THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x. &2 * ns_pv (U:real^2->real^1) x eta * ns_peta U x eta -
                        &2 * x * ns_pv (Fp:real^2->real^1) x eta * ns_peta Fp x eta`;
                   `&0`; `Y:real`; `X:real`] REAL_INTEGRAL_COMBINE) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_ARITH `a - (a + b) = --b`; REAL_ABS_NEG] THEN
    MATCH_MP_TAC NS_T46L49X_POW_INT_BOUND THEN ASM_REWRITE_TAC[REAL_LT_01] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
      MAP_EVERY EXISTS_TAC [`&0`; `Y:real`] THEN ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      SUBGOAL_THEN `Xb <= x /\ &1 <= x` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      USE_THEN "U0" (fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `Xb <= x`) (ASSUME `abs eta <= &1`))]) THEN
      USE_THEN "fe" (fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `Xb <= x`) (ASSUME `abs eta <= &1`))]) THEN
      MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `C1:real`; `x:real`;
                    `eta:real`] NS_T46L49X_FE_SQ_BOUNDS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_SUB_LZERO; REAL_ABS_NEG] THEN
      REWRITE_TAC[real_div; REAL_INV_1; REAL_MUL_RID]]]);;
let NS_T46L49X_ABS_SCALE_LE = prove
 (`!e x. abs e <= &1 ==> abs(e * x) <= abs x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_T46L49X_N_CONST = prove
 (`!h V (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xb eta.
     &0 < Xb /\ open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\
     smooth_map_on V U /\ smooth_map_on V Pi /\ abs eta <= &1 /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> ns_pX Pi X eta = ns_pv Fp X eta pow 2) /\
     (!X. Xb <= X ==> ns_pv U X eta = &0 /\ ns_l49x_K h Fp Pi X eta = &0)
     ==> !X. Xb <= X ==> ns_l49x_N h Fp U Pi X eta = ns_l49x_N h Fp U Pi Xb eta`,
  REPEAT GEN_TAC THEN INTRO_TAC "Xb oV chV smF smU smP e1 PX UK" THEN
  MP_TAC(ISPECL [`\X. ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1)
                                  (Pi:real^2->real^1) X eta`;
                 `{x:real | Xb <= x}`] HAS_REAL_DERIVATIVE_ZERO_CONSTANT) THEN
  REWRITE_TAC[IS_REALINTERVAL_CLAUSES; IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `X:real` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`V:real^2->bool`; `X + &1`] NS_T46L49X_STAR_BOX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    USE_THEN "UK" (MP_TAC o C MATCH_MP (ASSUME `Xb <= X`) o SPEC `X:real`) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                   `ns_bp_box (--e) (X + &1) (&1 + e)`; `X:real`; `eta:real`]
      NS_T46L49X_N_DERIV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_T46L49X_BP_BOX_OPEN] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
        USE_THEN "PX" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_T46L49X_PI_MIXED_CLOSED THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `cc:real`) THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[REAL_LE_REFL]]);;

let NS_T46L49X_N_LIM = prove
 (`!h kap (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xb C1 eta.
     &0 < h /\ h < &1 / &100 /\ &1 <= Xb /\ abs eta <= &1 /\ &0 <= C1 /\
     ((\X. ns_momS Fp U X eta) ---> &0) at_posinfinity /\
     ((\X. ns_bp_deta (ns_momS Fp U) X eta) ---> &0) at_posinfinity /\
     (!X. Xb <= X ==> abs(ns_pv Pi X eta) <=
                      kap pow 2 / (&1 + &2 * h) * X rpow (--(&1 + &2 * h))) /\
     (!X. Xb <= X ==> abs(ns_peta Pi X eta) <=
                      (&8 * kap pow 2 * C1) / &2 * X rpow (--(&2)))
     ==> ((\X. ns_l49x_N h Fp U Pi X eta) ---> &0) at_posinfinity`,
  REPEAT GEN_TAC THEN INTRO_TAC "h0 h1 Xb e1 C1 L1 L2 P1 P2" THEN
  MATCH_MP_TAC NS_T46L49X_NULL_BOUND THEN
  EXISTS_TAC `\X. &4 * h * eta * ns_momS (Fp:real^2->real^1) (U:real^2->real^1) X eta -
                  ns_dd eta * ns_bp_deta (ns_momS Fp U) X eta` THEN
  MAP_EVERY EXISTS_TAC [`&2 * kap pow 2 + &4 * kap pow 2 * C1`; `&2 * h`; `Xb:real`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `((\X. &4 * h * eta * ns_momS (Fp:real^2->real^1) (U:real^2->real^1) X eta -
            ns_dd eta * ns_bp_deta (ns_momS Fp U) X eta) --->
       &4 * h * eta * &0 - ns_dd eta * &0) at_posinfinity` MP_TAC THENL
     [MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THEN REPEAT(MATCH_MP_TAC REALLIM_LMUL) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_REFL]]] THEN
  X_GEN_TAC `X:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_l49x_N] THEN
  SUBGOAL_THEN `&0 < X /\ &1 <= X` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `eta:real` NS_T46L49X_ETA2_LE1) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X rpow (--(&2 * h))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(X * ns_pv (Pi:real^2->real^1) X eta) <=
                kap pow 2 / (&1 + &2 * h) * X rpow (--(&2 * h))` ASSUME_TAC THENL
   [USE_THEN "P1" (MP_TAC o C MATCH_MP (ASSUME `Xb <= X`) o SPEC `X:real`) THEN
    SIMP_TAC[NS_T46L49X_RPOW_NEG_N; REAL_POW_1; ASSUME `&0 < X`] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < X ==> abs X = X`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `X * kap pow 2 / (&1 + &2 * h) * X rpow (--(&2 * h)) / X` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(X * ns_peta (Pi:real^2->real^1) X eta) <=
                &4 * kap pow 2 * C1 * X rpow (--(&2 * h))` ASSUME_TAC THENL
   [USE_THEN "P2" (MP_TAC o REWRITE_RULE[RPOW_NEG; RPOW_POW] o
                   C MATCH_MP (ASSUME `Xb <= X`) o SPEC `X:real`) THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < X ==> abs X = X`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `X * (&8 * kap pow 2 * C1) / &2 * inv(X pow 2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `X * (&8 * kap pow 2 * C1) / &2 * inv(X pow 2) =
                  (&4 * kap pow 2 * C1) * inv X` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&4 * kap pow 2 * C1 * X rpow (--(&2 * h)) =
                  (&4 * kap pow 2 * C1) * X rpow (--(&2 * h))` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `inv X = X rpow (--(&1))` SUBST1_TAC THENL
     [REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(&4 * (&1 / &2 + h) * eta * (X * ns_pv (Pi:real^2->real^1) X eta)) <=
                &2 * kap pow 2 * X rpow (--(&2 * h))` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(eta * (X * ns_pv (Pi:real^2->real^1) X eta)) <=
                  kap pow 2 / (&1 + &2 * h) * X rpow (--(&2 * h))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs(X * ns_pv (Pi:real^2->real^1) X eta)` THEN
      ASM_SIMP_TAC[NS_T46L49X_ABS_SCALE_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `&4 * (&1 / &2 + h) * eta * (X * ns_pv (Pi:real^2->real^1) X eta) =
                  (&4 * (&1 / &2 + h)) * (eta * (X * ns_pv Pi X eta))` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&2 * kap pow 2 * X rpow (--(&2 * h)) =
                  (&4 * (&1 / &2 + h)) * (kap pow 2 / (&1 + &2 * h) * X rpow (--(&2 * h)))`
    SUBST1_TAC THENL [UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L49X_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_dd eta * (X * ns_peta (Pi:real^2->real^1) X eta)) <=
                abs(X * ns_peta Pi X eta)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_ABS_SCALE_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&4 * h * eta * ns_momS (Fp:real^2->real^1) (U:real^2->real^1) X eta -
     ns_dd eta * ns_bp_deta (ns_momS Fp U) X eta +
     X * (&4 * (&1 / &2 + h) * eta * ns_pv (Pi:real^2->real^1) X eta -
          ns_dd eta * ns_peta Pi X eta)) -
    (&4 * h * eta * ns_momS Fp U X eta - ns_dd eta * ns_bp_deta (ns_momS Fp U) X eta) =
    &4 * (&1 / &2 + h) * eta * (X * ns_pv Pi X eta) -
    ns_dd eta * (X * ns_peta Pi X eta)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;
let NS_T46L49X_N_ZERO = prove
 (`!h kap V (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
    (Hs:num->real->real) Xb C1.
     &0 < h /\ h < &1 / &100 /\ &0 <= kap /\ &1 <= Xb /\
     open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     smooth_map_on V Pi /\
     (!x. &0 <= x ==> abs(Hs 0 x) <= &1 /\ abs(Hs 1 x) <= C1) /\
     (!X eta. &0 <= X /\ abs eta <= &1 ==> ns_pX Pi X eta = ns_pv Fp X eta pow 2) /\
     (!X eta. &0 <= X /\ abs eta <= &1
              ==> (\x. ns_pv Fp x eta pow 2) real_integrable_on {x | X <= x} /\
                  ns_pv Pi X eta = --(real_integral {x | X <= x} (\x. ns_pv Fp x eta pow 2))) /\
     (!X eta. Xb <= X /\ abs eta <= &1 ==> ns_pv U X eta = &0) /\
     (!eta. abs eta <= &1 ==> ((\X. ns_momS Fp U X eta) ---> &0) at_posinfinity) /\
     (!X eta. Xb <= X /\ abs eta <= &1
              ==> ns_pv Fp X eta = ns_l49x_fe kap h Hs (\x. &1) X eta /\
                  ns_pX Fp X eta = ns_l49x_fex kap h Hs (\x. &1) (\x. &0) X eta /\
                  ns_peta Fp X eta = ns_l49x_feeta kap h Hs (\x. &1) X eta)
     ==> !X eta. Xb <= X /\ abs eta <= &1 ==> ns_l49x_N h Fp U Pi X eta = &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "h0 h1 k Xb oV chV smF smU smP HB PX PI U0 Slim fe" THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= C1` ASSUME_TAC THENL
   [USE_THEN "HB" (MP_TAC o SPEC `&0`) THEN REWRITE_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `Pi:real^2->real^1`; `Hs:num->real->real`; `Xb:real`; `C1:real`]
    NS_T46L49X_PI_RATES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `eta:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `Pi:real^2->real^1`; `Hs:num->real->real`; `Xb:real`; `C1:real`]
    NS_T46L49X_K_ZERO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Hs:num->real->real`; `Xb:real`; `C1:real`]
    NS_T46L49X_SETA_LIM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `eta:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                `Pi:real^2->real^1`; `Xb:real`; `eta:real`] NS_T46L49X_N_CONST) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                `Pi:real^2->real^1`; `Xb:real`; `C1:real`; `eta:real`] NS_T46L49X_N_LIM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`\X. ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1)
                                  (Pi:real^2->real^1) X eta`;
                 `ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xb eta`;
                 `Xb:real`; `&0`] NS_T46L49X_EVENTUALLY_CONST_LIM) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma A.8: T0 = 0 beyond Xb = e^3 Xtail.                                  *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_C1_EVAL = prove
 (`!h. product {k | k < 1} (\k. h + &k) * product {k | k < 1} (\k. &1 + h + &k) =
       h * (&1 + h)`,
  GEN_TAC THEN SUBGOAL_THEN `{k:num | k < 1} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[PRODUCT_SING; REAL_ADD_RID]);;

let NS_T46L49X_HEAT_FACTS = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> ?Hs:num->real->real C1.
             (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\
             (!x. &0 <= x ==> Hs 0 x = ns_heat_H h x) /\
             (!x. &0 <= x ==> abs(Hs 0 x) <= &1 /\ abs(Hs 1 x) <= C1) /\
             (!x. &0 <= x ==> abs(Hs 0 x - &1) <= C1 * x) /\
             (!x. &0 <= x ==> x pow 2 * Hs 2 x + (&1 + &2 * (&1 + h) * x) * Hs 1 x +
                              (&1 + h) * h * Hs 0 x = &0) /\
             (!x. &0 <= x ==> Hs 1 x <= &0) /\
             &0 <= C1 /\ C1 <= &2 * h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_T46L49X_HEAT_SEQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Hs:num->real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `Hs:num->real->real` THEN
  EXISTS_TAC `product {k | k < 1} (\k. h + &k) * product {k | k < 1} (\k. &1 + h + &k)` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `!x. &0 <= x ==> abs((Hs:num->real->real) 1 x) <=
                    product {k | k < 1} (\k. h + &k) * product {k | k < 1} (\k. &1 + h + &k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`h:real`; `x:real`] NS_HEAT_H_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(Hs:num->real->real) 0`; `(Hs:num->real->real) 1`; `{x:real | &0 <= x}`;
                   `product {k | k < 1} (\k. h + &k) * product {k | k < 1} (\k. &1 + h + &k)`]
      REAL_DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[IS_REALINTERVAL_CLAUSES; IN_ELIM_THM] THEN ANTS_TAC THENL
     [X_GEN_TAC `y:real` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `y:real`] o
        check (fun th -> can (term_match [] `!n x. ((Hs:num->real->real) n has_real_derivative
                                                    Hs (SUC n) x) (atreal x)`) (concl th))) THEN
      CONV_TAC(ONCE_DEPTH_CONV NUM_SUC_CONV) THEN SIMP_TAC[];
      DISCH_THEN(MP_TAC o SPECL [`x:real`; `&0`]) THEN
      ASM_SIMP_TAC[REAL_LE_REFL; REAL_SUB_RZERO; NS_HEAT_H_ZERO] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`]];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((Hs:num->real->real) 1 (&0))` THEN
    REWRITE_TAC[REAL_ABS_POS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[REAL_LE_REFL];
    REWRITE_TAC[NS_T46L49X_C1_EVAL] THEN
    SUBGOAL_THEN `h * (&1 + h) <= h * &2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;
let NS_T46L49_A8 = prove
 (`!h Rstar xtail rho (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_l49_ext h Rstar xtail rho cinf Fo Uo
     ==> !XR (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
           ns_l49_edge_hyp h Rstar xtail cinf Fo Uo XR Fp U Pi
           ==> ns_l49_edge_c1 h XR xtail Fp U Pi`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49_ext] THEN
  INTRO_TAC "h0 h1 r0 r1 xt0 R0 ext" THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49_edge_hyp; ns_l49_edge_c1] THEN
  INTRO_TAC "RX VV pos FU lims PI" THEN
  USE_THEN "ext" (MP_TAC o C MATCH_MP (ASSUME `Rstar <= XR`) o SPEC `XR:real`) THEN
  INTRO_TAC "c0 xt100 amp Uo0 E" THEN
  REMOVE_THEN "VV" (X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `h:real` NS_T46L49X_HEAT_FACTS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Hs:num->real->real` (X_CHOOSE_THEN `C1:real` STRIP_ASSUME_TAC)) THEN
  (* constants *)
  SUBGOAL_THEN `&1 <= exp(&3)` ASSUME_TAC THENL
   [MP_TAC(SPEC `&3` REAL_EXP_LE_X) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `exp(&1 / &2) <= exp(&3)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < XR * xtail` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `XR * xtail <= exp(&3) * XR * xtail /\ &1 <= exp(&3) * XR * xtail /\
                exp(&1 / &2) * XR * xtail <= exp(&3) * XR * xtail` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (e - &1) * x ==> x <= e * x`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `XR * xtail` THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `&0 <= (e - &1) * x ==> x <= e * x`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Xb = exp(&3) * XR * xtail` THEN
  ABBREV_TAC `kap = cinf(XR:real) / sqrt(&2)` THEN
  SUBGOAL_THEN `&0 <= kap` ASSUME_TAC THENL
   [EXPAND_TAC "kap" THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; SQRT_POS_LE; REAL_POS];
    ALL_TAC] THEN
  (* U vanishes beyond Xtail *)
  SUBGOAL_THEN `!X eta. XR * xtail <= X /\ abs eta <= &1 ==> ns_pv (U:real^2->real^1) X eta = &0`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. Xb <= X /\ abs eta <= &1 ==> ns_pv (U:real^2->real^1) X eta = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match [] `!X eta. XR * xtail <= X /\ abs eta <= &1
                                  ==> ns_pv (U:real^2->real^1) X eta = &0`) (concl th))) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the explicit exterior profile *)
  MP_TAC(SPECL [`h:real`; `rho:real`; `cinf(XR:real):real`; `XR * xtail`; `Hs:num->real->real`;
                `(Fo:real->real^2->real^1) XR`; `Fp:real^2->real^1`] NS_T46L49X_EXT_FE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `!X eta. Xb <= X /\ abs eta <= &1
                        ==> ns_pv (Fp:real^2->real^1) X eta =
                            ns_l49x_fe kap h Hs (\x. &1) X eta` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `exp(&1 / &2) * XR * xtail <= X` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_l49x_fe] THEN
    SUBGOAL_THEN `ns_l49_fo rho (log(X / (XR * xtail))) = &1` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC NS_T46L49X_FO_ONE THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log(exp(&3))` THEN CONJ_TAC THENL
     [REWRITE_TAC[LOG_EXP; REAL_LE_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    UNDISCH_TAC `Xb <= X` THEN EXPAND_TAC "Xb" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `\x:real. &1`; `\x:real. &0`;
                `\x:real. &0`; `Fp:real^2->real^1`; `V:real^2->bool`; `Xb:real`]
    NS_T46L49X_FE_AGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN CONJ_TAC THENL
     [REWRITE_TAC[o_DEF; SMOOTH_MAP_ON_CONST]; ASM_REAL_ARITH_TAC];
    DISCH_TAC] THEN
  (* moments vanish beyond Xtail *)
  MP_TAC(SPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `XR * xtail`]
    NS_T46L49X_EXT_ZERO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  (* G = 0 and N = 0 beyond Xb *)
  MP_TAC(SPECL [`h:real`; `cinf(XR:real):real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Hs:num->real->real`; `Xb:real`; `C1:real`]
    NS_T46L49X_G_ZERO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `Hs:num->real->real`; `Xb:real`;
                `C1:real`] NS_T46L49X_N_ZERO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  (* conclusion *)
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `XR * xtail <= X /\ &0 < X` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                `X:real`; `eta:real`] NS_T46L49X_T0_EXT_FORM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Prop A.10, the smooth step: the derivative of the flat weight w and of   *)
(* sigma = w / (w + w(1 - .)), and the bound 0 <= sigma' <= 64.             *)
(* ------------------------------------------------------------------------- *)

let ns_l49x_w1 = new_definition
 `ns_l49x_w1 t = if t <= &0 then &0 else &2 / t pow 3 * exp(--(&1 / t pow 2))`;;

let NS_T46L49X_FLATW1_DERIV = prove
 (`!t. (ns_bp_flatw (&1) has_real_derivative ns_l49x_w1 t) (atreal t)`,
  GEN_TAC THEN
  MP_TAC(SPEC `&1` NS_T46L49X_POLY_SEQUENCE2) THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:num->real->real`
    (X_CHOOSE_THEN `Q':num->real->real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!y. (Q':num->real->real) 0 y = &0` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`(Q:num->real->real) 0`; `y:real`] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&1`; `Q:num->real->real`; `Q':num->real->real`]
    NS_T46L49X_FLAT2_SEQ_DERIV) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN(MP_TAC o SPECL [`0`; `t:real`]) THEN
  SUBGOAL_THEN `!t. --(&1 * inv t pow 2) = --(&1 / t pow 2)` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[real_div; REAL_POW_INV]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `(f = g /\ a = b) ==> (f has_real_derivative a) net
                                            ==> (g has_real_derivative b) net`) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; ns_bp_flatw; REAL_MUL_LID]; ALL_TAC] THEN
  REWRITE_TAC[ns_l49x_w1] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(t = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let ns_l49x_sig1 = new_definition
 `ns_l49x_sig1 t =
    (ns_l49x_w1 t * ns_bp_flatw (&1) (&1 - t) + ns_bp_flatw (&1) t * ns_l49x_w1 (&1 - t)) /
    (ns_bp_flatw (&1) t + ns_bp_flatw (&1) (&1 - t)) pow 2`;;

let NS_T46L49X_SIG_DERIV = prove
 (`!t. (ns_l49_sig has_real_derivative ns_l49x_sig1 t) (atreal t)`,
  GEN_TAC THEN
  SUBGOAL_THEN `ns_l49_sig = (\t. ns_bp_flatw (&1) t /
                                  (ns_bp_flatw (&1) t + ns_bp_flatw (&1) (&1 - t)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49_sig]; ALL_TAC] THEN
  SUBGOAL_THEN `((\t. ns_bp_flatw (&1) (&1 - t)) has_real_derivative
                 --(ns_l49x_w1 (&1 - t))) (atreal t)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\t:real. &1 - t`; `ns_bp_flatw (&1)`; `--(&1)`;
                   `ns_l49x_w1 (&1 - t)`; `t:real`] REAL_DIFF_CHAIN_ATREAL) THEN
    REWRITE_TAC[NS_T46L49X_FLATW1_DERIV; o_DEF] THEN ANTS_TAC THENL
     [REAL_DIFF_TAC THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) net
                                     ==> (f has_real_derivative b) net`) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t. ns_bp_flatw (&1) t + ns_bp_flatw (&1) (&1 - t)) has_real_derivative
                 (ns_l49x_w1 t - ns_l49x_w1 (&1 - t))) (atreal t)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP HAS_REAL_DERIVATIVE_ADD (CONJ (SPEC `t:real` NS_T46L49X_FLATW1_DERIV)
      (ASSUME `((\t. ns_bp_flatw (&1) (&1 - t)) has_real_derivative
                --(ns_l49x_w1 (&1 - t))) (atreal t)`))) THEN
    REWRITE_TAC[GSYM real_sub] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_bp_flatw (&1)`; `ns_l49x_w1 t`;
                 `\t. ns_bp_flatw (&1) t + ns_bp_flatw (&1) (&1 - t)`;
                 `ns_l49x_w1 t - ns_l49x_w1 (&1 - t)`; `t:real`]
    HAS_REAL_DERIVATIVE_DIV_ATREAL) THEN
  ASM_REWRITE_TAC[NS_T46L49X_FLATW1_DERIV] THEN ANTS_TAC THENL
   [MP_TAC(SPEC `t:real` NS_T46L49X_FLATW_DENOM_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `(f = g /\ a = b) ==> (f has_real_derivative a) net
                                            ==> (g has_real_derivative b) net`) THEN
  REWRITE_TAC[FUN_EQ_THM; ns_l49x_sig1] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;
let NS_T46L49X_EXP_QUARTIC = prove
 (`!x. &0 <= x ==> x pow 4 <= &256 * exp x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `exp x = exp(x / &4) pow 4` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x / &4 <= exp(x / &4)` ASSUME_TAC THENL
   [MP_TAC(SPEC `x / &4` REAL_EXP_LE_X) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(x / &4) pow 4 <= exp(x / &4) pow 4` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_DIV] THEN CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
  REAL_ARITH_TAC);;

let NS_T46L49X_FLAT_CUBE = prove
 (`!t. &0 < t /\ t <= &1 / &4 ==> exp(--(&1 / t pow 2)) / t pow 3 <= &1 / &4`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `&1 / t pow 2` NS_T46L49X_EXP_QUARTIC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_POW_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_NEG] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < exp(&1 / t pow 2)` ASSUME_TAC THENL [REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t pow 3` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `inv(exp(&1 / t pow 2)) <= &256 * t pow 8` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv((&1 / t pow 2) pow 4 / &256)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_ARITH `&0 < &256`] THEN
        MATCH_MP_TAC REAL_POW_LT THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT; REAL_LT_01];
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&256 * t pow 8` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `t pow 5 <= (&1 / &4) pow 5` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&256 * t pow 8 = (&256 * t pow 5) * t pow 3 /\
                &1 / &4 * t pow 3 = (&1 / &4) * t pow 3` (fun th -> REWRITE_TAC[th]) THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  UNDISCH_TAC `t pow 5 <= (&1 / &4) pow 5` THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REAL_ARITH_TAC);;

let NS_T46L49X_EXP2_LE16 = prove
 (`exp(&2) <= &16`,
  SUBGOAL_THEN `exp(&2) = exp(&1 / &2) pow 4` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&1 / &2` REAL_EXP_BOUND_LEMMA) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `exp(&1 / &2) pow 4 <= &2 pow 4` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REAL_ARITH_TAC]);;

let NS_T46L49X_SIG1_SYM = prove
 (`!t. ns_l49x_sig1 (&1 - t) = ns_l49x_sig1 t`,
  GEN_TAC THEN REWRITE_TAC[ns_l49x_sig1; REAL_ARITH `&1 - (&1 - t) = t`] THEN
  BINOP_TAC THEN REWRITE_TAC[] THENL [REAL_ARITH_TAC; AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC]);;

let NS_T46L49X_SIG1_OUT = prove
 (`!t. t <= &0 \/ &1 <= t ==> ns_l49x_sig1 t = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49x_sig1; ns_l49x_w1; ns_bp_flatw] THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID; REAL_MUL_RZERO] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; real_div; REAL_MUL_LZERO];
    SUBGOAL_THEN `&1 - t <= &0` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID] THEN
    REWRITE_TAC[real_div; REAL_MUL_LZERO]]);;

let NS_T46L49X_SIG1_INNER = prove
 (`!t. &0 < t /\ t < &1
       ==> ns_l49x_sig1 t =
           (&2 * exp(--(&1 / t pow 2)) * exp(--(&1 / (&1 - t) pow 2)) *
            (&1 / t pow 3 + &1 / (&1 - t) pow 3)) /
           (exp(--(&1 / t pow 2)) + exp(--(&1 / (&1 - t) pow 2))) pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49x_sig1; ns_l49x_w1; ns_bp_flatw] THEN
  SUBGOAL_THEN `~(t <= &0) /\ ~(&1 - t <= &0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_T46L49X_SIG1_NONNEG = prove
 (`!t. &0 <= ns_l49x_sig1 t`,
  GEN_TAC THEN ASM_CASES_TAC `t <= &0 \/ &1 <= t` THENL
   [ASM_SIMP_TAC[NS_T46L49X_SIG1_OUT; REAL_LE_REFL]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM; REAL_NOT_LE]) THEN
  ASM_SIMP_TAC[NS_T46L49X_SIG1_INNER] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  REWRITE_TAC[REAL_POS; REAL_EXP_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
  REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC);;
let NS_T46L49X_SIG1_LOW = prove
 (`!t. &0 < t /\ t < &1 / &4 ==> ns_l49x_sig1 t <= &16`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NS_T46L49X_SIG1_INNER; REAL_ARITH `t < &1 / &4 ==> t < &1`] THEN
  MP_TAC(SPEC `t:real` NS_T46L49X_FLAT_CUBE) THEN ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ABBREV_TAC `a = exp(--(&1 / t pow 2))` THEN
  ABBREV_TAC `b = exp(--(&1 / (&1 - t) pow 2))` THEN
  SUBGOAL_THEN `&0 < a /\ &0 < b` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN EXPAND_TAC "b" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t pow 3 /\ t pow 3 <= (&1 / &4) pow 3` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / (&1 - t) pow 3 <= &3` ASSUME_TAC THENL
   [SUBGOAL_THEN `(&3 / &4) pow 3 <= (&1 - t) pow 3` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (&1 - t) pow 3` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[REAL_LE_LDIV_EQ] THEN CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `a <= &1 / &256` ASSUME_TAC THENL
   [SUBGOAL_THEN `a = (a / t pow 3) * t pow 3` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < t pow 3` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &4) * (&1 / &4) pow 3` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
      CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &16 <= b` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(--(&2))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_EXP_NEG] THEN MP_TAC NS_T46L49X_EXP2_LE16 THEN
      MP_TAC(SPEC `&2` REAL_EXP_POS_LT) THEN
      SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < &16`] THEN
      REWRITE_TAC[real_div; REAL_MUL_LID] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `inv(&16) <= inv(exp(&2))` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
      REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
      SUBGOAL_THEN `&0 < (&1 - t) pow 2` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      SUBGOAL_THEN `(&3 / &4) pow 2 <= (&1 - t) pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (a + b) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `b * (a * (&1 / t pow 3)) <= b / &4` ASSUME_TAC THENL
   [SUBGOAL_THEN `a * (&1 / t pow 3) = a / t pow 3` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_LID]; ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `b * (a * (&1 / (&1 - t) pow 3)) <= b * (&3 / &256)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &256) * &3` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `b <= &16 * (a + b) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&16 * b pow 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN
      SUBGOAL_THEN `&16 * b * b = (&16 * b) * b` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L49X_SIG1_MID = prove
 (`!t. &1 / &4 <= t /\ t <= &3 / &4 ==> ns_l49x_sig1 t <= &64`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NS_T46L49X_SIG1_INNER; REAL_ARITH `&1 / &4 <= t ==> &0 < t`;
               REAL_ARITH `t <= &3 / &4 ==> t < &1`] THEN
  ABBREV_TAC `a = exp(--(&1 / t pow 2))` THEN
  ABBREV_TAC `b = exp(--(&1 / (&1 - t) pow 2))` THEN
  SUBGOAL_THEN `&0 < a /\ &0 < b` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN EXPAND_TAC "b" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. &1 / &4 <= x ==> &1 / x pow 3 <= &64` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(&1 / &4) pow 3 <= x pow 3 /\ &0 < x pow 3` MP_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
                      MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    UNDISCH_TAC `(&1 / &4) pow 3 <= x pow 3` THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / t pow 3 <= &64 /\ &1 / (&1 - t) pow 3 <= &64` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (a + b) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `&0 < a * b` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(a * b) * (&1 / t pow 3) <= (a * b) * &64 /\
                (a * b) * (&1 / (&1 - t) pow 3) <= (a * b) * &64` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (a - b) pow 2` MP_TAC THENL [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_2] THEN
  UNDISCH_TAC `(a * b) * (&1 / t pow 3) <= (a * b) * &64` THEN
  UNDISCH_TAC `(a * b) * (&1 / (&1 - t) pow 3) <= (a * b) * &64` THEN
  REAL_ARITH_TAC);;

let NS_T46L49X_SIG1_BOUND = prove
 (`!t. &0 <= ns_l49x_sig1 t /\ ns_l49x_sig1 t <= &64`,
  GEN_TAC THEN REWRITE_TAC[NS_T46L49X_SIG1_NONNEG] THEN
  ASM_CASES_TAC `t <= &0 \/ &1 <= t` THENL
   [ASM_SIMP_TAC[NS_T46L49X_SIG1_OUT] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `t < &1 / &4` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&16` THEN
    CONJ_TAC THENL [MATCH_MP_TAC NS_T46L49X_SIG1_LOW THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `t <= &3 / &4` THENL
   [MATCH_MP_TAC NS_T46L49X_SIG1_MID THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM NS_T46L49X_SIG1_SYM] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&16` THEN
  CONJ_TAC THENL [MATCH_MP_TAC NS_T46L49X_SIG1_LOW THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;
(* ------------------------------------------------------------------------- *)
(* Prop A.10: the terminal factor phi(t) = f_o(log(t / xt)) on t > 0.        *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_SIG_RANGE = prove
 (`!s. &0 <= ns_l49_sig s /\ ns_l49_sig s <= &1 /\ (s < &1 ==> ns_l49_sig s < &1)`,
  GEN_TAC THEN REWRITE_TAC[ns_l49_sig] THEN
  MP_TAC(SPEC `s:real` NS_T46L49X_FLATW_DENOM_POS) THEN
  SUBGOAL_THEN `&0 <= ns_bp_flatw (&1) s /\ &0 <= ns_bp_flatw (&1) (&1 - s)` MP_TAC THENL
   [REWRITE_TAC[ns_bp_flatw] THEN CONJ_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_LE_REFL; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `s < &1 ==> &0 < ns_bp_flatw (&1) (&1 - s)` MP_TAC THENL
   [REWRITE_TAC[ns_bp_flatw] THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`ns_bp_flatw (&1) s`, `a:real`) THEN
  SPEC_TAC(`ns_bp_flatw (&1) (&1 - s)`, `b:real`) THEN REPEAT GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < a + b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ; REAL_LT_LDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L49X_FO_RANGE = prove
 (`!rho y. &0 <= rho
           ==> &1 - rho <= ns_l49_fo rho y /\ ns_l49_fo rho y <= &1 /\
               (&0 < rho /\ y < &3 ==> ns_l49_fo rho y < &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_l49_fo] THEN
  MP_TAC(SPEC `(y - &1) / &2` NS_T46L49X_SIG_RANGE) THEN
  SPEC_TAC(`ns_l49_sig((y - &1) / &2)`, `sg:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= rho * sg ==> &1 - rho <= &1 - rho * (&1 - sg)`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REAL_ARITH `&0 <= rho * (&1 - sg) ==> &1 - rho * (&1 - sg) <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN
    SUBGOAL_THEN `sg < &1` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < rho * (&1 - sg) ==> &1 - rho * (&1 - sg) < &1`) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L49X_PHIO_DERIV = prove
 (`!rho xt t. &0 < xt /\ &0 < t
              ==> ((\t. ns_l49_fo rho (log(t / xt))) has_real_derivative
                   rho / &2 * ns_l49x_sig1 ((log(t / xt) - &1) / &2) / t) (atreal t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49_fo] THEN
  SUBGOAL_THEN `((\t. (log(t / xt) - &1) / &2) has_real_derivative inv(&2 * t)) (atreal t)`
  ASSUME_TAC THENL
   [REAL_DIFF_TAC THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
    UNDISCH_TAC `&0 < t` THEN UNDISCH_TAC `&0 < xt` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. (log(t / xt) - &1) / &2`; `ns_l49_sig`; `inv(&2 * t)`;
                 `ns_l49x_sig1 ((log(t / xt) - &1) / &2)`; `t:real`]
    REAL_DIFF_CHAIN_ATREAL) THEN
  ASM_REWRITE_TAC[NS_T46L49X_SIG_DERIV; o_DEF] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\t. ns_l49_sig((log(t / xt) - &1) / &2)`;
                 `ns_l49x_sig1 ((log(t / xt) - &1) / &2) * inv(&2 * t)`;
                 `rho:real`; `t:real`] HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\t:real. &1 - rho`; `&0`;
                 `\t. rho * ns_l49_sig((log(t / xt) - &1) / &2)`;
                 `rho * ns_l49x_sig1 ((log(t / xt) - &1) / &2) * inv(&2 * t)`;
                 `atreal t`] HAS_REAL_DERIVATIVE_ADD) THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
  MATCH_MP_TAC(MESON[] `(f = g /\ a = b) ==> (f has_real_derivative a) net
                                            ==> (g has_real_derivative b) net`) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THENL
   [REAL_ARITH_TAC; UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD]);;
let NS_T46L49X_SL_FLATW1 = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(ns_bp_flatw (&1) (f x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49X_SL_COMP THEN
  ASM_SIMP_TAC[NS_T46L49X_FLATW_SMOOTH; REAL_LT_01]);;

let NS_T46L49X_PHIO_SMOOTH = prove
 (`!rho xt. &0 < xt
            ==> smooth_map_on {x:real^1 | &0 < drop x}
                  (lift o (\t. ns_l49_fo rho (log(t / xt))) o drop)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[o_DEF; ns_l49_fo; ns_l49_sig] THEN
  SUBGOAL_THEN `open {x:real^1 | &0 < drop x}` ASSUME_TAC THENL
   [REWRITE_TAC[OPEN_DROP_POSITIVE]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {x:real^1 | &0 < drop x}
                  (\x. lift((log(drop x / xt) - &1) / &2))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_DIV THEN ASM_REWRITE_TAC[NS_T46L49X_SL_CONST] THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_T46L49X_SL_SUB THEN ASM_REWRITE_TAC[NS_T46L49X_SL_CONST] THEN
    MATCH_MP_TAC NS_T46L49X_SL_LOG THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_SL_DIV THEN ASM_REWRITE_TAC[NS_T46L49X_SL_CONST] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46L49X_SL_DROP THEN REWRITE_TAC[SMOOTH_MAP_ON_ID];
        ASM_REAL_ARITH_TAC];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_DIV]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_SL_SUB THEN ASM_REWRITE_TAC[NS_T46L49X_SL_CONST] THEN
  MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[NS_T46L49X_SL_CONST] THEN
  MATCH_MP_TAC NS_T46L49X_SL_SUB THEN ASM_REWRITE_TAC[NS_T46L49X_SL_CONST] THEN
  MATCH_MP_TAC NS_T46L49X_SL_DIV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_FLATW1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46L49X_SL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_T46L49X_SL_FLATW1 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L49X_SL_SUB THEN ASM_REWRITE_TAC[NS_T46L49X_SL_CONST];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `(log(drop(x:real^1) / xt) - &1) / &2` NS_T46L49X_FLATW_DENOM_POS) THEN
    ASM_REAL_ARITH_TAC]);;

let NS_T46L49X_PHIO_DERIVS = prove
 (`!rho xt. &0 < xt
     ==> ?phi1 phi2:real->real.
           (!t. &0 < t ==> ((\t. ns_l49_fo rho (log(t / xt))) has_real_derivative phi1 t)
                           (atreal t)) /\
           (!t. &0 < t ==> (phi1 has_real_derivative phi2 t) (atreal t)) /\
           (!t. &0 < t ==> phi1 t = rho / &2 * ns_l49x_sig1 ((log(t / xt) - &1) / &2) / t)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `G = \w:real^2. lift(ns_l49_fo rho (log((w:real^2)$1 / xt)))` THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1}` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w:real^2 | &0 < w$1} (G:real^2->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    MP_TAC(ISPECL [`{w:real^2 | &0 < w$1}`; `{x:real^1 | &0 < drop x}`;
                   `\w:real^2. lift(w$1)`; `\t. ns_l49_fo rho (log(t / xt))`]
      SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
    ASM_SIMP_TAC[NS_T46L49X_PHIO_SMOOTH; OPEN_DROP_POSITIVE; IN_ELIM_THM; LIFT_DROP;
                 NS_T46L49X_SL_COORD];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`\t. ns_pX (G:real^2->real^1) t (&0)`;
                        `\t. ns_pX (partial_derivative 1 (G:real^2->real^1)) t (&0)`] THEN
  SUBGOAL_THEN `!t. &0 < t ==> vector[t; &0] IN {w:real^2 | &0 < w$1}` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; VECTOR_2]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. ns_pv (G:real^2->real^1) t (&0) = ns_l49_fo rho (log(t / xt))`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[ns_pv; LIFT_DROP; VECTOR_2]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. &0 < t ==> ((\t. ns_l49_fo rho (log(t / xt))) has_real_derivative
                                 ns_pX (G:real^2->real^1) t (&0)) (atreal t)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`{w:real^2 | &0 < w$1}`; `G:real^2->real^1`; `t:real`; `&0`]
      NSMF_PV_DERIV_X) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`{w:real^2 | &0 < w$1}`; `G:real^2->real^1`; `t:real`; `&0`]
      NSMF_PX_DERIV_X) THEN
    ASM_SIMP_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\t. ns_l49_fo rho (log(t / xt))`; `t:real`] THEN
    ASM_SIMP_TAC[NS_T46L49X_PHIO_DERIV]]);;
(* The explicit profile with a factor phi, in terms of the pure heat profile *)
(* (phi = 1), and the heat residuals with the factor.                        *)
let NS_T46L49X_FE_PHI_SPLIT = prove
 (`!kap h (Hs:num->real->real) (phi:real->real) phi1 phi2 t eta.
     &0 < t
     ==> ns_l49x_fe kap h Hs phi t eta = ns_l49x_fe kap h Hs (\x. &1) t eta * phi t /\
         ns_l49x_fex kap h Hs phi phi1 t eta =
         ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta * phi t +
         ns_l49x_fe kap h Hs (\x. &1) t eta * phi1 t /\
         ns_l49x_feeta kap h Hs phi t eta = ns_l49x_feeta kap h Hs (\x. &1) t eta * phi t /\
         ns_l49x_fexx kap h Hs phi phi1 phi2 t eta =
         ns_l49x_fexx kap h Hs (\x. &1) (\x. &0) (\x. &0) t eta * phi t +
         &2 * ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta * phi1 t +
         ns_l49x_fe kap h Hs (\x. &1) t eta * phi2 t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_l49x_fe; ns_l49x_feeta; ns_l49x_fex; ns_l49x_fexx] THEN
  MP_TAC(SPECL [`t:real`; `--(&1 + h)`] NS_T46L49X_RPOW_STEP) THEN
  MP_TAC(SPECL [`t:real`; `--(&2 + h)`] NS_T46L49X_RPOW_STEP) THEN
  ASM_REWRITE_TAC[REAL_ARITH `--(&1 + h) - &1 = --(&2 + h)`;
                  REAL_ARITH `--(&2 + h) - &1 = --(&3 + h)`] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`(Hs:num->real->real) 0 (&2 * ns_dd eta / t)`, `a0:real`) THEN
  SPEC_TAC(`(Hs:num->real->real) 1 (&2 * ns_dd eta / t)`, `a1:real`) THEN
  SPEC_TAC(`(Hs:num->real->real) 2 (&2 * ns_dd eta / t)`, `a2:real`) THEN
  SPEC_TAC(`t rpow (--(&3 + h))`, `q:real`) THEN
  UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD);;

let NS_T46L49X_HEAT_RESID_G_PHI = prove
 (`!kap h (Hs:num->real->real) (phi:real->real) phi1 phi2 t eta.
     &0 < t /\
     (&2 * ns_dd eta / t) pow 2 * Hs 2 (&2 * ns_dd eta / t) +
     (&1 + &2 * (&1 + h) * (&2 * ns_dd eta / t)) * Hs 1 (&2 * ns_dd eta / t) +
     (&1 + h) * h * Hs 0 (&2 * ns_dd eta / t) = &0
     ==> (&1 - h) * ns_l49x_fe kap h Hs phi t eta -
         (&1 / &2 - h) * eta * ns_l49x_feeta kap h Hs phi t eta -
         &2 * ns_l49x_fe kap h Hs phi t eta -
         t * ns_l49x_fex kap h Hs phi phi1 t eta +
         &4 * ns_Lh h eta * ns_l49x_fex kap h Hs phi phi1 t eta +
         &2 * ns_Lh h eta * t * ns_l49x_fexx kap h Hs phi phi1 phi2 t eta =
         phi1 t * ((&4 * ns_Lh h eta - t) * ns_l49x_fe kap h Hs (\x. &1) t eta +
                   &4 * ns_Lh h eta * t * ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta) +
         &2 * ns_Lh h eta * t * ns_l49x_fe kap h Hs (\x. &1) t eta * phi2 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `t:real`; `eta:real`]
    NS_T46L49X_HEAT_RESID_G) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `t:real`; `eta:real`]
    NS_T46L49X_FE_PHI_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_l49x_fe kap h Hs (\x. &1) t eta`, `f0:real`) THEN
  SPEC_TAC(`ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta`, `f1:real`) THEN
  SPEC_TAC(`ns_l49x_feeta kap h Hs (\x. &1) t eta`, `fe:real`) THEN
  SPEC_TAC(`ns_l49x_fexx kap h Hs (\x. &1) (\x. &0) (\x. &0) t eta`, `f2:real`) THEN
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

let NS_T46L49X_HEAT_RESID_K_PHI = prove
 (`!kap h (Hs:num->real->real) (phi:real->real) phi1 t eta.
     &0 < t
     ==> (&2 + &2 * h) * eta * ns_l49x_fe kap h Hs phi t eta +
         &2 * eta * t * ns_l49x_fex kap h Hs phi phi1 t eta -
         ns_dd eta * ns_l49x_feeta kap h Hs phi t eta =
         &2 * eta * t * ns_l49x_fe kap h Hs (\x. &1) t eta * phi1 t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `t:real`; `eta:real`]
    NS_T46L49X_HEAT_RESID_K) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi1:real->real`; `t:real`; `eta:real`]
    NS_T46L49X_FE_PHI_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_l49x_fe kap h Hs (\x. &1) t eta`, `f0:real`) THEN
  SPEC_TAC(`ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta`, `f1:real`) THEN
  SPEC_TAC(`ns_l49x_feeta kap h Hs (\x. &1) t eta`, `fe:real`) THEN
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;
(* ------------------------------------------------------------------------- *)
(* Prop A.10 on the terminal collar [X1, Xb]: the collected hypotheses.      *)
(* ------------------------------------------------------------------------- *)

let ns_l49x_cset = new_definition
 `ns_l49x_cset h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
               (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X1 Xb <=>
   &0 < h /\ h < &1 / &100 /\ &0 < kap /\ &100 <= X1 /\ X1 < Xb /\
   open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
   smooth_map_on V Pi /\
   (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\
   (!x. &0 <= x ==> abs(Hs 0 x) <= &1 /\ abs(Hs 1 x) <= C1) /\
   (!x. &0 <= x ==> abs(Hs 0 x - &1) <= C1 * x) /\
   (!x. &0 <= x ==> x pow 2 * Hs 2 x + (&1 + &2 * (&1 + h) * x) * Hs 1 x +
                    (&1 + h) * h * Hs 0 x = &0) /\
   (!x. &0 <= x ==> Hs 1 x <= &0) /\ &0 <= C1 /\ C1 <= &2 * h /\
   (!t. &0 < t ==> (phi has_real_derivative phi1 t) (atreal t)) /\
   (!t. &0 < t ==> (phi1 has_real_derivative phi2 t) (atreal t)) /\
   (!t. &0 < t ==> &0 <= phi1 t) /\
   (!t. &1 / &2 <= phi t /\ phi t <= &1) /\ phi Xb = &1 /\ phi1 Xb = &0 /\
   (!X eta. X1 <= X /\ abs eta <= &1
            ==> ns_pv Fp X eta = ns_l49x_fe kap h Hs phi X eta /\
                ns_pX Fp X eta = ns_l49x_fex kap h Hs phi phi1 X eta /\
                ns_peta Fp X eta = ns_l49x_feeta kap h Hs phi X eta /\
                ns_pX (partial_derivative 1 Fp) X eta =
                ns_l49x_fexx kap h Hs phi phi1 phi2 X eta) /\
   (!X eta. X1 <= X /\ abs eta <= &1
            ==> ns_pv U X eta = &0 /\ ns_pX U X eta = &0 /\
                ns_momM U X eta = &0 /\ ns_momJ Fp U X eta = &0 /\
                ns_bp_deta (ns_momM U) X eta = &0 /\ ns_bp_deta (ns_momJ Fp U) X eta = &0) /\
   (!X eta. &0 <= X /\ abs eta <= &1 ==> ns_pX Pi X eta = ns_pv Fp X eta pow 2) /\
   (!eta. abs eta <= &1
          ==> ns_l49x_G h Fp Xb eta = &0 /\ ns_l49x_K h Fp Pi Xb eta = &0 /\
              ns_l49x_N h Fp U Pi Xb eta = &0)`;;

(* Pointwise facts on the collar: Z, the heat factor and the pure profile.  *)
let NS_T46L49X_CSET_PTS = prove
 (`!h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X1 Xb X eta.
     ns_l49x_cset h kap C1 Hs phi phi1 phi2 V Fp U Pi X1 Xb /\ X1 <= X /\ abs eta <= &1
     ==> &0 <= &2 * ns_dd eta / X /\ &2 * ns_dd eta / X <= &2 / X /\
         &1 / &2 <= Hs 0 (&2 * ns_dd eta / X) /\ Hs 0 (&2 * ns_dd eta / X) <= &1 /\
         abs(Hs 1 (&2 * ns_dd eta / X)) <= C1 /\ Hs 1 (&2 * ns_dd eta / X) <= &0 /\
         &0 < ns_l49x_fe kap h Hs (\x. &1) X eta /\
         ns_l49x_fex kap h Hs (\x. &1) (\x. &0) X eta <= &0 /\
         kap * X rpow (&1 - h) <= &2 * X pow 2 * ns_l49x_fe kap h Hs (\x. &1) X eta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49x_cset] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X /\ &100 <= X` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `eta:real` NS_T46L49X_ETA2_LE1) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= &2 * ns_dd eta / X /\ &2 * ns_dd eta / X <= &2 / X` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN
      SUBGOAL_THEN `&0 < inv X` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= (&1 - d) * i ==> &2 * d * i <= &2 * i`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Z = &2 * ns_dd eta / X` THEN
  SUBGOAL_THEN `abs((Hs:num->real->real) 0 Z) <= &1 /\ abs(Hs 1 Z) <= C1 /\
                abs(Hs 0 Z - &1) <= C1 * Z /\ Hs 1 Z <= &0` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `C1 * Z <= &1 / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * h) * (&2 / X)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&2 / X <= &2 / &100` MP_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * h) * (&2 / &100)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 <= (Hs:num->real->real) 0 Z /\ Hs 0 Z <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_l49x_fe; ns_l49x_fex] THEN ASM_REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO] THEN
  SUBGOAL_THEN `&0 < X rpow (--(&1 + h)) /\ &0 < X rpow (--(&2 + h))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `&0 <= a * b * --c ==> a * b * c <= &0`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `abs(Z * (Hs:num->real->real) 1 Z) <= &1 / &2` MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs Z * C1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        ASM_SIMP_TAC[REAL_ARITH `&0 <= Z ==> abs Z = Z`] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= h * (Hs:num->real->real) 0 Z` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `X pow 2 * X rpow (--(&1 + h)) = X rpow (&1 - h)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 - h = &2 + --(&1 + h)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_ADD; RPOW_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * X pow 2 * kap * X rpow (--(&1 + h)) * (Hs:num->real->real) 0 Z =
                (kap * X rpow (&1 - h)) * (&2 * Hs 0 Z)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; RPOW_POS_LE];
    ASM_REAL_ARITH_TAC]);;
(* The angular collar function Ghat = G - 4 L X^2 F1 phi' (F1 the pure heat *)
(* profile) has derivative - X^2 phi' (2 F1 - 4 L F1_X): the heat ODE kills *)
(* the rest and the phi'' terms cancel (integration by parts of (A.54)).    *)
let NS_T46L49X_GHAT_DERIV = prove
 (`!h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X1 Xb X eta.
     ns_l49x_cset h kap C1 Hs phi phi1 phi2 V Fp U Pi X1 Xb /\ X1 <= X /\ abs eta <= &1
     ==> ((\t. ns_l49x_G h Fp t eta -
               &4 * ns_Lh h eta * t pow 2 * ns_l49x_fe kap h Hs (\x. &1) t eta * phi1 t)
          has_real_derivative
          --(X pow 2 * phi1 X *
             (&2 * ns_l49x_fe kap h Hs (\x. &1) X eta -
              &4 * ns_Lh h eta * ns_l49x_fex kap h Hs (\x. &1) (\x. &0) X eta)))
         (atreal X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `X1:real`; `Xb:real`; `X:real`;
                `eta:real`] NS_T46L49X_CSET_PTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_l49x_cset]) THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [UNDISCH_TAC `&100 <= X1` THEN UNDISCH_TAC `X1 <= X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  (* G' *)
  MP_TAC(SPECL [`V:real^2->bool`; `X + &1`] NS_T46L49X_STAR_BOX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `ns_bp_box (--e) (X + &1) (&1 + e)`;
                 `X:real`; `eta:real`] NS_T46L49X_G_DERIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_T46L49X_BP_BOX_OPEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN
      UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < e` THEN UNDISCH_TAC `abs eta <= &1` THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if can (term_match [] `!X eta. X1 <= X /\ abs eta <= &1
       ==> ns_pv (Fp:real^2->real^1) X eta = ns_l49x_fe kap h Hs phi X eta /\ P X eta`)
       (concl th) then REWRITE_TAC[MATCH_MP th (CONJ (ASSUME `X1 <= X`)
                                                     (ASSUME `abs eta <= &1`))]
       else failwith "no") THEN
  MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `X:real`; `eta:real`]
    NS_T46L49X_HEAT_RESID_G_PHI) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match [] `!x. &0 <= x ==> x pow 2 * (Hs:num->real->real) 2 x + Q x = &0`)
        (concl th))) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN
  (* the subtracted boundary term *)
  SUBGOAL_THEN `((\t. ns_l49x_fe kap h Hs (\x. &1) t eta) has_real_derivative
                 ns_l49x_fex kap h Hs (\x. &1) (\x. &0) X eta) (atreal X)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_FE_DX THEN ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `((phi1:real->real) has_real_derivative phi2 X) (atreal X)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun dp -> FIRST_X_ASSUM(fun df ->
    FIRST_X_ASSUM(fun dg ->
      let idt = SPEC `atreal X` HAS_REAL_DERIVATIVE_ID in
      let d2 = BETA_RULE(NS_T46L49X_DMUL(idt, idt)) in
      let cst c = SPECL [c; `atreal X`] HAS_REAL_DERIVATIVE_CONST in
      let b = NS_T46L49X_DMUL(cst `&4 * ns_Lh h eta`,
                NS_T46L49X_DMUL(d2, NS_T46L49X_DMUL(df, dp))) in
      MP_TAC(BETA_RULE(NS_T46L49X_DSUB(dg, b)))))) THEN
  MATCH_MP_TAC(MESON[] `(f = g /\ a = b) ==> (f has_real_derivative a) net
                                            ==> (g has_real_derivative b) net`) THEN
  CONJ_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;
(* G is positive on the collar: G >= kap X^(1-h) (1 - phi(X)).             *)
let NS_T46L49X_GHAT_LOWER = prove
 (`!h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X1 Xb X eta.
     ns_l49x_cset h kap C1 Hs phi phi1 phi2 V Fp U Pi X1 Xb /\
     X1 <= X /\ X <= Xb /\ abs eta <= &1
     ==> kap * X rpow (&1 - h) * (&1 - phi X) <= ns_l49x_G h Fp X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_l49x_cset]) THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [UNDISCH_TAC `&100 <= X1` THEN UNDISCH_TAC `X1 <= X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Gh = \t. ns_l49x_G h (Fp:real^2->real^1) t eta -
                       &4 * ns_Lh h eta * t pow 2 * ns_l49x_fe kap h Hs (\x. &1) t eta * phi1 t` THEN
  ABBREV_TAC `g = \t. t pow 2 * phi1 t *
                      (&2 * ns_l49x_fe kap h Hs (\x. &1) t eta -
                       &4 * ns_Lh h eta * ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta)` THEN
  SUBGOAL_THEN `((\t. --((g:real->real) t)) has_real_integral (Gh Xb - Gh X))
                (real_interval[X,Xb])` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MAP_EVERY EXPAND_TAC ["Gh"; "g"] THEN
    MATCH_MP_TAC NS_T46L49X_GHAT_DERIV THEN
    MAP_EVERY EXISTS_TAC [`C1:real`; `phi:real->real`; `phi2:real->real`; `V:real^2->bool`;
                          `U:real^2->real^1`; `Pi:real^2->real^1`; `X1:real`; `Xb:real`] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `X1 <= X` THEN UNDISCH_TAC `X <= t` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Gh:real->real) Xb = &0` ASSUME_TAC THENL
   [EXPAND_TAC "Gh" THEN ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `((phi1:real->real) has_real_integral (phi Xb - phi X)) (real_interval[X,Xb])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
      `!t. &0 < t ==> ((phi:real->real) has_real_derivative phi1 t) (atreal t)`) (concl th))) THEN
    UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `X <= t` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((g:real->real) has_real_integral ((Gh:real->real) X - Gh Xb))
                (real_interval[X,Xb])` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP HAS_REAL_INTEGRAL_NEG o check (fun th ->
      can (term_match [] `((\t. --((g:real->real) t)) has_real_integral (a:real)) s`)
        (concl th))) THEN
    REWRITE_TAC[REAL_NEG_NEG; REAL_NEG_SUB; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. (kap * X rpow (&1 - h)) * (phi1:real->real) t`; `g:real->real`;
                 `real_interval[X,Xb]`; `(kap * X rpow (&1 - h)) * (phi Xb - phi X)`;
                 `(Gh:real->real) X - Gh Xb`] HAS_REAL_INTEGRAL_LE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HAS_REAL_INTEGRAL_LMUL] THEN X_GEN_TAC `t:real` THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                  `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                  `U:real^2->real^1`; `Pi:real^2->real^1`; `X1:real`; `Xb:real`; `t:real`;
                  `eta:real`] NS_T46L49X_CSET_PTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `X1 <= X` THEN UNDISCH_TAC `X <= t` THEN
      REAL_ARITH_TAC;
      STRIP_TAC] THEN
    SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
     [UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `X <= t` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (phi1:real->real) t` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `X rpow (&1 - h) <= t rpow (&1 - h)` ASSUME_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN
      UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `X <= t` THEN UNDISCH_TAC `h < &1 / &100` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46L49X_LH_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `&0 <= kap` ASSUME_TAC THENL
     [UNDISCH_TAC `&0 < kap` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `kap * X rpow (&1 - h) <=
                  t pow 2 * (&2 * ns_l49x_fe kap h Hs (\x. &1) t eta -
                             &4 * ns_Lh h eta * ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 <= ns_Lh h eta * --(ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN
        UNDISCH_TAC `&0 < ns_Lh h eta` THEN
        UNDISCH_TAC `ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta <= &0` THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= t pow 2 * ns_Lh h eta *
                          --(ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
      SUBGOAL_THEN `kap * X rpow (&1 - h) <= kap * t rpow (&1 - h)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `kap * t rpow (&1 - h) <= &2 * t pow 2 * ns_l49x_fe kap h Hs (\x. &1) t eta` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(kap * X rpow (&1 - h)) * (phi1:real->real) t <=
                  (t pow 2 * (&2 * ns_l49x_fe kap h Hs (\x. &1) t eta -
                   &4 * ns_Lh h eta * ns_l49x_fex kap h Hs (\x. &1) (\x. &0) t eta)) * phi1 t`
    MP_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN
  EXPAND_TAC "Gh" THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= &4 * ns_Lh h eta * X pow 2 * ns_l49x_fe kap h Hs (\x. &1) X eta *
                      (phi1:real->real) X` MP_TAC THENL
   [MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46L49X_LH_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                  `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                  `U:real^2->real^1`; `Pi:real^2->real^1`; `X1:real`; `Xb:real`; `X:real`;
                  `eta:real`] NS_T46L49X_CSET_PTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;
(* phi is nondecreasing on t > 0.                                            *)
let NS_T46L49X_PHI_MONO = prove
 (`!(phi:real->real) phi1 a b.
     &0 < a /\ a <= b /\
     (!t. &0 < t ==> (phi has_real_derivative phi1 t) (atreal t)) /\
     (!t. &0 < t ==> &0 <= phi1 t)
     ==> phi a <= phi b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((phi1:real->real) has_real_integral (phi b - phi a)) (real_interval[a,b])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t:real. &0`; `phi1:real->real`; `real_interval[a,b]`; `&0 * (b - a)`;
                 `(phi:real->real) b - phi a`] HAS_REAL_INTEGRAL_LE) THEN
  ASM_SIMP_TAC[HAS_REAL_INTEGRAL_CONST; IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* The axial auxiliary K on the collar: K' = 4 eta t F1^2 phi phi'.          *)
let NS_T46L49X_KC_DERIV = prove
 (`!h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X1 Xb X eta.
     ns_l49x_cset h kap C1 Hs phi phi1 phi2 V Fp U Pi X1 Xb /\ X1 <= X /\ abs eta <= &1
     ==> ((\t. ns_l49x_K h Fp Pi t eta) has_real_derivative
          &4 * eta * X * ns_l49x_fe kap h Hs (\x. &1) X eta pow 2 * phi X * phi1 X)
         (atreal X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_l49x_cset]) THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [UNDISCH_TAC `&100 <= X1` THEN UNDISCH_TAC `X1 <= X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `vector[X;eta] IN (V:real^2->bool)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      can (term_match [] `ns_bp_chalf (&0) SUBSET (V:real^2->bool)`) (concl th))) THEN
    REWRITE_TAC[ns_bp_chalf; IN_ELIM_THM; VECTOR_2] THEN
    UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `abs eta <= &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `Pi:real^2->real^1`; `V:real^2->bool`;
                 `X:real`; `eta:real`] NS_T46L49X_K_DERIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
        `!X eta. &0 <= X /\ abs eta <= &1 ==> ns_pX (Pi:real^2->real^1) X eta = Q X eta`)
        (concl th))) THEN
      UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `abs eta <= &1` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46L49X_PI_MIXED_CLOSED THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `abs eta <= &1` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if can (term_match [] `!X eta. X1 <= X /\ abs eta <= &1
       ==> ns_pv (Fp:real^2->real^1) X eta = ns_l49x_fe kap h Hs phi X eta /\ P X eta`)
       (concl th) then REWRITE_TAC[MATCH_MP th (CONJ (ASSUME `X1 <= X`)
                                                     (ASSUME `abs eta <= &1`))]
       else failwith "no") THEN
  MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `X:real`; `eta:real`] NS_T46L49X_HEAT_RESID_K_PHI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `X:real`; `eta:real`]
    NS_T46L49X_FE_PHI_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) net
                                 ==> (f has_real_derivative b) net`) THEN
  REAL_ARITH_TAC);;
let NS_T46L49X_RPOW_NEG_ANTI = prove
 (`!a b p. &0 < a /\ a <= b /\ &0 <= p ==> b rpow (--p) <= a rpow (--p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC);;

let NS_T46L49X_FE1_SQ = prove
 (`!kap h (Hs:num->real->real) t eta.
     &0 < t /\ abs((Hs:num->real->real) 0 (&2 * ns_dd eta / t)) <= &1
     ==> t * ns_l49x_fe kap h Hs (\x. &1) t eta pow 2 <=
         kap pow 2 * t rpow (--(&1 + &2 * h))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49x_fe; REAL_MUL_RID] THEN
  SUBGOAL_THEN `t * (kap * t rpow (--(&1 + h)) * (Hs:num->real->real) 0 (&2 * ns_dd eta / t))
                    pow 2 =
                (kap pow 2 * t rpow (--(&1 + &2 * h))) * Hs 0 (&2 * ns_dd eta / t) pow 2`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `t rpow (--(&1 + &2 * h)) =
                  t rpow (&1) * t rpow (--(&1 + h)) * t rpow (--(&1 + h))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_POW_2; RPOW_POS_LE; REAL_LT_IMP_LE];
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `2` REAL_POW_ONE)] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

let NS_T46L49X_KC_BOUND = prove
 (`!h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X1 Xb X eta.
     ns_l49x_cset h kap C1 Hs phi phi1 phi2 V Fp U Pi X1 Xb /\
     X1 <= X /\ X <= Xb /\ abs eta <= &1
     ==> abs(ns_l49x_K h Fp Pi X eta) <=
         &4 * kap pow 2 * X rpow (--(&1 + &2 * h)) * (&1 - phi X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_l49x_cset]) THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [UNDISCH_TAC `&100 <= X1` THEN UNDISCH_TAC `X1 <= X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `k1 = \t. &4 * eta * t * ns_l49x_fe kap h Hs (\x. &1) t eta pow 2 *
                       (phi:real->real) t * phi1 t` THEN
  SUBGOAL_THEN `((k1:real->real) has_real_integral
                 (ns_l49x_K h Fp Pi Xb eta - ns_l49x_K h Fp Pi X eta)) (real_interval[X,Xb])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL [`\t. ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1) t eta`]
      REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS)) THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    EXPAND_TAC "k1" THEN MATCH_MP_TAC NS_T46L49X_KC_DERIV THEN
    MAP_EVERY EXISTS_TAC [`C1:real`; `phi2:real->real`; `V:real^2->bool`;
                          `U:real^2->real^1`; `X1:real`; `Xb:real`] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `X1 <= X` THEN UNDISCH_TAC `X <= t` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1) Xb eta = &0` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `((phi1:real->real) has_real_integral (phi Xb - phi X)) (real_interval[X,Xb])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
      `!t. &0 < t ==> ((phi:real->real) has_real_derivative phi1 t) (atreal t)`) (concl th))) THEN
    UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `X <= t` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `c = &4 * kap pow 2 * X rpow (--(&1 + &2 * h))` THEN
  SUBGOAL_THEN `!t. t IN real_interval[X,Xb] ==> abs((k1:real->real) t) <= c * phi1 t`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    EXPAND_TAC "k1" THEN EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
     [UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `X <= t` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                  `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                  `U:real^2->real^1`; `Pi:real^2->real^1`; `X1:real`; `Xb:real`; `t:real`;
                  `eta:real`] NS_T46L49X_CSET_PTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `X1 <= X` THEN UNDISCH_TAC `X <= t` THEN
      REAL_ARITH_TAC;
      STRIP_TAC] THEN
    MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `t:real`; `eta:real`]
      NS_T46L49X_FE1_SQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&1 / &2 <= (Hs:num->real->real) 0 (&2 * ns_dd eta / t)` THEN
      UNDISCH_TAC `(Hs:num->real->real) 0 (&2 * ns_dd eta / t) <= &1` THEN REAL_ARITH_TAC;
      DISCH_TAC] THEN
    SUBGOAL_THEN `t rpow (--(&1 + &2 * h)) <= X rpow (--(&1 + &2 * h))` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_RPOW_NEG_ANTI THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (phi1:real->real) t /\ &1 / &2 <= phi t /\ phi t <= &1`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `t * ns_l49x_fe kap h Hs (\x. &1) t eta pow 2 <=
                  kap pow 2 * X rpow (--(&1 + &2 * h))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `kap pow 2 * t rpow (--(&1 + &2 * h))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= t * ns_l49x_fe kap h Hs (\x. &1) t eta pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN `&4 * eta * t * ns_l49x_fe kap h Hs (\x. &1) t eta pow 2 *
                  (phi:real->real) t * phi1 t =
                  (eta * phi t) * (&4 * (t * ns_l49x_fe kap h Hs (\x. &1) t eta pow 2) * phi1 t)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(&4 * (t * ns_l49x_fe kap h Hs (\x. &1) t eta pow 2) * (phi1:real->real) t)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_ABS_SCALE_LE THEN REWRITE_TAC[REAL_ABS_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&1 / &2 <= (phi:real->real) t` THEN UNDISCH_TAC `(phi:real->real) t <= &1` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= &4 * (t * ns_l49x_fe kap h Hs (\x. &1) t eta pow 2) * (phi1:real->real) t`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "c" THEN
    UNDISCH_TAC `t * ns_l49x_fe kap h Hs (\x. &1) t eta pow 2 <=
                 kap pow 2 * X rpow (--(&1 + &2 * h))` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k1:real->real`; `\t. c * (phi1:real->real) t`; `real_interval[X,Xb]`;
                 `ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1) Xb eta -
                  ns_l49x_K h Fp Pi X eta`; `c * ((phi:real->real) Xb - phi X)`]
    HAS_REAL_INTEGRAL_LE) THEN
  ASM_SIMP_TAC[HAS_REAL_INTEGRAL_LMUL] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `t IN real_interval[X,Xb]`) o check (fun th ->
      can (term_match [] `!t. t IN real_interval[X,Xb] ==> abs((k1:real->real) t) <= Q t`)
        (concl th))) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. --((k1:real->real) t)`; `\t. c * (phi1:real->real) t`;
                 `real_interval[X,Xb]`;
                 `--(ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1) Xb eta -
                     ns_l49x_K h Fp Pi X eta)`; `c * ((phi:real->real) Xb - phi X)`]
    HAS_REAL_INTEGRAL_LE) THEN
  ASM_SIMP_TAC[HAS_REAL_INTEGRAL_LMUL; HAS_REAL_INTEGRAL_NEG] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `t IN real_interval[X,Xb]`) o check (fun th ->
      can (term_match [] `!t. t IN real_interval[X,Xb] ==> abs((k1:real->real) t) <= Q t`)
        (concl th))) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "c" THEN REAL_ARITH_TAC);;
let NS_T46L49X_NC_DERIV = prove
 (`!h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X1 Xb X eta.
     ns_l49x_cset h kap C1 Hs phi phi1 phi2 V Fp U Pi X1 Xb /\ X1 <= X /\ abs eta <= &1
     ==> ((\t. ns_l49x_N h Fp U Pi t eta) has_real_derivative ns_l49x_K h Fp Pi X eta)
         (atreal X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_l49x_cset]) THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [UNDISCH_TAC `&100 <= X1` THEN UNDISCH_TAC `X1 <= X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`V:real^2->bool`; `X + &1`] NS_T46L49X_STAR_BOX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NS_T46L49X_N_DERIV THEN
  EXISTS_TAC `ns_bp_box (--e) (X + &1) (&1 + e)` THEN
  ASM_REWRITE_TAC[NS_T46L49X_BP_BOX_OPEN] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN
    UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < e` THEN UNDISCH_TAC `abs eta <= &1` THEN
    REAL_ARITH_TAC;
    FIRST_X_ASSUM(fun th -> if can (term_match [] `!X eta. X1 <= X /\ abs eta <= &1
         ==> ns_pv (U:real^2->real^1) X eta = &0 /\ P X eta`) (concl th)
         then MP_TAC(MATCH_MP th (CONJ (ASSUME `X1 <= X`) (ASSUME `abs eta <= &1`)))
         else failwith "no") THEN SIMP_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
      `!X eta. &0 <= X /\ abs eta <= &1 ==> ns_pX (Pi:real^2->real^1) X eta = Q X eta`)
      (concl th))) THEN
    UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `abs eta <= &1` THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_T46L49X_PI_MIXED_CLOSED THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `abs eta <= &1` THEN REAL_ARITH_TAC]);;

let NS_T46L49X_NC_BOUND = prove
 (`!h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X1 Xb X eta.
     ns_l49x_cset h kap C1 Hs phi phi1 phi2 V Fp U Pi X1 Xb /\
     X1 <= X /\ X <= Xb /\ abs eta <= &1
     ==> abs(ns_l49x_N h Fp U Pi X eta) <=
         (&4 * kap pow 2 * X rpow (--(&1 + &2 * h)) * (&1 - phi X)) * (Xb - X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_l49x_cset]) THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [UNDISCH_TAC `&100 <= X1` THEN UNDISCH_TAC `X1 <= X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((\t. ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1) t eta)
                 has_real_integral
                 (ns_l49x_N h Fp U Pi Xb eta - ns_l49x_N h Fp U Pi X eta))
                (real_interval[X,Xb])` ASSUME_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL [`\t. ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1)
                                       (Pi:real^2->real^1) t eta`]
      REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS)) THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NS_T46L49X_NC_DERIV THEN
    MAP_EVERY EXISTS_TAC [`kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                          `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`;
                          `X1:real`; `Xb:real`] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `X1 <= X` THEN UNDISCH_TAC `X <= t` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xb eta = &0`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1) t eta`; `X:real`;
                 `Xb:real`;
                 `ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xb eta -
                  ns_l49x_N h Fp U Pi X eta`;
                 `&4 * kap pow 2 * X rpow (--(&1 + &2 * h)) * (&1 - (phi:real->real) X)`]
    HAS_REAL_INTEGRAL_BOUND) THEN
  ASM_REWRITE_TAC[REAL_SUB_LZERO; REAL_ABS_NEG] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `&0 <= &1 - (phi:real->real) X` ASSUME_TAC THENL
   [MP_TAC(ASSUME `!t. &1 / &2 <= (phi:real->real) t /\ phi t <= &1`) THEN
    DISCH_THEN(MP_TAC o SPEC `X:real`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POS; REAL_LE_POW_2; RPOW_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `X1:real`; `Xb:real`; `t:real`;
                `eta:real`] NS_T46L49X_KC_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `X1 <= X` THEN UNDISCH_TAC `X <= t` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN `(phi:real->real) X <= phi t` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_PHI_MONO THEN EXISTS_TAC `phi1:real->real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `t rpow (--(&1 + &2 * h)) <= X rpow (--(&1 + &2 * h))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_RPOW_NEG_ANTI THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &1 - (phi:real->real) t` ASSUME_TAC THENL
   [MP_TAC(ASSUME `!t. &1 / &2 <= (phi:real->real) t /\ phi t <= &1`) THEN
    DISCH_THEN(MP_TAC o SPEC `t:real`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= t rpow (--(&1 + &2 * h))` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `X <= t` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(phi:real->real) X <= phi t` THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Prop A.10, the cone on the collar: arithmetic of a and of the ratio.     *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_RATIO_ARITH = prove
 (`!kap h X X1 Xb.
     &0 < kap /\ &0 < h /\ &0 < X1 /\ X1 <= X /\ X <= Xb /\ Xb <= &32 * X1 /\
     &128 * sqrt(&2) * kap * X1 rpow (--(&1 / &2 + h)) <= &1
     ==> &4 * kap * (Xb - X) * sqrt(&2 * X) * X rpow (--(&1 + &2 * h)) <= X rpow (&1 - h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `X rpow (--(&1 / &2 + h)) <= X1 rpow (--(&1 / &2 + h))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_RPOW_NEG_ANTI THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2) /\ &0 < sqrt X` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&128 * sqrt(&2) * kap * X rpow (--(&1 / &2 + h)) <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&128 * sqrt(&2) * kap * X1 rpow (--(&1 / &2 + h))` THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
      [ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POS]; ALL_TAC]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `X rpow (--(&1 / &2 + h)) * sqrt X * X rpow h = &1 /\
                X rpow (&1 - h) = X * X rpow (--(&1 / &2 + h)) * sqrt X /\
                X rpow (--(&1 + &2 * h)) = X rpow (--(&1 / &2 + h)) pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE; REAL_POW_2; GSYM RPOW_ADD] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `--(&1 / &2 + h) + &1 / &2 + h = &0` SUBST1_TAC THENL
       [REAL_ARITH_TAC; REWRITE_TAC[RPOW_0]];
      SUBGOAL_THEN `X = X rpow (&1)` (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th])
      THENL [REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `r = X rpow (--(&1 / &2 + h))` THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * X) = sqrt(&2) * sqrt X` SUBST1_TAC THENL
   [REWRITE_TAC[SQRT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `Xb - X <= &32 * X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 * kap * (Xb - X) * (sqrt(&2) * sqrt X) * r pow 2 <=
                &4 * kap * (&32 * X) * (sqrt(&2) * sqrt X) * r pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&4 * kap * (&32 * X) * (sqrt(&2) * sqrt X) * r pow 2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&4 * kap * (&32 * X) * (sqrt(&2) * sqrt X) * r pow 2 =
                (X * r * sqrt X) * (&128 * sqrt(&2) * kap * r)` SUBST1_TAC THENL
   [CONV_TAC REAL_RING; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]);;

let NS_T46L49X_A_RANGE = prove
 (`!h rho C1 Z X a0 a1 p q.
     &0 < h /\ h < &1 / &100 /\ &0 < rho /\ rho <= h / &100 /\ &100 <= X /\
     &0 <= Z /\ Z <= &2 / X /\ &1 / &2 <= a0 /\ a0 <= &1 /\ abs a1 <= C1 /\ a1 <= &0 /\
     C1 <= &2 * h /\ &1 - rho <= p /\ p <= &1 /\ &0 <= q /\ q <= &32 * rho
     ==> &2 + h < &2 * (&1 + h) + &2 * Z * a1 / a0 - &2 * q / p /\
         &2 * (&1 + h) + &2 * Z * a1 / a0 - &2 * q / p <= &2 + &2 * h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < a0 /\ &0 < p` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Z * --a1 / a0 /\ Z * --a1 / a0 <= &16 * h / &100` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `Z <= &2 / &100` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 / X` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `--a1 / a0 <= &2 * C1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      SUBGOAL_THEN `&0 <= C1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= C1 * (&2 * a0 - &1)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= --a1 / a0` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 / &100) * (&2 * C1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= q / p /\ q / p <= &33 * rho` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `&0 <= rho * (&1 - &33 * rho)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&33 * rho) * (&1 - rho) <= (&33 * rho) * p` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * Z * a1 / a0 = --(&2 * (Z * --a1 / a0))` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * q / p = &2 * (q / p)` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;
let NS_T46L49X_PROFA_FORM = prove
 (`!h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X1 Xb X eta.
     ns_l49x_cset h kap C1 Hs phi phi1 phi2 V Fp U Pi X1 Xb /\ X1 <= X /\ abs eta <= &1
     ==> ns_profa Fp X eta =
         &2 * (&1 + h) +
         &2 * (&2 * ns_dd eta / X) * Hs 1 (&2 * ns_dd eta / X) / Hs 0 (&2 * ns_dd eta / X) -
         &2 * (X * phi1 X) / phi X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `X1:real`; `Xb:real`; `X:real`;
                `eta:real`] NS_T46L49X_CSET_PTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_l49x_cset]) THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [UNDISCH_TAC `&100 <= X1` THEN UNDISCH_TAC `X1 <= X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_profa] THEN
  FIRST_X_ASSUM(fun th -> if can (term_match [] `!X eta. X1 <= X /\ abs eta <= &1
       ==> ns_pv (Fp:real^2->real^1) X eta = ns_l49x_fe kap h Hs phi X eta /\ P X eta`)
       (concl th) then REWRITE_TAC[MATCH_MP th (CONJ (ASSUME `X1 <= X`)
                                                     (ASSUME `abs eta <= &1`))]
       else failwith "no") THEN
  MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `X:real`; `eta:real`]
    NS_T46L49X_FE_PHI_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1 / &2 <= (phi:real->real) X` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `&0 < ns_l49x_fe kap h Hs (\x. &1) X eta` THEN
  UNDISCH_TAC `&1 / &2 <= (Hs:num->real->real) 0 (&2 * ns_dd eta / X)` THEN
  REWRITE_TAC[ns_l49x_fe; ns_l49x_fex; REAL_MUL_RID; REAL_MUL_RZERO; REAL_ADD_RID] THEN
  MP_TAC(SPECL [`X:real`; `--(&1 + h)`] NS_T46L49X_RPOW_STEP) THEN
  ASM_REWRITE_TAC[REAL_ARITH `--(&1 + h) - &1 = --(&2 + h)`] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&0 < X rpow (--(&2 + h))` MP_TAC THENL [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  UNDISCH_TAC `&0 < kap` THEN UNDISCH_TAC `&0 < X` THEN
  UNDISCH_TAC `&1 / &2 <= (phi:real->real) X` THEN
  SPEC_TAC(`(phi:real->real) X`, `p:real`) THEN
  SPEC_TAC(`(phi1:real->real) X`, `p1:real`) THEN
  SPEC_TAC(`(Hs:num->real->real) 0 (&2 * ns_dd eta / X)`, `a0:real`) THEN
  SPEC_TAC(`(Hs:num->real->real) 1 (&2 * ns_dd eta / X)`, `a1:real`) THEN
  SPEC_TAC(`X rpow (--(&2 + h))`, `q:real`) THEN
  SPEC_TAC(`&2 * ns_dd eta / X`, `Z:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(p = &0) /\ ~(a0 = &0) /\ ~(q = &0) /\ ~(kap = &0) /\ ~(X = &0)`
  MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;
let NS_T46L49X_CONE_COLLAR = prove
 (`!h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X1 Xb rho X eta.
     ns_l49x_cset h kap C1 Hs phi phi1 phi2 V Fp U Pi X1 Xb /\
     &0 < rho /\ rho <= h / &100 /\ (!t. &1 - rho <= phi t) /\
     (!t. &0 < t ==> t * phi1 t <= &32 * rho) /\ (!t. &0 < t /\ t < Xb ==> phi t < &1) /\
     Xb <= &32 * X1 /\ &128 * sqrt(&2) * kap * X1 rpow (--(&1 / &2 + h)) <= &1 /\
     X1 <= X /\ X < Xb /\ abs eta <= &1
     ==> ns_bp_admm h Fp U Pi X eta /\ ns_profbs Fp U X eta = &0 /\
         &2 + h < ns_profa Fp X eta /\ ns_profa Fp X eta <= &2 + &2 * h /\
         &0 < ns_bp_T0thm h Fp U X eta /\
         &1 <= &2 - (ns_profa Fp X eta - &2) *
                    (ns_bp_T0zm h Fp U Pi X eta / ns_bp_T0thm h Fp U X eta) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `X1:real`; `Xb:real`; `X:real`;
                `eta:real`] NS_T46L49X_CSET_PTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `X1:real`; `Xb:real`; `X:real`;
                `eta:real`] NS_T46L49X_PROFA_FORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `X1:real`; `Xb:real`; `X:real`;
                `eta:real`] NS_T46L49X_GHAT_LOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `X < Xb` THEN REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `X1:real`; `Xb:real`; `X:real`;
                `eta:real`] NS_T46L49X_NC_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `X < Xb` THEN REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_l49x_cset]) THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [UNDISCH_TAC `&100 <= X1` THEN UNDISCH_TAC `X1 <= X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  (* the explicit profile at X *)
  SUBGOAL_THEN `ns_pv (Fp:real^2->real^1) X eta =
                ns_l49x_fe kap h Hs (\x. &1) X eta * phi X` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if can (term_match [] `!X eta. X1 <= X /\ abs eta <= &1
         ==> ns_pv (Fp:real^2->real^1) X eta = ns_l49x_fe kap h Hs phi X eta /\ P X eta`)
         (concl th) then REWRITE_TAC[MATCH_MP th (CONJ (ASSUME `X1 <= X`)
                                                       (ASSUME `abs eta <= &1`))]
         else failwith "no") THEN
    MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `phi:real->real`;
                  `phi1:real->real`; `phi2:real->real`; `X:real`; `eta:real`]
      NS_T46L49X_FE_PHI_SPLIT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 <= (phi:real->real) X /\ phi X <= &1 /\ &1 - rho <= phi X /\
                phi X < &1 /\ &0 <= phi1 X /\ X * phi1 X <= &32 * rho` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv (Fp:real^2->real^1) X eta` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&1 / &2 <= (phi:real->real) X` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ns_pv (Fp:real^2->real^1) X eta =
               ns_l49x_fe kap h Hs (\x. &1) X eta * phi X` THEN DISCH_THEN(K ALL_TAC) THEN
  (* T0 in terms of G and N *)
  MP_TAC(SPECL [`h:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                `X:real`; `eta:real`] NS_T46L49X_T0_EXT_FORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> if can (term_match [] `!X eta. X1 <= X /\ abs eta <= &1
         ==> ns_pv (U:real^2->real^1) X eta = &0 /\ P X eta`) (concl th)
         then MP_TAC(MATCH_MP th (CONJ (ASSUME `X1 <= X`) (ASSUME `abs eta <= &1`)))
         else failwith "no") THEN SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "T1") (CONJUNCTS_THEN2 (LABEL_TAC "T2")
      ASSUME_TAC))] THEN
  (* the a-range *)
  MP_TAC(SPECL [`h:real`; `rho:real`; `C1:real`; `&2 * ns_dd eta / X`; `X:real`;
                `(Hs:num->real->real) 0 (&2 * ns_dd eta / X)`;
                `(Hs:num->real->real) 1 (&2 * ns_dd eta / X)`;
                `(phi:real->real) X`; `X * (phi1:real->real) X`] NS_T46L49X_A_RANGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if can (term_match [] `ns_profa (Fp:real^2->real^1) X eta = a`)
                               (concl th) then SUBST1_TAC(SYM th) else failwith "no") THEN
  STRIP_TAC THEN
  (* the ratio *)
  SUBGOAL_THEN `abs(ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
                   X eta) * sqrt(&2 * X) <= ns_l49x_G h Fp X eta` ASSUME_TAC THENL
   [MP_TAC(SPECL [`kap:real`; `h:real`; `X:real`; `X1:real`; `Xb:real`]
      NS_T46L49X_RATIO_ARITH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&100 <= X1` THEN UNDISCH_TAC `X < Xb` THEN
      REAL_ARITH_TAC;
      DISCH_TAC] THEN
    SUBGOAL_THEN `&0 <= sqrt(&2 * X)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN UNDISCH_TAC `&0 < X` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `((&4 * kap pow 2 * X rpow (--(&1 + &2 * h)) * (&1 - phi X)) * (Xb - X)) *
                sqrt(&2 * X)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `kap * X rpow (&1 - h) * (&1 - (phi:real->real) X)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `((&4 * kap pow 2 * X rpow (--(&1 + &2 * h)) * (&1 - phi X)) * (Xb - X)) *
                  sqrt(&2 * X) =
                  (kap * (&1 - (phi:real->real) X)) *
                  (&4 * kap * (Xb - X) * sqrt(&2 * X) * X rpow (--(&1 + &2 * h)))`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `kap * X rpow (&1 - h) * (&1 - (phi:real->real) X) =
                  (kap * (&1 - phi X)) * X rpow (&1 - h)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    UNDISCH_TAC `&0 < kap` THEN UNDISCH_TAC `(phi:real->real) X <= &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_l49x_G h (Fp:real^2->real^1) X eta` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `kap * X rpow (&1 - h) * (&1 - (phi:real->real) X)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[RPOW_POS_LT] THEN
    UNDISCH_TAC `(phi:real->real) X < &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46L49X_LH_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `s = sqrt(&2 * X)` THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC SQRT_POS_LT THEN UNDISCH_TAC `&0 < X` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s * s = &2 * X` (LABEL_TAC "ss") THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[GSYM REAL_POW_2] THEN MATCH_MP_TAC SQRT_POW_2 THEN
    UNDISCH_TAC `&0 < X` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_T0thm h (Fp:real^2->real^1) (U:real^2->real^1) X eta =
                ns_l49x_G h Fp X eta / ((&2 * X) * ns_Lh h eta) /\
                ns_bp_T0zm h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta =
                ns_l49x_N h Fp U Pi X eta / (ns_Lh h eta * s)`
  (CONJUNCTS_THEN2 (LABEL_TAC "F1") (LABEL_TAC "F2")) THENL
   [REMOVE_THEN "T1" SUBST1_TAC THEN REMOVE_THEN "T2" SUBST1_TAC THEN
    REWRITE_TAC[ns_profH; ns_profE] THEN
    SUBGOAL_THEN `sqrt(&2 * X) = s` SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < ns_pv (Fp:real^2->real^1) X eta` THEN
    UNDISCH_TAC `&0 < ns_Lh h eta` THEN UNDISCH_TAC `&0 < s` THEN
    UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REMOVE_THEN "T1" (K ALL_TAC) THEN REMOVE_THEN "T2" (K ALL_TAC) THEN
  SUBGOAL_THEN `&0 < (&2 * X) * ns_Lh h eta /\ &0 < ns_Lh h eta * s` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < X` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bp_T0thm h (Fp:real^2->real^1) (U:real^2->real^1) X eta` ASSUME_TAC THENL
   [USE_THEN "F1" SUBST1_TAC THEN ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_bp_T0zm h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta)
                <= ns_bp_T0thm h Fp U X eta` ASSUME_TAC THENL
   [USE_THEN "F1" SUBST1_TAC THEN USE_THEN "F2" SUBST1_TAC THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`] THEN
    SUBGOAL_THEN `abs(ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
                      X eta) / (ns_Lh h eta * s) =
                  (abs(ns_l49x_N h Fp U Pi X eta) * s) / ((&2 * X) * ns_Lh h eta)`
    SUBST1_TAC THENL
     [USE_THEN "ss" (SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `&0 < ns_Lh h eta` THEN UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ];
    ALL_TAC] THEN
  REMOVE_THEN "F1" (K ALL_TAC) THEN REMOVE_THEN "F2" (K ALL_TAC) THEN
  (* conclusions *)
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(ns_bp_T0zm h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta /
                 ns_bp_T0thm h Fp U X eta) pow 2 <= &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(ns_bp_T0zm h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
                       X eta / ns_bp_T0thm h Fp U X eta) <= &1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ;
                   REAL_MUL_LID];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `2` REAL_POW_ONE)] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `&0 <= (ns_bp_T0zm h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
                   X eta / ns_bp_T0thm h Fp U X eta) pow 2` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN `(ns_profa (Fp:real^2->real^1) X eta - &2) *
                  (ns_bp_T0zm h Fp U Pi X eta / ns_bp_T0thm h Fp U X eta) pow 2 <= &1 * &1`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]] THEN
  (* the admissible cone *)
  REWRITE_TAC[ns_bp_admm; NS_CONE_ADMISSIBLE_GAP] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; real_div; REAL_MUL_LZERO; REAL_ADD_RID; REAL_NEG_0;
              REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  REWRITE_TAC[GSYM real_div] THEN
  SUBGOAL_THEN `ns_bp_ps1m h (Fp:real^2->real^1) (U:real^2->real^1) X eta - ns_profa Fp X eta =
                ns_bp_T0thm h Fp U X eta / ns_pv Fp X eta /\
                ns_bp_ps2m h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta =
                ns_bp_T0zm h Fp U Pi X eta / ns_pv Fp X eta` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_T0thm; ns_bp_T0zm] THEN ASM_REWRITE_TAC[REAL_ADD_RID] THEN
    UNDISCH_TAC `&0 < ns_pv (Fp:real^2->real^1) X eta` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `&0 < p1 - a ==> a < p1`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_ps1m h (Fp:real^2->real^1) (U:real^2->real^1) X eta =
                ns_profa Fp X eta + ns_bp_T0thm h Fp U X eta / ns_pv Fp X eta` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ARITH `(a + t) - a = t`] THEN
  REWRITE_TAC[REAL_POW_DIV] THEN
  SUBGOAL_THEN `&0 < ns_pv (Fp:real^2->real^1) X eta pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bp_T0thm h (Fp:real^2->real^1) (U:real^2->real^1) X eta pow 2`
  ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_T0zm h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta pow 2
                <= ns_bp_T0thm h Fp U X eta pow 2` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN
  SUBGOAL_THEN `&0 < inv(ns_pv (Fp:real^2->real^1) X eta pow 2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ns_profa (Fp:real^2->real^1) X eta - &2) *
    ns_bp_T0zm h Fp U Pi X eta pow 2 < &2 * ns_bp_T0thm h Fp U X eta pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `(ns_profa (Fp:real^2->real^1) X eta - &2) * ns_bp_T0thm h Fp U X eta pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(MATCH_MP REAL_LT_RMUL (CONJ
    (ASSUME `(ns_profa (Fp:real^2->real^1) X eta - &2) *
             ns_bp_T0zm h Fp U Pi X eta pow 2 < &2 * ns_bp_T0thm h Fp U X eta pow 2`)
    (ASSUME `&0 < inv(ns_pv (Fp:real^2->real^1) X eta pow 2)`))) THEN
  SUBGOAL_THEN `!a t i:real. ((a + t * i) + &0 - a) pow 2 = t pow 2 * i pow 2`
  (fun th -> REWRITE_TAC[th]) THENL [REPEAT GEN_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_INV] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Prop A.10, the outer factorization: the flat form of t phi'(t) in the    *)
(* log-distance v = log(Xb / t) to the outer edge.                           *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_W1_SMOOTH = prove
 (`smooth_map_on (:real^1) (lift o ns_l49x_w1 o drop)`,
  X_CHOOSE_THEN `Q:num->real->real`
   (X_CHOOSE_THEN `Q':num->real->real` STRIP_ASSUME_TAC)
   (SPEC `&1` NS_T46L49X_POLY_SEQUENCE2) THEN
  SUBGOAL_THEN `!y. (Q':num->real->real) 0 y = &0` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`(Q:num->real->real) 0`; `y:real`] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(:real)`;
    `\n:num t:real. if t <= &0 then &0
                    else (Q:num->real->real) n (inv t) * exp(--(&1 * inv t pow 2))`]
   SMOOTH_MAP_ON_REAL_SEQUENCE) THEN
  REWRITE_TAC[REAL_OPEN_UNIV; IN_UNIV; IMAGE_LIFT_UNIV] THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`&1`; `Q:num->real->real`; `Q':num->real->real`]
                 NS_T46L49X_FLAT2_SEQ_DERIV) THEN
    ASM_REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `1`) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; ns_l49x_w1] THEN X_GEN_TAC `x:real^1` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ONE] THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ONE] THEN
  SUBGOAL_THEN `~(drop x = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LIFT_EQ; real_div; REAL_POW_INV; REAL_MUL_LID] THEN CONV_TAC REAL_FIELD);;

let ns_l49x_pp = new_definition
 `ns_l49x_pp rho v =
    rho / &2 * (v pow 3 * ns_l49x_w1 (&1 - v / &2) + &16 * ns_bp_flatw (&1) (&1 - v / &2)) /
    (ns_bp_flatw (&1) (&1 - v / &2) + ns_bp_flatw (&1) (v / &2)) pow 2`;;

let NS_T46L49X_FLATW_HALF = prove
 (`!v. &0 < v ==> ns_bp_flatw (&1) (v / &2) = ns_bp_flatw (&4) v /\
                  ns_l49x_w1 (v / &2) = &16 / v pow 3 * ns_bp_flatw (&4) v`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_bp_flatw; ns_l49x_w1] THEN
  SUBGOAL_THEN `~(v / &2 <= &0) /\ ~(v <= &0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / (v / &2) pow 2 = &4 / v pow 2` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < v` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `&0 < v` THEN CONV_TAC REAL_FIELD);;

let NS_T46L49X_SIG1_FLAT = prove
 (`!rho v. &0 < v /\ v < &2
           ==> rho / &2 * ns_l49x_sig1 (&1 - v / &2) =
               ns_bp_flatw (&4) v * inv(v pow 3) * ns_l49x_pp rho v`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_l49x_sig1; ns_l49x_pp; REAL_ARITH `&1 - (&1 - v / &2) = v / &2`] THEN
  ASM_SIMP_TAC[NS_T46L49X_FLATW_HALF] THEN
  MP_TAC(SPEC `&1 - v / &2` NS_T46L49X_FLATW_DENOM_POS) THEN
  ASM_SIMP_TAC[NS_T46L49X_FLATW_HALF; REAL_ARITH `&1 - (&1 - v / &2) = v / &2`] THEN
  SPEC_TAC(`ns_bp_flatw (&1) (&1 - v / &2)`, `a:real`) THEN
  SPEC_TAC(`ns_bp_flatw (&4) v`, `b:real`) THEN
  SPEC_TAC(`ns_l49x_w1 (&1 - v / &2)`, `c:real`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(a + b = &0) /\ ~(v = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

let NS_T46L49X_TPHI_FLAT = prove
 (`!rho xt v. &0 < xt /\ &0 < v /\ v < &2
              ==> rho / &2 *
                  ns_l49x_sig1 ((log(((exp(&3) * xt) * exp(--v)) / xt) - &1) / &2) =
                  ns_bp_flatw (&4) v * inv(v pow 3) * ns_l49x_pp rho v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(log(((exp(&3) * xt) * exp(--v)) / xt) - &1) / &2 = &1 - v / &2` SUBST1_TAC THENL
   [SUBGOAL_THEN `((exp(&3) * xt) * exp(--v)) / xt = exp(&3 - v)` SUBST1_TAC THENL
     [REWRITE_TAC[real_sub; REAL_EXP_ADD] THEN
      UNDISCH_TAC `&0 < xt` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[LOG_EXP] THEN REAL_ARITH_TAC];
    ASM_SIMP_TAC[NS_T46L49X_SIG1_FLAT]]);;
(* A function with the derivative of an indefinite integral, vanishing at  *)
(* 0, equals that integral when the integral has a continuous closed form.  *)
let NS_T46L49X_FLAT_IDENT = prove
 (`!(A:real->real) (k:real->real) C d0.
     &0 < d0 /\ A real_continuous_on real_interval[&0,d0] /\ A(&0) = &0 /\
     C real_continuous_on real_interval[&0,d0] /\ C(&0) = &0 /\
     k real_integrable_on real_interval[&0,d0] /\
     (!u. &0 < u /\ u <= d0 ==> real_integral (real_interval[&0,u]) k = C u) /\
     (!u. &0 < u /\ u < d0
          ==> (A has_real_derivative k u) (atreal u) /\ k real_continuous (atreal u))
     ==> !u. &0 <= u /\ u <= d0 ==> A u = C u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\u. (A:real->real) u - C u`; `&0`; `d0:real`; `{&0, d0}`; `&0`]
    HAS_REAL_DERIVATIVE_ZERO_UNIQUE_STRONG_INTERVAL) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_COUNTABLE THEN REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[REAL_SUB_REFL];
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; IN_REAL_INTERVAL] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < x /\ x < d0` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (CONJ (ASSUME `&0 < x`) (ASSUME `x < d0`))) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `((C:real->real) has_real_derivative (k:real->real) x)
                  (atreal x within real_interval[&0,d0])` ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
      EXISTS_TAC `\u. real_integral (real_interval[&0,u]) (k:real->real)` THEN
      EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; IN_REAL_INTERVAL] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
       [X_GEN_TAC `y:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        ASM_CASES_TAC `y = &0` THENL
         [ASM_REWRITE_TAC[REAL_INTEGRAL_REFL]; ALL_TAC] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INTEGRAL_HAS_REAL_DERIVATIVE_POINTWISE THEN
        ASM_SIMP_TAC[IN_REAL_INTERVAL; REAL_CONTINUOUS_ATREAL_WITHINREAL; REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`A:real->real`; `(k:real->real) x`; `C:real->real`; `(k:real->real) x`;
                   `atreal x within real_interval[&0,d0]`] HAS_REAL_DERIVATIVE_SUB) THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; REAL_SUB_REFL];
    MESON_TAC[REAL_SUB_0]]);;
(* Smoothness rules for the coefficient maps of the outer factorization.    *)
let NS_T46L49X_SL_HSN = prove
 (`!(Hs:num->real->real) n s (f:real^M->real).
     (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(Hs n (f x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49X_SL_COMP THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `Hs:num->real->real` TEXT_SMOOTH_REAL_SEQUENCE_UNIV) THEN ASM_SIMP_TAC[]);;

let NS_T46L49X_SL_W1 = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(ns_l49x_w1 (f x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49X_SL_COMP THEN
  ASM_REWRITE_TAC[NS_T46L49X_W1_SMOOTH]);;

let NS_T46L49X_PP_SMOOTH = prove
 (`!rho. smooth_map_on (:real^1) (lift o ns_l49x_pp rho o drop)`,
  GEN_TAC THEN REWRITE_TAC[o_DEF; ns_l49x_pp] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift(drop x))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_DROP THEN REWRITE_TAC[SMOOTH_MAP_ON_ID]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN
         TRY CONJ_TAC) THEN
  MATCH_MP_TAC NS_T46L49X_SL_DIV THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46L49X_SL_POW THEN ASM_REWRITE_TAC[OPEN_UNIV];
        MATCH_MP_TAC NS_T46L49X_SL_W1 THEN REWRITE_TAC[OPEN_UNIV] THEN
        MATCH_MP_TAC NS_T46L49X_SL_SUB THEN ASM_REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN
        MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
        ASM_REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN REAL_ARITH_TAC];
      MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN
      MATCH_MP_TAC NS_T46L49X_SL_FLATW1 THEN REWRITE_TAC[OPEN_UNIV] THEN
      MATCH_MP_TAC NS_T46L49X_SL_SUB THEN ASM_REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN
      MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
      ASM_REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC NS_T46L49X_SL_POW THEN REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC NS_T46L49X_SL_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_T46L49X_SL_FLATW1 THEN REWRITE_TAC[OPEN_UNIV] THENL
     [MATCH_MP_TAC NS_T46L49X_SL_SUB THEN ASM_REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN
      MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
      ASM_REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
      ASM_REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN REAL_ARITH_TAC];
    GEN_TAC THEN
    MP_TAC(SPEC `&1 - drop(x:real^1) / &2` NS_T46L49X_FLATW_DENOM_POS) THEN
    REWRITE_TAC[REAL_ARITH `&1 - (&1 - d / &2) = d / &2`] THEN
    MESON_TAC[REAL_POW_EQ_0; REAL_LT_IMP_NZ; REAL_ADD_SYM]]);;

let NS_T46L49X_SL_PP = prove
 (`!rho s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(ns_l49x_pp rho (f x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49X_SL_COMP THEN
  ASM_REWRITE_TAC[NS_T46L49X_PP_SMOOTH]);;

let NS_T46L49X_SL_PHIO = prove
 (`!rho xt s (f:real^M->real).
     &0 < xt /\ open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(ns_l49_fo rho (log(f x / xt))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `{x:real^1 | &0 < drop x}`; `\x:real^M. lift(f x)`;
                 `\t. ns_l49_fo rho (log(t / xt))`] SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
  ASM_SIMP_TAC[NS_T46L49X_PHIO_SMOOTH; OPEN_DROP_POSITIVE; IN_ELIM_THM; LIFT_DROP]);;
let NS_T46L49X_SL_HSN_ALT = prove
 (`!(Hs:num->real->real).
     (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x))
     ==> !n s (f:real^M->real).
           open s /\ smooth_map_on s (\x. lift(f x))
           ==> smooth_map_on s (\x. lift(Hs n (f x)))`,
  MESON_TAC[NS_T46L49X_SL_HSN]);;

let NS_T46L49X_SLX_TAC hs =
  let hsn = MATCH_MP NS_T46L49X_SL_HSN_ALT hs in
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_T46L49X_SL_ADD ORELSE MATCH_MP_TAC NS_T46L49X_SL_SUB ORELSE
          MATCH_MP_TAC NS_T46L49X_SL_MUL ORELSE MATCH_MP_TAC NS_T46L49X_SL_NEG ORELSE
          MATCH_MP_TAC NS_T46L49X_SL_POW ORELSE MATCH_MP_TAC NS_T46L49X_SL_EXP ORELSE
          MATCH_MP_TAC NS_T46L49X_SL_DIV ORELSE MATCH_MP_TAC NS_T46L49X_SL_RPOW ORELSE
          MATCH_MP_TAC NS_T46L49X_SL_LOG ORELSE
          MATCH_MP_TAC NS_T46L49X_SL_W1 ORELSE MATCH_MP_TAC NS_T46L49X_SL_FLATW1 ORELSE
          MATCH_MP_TAC NS_T46L49X_SL_PP ORELSE MATCH_MP_TAC hsn ORELSE
          MATCH_MP_TAC NS_T46L49X_SL_DROP) THEN REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_T46L49X_SL_CONST; NS_T46L49X_SL_COORD; OPEN_UNIV];;

let ns_l49x_bg = new_definition
 `ns_l49x_bg h kap rho (Hs:num->real->real) Xb (w:real^2) =
    ns_l49x_pp rho (w$1) * (Xb * exp(--(w$1))) pow 2 *
    (&2 * ns_l49x_fe kap h Hs (\x. &1) (Xb * exp(--(w$1))) (w$2) -
     &4 * ns_Lh h (w$2) * ns_l49x_fex kap h Hs (\x. &1) (\x. &0) (Xb * exp(--(w$1))) (w$2))`;;

let ns_l49x_bk = new_definition
 `ns_l49x_bk h kap rho (Hs:num->real->real) xt Xb (w:real^2) =
    ns_l49x_pp rho (w$1) * (Xb * exp(--(w$1))) *
    ns_l49x_fe kap h Hs (\x. &1) (Xb * exp(--(w$1))) (w$2) pow 2 *
    ns_l49_fo rho (log((Xb * exp(--(w$1))) / xt))`;;

let NS_T46L49X_TPOS = prove
 (`!Xb. &0 < Xb ==> !w:real^2. w IN (:real^2) ==> &0 < Xb * exp(--(w$1))`,
  SIMP_TAC[IN_UNIV; REAL_LT_MUL; REAL_EXP_POS_LT]);;

let NS_T46L49X_BG_SMOOTH = prove
 (`!h kap rho (Hs:num->real->real) Xb.
     (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\ &0 < Xb
     ==> smooth_map_on (:real^2) (\w. lift(ns_l49x_bg h kap rho Hs Xb w))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hs") ASSUME_TAC) THEN
  REWRITE_TAC[ns_l49x_bg; ns_l49x_fe; ns_l49x_fex; ns_Lh; ns_dd; REAL_MUL_RID;
              REAL_MUL_RZERO; REAL_ADD_RID] THEN
  MP_TAC(SPEC `Xb:real` NS_T46L49X_TPOS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "hs" (fun hs -> NS_T46L49X_SLX_TAC hs) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ]);;

let NS_T46L49X_BK_SMOOTH = prove
 (`!h kap rho (Hs:num->real->real) xt Xb.
     (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\ &0 < Xb /\ &0 < xt
     ==> smooth_map_on (:real^2) (\w. lift(ns_l49x_bk h kap rho Hs xt Xb w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hs") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ns_l49x_bk; ns_l49x_fe; ns_dd; REAL_MUL_RID] THEN
  MP_TAC(SPEC `Xb:real` NS_T46L49X_TPOS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
   [USE_THEN "hs" (fun hs -> NS_T46L49X_SLX_TAC hs); ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
   [USE_THEN "hs" (fun hs -> NS_T46L49X_SLX_TAC hs); ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
   [USE_THEN "hs" (fun hs -> NS_T46L49X_SLX_TAC hs) THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_SL_PHIO THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN
  USE_THEN "hs" (fun hs -> NS_T46L49X_SLX_TAC hs));;
let NS_T46L49X_FLATW_CONT = prove
 (`!c x. &0 < c ==> ns_bp_flatw c real_continuous (atreal x)`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `Q:num->real->real`
   (X_CHOOSE_THEN `Q':num->real->real` STRIP_ASSUME_TAC)
   (SPEC `c:real` NS_T46L49X_POLY_SEQUENCE2) THEN
  MP_TAC(SPECL [`c:real`; `Q:num->real->real`; `Q':num->real->real`]
    NS_T46L49X_FLAT2_SEQ_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`0`; `x:real`]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; ns_bp_flatw; REAL_MUL_LID; real_div; REAL_POW_INV]);;

let NS_T46L49X_INV_POW_CONT = prove
 (`!n u. ~(u = &0) ==> (\u. inv(u pow n)) real_continuous (atreal u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`atreal u`; `\u:real. u pow n`] REAL_CONTINUOUS_INV) THEN
  REWRITE_TAC[NETLIMIT_ATREAL] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[REAL_POW_EQ_0] THEN
  MP_TAC(ISPECL [`atreal u`; `\u:real. u`; `n:num`] REAL_CONTINUOUS_POW) THEN
  REWRITE_TAC[REAL_CONTINUOUS_AT_ID; ETA_AX]);;

let NS_T46L49X_LINE_CONT = prove
 (`!W (g:real^2->real^1) u eta.
     open W /\ smooth_map_on W g /\ vector[u; eta] IN W
     ==> (\t. drop(g(vector[t; eta]))) real_continuous (atreal u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`W:real^2->bool`; `g:real^2->real^1`; `u:real`; `eta:real`] NSMF_PV_DERIV_X) THEN
  ASM_REWRITE_TAC[ns_pv] THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL));;
(* The radius at log-distance u from the outer edge.                         *)
let NS_T46L49X_TU_FACTS = prove
 (`!xt u. &0 < xt /\ &0 <= u /\ u <= &1
          ==> exp(&1 / &2) * xt <= (exp(&3) * xt) * exp(--u) /\
              &0 < (exp(&3) * xt) * exp(--u) /\
              ((\u. (exp(&3) * xt) * exp(--u)) has_real_derivative
               --((exp(&3) * xt) * exp(--u))) (atreal u)`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REWRITE_TAC[GSYM REAL_EXP_ADD] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT];
    REAL_DIFF_TAC THEN REAL_ARITH_TAC]);;

let NS_T46L49X_IDG = prove
 (`!h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) xt rho (B1:real^2->real^1) W1 eta.
     ns_l49x_cset h kap C1 Hs phi phi1 phi2 V Fp U Pi (exp(&1 / &2) * xt) (exp(&3) * xt) /\
     &0 < xt /\
     (!t. &0 < t ==> phi1 t = rho / &2 * ns_l49x_sig1 ((log(t / xt) - &1) / &2) / t) /\
     abs eta <= &1 /\
     open W1 /\ ns_bp_cstrip (--(&1)) (&1) SUBSET W1 /\ smooth_map_on W1 B1 /\
     (!d. &0 < d /\ d <= &1
          ==> (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                   ns_l49x_bg h kap rho Hs (exp(&3) * xt) (vector[u; eta]))
                real_integrable_on real_interval[&0,d] /\
              real_integral (real_interval[&0,d])
                (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                     ns_l49x_bg h kap rho Hs (exp(&3) * xt) (vector[u; eta])) =
              inv(&2) * ns_bp_flatw (&4) d * drop(B1(vector[d; eta])))
     ==> !u. &0 <= u /\ u <= &1
             ==> ns_l49x_G h Fp ((exp(&3) * xt) * exp(--u)) eta -
                 &4 * ns_Lh h eta * ((exp(&3) * xt) * exp(--u)) pow 2 *
                 ns_l49x_fe kap h Hs (\x. &1) ((exp(&3) * xt) * exp(--u)) eta *
                 phi1 ((exp(&3) * xt) * exp(--u)) =
                 inv(&2) * ns_bp_flatw (&4) u * drop(B1(vector[u; eta]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_l49x_cset]) THEN
  ABBREV_TAC `Gh = \t. ns_l49x_G h (Fp:real^2->real^1) t eta -
                       &4 * ns_Lh h eta * t pow 2 * ns_l49x_fe kap h Hs (\x. &1) t eta *
                       (phi1:real->real) t` THEN
  ABBREV_TAC `k = \u. ns_bp_flatw (&4) u * inv(u pow 3) *
                      ns_l49x_bg h kap rho Hs (exp(&3) * xt) (vector[u; eta])` THEN
  SUBGOAL_THEN
   `!u. &0 <= u /\ u <= &1
        ==> ((\u. (Gh:real->real) ((exp(&3) * xt) * exp(--u))) has_real_derivative
             ((exp(&3) * xt) * exp(--u)) pow 3 * phi1 ((exp(&3) * xt) * exp(--u)) *
             (&2 * ns_l49x_fe kap h Hs (\x. &1) ((exp(&3) * xt) * exp(--u)) eta -
              &4 * ns_Lh h eta *
              ns_l49x_fex kap h Hs (\x. &1) (\x. &0) ((exp(&3) * xt) * exp(--u)) eta))
            (atreal u)`
  (LABEL_TAC "dA") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xt:real`; `u:real`] NS_T46L49X_TU_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                  `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                  `U:real^2->real^1`; `Pi:real^2->real^1`; `exp(&1 / &2) * xt`;
                  `exp(&3) * xt`; `(exp(&3) * xt) * exp(--u)`; `eta:real`]
      NS_T46L49X_GHAT_DERIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\u. (exp(&3) * xt) * exp(--u)`; `Gh:real->real`;
                   `--((exp(&3) * xt) * exp(--u))`;
                   `--(((exp(&3) * xt) * exp(--u)) pow 2 * phi1 ((exp(&3) * xt) * exp(--u)) *
                      (&2 * ns_l49x_fe kap h Hs (\x. &1) ((exp(&3) * xt) * exp(--u)) eta -
                       &4 * ns_Lh h eta *
                       ns_l49x_fex kap h Hs (\x. &1) (\x. &0) ((exp(&3) * xt) * exp(--u)) eta))`;
                   `u:real`] REAL_DIFF_CHAIN_ATREAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Gh" THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) net
                                   ==> (f has_real_derivative b) net`) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\u. (Gh:real->real) ((exp(&3) * xt) * exp(--u))`; `k:real->real`;
                 `\u. inv(&2) * ns_bp_flatw (&4) u * drop((B1:real^2->real^1)(vector[u; eta]))`;
                 `&1`] NS_T46L49X_FLAT_IDENT) THEN
  REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(* A continuous *)
      REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
      USE_THEN "dA" (fun th -> ASM_MESON_TAC[th]);
      (* A(0) = 0 *)
      EXPAND_TAC "Gh" THEN
      REWRITE_TAC[REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID] THEN ASM_SIMP_TAC[] THEN
      REAL_ARITH_TAC;
      (* C continuous *)
      REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN
      SIMP_TAC[NS_T46L49X_FLATW_CONT; REAL_ARITH `&0 < &4`; ETA_AX] THEN
      MATCH_MP_TAC NS_T46L49X_LINE_CONT THEN EXISTS_TAC `W1:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        can (term_match [] `ns_bp_cstrip (--(&1)) (&1) SUBSET (W1:real^2->bool)`) (concl th))) THEN
      REWRITE_TAC[NS_T46L49X_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
      (* C(0) = 0 *)
      REWRITE_TAC[ns_bp_flatw; REAL_LE_REFL; REAL_MUL_LZERO; REAL_MUL_RZERO];
      (* k integrable *)
      MP_TAC(ASSUME `!d. &0 < d /\ d <= &1
          ==> (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                   ns_l49x_bg h kap rho Hs (exp(&3) * xt) (vector[u; eta]))
                real_integrable_on real_interval[&0,d] /\
              real_integral (real_interval[&0,d])
                (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                     ns_l49x_bg h kap rho Hs (exp(&3) * xt) (vector[u; eta])) =
              inv(&2) * ns_bp_flatw (&4) d * drop((B1:real^2->real^1)(vector[d; eta]))`) THEN
      DISCH_THEN(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01; REAL_LE_REFL] THEN
      EXPAND_TAC "k" THEN SIMP_TAC[];
      (* the integral *)
      X_GEN_TAC `d:real` THEN STRIP_TAC THEN EXPAND_TAC "k" THEN ASM_SIMP_TAC[];
      (* derivative and continuity of k *)
      X_GEN_TAC `u:real` THEN STRIP_TAC THEN CONJ_TAC THENL
       [USE_THEN "dA" (MP_TAC o SPEC `u:real`) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) net
                                       ==> (f has_real_derivative b) net`) THEN
        EXPAND_TAC "k" THEN REWRITE_TAC[ns_l49x_bg; VECTOR_2] THEN
        MP_TAC(SPECL [`rho:real`; `xt:real`; `u:real`] NS_T46L49X_TPHI_FLAT) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`xt:real`; `u:real`] NS_T46L49X_TU_FACTS) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `&0 < (exp(&3) * xt) * exp(--u)`) o
          check (fun th -> can (term_match [] `!t. &0 < t ==> (phi1:real->real) t = r t`)
                  (concl th))) THEN
        DISCH_THEN SUBST1_TAC THEN
        UNDISCH_TAC `&0 < (exp(&3) * xt) * exp(--u)` THEN
        SPEC_TAC(`ns_l49x_sig1 ((log(((exp(&3) * xt) * exp(--u)) / xt) - &1) / &2)`, `sg:real`) THEN
        SPEC_TAC(`(exp(&3) * xt) * exp(--u)`, `tt:real`) THEN REPEAT GEN_TAC THEN
        REPEAT DISCH_TAC THEN
        SUBGOAL_THEN `~(tt = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        UNDISCH_TAC `rho / &2 * sg = ns_bp_flatw (&4) u * inv(u pow 3) * ns_l49x_pp rho u` THEN
        CONV_TAC REAL_FIELD;
        EXPAND_TAC "k" THEN REPEAT(MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC) THEN
        SIMP_TAC[NS_T46L49X_FLATW_CONT; REAL_ARITH `&0 < &4`; ETA_AX] THENL
         [MATCH_MP_TAC NS_T46L49X_INV_POW_CONT THEN ASM_REAL_ARITH_TAC;
          MP_TAC(ISPECL [`(:real^2)`;
                         `\w:real^2. lift(ns_l49x_bg h kap rho Hs (exp(&3) * xt) w)`;
                         `u:real`; `eta:real`] NS_T46L49X_LINE_CONT) THEN
          REWRITE_TAC[OPEN_UNIV; IN_UNIV; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
          MATCH_MP_TAC NS_T46L49X_BG_SMOOTH THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]]]];
    ALL_TAC] THEN
  EXPAND_TAC "Gh" THEN REWRITE_TAC[] THEN SIMP_TAC[]);;

let NS_T46L49X_IDK = prove
 (`!h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) xt rho (B2:real^2->real^1) W2 eta.
     ns_l49x_cset h kap C1 Hs phi phi1 phi2 V Fp U Pi (exp(&1 / &2) * xt) (exp(&3) * xt) /\
     &0 < xt /\
     (!t. &0 < t ==> phi1 t = rho / &2 * ns_l49x_sig1 ((log(t / xt) - &1) / &2) / t) /\
     (!t. phi t = ns_l49_fo rho (log(t / xt))) /\
     abs eta <= &1 /\
     open W2 /\ ns_bp_cstrip (--(&1)) (&1) SUBSET W2 /\ smooth_map_on W2 B2 /\
     (!d. &0 < d /\ d <= &1
          ==> (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                   ns_l49x_bk h kap rho Hs xt (exp(&3) * xt) (vector[u; eta]))
                real_integrable_on real_interval[&0,d] /\
              real_integral (real_interval[&0,d])
                (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                     ns_l49x_bk h kap rho Hs xt (exp(&3) * xt) (vector[u; eta])) =
              inv(&2) * ns_bp_flatw (&4) d * drop(B2(vector[d; eta])))
     ==> !u. &0 <= u /\ u <= &1
             ==> ns_l49x_K h Fp Pi ((exp(&3) * xt) * exp(--u)) eta =
                 --(&4 * eta) * (inv(&2) * ns_bp_flatw (&4) u * drop(B2(vector[u; eta])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_l49x_cset]) THEN
  ABBREV_TAC `k = \u. ns_bp_flatw (&4) u * inv(u pow 3) *
                      ns_l49x_bk h kap rho Hs xt (exp(&3) * xt) (vector[u; eta])` THEN
  SUBGOAL_THEN
   `!u. &0 <= u /\ u <= &1
        ==> ((\u. ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1)
                    ((exp(&3) * xt) * exp(--u)) eta) has_real_derivative
             --(&4 * eta * ((exp(&3) * xt) * exp(--u)) pow 2 *
                ns_l49x_fe kap h Hs (\x. &1) ((exp(&3) * xt) * exp(--u)) eta pow 2 *
                phi ((exp(&3) * xt) * exp(--u)) * phi1 ((exp(&3) * xt) * exp(--u))))
            (atreal u)`
  (LABEL_TAC "dA") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xt:real`; `u:real`] NS_T46L49X_TU_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                  `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                  `U:real^2->real^1`; `Pi:real^2->real^1`; `exp(&1 / &2) * xt`;
                  `exp(&3) * xt`; `(exp(&3) * xt) * exp(--u)`; `eta:real`]
      NS_T46L49X_KC_DERIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\u. (exp(&3) * xt) * exp(--u)`;
                   `\t. ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1) t eta`;
                   `--((exp(&3) * xt) * exp(--u))`;
                   `&4 * eta * ((exp(&3) * xt) * exp(--u)) *
                    ns_l49x_fe kap h Hs (\x. &1) ((exp(&3) * xt) * exp(--u)) eta pow 2 *
                    phi ((exp(&3) * xt) * exp(--u)) * phi1 ((exp(&3) * xt) * exp(--u))`;
                   `u:real`] REAL_DIFF_CHAIN_ATREAL) THEN
    ASM_REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) net
                                   ==> (f has_real_derivative b) net`) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\u. ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1)
                        ((exp(&3) * xt) * exp(--u)) eta`;
                 `\u. --(&4 * eta) * (k:real->real) u`;
                 `\u. --(&4 * eta) * (inv(&2) * ns_bp_flatw (&4) u *
                                      drop((B2:real^2->real^1)(vector[u; eta])))`;
                 `&1`] NS_T46L49X_FLAT_IDENT) THEN
  REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
      USE_THEN "dA" (fun th -> ASM_MESON_TAC[th]);
      REWRITE_TAC[REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN
      SIMP_TAC[NS_T46L49X_FLATW_CONT; REAL_ARITH `&0 < &4`; ETA_AX] THEN
      MATCH_MP_TAC NS_T46L49X_LINE_CONT THEN EXISTS_TAC `W2:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        can (term_match [] `ns_bp_cstrip (--(&1)) (&1) SUBSET (W2:real^2->bool)`) (concl th))) THEN
      REWRITE_TAC[NS_T46L49X_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ns_bp_flatw; REAL_LE_REFL; REAL_MUL_LZERO; REAL_MUL_RZERO];
      MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN ASM_MESON_TAC[REAL_LT_01; REAL_LE_REFL];
      X_GEN_TAC `d:real` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(k:real->real) real_integrable_on real_interval[&0,d]` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_INTEGRAL_LMUL] THEN AP_TERM_TAC THEN ASM_MESON_TAC[];
      X_GEN_TAC `u:real` THEN STRIP_TAC THEN CONJ_TAC THENL
       [USE_THEN "dA" (MP_TAC o SPEC `u:real`) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) net
                                       ==> (f has_real_derivative b) net`) THEN
        EXPAND_TAC "k" THEN REWRITE_TAC[ns_l49x_bk; VECTOR_2] THEN
        MP_TAC(SPECL [`rho:real`; `xt:real`; `u:real`] NS_T46L49X_TPHI_FLAT) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`xt:real`; `u:real`] NS_T46L49X_TU_FACTS) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `&0 < (exp(&3) * xt) * exp(--u)`) o
          check (fun th -> can (term_match [] `!t. &0 < t ==> (phi1:real->real) t = r t`)
                  (concl th))) THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `&0 < (exp(&3) * xt) * exp(--u)` THEN
        SPEC_TAC(`ns_l49x_sig1 ((log(((exp(&3) * xt) * exp(--u)) / xt) - &1) / &2)`, `sg:real`) THEN
        SPEC_TAC(`(exp(&3) * xt) * exp(--u)`, `tt:real`) THEN REPEAT GEN_TAC THEN
        REPEAT DISCH_TAC THEN
        SUBGOAL_THEN `~(tt = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        UNDISCH_TAC `rho / &2 * sg = ns_bp_flatw (&4) u * inv(u pow 3) * ns_l49x_pp rho u` THEN
        CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN
        EXPAND_TAC "k" THEN REPEAT(MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC) THEN
        SIMP_TAC[NS_T46L49X_FLATW_CONT; REAL_ARITH `&0 < &4`; ETA_AX] THENL
         [MATCH_MP_TAC NS_T46L49X_INV_POW_CONT THEN ASM_REAL_ARITH_TAC;
          MP_TAC(ISPECL [`(:real^2)`;
                         `\w:real^2. lift(ns_l49x_bk h kap rho Hs xt (exp(&3) * xt) w)`;
                         `u:real`; `eta:real`] NS_T46L49X_LINE_CONT) THEN
          REWRITE_TAC[OPEN_UNIV; IN_UNIV; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
          MATCH_MP_TAC NS_T46L49X_BK_SMOOTH THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]]]];
    ALL_TAC] THEN
  SIMP_TAC[]);;
let NS_T46L49X_IDN = prove
 (`!h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) xt
    (B2:real^2->real^1) W2 (B3:real^2->real^1) W3 eta.
     ns_l49x_cset h kap C1 Hs phi phi1 phi2 V Fp U Pi (exp(&1 / &2) * xt) (exp(&3) * xt) /\
     &0 < xt /\ abs eta <= &1 /\
     open W2 /\ ns_bp_cstrip (--(&1)) (&1) SUBSET W2 /\ smooth_map_on W2 B2 /\
     open W3 /\ ns_bp_cstrip (--(&1)) (&1) SUBSET W3 /\ smooth_map_on W3 B3 /\
     (!u. &0 <= u /\ u <= &1
          ==> ns_l49x_K h Fp Pi ((exp(&3) * xt) * exp(--u)) eta =
              --(&4 * eta) * (inv(&2) * ns_bp_flatw (&4) u * drop(B2(vector[u; eta])))) /\
     (!d. &0 < d /\ d <= &1
          ==> (\u. ns_bp_flatw (&4) u * inv(u pow 0) *
                   (drop(B2(vector[u; eta])) * ((exp(&3) * xt) * exp(--u))))
                real_integrable_on real_interval[&0,d] /\
              real_integral (real_interval[&0,d])
                (\u. ns_bp_flatw (&4) u * inv(u pow 0) *
                     (drop(B2(vector[u; eta])) * ((exp(&3) * xt) * exp(--u)))) =
              inv(&2) * ns_bp_flatw (&4) d * d pow 3 * drop(B3(vector[d; eta])))
     ==> !u. &0 <= u /\ u <= &1
             ==> ns_l49x_N h Fp U Pi ((exp(&3) * xt) * exp(--u)) eta =
                 (&2 * eta) * (inv(&2) * ns_bp_flatw (&4) u * u pow 3 *
                               drop(B3(vector[u; eta])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_l49x_cset]) THEN
  ABBREV_TAC `k = \u. ns_bp_flatw (&4) u * inv(u pow 0) *
                      (drop((B2:real^2->real^1)(vector[u; eta])) *
                       ((exp(&3) * xt) * exp(--u)))` THEN
  SUBGOAL_THEN
   `!u. &0 <= u /\ u <= &1
        ==> ((\u. ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
                    ((exp(&3) * xt) * exp(--u)) eta) has_real_derivative
             (&2 * eta) * (k:real->real) u) (atreal u)`
  (LABEL_TAC "dA") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xt:real`; `u:real`] NS_T46L49X_TU_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                  `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                  `U:real^2->real^1`; `Pi:real^2->real^1`; `exp(&1 / &2) * xt`;
                  `exp(&3) * xt`; `(exp(&3) * xt) * exp(--u)`; `eta:real`]
      NS_T46L49X_NC_DERIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\u. (exp(&3) * xt) * exp(--u)`;
                   `\t. ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
                          t eta`;
                   `--((exp(&3) * xt) * exp(--u))`;
                   `ns_l49x_K h (Fp:real^2->real^1) (Pi:real^2->real^1)
                      ((exp(&3) * xt) * exp(--u)) eta`;
                   `u:real`] REAL_DIFF_CHAIN_ATREAL) THEN
    ASM_REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) net
                                   ==> (f has_real_derivative b) net`) THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "k" THEN REWRITE_TAC[real_pow; REAL_INV_1] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\u. ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
                        ((exp(&3) * xt) * exp(--u)) eta`;
                 `\u. (&2 * eta) * (k:real->real) u`;
                 `\u. (&2 * eta) * (inv(&2) * ns_bp_flatw (&4) u * u pow 3 *
                                    drop((B3:real^2->real^1)(vector[u; eta])))`;
                 `&1`] NS_T46L49X_FLAT_IDENT) THEN
  REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
      USE_THEN "dA" (fun th -> ASM_MESON_TAC[th]);
      REWRITE_TAC[REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN
      SIMP_TAC[NS_T46L49X_FLATW_CONT; REAL_ARITH `&0 < &4`; ETA_AX] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_POW THEN REWRITE_TAC[REAL_CONTINUOUS_AT_ID];
        ALL_TAC] THEN
      MATCH_MP_TAC NS_T46L49X_LINE_CONT THEN EXISTS_TAC `W3:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        can (term_match [] `ns_bp_cstrip (--(&1)) (&1) SUBSET (W3:real^2->bool)`) (concl th))) THEN
      REWRITE_TAC[NS_T46L49X_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ns_bp_flatw; REAL_LE_REFL; REAL_MUL_LZERO; REAL_MUL_RZERO];
      MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN EXPAND_TAC "k" THEN
      ASM_MESON_TAC[REAL_LT_01; REAL_LE_REFL];
      X_GEN_TAC `d:real` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(k:real->real) real_integrable_on real_interval[&0,d]` ASSUME_TAC THENL
       [EXPAND_TAC "k" THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_INTEGRAL_LMUL] THEN AP_TERM_TAC THEN EXPAND_TAC "k" THEN
      ASM_MESON_TAC[];
      X_GEN_TAC `u:real` THEN STRIP_TAC THEN CONJ_TAC THENL
       [USE_THEN "dA" (MP_TAC o SPEC `u:real`) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN EXPAND_TAC "k" THEN
        MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC THENL
         [SIMP_TAC[NS_T46L49X_FLATW_CONT; REAL_ARITH `&0 < &4`; ETA_AX]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_T46L49X_INV_POW_CONT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_T46L49X_LINE_CONT THEN EXISTS_TAC `W2:real^2->bool` THEN
          ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
            can (term_match [] `ns_bp_cstrip (--(&1)) (&1) SUBSET (W2:real^2->bool)`)
              (concl th))) THEN
          REWRITE_TAC[NS_T46L49X_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
          EXISTS_TAC `--((exp(&3) * xt) * exp(--u))` THEN
          MP_TAC(SPECL [`xt:real`; `u:real`] NS_T46L49X_TU_FACTS) THEN
          ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]]]];
    ALL_TAC] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Prop A.10: the smooth coefficients of the factorization (4.32)/(A.48).   *)
(* ------------------------------------------------------------------------- *)

let ns_l49x_bth = new_definition
 `ns_l49x_bth h kap rho (Hs:num->real->real) xt (B1:real^2->real^1) (w:real^2) =
    (w$1) pow 3 * drop(B1 w) / (&4 * ((exp(&3) * xt) * exp(--(w$1))) * ns_Lh h (w$2)) +
    &2 * ns_l49x_fe kap h Hs (\x. &1) ((exp(&3) * xt) * exp(--(w$1))) (w$2) *
    ns_l49x_pp rho (w$1)`;;

let ns_l49x_bz = new_definition
 `ns_l49x_bz h xt (B3:real^2->real^1) (w:real^2) =
    w$2 * drop(B3 w) / (ns_Lh h (w$2) * sqrt(&2 * ((exp(&3) * xt) * exp(--(w$1)))))`;;

let NS_T46L49X_OPEN_ETA2 = prove
 (`open {w:real^2 | abs(w$2) < &2}`,
  SUBGOAL_THEN `{w:real^2 | abs(w$2) < &2} = {w | w$2 > -- &2} INTER {w | w$2 < &2}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_T46L49X_LH_POS2 = prove
 (`!h e. &0 < h /\ h < &1 / &100 /\ abs e < &2 ==> &0 < ns_Lh h e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Lh] THEN
  SUBGOAL_THEN `e pow 2 <= &4` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `h * e pow 2 <= h * &4` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NS_T46L49X_BTH_SMOOTH = prove
 (`!h kap rho (Hs:num->real->real) xt (B1:real^2->real^1) W.
     (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\ &0 < xt /\
     &0 < h /\ h < &1 / &100 /\ open W /\ smooth_map_on W B1
     ==> smooth_map_on (W INTER {w:real^2 | abs(w$2) < &2})
                       (\w. lift(ns_l49x_bth h kap rho Hs xt B1 w))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hs") STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `S = W INTER {w:real^2 | abs(w$2) < &2}` THEN
  SUBGOAL_THEN `open (S:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[NS_T46L49X_OPEN_ETA2];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (B1:real^2->real^1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN S ==> &0 < &1 - &2 * h * (w$2) pow 2 /\
                                      &0 < (exp(&3) * xt) * exp(--(w$1))`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[GSYM ns_Lh] THEN MATCH_MP_TAC NS_T46L49X_LH_POS2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49x_bth; ns_l49x_fe; ns_dd; ns_Lh; REAL_MUL_RID] THEN
  USE_THEN "hs" (fun hs -> NS_T46L49X_SLX_TAC hs) THEN
  ASM_SIMP_TAC[ETA_AX] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(w:real^2) IN S`) o check (fun th ->
    can (term_match [] `!w:real^2. w IN S ==> P w`) (concl th))) THEN
  SIMP_TAC[REAL_LT_MUL; REAL_ARITH `&0 < &4`]);;
let NS_T46L49X_SL_SQRT = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_SQRT) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L49X_BZ_SMOOTH = prove
 (`!h xt (B3:real^2->real^1) W.
     &0 < xt /\ &0 < h /\ h < &1 / &100 /\ open W /\ smooth_map_on W B3
     ==> smooth_map_on (W INTER {w:real^2 | abs(w$2) < &2})
                       (\w. lift(ns_l49x_bz h xt B3 w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = W INTER {w:real^2 | abs(w$2) < &2}` THEN
  SUBGOAL_THEN `open (S:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[NS_T46L49X_OPEN_ETA2];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (B3:real^2->real^1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN S ==> &0 < &1 - &2 * h * (w$2) pow 2 /\
                                      &0 < &2 * ((exp(&3) * xt) * exp(--(w$1)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[GSYM ns_Lh] THEN MATCH_MP_TAC NS_T46L49X_LH_POS2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49x_bz; ns_Lh] THEN
  MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_SIMP_TAC[NS_T46L49X_SL_COORD] THEN
  MATCH_MP_TAC NS_T46L49X_SL_DIV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_DROP THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [NS_T46L49X_SL_TAC;
      MATCH_MP_TAC NS_T46L49X_SL_SQRT THEN ASM_SIMP_TAC[] THEN NS_T46L49X_SL_TAC];
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(w:real^2) IN S`) o check (fun th ->
      can (term_match [] `!w:real^2. w IN S ==> P w`) (concl th))) THEN
    SIMP_TAC[REAL_LT_MUL; SQRT_POS_LT]]);;
(* The factorized forms of the terminal stress components near the outer   *)
(* edge, X = Xb e^(-u), 0 < u <= 1.                                         *)
let NS_T46L49X_FACT_FORMS = prove
 (`!h kap C1 (Hs:num->real->real) (phi:real->real) phi1 phi2 V
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) xt rho
    (B1:real^2->real^1) W1 (B2:real^2->real^1) W2 (B3:real^2->real^1) W3.
     ns_l49x_cset h kap C1 Hs phi phi1 phi2 V Fp U Pi (exp(&1 / &2) * xt) (exp(&3) * xt) /\
     &0 < xt /\
     (!t. &0 < t ==> phi1 t = rho / &2 * ns_l49x_sig1 ((log(t / xt) - &1) / &2) / t) /\
     (!t. phi t = ns_l49_fo rho (log(t / xt))) /\
     open W1 /\ ns_bp_cstrip (--(&1)) (&1) SUBSET W1 /\ smooth_map_on W1 B1 /\
     open W2 /\ ns_bp_cstrip (--(&1)) (&1) SUBSET W2 /\ smooth_map_on W2 B2 /\
     open W3 /\ ns_bp_cstrip (--(&1)) (&1) SUBSET W3 /\ smooth_map_on W3 B3 /\
     (!d eta. &0 < d /\ d <= &1 /\ abs eta <= &1
          ==> (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                   ns_l49x_bg h kap rho Hs (exp(&3) * xt) (vector[u; eta]))
                real_integrable_on real_interval[&0,d] /\
              real_integral (real_interval[&0,d])
                (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                     ns_l49x_bg h kap rho Hs (exp(&3) * xt) (vector[u; eta])) =
              inv(&2) * ns_bp_flatw (&4) d * drop(B1(vector[d; eta]))) /\
     (!d eta. &0 < d /\ d <= &1 /\ abs eta <= &1
          ==> (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                   ns_l49x_bk h kap rho Hs xt (exp(&3) * xt) (vector[u; eta]))
                real_integrable_on real_interval[&0,d] /\
              real_integral (real_interval[&0,d])
                (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                     ns_l49x_bk h kap rho Hs xt (exp(&3) * xt) (vector[u; eta])) =
              inv(&2) * ns_bp_flatw (&4) d * drop(B2(vector[d; eta]))) /\
     (!d eta. &0 < d /\ d <= &1 /\ abs eta <= &1
          ==> (\u. ns_bp_flatw (&4) u * inv(u pow 0) *
                   (drop(B2(vector[u; eta])) * ((exp(&3) * xt) * exp(--u))))
                real_integrable_on real_interval[&0,d] /\
              real_integral (real_interval[&0,d])
                (\u. ns_bp_flatw (&4) u * inv(u pow 0) *
                     (drop(B2(vector[u; eta])) * ((exp(&3) * xt) * exp(--u)))) =
              inv(&2) * ns_bp_flatw (&4) d * d pow 3 * drop(B3(vector[d; eta])))
     ==> !u eta. &0 < u /\ u <= &1 /\ abs eta <= &1
                 ==> ns_bp_T0thm h Fp U ((exp(&3) * xt) * exp(--u)) eta =
                     ns_bp_flatw (&4) u * inv(u pow 3) *
                     ns_l49x_bth h kap rho Hs xt B1 (vector[u; eta]) /\
                     ns_bp_T0zm h Fp U Pi ((exp(&3) * xt) * exp(--u)) eta =
                     ns_bp_flatw (&4) u * u pow 3 * ns_l49x_bz h xt B3 (vector[u; eta])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`xt:real`; `u:real`] NS_T46L49X_TU_FACTS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `X = (exp(&3) * xt) * exp(--u)` THEN
  (* the three identities at u *)
  MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `xt:real`; `rho:real`;
                `B1:real^2->real^1`; `W1:real^2->bool`; `eta:real`] NS_T46L49X_IDG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o SPEC `u:real`)] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `xt:real`; `rho:real`;
                `B2:real^2->real^1`; `W2:real^2->bool`; `eta:real`] NS_T46L49X_IDK) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `xt:real`;
                `B2:real^2->real^1`; `W2:real^2->bool`; `B3:real^2->real^1`;
                `W3:real^2->bool`; `eta:real`] NS_T46L49X_IDN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o SPEC `u:real`)] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  UNDISCH_TAC `!t. (phi:real->real) t = ns_l49_fo rho (log(t / xt))` THEN
  DISCH_THEN(K ALL_TAC) THEN
  (* the profile at X *)
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_l49x_cset]) THEN
  SUBGOAL_THEN `ns_pv (Fp:real^2->real^1) X eta =
                ns_l49x_fe kap h Hs (\x. &1) X eta * phi X` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if can (term_match [] `!X eta. X1 <= X /\ abs eta <= &1
         ==> ns_pv (Fp:real^2->real^1) X eta = ns_l49x_fe kap h Hs phi X eta /\ P X eta`)
         (concl th) then REWRITE_TAC[MATCH_MP th (CONJ (ASSUME `exp(&1 / &2) * xt <= X`)
                                                       (ASSUME `abs eta <= &1`))]
         else failwith "no") THEN
    MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `phi:real->real`;
                  `phi1:real->real`; `phi2:real->real`; `X:real`; `eta:real`]
      NS_T46L49X_FE_PHI_SPLIT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`; `phi:real->real`;
                `phi1:real->real`; `phi2:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `exp(&1 / &2) * xt`;
                `exp(&3) * xt`; `X:real`; `eta:real`] NS_T46L49X_CSET_PTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_pv (Fp:real^2->real^1) X eta` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ASSUME `!t. &1 / &2 <= (phi:real->real) t /\ phi t <= &1`) THEN
    DISCH_THEN(MP_TAC o SPEC `X:real`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ns_pv (Fp:real^2->real^1) X eta = ns_l49x_fe kap h Hs (\x. &1) X eta * phi X` THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(SPECL [`h:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                `X:real`; `eta:real`] NS_T46L49X_T0_EXT_FORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> if can (term_match [] `!X eta. X1 <= X /\ abs eta <= &1
         ==> ns_pv (U:real^2->real^1) X eta = &0 /\ P X eta`) (concl th)
         then MP_TAC(MATCH_MP th (CONJ (ASSUME `exp(&1 / &2) * xt <= X`)
                                       (ASSUME `abs eta <= &1`)))
         else failwith "no") THEN SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)))] THEN
  (* phi1 at X *)
  MP_TAC(SPECL [`rho:real`; `xt:real`; `u:real`] NS_T46L49X_TPHI_FLAT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `X * (phi1:real->real) X = ns_bp_flatw (&4) u * inv(u pow 3) * ns_l49x_pp rho u`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if can (term_match [] `!t. &0 < t ==> (phi1:real->real) t = r t`)
       (concl th) then REWRITE_TAC[MATCH_MP th (ASSUME `&0 < X`)] else failwith "no") THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> can (term_match []
      `rho / &2 * ns_l49x_sig1 s = r`) (concl th))) THEN
    UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49x_bth; ns_l49x_bz; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_profH; ns_profE] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46L49X_LH_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * X) /\ sqrt(&2 * X) pow 2 = &2 * X` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN UNDISCH_TAC `&0 < X` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN UNDISCH_TAC `&0 < X` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `X * (phi1:real->real) X = ns_bp_flatw (&4) u * inv(u pow 3) * ns_l49x_pp rho u` THEN
  UNDISCH_TAC `ns_l49x_G h (Fp:real^2->real^1) X eta -
               &4 * ns_Lh h eta * X pow 2 * ns_l49x_fe kap h Hs (\x. &1) X eta * phi1 X =
               inv(&2) * ns_bp_flatw (&4) u * drop((B1:real^2->real^1)(vector[u; eta]))` THEN
  UNDISCH_TAC `ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta =
               (&2 * eta) * (inv(&2) * ns_bp_flatw (&4) u * u pow 3 *
                             drop((B3:real^2->real^1)(vector[u; eta])))` THEN
  UNDISCH_TAC `&0 < ns_pv (Fp:real^2->real^1) X eta` THEN
  UNDISCH_TAC `&0 < ns_Lh h eta` THEN UNDISCH_TAC `&0 < X` THEN
  UNDISCH_TAC `&0 < sqrt(&2 * X)` THEN UNDISCH_TAC `~(u = &0)` THEN
  SPEC_TAC(`ns_l49x_G h (Fp:real^2->real^1) X eta`, `gg:real`) THEN
  SPEC_TAC(`ns_l49x_N h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta`, `nn:real`) THEN
  SPEC_TAC(`ns_pv (Fp:real^2->real^1) X eta`, `fv:real`) THEN
  SPEC_TAC(`sqrt(&2 * X)`, `s:real`) THEN
  REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Prop A.10: the setup on the collar from the exterior hypotheses.          *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_PHI_FACTS = prove
 (`!rho xt phi1. &0 < rho /\ rho <= &1 / &2 /\ &0 < xt /\
     (!t. &0 < t ==> phi1 t = rho / &2 * ns_l49x_sig1 ((log(t / xt) - &1) / &2) / t)
     ==> (!t. &0 < t ==> &0 <= phi1 t /\ t * phi1 t <= &32 * rho) /\
         (!t. &1 / &2 <= ns_l49_fo rho (log(t / xt)) /\ ns_l49_fo rho (log(t / xt)) <= &1 /\
              &1 - rho <= ns_l49_fo rho (log(t / xt))) /\
         (!t. &0 < t /\ t < exp(&3) * xt ==> ns_l49_fo rho (log(t / xt)) < &1) /\
         ns_l49_fo rho (log((exp(&3) * xt) / xt)) = &1 /\
         phi1 (exp(&3) * xt) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `log((exp(&3) * xt) / xt) = &3` ASSUME_TAC THENL
   [SUBGOAL_THEN `(exp(&3) * xt) / xt = exp(&3)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < xt` THEN CONV_TAC REAL_FIELD; REWRITE_TAC[LOG_EXP]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC `(log(t / xt) - &1) / &2` NS_T46L49X_SIG1_BOUND) THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      SUBGOAL_THEN `t * rho / &2 * ns_l49x_sig1 ((log(t / xt) - &1) / &2) / t =
                    rho / &2 * ns_l49x_sig1 ((log(t / xt) - &1) / &2)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      SUBGOAL_THEN `rho * ns_l49x_sig1 ((log(t / xt) - &1) / &2) <= rho * &64` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    GEN_TAC THEN MP_TAC(SPECL [`rho:real`; `log(t / xt)`] NS_T46L49X_FO_RANGE) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MP_TAC(SPECL [`rho:real`; `log(t / xt)`] NS_T46L49X_FO_RANGE) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `log((exp(&3) * xt) / xt)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[REAL_LE_REFL]] THEN
    MATCH_MP_TAC LOG_MONO_LT_IMP THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LT_RMUL THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_FO_ONE THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < exp(&3) * xt` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(&3 - &1) / &2 = &1` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[NS_T46L49X_SIG1_OUT; REAL_LE_REFL] THEN REAL_ARITH_TAC]);;

let NS_T46L49X_EXP_HALF_LE2 = prove
 (`exp(&1 / &2) <= &2`,
  MP_TAC(SPEC `&1 / &2` REAL_EXP_BOUND_LEMMA) THEN ANTS_TAC THENL
   [REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let NS_T46L49X_EXP3_LE32 = prove
 (`exp(&3) <= &32 * exp(&1 / &2)`,
  SUBGOAL_THEN `exp(&3) = exp(&1 / &2) pow 5 * exp(&1 / &2)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 pow 5` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_EXP_POS_LE; NS_T46L49X_EXP_HALF_LE2];
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REAL_ARITH_TAC]);;

let NS_T46L49X_A10_SETUP = prove
 (`!h Rstar xtail rho (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
    XR (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_l49_ext h Rstar xtail rho cinf Fo Uo /\
     ns_l49_edge_hyp h Rstar xtail cinf Fo Uo XR Fp U Pi
     ==> ?kap C1 (Hs:num->real->real) phi1 phi2 V.
           ns_l49x_cset h kap C1 Hs (\t. ns_l49_fo rho (log(t / (XR * xtail)))) phi1 phi2
                        V Fp U Pi (exp(&1 / &2) * (XR * xtail)) (exp(&3) * (XR * xtail)) /\
           &100 <= XR * xtail /\ &0 < rho /\ rho <= h / &100 /\
           (!t. &0 < t ==> phi1 t =
                           rho / &2 * ns_l49x_sig1 ((log(t / (XR * xtail)) - &1) / &2) / t) /\
           (!t. &0 < t ==> t * phi1 t <= &32 * rho) /\
           (!t. &1 - rho <= ns_l49_fo rho (log(t / (XR * xtail)))) /\
           (!t. &0 < t /\ t < exp(&3) * (XR * xtail)
                ==> ns_l49_fo rho (log(t / (XR * xtail))) < &1) /\
           exp(&3) * (XR * xtail) <= &32 * (exp(&1 / &2) * (XR * xtail)) /\
           &128 * sqrt(&2) * kap * (exp(&1 / &2) * (XR * xtail)) rpow (--(&1 / &2 + h)) <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49_ext; ns_l49_edge_hyp] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> STRIP_ASSUME_TAC th THEN LABEL_TAC "ext" th)
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_THEN `V:real^2->bool`
      STRIP_ASSUME_TAC) STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `Rstar <= XR`) o SPEC `XR:real` o check (fun th ->
    can (term_match [] `!XR. Rstar <= XR ==> P XR`) (concl th))) THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_T46L49X_HEAT_FACTS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Hs:num->real->real` (X_CHOOSE_THEN `C1:real` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `xt = XR * xtail` THEN
  SUBGOAL_THEN `&0 < xt` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `kap = cinf(XR:real) / sqrt(&2)` THEN
  SUBGOAL_THEN `&0 < kap` ASSUME_TAC THENL
   [EXPAND_TAC "kap" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`rho:real`; `xt:real`] NS_T46L49X_PHIO_DERIVS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `phi1:real->real` (X_CHOOSE_THEN `phi2:real->real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`rho:real`; `xt:real`; `phi1:real->real`] NS_T46L49X_PHI_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`kap:real`; `C1:real`; `Hs:num->real->real`; `phi1:real->real`;
                        `phi2:real->real`; `V:real^2->bool`] THEN
  (* constants *)
  SUBGOAL_THEN `&1 <= exp(&1 / &2) /\ exp(&1 / &2) < exp(&3)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46L49X_EXP_HALF_GE1; REAL_EXP_MONO_LT] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `xt <= exp(&1 / &2) * xt /\ &100 <= exp(&1 / &2) * xt /\
                exp(&1 / &2) * xt < exp(&3) * xt /\ &1 <= exp(&3) * xt` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (e - &1) * x ==> x <= e * x`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `xt:real` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= (e - &1) * x ==> x <= e * x`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&1 / &2) * xt` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `xt:real` THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC(REAL_ARITH `&0 <= (e - &1) * x ==> x <= e * x`) THEN
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  (* U vanishes beyond xt and moments *)
  SUBGOAL_THEN `!X eta. xt <= X /\ abs eta <= &1 ==> ns_pv (U:real^2->real^1) X eta = &0`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `xt:real`]
    NS_T46L49X_EXT_ZERO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  (* the explicit profile with the terminal factor *)
  MP_TAC(SPECL [`h:real`; `rho:real`; `cinf(XR:real):real`; `xt:real`; `Hs:num->real->real`;
                `(Fo:real->real^2->real^1) XR`; `Fp:real^2->real^1`] NS_T46L49X_EXT_FE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`;
                `\t. ns_l49_fo rho (log(t / xt))`; `phi1:real->real`; `phi2:real->real`;
                `Fp:real^2->real^1`; `V:real^2->bool`; `exp(&1 / &2) * xt`]
    NS_T46L49X_FE_AGREE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_T46L49X_PHIO_SMOOTH] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  (* the pure heat profile beyond Xb *)
  ABBREV_TAC `Xb = exp(&3) * xt` THEN
  SUBGOAL_THEN `!X eta. Xb <= X /\ abs eta <= &1
                        ==> ns_pv (Fp:real^2->real^1) X eta =
                            ns_l49x_fe kap h Hs (\x. &1) X eta` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `exp(&1 / &2) * xt <= X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_l49x_fe] THEN
    SUBGOAL_THEN `ns_l49_fo rho (log(X / xt)) = &1` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC NS_T46L49X_FO_ONE THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log(exp(&3))` THEN CONJ_TAC THENL
     [REWRITE_TAC[LOG_EXP; REAL_LE_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`kap:real`; `h:real`; `Hs:num->real->real`; `\x:real. &1`; `\x:real. &0`;
                `\x:real. &0`; `Fp:real^2->real^1`; `V:real^2->bool`; `Xb:real`]
    NS_T46L49X_FE_AGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN CONJ_TAC THENL
     [REWRITE_TAC[o_DEF; SMOOTH_MAP_ON_CONST]; ASM_REAL_ARITH_TAC];
    DISCH_TAC] THEN
  SUBGOAL_THEN `!X eta. Xb <= X /\ abs eta <= &1 ==> ns_pv (U:real^2->real^1) X eta = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match [] `!X eta. xt <= X /\ abs eta <= &1
                                  ==> ns_pv (U:real^2->real^1) X eta = &0`) (concl th))) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `cinf(XR:real):real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Hs:num->real->real`; `Xb:real`; `C1:real`]
    NS_T46L49X_G_ZERO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `Pi:real^2->real^1`; `Hs:num->real->real`; `Xb:real`; `C1:real`]
    NS_T46L49X_K_ZERO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `Hs:num->real->real`; `Xb:real`;
                `C1:real`] NS_T46L49X_N_ZERO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  (* the amplitude bound *)
  SUBGOAL_THEN `&128 * sqrt(&2) * kap * (exp(&1 / &2) * xt) rpow (--(&1 / &2 + h)) <= &1`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `sqrt(&2) * kap = cinf(XR:real)` ASSUME_TAC THENL
     [EXPAND_TAC "kap" THEN MATCH_MP_TAC REAL_DIV_LMUL THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(exp(&1 / &2) * xt) rpow (--(&1 / &2 + h)) <= xt rpow (--(&1 / &2 + h))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_RPOW_NEG_ANTI THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `cinf(XR:real) * (exp(&1 / &2) * xt) rpow (--(&1 / &2 + h)) <= rho * h`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `cinf(XR:real) * xt rpow (--(&1 / &2 + h))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `rho * h <= &1 / &1000000` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(h / &100) * h` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &100 / &100) * (&1 / &100)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
        CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    UNDISCH_TAC `rho * h <= &1 / &1000000` THEN
    UNDISCH_TAC `cinf(XR:real) * (exp(&1 / &2) * xt) rpow (--(&1 / &2 + h)) <= rho * h` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `sqrt(&2) * kap = cinf(XR:real)`)) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. &0 < t ==> &0 <= (phi1:real->real) t` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. &1 / &2 <= ns_l49_fo rho (log(t / xt)) /\ ns_l49_fo rho (log(t / xt)) <= &1`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. &1 - rho <= ns_l49_fo rho (log(t / xt))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. &0 < t ==> t * (phi1:real->real) t <= &32 * rho` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. exp(&1 / &2) * xt <= X /\ abs eta <= &1
            ==> ns_pv (Fp:real^2->real^1) X eta =
                ns_l49x_fe kap h Hs (\t. ns_l49_fo rho (log(t / xt))) X eta /\
                ns_pX Fp X eta =
                ns_l49x_fex kap h Hs (\t. ns_l49_fo rho (log(t / xt))) phi1 X eta /\
                ns_peta Fp X eta =
                ns_l49x_feeta kap h Hs (\t. ns_l49_fo rho (log(t / xt))) X eta /\
                ns_pX (partial_derivative 1 Fp) X eta =
                ns_l49x_fexx kap h Hs (\t. ns_l49_fo rho (log(t / xt))) phi1 phi2 X eta`
  ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. exp(&1 / &2) * xt <= X /\ abs eta <= &1
            ==> ns_pv (U:real^2->real^1) X eta = &0 /\ ns_pX U X eta = &0 /\
                ns_momM U X eta = &0 /\ ns_momJ (Fp:real^2->real^1) U X eta = &0 /\
                ns_bp_deta (ns_momM U) X eta = &0 /\ ns_bp_deta (ns_momJ Fp U) X eta = &0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `xt <= X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. &0 <= X /\ abs eta <= &1
                        ==> ns_pX (Pi:real^2->real^1) X eta = ns_pv (Fp:real^2->real^1) X eta pow 2`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!eta. abs eta <= &1
                      ==> ns_l49x_G h (Fp:real^2->real^1) Xb eta = &0 /\
                          ns_l49x_K h Fp (Pi:real^2->real^1) Xb eta = &0 /\
                          ns_l49x_N h Fp (U:real^2->real^1) Pi Xb eta = &0`
  ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `Xb <= &32 * (exp(&1 / &2) * xt)` ASSUME_TAC THENL
   [EXPAND_TAC "Xb" THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[NS_T46L49X_EXP3_LE32] THEN UNDISCH_TAC `&0 < xt` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49x_cset] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Prop A.10 (A.51): pointwise (weighted) jet bounds.  ns_l49x_wjb m s f A   *)
(* bounds all iterated partials of order <= m at x IN s by A(x); the        *)
(* Leibniz bound for products is that of NS_JET_BOUND_MUL (ns_jet_bounds),  *)
(* with the same proof, pointwise.                                           *)
(* ------------------------------------------------------------------------- *)

let ns_l49x_wjb = new_definition
 `ns_l49x_wjb m (s:real^M->bool) (f:real^M->real^N) (A:real^M->real) <=>
    !l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m /\ x IN s
          ==> norm(iterated_partial l f x) <= A x`;;

let NS_T46L49X_WJB_MONO = prove
 (`!m n s (f:real^M->real^N) A B.
      ns_l49x_wjb m s f A /\ n <= m /\ (!x. x IN s ==> A x <= B x)
      ==> ns_l49x_wjb n s f B`,
  REWRITE_TAC[ns_l49x_wjb] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(A:real^M->real) x` THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let NS_T46L49X_WJB_EQ_OPEN = prove
 (`!m s (f:real^M->real^N) g A.
      open s /\ (!x. x IN s ==> f x = g x) /\ ns_l49x_wjb m s f A
      ==> ns_l49x_wjb m s g A`,
  REWRITE_TAC[ns_l49x_wjb] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `iterated_partial l (g:real^M->real^N) x = iterated_partial l f x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_T46L49X_WJB_0 = prove
 (`!s (f:real^M->real^N) A.
      ns_l49x_wjb 0 s f A <=> !x. x IN s ==> norm(f x) <= A x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49x_wjb; LE; LENGTH_EQ_NIL] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `x:real^M`]) THEN
    ASM_REWRITE_TAC[ALL; iterated_partial];
    ASM_SIMP_TAC[ALL; iterated_partial]]);;

let NS_T46L49X_WJB_SUC = prove
 (`!m s (f:real^M->real^N) A.
      ns_l49x_wjb (SUC m) s f A <=>
      (!x. x IN s ==> norm(f x) <= A x) /\
      (!i. 1 <= i /\ i <= dimindex(:M) ==> ns_l49x_wjb m s (partial_derivative i f) A)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[ns_l49x_wjb] THEN DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `x:real^M`]) THEN
      ASM_REWRITE_TAC[ALL; LENGTH; iterated_partial; LE_0];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN
      ASM_ARITH_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d")) THEN
    REWRITE_TAC[ns_l49x_wjb] THEN
    MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN
    DISJ_CASES_THEN MP_TAC (SPEC `l:num list` NS_JET_LIST_CASES_SNOC) THENL
     [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[iterated_partial] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `l':num list`
        (X_CHOOSE_THEN `i:num` SUBST1_TAC)) THEN
      REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH;
                  NS_JET_ITERATED_PARTIAL_SNOC] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `ns_l49x_wjb m s (partial_derivative i (f:real^M->real^N)) A`
      MP_TAC THENL
       [USE_THEN "d" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ns_l49x_wjb] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let NS_T46L49X_WJB_SUC_IMP = prove
 (`!m s (f:real^M->real^N) A.
      ns_l49x_wjb (SUC m) s f A ==> ns_l49x_wjb m s f A`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49X_WJB_MONO THEN
  MAP_EVERY EXISTS_TAC [`SUC m`; `A:real^M->real`] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN ARITH_TAC);;

let NS_T46L49X_WJB_ADD = prove
 (`!m s (f:real^M->real^N) g A B.
    open s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_l49x_wjb m s f A /\ ns_l49x_wjb m s g B
    ==> ns_l49x_wjb m s (\x. f x + g x) (\x. A x + B x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49x_wjb] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (\x. (f:real^M->real^N) x + g x) x =
    iterated_partial l f x + iterated_partial l g x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `f:real^M->real^N`;
                   `g:real^M->real^N`] NS_JET_ITERATED_PARTIAL_ADD) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:real^N) <= A /\ norm(b:real^N) <= B ==> norm(a + b) <= A + B`) THEN
    ASM_SIMP_TAC[]]);;

let NS_T46L49X_WJB_MUL = prove
 (`!m s (f:real^M->real^1) (g:real^M->real^N) A B.
    open s /\ smooth_map_on s f /\ smooth_map_on s g /\
    (!x. x IN s ==> &0 <= A x /\ &0 <= B x) /\
    ns_l49x_wjb m s f A /\ ns_l49x_wjb m s g B
    ==> ns_l49x_wjb m s (\x. drop(f x) % g x) (\x. &2 pow m * A x * B x)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[NS_T46L49X_WJB_0; real_pow; REAL_MUL_LID] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE; GSYM NORM_1] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH") THEN
  MAP_EVERY X_GEN_TAC
   [`s:real^M->bool`; `f:real^M->real^1`; `g:real^M->real^N`;
    `A:real^M->real`; `B:real^M->real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_l49x_wjb m s (f:real^M->real^1) A /\
    ns_l49x_wjb m s (g:real^M->real^N) B`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46L49X_WJB_SUC_IMP]; ALL_TAC] THEN
  UNDISCH_TAC `ns_l49x_wjb (SUC m) s (g:real^M->real^N) B` THEN
  UNDISCH_TAC `ns_l49x_wjb (SUC m) s (f:real^M->real^1) A` THEN
  REWRITE_TAC[NS_T46L49X_WJB_SUC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f0") (LABEL_TAC "f1")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0") (LABEL_TAC "g1")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `norm((f:real^M->real^1) x) <= A x /\ norm((g:real^M->real^N) x) <= B x /\
      &0 <= (A:real^M->real) x /\ &0 <= (B:real^M->real) x`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
    MATCH_MP_TAC NS_JET_MUL_ARITH0 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46L49X_WJB_EQ_OPEN THEN
  EXISTS_TAC
   `\x. drop((f:real^M->real^1) x) % partial_derivative i (g:real^M->real^N) x +
        drop(partial_derivative i f x) % g x` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_JET_PARTIAL_MUL_OPEN THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_WJB_MONO THEN
  EXISTS_TAC `m:num` THEN
  EXISTS_TAC `\x:real^M. &2 pow m * A x * B x + &2 pow m * A x * B x` THEN
  REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[real_pow] THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_WJB_ADD THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_MUL_DROP_OPEN; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE;
               ETA_AX] THEN
  CONJ_TAC THEN USE_THEN "IH" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Prop A.10 (A.51): weighted jet classes on the open collar region         *)
(* ns_l49x_rr Xb, where u = log(Xb / X) lies in (0,1).  ns_l49x_wc n s ww   *)
(* vv f: f smooth on s, all partials of order <= n bounded by C ww vv^k.    *)
(* ------------------------------------------------------------------------- *)

let ns_l49x_rr = new_definition
 `ns_l49x_rr Xb = {w:real^2 | Xb * exp(--(&1)) < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}`;;

let ns_l49x_wc = new_definition
 `ns_l49x_wc n (s:real^M->bool) (ww:real^M->real) (vv:real^M->real) (f:real^M->real^N) <=>
    smooth_map_on s f /\
    ?C k. &0 <= C /\ ns_l49x_wjb n s f (\x. C * ww x * vv x pow k)`;;

let NS_T46L49X_RR_OPEN = prove
 (`!Xb. open(ns_l49x_rr Xb)`,
  GEN_TAC THEN REWRITE_TAC[ns_l49x_rr] THEN
  SUBGOAL_THEN
   `{w:real^2 | Xb * exp(--(&1)) < w$1 /\ w$1 < Xb /\ abs(w$2) < &1} =
    {w | w$1 > Xb * exp(--(&1))} INTER {w | w$1 < Xb} INTER
    {w | w$2 > -- &1} INTER {w | w$2 < &1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_T46L49X_RR_PROPS = prove
 (`!Xb (w:real^2). &0 < Xb /\ w IN ns_l49x_rr Xb
          ==> &0 < w$1 /\ w$1 < Xb /\ &0 < log(Xb / w$1) /\ log(Xb / w$1) < &1 /\
              &1 <= inv(log(Xb / w$1)) /\ abs(w$2) < &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49x_rr; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (w:real^2)$1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `Xb * exp(--(&1))` THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(Xb / (w:real^2)$1)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `Xb < exp(&1) * (w:real^2)$1` ASSUME_TAC THENL
   [SUBGOAL_THEN `Xb = exp(&1) * (Xb * exp(--(&1)))` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ARITH `e * (x * f) = x * (e * f)`; GSYM REAL_EXP_ADD] THEN
      REWRITE_TAC[REAL_ARITH `&1 + --(&1) = &0`; REAL_EXP_0; REAL_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(Xb / (w:real^2)$1) < &1` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LT_IMP THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REAL_ARITH_TAC);;

(* Partials of a function of the first coordinate only.                     *)
let NS_T46L49X_LINE1_PD = prove
 (`!(g:real->real) g' (x:real^2).
     (g has_real_derivative g') (atreal (x$1))
     ==> partial_derivative 1 (\w:real^2. lift(g(w$1))) x = lift g' /\
         partial_derivative 2 (\w:real^2. lift(g(w$1))) x = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `((\w:real^2. lift(g(w$1))) has_derivative (\v:real^2. g' % lift(v$1))) (at x)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\w:real^2. lift(g(w$1))) = (lift o g o drop) o (\w:real^2. lift(w$1))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    SUBGOAL_THEN `(\v:real^2. g' % lift(v$1)) = (\y:real^1. g' % y) o (\w:real^2. lift(w$1))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_LIFT_COMPONENT];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE th]) THEN
  BETA_TAC THEN SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; REAL_MUL_RID; REAL_MUL_RZERO; LIFT_NUM]);;

let NS_T46L49X_WEIGHT_LE = prove
 (`!C D w v k m. &0 <= C /\ C <= D /\ &0 <= w /\ &1 <= v /\ k <= m
                 ==> C * w * v pow k <= D * w * v pow m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]]);;

let NS_T46L49X_JB_WJB = prove
 (`!m s (f:real^M->real^N) A. ns_jet_bound m s f A <=> ns_l49x_wjb m s f (\x. A)`,
  REWRITE_TAC[ns_jet_bound; ns_l49x_wjb]);;

let NS_T46L49X_WC_EQ = prove
 (`!n s ww vv (f:real^M->real^N) g.
     open s /\ (!x. x IN s ==> f x = g x) /\ ns_l49x_wc n s ww vv f
     ==> ns_l49x_wc n s ww vv g`,
  REWRITE_TAC[ns_l49x_wc] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `f:real^M->real^N` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`C:real`; `k:num`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L49X_WJB_EQ_OPEN THEN EXISTS_TAC `f:real^M->real^N` THEN
    ASM_REWRITE_TAC[]]);;

let NS_T46L49X_WC_MUL = prove
 (`!n s ww1 ww2 ww3 vv (f:real^M->real^1) (g:real^M->real^1).
     open s /\
     (!x. x IN s ==> &0 <= ww1 x /\ &0 <= ww2 x /\ &1 <= vv x /\ ww1 x * ww2 x = ww3 x) /\
     ns_l49x_wc n s ww1 vv f /\ ns_l49x_wc n s ww2 vv g
     ==> ns_l49x_wc n s ww3 vv (\x. lift(drop(f x) * drop(g x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49x_wc] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`&2 pow n * C * C'`; `k + k':num`] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^M. lift(drop(f x) * drop(g x))) = (\x. drop(f x) % g x)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; LIFT_CMUL; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_WJB_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `\x:real^M. &2 pow n * (C * ww1 x * vv x pow k) * (C' * ww2 x * vv x pow k')`] THEN
  REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`n:num`; `s:real^M->bool`; `f:real^M->real^1`; `g:real^M->real^1`;
                   `\x:real^M. C * ww1 x * vv x pow k`; `\x:real^M. C' * ww2 x * vv x pow k'`]
                  NS_T46L49X_WJB_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[REAL_POW_ADD] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING]);;

let NS_T46L49X_WC_SUC = prove
 (`!n s ww vv (f:real^2->real^N).
     open s /\ (!x. x IN s ==> &0 <= ww x /\ &1 <= vv x) /\
     ns_l49x_wc 0 s ww vv f /\
     ns_l49x_wc n s ww vv (partial_derivative 1 f) /\
     ns_l49x_wc n s ww vv (partial_derivative 2 f)
     ==> ns_l49x_wc (SUC n) s ww vv f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49x_wc] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`C + C' + C'':real`; `k + k' + k'':num`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_T46L49X_WJB_SUC; DIMINDEX_2] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    UNDISCH_TAC `ns_l49x_wjb 0 s (f:real^2->real^N) (\x. C * ww x * vv x pow k)` THEN
    REWRITE_TAC[NS_T46L49X_WJB_0] THEN DISCH_THEN(MP_TAC o SPEC `x:real^2`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC NS_T46L49X_WEIGHT_LE THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; FIRST_X_ASSUM SUBST_ALL_TAC; FIRST_X_ASSUM SUBST_ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_WJB_MONO THENL
   [MAP_EVERY EXISTS_TAC [`n:num`; `\x:real^2. C' * ww x * vv x pow k'`];
    MAP_EVERY EXISTS_TAC [`n:num`; `\x:real^2. C'' * ww x * vv x pow k''`]] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46L49X_WEIGHT_LE THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN ARITH_TAC);;

let NS_T46L49X_WC_UNIF = prove
 (`!n s vv (f:real^M->real^N) v kk.
     open s /\ open v /\ smooth_map_on v f /\ compact kk /\ kk SUBSET v /\ s SUBSET kk
     ==> ns_l49x_wc n s (\x. &1) vv f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49x_wc] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `v:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `f:real^M->real^N`; `v:real^M->bool`; `kk:real^M->bool`;
                 `s:real^M->bool`] NS_T46L49X_JET_BOUND_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`A:real`; `0`] THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_RID; GSYM NS_T46L49X_JB_WJB]);;

let NS_T46L49X_WC_ZERO = prove
 (`!n s ww vv. ns_l49x_wc n (s:real^M->bool) ww vv (\x. vec 0:real^N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49x_wc; SMOOTH_MAP_ON_CONST] THEN
  MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
  REWRITE_TAC[REAL_LE_REFL; REAL_MUL_LZERO] THEN
  MP_TAC(ISPECL [`n:num`; `s:real^M->bool`; `vec 0:real^N`] NS_T46L49X_JET_BOUND_CONST) THEN
  REWRITE_TAC[NORM_0; NS_T46L49X_JB_WJB]);;

let NS_T46L49X_WC_VEC2 = prove
 (`!n s ww vv (f1:real^M->real^1) f2.
     open s /\ (!x. x IN s ==> &0 <= ww x /\ &1 <= vv x) /\
     ns_l49x_wc n s ww vv f1 /\ ns_l49x_wc n s ww vv f2
     ==> ns_l49x_wc n s ww vv (\x. vector[drop(f1 x); drop(f2 x)]:real^2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49x_wc] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`&2 pow n * (C + C')`; `k + k':num`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^M. vector[drop(f1 x); drop(f2 x)]:real^2) =
    (\x. (\x. drop(f1 x) % basis 1) x + (\x. drop(f2 x) % basis 2) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:real^2. ns_l49x_wjb n (s:real^M->bool) (\x. c) (\x. norm c)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NS_T46L49X_JB_WJB; NS_T46L49X_JET_BOUND_CONST]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_WJB_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `\x:real^M. (\x. &2 pow n * (C * ww x * vv x pow k) * norm(basis 1:real^2)) x +
                         (\x. &2 pow n * (C' * ww x * vv x pow k') * norm(basis 2:real^2)) x`] THEN
  REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_WJB_ADD THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST];
      MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST];
      MATCH_MP_TAC NS_T46L49X_WJB_MUL THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
      X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[NORM_POS_LE] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46L49X_WJB_MUL THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
      X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[NORM_POS_LE] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(basis 1:real^2) = &1 /\ norm(basis 2:real^2) = &1` STRIP_ASSUME_TAC THENL
   [SIMP_TAC[NORM_BASIS; DIMINDEX_2; ARITH]; ALL_TAC] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RID] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_ADD_LDISTRIB; GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= C * w * v /\ b <= C' * w * v ==> a + b <= (C + C') * w * v`) THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_T46L49X_WEIGHT_LE THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Prop A.10 (A.51): the base functions of the collar jets.  With           *)
(* u = log(Xb / X): inv u (weight 1) and E = exp(-4/u^2) (weight E), both    *)
(* in every class, with vv = inv u.                                          *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_SL_INV = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> ~(f x = &0))
     ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46L49X_DINVU = prove
 (`!Xb X. &0 < X /\ X < Xb
     ==> ((\x. inv(log(Xb / x))) has_real_derivative
          (inv(log(Xb / X)) pow 2 * inv X)) (atreal X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Xb` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(Xb / X)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `~(X = &0) /\ ~(log(Xb / X) = &0) /\ &0 < Xb / X /\ ~(Xb = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(DISCH_ALL(REAL_DIFF_CONV
    `((\x. inv(log(Xb / x))) has_real_derivative f) (atreal X)`)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~(X = &0)` THEN UNDISCH_TAC `~(log(Xb / X) = &0)` THEN
  UNDISCH_TAC `~(Xb = &0)` THEN CONV_TAC REAL_FIELD);;

let NS_T46L49X_DEU = prove
 (`!Xb X. &0 < X /\ X < Xb
     ==> ((\x. exp(--(&4 / log(Xb / x) pow 2))) has_real_derivative
          (--(&8) * exp(--(&4 / log(Xb / X) pow 2)) * inv(log(Xb / X)) pow 3 * inv X))
         (atreal X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Xb` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(Xb / X)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `~(X = &0) /\ ~(log(Xb / X) = &0) /\ ~(log(Xb / X) pow 2 = &0) /\
                &0 < Xb / X /\ ~(Xb = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(DISCH_ALL(REAL_DIFF_CONV
    `((\x. exp(--(&4 / log(Xb / x) pow 2))) has_real_derivative f) (atreal X)`)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  UNDISCH_TAC `~(X = &0)` THEN UNDISCH_TAC `~(log(Xb / X) = &0)` THEN
  UNDISCH_TAC `~(Xb = &0)` THEN CONV_TAC REAL_FIELD);;

(* Smoothness of the basic maps on the region and on the right half plane. *)
let NS_T46L49X_OPEN_RHP = prove
 (`open {w:real^2 | &0 < w$1}`,
  REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]);;

let NS_T46L49X_SL_U = prove
 (`!Xb. &0 < Xb ==> smooth_map_on {w:real^2 | &0 < w$1} (\w. lift(log(Xb / w$1)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49X_SL_LOG THEN
  REWRITE_TAC[NS_T46L49X_OPEN_RHP; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
    REWRITE_TAC[NS_T46L49X_OPEN_RHP; IN_ELIM_THM; NS_T46L49X_SL_CONST] THEN
    SIMP_TAC[NS_T46L49X_SL_COORD; NS_T46L49X_OPEN_RHP] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LT_DIV]]);;

let NS_T46L49X_RR_SUB_RHP = prove
 (`!Xb. &0 < Xb ==> ns_l49x_rr Xb SUBSET {w:real^2 | &0 < w$1}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Xb:real`; `w:real^2`] NS_T46L49X_RR_PROPS) THEN ASM_SIMP_TAC[]);;

let NS_T46L49X_CSTRIP_SUB_RHP = prove
 (`!Xb. &0 < Xb ==> ns_bp_cstrip (Xb * exp(--(&1))) Xb SUBSET {w:real^2 | &0 < w$1}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `Xb * exp(--(&1))` THEN ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]);;

let NS_T46L49X_RR_SUB_CSTRIP = prove
 (`!Xb. ns_l49x_rr Xb SUBSET ns_bp_cstrip (Xb * exp(--(&1))) Xb`,
  REWRITE_TAC[SUBSET; ns_l49x_rr; ns_bp_cstrip; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

(* Uniform jets on the region from smoothness near its closure.             *)
let NS_T46L49X_WC_UNIF_RR = prove
 (`!Xb vv (f:real^2->real^N) v n.
     open v /\ ns_bp_cstrip (Xb * exp(--(&1))) Xb SUBSET v /\ smooth_map_on v f
     ==> ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) vv f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49X_WC_UNIF THEN
  MAP_EVERY EXISTS_TAC [`v:real^2->bool`; `ns_bp_cstrip (Xb * exp(--(&1))) Xb`] THEN
  ASM_REWRITE_TAC[NS_T46L49X_RR_OPEN; NS_T46L49X_CSTRIP_COMPACT; NS_T46L49X_RR_SUB_CSTRIP]);;

let NS_T46L49X_WC_UNIF_RHP = prove
 (`!Xb vv (f:real^2->real^N) n.
     &0 < Xb /\ smooth_map_on {w:real^2 | &0 < w$1} f
     ==> ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) vv f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49X_WC_UNIF_RR THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1}` THEN
  ASM_SIMP_TAC[NS_T46L49X_OPEN_RHP; NS_T46L49X_CSTRIP_SUB_RHP]);;

(* The weights on the region.                                               *)
let NS_T46L49X_RR_WEIGHTS = prove
 (`!Xb. &0 < Xb
        ==> !x. x IN ns_l49x_rr Xb
                ==> &0 <= &1 /\ &1 <= inv(log(Xb / x$1)) /\
                    &0 <= exp(--(&4 / log(Xb / x$1) pow 2)) /\
                    &1 * &1 = &1 /\
                    exp(--(&4 / log(Xb / x$1) pow 2)) * &1 = exp(--(&4 / log(Xb / x$1) pow 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POS; REAL_MUL_RID; REAL_EXP_POS_LE] THEN
  MP_TAC(SPECL [`Xb:real`; `x:real^2`] NS_T46L49X_RR_PROPS) THEN ASM_SIMP_TAC[]);;

let NS_T46L49X_WC_MUL1 = prove
 (`!Xb n (f:real^2->real^1) g.
     &0 < Xb /\
     ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1))) f /\
     ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1))) g
     ==> ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                    (\x. lift(drop(f x) * drop(g x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49X_WC_MUL THEN
  MAP_EVERY EXISTS_TAC [`\x:real^2. &1`; `\x:real^2. &1`] THEN
  ASM_SIMP_TAC[NS_T46L49X_RR_OPEN; NS_T46L49X_RR_WEIGHTS; REAL_POS; REAL_MUL_LID; REAL_MUL_RID]);;

let NS_T46L49X_WC_MULE = prove
 (`!Xb n (f:real^2->real^1) g.
     &0 < Xb /\
     ns_l49x_wc n (ns_l49x_rr Xb) (\x. exp(--(&4 / log(Xb / x$1) pow 2)))
                (\x. inv(log(Xb / x$1))) f /\
     ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1))) g
     ==> ns_l49x_wc n (ns_l49x_rr Xb) (\x. exp(--(&4 / log(Xb / x$1) pow 2)))
                    (\x. inv(log(Xb / x$1)))
                    (\x. lift(drop(f x) * drop(g x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49X_WC_MUL THEN
  MAP_EVERY EXISTS_TAC [`\x:real^2. exp(--(&4 / log(Xb / x$1) pow 2))`; `\x:real^2. &1`] THEN
  ASM_SIMP_TAC[NS_T46L49X_RR_OPEN; NS_T46L49X_RR_WEIGHTS; REAL_POS; REAL_MUL_LID; REAL_MUL_RID]);;

(* inv u and E = exp(-4/u^2) lie in every class on the region.               *)
let NS_T46L49X_WC_INVU = prove
 (`!Xb. &0 < Xb
        ==> !n. ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                           (\w. lift(inv(log(Xb / w$1))))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_l49x_rr Xb) (\w:real^2. lift(log(Xb / w$1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | &0 < w$1}` THEN
    ASM_SIMP_TAC[NS_T46L49X_RR_SUB_RHP; NS_T46L49X_SL_U];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_l49x_rr Xb) (\w:real^2. lift(inv(log(Xb / w$1))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_INV THEN ASM_REWRITE_TAC[NS_T46L49X_RR_OPEN] THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Xb:real`; `w:real^2`] NS_T46L49X_RR_PROPS) THEN ASM_SIMP_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc 0 (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\w:real^2. lift(inv(log(Xb / w$1))))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_l49x_wc; NS_T46L49X_WJB_0] THEN
    MAP_EVERY EXISTS_TAC [`&1`; `1`] THEN
    REWRITE_TAC[REAL_POS; REAL_POW_1; REAL_MUL_LID; NORM_LIFT] THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Xb:real`; `w:real^2`] NS_T46L49X_RR_PROPS) THEN ASM_SIMP_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\w:real^2. lift(inv(w$1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_WC_UNIF_RHP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L49X_SL_INV THEN REWRITE_TAC[NS_T46L49X_OPEN_RHP; IN_ELIM_THM] THEN
    SIMP_TAC[NS_T46L49X_SL_COORD; NS_T46L49X_OPEN_RHP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\x:real^2. lift((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(x$1)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Xb:real`; `n:num`;
                   `\x:real^2. lift(inv(log(Xb / x$1)) * inv(log(Xb / x$1)))`;
                   `\w:real^2. lift(inv(w$1))`] NS_T46L49X_WC_MUL1) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`Xb:real`; `n:num`; `\w:real^2. lift(inv(log(Xb / w$1)))`;
                   `\w:real^2. lift(inv(log(Xb / w$1)))`] NS_T46L49X_WC_MUL1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_WC_SUC THEN
  ASM_SIMP_TAC[NS_T46L49X_RR_OPEN; NS_T46L49X_RR_WEIGHTS; REAL_POS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_WC_EQ THEN
    EXISTS_TAC `\x:real^2. lift((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(x$1))`;
    MATCH_MP_TAC NS_T46L49X_WC_EQ THEN EXISTS_TAC `\x:real^2. vec 0:real^1`] THEN
  ASM_REWRITE_TAC[NS_T46L49X_RR_OPEN; NS_T46L49X_WC_ZERO] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Xb:real`; `w:real^2`] NS_T46L49X_RR_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. inv(log(Xb / x))`; `inv(log(Xb / (w:real^2)$1)) pow 2 * inv(w$1)`;
                 `w:real^2`] NS_T46L49X_LINE1_PD) THEN
  REWRITE_TAC[] THEN
  (ANTS_TAC THENL [MATCH_MP_TAC NS_T46L49X_DINVU THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  SIMP_TAC[REAL_POW_2]);;

let NS_T46L49X_WC_EU = prove
 (`!Xb. &0 < Xb
        ==> !n. ns_l49x_wc n (ns_l49x_rr Xb) (\x. exp(--(&4 / log(Xb / x$1) pow 2)))
                           (\x. inv(log(Xb / x$1)))
                           (\w. lift(exp(--(&4 / log(Xb / w$1) pow 2))))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_l49x_rr Xb) (\w:real^2. lift(log(Xb / w$1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | &0 < w$1}` THEN
    ASM_SIMP_TAC[NS_T46L49X_RR_SUB_RHP; NS_T46L49X_SL_U];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_l49x_rr Xb) (\w:real^2. lift(exp(--(&4 / log(Xb / w$1) pow 2))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_EXP THEN REWRITE_TAC[NS_T46L49X_RR_OPEN] THEN
    MATCH_MP_TAC NS_T46L49X_SL_NEG THEN REWRITE_TAC[NS_T46L49X_RR_OPEN] THEN
    MATCH_MP_TAC NS_T46L49X_SL_DIV THEN REWRITE_TAC[NS_T46L49X_RR_OPEN; NS_T46L49X_SL_CONST] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_SL_POW THEN ASM_REWRITE_TAC[NS_T46L49X_RR_OPEN];
      X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`Xb:real`; `w:real^2`] NS_T46L49X_RR_PROPS) THEN ASM_SIMP_TAC[] THEN
      STRIP_TAC THEN REWRITE_TAC[REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc 0 (ns_l49x_rr Xb) (\x. exp(--(&4 / log(Xb / x$1) pow 2)))
                  (\x. inv(log(Xb / x$1)))
                  (\w:real^2. lift(exp(--(&4 / log(Xb / w$1) pow 2))))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_l49x_wc; NS_T46L49X_WJB_0] THEN
    MAP_EVERY EXISTS_TAC [`&1`; `0`] THEN
    REWRITE_TAC[REAL_POS; real_pow; REAL_MUL_LID; REAL_MUL_RID; NORM_LIFT] THEN
    REWRITE_TAC[REAL_ABS_EXP; REAL_LE_REFL];
    ALL_TAC] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `Xb:real` NS_T46L49X_WC_INVU) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\w:real^2. lift(--(&8) * inv(w$1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_WC_UNIF_RHP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[NS_T46L49X_OPEN_RHP; NS_T46L49X_SL_CONST] THEN
    MATCH_MP_TAC NS_T46L49X_SL_INV THEN REWRITE_TAC[NS_T46L49X_OPEN_RHP; IN_ELIM_THM] THEN
    SIMP_TAC[NS_T46L49X_SL_COORD; NS_T46L49X_OPEN_RHP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\x:real^2. lift(inv(log(Xb / x$1)) * inv(log(Xb / x$1))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Xb:real`; `n:num`; `\w:real^2. lift(inv(log(Xb / w$1)))`;
                   `\w:real^2. lift(inv(log(Xb / w$1)))`] NS_T46L49X_WC_MUL1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\x:real^2. lift((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(log(Xb / x$1))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Xb:real`; `n:num`;
                   `\x:real^2. lift(inv(log(Xb / x$1)) * inv(log(Xb / x$1)))`;
                   `\w:real^2. lift(inv(log(Xb / w$1)))`] NS_T46L49X_WC_MUL1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\x:real^2. lift(((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(log(Xb / x$1))) *
                                   (--(&8) * inv(x$1))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Xb:real`; `n:num`;
                   `\x:real^2. lift((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(log(Xb / x$1)))`;
                   `\w:real^2. lift(--(&8) * inv(w$1))`] NS_T46L49X_WC_MUL1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. exp(--(&4 / log(Xb / x$1) pow 2)))
                  (\x. inv(log(Xb / x$1)))
                  (\x:real^2. lift(exp(--(&4 / log(Xb / x$1) pow 2)) *
                                   ((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(log(Xb / x$1))) *
                                   (--(&8) * inv(x$1))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Xb:real`; `n:num`;
                   `\w:real^2. lift(exp(--(&4 / log(Xb / w$1) pow 2)))`;
                   `\x:real^2. lift(((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(log(Xb / x$1))) *
                                    (--(&8) * inv(x$1)))`] NS_T46L49X_WC_MULE) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_WC_SUC THEN
  ASM_SIMP_TAC[NS_T46L49X_RR_OPEN; NS_T46L49X_RR_WEIGHTS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_WC_EQ THEN
    EXISTS_TAC `\x:real^2. lift(exp(--(&4 / log(Xb / x$1) pow 2)) *
                                ((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(log(Xb / x$1))) *
                                (--(&8) * inv(x$1)))`;
    MATCH_MP_TAC NS_T46L49X_WC_EQ THEN EXISTS_TAC `\x:real^2. vec 0:real^1`] THEN
  ASM_REWRITE_TAC[NS_T46L49X_RR_OPEN; NS_T46L49X_WC_ZERO] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Xb:real`; `w:real^2`] NS_T46L49X_RR_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. exp(--(&4 / log(Xb / x) pow 2))`;
                 `--(&8) * exp(--(&4 / log(Xb / (w:real^2)$1) pow 2)) *
                  inv(log(Xb / w$1)) pow 3 * inv(w$1)`;
                 `w:real^2`] NS_T46L49X_LINE1_PD) THEN
  REWRITE_TAC[] THEN
  (ANTS_TAC THENL [MATCH_MP_TAC NS_T46L49X_DEU THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN AP_TERM_TAC THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* Prop A.10 (A.51): the derivative bounds of the factorized stress near     *)
(* the edge X = Xb, from the classes and the factorization on the region.   *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_CSTRIP_U = prove
 (`!Xb (w:real^2). &0 < Xb /\ w IN ns_bp_cstrip (Xb * exp(--(&1))) Xb
          ==> &0 < w$1 /\ &0 <= log(Xb / w$1) /\ log(Xb / w$1) <= &1 /\ abs(w$2) <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (w:real^2)$1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `Xb * exp(--(&1))` THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `Xb <= exp(&1) * (w:real^2)$1` ASSUME_TAC THENL
   [SUBGOAL_THEN `Xb = exp(&1) * (Xb * exp(--(&1)))` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ARITH `e * (x * f) = x * (e * f)`; GSYM REAL_EXP_ADD] THEN
      REWRITE_TAC[REAL_ARITH `&1 + --(&1) = &0`; REAL_EXP_0; REAL_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID];
    GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L49X_COMPOSE_S = prove
 (`!Xb (b:real^2->real^N) W.
     &0 < Xb /\ open W /\ ns_bp_cstrip (&0) (&1) SUBSET W /\ smooth_map_on W b
     ==> ?v. open v /\ ns_bp_cstrip (Xb * exp(--(&1))) Xb SUBSET v /\
             smooth_map_on v (\w:real^2. b(vector[log(Xb / w$1); w$2]))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S = \w:real^2. vector[log(Xb / w$1); w$2]:real^2` THEN
  SUBGOAL_THEN `smooth_map_on {w:real^2 | &0 < w$1} (S:real^2->real^2)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_T46L49X_SMOOTH_VECTOR2 THEN
    ASM_SIMP_TAC[NS_T46L49X_OPEN_RHP; NS_T46L49X_SL_U; NS_T46L49X_SL_COORD];
    ALL_TAC] THEN
  SUBGOAL_THEN `open {w:real^2 | w IN {w:real^2 | &0 < w$1} /\ (S:real^2->real^2) w IN W}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    ASM_SIMP_TAC[NS_T46L49X_OPEN_RHP; SMOOTH_MAP_ON_CONTINUOUS_ON];
    ALL_TAC] THEN
  EXISTS_TAC `{w:real^2 | w IN {w:real^2 | &0 < w$1} /\ (S:real^2->real^2) w IN W}` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Xb:real`; `w:real^2`] NS_T46L49X_CSTRIP_U) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    EXPAND_TAC "S" THEN ASM_REWRITE_TAC[NS_T46L49X_IN_CSTRIP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^2. (b:real^2->real^N)(vector[log(Xb / w$1); w$2])) = b o S`
  SUBST1_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `W:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | &0 < w$1}` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

let NS_T46L49X_EXP_NEG_LOG = prove
 (`!Xb X. &0 < Xb /\ &0 < X ==> Xb * exp(--(log(Xb / X))) = X`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_EXP_NEG] THEN
  ASM_SIMP_TAC[EXP_LOG; REAL_LT_DIV] THEN
  UNDISCH_TAC `&0 < Xb` THEN UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD);;

let NS_T46L49X_PHI_JETS = prove
 (`!Xb (b1:real^2->real^1) (b2:real^2->real^1) v1 v2 n.
     &0 < Xb /\
     open v1 /\ ns_bp_cstrip (Xb * exp(--(&1))) Xb SUBSET v1 /\
     smooth_map_on v1 (\w:real^2. b1(vector[log(Xb / w$1); w$2])) /\
     open v2 /\ ns_bp_cstrip (Xb * exp(--(&1))) Xb SUBSET v2 /\
     smooth_map_on v2 (\w:real^2. b2(vector[log(Xb / w$1); w$2]))
     ==> ns_l49x_wc n (ns_l49x_rr Xb) (\x. exp(--(&4 / log(Xb / x$1) pow 2)))
           (\x. inv(log(Xb / x$1)))
           (\w. vector[exp(--(&4 / log(Xb / w$1) pow 2)) * inv(log(Xb / w$1) pow 3) *
                       drop(b1(vector[log(Xb / w$1); w$2]));
                       exp(--(&4 / log(Xb / w$1) pow 2)) * log(Xb / w$1) pow 3 *
                       drop(b2(vector[log(Xb / w$1); w$2]))]:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Xb:real` NS_T46L49X_WC_INVU) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN DISCH_TAC THEN
  MP_TAC(SPEC `Xb:real` NS_T46L49X_WC_EU) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\w:real^2. (b1:real^2->real^1)(vector[log(Xb / w$1); w$2]):real^1) /\
                ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\w:real^2. (b2:real^2->real^1)(vector[log(Xb / w$1); w$2]):real^1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46L49X_WC_UNIF_RR THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\w:real^2. lift(log(Xb / w$1) pow 3))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_WC_UNIF_RHP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L49X_SL_POW THEN ASM_SIMP_TAC[NS_T46L49X_OPEN_RHP; NS_T46L49X_SL_U];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\x:real^2. lift(inv(log(Xb / x$1)) * inv(log(Xb / x$1))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Xb:real`; `n:num`; `\w:real^2. lift(inv(log(Xb / w$1)))`;
                   `\w:real^2. lift(inv(log(Xb / w$1)))`] NS_T46L49X_WC_MUL1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\x:real^2. lift((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(log(Xb / x$1))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Xb:real`; `n:num`;
                   `\x:real^2. lift(inv(log(Xb / x$1)) * inv(log(Xb / x$1)))`;
                   `\w:real^2. lift(inv(log(Xb / w$1)))`] NS_T46L49X_WC_MUL1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\x:real^2. lift(((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(log(Xb / x$1))) *
                                   drop((b1:real^2->real^1)(vector[log(Xb / x$1); x$2]))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Xb:real`; `n:num`;
                   `\x:real^2. lift((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(log(Xb / x$1)))`;
                   `\w:real^2. (b1:real^2->real^1)(vector[log(Xb / w$1); w$2]):real^1`] NS_T46L49X_WC_MUL1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. &1) (\x. inv(log(Xb / x$1)))
                  (\x:real^2. lift(log(Xb / x$1) pow 3 * drop((b2:real^2->real^1)(vector[log(Xb / x$1); x$2]))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Xb:real`; `n:num`; `\w:real^2. lift(log(Xb / w$1) pow 3)`;
                   `\w:real^2. (b2:real^2->real^1)(vector[log(Xb / w$1); w$2]):real^1`] NS_T46L49X_WC_MUL1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. exp(--(&4 / log(Xb / x$1) pow 2)))
                  (\x. inv(log(Xb / x$1)))
                  (\x:real^2. lift(exp(--(&4 / log(Xb / x$1) pow 2)) *
                                   ((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(log(Xb / x$1))) *
                                   drop((b1:real^2->real^1)(vector[log(Xb / x$1); x$2]))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Xb:real`; `n:num`; `\w:real^2. lift(exp(--(&4 / log(Xb / w$1) pow 2)))`;
                   `\x:real^2. lift(((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(log(Xb / x$1))) *
                                    drop((b1:real^2->real^1)(vector[log(Xb / x$1); x$2])))`] NS_T46L49X_WC_MULE) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49x_wc n (ns_l49x_rr Xb) (\x. exp(--(&4 / log(Xb / x$1) pow 2)))
                  (\x. inv(log(Xb / x$1)))
                  (\x:real^2. lift(exp(--(&4 / log(Xb / x$1) pow 2)) *
                                   log(Xb / x$1) pow 3 * drop((b2:real^2->real^1)(vector[log(Xb / x$1); x$2]))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Xb:real`; `n:num`; `\w:real^2. lift(exp(--(&4 / log(Xb / w$1) pow 2)))`;
                   `\x:real^2. lift(log(Xb / x$1) pow 3 * drop((b2:real^2->real^1)(vector[log(Xb / x$1); x$2])))`]
                  NS_T46L49X_WC_MULE) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_WC_EQ THEN
  EXISTS_TAC `\x:real^2. vector[drop(lift(exp(--(&4 / log(Xb / x$1) pow 2)) *
                                   ((inv(log(Xb / x$1)) * inv(log(Xb / x$1))) * inv(log(Xb / x$1))) *
                                   drop((b1:real^2->real^1)(vector[log(Xb / x$1); x$2]))));
                                drop(lift(exp(--(&4 / log(Xb / x$1) pow 2)) *
                                   log(Xb / x$1) pow 3 * drop((b2:real^2->real^1)(vector[log(Xb / x$1); x$2]))))]:real^2` THEN
  REWRITE_TAC[NS_T46L49X_RR_OPEN] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    REWRITE_TAC[GSYM REAL_POW_INV] THEN AP_TERM_TAC THEN
    REWRITE_TAC[CONS_11] THEN CONV_TAC REAL_RING;
    MATCH_MP_TAC NS_T46L49X_WC_VEC2 THEN
    ASM_SIMP_TAC[NS_T46L49X_RR_OPEN; NS_T46L49X_RR_WEIGHTS]]);;

let NS_T46L49X_C3 = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xb eps
    (b1:real^2->real^1) (b2:real^2->real^1) W1 W2.
     &0 < Xb /\ &0 < eps /\ eps < &1 /\
     open W1 /\ ns_bp_cstrip (&0) (&1) SUBSET W1 /\ smooth_map_on W1 b1 /\
     open W2 /\ ns_bp_cstrip (&0) (&1) SUBSET W2 /\ smooth_map_on W2 b2 /\
     (!u eta. &0 < u /\ u <= &1 /\ abs eta <= &1
              ==> ns_bp_T0thm h Fp U (Xb * exp(--u)) eta =
                  ns_bp_flatw (&4) u * inv(u pow 3) * drop(b1(vector[u; eta])) /\
                  ns_bp_T0zm h Fp U Pi (Xb * exp(--u)) eta =
                  ns_bp_flatw (&4) u * u pow 3 * drop(b2(vector[u; eta])))
     ==> !l. ALL (\i. 1 <= i /\ i <= 2) l
             ==> ?C m. !X eta. Xb * exp(--eps) <= X /\ X < Xb /\ abs eta < &1
                       ==> norm(iterated_partial l (ns_bp_T0vecm h Fp U Pi) (vector[X; eta])) <=
                           C * exp(--(&4 / log(Xb / X) pow 2)) * log(Xb / X) rpow (--(&m))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fact")) THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Xb:real`; `b1:real^2->real^1`; `W1:real^2->bool`] NS_T46L49X_COMPOSE_S) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v1:real^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Xb:real`; `b2:real^2->real^1`; `W2:real^2->bool`] NS_T46L49X_COMPOSE_S) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v2:real^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Xb:real`; `b1:real^2->real^1`; `b2:real^2->real^1`; `v1:real^2->bool`;
                 `v2:real^2->bool`; `LENGTH(l:num list)`] NS_T46L49X_PHI_JETS) THEN
  ASM_REWRITE_TAC[ns_l49x_wc] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ns_l49x_wjb (LENGTH(l:num list)) (ns_l49x_rr Xb) (ns_bp_T0vecm h Fp U Pi)
      (\x. C * exp(--(&4 / log(Xb / x$1) pow 2)) * inv(log(Xb / x$1)) pow k)`
  MP_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_WJB_EQ_OPEN THEN
    EXISTS_TAC
     `\w:real^2. vector[exp(--(&4 / log(Xb / w$1) pow 2)) * inv(log(Xb / w$1) pow 3) *
                        drop((b1:real^2->real^1)(vector[log(Xb / w$1); w$2]));
                        exp(--(&4 / log(Xb / w$1) pow 2)) * log(Xb / w$1) pow 3 *
                        drop((b2:real^2->real^1)(vector[log(Xb / w$1); w$2]))]:real^2` THEN
    ASM_REWRITE_TAC[NS_T46L49X_RR_OPEN] THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Xb:real`; `w:real^2`] NS_T46L49X_RR_PROPS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "fact" (MP_TAC o SPECL [`log(Xb / (w:real^2)$1)`; `(w:real^2)$2`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `Xb * exp(--(log(Xb / (w:real^2)$1))) = w$1` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_EXP_NEG_LOG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN REWRITE_TAC[ns_bp_T0vecm] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_bp_flatw] THEN COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49x_wjb] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `k:num`] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `vector[X; eta]:real^2`]) THEN
  REWRITE_TAC[DIMINDEX_2; LE_REFL; VECTOR_2] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ns_l49x_rr; IN_ELIM_THM; VECTOR_2] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `Xb * exp(--eps)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_INV]]);;

(* Copied from ns_t46_mfode.ml (NS_T46MF_DIST_VEC2_X), renamed.             *)
let NS_T46L49X_DIST_VEC2_X = prove
 (`!a b eta. dist(vector[a;eta]:real^2, vector[b;eta]) = abs(a - b)`,
  REWRITE_TAC[dist; vector_norm; DOT_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_ADD_RID] THEN
  REWRITE_TAC[GSYM REAL_POW_2; POW_2_SQRT_ABS]);;

(* A positive lower bound on the edge persists on a uniform collar.         *)
let NS_T46L49X_LOWER_EPS = prove
 (`!(b:real^2->real^1) W c0.
     open W /\ ns_bp_cstrip (&0) (&1) SUBSET W /\ smooth_map_on W b /\ &0 < c0 /\
     (!eta. abs eta <= &1 ==> c0 <= drop(b(vector[&0; eta])))
     ==> ?eps. &0 < eps /\ eps < &1 /\
               !y eta. &0 <= y /\ y <= eps /\ abs eta <= &1
                       ==> c0 / &2 <= drop(b(vector[y; eta]))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`b:real^2->real^1`; `ns_bp_cstrip (&0) (&1)`] COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_T46L49X_CSTRIP_COMPACT] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    ALL_TAC] THEN
  REWRITE_TAC[uniformly_continuous_on] THEN
  DISCH_THEN(MP_TAC o SPEC `c0 / &2`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (&1 / &2) (d / &2)` THEN
  REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:real`; `eta:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`vector[&0; eta]:real^2`; `vector[y; eta]:real^2`]) THEN
  REWRITE_TAC[NS_T46L49X_IN_CSTRIP; NS_T46L49X_DIST_VEC2_X] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist; NORM_1; DROP_SUB] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Prop A.10: the lower bound of the factor bth at the edge, the three      *)
(* applications of Lemma A.9, and the assembly of ns_l49_edge_c23.          *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_PP0_POS = prove
 (`!rho. &0 < rho ==> &0 < ns_l49x_pp rho (&0)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_l49x_pp; ns_bp_flatw] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID; REAL_ADD_RID] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN
  SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT; REAL_POW_LT; REAL_OF_NUM_LT; ARITH]);;

let NS_T46L49X_BTH0 = prove
 (`!h kap C1 (Hs:num->real->real) rho xt (B1:real^2->real^1) eta.
     &0 < h /\ h < &1 / &100 /\ &0 < kap /\ &0 < rho /\ &100 <= exp(&3) * xt /\
     (!x. &0 <= x ==> abs(Hs 0 x - &1) <= C1 * x) /\ &0 <= C1 /\ C1 <= &2 * h /\
     abs eta <= &1
     ==> kap * (exp(&3) * xt) rpow (--(&1 + h)) * ns_l49x_pp rho (&0) <=
         ns_l49x_bth h kap rho Hs xt B1 (vector[&0; eta])`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h0") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ns_l49x_bth; ns_l49x_fe; VECTOR_2] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID; REAL_MUL_LZERO; real_div; REAL_ADD_LID] THEN
  ABBREV_TAC `Xb = exp(&3) * xt` THEN
  SUBGOAL_THEN `&0 < Xb` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `eta:real` NS_T46L49X_ETA2_LE1) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= &2 * ns_dd eta * inv Xb /\ &2 * ns_dd eta * inv Xb <= &1 / &50`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM real_div] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&2 * x <= y <=> x <= y / &2`] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 <= Hs 0 (&2 * ns_dd eta * inv Xb)` ASSUME_TAC THENL
   [USE_THEN "h0" (MP_TAC o C MATCH_MP (ASSUME `&0 <= &2 * ns_dd eta * inv Xb`) o
                    SPEC `&2 * ns_dd eta * inv Xb`) THEN
    SUBGOAL_THEN `C1 * (&2 * ns_dd eta * inv Xb) <= (&2 * h) * (&1 / &50)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `rho:real` NS_T46L49X_PP0_POS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Xb rpow (--(&1 + h))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= kap * Xb rpow (--(&1 + h)) * ns_l49x_pp rho (&0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * (kap * Xb rpow (--(&1 + h)) * Hs 0 (&2 * ns_dd eta * inv Xb)) * ns_l49x_pp rho (&0) =
    (kap * Xb rpow (--(&1 + h)) * ns_l49x_pp rho (&0)) * (&2 * Hs 0 (&2 * ns_dd eta * inv Xb))`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC);;

(* The three applications of Lemma A.9 (c = 4, d0 = 1).                     *)
let NS_T46L49X_A9_APPS = prove
 (`!h kap rho (Hs:num->real->real) xt.
     (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\ &0 < xt
     ==> ?(B1:real^2->real^1) W1 (B2:real^2->real^1) W2 (B3:real^2->real^1) W3.
           open W1 /\ ns_bp_cstrip (--(&1)) (&1) SUBSET W1 /\ smooth_map_on W1 B1 /\
           open W2 /\ ns_bp_cstrip (--(&1)) (&1) SUBSET W2 /\ smooth_map_on W2 B2 /\
           open W3 /\ ns_bp_cstrip (--(&1)) (&1) SUBSET W3 /\ smooth_map_on W3 B3 /\
           (!d eta. &0 < d /\ d <= &1 /\ abs eta <= &1
                ==> (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                         ns_l49x_bg h kap rho Hs (exp(&3) * xt) (vector[u; eta]))
                      real_integrable_on real_interval[&0,d] /\
                    real_integral (real_interval[&0,d])
                      (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                           ns_l49x_bg h kap rho Hs (exp(&3) * xt) (vector[u; eta])) =
                    inv(&2) * ns_bp_flatw (&4) d * drop(B1(vector[d; eta]))) /\
           (!d eta. &0 < d /\ d <= &1 /\ abs eta <= &1
                ==> (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                         ns_l49x_bk h kap rho Hs xt (exp(&3) * xt) (vector[u; eta]))
                      real_integrable_on real_interval[&0,d] /\
                    real_integral (real_interval[&0,d])
                      (\u. ns_bp_flatw (&4) u * inv(u pow 3) *
                           ns_l49x_bk h kap rho Hs xt (exp(&3) * xt) (vector[u; eta])) =
                    inv(&2) * ns_bp_flatw (&4) d * drop(B2(vector[d; eta]))) /\
           (!d eta. &0 < d /\ d <= &1 /\ abs eta <= &1
                ==> (\u. ns_bp_flatw (&4) u * inv(u pow 0) *
                         (drop(B2(vector[u; eta])) * ((exp(&3) * xt) * exp(--u))))
                      real_integrable_on real_interval[&0,d] /\
                    real_integral (real_interval[&0,d])
                      (\u. ns_bp_flatw (&4) u * inv(u pow 0) *
                           (drop(B2(vector[u; eta])) * ((exp(&3) * xt) * exp(--u)))) =
                    inv(&2) * ns_bp_flatw (&4) d * d pow 3 * drop(B3(vector[d; eta])))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hs") ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < exp(&3) * xt` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`&4`; `3`; `&1`;
                 `\w:real^2. lift(ns_l49x_bg h kap rho Hs (exp(&3) * xt) w)`] NS_T46L49_A9) THEN
  ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN EXISTS_TAC `(:real^2)` THEN
    REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN MATCH_MP_TAC NS_T46L49X_BG_SMOOTH THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP; REAL_SUB_REFL; RPOW_0; REAL_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real^2->real^1`
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `W1:real^2->bool` STRIP_ASSUME_TAC)
                     (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`&4`; `3`; `&1`;
                 `\w:real^2. lift(ns_l49x_bk h kap rho Hs xt (exp(&3) * xt) w)`] NS_T46L49_A9) THEN
  ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN EXISTS_TAC `(:real^2)` THEN
    REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN MATCH_MP_TAC NS_T46L49X_BK_SMOOTH THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP; REAL_SUB_REFL; RPOW_0; REAL_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real^2->real^1`
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `W2:real^2->bool` STRIP_ASSUME_TAC)
                     (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`&4`; `0`; `&1`;
                 `\w:real^2. lift(drop((B2:real^2->real^1) w) * ((exp(&3) * xt) * exp(--(w$1))))`]
                NS_T46L49_A9) THEN
  ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN EXISTS_TAC `W2:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN NS_T46L49X_SL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP; REAL_SUB_RZERO; RPOW_POW; VECTOR_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `B3:real^2->real^1`
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `W3:real^2->bool` STRIP_ASSUME_TAC)
                     (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`B1:real^2->real^1`; `W1:real^2->bool`; `B2:real^2->real^1`;
                        `W2:real^2->bool`; `B3:real^2->real^1`; `W3:real^2->bool`] THEN
  ASM_REWRITE_TAC[]);;

let NS_T46L49X_CSTRIP01_SUB = prove
 (`!W. ns_bp_cstrip (--(&1)) (&1) SUBSET W
       ==> ns_bp_cstrip (&0) (&1) SUBSET (W INTER {w:real^2 | abs(w$2) < &2})`,
  GEN_TAC THEN REWRITE_TAC[SUBSET; IN_INTER; ns_bp_cstrip; IN_ELIM_THM] THEN
  DISCH_TAC THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NS_T46L49X_W_COMMON = prove
 (`!W1 W3 eps (bth:real^2->real^1) (bz:real^2->real^1).
     open W1 /\ open W3 /\ eps < &1 /\
     smooth_map_on W1 bth /\ smooth_map_on W3 bz /\
     ns_bp_cstrip (&0) (&1) SUBSET W1 /\ ns_bp_cstrip (&0) (&1) SUBSET W3
     ==> ?W. open W /\ ns_bp_cstrip (&0) eps SUBSET W /\
             smooth_map_on W bth /\ smooth_map_on W bz`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `W1 INTER W3:real^2->bool` THEN
  ASM_SIMP_TAC[OPEN_INTER] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_cstrip (&0) (&1)` THEN
    ASM_REWRITE_TAC[SUBSET_INTER] THEN REWRITE_TAC[ns_bp_cstrip; SUBSET; IN_ELIM_THM] THEN
    GEN_TAC THEN UNDISCH_TAC `eps < &1` THEN REAL_ARITH_TAC;
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W1:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W3:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

(* The factorization (4.32) in the variable X, from the one in u.          *)
let NS_T46L49X_FACT_TARGET = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xb eps
    (bth:real^2->real^1) (bz:real^2->real^1).
     &0 < Xb /\ &0 < eps /\ eps <= &1 /\
     (!u eta. &0 < u /\ u <= &1 /\ abs eta <= &1
              ==> ns_bp_T0thm h Fp U (Xb * exp(--u)) eta =
                  ns_bp_flatw (&4) u * inv(u pow 3) * drop(bth(vector[u; eta])) /\
                  ns_bp_T0zm h Fp U Pi (Xb * exp(--u)) eta =
                  ns_bp_flatw (&4) u * u pow 3 * drop(bz(vector[u; eta])))
     ==> !X eta. Xb * exp(--eps) <= X /\ X < Xb /\ abs eta <= &1
                 ==> ns_bp_T0thm h Fp U X eta =
                     exp(--(&4 / log(Xb / X) pow 2)) / log(Xb / X) pow 3 *
                     drop(bth(vector[log(Xb / X); eta])) /\
                     ns_bp_T0zm h Fp U Pi X eta =
                     exp(--(&4 / log(Xb / X) pow 2)) * log(Xb / X) pow 3 *
                     drop(bz(vector[log(Xb / X); eta]))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fact")))) THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `Xb * exp(--eps)` THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(Xb / X)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `Xb <= exp eps * X` ASSUME_TAC THENL
   [SUBGOAL_THEN `(Xb * exp(--eps)) * exp eps <= X * exp eps` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD; REAL_ADD_LINV; REAL_EXP_0;
                REAL_MUL_RID] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log(Xb / X) <= eps` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  USE_THEN "fact" (MP_TAC o SPECL [`log(Xb / X)`; `eta:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Xb * exp(--(log(Xb / X))) = X` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_EXP_NEG_LOG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_flatw (&4) (log(Xb / X)) = exp(--(&4 / log(Xb / X) pow 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_bp_flatw] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Prop A.10 (the form used by Lemma 4.9): ext ==> (edge_hyp ==> edge_c23). *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49_A10 = prove
 (`!h Rstar xtail rho (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_l49_ext h Rstar xtail rho cinf Fo Uo
     ==> !XR (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
           ns_l49_edge_hyp h Rstar xtail cinf Fo Uo XR Fp U Pi
           ==> ns_l49_edge_c23 h XR xtail Fp U Pi`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Rstar:real`; `xtail:real`; `rho:real`; `cinf:real->real`;
                `Fo:real->real^2->real^1`; `Uo:real->real^2->real^1`; `XR:real`;
                `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`]
               NS_T46L49X_A10_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap:real` (X_CHOOSE_THEN `C1:real`
    (X_CHOOSE_THEN `Hs:num->real->real` (X_CHOOSE_THEN `phi1:real->real`
    (X_CHOOSE_THEN `phi2:real->real` (X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC)))))) THEN
  UNDISCH_TAC `ns_l49_ext h Rstar xtail rho cinf Fo Uo` THEN DISCH_THEN(K ALL_TAC) THEN
  UNDISCH_TAC `ns_l49_edge_hyp h Rstar xtail cinf Fo Uo XR Fp U Pi` THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[ns_l49_edge_c23] THEN
  SUBGOAL_THEN `!X. exp(&3) * XR * xtail / X = (exp(&3) * (XR * xtail)) / X`
    (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `!e. exp(&3) * XR * xtail * e = (exp(&3) * (XR * xtail)) * e`
    (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[REAL_MUL_ASSOC]; ALL_TAC] THEN
  ABBREV_TAC `xt = XR * xtail` THEN
  SUBGOAL_THEN
   `&0 < h /\ h < &1 / &100 /\ &0 < kap /\
    (!n x. (Hs n has_real_derivative Hs (SUC n) x) (atreal x)) /\
    (!x. &0 <= x ==> abs(Hs 0 x - &1) <= C1 * x) /\ &0 <= C1 /\ C1 <= &2 * h`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_l49x_cset h kap C1 Hs (\t. ns_l49_fo rho (log(t / xt))) phi1 phi2 V Fp U Pi
                   (exp(&1 / &2) * xt) (exp(&3) * xt)` THEN
    REWRITE_TAC[ns_l49x_cset] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < xt /\ &0 < exp(&3) * xt /\ &100 <= exp(&3) * xt` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < xt` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * xt` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MP_TAC(SPEC `&3` REAL_EXP_LE_X) THEN REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the three applications of Lemma A.9 and the factorization in u *)
  MP_TAC(SPECL [`h:real`; `kap:real`; `rho:real`; `Hs:num->real->real`; `xt:real`]
               NS_T46L49X_A9_APPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real^2->real^1` (X_CHOOSE_THEN `W1:real^2->bool`
    (X_CHOOSE_THEN `B2:real^2->real^1` (X_CHOOSE_THEN `W2:real^2->bool`
    (X_CHOOSE_THEN `B3:real^2->real^1` (X_CHOOSE_THEN `W3:real^2->bool`
      STRIP_ASSUME_TAC)))))) THEN
  MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`;
                `\t. ns_l49_fo rho (log(t / xt))`; `phi1:real->real`; `phi2:real->real`;
                `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                `xt:real`; `rho:real`; `B1:real^2->real^1`; `W1:real^2->bool`;
                `B2:real^2->real^1`; `W2:real^2->bool`; `B3:real^2->real^1`; `W3:real^2->bool`]
               NS_T46L49X_FACT_FORMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fact") THEN
  CONJ_TAC THENL
   [(* the cone on [e^(1/2) xt, Xb) *)
    EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `kap:real`; `C1:real`; `Hs:num->real->real`;
                  `\t. ns_l49_fo rho (log(t / xt))`; `phi1:real->real`; `phi2:real->real`;
                  `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                  `exp(&1 / &2) * xt`; `exp(&3) * xt`; `rho:real`; `X:real`; `eta:real`]
                 NS_T46L49X_CONE_COLLAR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* smoothness of the factors *)
  MP_TAC(SPECL [`h:real`; `kap:real`; `rho:real`; `Hs:num->real->real`; `xt:real`;
                `B1:real^2->real^1`; `W1:real^2->bool`] NS_T46L49X_BTH_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `xt:real`; `B3:real^2->real^1`; `W3:real^2->bool`]
               NS_T46L49X_BZ_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `W1:real^2->bool` NS_T46L49X_CSTRIP01_SUB) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `W3:real^2->bool` NS_T46L49X_CSTRIP01_SUB) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `open(W1 INTER {w:real^2 | abs(w$2) < &2}) /\
                open(W3 INTER {w:real^2 | abs(w$2) < &2})` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[OPEN_INTER; NS_T46L49X_OPEN_ETA2]; ALL_TAC] THEN
  (* the lower bound and the collar width eps *)
  SUBGOAL_THEN `&0 < kap * (exp(&3) * xt) rpow (--(&1 + h)) * ns_l49x_pp rho (&0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[RPOW_POS_LT; NS_T46L49X_PP0_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\w:real^2. lift(ns_l49x_bth h kap rho Hs xt B1 w)`;
                 `W1 INTER {w:real^2 | abs(w$2) < &2}`;
                 `kap * (exp(&3) * xt) rpow (--(&1 + h)) * ns_l49x_pp rho (&0)`]
                NS_T46L49X_LOWER_EPS) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [X_GEN_TAC `eta:real` THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46L49X_BTH0 THEN
    EXISTS_TAC `C1:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `eps:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`W1 INTER {w:real^2 | abs(w$2) < &2}`; `W3 INTER {w:real^2 | abs(w$2) < &2}`;
                 `eps:real`; `\w:real^2. lift(ns_l49x_bth h kap rho Hs xt B1 w)`;
                 `\w:real^2. lift(ns_l49x_bz h xt B3 w)`] NS_T46L49X_W_COMMON) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                 `exp(&3) * xt`; `eps:real`;
                 `\w:real^2. lift(ns_l49x_bth h kap rho Hs xt B1 w)`;
                 `\w:real^2. lift(ns_l49x_bz h xt B3 w)`] NS_T46L49X_FACT_TARGET) THEN
  REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                 `exp(&3) * xt`; `eps:real`;
                 `\w:real^2. lift(ns_l49x_bth h kap rho Hs xt B1 w)`;
                 `\w:real^2. lift(ns_l49x_bz h xt B3 w)`;
                 `W1 INTER {w:real^2 | abs(w$2) < &2}`; `W3 INTER {w:real^2 | abs(w$2) < &2}`]
                NS_T46L49X_C3) THEN
  REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`eps:real`; `(kap * (exp(&3) * xt) rpow (--(&1 + h)) * ns_l49x_pp rho (&0)) / &2`;
    `\w:real^2. lift(ns_l49x_bth h kap rho Hs xt B1 w)`;
    `\w:real^2. lift(ns_l49x_bz h xt B3 w)`] THEN
  REWRITE_TAC[LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

