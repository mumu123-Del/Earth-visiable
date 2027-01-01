(* ========================================================================= *)
(* Unit ns_t46_a4b_pressure: part (b) of the proof of Prop A.4, first half:  *)
(* NS_T46L49R_PRESSURE (Lemma A.5) and the material for NS_T46L49R_MOMENTS   *)
(* (closed-form amplitudes, their bounds and the moment identities of Prop   *)
(* A.4), which ns_t46_a4b.ml proves on top of this file.  The unit builds on *)
(* the stage definitions ns_t46_l49r_base.ml and the unit ns_t46_a4a.ml      *)
(* (SCHEDULE, stage values NS_T46A4A_).                                      *)
(*   f1: shapes (flat weight, step, bumps, ramp, pulse, drop, terminal);     *)
(*   the further fragments, here and in ns_t46_a4b.ml: slope and amplitude   *)
(*   on the stages, the profile, the integration toolkit, the closed forms   *)
(*   of the amplitudes, the moment identities, the estimates in the regime,  *)
(*   regularity, and the two theorems.                                       *)
(* ========================================================================= *)

needs "src/ns_t46_a4a.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f1: continuity on the line (the local predicate ns_a4b_C, its  *)
(* closure rules, and the shapes, from the smoothness lemmas NS_T46A4A_ of  *)
(* ns_t46_a4a.ml); bounds on the bump, the pulse ramp and R0; the shape f;  *)
(* the derivative of an indefinite integral.                                 *)
(* ========================================================================= *)

let ns_a4b_C = new_definition
 `ns_a4b_C (f:real->real) <=> !x. f real_continuous (atreal x)`;;

let NS_T46A4B_C_ON = prove
 (`!f s. ns_a4b_C f ==> f real_continuous_on s`,
  REWRITE_TAC[ns_a4b_C; REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
  MESON_TAC[REAL_CONTINUOUS_ATREAL_WITHINREAL]);;

let NS_T46A4B_C_INTEGRABLE = prove
 (`!f a b. ns_a4b_C f ==> f real_integrable_on real_interval[a,b]`,
  SIMP_TAC[REAL_INTEGRABLE_CONTINUOUS; NS_T46A4B_C_ON]);;

let NS_T46A4B_C_CONST = prove
 (`!c. ns_a4b_C (\x. c)`,
  REWRITE_TAC[ns_a4b_C; REAL_CONTINUOUS_CONST]);;

let NS_T46A4B_C_ID = prove
 (`ns_a4b_C (\x. x)`,
  REWRITE_TAC[ns_a4b_C; REAL_CONTINUOUS_AT_ID]);;

let NS_T46A4B_C_ADD = prove
 (`!f g. ns_a4b_C f /\ ns_a4b_C g ==> ns_a4b_C (\x. f x + g x)`,
  SIMP_TAC[ns_a4b_C; REAL_CONTINUOUS_ADD]);;

let NS_T46A4B_C_SUB = prove
 (`!f g. ns_a4b_C f /\ ns_a4b_C g ==> ns_a4b_C (\x. f x - g x)`,
  SIMP_TAC[ns_a4b_C; REAL_CONTINUOUS_SUB]);;

let NS_T46A4B_C_MUL = prove
 (`!f g. ns_a4b_C f /\ ns_a4b_C g ==> ns_a4b_C (\x. f x * g x)`,
  SIMP_TAC[ns_a4b_C; REAL_CONTINUOUS_MUL]);;

let NS_T46A4B_C_NEG = prove
 (`!f. ns_a4b_C f ==> ns_a4b_C (\x. --(f x))`,
  SIMP_TAC[ns_a4b_C; REAL_CONTINUOUS_NEG]);;

let NS_T46A4B_C_POW = prove
 (`!f n. ns_a4b_C f ==> ns_a4b_C (\x. f x pow n)`,
  SIMP_TAC[ns_a4b_C; REAL_CONTINUOUS_POW]);;

let NS_T46A4B_C_DIV = prove
 (`!f g. ns_a4b_C f /\ ns_a4b_C g /\ (!x. ~(g x = &0)) ==> ns_a4b_C (\x. f x / g x)`,
  SIMP_TAC[ns_a4b_C; REAL_CONTINUOUS_DIV_ATREAL]);;

let NS_T46A4B_C_DIVC = prove
 (`!f c. ns_a4b_C f ==> ns_a4b_C (\x. f x / c)`,
  REWRITE_TAC[real_div] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (f:real->real) x * inv c) = (\x. f x * (\x. inv c) x)` SUBST1_TAC THENL
   [REWRITE_TAC[]; MATCH_MP_TAC NS_T46A4B_C_MUL THEN ASM_REWRITE_TAC[NS_T46A4B_C_CONST]]);;

let NS_T46A4B_C_COMPOSE = prove
 (`!f g. ns_a4b_C f /\ ns_a4b_C g ==> ns_a4b_C (\x. f(g x))`,
  REWRITE_TAC[ns_a4b_C] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real. (f:real->real) ((g:real->real) x)) = f o g` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_COMPOSE THEN ASM_REWRITE_TAC[]);;

let NS_T46A4B_C_OF_SMOOTH = prove
 (`!g. smooth_map_on (:real^1) (lift o g o drop) ==> ns_a4b_C g`,
  SIMP_TAC[ns_a4b_C; NS_T46A4A_SMOOTH1_CONT]);;

let NS_T46A4B_C_EXP0 = prove
 (`ns_a4b_C exp`,
  REWRITE_TAC[ns_a4b_C; REAL_CONTINUOUS_AT_EXP]);;

let NS_T46A4B_C_SIG0 = prove
 (`ns_a4b_C ns_l49_sig`,
  MATCH_MP_TAC NS_T46A4B_C_OF_SMOOTH THEN REWRITE_TAC[NS_T46A4A_SIG_SMOOTH]);;

let NS_T46A4B_C_BUMP0 = prove
 (`ns_a4b_C ns_l49r_bump`,
  MATCH_MP_TAC NS_T46A4B_C_OF_SMOOTH THEN REWRITE_TAC[NS_T46A4A_BUMP]);;

let NS_T46A4B_C_RAMP0 = prove
 (`ns_a4b_C ns_l49r_ramp`,
  MATCH_MP_TAC NS_T46A4B_C_OF_SMOOTH THEN REWRITE_TAC[NS_T46A4A_RAMP]);;

let NS_T46A4B_C_R00 = prove
 (`ns_a4b_C ns_l49r_R0`,
  MATCH_MP_TAC NS_T46A4B_C_OF_SMOOTH THEN REWRITE_TAC[NS_T46A4A_R0]);;

let NS_T46A4B_C_F0 = prove
 (`ns_a4b_C ns_l49r_f`,
  MATCH_MP_TAC NS_T46A4B_C_OF_SMOOTH THEN REWRITE_TAC[NS_T46A4A_F]);;

let NS_T46A4B_C_FO0 = prove
 (`!rho. ns_a4b_C (ns_l49_fo rho)`,
  GEN_TAC THEN MATCH_MP_TAC NS_T46A4B_C_OF_SMOOTH THEN REWRITE_TAC[NS_T46A4A_FO]);;

let NS_T46A4B_C_L00 = prove
 (`!Md lam h. ns_a4b_C (ns_l49r_l0 Md lam h)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46A4B_C_OF_SMOOTH THEN
  REWRITE_TAC[NS_T46A4A_L0_SMOOTH]);;

let NS_T46A4B_C_K0 = prove
 (`!Md. &0 < Md ==> ns_a4b_C (ns_l49r_k Md)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4B_C_OF_SMOOTH THEN
  ASM_SIMP_TAC[NS_T46A4A_K]);;

let NS_T46A4B_C_BUMPC0 = prove
 (`!c w. &0 < w ==> ns_a4b_C (ns_l49r_bumpc c w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4B_C_OF_SMOOTH THEN
  ASM_SIMP_TAC[NS_T46A4A_BUMPC]);;

let NS_T46A4B_C_LA0 = prove
 (`!Md Pstar lam h.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
     ==> ns_a4b_C (ns_l49r_LA Md lam h) /\ ns_a4b_C (ns_l49r_A Md Pstar lam h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `Pstar:real` o MATCH_MP NS_T46A4A_LA_SMOOTH) THEN
  SIMP_TAC[NS_T46A4B_C_OF_SMOOTH]);;

let NS_T46A4B_C_EXP = prove
 (`!f. ns_a4b_C f ==> ns_a4b_C (\x. exp(f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`exp`; `f:real->real`] NS_T46A4B_C_COMPOSE) THEN
  ASM_REWRITE_TAC[NS_T46A4B_C_EXP0]);;

let NS_T46A4B_C_SIG = prove
 (`!f. ns_a4b_C f ==> ns_a4b_C (\x. ns_l49_sig(f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_l49_sig`; `f:real->real`] NS_T46A4B_C_COMPOSE) THEN
  ASM_REWRITE_TAC[NS_T46A4B_C_SIG0]);;

let NS_T46A4B_C_BUMP = prove
 (`!f. ns_a4b_C f ==> ns_a4b_C (\x. ns_l49r_bump(f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_l49r_bump`; `f:real->real`] NS_T46A4B_C_COMPOSE) THEN
  ASM_REWRITE_TAC[NS_T46A4B_C_BUMP0]);;

let NS_T46A4B_C_R0 = prove
 (`!f. ns_a4b_C f ==> ns_a4b_C (\x. ns_l49r_R0(f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_l49r_R0`; `f:real->real`] NS_T46A4B_C_COMPOSE) THEN
  ASM_REWRITE_TAC[NS_T46A4B_C_R00]);;

let NS_T46A4B_C_FO = prove
 (`!rho f. ns_a4b_C f ==> ns_a4b_C (\x. ns_l49_fo rho (f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_l49_fo rho`; `f:real->real`] NS_T46A4B_C_COMPOSE) THEN
  ASM_REWRITE_TAC[NS_T46A4B_C_FO0]);;

(* Eta-contracted forms produced by higher-order matching.                *)
let NS_T46A4B_C_ETAS = prove
 (`ns_a4b_C (--) /\ (!c:real. ns_a4b_C ((*) c)) /\ (!c:real. ns_a4b_C ((+) c)) /\
   (!c:real. ns_a4b_C ((-) c))`,
  REPEAT CONJ_TAC THEN TRY GEN_TAC THENL
   [MP_TAC(ISPEC `\x:real. x` NS_T46A4B_C_NEG);
    MP_TAC(ISPECL [`\x:real. c:real`; `\x:real. x`] NS_T46A4B_C_MUL);
    MP_TAC(ISPECL [`\x:real. c:real`; `\x:real. x`] NS_T46A4B_C_ADD);
    MP_TAC(ISPECL [`\x:real. c:real`; `\x:real. x`] NS_T46A4B_C_SUB)] THEN
  REWRITE_TAC[NS_T46A4B_C_ID; NS_T46A4B_C_CONST; ETA_AX]);;

(* The facts used by NS_T46A4B_C_TAC; subsequent fragments add to it.    *)
let ns_a4b_cfacts = ref [NS_T46A4B_C_CONST; NS_T46A4B_C_ID; NS_T46A4B_C_SIG0;
                         NS_T46A4B_C_EXP0; NS_T46A4B_C_BUMP0; NS_T46A4B_C_RAMP0;
                         NS_T46A4B_C_R00; NS_T46A4B_C_F0; NS_T46A4B_C_FO0;
                         NS_T46A4B_C_L00; NS_T46A4B_C_ETAS];;

let NS_T46A4B_C_TAC g =
  (REPEAT((MATCH_MP_TAC NS_T46A4B_C_ADD ORELSE MATCH_MP_TAC NS_T46A4B_C_SUB ORELSE
           MATCH_MP_TAC NS_T46A4B_C_MUL ORELSE MATCH_MP_TAC NS_T46A4B_C_NEG ORELSE
           MATCH_MP_TAC NS_T46A4B_C_POW ORELSE MATCH_MP_TAC NS_T46A4B_C_EXP ORELSE
           MATCH_MP_TAC NS_T46A4B_C_SIG ORELSE MATCH_MP_TAC NS_T46A4B_C_BUMP ORELSE
           MATCH_MP_TAC NS_T46A4B_C_R0 ORELSE MATCH_MP_TAC NS_T46A4B_C_FO ORELSE
           MATCH_MP_TAC NS_T46A4B_C_DIVC) THEN
          REPEAT CONJ_TAC) THEN
   ASM_REWRITE_TAC(ETA_AX :: !ns_a4b_cfacts)) g;;

(* ------------------------------------------------------------------------- *)
(* Elementary integral facts.                                                *)
(* ------------------------------------------------------------------------- *)

let NS_T46A4B_INT_ZERO = prove
 (`!g a b. (!x. a <= x /\ x <= b ==> g x = &0) ==> real_integral (real_interval[a,b]) g = &0`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `real_integral (real_interval[a,b]) (\x. &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN ASM_SIMP_TAC[IN_REAL_INTERVAL];
    REWRITE_TAC[REAL_INTEGRAL_0]]);;

let NS_T46A4B_INDEF_DERIV = prove
 (`!g a z. ns_a4b_C g /\ a < z
           ==> ((\u. real_integral (real_interval[a,u]) g) has_real_derivative g z)
               (atreal z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `a:real`; `z + &1`] REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
  ASM_SIMP_TAC[NS_T46A4B_C_ON] THEN DISCH_THEN(MP_TAC o SPEC `z:real`) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\u. real_integral (real_interval[a,u]) (g:real->real)`; `(g:real->real) z`;
                 `z:real`; `real_interval(a,z + &1)`] HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
  REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
  EXISTS_TAC `real_interval[a,z + &1]` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Bounds on the bump, the pulse ramp and R0; the shape f.                  *)
(* ------------------------------------------------------------------------- *)

let NS_T46A4B_FLATW1_LOWER = prove
 (`!t. &1 / &4 <= t ==> exp(--(&16)) <= ns_bp_flatw (&1) t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_flatw] THEN
  COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
  SUBGOAL_THEN `&0 < t pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `(&1 / &4) pow 2 <= t pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_T46A4B_BUMP_LOWER = prove
 (`!t. &1 / &4 <= t /\ t <= &3 / &4 ==> exp(--(&32)) <= ns_l49r_bump t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_bump] THEN
  SUBGOAL_THEN `exp(--(&32)) = exp(--(&16)) * exp(--(&16))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_T46A4B_FLATW1_LOWER THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4B_C_SIG50 = prove
 (`ns_a4b_C (\v. ns_l49_sig(&50 * v))`,
  NS_T46A4B_C_TAC);;

let NS_T46A4B_RAMP_BOUNDS = prove
 (`!z. &0 <= z ==> &0 <= ns_l49r_ramp z /\ ns_l49r_ramp z <= z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_ramp] THENL
   [MATCH_MP_TAC REAL_INTEGRAL_POS THEN
    SIMP_TAC[NS_T46A4B_C_INTEGRABLE; NS_T46A4B_C_SIG50; NS_T46A4A_SIG_BASIC];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&0,z]) (\v. &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_LE THEN
      SIMP_TAC[NS_T46A4B_C_INTEGRABLE; NS_T46A4B_C_SIG50; NS_T46A4B_C_CONST;
               NS_T46A4A_SIG_BASIC];
      ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THEN REAL_ARITH_TAC]]);;

let NS_T46A4B_RAMP_LOWER = prove
 (`!z. &1 / &50 <= z ==> z - &1 / &50 <= ns_l49r_ramp z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_ramp] THEN
  MP_TAC(ISPECL [`\v. ns_l49_sig(&50 * v)`; `&0`; `z:real`; `&1 / &50`] REAL_INTEGRAL_COMBINE) THEN
  ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE; NS_T46A4B_C_SIG50] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ b = z - &1 / &50 ==> z - &1 / &50 <= a + b`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_POS THEN
    SIMP_TAC[NS_T46A4B_C_INTEGRABLE; NS_T46A4B_C_SIG50; NS_T46A4A_SIG_BASIC];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&1 / &50,z]) (\v. &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4A_SIG1 THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THEN REAL_ARITH_TAC]]);;

let NS_T46A4B_R0_BOUNDS = prove
 (`!z. &0 <= ns_l49r_R0 z /\ ns_l49r_R0 z <= abs z /\ ns_l49r_R0 z <= &11`,
  GEN_TAC THEN ASM_CASES_TAC `z <= &0 \/ &11 <= z` THENL
   [FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_SIMP_TAC[NS_T46A4A_R0] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_R0] THEN
  MP_TAC(SPEC `z - &10` NS_T46A4A_SIG_BASIC) THEN
  MP_TAC(SPEC `z:real` NS_T46A4B_RAMP_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`ns_l49r_ramp z`,`r:real`) THEN SPEC_TAC(`ns_l49_sig(z - &10)`,`s:real`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `r * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `r * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let NS_T46A4B_R0_LOWER = prove
 (`!z. &1 / &50 <= z /\ z <= &10 ==> z - &1 / &50 <= ns_l49r_R0 z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_R0] THEN
  SUBGOAL_THEN `ns_l49_sig(z - &10) = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46A4A_SIG0 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_RZERO; REAL_MUL_RID] THEN
  MATCH_MP_TAC NS_T46A4B_RAMP_LOWER THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4B_F_MUL = prove
 (`!eta. ns_l49r_f eta * (&1 + eta pow 2) = &1`,
  GEN_TAC THEN REWRITE_TAC[ns_l49r_f] THEN MATCH_MP_TAC REAL_MUL_LINV THEN
  MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f2: the integration toolkit: substitution x = e^y, exponential *)
(* integrals on intervals and half-lines, translation and scaling, support *)
(* restriction, and the exponential moments of the width-3/10 bump.        *)
(* ========================================================================= *)

let NS_T46A4B_LOGSUB = prove
 (`!phi a b. &0 < a /\ a <= b /\ ns_a4b_C phi
     ==> ((\t. phi(log t)) has_real_integral
          real_integral (real_interval[log a,log b]) (\y. phi y * exp y)) (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\t. (phi:real->real)(log t)) real_continuous_on real_interval[a,b]` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
    SUBGOAL_THEN `(\t. (phi:real->real)(log t)) = phi o log` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_COMPOSE THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_AT_LOG THEN ASM_REAL_ARITH_TAC;
                    RULE_ASSUM_TAC(REWRITE_RULE[ns_a4b_C]) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. (phi:real->real)(log t)`; `exp`; `exp`; `log a`; `log b`;
                 `a:real`; `b:real`; `{}:real->bool`] HAS_REAL_INTEGRAL_SUBSTITUTION) THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EXP_LOG; COUNTABLE_EMPTY; DIFF_EMPTY; HAS_REAL_DERIVATIVE_EXP; LOG_EXP;
               REAL_CONTINUOUS_ON_EXP; LOG_MONO_LE_IMP] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `a = exp(log a)` (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
       [ASM_SIMP_TAC[EXP_LOG]; ASM_REWRITE_TAC[REAL_EXP_MONO_LE]];
      SUBGOAL_THEN `b = exp(log b)` (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THENL
       [ASM_SIMP_TAC[EXP_LOG]; ASM_REWRITE_TAC[REAL_EXP_MONO_LE]]];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN
  MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]);;

let NS_T46A4B_EXP_INT = prove
 (`!c a b. ~(c = &0) /\ a <= b
           ==> ((\t. exp(c * t)) has_real_integral ((exp(c * b) - exp(c * a)) / c))
               (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. exp(c * t) / c`; `\t. exp(c * t)`; `a:real`; `b:real`]
                REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[real_div; GSYM REAL_SUB_RDISTRIB] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  REAL_DIFF_TAC THEN UNDISCH_TAC `~(c = &0)` THEN CONV_TAC REAL_FIELD);;

let NS_T46A4B_HALFLINE_SPLIT = prove
 (`!g i j a b. a <= b /\ (g has_real_integral i) (real_interval[a,b]) /\
               (g has_real_integral j) {x | b <= x}
               ==> (g has_real_integral (i + j)) {x | a <= x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x:real | a <= x} = real_interval[a,b] UNION {x | b <= x}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{b:real}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL; IN_SING] THEN
  REAL_ARITH_TAC);;

let NS_T46A4B_EXP_HALFLINE = prove
 (`!K s b. &0 < s
           ==> ((\y. K * exp(--(s * y))) has_real_integral (K * exp(--(s * b)) / s)) {y | b <= y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real`; `b:real`] NS_EXP_HALFLINE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `K / s` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_T46A4B_TAIL_INT = prove
 (`!g K s a b. a <= b /\ &0 < s /\ ns_a4b_C g /\ (!y. b <= y ==> g y = K * exp(--(s * y)))
               ==> (g has_real_integral
                    (real_integral (real_interval[a,b]) g + K * exp(--(s * b)) / s))
                   {y | a <= y}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4B_HALFLINE_SPLIT THEN
  EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE];
    MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\y. K * exp(--(s * y))` THEN
    ASM_SIMP_TAC[NS_T46A4B_EXP_HALFLINE; IN_ELIM_THM]]);;

let NS_T46A4B_TRANSLATE = prove
 (`!g a b c. a <= b /\ ns_a4b_C g
             ==> ((\t. g(t + c)) has_real_integral
                  real_integral (real_interval[a + c,b + c]) g) (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `real_integral (real_interval[a + c,b + c]) g`;
                 `a + c`; `b + c`; `&1`; `c:real`] HAS_REAL_INTEGRAL_AFFINITY) THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_INTEGRAL; NS_T46A4B_C_INTEGRABLE] THEN
  REWRITE_TAC[REAL_ARITH `~(&1 = &0)`; REAL_ABS_1; REAL_INV_1; REAL_MUL_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_ARITH `x - c = &1 * x + --c`; IMAGE_AFFINITY_REAL_INTERVAL] THEN
  REWRITE_TAC[REAL_INTERVAL_EQ_EMPTY; REAL_POS] THEN
  COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&1 * (x + c) + --c = x`]);;

let NS_T46A4B_SCALE = prove
 (`!g a b m. &0 < m /\ a <= b /\ ns_a4b_C g
             ==> ((\t. g(m * t)) has_real_integral
                  (inv m * real_integral (real_interval[m * a,m * b]) g)) (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `real_integral (real_interval[m * a,m * b]) g`;
                 `m * a`; `m * b`; `m:real`; `&0`] HAS_REAL_INTEGRAL_AFFINITY) THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_INTEGRAL; NS_T46A4B_C_INTEGRABLE; REAL_LT_IMP_NZ] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < m ==> abs m = m`; REAL_ADD_RID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(\x. inv m * (x - &0)) = (\x. inv m * x + &0)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IMAGE_AFFINITY_REAL_INTERVAL; REAL_INTERVAL_EQ_EMPTY] THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_ADD_RID] THEN
  COND_CASES_TAC THENL
   [UNDISCH_TAC `m * b < m * a` THEN ASM_SIMP_TAC[REAL_LT_LMUL_EQ] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_LID]]);;

let NS_T46A4B_SUPPORT = prove
 (`!g a b c d. a <= c /\ c <= d /\ d <= b /\ ns_a4b_C g /\
               (!x. a <= x /\ x <= c ==> g x = &0) /\ (!x. d <= x /\ x <= b ==> g x = &0)
               ==> real_integral (real_interval[a,b]) g = real_integral (real_interval[c,d]) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c <= b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real->real`; `a:real`; `b:real`; `c:real`] REAL_INTEGRAL_COMBINE) THEN
  MP_TAC(ISPECL [`g:real->real`; `c:real`; `b:real`; `d:real`] REAL_INTEGRAL_COMBINE) THEN
  ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE] THEN
  SUBGOAL_THEN `real_integral (real_interval[a,c]) g = &0 /\
                real_integral (real_interval[d,b]) g = &0` (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4B_INT_ZERO THEN ASM_REWRITE_TAC[];
    REAL_ARITH_TAC]);;

(* The exponential moment of a function h of the bump (h = id, square):    *)
(* bmh h s = (3/10) int_0^1 exp((3/10) s (v - 1/2)) h(bump v) dv.          *)
let ns_a4b_bmh = new_definition
 `ns_a4b_bmh (h:real->real) s =
    &3 / &10 * real_integral (real_interval[&0,&1])
                 (\v. exp(&3 / &10 * s * (v - &1 / &2)) * h(ns_l49r_bump v))`;;

let NS_T46A4B_BUMPH_EXP_INT = prove
 (`!(h:real->real) K s y0 c a b.
     ns_a4b_C h /\ h(&0) = &0 /\ a <= c - &3 / &20 /\ c + &3 / &20 <= b
     ==> real_integral (real_interval[a,b])
           (\y. K * exp(s * (y - y0)) * h(ns_l49r_bumpc c (&3 / &10) y)) =
         K * exp(s * (c - y0)) * ns_a4b_bmh h s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4b_C (\y. K * exp(s * (y - y0)) * (h:real->real)(ns_l49r_bumpc c (&3 / &10) y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real->real`; `ns_l49r_bumpc c (&3 / &10)`] NS_T46A4B_C_COMPOSE) THEN
    ASM_SIMP_TAC[NS_T46A4B_C_BUMPC0; REAL_ARITH `&0 < &3 / &10`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y. K * exp(s * (y - y0)) * (h:real->real)(ns_l49r_bumpc c (&3 / &10) y)`;
                 `a:real`; `b:real`; `c - &3 / &20`; `c + &3 / &20`] NS_T46A4B_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ns_l49r_bumpc c (&3 / &10) x = &0` (fun th -> ASM_REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
    MP_TAC(ISPECL [`c:real`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
    REWRITE_TAC[REAL_ARITH `&0 < &3 / &10`] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o SPEC `x:real` o CONJUNCT2) THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  ABBREV_TAC `Fb = \v. exp(&3 / &10 * s * (v - &1 / &2)) * (h:real->real)(ns_l49r_bump v)` THEN
  SUBGOAL_THEN `ns_a4b_C Fb` ASSUME_TAC THENL
   [EXPAND_TAC "Fb" THEN MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real->real`; `ns_l49r_bump`] NS_T46A4B_C_COMPOSE) THEN
    ASM_REWRITE_TAC[NS_T46A4B_C_BUMP0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fb:real->real`; `real_integral (real_interval[&0,&1]) Fb`;
                 `&0`; `&1`; `&10 / &3`; `&1 / &2 - &10 / &3 * c`] HAS_REAL_INTEGRAL_AFFINITY) THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_INTEGRAL; NS_T46A4B_C_INTEGRABLE] THEN
  REWRITE_TAC[REAL_ARITH `~(&10 / &3 = &0)`] THEN
  SUBGOAL_THEN `IMAGE (\x. inv(&10 / &3) * (x - (&1 / &2 - &10 / &3 * c))) (real_interval[&0,&1]) =
                real_interval[c - &3 / &20,c + &3 / &20]` SUBST1_TAC THENL
   [SUBGOAL_THEN `(\x. inv(&10 / &3) * (x - (&1 / &2 - &10 / &3 * c))) =
                  (\x. &3 / &10 * x + (c - &3 / &20))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REWRITE_TAC[IMAGE_AFFINITY_REAL_INTERVAL; REAL_INTERVAL_EQ_EMPTY] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_ADD_LID] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CONS_11; PAIR_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `K * exp(s * (c - y0))` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real` THEN EXPAND_TAC "Fb" THEN
    REWRITE_TAC[ns_l49r_bumpc] THEN
    SUBGOAL_THEN `&10 / &3 * y + &1 / &2 - &10 / &3 * c = (y - c) / (&3 / &10) + &1 / &2`
    SUBST1_TAC THENL [CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `exp(s * (y - y0)) = exp(s * (c - y0)) *
                  exp(&3 / &10 * s * (((y - c) / (&3 / &10) + &1 / &2) - &1 / &2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN CONV_TAC REAL_FIELD;
      REAL_ARITH_TAC];
    REWRITE_TAC[ns_a4b_bmh] THEN EXPAND_TAC "Fb" THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC]);;

(* Elementary bounds for integrals of continuous functions.                *)
let NS_T46A4B_INT_UPPER = prove
 (`!g a b M. a <= b /\ ns_a4b_C g /\ (!x. a <= x /\ x <= b ==> g x <= M)
             ==> real_integral (real_interval[a,b]) g <= M * (b - a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[a,b]) (\x. M)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_LE THEN
    ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE; NS_T46A4B_C_CONST; IN_REAL_INTERVAL];
    ASM_SIMP_TAC[REAL_INTEGRAL_CONST; REAL_LE_REFL]]);;

let NS_T46A4B_INT_LOWER = prove
 (`!g a b m. a <= b /\ ns_a4b_C g /\ (!x. a <= x /\ x <= b ==> m <= g x)
             ==> m * (b - a) <= real_integral (real_interval[a,b]) g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[a,b]) (\x. m)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_INTEGRAL_CONST; REAL_LE_REFL];
    MATCH_MP_TAC REAL_INTEGRAL_LE THEN
    ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE; NS_T46A4B_C_CONST; IN_REAL_INTERVAL]]);;

let NS_T46A4B_INT_ABS = prove
 (`!g a b M. a <= b /\ ns_a4b_C g /\ (!x. a <= x /\ x <= b ==> abs(g x) <= M)
             ==> abs(real_integral (real_interval[a,b]) g) <= M * (b - a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[a,b]) (\x. M)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN
    ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE; NS_T46A4B_C_CONST; IN_REAL_INTERVAL];
    ASM_SIMP_TAC[REAL_INTEGRAL_CONST; REAL_LE_REFL]]);;

let NS_T46A4B_INT_POS = prove
 (`!g a b. ns_a4b_C g /\ (!x. a <= x /\ x <= b ==> &0 <= g x)
           ==> &0 <= real_integral (real_interval[a,b]) g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_POS THEN
  ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE; IN_REAL_INTERVAL]);;

let NS_T46A4B_INT_LOWER_MID = prove
 (`!g a b c d m.
     a <= c /\ c <= d /\ d <= b /\ ns_a4b_C g /\
     (!x. a <= x /\ x <= b ==> &0 <= g x) /\ (!x. c <= x /\ x <= d ==> m <= g x)
     ==> m * (d - c) <= real_integral (real_interval[a,b]) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c <= b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real->real`; `a:real`; `b:real`; `c:real`] REAL_INTEGRAL_COMBINE) THEN
  MP_TAC(ISPECL [`g:real->real`; `c:real`; `b:real`; `d:real`] REAL_INTEGRAL_COMBINE) THEN
  ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `c:real`; `d:real`; `m:real`] NS_T46A4B_INT_LOWER) THEN
  MP_TAC(ISPECL [`g:real->real`; `a:real`; `c:real`] NS_T46A4B_INT_POS) THEN
  MP_TAC(ISPECL [`g:real->real`; `d:real`; `b:real`] NS_T46A4B_INT_POS) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
                  DISCH_TAC] THEN
  ANTS_TAC THENL [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
                  DISCH_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* Bounds on the bump moments.                                              *)
let NS_T46A4B_EXPLIN_BOUNDS = prove
 (`!s v. &0 <= v /\ v <= &1
         ==> exp(--abs s) <= exp(&3 / &10 * s * (v - &1 / &2)) /\
             exp(&3 / &10 * s * (v - &1 / &2)) <= exp(abs s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `abs(&3 / &10 * s * (v - &1 / &2)) <= abs s` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs s * abs(v - &1 / &2) <= abs s * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `s:real` REAL_ABS_POS) THEN
      MP_TAC(SPEC `v - &1 / &2` REAL_ABS_POS) THEN
      REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NUM] THEN REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

let NS_T46A4B_BM_BOUNDS = prove
 (`!s. &3 / &20 * exp(--(&32)) * exp(--abs s) <= ns_a4b_bmh (\u. u) s /\
       ns_a4b_bmh (\u. u) s <= exp(abs s) /\
       &3 / &20 * exp(--(&64)) * exp(--abs s) <= ns_a4b_bmh (\u. u pow 2) s /\
       ns_a4b_bmh (\u. u pow 2) s <= exp(abs s)`,
  GEN_TAC THEN REWRITE_TAC[ns_a4b_bmh] THEN
  SUBGOAL_THEN `!v. &1 / &4 <= v /\ v <= &3 / &4
                    ==> exp(--(&32)) <= ns_l49r_bump v /\ exp(--(&64)) <= ns_l49r_bump v pow 2`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_T46A4B_BUMP_LOWER) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `exp(--(&64)) = exp(--(&32)) pow 2` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v. &0 <= ns_l49r_bump v /\ ns_l49r_bump v <= &1 /\
                    &0 <= ns_l49r_bump v pow 2 /\ ns_l49r_bump v pow 2 <= &1`
  ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC NS_T46A4A_BUMP THEN DISCH_THEN(MP_TAC o SPEC `v:real` o CONJUNCT2) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_1_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. ns_a4b_C (\v. exp(&3 / &10 * s * (v - &1 / &2)) * ns_l49r_bump v pow k)`
  ASSUME_TAC THENL [GEN_TAC THEN NS_T46A4B_C_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_a4b_C (\v. exp(&3 / &10 * s * (v - &1 / &2)) * ns_l49r_bump v)`
  ASSUME_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\v. exp(&3 / &10 * s * (v - &1 / &2)) * ns_l49r_bump v`; `&0`; `&1`;
                   `&1 / &4`; `&3 / &4`; `exp(--abs s) * exp(--(&32))`] NS_T46A4B_INT_LOWER_MID) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THEN
      REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
        MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        MP_TAC(SPECL [`s:real`; `x:real`] NS_T46A4B_EXPLIN_BOUNDS) THEN
        ASM_SIMP_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
      REAL_ARITH_TAC];
    MP_TAC(ISPECL [`\v. exp(&3 / &10 * s * (v - &1 / &2)) * ns_l49r_bump v`; `&0`; `&1`;
                   `exp(abs s)`] NS_T46A4B_INT_UPPER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_POS] THEN REPEAT STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_EXP_POS_LE; NS_T46A4B_EXPLIN_BOUNDS];
      MP_TAC(SPEC `abs s` REAL_EXP_POS_LT) THEN REAL_ARITH_TAC];
    MP_TAC(ISPECL [`\v. exp(&3 / &10 * s * (v - &1 / &2)) * ns_l49r_bump v pow 2`; `&0`; `&1`;
                   `&1 / &4`; `&3 / &4`; `exp(--abs s) * exp(--(&64))`] NS_T46A4B_INT_LOWER_MID) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THEN
      REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
        MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        MP_TAC(SPECL [`s:real`; `x:real`] NS_T46A4B_EXPLIN_BOUNDS) THEN
        ASM_SIMP_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
      REAL_ARITH_TAC];
    MP_TAC(ISPECL [`\v. exp(&3 / &10 * s * (v - &1 / &2)) * ns_l49r_bump v pow 2`; `&0`; `&1`;
                   `exp(abs s)`] NS_T46A4B_INT_UPPER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_POS] THEN REPEAT STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_EXP_POS_LE; NS_T46A4B_EXPLIN_BOUNDS];
      MP_TAC(SPEC `abs s` REAL_EXP_POS_LT) THEN REAL_ARITH_TAC]]);;

(* Generalize the integrals of the goal to variables, identifying           *)
(* alpha-variants (copied from NS_BP_GEN_INTEGRALS_TAC of ns_t46_asm.ml,     *)
(* renamed): REAL_ARITH sees alpha-variant integrals as distinct atoms.      *)
let NS_T46A4B_GEN_INTEGRALS_TAC (asl,w as gl) =
  let is_int t = is_comb t &&
                 (try fst(dest_const(fst(strip_comb t))) = "real_integral" with Failure _ -> false) &&
                 length(snd(strip_comb t)) = 2 in
  let ints = find_terms is_int w in
  let ints = itlist (fun t acc -> if exists (aconv t) acc then acc else t::acc) ints [] in
  let ints = filter (fun t -> frees t = intersect (frees t) (frees w)) ints in
  (MAP_EVERY (fun (t,i) -> SPEC_TAC(t, mk_var("ri_" ^ string_of_int i, `:real`)))
             (zip ints (1--length ints)) THEN REPEAT GEN_TAC) gl;;

(* ========================================================================= *)
(* Fragment f3: the profile on the stages, in the log coordinate y, under  *)
(* the basic conditions ns_a4b_B (those of SCHEDULE); continuity in y.     *)
(* ========================================================================= *)

let ns_a4b_B = new_definition
 `ns_a4b_B Md lam h <=>
    &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
    &4 <= ns_l49r_T7 lam h`;;

let NS_T46A4B_STAGES = prove
 (`!Md lam h.
     ns_a4b_B Md lam h
     ==> &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
         &4 <= ns_l49r_T7 lam h /\ h < &1 / &2000 /\
         &1 <= log(inv lam) /\ &60 <= ns_l49r_Tw lam /\ &0 < ns_l49r_Tl h /\
         &1 < exp Md /\ exp Md + &10 = ns_l49r_Td Md /\ &11 < ns_l49r_Td Md /\
         ns_l49r_Td Md + &2 + ns_l49r_Tw lam = ns_l49r_yps Md lam /\
         &13000 < &13 / lam /\
         ns_l49r_yps Md lam + &13 / lam = ns_l49r_yend Md lam /\
         ns_l49r_yend Md lam + &200 + &30 * log(inv lam) = ns_l49r_yrel Md lam /\
         ns_l49r_yrel Md lam + &2 + ns_l49r_Tl h = ns_l49r_yre Md lam h /\
         ns_l49r_yre Md lam h + ns_l49r_T7 lam h = ns_l49r_ytail Md lam h /\
         &0 < ns_l49r_rho h /\ ns_l49r_rho h < &1 / &1000`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_a4b_B] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_l49r_ytail; ns_l49r_rho] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46A4B_A_HOLD = prove
 (`!Md Pstar lam h y.
     ns_a4b_B Md lam h /\ ns_l49r_Td Md + &2 <= y /\ y <= ns_l49r_yrel Md lam
     ==> ns_l49r_A Md Pstar lam h y =
         ns_l49r_cpatch Md Pstar lam h * exp(--(&1 / &2 + lam) * y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_L0_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `ns_l49r_Td Md + &2`; `y:real`; `--lam`]
               NS_T46A4A_LA_AFFINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[ns_l49r_cpatch; ns_l49r_A] THEN
  SUBGOAL_THEN `exp(ns_l49r_LA Md lam h (ns_l49r_Td Md + &2) +
                    (--lam - &1 / &2) * (y - (ns_l49r_Td Md + &2))) =
                exp(ns_l49r_LA Md lam h (ns_l49r_Td Md + &2)) *
                exp((&1 / &2 + lam) * (ns_l49r_Td Md + &2)) *
                exp(--(&1 / &2 + lam) * y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_T46A4B_A_TAIL = prove
 (`!Md Pstar lam h y.
     ns_a4b_B Md lam h /\ ns_l49r_yre Md lam h <= y
     ==> ns_l49r_A Md Pstar lam h y =
         ns_l49r_A Md Pstar lam h (ns_l49r_yre Md lam h) *
         exp(--(&1 / &2 + h) * (y - ns_l49r_yre Md lam h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_L0_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `ns_l49r_yre Md lam h`; `y:real`; `--h`]
               NS_T46A4A_LA_AFFINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[ns_l49r_A; GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* The eta-shape and the terminal factor on the stages.                    *)
let NS_T46A4B_SH_TM = prove
 (`!Md lam h y eta.
     ns_a4b_B Md lam h
     ==> (y <= ns_l49r_yend Md lam ==> ns_l49r_Sh Md lam y eta = ns_l49r_f eta) /\
         (ns_l49r_yend Md lam + &200 <= y ==> ns_l49r_Sh Md lam y eta = &1 / &2) /\
         (y <= ns_l49r_ytail Md lam h + &1 ==> ns_l49r_Tm Md lam h y = &1) /\
         (ns_l49r_ytail Md lam h + &3 <= y
          ==> ns_l49r_Tm Md lam h y = inv(&1 - ns_l49r_rho h)) /\
         &1 <= ns_l49r_Tm Md lam h y /\ ns_l49r_Tm Md lam h y <= inv(&1 - ns_l49r_rho h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4A_TM_VALUES) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ns_l49r_Sh] THEN
    SUBGOAL_THEN `ns_l49r_th Md lam y = &1` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    REWRITE_TAC[ns_l49r_Sh] THEN
    SUBGOAL_THEN `ns_l49r_th Md lam y = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_l49r_Tm; real_div] THEN
    SUBGOAL_THEN `ns_l49_fo (ns_l49r_rho h) (y - ns_l49r_ytail Md lam h) = &1` SUBST1_TAC THENL
     [MP_TAC(SPEC `ns_l49r_rho h` NS_T46A4A_FO) THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    REWRITE_TAC[ns_l49r_Tm] THEN
    MP_TAC(SPEC `ns_l49r_rho h` NS_T46A4A_FO) THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y - ns_l49r_ytail Md lam h` o
      C MP (MATCH_MP REAL_LT_IMP_LE (ASSUME `&0 < ns_l49r_rho h`))) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `r < &1 / &1000 ==> &0 < &1 - r`] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_l49r_Tm; real_div] THEN
    MP_TAC(SPEC `ns_l49r_rho h` NS_T46A4A_FO) THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y - ns_l49r_ytail Md lam h` o
      C MP (MATCH_MP REAL_LT_IMP_LE (ASSUME `&0 < ns_l49r_rho h`))) THEN
    STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
    ASM_REAL_ARITH_TAC]);;

(* The profile E (template, any angular coefficients) on the stages.       *)
let NS_T46A4B_E_STAGES = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) y eta.
     ns_a4b_B Md lam h
     ==> (y <= ns_l49r_ytail Md lam h + &1
          ==> ns_l49r_Et Md Pstar lam h a1 a2 y eta =
              ns_l49r_A Md Pstar lam h y * ns_l49r_Sh Md lam y eta *
              (&1 + a1 eta * ns_l49r_B1 Md lam y + a2 eta * ns_l49r_B2 Md lam y)) /\
         (y <= ns_l49r_yend Md lam
          ==> ns_l49r_Et Md Pstar lam h a1 a2 y eta =
              ns_l49r_A Md Pstar lam h y * ns_l49r_f eta) /\
         (ns_l49r_yrel Md lam - &1 / &2 <= y
          ==> ns_l49r_Et Md Pstar lam h a1 a2 y eta =
              ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y / &2) /\
         ns_l49r_E0 Md Pstar lam h y eta =
         ns_l49r_A Md Pstar lam h y * ns_l49r_Sh Md lam y eta * ns_l49r_Tm Md lam h y /\
         (ns_l49r_yend Md lam + &200 <= y /\ y <= ns_l49r_ytail Md lam h + &1
          ==> ns_l49r_E0 Md Pstar lam h y eta = ns_l49r_A Md Pstar lam h y / &2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`; `eta:real`] NS_T46A4B_SH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4A_BUMPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_l49r_T7 lam h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(inv lam)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_Et; ns_l49r_E0] THEN REPEAT CONJ_TAC THEN TRY DISCH_TAC THENL
   [SUBGOAL_THEN `ns_l49r_Tm Md lam h y = &1` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_l49r_B1 Md lam y = &0 /\ ns_l49r_B2 Md lam y = &0`
    (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_l49r_Tm Md lam h y = &1 /\ ns_l49r_Sh Md lam y eta = ns_l49r_f eta`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_l49r_B1 Md lam y = &0 /\ ns_l49r_B2 Md lam y = &0`
    (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_l49r_Sh Md lam y eta = &1 / &2` (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_l49r_Tm Md lam h y = &1 /\ ns_l49r_Sh Md lam y eta = &1 / &2`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

(* The template U on the stages.                                            *)
let NS_T46A4B_U_STAGES = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) y eta.
     ns_a4b_B Md lam h
     ==> (y <= ns_l49r_yps Md lam
          ==> ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta = ns_l49r_k Md y * eta) /\
         (ns_l49r_yps Md lam <= y
          ==> ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta =
              ns_l49r_Et Md Pstar lam h a1 a2 y eta *
              ns_l49r_Rb lam Amp c1 c2 (y - ns_l49r_yps Md lam) eta) /\
         (ns_l49r_yend Md lam <= y
          ==> ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[ns_l49r_Ut] THEN
    SUBGOAL_THEN `ns_l49r_Rb lam Amp c1 c2 (y - ns_l49r_yps Md lam) eta = &0`
     (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO; REAL_ADD_RID]) THEN
    MATCH_MP_TAC NS_T46A4A_RB_ZERO THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_l49r_Ut] THEN
    SUBGOAL_THEN `ns_l49r_k Md y = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; REAL_ADD_LID]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPEC `lam:real` NS_T46A4A_STAGES) THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                  `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`]
                 NS_T46A4A_UT_VALUES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* Continuity of the template profile in y at fixed eta.                   *)
let NS_T46A4B_C_BUMPC3 = prove
 (`!c f. ns_a4b_C f ==> ns_a4b_C (\x. ns_l49r_bumpc c (&3 / &10) (f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_l49r_bumpc c (&3 / &10)`; `f:real->real`] NS_T46A4B_C_COMPOSE) THEN
  ASM_SIMP_TAC[NS_T46A4B_C_BUMPC0; REAL_ARITH `&0 < &3 / &10`]);;

let NS_T46A4B_C_ET = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) eta.
     ns_a4b_B Md lam h ==> ns_a4b_C (\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_LA0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_l49r_Et; ns_l49r_E0; ns_l49r_Sh; ns_l49r_th; ns_l49r_Tm; ns_l49r_B1;
              ns_l49r_B2] THEN
  REPEAT((MATCH_MP_TAC NS_T46A4B_C_ADD ORELSE MATCH_MP_TAC NS_T46A4B_C_SUB ORELSE
          MATCH_MP_TAC NS_T46A4B_C_MUL ORELSE MATCH_MP_TAC NS_T46A4B_C_SIG ORELSE
          MATCH_MP_TAC NS_T46A4B_C_FO ORELSE MATCH_MP_TAC NS_T46A4B_C_BUMPC3 ORELSE
          MATCH_MP_TAC NS_T46A4B_C_DIVC) THEN
         REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[ETA_AX; NS_T46A4B_C_CONST; NS_T46A4B_C_ID]);;

let NS_T46A4B_C_UT = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) eta.
     ns_a4b_B Md lam h
     ==> ns_a4b_C (\y. ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`; `eta:real`] NS_T46A4B_C_ET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `Md:real` NS_T46A4B_C_K0) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_l49r_Ut; ns_l49r_Rb; ns_l49r_b1; ns_l49r_b2] THEN
  REPEAT((MATCH_MP_TAC NS_T46A4B_C_ADD ORELSE MATCH_MP_TAC NS_T46A4B_C_SUB ORELSE
          MATCH_MP_TAC NS_T46A4B_C_MUL ORELSE MATCH_MP_TAC NS_T46A4B_C_R0 ORELSE
          MATCH_MP_TAC NS_T46A4B_C_BUMPC3) THEN
         REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[ETA_AX; NS_T46A4B_C_CONST; NS_T46A4B_C_ID]);;

(* ========================================================================= *)
(* Fragment f4: the five cumulative integrals in the log coordinate:        *)
(* for x >= 1 each is its explicit value on [0,1] (the reference powers)   *)
(* plus an integral over [0, log x] in y.                                   *)
(* ========================================================================= *)

(* The reference powers on [0,1] (one or two powers, a spike at 0).        *)
let NS_T46A4B_ZERO_ONE2 = prove
 (`!g c1 c2 a1 a2.
     -- &1 < a1 /\ -- &1 < a2 /\
     (!t. &0 < t /\ t <= &1 ==> g t = c1 * t rpow a1 + c2 * t rpow a2)
     ==> (g has_real_integral (c1 / (a1 + &1) + c2 / (a2 + &1))) (real_interval[&0,&1])`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN
  EXISTS_TAC `\t. c1 * t rpow a1 + c2 * t rpow a2` THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_DIFF; IN_REAL_INTERVAL; IN_SING] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`c1:real`; `a1:real`; `&1`] NS_T46A4A_POWER_INTEGRAL);
    MP_TAC(SPECL [`c2:real`; `a2:real`; `&1`] NS_T46A4A_POWER_INTEGRAL)] THEN
  ASM_REWRITE_TAC[REAL_POS; RPOW_ONE; real_div; REAL_MUL_LID]);;

(* For x >= 1 the integral over [0,x] is the [0,1] value plus a y-integral. *)
let NS_T46A4B_MOMENT_SPLIT = prove
 (`!g phi c0 x.
     &1 <= x /\ (g has_real_integral c0) (real_interval[&0,&1]) /\
     (!t. &1 <= t /\ t <= x ==> g t = phi(log t)) /\ ns_a4b_C phi
     ==> (g has_real_integral
          (c0 + real_integral (real_interval[&0,log x]) (\y. phi y * exp y)))
         (real_interval[&0,x])`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_COMBINE THEN
  EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `\t. (phi:real->real)(log t)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`phi:real->real`; `&1`; `x:real`] NS_T46A4B_LOGSUB) THEN
    ASM_REWRITE_TAC[LOG_1; REAL_LT_01]]);;

let NS_T46A4B_SQRT2X = prove
 (`!t. &0 < t ==> sqrt(&2 * t) = sqrt(&2) * exp(log t / &2)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[SQRT_MUL; REAL_POS; REAL_LT_IMP_LE; ASSUME `&0 < t`] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SQRT_UNIQUE THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  REWRITE_TAC[GSYM REAL_EXP_N] THEN
  SUBGOAL_THEN `&2 * log t / &2 = log t` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EXP_LOG]);;

let NS_T46A4B_EXP_HALF3 = prove
 (`!y. sqrt(&2) * exp(y / &2) * exp y = sqrt(&2) * exp(&3 * y / &2)`,
  GEN_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* Continuity of the y-integrands.                                          *)
let NS_T46A4B_C_HALFEXP = prove
 (`ns_a4b_C (\y. sqrt(&2) * exp(y / &2))`,
  MATCH_MP_TAC NS_T46A4B_C_MUL THEN REWRITE_TAC[NS_T46A4B_C_CONST] THEN
  MATCH_MP_TAC NS_T46A4B_C_EXP THEN MATCH_MP_TAC NS_T46A4B_C_DIVC THEN
  REWRITE_TAC[NS_T46A4B_C_ID]);;

(* The five moments of the template pair for x >= 1.                       *)
let NS_T46A4B_MOMENTS_X = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) x eta.
     ns_a4b_B Md lam h /\ &1 <= x
     ==> ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta =
         &4 * eta +
         real_integral (real_interval[&0,log x])
           (\y. ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta * exp y) /\
         ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
           x eta =
         &5 / &2 * sqrt(&2) * Pstar * ns_l49r_f eta * eta +
         real_integral (real_interval[&0,log x])
           (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta *
                ns_l49r_Et Md Pstar lam h a1 a2 y eta) /\
         ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
           x eta =
         &16 * eta pow 2 - &5 / &12 * Pstar pow 2 * ns_l49r_f eta pow 2 +
         real_integral (real_interval[&0,log x])
           (\y. (ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta pow 2 -
                 ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 / &2) * exp y) /\
         ns_momI (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
         &5 / &8 * sqrt(&2) * Pstar * ns_l49r_f eta +
         real_integral (real_interval[&0,log x])
           (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_Et Md Pstar lam h a1 a2 y eta) /\
         ns_momCp (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
         &5 / &2 * Pstar pow 2 * ns_l49r_f eta pow 2 +
         real_integral (real_interval[&0,log x])
           (\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 / &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  ABBREV_TAC `Ey = \y. ns_l49r_Et Md Pstar lam h a1 a2 y eta` THEN
  ABBREV_TAC `Uy = \y. ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta` THEN
  SUBGOAL_THEN `ns_a4b_C Ey /\ ns_a4b_C Uy` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Ey"; "Uy"] THEN ASM_SIMP_TAC[NS_T46A4B_C_ET; NS_T46A4B_C_UT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t /\ t <= &1
        ==> ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t eta =
              (&4 * eta) * t rpow &0 + &0 * t rpow &0 /\
            ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t eta =
              (sqrt(&2) * Pstar * ns_l49r_f eta) * t rpow (&3 / &5) + &0 * t rpow (&3 / &5) /\
            ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t eta *
            ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t eta =
              (&4 * eta * sqrt(&2) * Pstar * ns_l49r_f eta) * t rpow (&3 / &5) +
              &0 * t rpow (&3 / &5) /\
            ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t eta pow 2 -
            ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) t eta pow 2 / &2 =
              (&16 * eta pow 2) * t rpow &0 +
              (--((Pstar * ns_l49r_f eta) pow 2 / &2)) * t rpow (&1 / &5) /\
            ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t eta pow 2 =
              ((Pstar * ns_l49r_f eta) pow 2 / &2) * t rpow (--(&4 / &5)) +
              &0 * t rpow (--(&4 / &5))`
  (LABEL_TAC "pow") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`Pstar:real`; `ns_l49r_FT Md Pstar lam h a1 a2`;
                   `ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2`; `t:real`; `eta:real`]
                  NS_T46A4A_REF_POWERS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4A_REF_FORM THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t. &0 < t ==> ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t eta = Uy(log t)) /\
    (!t. &0 < t ==> ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) t eta = Ey(log t)) /\
    (!t. &0 < t ==> ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t eta =
                    sqrt(&2) * exp(log t / &2) * Ey(log t)) /\
    (!t. &0 < t ==> ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t eta pow 2 =
                    Ey(log t) pow 2 / (&2 * exp(log t)))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Ey"; "Uy"] THEN
    REWRITE_TAC[ns_l49r_FT; ns_l49r_UT; NS_T46A4A_UMAP] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NS_T46A4A_FMAP] THENL
     [ASM_SIMP_TAC[NS_T46A4B_SQRT2X] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_POW_DIV; SQRT_POW_2; REAL_LE_MUL; REAL_POS; REAL_LT_IMP_LE; EXP_LOG]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. &1 <= t ==> &0 < t` ASSUME_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_momM; ns_momJ; ns_momS; ns_momI; ns_momCp] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THENL
   [MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t eta`;
                   `Uy:real->real`; `&4 * eta`; `x:real`] NS_T46A4B_MOMENT_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t eta`;
                       `&4 * eta`; `&0`; `&0`; `&0`] NS_T46A4B_ZERO_ONE2) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
          CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
          USE_THEN "pow" (MP_TAC o SPEC `t:real`) THEN ANTS_TAC THENL
           [ASM_REWRITE_TAC[]; SIMP_TAC[]];
          ALL_TAC] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        REWRITE_TAC[REAL_ADD_RID; REAL_DIV_1];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
      EXPAND_TAC "Uy" THEN REWRITE_TAC[]];
    MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t eta *
                        ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t eta`;
                   `\y. (Uy:real->real) y * sqrt(&2) * exp(y / &2) * (Ey:real->real) y`;
                   `&5 / &2 * sqrt(&2) * Pstar * ns_l49r_f eta * eta`; `x:real`]
                  NS_T46A4B_MOMENT_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t eta *
                            ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t eta`;
                       `&4 * eta * sqrt(&2) * Pstar * ns_l49r_f eta`; `&0`;
                       `&3 / &5`; `&3 / &5`] NS_T46A4B_ZERO_ONE2) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
          CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
          USE_THEN "pow" (MP_TAC o SPEC `t:real`) THEN ANTS_TAC THENL
           [ASM_REWRITE_TAC[]; SIMP_TAC[]];
          ALL_TAC] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC NS_T46A4B_C_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC NS_T46A4B_C_MUL THEN REWRITE_TAC[NS_T46A4B_C_CONST] THEN
        MATCH_MP_TAC NS_T46A4B_C_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC NS_T46A4B_C_EXP THEN MATCH_MP_TAC NS_T46A4B_C_DIVC THEN
        REWRITE_TAC[NS_T46A4B_C_ID]];
      MAP_EVERY EXPAND_TAC ["Uy"; "Ey"] THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      MP_TAC(SPEC `x':real` NS_T46A4B_EXP_HALF3) THEN CONV_TAC REAL_RING];
    MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t eta pow 2 -
                        ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) t eta pow 2 / &2`;
                   `\y. (Uy:real->real) y pow 2 - (Ey:real->real) y pow 2 / &2`;
                   `&16 * eta pow 2 - &5 / &12 * Pstar pow 2 * ns_l49r_f eta pow 2`; `x:real`]
                  NS_T46A4B_MOMENT_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t eta pow 2 -
                            ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) t eta pow 2 / &2`;
                       `&16 * eta pow 2`; `--((Pstar * ns_l49r_f eta) pow 2 / &2)`;
                       `&0`; `&1 / &5`] NS_T46A4B_ZERO_ONE2) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
          CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
          USE_THEN "pow" (MP_TAC o SPEC `t:real`) THEN ANTS_TAC THENL
           [ASM_REWRITE_TAC[]; SIMP_TAC[]];
          ALL_TAC] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC NS_T46A4B_C_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_T46A4B_C_POW THEN ASM_REWRITE_TAC[ETA_AX];
          MATCH_MP_TAC NS_T46A4B_C_DIVC THEN MATCH_MP_TAC NS_T46A4B_C_POW THEN
          ASM_REWRITE_TAC[ETA_AX]]];
      MAP_EVERY EXPAND_TAC ["Uy"; "Ey"] THEN REWRITE_TAC[]];
    MP_TAC(ISPECL [`\t. ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t eta`;
                   `\y. sqrt(&2) * exp(y / &2) * (Ey:real->real) y`;
                   `&5 / &8 * sqrt(&2) * Pstar * ns_l49r_f eta`; `x:real`]
                  NS_T46A4B_MOMENT_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`\t. ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t eta`;
                       `sqrt(&2) * Pstar * ns_l49r_f eta`; `&0`;
                       `&3 / &5`; `&3 / &5`] NS_T46A4B_ZERO_ONE2) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
          CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
          USE_THEN "pow" (MP_TAC o SPEC `t:real`) THEN ANTS_TAC THENL
           [ASM_REWRITE_TAC[]; SIMP_TAC[]];
          ALL_TAC] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC NS_T46A4B_C_MUL THEN REWRITE_TAC[NS_T46A4B_C_CONST] THEN
        MATCH_MP_TAC NS_T46A4B_C_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC NS_T46A4B_C_EXP THEN MATCH_MP_TAC NS_T46A4B_C_DIVC THEN
        REWRITE_TAC[NS_T46A4B_C_ID]];
      EXPAND_TAC "Ey" THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      MP_TAC(SPEC `x':real` NS_T46A4B_EXP_HALF3) THEN CONV_TAC REAL_RING];
    MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t eta pow 2`;
                   `\y. (Ey:real->real) y pow 2 * inv(&2) * exp(--y)`;
                   `&5 / &2 * Pstar pow 2 * ns_l49r_f eta pow 2`; `x:real`]
                  NS_T46A4B_MOMENT_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t eta pow 2`;
                       `(Pstar * ns_l49r_f eta) pow 2 / &2`; `&0`;
                       `--(&4 / &5)`; `--(&4 / &5)`] NS_T46A4B_ZERO_ONE2) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
          CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
          USE_THEN "pow" (MP_TAC o SPEC `t:real`) THEN ANTS_TAC THENL
           [ASM_REWRITE_TAC[]; SIMP_TAC[]];
          ALL_TAC] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_EXP_NEG] THEN REWRITE_TAC[real_div; REAL_INV_MUL] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_T46A4B_C_POW THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
        MATCH_MP_TAC NS_T46A4B_C_MUL THEN REWRITE_TAC[NS_T46A4B_C_CONST] THEN
        MATCH_MP_TAC NS_T46A4B_C_EXP THEN REWRITE_TAC[NS_T46A4B_C_ETAS]];
      EXPAND_TAC "Ey" THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD; REAL_ADD_LINV; REAL_EXP_0] THEN
      REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* Fragment f5: the pulse corrections in closed form (pm_i, pj_i, det, the *)
(* affine coefficients of cc1, cc2) and Cramer's rule.                     *)
(* ========================================================================= *)

let NS_T46A4B_BUMP_EXP1 = prove
 (`!K s y0 c a b.
     a <= c - &3 / &20 /\ c + &3 / &20 <= b
     ==> real_integral (real_interval[a,b])
           (\y. K * exp(s * (y - y0)) * ns_l49r_bumpc c (&3 / &10) y) =
         K * exp(s * (c - y0)) * ns_a4b_bmh (\u. u) s /\
         real_integral (real_interval[a,b])
           (\y. K * exp(s * (y - y0)) * ns_l49r_bumpc c (&3 / &10) y pow 2) =
         K * exp(s * (c - y0)) * ns_a4b_bmh (\u. u pow 2) s`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`\u:real. u`; `K:real`; `s:real`; `y0:real`; `c:real`; `a:real`; `b:real`]
                  NS_T46A4B_BUMPH_EXP_INT);
    MP_TAC(ISPECL [`\u:real. u pow 2`; `K:real`; `s:real`; `y0:real`; `c:real`; `a:real`;
                   `b:real`] NS_T46A4B_BUMPH_EXP_INT)] THEN
  ASM_REWRITE_TAC[NS_T46A4B_C_ID] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN NS_T46A4B_C_TAC);;

(* The pulse corrections: pm_i = e^(s1 tau_i) beta(s1), pj_i likewise.      *)
let NS_T46A4B_PM_PJ = prove
 (`!lam. &0 < lam /\ lam < &1 / &1000
         ==> ns_l49r_pm1 lam = exp((&1 / &2 - lam) * (&13 / lam - &3)) *
                               ns_a4b_bmh (\u. u) (&1 / &2 - lam) /\
             ns_l49r_pm2 lam = exp((&1 / &2 - lam) * (&13 / lam - &1)) *
                               ns_a4b_bmh (\u. u) (&1 / &2 - lam) /\
             ns_l49r_pj1 lam = exp((&1 / &2 - &2 * lam) * (&13 / lam - &3)) *
                               ns_a4b_bmh (\u. u) (&1 / &2 - &2 * lam) /\
             ns_l49r_pj2 lam = exp((&1 / &2 - &2 * lam) * (&13 / lam - &1)) *
                               ns_a4b_bmh (\u. u) (&1 / &2 - &2 * lam)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&13000 < &13 / lam` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_pm1; ns_l49r_pm2; ns_l49r_pj1; ns_l49r_pj2; ns_l49r_pint;
              ns_l49r_b1; ns_l49r_b2] THEN
  SUBGOAL_THEN
   `!s c. &0 <= c - &3 / &20 /\ c + &3 / &20 <= &13 / lam
          ==> real_integral (real_interval[&0,&13 / lam])
                (\t. exp(s * t) * ns_l49r_bumpc c (&3 / &10) t) =
              exp(s * c) * ns_a4b_bmh (\u. u) s`
  (fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th THEN ASM_REAL_ARITH_TAC) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&1`; `s:real`; `&0`; `c:real`; `&0`; `&13 / lam`] NS_T46A4B_BUMP_EXP1) THEN
  ASM_REWRITE_TAC[REAL_SUB_RZERO; REAL_MUL_LID] THEN SIMP_TAC[]);;

(* Short names for the pulse constants.                                      *)
let ns_a4b_det = new_definition
 `ns_a4b_det lam = ns_l49r_pm1 lam * ns_l49r_pj2 lam - ns_l49r_pm2 lam * ns_l49r_pj1 lam`;;

let ns_a4b_KK = new_definition
 `ns_a4b_KK Md Pstar lam h =
    ns_l49r_Kp Md lam /
    (ns_l49r_A Md Pstar lam h (ns_l49r_yps Md lam) * exp(ns_l49r_yps Md lam))`;;

let ns_a4b_JJ = new_definition
 `ns_a4b_JJ Md Pstar lam h =
    ns_l49r_Jp Md Pstar lam h /
    (ns_l49r_A Md Pstar lam h (ns_l49r_yps Md lam) pow 2 * sqrt(&2) *
     exp(&3 * ns_l49r_yps Md lam / &2))`;;

let ns_a4b_al1 = new_definition
 `ns_a4b_al1 lam =
    (ns_l49r_pm2 lam * ns_l49r_pj0 lam - ns_l49r_pm0 lam * ns_l49r_pj2 lam) / ns_a4b_det lam`;;

let ns_a4b_al2 = new_definition
 `ns_a4b_al2 lam =
    (ns_l49r_pm0 lam * ns_l49r_pj1 lam - ns_l49r_pm1 lam * ns_l49r_pj0 lam) / ns_a4b_det lam`;;

let ns_a4b_ga1 = new_definition
 `ns_a4b_ga1 Md Pstar lam h =
    (ns_l49r_pm2 lam * ns_a4b_JJ Md Pstar lam h - ns_a4b_KK Md Pstar lam h * ns_l49r_pj2 lam) /
    ns_a4b_det lam`;;

let ns_a4b_ga2 = new_definition
 `ns_a4b_ga2 Md Pstar lam h =
    (ns_a4b_KK Md Pstar lam h * ns_l49r_pj1 lam - ns_l49r_pm1 lam * ns_a4b_JJ Md Pstar lam h) /
    ns_a4b_det lam`;;

(* cc1, cc2 are affine in the amplitude value, with eta (1 + eta^2) factor. *)
let NS_T46A4B_CC_AFFINE = prove
 (`!Md Pstar lam h A eta.
     ns_l49r_cc1 Md Pstar lam h A eta =
     ns_a4b_al1 lam * A + eta * (&1 + eta pow 2) * ns_a4b_ga1 Md Pstar lam h /\
     ns_l49r_cc2 Md Pstar lam h A eta =
     ns_a4b_al2 lam * A + eta * (&1 + eta pow 2) * ns_a4b_ga2 Md Pstar lam h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_l49r_cc1; ns_l49r_cc2; ns_l49r_rM; ns_l49r_rJ; ns_a4b_al1; ns_a4b_al2;
              ns_a4b_ga1; ns_a4b_ga2; ns_a4b_KK; ns_a4b_JJ; ns_a4b_det] THEN
  REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING);;

(* Cramer: the corrections solve the two linear moment conditions.          *)
let NS_T46A4B_CRAMER = prove
 (`!Md Pstar lam h A eta.
     ~(ns_a4b_det lam = &0)
     ==> ns_l49r_cc1 Md Pstar lam h A eta * ns_l49r_pm1 lam +
         ns_l49r_cc2 Md Pstar lam h A eta * ns_l49r_pm2 lam = ns_l49r_rM Md Pstar lam h A eta /\
         ns_l49r_cc1 Md Pstar lam h A eta * ns_l49r_pj1 lam +
         ns_l49r_cc2 Md Pstar lam h A eta * ns_l49r_pj2 lam = ns_l49r_rJ Md Pstar lam h A eta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_a4b_det] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_l49r_cc1; ns_l49r_cc2] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

(* The determinant in closed form; it is negative.                            *)
let NS_T46A4B_DET = prove
 (`!lam. &0 < lam /\ lam < &1 / &1000
         ==> ns_a4b_det lam =
             ns_a4b_bmh (\u. u) (&1 / &2 - lam) * ns_a4b_bmh (\u. u) (&1 / &2 - &2 * lam) *
             exp((&1 / &2 - lam) * (&13 / lam - &3) + (&1 / &2 - &2 * lam) * (&13 / lam - &1)) *
             (&1 - exp(&2 * lam)) /\
             ns_a4b_det lam < &0`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_PM_PJ) THEN
  SUBGOAL_THEN
   `ns_a4b_det lam =
    ns_a4b_bmh (\u. u) (&1 / &2 - lam) * ns_a4b_bmh (\u. u) (&1 / &2 - &2 * lam) *
    exp((&1 / &2 - lam) * (&13 / lam - &3) + (&1 / &2 - &2 * lam) * (&13 / lam - &1)) *
    (&1 - exp(&2 * lam))` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_a4b_det] THEN
    SUBGOAL_THEN
     `exp((&1 / &2 - lam) * (&13 / lam - &1)) * exp((&1 / &2 - &2 * lam) * (&13 / lam - &3)) =
      exp((&1 / &2 - lam) * (&13 / lam - &3) + (&1 / &2 - &2 * lam) * (&13 / lam - &1)) *
      exp(&2 * lam) /\
      exp((&1 / &2 - lam) * (&13 / lam - &3)) * exp((&1 / &2 - &2 * lam) * (&13 / lam - &1)) =
      exp((&1 / &2 - lam) * (&13 / lam - &3) + (&1 / &2 - &2 * lam) * (&13 / lam - &1))`
    MP_TAC THENL
     [CONJ_TAC THEN REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`exp((&1 / &2 - lam) * (&13 / lam - &3) + (&1 / &2 - &2 * lam) * (&13 / lam - &1))`,
             `E:real`) THEN
    SPEC_TAC(`exp((&1 / &2 - lam) * (&13 / lam - &1))`, `e1:real`) THEN
    SPEC_TAC(`exp((&1 / &2 - lam) * (&13 / lam - &3))`, `e2:real`) THEN
    SPEC_TAC(`exp((&1 / &2 - &2 * lam) * (&13 / lam - &1))`, `e3:real`) THEN
    SPEC_TAC(`exp((&1 / &2 - &2 * lam) * (&13 / lam - &3))`, `e4:real`) THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!s. &0 < ns_a4b_bmh (\u. u) s` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `&3 / &20 * exp(--(&32)) * exp(--abs s)` THEN
    REWRITE_TAC[NS_T46A4B_BM_BOUNDS] THEN
    SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT; REAL_ARITH `&0 < &3 / &20`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 < exp(&2 * lam)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < a * b * c * (e - &1) ==> a * b * c * (&1 - e) < &0`) THEN
  REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f6: M = J = 0 beyond xv (Cramer at the end of the pulse).      *)
(* ========================================================================= *)

let NS_T46A4B_C_RB = prove
 (`!lam (Amp:real->real) (c1:real->real) (c2:real->real) eta.
     ns_a4b_C (\t. ns_l49r_Rb lam Amp c1 c2 t eta)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49r_Rb; ns_l49r_b1; ns_l49r_b2] THEN
  REPEAT((MATCH_MP_TAC NS_T46A4B_C_ADD ORELSE MATCH_MP_TAC NS_T46A4B_C_MUL ORELSE
          MATCH_MP_TAC NS_T46A4B_C_R0 ORELSE MATCH_MP_TAC NS_T46A4B_C_BUMPC3) THEN
         REPEAT CONJ_TAC) THEN
  REWRITE_TAC[ETA_AX; NS_T46A4B_C_CONST; NS_T46A4B_C_ID; NS_T46A4B_C_ETAS]);;

(* Linearity of integrals of three continuous terms.                         *)
let NS_T46A4B_INT_LIN3 = prove
 (`!f1 f2 f3 c1 c2 c3 a b.
     ns_a4b_C f1 /\ ns_a4b_C f2 /\ ns_a4b_C f3
     ==> real_integral (real_interval[a,b]) (\t. c1 * f1 t + c2 * f2 t + c3 * f3 t) =
         c1 * real_integral (real_interval[a,b]) f1 +
         c2 * real_integral (real_interval[a,b]) f2 +
         c3 * real_integral (real_interval[a,b]) f3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f1:real->real) real_integrable_on real_interval[a,b] /\
                (f2:real->real) real_integrable_on real_interval[a,b] /\
                (f3:real->real) real_integrable_on real_interval[a,b]` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_LMUL; REAL_INTEGRABLE_ADD]);;

(* Linearity of the pulse moments in the amplitude functions.               *)
let NS_T46A4B_RB_PINT = prove
 (`!lam (Amp:real->real) (c1:real->real) (c2:real->real) eta s.
     ns_l49r_pint lam (\t. exp(s * t) * ns_l49r_Rb lam Amp c1 c2 t eta) =
     Amp eta * ns_l49r_pint lam (\t. exp(s * t) * ns_l49r_R0(lam * t)) +
     c1 eta * ns_l49r_pint lam (\t. exp(s * t) * ns_l49r_b1 lam t) +
     c2 eta * ns_l49r_pint lam (\t. exp(s * t) * ns_l49r_b2 lam t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49r_pint] THEN
  MP_TAC(ISPECL [`\t. exp(s * t) * ns_l49r_R0(lam * t)`; `\t. exp(s * t) * ns_l49r_b1 lam t`;
                 `\t. exp(s * t) * ns_l49r_b2 lam t`; `(Amp:real->real) eta`;
                 `(c1:real->real) eta`; `(c2:real->real) eta`; `&0`; `&13 / lam`]
                NS_T46A4B_INT_LIN3) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ns_l49r_b1; ns_l49r_b2] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC NS_T46A4B_C_MUL THEN
    (CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC]) THEN
    TRY(MATCH_MP_TAC NS_T46A4B_C_R0) THEN TRY(MATCH_MP_TAC NS_T46A4B_C_BUMPC3) THEN
    REWRITE_TAC[ETA_AX; NS_T46A4B_C_ID; NS_T46A4B_C_ETAS];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_l49r_Rb] THEN REAL_ARITH_TAC);;

(* The y-integral over the pulse, translated to t = y - yps.                 *)
let NS_T46A4B_PULSE_TRANSLATE = prove
 (`!Md lam g. ns_a4b_C g /\ &0 < lam
              ==> real_integral (real_interval[ns_l49r_yps Md lam,ns_l49r_yend Md lam])
                    (\y. g(y - ns_l49r_yps Md lam)) =
                  ns_l49r_pint lam g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_pint] THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL [`g:real->real`; `ns_l49r_yps Md lam`; `ns_l49r_yend Md lam`;
                 `--(ns_l49r_yps Md lam)`] NS_T46A4B_TRANSLATE) THEN
  ASM_REWRITE_TAC[GSYM real_sub; REAL_SUB_REFL; ns_l49r_yend] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> a <= a + x`) THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &13`];
    REWRITE_TAC[REAL_ARITH `(a + x) - a = x`]]);;

let NS_T46A4B_SPLIT3 = prove
 (`!g a b c d. a <= b /\ b <= c /\ c <= d /\ ns_a4b_C g
               ==> real_integral (real_interval[a,d]) g =
                   real_integral (real_interval[a,b]) g + real_integral (real_interval[b,c]) g +
                   real_integral (real_interval[c,d]) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `a:real`; `d:real`; `b:real`] REAL_INTEGRAL_COMBINE) THEN
  MP_TAC(ISPECL [`g:real->real`; `b:real`; `d:real`; `c:real`] REAL_INTEGRAL_COMBINE) THEN
  ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE] THEN
  SUBGOAL_THEN `b <= d /\ a <= d` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* Positions used below.                                                     *)
let NS_T46A4B_XV_POS = prove
 (`!Md lam h x. ns_a4b_B Md lam h /\ ns_l49r_xv Md lam <= x
                ==> &0 <= ns_l49r_yps Md lam /\ ns_l49r_Td Md + &2 <= ns_l49r_yps Md lam /\
                    ns_l49r_yps Md lam <= ns_l49r_yend Md lam /\
                    ns_l49r_yend Md lam <= ns_l49r_yrel Md lam /\
                    ns_l49r_yend Md lam <= log x /\ &1 <= x /\ &0 < x /\ exp Md <= ns_l49r_yps Md lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  SUBGOAL_THEN `&0 < ns_l49r_yend Md lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `ns_l49r_xv Md lam` THEN
    ASM_REWRITE_TAC[ns_l49r_xv] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC REAL_EXP_LT_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
  SUBGOAL_THEN `ns_l49r_yend Md lam = log(ns_l49r_xv Md lam)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_l49r_xv; LOG_EXP]; ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[ns_l49r_xv; REAL_EXP_POS_LT]);;

(* The algebra closing M(xv) and J(xv).                                        *)
let NS_T46A4B_ALG_MJ = prove
 (`!eta K Am p0 cp es ep Ap ff.
     &0 < Ap /\ &0 < ep /\ ff * (&1 + eta pow 2) = &1 /\ cp * es = Ap * ep
     ==> &4 * eta + eta * (K - &4) +
         (cp * ff * es) * (Am * p0 + (--(Am * p0) - eta * (&1 + eta pow 2) * K / (Ap * ep))) +
         &0 = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Ap = &0) /\ ~(ep = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

(* M = 0 beyond xv for the corrections of Cramer's rule.                    *)
let NS_T46A4B_M_XV = prove
 (`!Md Pstar lam h (Amp:real->real) (a1:real->real) (a2:real->real) x eta.
     ns_a4b_B Md lam h /\ &0 < Pstar /\ ns_l49r_xv Md lam <= x
     ==> ns_momM (ns_l49r_UT Md Pstar lam h Amp
                    (\e. ns_l49r_cc1 Md Pstar lam h (Amp e) e)
                    (\e. ns_l49r_cc2 Md Pstar lam h (Amp e) e) a1 a2) x eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `x:real`] NS_T46A4B_XV_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `c1f = \e. ns_l49r_cc1 Md Pstar lam h ((Amp:real->real) e) e` THEN
  ABBREV_TAC `c2f = \e. ns_l49r_cc2 Md Pstar lam h ((Amp:real->real) e) e` THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1f:real->real`; `c2f:real->real`; `a1:real->real`; `a2:real->real`;
                `x:real`; `eta:real`] NS_T46A4B_MOMENTS_X) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ABBREV_TAC `g = \y. ns_l49r_Ut Md Pstar lam h Amp c1f c2f a1 a2 y eta * exp y` THEN
  SUBGOAL_THEN `ns_a4b_C g` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC NS_T46A4B_C_MUL THEN
    ASM_SIMP_TAC[NS_T46A4B_C_UT; ETA_AX; NS_T46A4B_C_EXP0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:real->real`; `&0`; `ns_l49r_yps Md lam`; `ns_l49r_yend Md lam`; `log x`]
               NS_T46A4B_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1f:real->real`; `c2f:real->real`; `a1:real->real`; `a2:real->real`]
               NS_T46A4B_U_STAGES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `real_integral (real_interval[ns_l49r_yend Md lam,log x]) g = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_ZERO THEN EXPAND_TAC "g" THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,ns_l49r_yps Md lam]) g =
                eta * (ns_l49r_Kp Md lam - &4)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_l49r_Kp; REAL_ARITH `(&4 + x) - &4 = x`] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&0,ns_l49r_yps Md lam])
                  (\y. eta * (ns_l49r_k Md y * exp y))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN EXPAND_TAC "g" THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC NS_T46A4B_C_INTEGRABLE THEN
      MATCH_MP_TAC NS_T46A4B_C_MUL THEN ASM_SIMP_TAC[NS_T46A4B_C_K0; ETA_AX; NS_T46A4B_C_EXP0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[ns_l49r_yps Md lam,ns_l49r_yend Md lam]) g =
    (ns_l49r_cpatch Md Pstar lam h * ns_l49r_f eta * exp((&1 / &2 - lam) * ns_l49r_yps Md lam)) *
    ns_l49r_pint lam (\t. exp((&1 / &2 - lam) * t) * ns_l49r_Rb lam Amp c1f c2f t eta)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[ns_l49r_yps Md lam,ns_l49r_yend Md lam])
                  (\y. (ns_l49r_cpatch Md Pstar lam h * ns_l49r_f eta *
                        exp((&1 / &2 - lam) * ns_l49r_yps Md lam)) *
                       (\t. exp((&1 / &2 - lam) * t) * ns_l49r_Rb lam Amp c1f c2f t eta)
                       (y - ns_l49r_yps Md lam))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN EXPAND_TAC "g" THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                    `a2:real->real`; `x':real`; `eta:real`] NS_T46A4B_E_STAGES) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x':real`] NS_T46A4B_A_HOLD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `exp(--(&1 / &2 + lam) * x') * exp x' =
                    exp((&1 / &2 - lam) * ns_l49r_yps Md lam) *
                    exp((&1 / &2 - lam) * (x' - ns_l49r_yps Md lam))` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Md:real`; `lam:real`;
                   `\t. exp((&1 / &2 - lam) * t) * ns_l49r_Rb lam Amp c1f c2f t eta`]
                  NS_T46A4B_PULSE_TRANSLATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4B_C_MUL THEN
      REWRITE_TAC[NS_T46A4B_C_RB] THEN NS_T46A4B_C_TAC;
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC NS_T46A4B_C_INTEGRABLE THEN
    MATCH_MP_TAC NS_T46A4B_C_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_C_MUL THEN REWRITE_TAC[NS_T46A4B_C_RB] THEN NS_T46A4B_C_TAC;
      NS_T46A4B_C_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NS_T46A4B_RB_PINT; GSYM ns_l49r_pm0; GSYM ns_l49r_pm1; GSYM ns_l49r_pm2] THEN
  SUBGOAL_THEN `(c1f:real->real) eta * ns_l49r_pm1 lam + (c2f:real->real) eta * ns_l49r_pm2 lam =
                ns_l49r_rM Md Pstar lam h ((Amp:real->real) eta) eta` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c1f"; "c2f"] THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `(Amp:real->real) eta`;
                  `eta:real`] NS_T46A4B_CRAMER) THEN
    ANTS_TAC THENL
     [MP_TAC(SPEC `lam:real` NS_T46A4B_DET) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_rM] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_yps Md lam`]
               NS_T46A4B_A_HOLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC NS_T46A4B_ALG_MJ THEN
  REWRITE_TAC[NS_T46A4B_F_MUL; REAL_EXP_POS_LT] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_l49r_A] THEN ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_T46A4B_ALG_J = prove
 (`!eta J P Am p0 cp es e3 Ap ff r2.
     &0 < Ap /\ &0 < e3 /\ &0 < r2 /\ ff * (&1 + eta pow 2) = &1 /\
     cp pow 2 * es = Ap pow 2 * e3
     ==> &5 / &2 * r2 * P * ff * eta + (eta * ff) * (J - &5 / &2 * r2 * P) +
         (r2 * ff pow 2 * cp pow 2 * es) *
         (Am * p0 + (--(Am * p0) - eta * (&1 + eta pow 2) * J / (Ap pow 2 * r2 * e3))) +
         &0 = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Ap = &0) /\ ~(e3 = &0) /\ ~(r2 = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

(* J = 0 beyond xv for the corrections of Cramer's rule.                    *)
let NS_T46A4B_J_XV = prove
 (`!Md Pstar lam h (Amp:real->real) (a1:real->real) (a2:real->real) x eta.
     ns_a4b_B Md lam h /\ &0 < Pstar /\ ns_l49r_xv Md lam <= x
     ==> ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2)
           (ns_l49r_UT Md Pstar lam h Amp
              (\e. ns_l49r_cc1 Md Pstar lam h (Amp e) e)
              (\e. ns_l49r_cc2 Md Pstar lam h (Amp e) e) a1 a2) x eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `x:real`] NS_T46A4B_XV_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `c1f = \e. ns_l49r_cc1 Md Pstar lam h ((Amp:real->real) e) e` THEN
  ABBREV_TAC `c2f = \e. ns_l49r_cc2 Md Pstar lam h ((Amp:real->real) e) e` THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1f:real->real`; `c2f:real->real`; `a1:real->real`; `a2:real->real`;
                `x:real`; `eta:real`] NS_T46A4B_MOMENTS_X) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ABBREV_TAC `g = \y. sqrt(&2) * exp(&3 * y / &2) *
                      ns_l49r_Ut Md Pstar lam h Amp c1f c2f a1 a2 y eta *
                      ns_l49r_Et Md Pstar lam h a1 a2 y eta` THEN
  SUBGOAL_THEN `ns_a4b_C g` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL
     [NS_T46A4B_C_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46A4B_C_MUL THEN
    ASM_SIMP_TAC[NS_T46A4B_C_UT; NS_T46A4B_C_ET; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:real->real`; `&0`; `ns_l49r_yps Md lam`; `ns_l49r_yend Md lam`; `log x`]
               NS_T46A4B_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1f:real->real`; `c2f:real->real`; `a1:real->real`; `a2:real->real`]
               NS_T46A4B_U_STAGES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `real_integral (real_interval[ns_l49r_yend Md lam,log x]) g = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_ZERO THEN EXPAND_TAC "g" THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,ns_l49r_yps Md lam]) g =
                (eta * ns_l49r_f eta) * (ns_l49r_Jp Md Pstar lam h - &5 / &2 * sqrt(&2) * Pstar)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_l49r_Jp; REAL_ARITH `(a + x) - a = x`] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&0,ns_l49r_yps Md lam])
                  (\y. (eta * ns_l49r_f eta) *
                       (ns_l49r_k Md y * ns_l49r_A Md Pstar lam h y * sqrt(&2) *
                        exp(&3 * y / &2)))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN EXPAND_TAC "g" THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                    `a2:real->real`; `x':real`; `eta:real`] NS_T46A4B_E_STAGES) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `x' <= ns_l49r_yend Md lam` (fun th -> ASM_SIMP_TAC[th]) THENL
       [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC NS_T46A4B_C_INTEGRABLE THEN
      MATCH_MP_TAC NS_T46A4B_C_MUL THEN ASM_SIMP_TAC[NS_T46A4B_C_K0; ETA_AX] THEN
      MATCH_MP_TAC NS_T46A4B_C_MUL THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_LA0) THEN
      ASM_SIMP_TAC[ETA_AX] THEN DISCH_TAC THEN NS_T46A4B_C_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[ns_l49r_yps Md lam,ns_l49r_yend Md lam]) g =
    (sqrt(&2) * ns_l49r_f eta pow 2 * ns_l49r_cpatch Md Pstar lam h pow 2 *
     exp((&1 / &2 - &2 * lam) * ns_l49r_yps Md lam)) *
    ns_l49r_pint lam (\t. exp((&1 / &2 - &2 * lam) * t) * ns_l49r_Rb lam Amp c1f c2f t eta)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[ns_l49r_yps Md lam,ns_l49r_yend Md lam])
                  (\y. (sqrt(&2) * ns_l49r_f eta pow 2 * ns_l49r_cpatch Md Pstar lam h pow 2 *
                        exp((&1 / &2 - &2 * lam) * ns_l49r_yps Md lam)) *
                       (\t. exp((&1 / &2 - &2 * lam) * t) * ns_l49r_Rb lam Amp c1f c2f t eta)
                       (y - ns_l49r_yps Md lam))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN EXPAND_TAC "g" THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                    `a2:real->real`; `x':real`; `eta:real`] NS_T46A4B_E_STAGES) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x':real`] NS_T46A4B_A_HOLD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `exp(&3 * x' / &2) * exp(--(&1 / &2 + lam) * x') pow 2 =
                    exp((&1 / &2 - &2 * lam) * ns_l49r_yps Md lam) *
                    exp((&1 / &2 - &2 * lam) * (x' - ns_l49r_yps Md lam))` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Md:real`; `lam:real`;
                   `\t. exp((&1 / &2 - &2 * lam) * t) * ns_l49r_Rb lam Amp c1f c2f t eta`]
                  NS_T46A4B_PULSE_TRANSLATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4B_C_MUL THEN
      REWRITE_TAC[NS_T46A4B_C_RB] THEN NS_T46A4B_C_TAC;
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC NS_T46A4B_C_INTEGRABLE THEN
    MATCH_MP_TAC NS_T46A4B_C_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_C_MUL THEN REWRITE_TAC[NS_T46A4B_C_RB] THEN NS_T46A4B_C_TAC;
      NS_T46A4B_C_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NS_T46A4B_RB_PINT; GSYM ns_l49r_pj0; GSYM ns_l49r_pj1; GSYM ns_l49r_pj2] THEN
  SUBGOAL_THEN `(c1f:real->real) eta * ns_l49r_pj1 lam + (c2f:real->real) eta * ns_l49r_pj2 lam =
                ns_l49r_rJ Md Pstar lam h ((Amp:real->real) eta) eta` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c1f"; "c2f"] THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `(Amp:real->real) eta`;
                  `eta:real`] NS_T46A4B_CRAMER) THEN
    ANTS_TAC THENL
     [MP_TAC(SPEC `lam:real` NS_T46A4B_DET) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_rJ] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_yps Md lam`]
               NS_T46A4B_A_HOLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC NS_T46A4B_ALG_J THEN
  REWRITE_TAC[NS_T46A4B_F_MUL; REAL_EXP_POS_LT] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_l49r_A] THEN ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT];
    MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N; GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f7: the angular coefficients: the bump integrals p_i, q_i, r_i *)
(* in closed form, the discrepancy D = aD, and the algebra of the small    *)
(* root (the I condition and the pressure neutrality of the bumps).        *)
(* ========================================================================= *)

(* E at the start of the exterior transition and X H there.                 *)
let ns_a4b_er = new_definition
 `ns_a4b_er Md Pstar lam h =
    ns_l49r_cpatch Md Pstar lam h / &2 * exp(--(&1 / &2 + lam) * ns_l49r_yrel Md lam)`;;

let ns_a4b_Gr = new_definition
 `ns_a4b_Gr Md Pstar lam h =
    sqrt(&2) * exp(&3 * ns_l49r_yrel Md lam / &2) * ns_a4b_er Md Pstar lam h`;;

(* The window [yrel - 4, yrel] lies in the uniform hold.                      *)
let NS_T46A4B_WINDOW = prove
 (`!Md Pstar lam h y eta.
     ns_a4b_B Md lam h /\ ns_l49r_yrel Md lam - &4 <= y /\ y <= ns_l49r_yrel Md lam
     ==> ns_l49r_E0 Md Pstar lam h y eta =
         ns_a4b_er Md Pstar lam h * exp(--(&1 / &2 + lam) * (y - ns_l49r_yrel Md lam))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`; `y:real`; `eta:real`] NS_T46A4B_E_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_E0 Md Pstar lam h y eta = ns_l49r_A Md Pstar lam h y / &2`
  SUBST1_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_A_HOLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ns_a4b_er] THEN
  SUBGOAL_THEN `exp(--(&1 / &2 + lam) * y) =
                exp(--(&1 / &2 + lam) * ns_l49r_yrel Md lam) *
                exp(--(&1 / &2 + lam) * (y - ns_l49r_yrel Md lam))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* Exponential moments over the window [yrel - 4, yrel] of the bumps.      *)
let NS_T46A4B_WINT_EXP = prove
 (`!Md lam c K s (g:real->real).
      ns_l49r_yrel Md lam - &4 <= c - &3 / &20 /\ c + &3 / &20 <= ns_l49r_yrel Md lam /\
      (!y. ns_l49r_yrel Md lam - &4 <= y /\ y <= ns_l49r_yrel Md lam
           ==> g y = K * exp(s * (y - ns_l49r_yrel Md lam)))
      ==> ns_l49r_wint Md lam (\y. g y * ns_l49r_bumpc c (&3 / &10) y) =
          K * exp(s * (c - ns_l49r_yrel Md lam)) * ns_a4b_bmh (\u. u) s /\
          ns_l49r_wint Md lam (\y. g y * ns_l49r_bumpc c (&3 / &10) y pow 2) =
          K * exp(s * (c - ns_l49r_yrel Md lam)) * ns_a4b_bmh (\u. u pow 2) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_wint] THEN
  MP_TAC(SPECL [`K:real`; `s:real`; `ns_l49r_yrel Md lam`; `c:real`;
                `ns_l49r_yrel Md lam - &4`; `ns_l49r_yrel Md lam`] NS_T46A4B_BUMP_EXP1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

let NS_T46A4B_APQR = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h
     ==> ns_l49r_ap1 Md Pstar lam h =
         ns_a4b_Gr Md Pstar lam h * exp((&1 - lam) * --(&3)) * ns_a4b_bmh (\u. u) (&1 - lam) /\
         ns_l49r_ap2 Md Pstar lam h =
         ns_a4b_Gr Md Pstar lam h * exp((&1 - lam) * --(&1)) * ns_a4b_bmh (\u. u) (&1 - lam) /\
         ns_l49r_aq1 Md Pstar lam h =
         ns_a4b_er Md Pstar lam h pow 2 * exp(--(&1 + &2 * lam) * --(&3)) *
         ns_a4b_bmh (\u. u) (--(&1 + &2 * lam)) /\
         ns_l49r_aq2 Md Pstar lam h =
         ns_a4b_er Md Pstar lam h pow 2 * exp(--(&1 + &2 * lam) * --(&1)) *
         ns_a4b_bmh (\u. u) (--(&1 + &2 * lam)) /\
         ns_l49r_ar1 Md Pstar lam h =
         ns_a4b_er Md Pstar lam h pow 2 * exp(--(&1 + &2 * lam) * --(&3)) *
         ns_a4b_bmh (\u. u pow 2) (--(&1 + &2 * lam)) /\
         ns_l49r_ar2 Md Pstar lam h =
         ns_a4b_er Md Pstar lam h pow 2 * exp(--(&1 + &2 * lam) * --(&1)) *
         ns_a4b_bmh (\u. u pow 2) (--(&1 + &2 * lam))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  SUBGOAL_THEN
   `(!y. ns_l49r_yrel Md lam - &4 <= y /\ y <= ns_l49r_yrel Md lam
         ==> (\y. (sqrt(&2) * exp(&3 * y / &2)) * ns_l49r_E0 Md Pstar lam h y (&0)) y =
             ns_a4b_Gr Md Pstar lam h * exp((&1 - lam) * (y - ns_l49r_yrel Md lam))) /\
    (!y. ns_l49r_yrel Md lam - &4 <= y /\ y <= ns_l49r_yrel Md lam
         ==> (\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2) y =
             ns_a4b_er Md Pstar lam h pow 2 *
             exp(--(&1 + &2 * lam) * (y - ns_l49r_yrel Md lam)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `y:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`; `&0`]
                 NS_T46A4B_WINDOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ns_a4b_Gr] THENL
     [SUBGOAL_THEN `exp(&3 * y / &2) * exp(--(&1 / &2 + lam) * (y - ns_l49r_yrel Md lam)) =
                    exp(&3 * ns_l49r_yrel Md lam / &2) *
                    exp((&1 - lam) * (y - ns_l49r_yrel Md lam))` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        CONV_TAC REAL_RING];
      REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_ap1; ns_l49r_ap2; ns_l49r_aq1; ns_l49r_aq2; ns_l49r_ar1; ns_l49r_ar2;
              ns_l49r_B1; ns_l49r_B2] THEN
  SUBGOAL_THEN `&0 < log(inv lam)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `lam:real`; `ns_l49r_yrel Md lam - &3`; `ns_a4b_Gr Md Pstar lam h`;
                  `&1 - lam`;
                  `\y. (sqrt(&2) * exp(&3 * y / &2)) * ns_l49r_E0 Md Pstar lam h y (&0)`]
                 NS_T46A4B_WINT_EXP);
    MP_TAC(SPECL [`Md:real`; `lam:real`; `ns_l49r_yrel Md lam - &1`; `ns_a4b_Gr Md Pstar lam h`;
                  `&1 - lam`;
                  `\y. (sqrt(&2) * exp(&3 * y / &2)) * ns_l49r_E0 Md Pstar lam h y (&0)`]
                 NS_T46A4B_WINT_EXP);
    MP_TAC(SPECL [`Md:real`; `lam:real`; `ns_l49r_yrel Md lam - &3`;
                  `ns_a4b_er Md Pstar lam h pow 2`; `--(&1 + &2 * lam)`;
                  `\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2`] NS_T46A4B_WINT_EXP);
    MP_TAC(SPECL [`Md:real`; `lam:real`; `ns_l49r_yrel Md lam - &1`;
                  `ns_a4b_er Md Pstar lam h pow 2`; `--(&1 + &2 * lam)`;
                  `\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2`] NS_T46A4B_WINT_EXP);
    MP_TAC(SPECL [`Md:real`; `lam:real`; `ns_l49r_yrel Md lam - &3`;
                  `ns_a4b_er Md Pstar lam h pow 2`; `--(&1 + &2 * lam)`;
                  `\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2`] NS_T46A4B_WINT_EXP);
    MP_TAC(SPECL [`Md:real`; `lam:real`; `ns_l49r_yrel Md lam - &1`;
                  `ns_a4b_er Md Pstar lam h pow 2`; `--(&1 + &2 * lam)`;
                  `\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2`] NS_T46A4B_WINT_EXP)] THEN
  (ANTS_TAC THENL
    [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
     CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]];
     ALL_TAC]) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC;
              REAL_ARITH `!y. (y - &3) - y = --(&3) /\ (y - &1) - y = --(&1)`] THEN
  SIMP_TAC[]);;

(* The old angular moment I_old = f Z1 + Z0 and the discrepancy aD.         *)
let ns_a4b_Z1 = new_definition
 `ns_a4b_Z1 Md Pstar lam h =
    &5 / &8 * sqrt(&2) * Pstar +
    real_integral (real_interval[&0, ns_l49r_yrel Md lam])
      (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y *
           ns_l49r_th Md lam y)`;;

let ns_a4b_Z0 = new_definition
 `ns_a4b_Z0 Md Pstar lam h =
    real_integral (real_interval[&0, ns_l49r_yrel Md lam])
      (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y *
           (&1 - ns_l49r_th Md lam y) / &2)`;;

let ns_a4b_D0 = new_definition
 `ns_a4b_D0 Md Pstar lam h = ns_a4b_Gr Md Pstar lam h / (&1 - lam) - ns_a4b_Z0 Md Pstar lam h`;;

let NS_T46A4B_INT_LIN2 = prove
 (`!f1 f2 c1 c2 a b.
     ns_a4b_C f1 /\ ns_a4b_C f2
     ==> real_integral (real_interval[a,b]) (\t. c1 * f1 t + c2 * f2 t) =
         c1 * real_integral (real_interval[a,b]) f1 + c2 * real_integral (real_interval[a,b]) f2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f1:real->real) real_integrable_on real_interval[a,b] /\
                (f2:real->real) real_integrable_on real_interval[a,b]` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_LMUL]);;

let NS_T46A4B_C_TH_TM = prove
 (`!Md Pstar lam h. ns_a4b_B Md lam h
     ==> ns_a4b_C (ns_l49r_th Md lam) /\ ns_a4b_C (ns_l49r_Tm Md lam h) /\
         ns_a4b_C (ns_l49r_A Md Pstar lam h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_LA0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ns_l49r_th Md lam = \y. &1 - ns_l49_sig((y - ns_l49r_yend Md lam) / &200)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_th]; NS_T46A4B_C_TAC];
    SUBGOAL_THEN `ns_l49r_Tm Md lam h = \y. ns_l49_fo (ns_l49r_rho h) (y - ns_l49r_ytail Md lam h) /
                                            (&1 - ns_l49r_rho h)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_Tm]; NS_T46A4B_C_TAC]]);;

let NS_T46A4B_IOLD = prove
 (`!Md Pstar lam h eta.
     ns_a4b_B Md lam h
     ==> ns_l49r_Iold Md Pstar lam h eta =
         ns_l49r_f eta * ns_a4b_Z1 Md Pstar lam h + ns_a4b_Z0 Md Pstar lam h /\
         ns_l49r_aD Md Pstar lam h eta =
         ns_a4b_D0 Md Pstar lam h - ns_l49r_f eta * ns_a4b_Z1 Md Pstar lam h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_Iold Md Pstar lam h eta =
                ns_l49r_f eta * ns_a4b_Z1 Md Pstar lam h + ns_a4b_Z0 Md Pstar lam h`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_Iold; ns_a4b_Z1; ns_a4b_Z0] THEN
    MP_TAC(ISPECL
     [`\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y *
           ns_l49r_th Md lam y`;
      `\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y *
           (&1 - ns_l49r_th Md lam y) / &2`;
      `ns_l49r_f eta`; `&1`; `&0`; `ns_l49r_yrel Md lam`] NS_T46A4B_INT_LIN2) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN NS_T46A4B_C_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y eta) =
      (\t. ns_l49r_f eta *
           (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_A Md Pstar lam h y *
                ns_l49r_Tm Md lam h y * ns_l49r_th Md lam y) t +
           &1 * (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_A Md Pstar lam h y *
                ns_l49r_Tm Md lam h y * (&1 - ns_l49r_th Md lam y) / &2) t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_l49r_E0; ns_l49r_Sh] THEN GEN_TAC THEN CONV_TAC REAL_RING;
      DISCH_THEN SUBST1_TAC THEN CONV_TAC REAL_RING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_l49r_aD; ns_a4b_D0] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_yrel Md lam`; `eta:real`]
               NS_T46A4B_WINDOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_RID] THEN
  SIMP_TAC[NS_T46A4B_SQRT2X; REAL_EXP_POS_LT; LOG_EXP] THEN
  REWRITE_TAC[ns_a4b_Gr] THEN
  SUBGOAL_THEN `exp(ns_l49r_yrel Md lam) * exp(ns_l49r_yrel Md lam / &2) =
                exp(&3 * ns_l49r_yrel Md lam / &2)` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`exp(ns_l49r_yrel Md lam)`, `e1:real`) THEN
  SPEC_TAC(`exp(ns_l49r_yrel Md lam / &2)`, `e2:real`) THEN
  SPEC_TAC(`exp(&3 * ns_l49r_yrel Md lam / &2)`, `e3:real`) THEN
  REWRITE_TAC[real_div] THEN
  SPEC_TAC(`inv(&1 - lam)`, `il:real`) THEN CONV_TAC REAL_RING);;

(* The small root of a quadratic.                                            *)
let NS_T46A4B_QROOT_SMALL = prove
 (`!al be ga.
     &0 <= be pow 2 - &4 * al * ga /\ ~(be - sqrt(be pow 2 - &4 * al * ga) = &0)
     ==> al * (--(&2 * ga) / (be - sqrt(be pow 2 - &4 * al * ga))) pow 2 +
         be * (--(&2 * ga) / (be - sqrt(be pow 2 - &4 * al * ga))) + ga = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `be pow 2 - &4 * al * ga` SQRT_POW_2) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(be - sqrt(be pow 2 - &4 * al * ga) = &0)` THEN
  SPEC_TAC(`sqrt(be pow 2 - &4 * al * ga)`, `s:real`) THEN
  GEN_TAC THEN CONV_TAC REAL_FIELD);;

(* The two angular conditions from the root (I condition, pressure).        *)
let NS_T46A4B_NEUTRAL_ALG = prove
 (`!p1 p2 q1 q2 r1 r2 D a2.
     ~(p1 = &0) /\
     (r1 * (p2 / p1) pow 2 + r2) * a2 pow 2 +
     (&2 * q2 - &2 * q1 * p2 / p1 - &2 * r1 * D * p2 / p1 pow 2) * a2 +
     (&2 * q1 * D / p1 + r1 * D pow 2 / p1 pow 2) = &0
     ==> ((D - a2 * p2) / p1) * p1 + a2 * p2 = D /\
         &2 * ((D - a2 * p2) / p1) * q1 + &2 * a2 * q2 +
         ((D - a2 * p2) / p1) pow 2 * r1 + a2 pow 2 * r2 = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

let NS_T46A4B_A_ROOTS = prove
 (`!Md Pstar lam h eta.
     ~(ns_l49r_ap1 Md Pstar lam h = &0) /\
     &0 <= ns_l49r_abe Md Pstar lam h eta pow 2 -
           &4 * ns_l49r_aal Md Pstar lam h * ns_l49r_aga Md Pstar lam h eta /\
     ~(ns_l49r_abe Md Pstar lam h eta -
       sqrt(ns_l49r_abe Md Pstar lam h eta pow 2 -
            &4 * ns_l49r_aal Md Pstar lam h * ns_l49r_aga Md Pstar lam h eta) = &0)
     ==> ns_l49r_a1 Md Pstar lam h eta * ns_l49r_ap1 Md Pstar lam h +
         ns_l49r_a2 Md Pstar lam h eta * ns_l49r_ap2 Md Pstar lam h = ns_l49r_aD Md Pstar lam h eta /\
         &2 * ns_l49r_a1 Md Pstar lam h eta * ns_l49r_aq1 Md Pstar lam h +
         &2 * ns_l49r_a2 Md Pstar lam h eta * ns_l49r_aq2 Md Pstar lam h +
         ns_l49r_a1 Md Pstar lam h eta pow 2 * ns_l49r_ar1 Md Pstar lam h +
         ns_l49r_a2 Md Pstar lam h eta pow 2 * ns_l49r_ar2 Md Pstar lam h = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_a1] THEN
  MATCH_MP_TAC NS_T46A4B_NEUTRAL_ALG THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`ns_l49r_aal Md Pstar lam h`; `ns_l49r_abe Md Pstar lam h eta`;
                `ns_l49r_aga Md Pstar lam h eta`] NS_T46A4B_QROOT_SMALL) THEN
  ASM_REWRITE_TAC[GSYM ns_l49r_a2] THEN
  REWRITE_TAC[ns_l49r_aal; ns_l49r_abe; ns_l49r_aga]);;

(* ========================================================================= *)
(* Fragment f8: the angular moment.  I = X H/(1 - lam) at the start of the *)
(* exterior transition (from the angular bumps), the lag through the       *)
(* exterior transition, the hold T7 and the terminal factor, hence the    *)
(* renormalized angular identity int (H - Hpow) = 0.                        *)
(* ========================================================================= *)

(* I at Xrel = e^yrel, for angular coefficients with a1 p1 + a2 p2 = D.     *)
let NS_T46A4B_I_REL = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) eta.
     ns_a4b_B Md lam h /\
     a1 eta * ns_l49r_ap1 Md Pstar lam h + a2 eta * ns_l49r_ap2 Md Pstar lam h =
     ns_l49r_aD Md Pstar lam h eta
     ==> &5 / &8 * sqrt(&2) * Pstar * ns_l49r_f eta +
         real_integral (real_interval[&0,ns_l49r_yrel Md lam])
           (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_Et Md Pstar lam h a1 a2 y eta) =
         ns_a4b_Gr Md Pstar lam h / (&1 - lam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4A_BUMPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4b_C (\y. ns_l49r_E0 Md Pstar lam h y eta) /\
                ns_a4b_C (ns_l49r_B1 Md lam) /\ ns_a4b_C (ns_l49r_B2 Md lam)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_E0; ns_l49r_Sh] THEN
    SUBGOAL_THEN `ns_l49r_B1 Md lam = ns_l49r_bumpc (ns_l49r_yrel Md lam - &3) (&3 / &10) /\
                  ns_l49r_B2 Md lam = ns_l49r_bumpc (ns_l49r_yrel Md lam - &1) (&3 / &10)`
    (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_B1; ns_l49r_B2]; ALL_TAC] THEN
    SIMP_TAC[NS_T46A4B_C_BUMPC0; REAL_ARITH `&0 < &3 / &10`] THEN NS_T46A4B_C_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y eta`;
    `\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y eta * ns_l49r_B1 Md lam y`;
    `\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y eta * ns_l49r_B2 Md lam y`;
    `&1`; `(a1:real->real) eta`; `(a2:real->real) eta`; `&0`; `ns_l49r_yrel Md lam`]
   NS_T46A4B_INT_LIN3) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC) THEN
    TRY NS_T46A4B_C_TAC THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. &1 * (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y eta) t +
         (a1:real->real) eta *
         (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y eta *
              ns_l49r_B1 Md lam y) t +
         (a2:real->real) eta *
         (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y eta *
              ns_l49r_B2 Md lam y) t) =
    (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_Et Md Pstar lam h a1 a2 y eta)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_l49r_Et] THEN GEN_TAC THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,ns_l49r_yrel Md lam])
      (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y eta * ns_l49r_B1 Md lam y) =
    ns_l49r_ap1 Md Pstar lam h /\
    real_integral (real_interval[&0,ns_l49r_yrel Md lam])
      (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y eta * ns_l49r_B2 Md lam y) =
    ns_l49r_ap2 Md Pstar lam h`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ns_l49r_ap1; ns_l49r_ap2; ns_l49r_wint] THEN
    SUBGOAL_THEN
     `!B. ns_a4b_C B /\
          (!y. y <= ns_l49r_yrel Md lam - &4 \/ ns_l49r_yrel Md lam - &1 / &2 <= y ==> B y = &0)
          ==> real_integral (real_interval[&0,ns_l49r_yrel Md lam])
                (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y eta * B y) =
              real_integral (real_interval[ns_l49r_yrel Md lam - &4,ns_l49r_yrel Md lam])
                (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y (&0) * B y)`
    (fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN ASM_SIMP_TAC[ETA_AX]) THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y eta * (B:real->real) y`;
      `&0`; `ns_l49r_yrel Md lam`; `ns_l49r_yrel Md lam - &4`; `ns_l49r_yrel Md lam`]
     NS_T46A4B_SUPPORT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THENL
       [REPEAT(MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC) THEN
        TRY NS_T46A4B_C_TAC THEN ASM_REWRITE_TAC[ETA_AX];
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `(B:real->real) x = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `(B:real->real) x = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`; `eta:real`]
                 NS_T46A4B_WINDOW) THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`; `&0`]
                 NS_T46A4B_WINDOW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_IOLD) THEN
  ASM_REWRITE_TAC[ns_l49r_Iold; ns_a4b_D0] THEN REAL_ARITH_TAC);;

(* LA as an integral of the slope between any two points.                   *)
let NS_T46A4B_LA_INT = prove
 (`!Md lam h y1 y2.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\ y1 <= y2
     ==> ns_l49r_LA Md lam h y2 =
         ns_l49r_LA Md lam h y1 +
         real_integral (real_interval[y1,y2]) (\y. ns_l49r_l0 Md lam h y - &1 / &2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_l49r_LA Md lam h`; `\y. ns_l49r_l0 Md lam h y - &1 / &2`;
                 `y1:real`; `y2:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NS_T46A4A_LA_DERIV THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN REAL_ARITH_TAC]);;

(* After yrel the slope is the transition slope rs.                          *)
let NS_T46A4B_L0_RS = prove
 (`!Md lam h t. ns_a4b_B Md lam h /\ &0 <= t
                ==> ns_l49r_l0 Md lam h (ns_l49r_yrel Md lam + t) = ns_l49r_rs lam h t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  REWRITE_TAC[ns_l49r_l0; ns_l49r_rs] THEN
  SUBGOAL_THEN `ns_l49_sig(ns_l49r_yrel Md lam + t) = &1 /\
                ns_l49_sig((ns_l49r_yrel Md lam + t) - (ns_l49r_Td Md + &1)) = &1`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4A_SIG1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(a + t) - a = t`;
              REAL_ARITH `(a + t) - (a + &1 + b) = t - (&1 + b)`] THEN
  REAL_ARITH_TAC);;

let NS_T46A4B_C_RS = prove
 (`!lam h. ns_a4b_C (\s. &1 + ns_l49r_rs lam h s) /\ ns_a4b_C (ns_l49r_rs lam h)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_l49r_rs lam h = \t. --lam - (&1 - lam) * ns_l49_sig t +
                                       (&1 - h) * ns_l49_sig(t - (&1 + ns_l49r_Tl h))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_rs]; ALL_TAC] THEN
  CONJ_TAC THEN NS_T46A4B_C_TAC);;

let NS_T46A4B_RINT_ALT = prove
 (`!lam h D. &0 <= D
             ==> ns_l49r_rint lam h D =
                 real_integral (real_interval[&0,D]) (\s. ns_l49r_rs lam h s - &1 / &2) +
                 &3 / &2 * D`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_rint] THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_C_RS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\s. ns_l49r_rs lam h s - &1 / &2) real_integrable_on real_interval[&0,D] /\
                (\s:real. &3 / &2) real_integrable_on real_interval[&0,D]` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4B_C_INTEGRABLE THEN NS_T46A4B_C_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. ns_l49r_rs lam h s - &1 / &2`; `\s:real. &3 / &2`;
                 `real_interval[&0,D]`] REAL_INTEGRAL_ADD) THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_CONST; REAL_SUB_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC);;

let NS_T46A4B_ER_ALT = prove
 (`!Md Pstar lam h. ns_a4b_B Md lam h
     ==> ns_a4b_er Md Pstar lam h = ns_l49r_A Md Pstar lam h (ns_l49r_yrel Md lam) / &2`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_yrel Md lam`]
               NS_T46A4B_A_HOLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ns_a4b_er] THEN REAL_ARITH_TAC);;

(* X H in the exterior transition: G(y) = Gr exp(rint(y - yrel)).          *)
let NS_T46A4B_G_REL = prove
 (`!Md Pstar lam h y.
     ns_a4b_B Md lam h /\ ns_l49r_yrel Md lam <= y
     ==> sqrt(&2) * exp(&3 * y / &2) * ns_l49r_A Md Pstar lam h y / &2 =
         ns_a4b_Gr Md Pstar lam h * exp(ns_l49r_rint lam h (y - ns_l49r_yrel Md lam))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `ns_l49r_yrel Md lam`; `y:real`]
               NS_T46A4B_LA_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `real_integral (real_interval[ns_l49r_yrel Md lam,y]) (\y. ns_l49r_l0 Md lam h y - &1 / &2) =
    ns_l49r_rint lam h (y - ns_l49r_yrel Md lam) - &3 / &2 * (y - ns_l49r_yrel Md lam)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\y. ns_l49r_l0 Md lam h y - &1 / &2`; `&0`; `y - ns_l49r_yrel Md lam`;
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
    ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN ASM_SIMP_TAC[NS_T46A4B_L0_RS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_a4b_Gr; NS_T46A4B_ER_ALT] THEN
  ASM_REWRITE_TAC[ns_l49r_A] THEN
  REWRITE_TAC[REAL_EXP_ADD; REAL_EXP_SUB] THEN
  SUBGOAL_THEN `exp(&3 * y / &2) = exp(&3 * ns_l49r_yrel Md lam / &2) *
                exp(&3 / &2 * (y - ns_l49r_yrel Md lam))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&3 / &2 * (y - ns_l49r_yrel Md lam)` REAL_EXP_POS_LT) THEN
  CONV_TAC REAL_FIELD);;

(* rint after the ramp end T = 2 + Tl: slope -h.                              *)
let NS_T46A4B_RS_TAIL = prove
 (`!lam h t. &0 < ns_l49r_Tl h /\ &2 + ns_l49r_Tl h <= t ==> ns_l49r_rs lam h t = --h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_rs] THEN
  SUBGOAL_THEN `ns_l49_sig t = &1 /\ ns_l49_sig(t - (&1 + ns_l49r_Tl h)) = &1`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4A_SIG1 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let NS_T46A4B_RINT_TAIL = prove
 (`!lam h u. &0 < ns_l49r_Tl h /\ &0 <= u
             ==> ns_l49r_rint lam h (&2 + ns_l49r_Tl h + u) =
                 ns_l49r_rint lam h (&2 + ns_l49r_Tl h) + (&1 - h) * u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_rint] THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_C_RS) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\s. &1 + ns_l49r_rs lam h s`; `&0`; `&2 + ns_l49r_Tl h + u`;
                 `&2 + ns_l49r_Tl h`] REAL_INTEGRAL_COMBINE) THEN
  ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[&2 + ns_l49r_Tl h,&2 + ns_l49r_Tl h + u]) (\s. &1 - h)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`lam:real`; `h:real`; `x:real`] NS_T46A4B_RS_TAIL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `&2 + ns_l49r_Tl h <= &2 + ns_l49r_Tl h + u` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THEN REAL_ARITH_TAC]);;

let NS_T46A4B_EXP_CHAIN_WITHIN = prove
 (`!g g' s x. (g has_real_derivative g') (atreal x within s)
              ==> ((\x. exp(g x)) has_real_derivative exp(g x) * g') (atreal x within s)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP (CONJUNCT1(ISPEC `g:real->real`
    (MATCH_MP HAS_REAL_DERIVATIVE_CHAIN_UNIV HAS_REAL_DERIVATIVE_EXP)))));;

let NS_T46A4B_RINT_DERIV = prove
 (`!lam h s T2. &0 <= s /\ s <= T2
       ==> (ns_l49r_rint lam h has_real_derivative (&1 + ns_l49r_rs lam h s))
             (atreal s within real_interval[&0,T2]) /\
           ((\s. exp(ns_l49r_rint lam h s)) has_real_derivative
            exp(ns_l49r_rint lam h s) * (&1 + ns_l49r_rs lam h s))
             (atreal s within real_interval[&0,T2])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_C_RS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ns_l49r_rint lam h has_real_derivative (&1 + ns_l49r_rs lam h s))
                (atreal s within real_interval[&0,T2])` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_l49r_rint lam h = (\u. real_integral (real_interval[&0,u])
                                              (\s. &1 + ns_l49r_rs lam h s))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_l49r_rint]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\s. &1 + ns_l49r_rs lam h s`; `&0`; `T2:real`]
                  REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
    ASM_SIMP_TAC[NS_T46A4B_C_ON; IN_REAL_INTERVAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46A4B_EXP_CHAIN_WITHIN THEN ASM_REWRITE_TAC[ETA_AX]);;

(* Qre through the integrating factor: Qre = e^(-rint T) ((1-h)/(1-lam) +    *)
(* (1-h) int_0^T e^rint) - 1.                                                *)
let NS_T46A4B_QRE_EQ = prove
 (`!lam h. &0 < ns_l49r_Tl h /\ lam < &1
           ==> ns_l49r_Qre lam h =
               exp(--(ns_l49r_rint lam h (&2 + ns_l49r_Tl h))) *
               ((&1 - h) / (&1 - lam) +
                (&1 - h) * real_integral (real_interval[&0,&2 + ns_l49r_Tl h])
                             (\s. exp(ns_l49r_rint lam h s))) - &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_Qre] THEN
  ABBREV_TAC `T2 = &2 + ns_l49r_Tl h` THEN
  SUBGOAL_THEN `&0 < T2` ASSUME_TAC THENL [EXPAND_TAC "T2" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_C_RS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_rint lam h (&0) = &0` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_rint; REAL_INTEGRAL_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. exp(ns_l49r_rint lam h s)`;
                 `\s. exp(ns_l49r_rint lam h s) * (&1 + ns_l49r_rs lam h s)`; `&0`; `T2:real`]
                REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE; IN_REAL_INTERVAL; NS_T46A4B_RINT_DERIV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_EXP_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\s. exp(ns_l49r_rint lam h s)) real_integrable_on real_interval[&0,T2]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_WITHINREAL THEN
    EXISTS_TAC `exp(ns_l49r_rint lam h x) * (&1 + ns_l49r_rs lam h x)` THEN
    ASM_SIMP_TAC[NS_T46A4B_RINT_DERIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,T2])
      (\s. exp(ns_l49r_rint lam h s) * (--(ns_l49r_rs lam h s) - h)) =
    (&1 - h) * real_integral (real_interval[&0,T2]) (\s. exp(ns_l49r_rint lam h s)) -
    (exp(ns_l49r_rint lam h T2) - &1)` SUBST1_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
    MP_TAC(ISPECL [`\s. (&1 - h) * exp(ns_l49r_rint lam h s)`;
                   `\s. exp(ns_l49r_rint lam h s) * (&1 + ns_l49r_rs lam h s)`;
                   `real_interval[&0,T2]`] REAL_INTEGRAL_SUB) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL] THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP HAS_REAL_INTEGRAL_INTEGRABLE);
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INTEGRAL_LMUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_NEG] THEN
  MP_TAC(SPEC `ns_l49r_rint lam h T2` REAL_EXP_POS_LT) THEN
  SPEC_TAC(`exp(ns_l49r_rint lam h T2)`, `E:real`) THEN
  SPEC_TAC(`real_integral (real_interval[&0,T2]) (\s. exp(ns_l49r_rint lam h s))`, `RI:real`) THEN
  UNDISCH_TAC `lam < &1` THEN CONV_TAC REAL_FIELD);;

(* X H at the end of the ramp, and the exterior power amplitude.             *)
let ns_a4b_Gre = new_definition
 `ns_a4b_Gre Md Pstar lam h =
    sqrt(&2) * exp(&3 * ns_l49r_yre Md lam h / &2) * ns_l49r_A Md Pstar lam h (ns_l49r_yre Md lam h) / &2`;;

let NS_T46A4B_GRE = prove
 (`!Md Pstar lam h. ns_a4b_B Md lam h
     ==> ns_a4b_Gre Md Pstar lam h =
         ns_a4b_Gr Md Pstar lam h * exp(ns_l49r_rint lam h (&2 + ns_l49r_Tl h)) /\
         sqrt(&2) * ns_l49r_cex Md Pstar lam h =
         ns_a4b_Gre Md Pstar lam h * exp(--(&1 - h) * ns_l49r_yre Md lam h) /
         (&1 - ns_l49r_rho h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_a4b_Gre] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_yre Md lam h`]
                 NS_T46A4B_G_REL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_a4b_Gre; ns_l49r_cex] THEN
    SUBGOAL_THEN `exp(&3 * ns_l49r_yre Md lam h / &2) * exp(--(&1 - h) * ns_l49r_yre Md lam h) =
                  exp((&1 / &2 + h) * ns_l49r_yre Md lam h)` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(&1 - ns_l49r_rho h = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD]);;

let NS_T46A4B_EXP_INT_SHIFT = prove
 (`!c t0 a b. ~(c = &0) /\ a <= b
              ==> ((\t. exp(c * (t - t0))) has_real_integral
                   ((exp(c * (b - t0)) - exp(c * (a - t0))) / c)) (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. exp(c * (t - t0)) / c`; `\t. exp(c * (t - t0))`; `a:real`; `b:real`]
                REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[real_div; GSYM REAL_SUB_RDISTRIB] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  REAL_DIFF_TAC THEN UNDISCH_TAC `~(c = &0)` THEN CONV_TAC REAL_FIELD);;

let NS_T46A4B_TRANSLATE_I = prove
 (`!g a b c. a <= b /\ g real_integrable_on real_interval[a + c,b + c]
             ==> ((\t. g(t + c)) has_real_integral
                  real_integral (real_interval[a + c,b + c]) g) (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `real_integral (real_interval[a + c,b + c]) g`;
                 `a + c`; `b + c`; `&1`; `c:real`] HAS_REAL_INTEGRAL_AFFINITY) THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_INTEGRAL] THEN
  REWRITE_TAC[REAL_ARITH `~(&1 = &0)`; REAL_ABS_1; REAL_INV_1; REAL_MUL_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_ARITH `x - c = &1 * x + --c`; IMAGE_AFFINITY_REAL_INTERVAL] THEN
  REWRITE_TAC[REAL_INTERVAL_EQ_EMPTY; REAL_POS] THEN
  COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&1 * (x + c) + --c = x`]);;

let NS_T46A4B_EXPRINT_INT = prove
 (`!lam h T2. &0 <= T2 ==> (\s. exp(ns_l49r_rint lam h s)) real_integrable_on real_interval[&0,T2]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_WITHINREAL THEN
  EXISTS_TAC `exp(ns_l49r_rint lam h x) * (&1 + ns_l49r_rs lam h x)` THEN
  ASM_SIMP_TAC[NS_T46A4B_RINT_DERIV]);;

(* The exterior integral of the angular density, in three pieces.            *)
let NS_T46A4B_EXT_INT = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) eta.
     ns_a4b_B Md lam h
     ==> real_integral (real_interval[ns_l49r_yrel Md lam,ns_l49r_ytail Md lam h + &3])
           (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_Et Md Pstar lam h a1 a2 y eta) =
         ns_a4b_Gr Md Pstar lam h *
         real_integral (real_interval[&0,&2 + ns_l49r_Tl h]) (\s. exp(ns_l49r_rint lam h s)) +
         ns_a4b_Gre Md Pstar lam h * (exp((&1 - h) * ns_l49r_T7 lam h) - &1) / (&1 - h) +
         ns_a4b_Gre Md Pstar lam h * exp((&1 - h) * ns_l49r_T7 lam h) / (&1 - ns_l49r_rho h) *
         real_integral (real_interval[&0,&3]) (\v. exp((&1 - h) * v) * ns_l49_fo (ns_l49r_rho h) v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  SUBGOAL_THEN `ns_a4b_C (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_Et Md Pstar lam h a1 a2 y eta)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46A4B_C_ET; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_Et Md Pstar lam h a1 a2 y eta`;
                 `ns_l49r_yrel Md lam`; `ns_l49r_yre Md lam h`; `ns_l49r_ytail Md lam h`;
                 `ns_l49r_ytail Md lam h + &3`] NS_T46A4B_SPLIT3) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `!y. ns_l49r_yrel Md lam - &1 / &2 <= y
                    ==> sqrt(&2) * exp(&3 * y / &2) * ns_l49r_Et Md Pstar lam h a1 a2 y eta =
                        (sqrt(&2) * exp(&3 * y / &2) * ns_l49r_A Md Pstar lam h y / &2) *
                        ns_l49r_Tm Md lam h y` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                  `a2:real->real`; `y:real`; `eta:real`] NS_T46A4B_E_STAGES) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. ns_l49r_yre Md lam h <= y
                    ==> sqrt(&2) * exp(&3 * y / &2) * ns_l49r_A Md Pstar lam h y / &2 =
                        ns_a4b_Gre Md Pstar lam h *
                        exp((&1 - h) * (y - ns_l49r_yre Md lam h))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_A_TAIL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ns_a4b_Gre] THEN
    SUBGOAL_THEN `exp(&3 * y / &2) * exp(--(&1 / &2 + h) * (y - ns_l49r_yre Md lam h)) =
                  exp(&3 * ns_l49r_yre Md lam h / &2) *
                  exp((&1 - h) * (y - ns_l49r_yre Md lam h))` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      CONV_TAC REAL_RING];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `&0`; `eta:real`] NS_T46A4B_SH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. y <= ns_l49r_ytail Md lam h + &1 ==> ns_l49r_Tm Md lam h y = &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`; `eta:real`] NS_T46A4B_SH_TM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  BINOP_TAC THENL
   [MP_TAC(ISPECL [`\s. exp(ns_l49r_rint lam h s)`; `ns_l49r_yrel Md lam`;
                   `ns_l49r_yre Md lam h`; `--(ns_l49r_yrel Md lam)`] NS_T46A4B_TRANSLATE_I) THEN
    REWRITE_TAC[GSYM real_sub; REAL_SUB_REFL] THEN
    SUBGOAL_THEN `ns_l49r_yre Md lam h - ns_l49r_yrel Md lam = &2 + ns_l49r_Tl h` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC NS_T46A4B_EXPRINT_INT THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `ns_a4b_Gr Md Pstar lam h` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_l49r_yrel Md lam - &1 / &2 <= x /\ x <= ns_l49r_ytail Md lam h + &1`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_MUL_RID] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`] NS_T46A4B_G_REL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[ns_l49r_yre Md lam h,ns_l49r_ytail Md lam h])
                  (\y. ns_a4b_Gre Md Pstar lam h * exp((&1 - h) * (y - ns_l49r_yre Md lam h)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ns_l49r_yrel Md lam - &1 / &2 <= x /\ x <= ns_l49r_ytail Md lam h + &1`
      STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    MP_TAC(SPECL [`&1 - h`; `ns_l49r_yre Md lam h`; `ns_l49r_yre Md lam h`;
                  `ns_l49r_ytail Md lam h`] NS_T46A4B_EXP_INT_SHIFT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o BETA_RULE o SPEC `ns_a4b_Gre Md Pstar lam h` o
               MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; REAL_EXP_0] THEN
    SUBGOAL_THEN `ns_l49r_ytail Md lam h - ns_l49r_yre Md lam h = ns_l49r_T7 lam h` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[ns_l49r_ytail Md lam h,ns_l49r_ytail Md lam h + &3])
                (\y. (ns_a4b_Gre Md Pstar lam h * exp((&1 - h) * ns_l49r_T7 lam h) /
                      (&1 - ns_l49r_rho h)) *
                     (\v. exp((&1 - h) * v) * ns_l49_fo (ns_l49r_rho h) v)
                     (y + --(ns_l49r_ytail Md lam h)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_l49r_yrel Md lam - &1 / &2 <= x /\ ns_l49r_yre Md lam h <= x`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_l49r_Tm] THEN
    SUBGOAL_THEN `exp((&1 - h) * (x - ns_l49r_yre Md lam h)) =
                  exp((&1 - h) * ns_l49r_T7 lam h) *
                  exp((&1 - h) * (x + --(ns_l49r_ytail Md lam h)))` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `ns_l49r_ytail Md lam h = ns_l49r_yre Md lam h + ns_l49r_T7 lam h`
      SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_RING];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM real_sub] THEN
    SUBGOAL_THEN `~(&1 - ns_l49r_rho h = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL [`\v. exp((&1 - h) * v) * ns_l49_fo (ns_l49r_rho h) v`;
                 `ns_l49r_ytail Md lam h`; `ns_l49r_ytail Md lam h + &3`;
                 `--(ns_l49r_ytail Md lam h)`] NS_T46A4B_TRANSLATE) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [REAL_ARITH_TAC; NS_T46A4B_C_TAC]; ALL_TAC] THEN
  REWRITE_TAC[GSYM real_sub; REAL_SUB_REFL; REAL_ARITH `(a + &3) - a = &3`] THEN
  DISCH_THEN(MP_TAC o SPEC `ns_a4b_Gre Md Pstar lam h * exp((&1 - h) * ns_l49r_T7 lam h) /
                            (&1 - ns_l49r_rho h)` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; real_sub] THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;


(* The algebra of the angular identity.                                        *)
let NS_T46A4B_ALG_ANG = prove
 (`!Gr R RI J3 e3 Ey Qr Qq lam h rr.
     &0 < R /\ &0 < Ey /\ &0 < Qq /\ ~(&1 - lam = &0) /\ ~(&1 - h = &0) /\ ~(&1 - rr = &0) /\
     Qr = inv R * ((&1 - h) / (&1 - lam) + (&1 - h) * RI) - &1 /\
     Qq * (&1 - rr) = e3 - (&1 - rr) - (&1 - h) * J3
     ==> Gr / (&1 - lam) +
         (Gr * RI + (Gr * R) * (Qr / Qq - &1) / (&1 - h) +
          (Gr * R) * (Qr / Qq) / (&1 - rr) * J3) =
         ((Gr * R) * inv Ey / (&1 - rr)) * (Ey * (Qr / Qq) * e3) / (&1 - h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(R = &0) /\ ~(Ey = &0) /\ ~(Qq = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `Qr = inv R * ((&1 - h) / (&1 - lam) + (&1 - h) * RI) - &1` THEN
  DISCH_THEN SUBST1_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

(* The renormalized angular identity in the log coordinate.                 *)
let NS_T46A4B_ANGULAR_Y = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) eta.
     ns_a4b_B Md lam h /\
     a1 eta * ns_l49r_ap1 Md Pstar lam h + a2 eta * ns_l49r_ap2 Md Pstar lam h =
     ns_l49r_aD Md Pstar lam h eta /\
     &0 < ns_l49r_Qre lam h /\ &0 < ns_l49r_Qp h
     ==> &5 / &8 * sqrt(&2) * Pstar * ns_l49r_f eta +
         real_integral (real_interval[&0,ns_l49r_ytail Md lam h + &3])
           (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_Et Md Pstar lam h a1 a2 y eta) =
         (sqrt(&2) * ns_l49r_cex Md Pstar lam h) *
         exp((&1 - h) * (ns_l49r_ytail Md lam h + &3)) / (&1 - h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(ISPECL [`\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_Et Md Pstar lam h a1 a2 y eta`;
                 `&0`; `ns_l49r_ytail Md lam h + &3`; `ns_l49r_yrel Md lam`]
                REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46A4B_C_INTEGRABLE THEN
    MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46A4B_C_ET; ETA_AX];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[REAL_ADD_ASSOC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`; `eta:real`] NS_T46A4B_I_REL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM REAL_ADD_ASSOC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`; `eta:real`] NS_T46A4B_EXT_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_GRE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_QRE_EQ) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `exp((&1 - h) * ns_l49r_T7 lam h) = ns_l49r_Qre lam h / ns_l49r_Qp h`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_l49r_T7] THEN
    SUBGOAL_THEN `(&1 - h) * log(ns_l49r_Qre lam h / ns_l49r_Qp h) / (&1 - h) =
                  log(ns_l49r_Qre lam h / ns_l49r_Qp h)` SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_DIV_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EXP_LOG THEN ASM_SIMP_TAC[REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp((&1 - h) * (ns_l49r_ytail Md lam h + &3)) =
                exp((&1 - h) * ns_l49r_yre Md lam h) * (ns_l49r_Qre lam h / ns_l49r_Qp h) *
                exp(&3 * (&1 - h))` SUBST1_TAC THENL
   [SUBGOAL_THEN `ns_l49r_Qre lam h / ns_l49r_Qp h = exp((&1 - h) * ns_l49r_T7 lam h)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ns_l49r_T7] THEN
      SUBGOAL_THEN `(&1 - h) * log(ns_l49r_Qre lam h / ns_l49r_Qp h) / (&1 - h) =
                    log(ns_l49r_Qre lam h / ns_l49r_Qp h)` SUBST1_TAC THENL
       [MATCH_MP_TAC REAL_DIV_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC EXP_LOG THEN ASM_SIMP_TAC[REAL_LT_DIV];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `ns_l49r_ytail Md lam h = ns_l49r_yre Md lam h + ns_l49r_T7 lam h`
    SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(&1 - h) * ns_l49r_yre Md lam h) = inv(exp((&1 - h) * ns_l49r_yre Md lam h))`
  SUBST1_TAC THENL [REWRITE_TAC[GSYM REAL_EXP_NEG] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4B_ALG_ANG THEN
  REPEAT CONJ_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT; GSYM REAL_EXP_NEG] THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY(ASM_REAL_ARITH_TAC) THEN
  REWRITE_TAC[ns_l49r_Qp] THEN MATCH_MP_TAC REAL_DIV_RMUL THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f9: the angular identity in x, the substitution on half-lines, *)
(* and the pressure datum Pi0 = - int Fn^2.                                 *)
(* ========================================================================= *)

(* The exterior power Hpow = sqrt(2x) c x^(-1/2-h) on [0, X].                *)
let NS_T46A4B_HPOW_INT = prove
 (`!c h X. &0 < h /\ h < &1 /\ &0 <= X
           ==> ((\x. sqrt(&2 * x) * c * x rpow (--(&1 / &2 + h))) has_real_integral
                (sqrt(&2) * c * X rpow (&1 - h) / (&1 - h))) (real_interval[&0,X])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`sqrt(&2) * c`; `--h`; `X:real`] NS_T46A4A_POWER_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `--h + &1 = &1 - h`] THEN
  SUBGOAL_THEN `(sqrt(&2) * c) * X rpow (&1 - h) / (&1 - h) =
                sqrt(&2) * c * X rpow (&1 - h) / (&1 - h)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_REAL_INTEGRAL_EQ) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_RZERO; SQRT_0; REAL_MUL_LZERO; RPOW_ZERO] THEN
    COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_MUL; REAL_POS; REAL_LT_IMP_LE; GSYM RPOW_SQRT] THEN
  SUBGOAL_THEN `x rpow (--h) = x rpow (&1 / &2) * x rpow (--(&1 / &2 + h))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* The angular moment of the template as a has_real_integral (x >= 1).      *)
let NS_T46A4B_H_HAS = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) x eta.
     ns_a4b_B Md lam h /\ &1 <= x
     ==> ((\t. ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t eta) has_real_integral
          (&5 / &8 * sqrt(&2) * Pstar * ns_l49r_f eta +
           real_integral (real_interval[&0,log x])
             (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_Et Md Pstar lam h a1 a2 y eta)))
         (real_interval[&0,x])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`; `eta:real`] NS_T46A4B_C_ET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\t. ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t eta`;
                 `\y. sqrt(&2) * exp(y / &2) * ns_l49r_Et Md Pstar lam h a1 a2 y eta`;
                 `&5 / &8 * sqrt(&2) * Pstar * ns_l49r_f eta`; `x:real`]
                NS_T46A4B_MOMENT_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`\t. ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t eta`;
                     `sqrt(&2) * Pstar * ns_l49r_f eta`; `&0`; `&3 / &5`; `&3 / &5`]
                    NS_T46A4B_ZERO_ONE2) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`Pstar:real`; `ns_l49r_FT Md Pstar lam h a1 a2`;
                       `ns_l49r_UT Md Pstar lam h a1 a1 a1 a1 a2`; `t:real`; `eta:real`]
                      NS_T46A4A_REF_POWERS) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4A_REF_FORM THEN ASM_REWRITE_TAC[];
          SIMP_TAC[]];
        CONV_TAC REAL_RAT_REDUCE_CONV THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_FT] THEN
      SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[NS_T46A4A_FMAP; NS_T46A4B_SQRT2X] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4B_C_MUL THEN REWRITE_TAC[NS_T46A4B_C_CONST] THEN
      MATCH_MP_TAC NS_T46A4B_C_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_T46A4B_C_EXP THEN MATCH_MP_TAC NS_T46A4B_C_DIVC THEN
      REWRITE_TAC[NS_T46A4B_C_ID]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  MP_TAC(SPEC `x':real` NS_T46A4B_EXP_HALF3) THEN CONV_TAC REAL_RING);;

(* The renormalized angular identity int_0^oo (H - Hpow) = 0.               *)
let NS_T46A4B_ANGULAR_X = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) eta.
     ns_a4b_B Md lam h /\
     a1 eta * ns_l49r_ap1 Md Pstar lam h + a2 eta * ns_l49r_ap2 Md Pstar lam h =
     ns_l49r_aD Md Pstar lam h eta /\
     &0 < ns_l49r_Qre lam h /\ &0 < ns_l49r_Qp h
     ==> ((\x. ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) x eta -
               sqrt(&2 * x) * ns_l49r_cex Md Pstar lam h * x rpow (--(&1 / &2 + h)))
          has_real_integral &0) {x | &0 <= x}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  ABBREV_TAC `Xb = exp(ns_l49r_ytail Md lam h + &3)` THEN
  SUBGOAL_THEN `&1 <= Xb /\ &0 < Xb /\ log Xb = ns_l49r_ytail Md lam h + &3` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Xb" THEN REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_EXP_LT_1 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [REAL_ARITH `&0 = &0 + &0`] THEN
  MATCH_MP_TAC NS_T46A4B_HALFLINE_SPLIT THEN EXISTS_TAC `Xb:real` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                  `a2:real->real`; `Xb:real`; `eta:real`] NS_T46A4B_H_HAS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ns_l49r_cex Md Pstar lam h`; `h:real`; `Xb:real`] NS_T46A4B_HPOW_INT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    POP_ASSUM(fun hp -> POP_ASSUM(fun hh ->
      MP_TAC(MATCH_MP HAS_REAL_INTEGRAL_SUB (CONJ hh hp)))) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                  `a2:real->real`; `eta:real`] NS_T46A4B_ANGULAR_Y) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[rpow; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `\x:real. &0` THEN
  REWRITE_TAC[HAS_REAL_INTEGRAL_0; IN_ELIM_THM] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < x /\ ns_l49r_ytail Md lam h + &3 <= log x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_THEN `log Xb = ns_l49r_ytail Md lam h + &3` (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_FT] THEN ASM_SIMP_TAC[NS_T46A4A_FMAP] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`; `a2:real->real`]
               NS_T46A4A_ET_VALUES) THEN
  ANTS_TAC THENL [RULE_ASSUM_TAC(REWRITE_RULE[ns_a4b_B]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`log x`; `eta:real`] o CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `ns_l49_fo (ns_l49r_rho h) (log x - ns_l49r_ytail Md lam h) = &1` SUBST1_TAC THENL
   [MP_TAC(SPEC `ns_l49r_rho h` NS_T46A4A_FO) THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[rpow] THEN REAL_ARITH_TAC);;

(* The substitution x = e^y on a half-line, for a nonnegative integrand.     *)
let NS_T46A4B_LOGSUB_HALF = prove
 (`!phi a. &0 < a /\ ns_a4b_C phi /\ (!y. &0 <= phi y) /\
           (\y. phi y * exp y) real_integrable_on {y | log a <= y}
           ==> ((\t. phi(log t)) has_real_integral
                real_integral {y | log a <= y} (\y. phi y * exp y)) {t | a <= t}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_HALFLINE_MCT THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `b:real` THEN ASM_CASES_TAC `a <= b` THENL
     [MP_TAC(SPECL [`phi:real->real`; `a:real`; `b:real`] NS_T46A4B_LOGSUB) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[real_integrable_on];
      SUBGOAL_THEN `real_interval[a,b] = {}` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_INTERVAL_EQ_EMPTY] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_INTEGRABLE_ON_EMPTY]]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_REAL_INTEGRAL_HALFLINE_LIM) THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REALLIM_SEQUENTIALLY; real_ge] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  MP_TAC(SPEC `exp(max B (log a))` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&N <= &n` ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &n` ASSUME_TAC THENL [REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  MP_TAC(SPECL [`phi:real->real`; `a:real`; `a + &n`] NS_T46A4B_LOGSUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `exp(max B (log a)) <= a + &n` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `max B (log a)` THEN CONJ_TAC THENL
   [REAL_ARITH_TAC;
    GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT]]);;

(* Half-line integrals of continuous functions with an exponential tail.     *)
let NS_T46A4B_HALF_TAIL = prove
 (`!g K s b. ns_a4b_C g /\ &0 <= b /\ &0 < s /\ (!y. b <= y ==> g y = K * exp(--(s * y)))
             ==> g real_integrable_on {y | &0 <= y} /\
                 real_integral {y | &0 <= y} g =
                 real_integral (real_interval[&0,b]) g + K * exp(--(s * b)) / s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:real->real`; `K:real`; `s:real`; `&0`; `b:real`] NS_T46A4B_TAIL_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[real_integrable_on]; ASM_MESON_TAC[REAL_INTEGRAL_UNIQUE]]);;

let NS_T46A4B_HALF_COMPACT = prove
 (`!g b. ns_a4b_C g /\ &0 <= b /\ (!y. b <= y ==> g y = &0)
         ==> g real_integrable_on {y | &0 <= y} /\
             real_integral {y | &0 <= y} g = real_integral (real_interval[&0,b]) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:real->real`; `&0`; `&1`; `b:real`] NS_T46A4B_HALF_TAIL) THEN
  ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_LT_01] THEN REAL_ARITH_TAC);;

(* The template profile in the far tail (beyond ytail + 3).                  *)
let NS_T46A4B_E_FAR = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) y eta.
     ns_a4b_B Md lam h /\ ns_l49r_ytail Md lam h + &3 <= y
     ==> ns_l49r_Et Md Pstar lam h a1 a2 y eta =
         ns_l49r_cex Md Pstar lam h * exp(--(&1 / &2 + h) * y) /\
         ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y =
         &2 * ns_l49r_cex Md Pstar lam h * exp(--(&1 / &2 + h) * y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`; `a2:real->real`]
               NS_T46A4A_ET_VALUES) THEN
  ANTS_TAC THENL [RULE_ASSUM_TAC(REWRITE_RULE[ns_a4b_B]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`y:real`; `eta:real`] o CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `ns_l49_fo (ns_l49r_rho h) (y - ns_l49r_ytail Md lam h) = &1` SUBST1_TAC THENL
   [MP_TAC(SPEC `ns_l49r_rho h` NS_T46A4A_FO) THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_RID] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`; `y:real`; `eta:real`] NS_T46A4B_E_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`; `a2:real->real`]
               NS_T46A4A_ET_VALUES) THEN
  ANTS_TAC THENL [RULE_ASSUM_TAC(REWRITE_RULE[ns_a4b_B]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`y:real`; `eta:real`] o CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49_fo (ns_l49r_rho h) (y - ns_l49r_ytail Md lam h) = &1` SUBST1_TAC THENL
   [MP_TAC(SPEC `ns_l49r_rho h` NS_T46A4A_FO) THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_yrel Md lam - &1 / &2 <= y` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (ASSUME
    `ns_l49r_yrel Md lam - &1 / &2 <= y
     ==> ns_l49r_Et Md Pstar lam h a1 a2 y eta =
         ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y / &2`) (ASSUME
    `ns_l49r_yrel Md lam - &1 / &2 <= y`)]) THEN
  REAL_ARITH_TAC);;

(* int_0^oo Fn^2 = (5/2) Pstar^2 f^2 + int_0^oo E^2 / 2 dy.                 *)
let NS_T46A4B_FN2_HALF = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) eta.
     ns_a4b_B Md lam h
     ==> (\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 / &2) real_integrable_on {y | &0 <= y} /\
         ((\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t eta pow 2) has_real_integral
          (&5 / &2 * Pstar pow 2 * ns_l49r_f eta pow 2 +
           real_integral {y | &0 <= y} (\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 / &2)))
         {t | &0 <= t}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`; `eta:real`] NS_T46A4B_C_ET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 / &2) real_integrable_on
                {y | &0 <= y}` ASSUME_TAC THENL
   [MP_TAC(SPECL [`\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 / &2`;
                  `ns_l49r_cex Md Pstar lam h pow 2 / &2`; `&1 + &2 * h`;
                  `ns_l49r_ytail Md lam h + &3`] NS_T46A4B_HALF_TAIL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46A4B_C_DIVC THEN MATCH_MP_TAC NS_T46A4B_C_POW THEN
        ASM_REWRITE_TAC[ETA_AX];
        ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                      `a2:real->real`; `y:real`; `eta:real`] NS_T46A4B_E_FAR) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
        REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN
        SUBGOAL_THEN `&2 * --(&1 / &2 + h) * y = --((&1 + &2 * h) * y)` SUBST1_TAC THENL
         [REAL_ARITH_TAC; REAL_ARITH_TAC]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4B_HALFLINE_SPLIT THEN EXISTS_TAC `&1` THEN
  REWRITE_TAC[REAL_POS] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t eta pow 2`;
                   `(Pstar * ns_l49r_f eta) pow 2 / &2`; `&0`; `--(&4 / &5)`; `--(&4 / &5)`]
                  NS_T46A4B_ZERO_ONE2) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`Pstar:real`; `ns_l49r_FT Md Pstar lam h a1 a2`;
                     `ns_l49r_UT Md Pstar lam h a1 a1 a1 a1 a2`; `t:real`; `eta:real`]
                    NS_T46A4A_REF_POWERS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4A_REF_FORM THEN ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 * inv(&2) * exp(--y)`; `&1`]
               NS_T46A4B_LOGSUB_HALF) THEN
  REWRITE_TAC[LOG_1; REAL_LT_01] THEN
  SUBGOAL_THEN `(\y. (ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 * inv(&2) * exp(--y)) * exp y) =
                (\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 / &2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; REAL_EXP_NEG] THEN GEN_TAC THEN
    MP_TAC(SPEC `x:real` REAL_EXP_POS_LT) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46A4B_C_POW THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46A4B_C_MUL THEN REWRITE_TAC[NS_T46A4B_C_CONST] THEN
      MATCH_MP_TAC NS_T46A4B_C_EXP THEN REWRITE_TAC[NS_T46A4B_C_ETAS];
      GEN_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_REAL_INTEGRAL_EQ) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_FT] THEN ASM_SIMP_TAC[NS_T46A4A_FMAP; EXP_LOG; REAL_EXP_NEG] THEN
  ASM_SIMP_TAC[REAL_POW_DIV; SQRT_POW_2; REAL_LE_MUL; REAL_POS; REAL_LT_IMP_LE] THEN
  UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD);;

(* Integrability on the half-line of the pieces of E^2.                      *)
let NS_T46A4B_E2_PIECES = prove
 (`!Md Pstar lam h eta.
     ns_a4b_B Md lam h
     ==> (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              ns_l49r_th Md lam y pow 2) real_integrable_on {y | &0 <= y} /\
         (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) real_integrable_on {y | &0 <= y} /\
         (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              (&1 - ns_l49r_th Md lam y) pow 2 / &4) real_integrable_on {y | &0 <= y} /\
         (!B. ns_a4b_C B /\ (!y. ns_l49r_yrel Md lam - &1 / &2 <= y ==> B y = &0)
              ==> (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * B y) real_integrable_on
                  {y | &0 <= y} /\
                  real_integral {y | &0 <= y} (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * B y) =
                  real_integral (real_interval[&0,ns_l49r_yrel Md lam])
                    (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * B y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. ns_l49r_yend Md lam + &200 <= y ==> ns_l49r_th Md lam y = &0`
  ASSUME_TAC THENL [MESON_TAC[NS_T46A4A_TH_VALUES]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                       ns_l49r_th Md lam y pow 2`; `ns_l49r_yend Md lam + &200`]
                 NS_T46A4B_HALF_COMPACT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      SIMP_TAC[]];
    MP_TAC(SPECL [`\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                       ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)`;
                  `ns_l49r_yend Md lam + &200`] NS_T46A4B_HALF_COMPACT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      SIMP_TAC[]];
    MP_TAC(SPECL [`\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
                       (&1 - ns_l49r_th Md lam y) pow 2 / &4`;
                  `ns_l49r_cex Md Pstar lam h pow 2`; `&1 + &2 * h`;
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
      SUBGOAL_THEN `&2 * --(&1 / &2 + h) * y = --((&1 + &2 * h) * y)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; REAL_ARITH_TAC];
      SIMP_TAC[]];
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46A4B_HALF_COMPACT THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_C_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_T46A4B_C_POW THEN REWRITE_TAC[ns_l49r_E0; ns_l49r_Sh] THEN
      NS_T46A4B_C_TAC;
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(B:real->real) y = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]]);;

(* The window integrals of E0^2 B.                                          *)
let NS_T46A4B_WINDOW2 = prove
 (`!Md Pstar lam h eta B.
     ns_a4b_B Md lam h /\ ns_a4b_C B /\
     (!y. y <= ns_l49r_yrel Md lam - &4 \/ ns_l49r_yrel Md lam - &1 / &2 <= y ==> B y = &0)
     ==> real_integral (real_interval[&0,ns_l49r_yrel Md lam])
           (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * B y) =
         ns_l49r_wint Md lam (\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2 * B y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_wint] THEN
  MP_TAC(ISPECL [`\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * (B:real->real) y`;
                 `&0`; `ns_l49r_yrel Md lam`; `ns_l49r_yrel Md lam - &4`; `ns_l49r_yrel Md lam`]
                NS_T46A4B_SUPPORT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THENL
     [MATCH_MP_TAC NS_T46A4B_C_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_T46A4B_C_POW THEN REWRITE_TAC[ns_l49r_E0; ns_l49r_Sh] THEN
      NS_T46A4B_C_TAC;
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(B:real->real) x = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(B:real->real) x = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`; `eta:real`]
               NS_T46A4B_WINDOW) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`; `&0`]
               NS_T46A4B_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

let NS_T46A4B_INT_LIN7 = prove
 (`!s f1 f2 f3 f4 f5 f6 f7 c1 c2 c3 c4 c5 c6 c7.
     f1 real_integrable_on s /\ f2 real_integrable_on s /\ f3 real_integrable_on s /\
     f4 real_integrable_on s /\ f5 real_integrable_on s /\ f6 real_integrable_on s /\
     f7 real_integrable_on s
     ==> real_integral s (\y. c1 * f1 y + c2 * f2 y + c3 * f3 y + c4 * f4 y + c5 * f5 y +
                              c6 * f6 y + c7 * f7 y) =
         c1 * real_integral s f1 + c2 * real_integral s f2 + c3 * real_integral s f3 +
         c4 * real_integral s f4 + c5 * real_integral s f5 + c6 * real_integral s f6 +
         c7 * real_integral s f7`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. c6 * (f6:real->real) y + c7 * f7 y) real_integrable_on s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_ADD THEN ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(\y. c5 * (f5:real->real) y + c6 * f6 y + c7 * f7 y) real_integrable_on s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_ADD THEN ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(\y. c4 * (f4:real->real) y + c5 * f5 y + c6 * f6 y + c7 * f7 y)
                real_integrable_on s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_ADD THEN ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(\y. c3 * (f3:real->real) y + c4 * f4 y + c5 * f5 y + c6 * f6 y + c7 * f7 y)
                real_integrable_on s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_ADD THEN ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(\y. c2 * (f2:real->real) y + c3 * f3 y + c4 * f4 y + c5 * f5 y + c6 * f6 y +
                     c7 * f7 y) real_integrable_on s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_ADD THEN ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_LMUL]);;

(* int_0^oo E^2 = Th(th^2) f^2 + Th(th (1 - th)) f + Th((1 - th)^2/4) + the   *)
(* angular bump terms 2 a_i q_i + a_i^2 r_i.                                 *)
let NS_T46A4B_E2_DECOMP = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) eta.
     ns_a4b_B Md lam h
     ==> real_integral {y | &0 <= y} (\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2) =
         ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) * ns_l49r_f eta pow 2 +
         ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
         ns_l49r_f eta +
         ns_l49r_Th Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4) +
         (&2 * a1 eta * ns_l49r_aq1 Md Pstar lam h + &2 * a2 eta * ns_l49r_aq2 Md Pstar lam h +
          a1 eta pow 2 * ns_l49r_ar1 Md Pstar lam h + a2 eta pow 2 * ns_l49r_ar2 Md Pstar lam h)`,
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
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_E2_PIECES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!B. ns_a4b_C B /\
        (!y. y <= ns_l49r_yrel Md lam - &4 \/ ns_l49r_yrel Md lam - &1 / &2 <= y ==> B y = &0)
        ==> (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * B y) real_integrable_on {y | &0 <= y} /\
            real_integral {y | &0 <= y} (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * B y) =
            ns_l49r_wint Md lam (\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2 * B y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `B:real->real`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4B_WINDOW2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B1 Md lam y) real_integrable_on
      {y | &0 <= y} /\
    real_integral {y | &0 <= y} (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B1 Md lam y) =
    ns_l49r_aq1 Md Pstar lam h /\
    (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B2 Md lam y) real_integrable_on
      {y | &0 <= y} /\
    real_integral {y | &0 <= y} (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B2 Md lam y) =
    ns_l49r_aq2 Md Pstar lam h /\
    (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B1 Md lam y pow 2) real_integrable_on
      {y | &0 <= y} /\
    real_integral {y | &0 <= y}
      (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B1 Md lam y pow 2) =
    ns_l49r_ar1 Md Pstar lam h /\
    (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B2 Md lam y pow 2) real_integrable_on
      {y | &0 <= y} /\
    real_integral {y | &0 <= y}
      (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B2 Md lam y pow 2) =
    ns_l49r_ar2 Md Pstar lam h`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_aq1; ns_l49r_aq2; ns_l49r_ar1; ns_l49r_ar2] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ns_l49r_B1 Md lam`);
      FIRST_X_ASSUM(MP_TAC o SPEC `ns_l49r_B1 Md lam`);
      FIRST_X_ASSUM(MP_TAC o SPEC `ns_l49r_B2 Md lam`);
      FIRST_X_ASSUM(MP_TAC o SPEC `ns_l49r_B2 Md lam`);
      FIRST_X_ASSUM(MP_TAC o SPEC `\y. ns_l49r_B1 Md lam y pow 2`);
      FIRST_X_ASSUM(MP_TAC o SPEC `\y. ns_l49r_B1 Md lam y pow 2`);
      FIRST_X_ASSUM(MP_TAC o SPEC `\y. ns_l49r_B2 Md lam y pow 2`);
      FIRST_X_ASSUM(MP_TAC o SPEC `\y. ns_l49r_B2 Md lam y pow 2`)] THEN
    REWRITE_TAC[] THEN
    (ANTS_TAC THENL
      [ASM_SIMP_TAC[NS_T46A4B_C_POW; ETA_AX] THEN
       TRY(MATCH_MP_TAC NS_T46A4B_C_POW THEN ASM_REWRITE_TAC[ETA_AX]) THEN
       REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
       CONV_TAC REAL_RAT_REDUCE_CONV;
       SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2) =
    (\y. ns_l49r_f eta pow 2 *
         (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              ns_l49r_th Md lam y pow 2) y +
         ns_l49r_f eta *
         (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) y +
         &1 * (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
              (&1 - ns_l49r_th Md lam y) pow 2 / &4) y +
         (&2 * a1 eta) * (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B1 Md lam y) y +
         (&2 * a2 eta) * (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B2 Md lam y) y +
         (a1 eta pow 2) *
         (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B1 Md lam y pow 2) y +
         (a2 eta pow 2) *
         (\y. ns_l49r_E0 Md Pstar lam h y eta pow 2 * ns_l49r_B2 Md lam y pow 2) y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real` THEN
    SUBGOAL_THEN `ns_l49r_B1 Md lam y * ns_l49r_B2 Md lam y = &0` MP_TAC THENL
     [ASM_CASES_TAC `ns_l49r_B1 Md lam y = &0` THEN ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO];
      ALL_TAC] THEN
    REWRITE_TAC[ns_l49r_Et; ns_l49r_E0; ns_l49r_Sh] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) NS_T46A4B_INT_LIN7 (lhand w))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ETA_AX]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[ETA_AX; ns_l49r_Th] THEN NS_T46A4B_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC);;

(* Pi0 = - int_0^oo Fn^2 when the angular bumps are pressure neutral.       *)
let NS_T46A4B_PI0_EQ = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) eta.
     ns_a4b_B Md lam h /\
     &2 * a1 eta * ns_l49r_aq1 Md Pstar lam h + &2 * a2 eta * ns_l49r_aq2 Md Pstar lam h +
     a1 eta pow 2 * ns_l49r_ar1 Md Pstar lam h + a2 eta pow 2 * ns_l49r_ar2 Md Pstar lam h = &0
     ==> (\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t eta pow 2) real_integrable_on
           {t | &0 <= t} /\
         ns_l49r_Pi0 Md Pstar lam h eta =
         --(real_integral {t | &0 <= t}
              (\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t eta pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`; `eta:real`] NS_T46A4B_FN2_HALF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN
   `real_integral {y | &0 <= y} (\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 / &2) =
    inv(&2) * real_integral {y | &0 <= y} (\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral {y | &0 <= y}
                  (\y. inv(&2) * (&2 * (ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 / &2)))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`\y. &2 * (ns_l49r_Et Md Pstar lam h a1 a2 y eta pow 2 / &2)`; `inv(&2)`;
                   `{y:real | &0 <= y}`] REAL_INTEGRAL_LMUL) THEN
    ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`; `eta:real`] NS_T46A4B_E2_DECOMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_l49r_Pi0] THEN REAL_ARITH_TAC);;

(* The three Th coefficients are nonnegative.                                *)
let NS_T46A4B_TH_POS = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h
     ==> &0 <= ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) /\
         &0 <= ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) /\
         &0 <= ns_l49r_Th Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `&0`] NS_T46A4B_E2_PIECES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_Th] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN TRY(MATCH_MP_TAC REAL_LE_DIV) THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC);;

(* The soft clauses of Lemma A.5: Pi0 is a polynomial in f = 1/(1 + eta^2)  *)
(* with nonnegative coefficients (Th2 + 5 Pstar^2 > 0).                       *)
let NS_T46A4B_PI0_FORM = prove
 (`!Md Pstar lam h eta.
     ns_l49r_Pi0 Md Pstar lam h eta =
     --((&5 * Pstar pow 2 + ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)) *
        inv(&1 + eta pow 2) pow 2 +
        ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
        inv(&1 + eta pow 2) +
        ns_l49r_Th Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4)) / &2`,
  REWRITE_TAC[ns_l49r_Pi0; ns_l49r_f]);;

let NS_T46A4B_PI0_SOFT = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
              smooth_map_on O (lift o ns_l49r_Pi0 Md Pstar lam h o drop)) /\
         (?Om G. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\ G holomorphic_on Om /\
                 (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(ns_l49r_Pi0 Md Pstar lam h eta))) /\
         (!eta. abs eta <= &1
                ==> ns_l49r_Pi0 Md Pstar lam h (--eta) = ns_l49r_Pi0 Md Pstar lam h eta /\
                    ns_l49r_Pi0 Md Pstar lam h eta <=
                    --(&5 / &2 * Pstar pow 2 * inv(&1 + eta pow 2) pow 2)) /\
         (!eta. abs eta <= &1 /\ ~(eta = &0)
                ==> ?D. (ns_l49r_Pi0 Md Pstar lam h has_real_derivative D) (atreal eta) /\
                        &0 < eta * D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_TH_POS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_l49r_Pi0 Md Pstar lam h =
    (\eta. --((&5 * Pstar pow 2 + ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)) *
              inv(&1 + eta pow 2) pow 2 +
              ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
              inv(&1 + eta pow 2) +
              ns_l49r_Th Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4)) / &2)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; NS_T46A4B_PI0_FORM]; ALL_TAC] THEN
  SPEC_TAC(`ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)`, `T2:real`) THEN
  SPEC_TAC(`ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y))`,
           `T1:real`) THEN
  SPEC_TAC(`ns_l49r_Th Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4)`, `T0:real`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!eta. &0 < &1 + eta pow 2` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `C2 = &5 * Pstar pow 2 + T2` THEN
  SUBGOAL_THEN `&0 < C2` ASSUME_TAC THENL
   [EXPAND_TAC "C2" THEN MP_TAC(SPEC `Pstar:real` REAL_LE_POW_2) THEN
    SUBGOAL_THEN `&0 < Pstar pow 2` MP_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV; o_DEF] THEN
    NS_T46A4A_SL_TAC [] THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
    TRY(X_GEN_TAC `x:real^1` THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `drop x` REAL_LE_POW_2) THEN REAL_ARITH_TAC) THEN
    REAL_ARITH_TAC;
    EXISTS_TAC `{z | Im z < &1 / &2} INTER {z | Im z > --(&1 / &2)}` THEN
    EXISTS_TAC `\z. --(Cx C2 * inv(Cx(&1) + z pow 2) pow 2 + Cx T1 * inv(Cx(&1) + z pow 2) +
                       Cx T0) / Cx(&2)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_IM_LT; OPEN_HALFSPACE_IM_GT];
      REWRITE_TAC[IN_INTER; IN_ELIM_THM; IM_CX] THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `!z. z IN {z | Im z < &1 / &2} INTER {z | Im z > --(&1 / &2)}
                        ==> ~(Cx(&1) + z pow 2 = Cx(&0))` ASSUME_TAC THENL
       [X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM; real_gt] THEN
        STRIP_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
        REWRITE_TAC[RE_ADD; RE_CX; RE_POW_2] THEN
        SUBGOAL_THEN `abs(Im z) pow 2 < (&1 / &2) pow 2` MP_TAC THENL
         [MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[REAL_ABS_POS; ARITH_EQ] THEN
          ASM_REAL_ARITH_TAC;
          REWRITE_TAC[REAL_POW2_ABS] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
          MP_TAC(SPEC `Re z` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST; CX_INJ; REAL_ARITH `~(&2 = &0)`] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN
      REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC) THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      TRY(MATCH_MP_TAC HOLOMORPHIC_ON_POW) THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN
      SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_ID];
      X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
      REWRITE_TAC[CX_DIV; CX_NEG; CX_ADD; CX_MUL; CX_POW; CX_INV]];
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[REAL_POW_NEG; ARITH] THEN
    SUBGOAL_THEN `&0 <= inv(&1 + eta pow 2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= T1 * inv(&1 + eta pow 2)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= T2 * inv(&1 + eta pow 2) pow 2` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE]; ALL_TAC] THEN
    UNDISCH_TAC `&0 <= T0` THEN EXPAND_TAC "C2" THEN REAL_ARITH_TAC;
    X_GEN_TAC `eta:real` THEN STRIP_TAC THEN
    EXISTS_TAC `eta * inv(&1 + eta pow 2) pow 2 * (&2 * C2 * inv(&1 + eta pow 2) + T1)` THEN
    CONJ_TAC THENL
     [REAL_DIFF_TAC THEN CONJ_TAC THENL
       [MP_TAC(SPEC `eta:real` (ASSUME `!eta. &0 < &1 + eta pow 2`)) THEN REAL_ARITH_TAC;
        MP_TAC(SPEC `eta:real` (ASSUME `!eta. &0 < &1 + eta pow 2`)) THEN CONV_TAC REAL_FIELD];
      REWRITE_TAC[REAL_MUL_ASSOC; GSYM REAL_POW_2] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_IMP_NZ] THEN
          REWRITE_TAC[REAL_ARITH `&0 < x <=> &0 <= x /\ ~(x = &0)`; REAL_LE_POW_2] THEN
          ASM_REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ];
          MATCH_MP_TAC REAL_POW_LT THEN ASM_SIMP_TAC[REAL_LT_INV_EQ]];
        MATCH_MP_TAC(REAL_ARITH `&0 < a /\ &0 <= b ==> &0 < a + b`) THEN
        ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
        ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN REAL_ARITH_TAC]]]);;

(* ========================================================================= *)
(* Fragment f10: the S-moment.  SA is quadratic in the amplitude value with *)
(* coefficients W f^2 P2, W f^2 mu P1, W f^2 mu^2 P0 + eta^2 K2 - Etot/2   *)
(* (mu = eta (1 + eta^2)); Amp is its root; S(oo) = SA(Amp).                *)
(* ========================================================================= *)

let ns_a4b_W = new_definition
 `ns_a4b_W Md Pstar lam h =
    ns_l49r_A Md Pstar lam h (ns_l49r_yps Md lam) pow 2 * exp(ns_l49r_yps Md lam)`;;

let ns_a4b_Q = new_definition
 `ns_a4b_Q lam t =
    ns_l49r_R0(lam * t) + ns_a4b_al1 lam * ns_l49r_b1 lam t + ns_a4b_al2 lam * ns_l49r_b2 lam t`;;

let ns_a4b_R = new_definition
 `ns_a4b_R Md Pstar lam h t =
    ns_a4b_ga1 Md Pstar lam h * ns_l49r_b1 lam t + ns_a4b_ga2 Md Pstar lam h * ns_l49r_b2 lam t`;;

let ns_a4b_P2 = new_definition
 `ns_a4b_P2 lam = ns_l49r_pint lam (\t. exp(--(&2 * lam * t)) * ns_a4b_Q lam t pow 2)`;;

let ns_a4b_P1 = new_definition
 `ns_a4b_P1 Md Pstar lam h =
    ns_l49r_pint lam (\t. exp(--(&2 * lam * t)) * ns_a4b_Q lam t * ns_a4b_R Md Pstar lam h t)`;;

let ns_a4b_P0 = new_definition
 `ns_a4b_P0 Md Pstar lam h =
    ns_l49r_pint lam (\t. exp(--(&2 * lam * t)) * ns_a4b_R Md Pstar lam h t pow 2)`;;

let NS_T46A4B_C_QR = prove
 (`!Md Pstar lam h. ns_a4b_C (ns_a4b_Q lam) /\ ns_a4b_C (ns_a4b_R Md Pstar lam h)`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ns_a4b_Q lam = \t. ns_l49r_R0(lam * t) + ns_a4b_al1 lam * ns_l49r_b1 lam t +
                                     ns_a4b_al2 lam * ns_l49r_b2 lam t`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_a4b_Q]; ALL_TAC];
    SUBGOAL_THEN `ns_a4b_R Md Pstar lam h = \t. ns_a4b_ga1 Md Pstar lam h * ns_l49r_b1 lam t +
                                                ns_a4b_ga2 Md Pstar lam h * ns_l49r_b2 lam t`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_a4b_R]; ALL_TAC]] THEN
  REWRITE_TAC[ns_l49r_b1; ns_l49r_b2] THEN
  REPEAT((MATCH_MP_TAC NS_T46A4B_C_ADD ORELSE MATCH_MP_TAC NS_T46A4B_C_MUL ORELSE
          MATCH_MP_TAC NS_T46A4B_C_R0 ORELSE MATCH_MP_TAC NS_T46A4B_C_BUMPC3) THEN
         REPEAT CONJ_TAC) THEN
  REWRITE_TAC[ETA_AX; NS_T46A4B_C_CONST; NS_T46A4B_C_ID; NS_T46A4B_C_ETAS]);;

(* SA is quadratic in A.                                                      *)
let NS_T46A4B_SA_FORM = prove
 (`!Md Pstar lam h A eta.
     ns_l49r_SA Md Pstar lam h A eta =
     ns_a4b_W Md Pstar lam h * ns_l49r_f eta pow 2 *
     (A pow 2 * ns_a4b_P2 lam + &2 * A * (eta * (&1 + eta pow 2)) * ns_a4b_P1 Md Pstar lam h +
      (eta * (&1 + eta pow 2)) pow 2 * ns_a4b_P0 Md Pstar lam h) +
     eta pow 2 * ns_l49r_K2 Md - ns_l49r_Etot Md Pstar lam h eta / &2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49r_SA; ns_a4b_W; NS_T46A4B_CC_AFFINE] THEN
  REWRITE_TAC[ns_a4b_P2; ns_a4b_P1; ns_a4b_P0; ns_l49r_pint] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_QR) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. exp(--(&2 * lam * t)) * ns_a4b_Q lam t pow 2`;
                 `\t. exp(--(&2 * lam * t)) * ns_a4b_Q lam t * ns_a4b_R Md Pstar lam h t`;
                 `\t. exp(--(&2 * lam * t)) * ns_a4b_R Md Pstar lam h t pow 2`;
                 `A pow 2`; `&2 * A * (eta * (&1 + eta pow 2))`; `(eta * (&1 + eta pow 2)) pow 2`;
                 `&0`; `&13 / lam`] NS_T46A4B_INT_LIN3) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC NS_T46A4B_C_POW) THEN ASM_REWRITE_TAC[ETA_AX] THEN NS_T46A4B_C_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,&13 / lam])
      (\t. exp(--(&2 * lam * t)) *
           (A * ns_l49r_R0(lam * t) +
            (ns_a4b_al1 lam * A + eta * (&1 + eta pow 2) * ns_a4b_ga1 Md Pstar lam h) *
            ns_l49r_b1 lam t +
            (ns_a4b_al2 lam * A + eta * (&1 + eta pow 2) * ns_a4b_ga2 Md Pstar lam h) *
            ns_l49r_b2 lam t) pow 2) =
    real_integral (real_interval[&0,&13 / lam])
      (\t. A pow 2 * (\t. exp(--(&2 * lam * t)) * ns_a4b_Q lam t pow 2) t +
           (&2 * A * (eta * (&1 + eta pow 2))) *
           (\t. exp(--(&2 * lam * t)) * ns_a4b_Q lam t * ns_a4b_R Md Pstar lam h t) t +
           (eta * (&1 + eta pow 2)) pow 2 *
           (\t. exp(--(&2 * lam * t)) * ns_a4b_R Md Pstar lam h t pow 2) t)`
  SUBST1_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_a4b_Q; ns_a4b_R] THEN GEN_TAC THEN
    CONV_TAC REAL_RING;
    ASM_REWRITE_TAC[] THEN NS_T46A4B_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC]);;

let NS_T46A4B_G_FORMS = prove
 (`!Md Pstar lam h eta.
     ns_l49r_G2 Md Pstar lam h eta =
     ns_a4b_W Md Pstar lam h * ns_l49r_f eta pow 2 * ns_a4b_P2 lam /\
     ns_l49r_G1 Md Pstar lam h eta =
     ns_a4b_W Md Pstar lam h * ns_l49r_f eta pow 2 * (eta * (&1 + eta pow 2)) *
     ns_a4b_P1 Md Pstar lam h /\
     ns_l49r_G0 Md Pstar lam h eta =
     ns_a4b_W Md Pstar lam h * ns_l49r_f eta pow 2 * (eta * (&1 + eta pow 2)) pow 2 *
     ns_a4b_P0 Md Pstar lam h +
     eta pow 2 * ns_l49r_K2 Md - ns_l49r_Etot Md Pstar lam h eta / &2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49r_G0; ns_l49r_G1; ns_l49r_G2; NS_T46A4B_SA_FORM] THEN
  CONV_TAC REAL_RING);;

let NS_T46A4B_SA_QUAD = prove
 (`!Md Pstar lam h A eta.
     ns_l49r_SA Md Pstar lam h A eta =
     ns_l49r_G2 Md Pstar lam h eta * A pow 2 + &2 * ns_l49r_G1 Md Pstar lam h eta * A +
     ns_l49r_G0 Md Pstar lam h eta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_T46A4B_G_FORMS; NS_T46A4B_SA_FORM] THEN CONV_TAC REAL_RING);;

let NS_T46A4B_AMP_ROOT = prove
 (`!Md Pstar lam h eta.
     ~(ns_l49r_G2 Md Pstar lam h eta = &0) /\
     &0 <= ns_l49r_G1 Md Pstar lam h eta pow 2 -
           ns_l49r_G2 Md Pstar lam h eta * ns_l49r_G0 Md Pstar lam h eta
     ==> ns_l49r_SA Md Pstar lam h (ns_l49r_Amp Md Pstar lam h eta) eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NS_T46A4B_SA_QUAD; ns_l49r_Amp] THEN
  MP_TAC(SPEC `ns_l49r_G1 Md Pstar lam h eta pow 2 -
               ns_l49r_G2 Md Pstar lam h eta * ns_l49r_G0 Md Pstar lam h eta` SQRT_POW_2) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(ns_l49r_G2 Md Pstar lam h eta = &0)` THEN
  SPEC_TAC(`sqrt(ns_l49r_G1 Md Pstar lam h eta pow 2 -
                 ns_l49r_G2 Md Pstar lam h eta * ns_l49r_G0 Md Pstar lam h eta)`, `s:real`) THEN
  SPEC_TAC(`ns_l49r_G0 Md Pstar lam h eta`, `g0:real`) THEN
  SPEC_TAC(`ns_l49r_G1 Md Pstar lam h eta`, `g1:real`) THEN
  SPEC_TAC(`ns_l49r_G2 Md Pstar lam h eta`, `g2:real`) THEN
  CONV_TAC REAL_FIELD);;

(* The U^2 energy of the template on the half-line.                          *)
let NS_T46A4B_U2_INT = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) eta.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> (\y. ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta pow 2 * exp y)
           real_integrable_on {y | &0 <= y} /\
         real_integral {y | &0 <= y}
           (\y. ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta pow 2 * exp y) =
         eta pow 2 * (ns_l49r_K2 Md - &16) +
         ns_a4b_W Md Pstar lam h * ns_l49r_f eta pow 2 *
         ns_l49r_pint lam (\t. exp(--(&2 * lam * t)) * ns_l49r_Rb lam Amp c1 c2 t eta pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `exp(ns_l49r_yend Md lam)`] NS_T46A4B_XV_POS) THEN
  ASM_REWRITE_TAC[ns_l49r_xv; REAL_LE_REFL; LOG_EXP] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`]
               NS_T46A4B_U_STAGES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `g = \y. ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta pow 2 * exp y` THEN
  SUBGOAL_THEN `ns_a4b_C g` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC NS_T46A4B_C_MUL THEN
    ASM_SIMP_TAC[NS_T46A4B_C_POW; NS_T46A4B_C_UT; ETA_AX; NS_T46A4B_C_EXP0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:real->real`; `ns_l49r_yend Md lam`] NS_T46A4B_HALF_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "g" THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`g:real->real`; `&0`; `ns_l49r_yend Md lam`; `ns_l49r_yps Md lam`]
                REAL_INTEGRAL_COMBINE) THEN
  ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  BINOP_TAC THENL
   [REWRITE_TAC[ns_l49r_K2; REAL_ARITH `(&16 + x) - &16 = x`] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&0,ns_l49r_yps Md lam])
                  (\y. eta pow 2 * (ns_l49r_k Md y pow 2 * exp y))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN EXPAND_TAC "g" THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_a4b_C (\y. ns_l49r_k Md y pow 2 * exp y)` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_C_MUL THEN ASM_SIMP_TAC[NS_T46A4B_C_POW; NS_T46A4B_C_K0; ETA_AX;
                                                    NS_T46A4B_C_EXP0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(\y. ns_l49r_k Md y pow 2 * exp y) real_integrable_on
                  real_interval[&0,ns_l49r_yps Md lam]` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_C_INTEGRABLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INTEGRAL_LMUL] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`\y. ns_l49r_k Md y pow 2 * exp y`; `&0`; `ns_l49r_yps Md lam`; `exp Md`]
                  REAL_INTEGRAL_COMBINE) THEN
    ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE; REAL_EXP_POS_LE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(REAL_ARITH `b = &0 ==> a + b = a`) THEN
    MATCH_MP_TAC NS_T46A4B_INT_ZERO THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_yps Md lam`]
               NS_T46A4B_A_HOLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `ns_a4b_W Md Pstar lam h =
                ns_l49r_cpatch Md Pstar lam h pow 2 * exp(--(&2 * lam * ns_l49r_yps Md lam))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_a4b_W; REAL_POW_MUL; GSYM REAL_EXP_N; GSYM REAL_MUL_ASSOC;
                    GSYM REAL_EXP_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[ns_l49r_yps Md lam,ns_l49r_yend Md lam])
                (\y. (ns_a4b_W Md Pstar lam h * ns_l49r_f eta pow 2) *
                     (\t. exp(--(&2 * lam * t)) * ns_l49r_Rb lam Amp c1 c2 t eta pow 2)
                     (y - ns_l49r_yps Md lam))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                  `a2:real->real`; `x:real`; `eta:real`] NS_T46A4B_E_STAGES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`] NS_T46A4B_A_HOLD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `exp(--(&1 / &2 + lam) * x) pow 2 * exp x =
                  exp(--(&2 * lam * ns_l49r_yps Md lam)) *
                  exp(--(&2 * lam * (x - ns_l49r_yps Md lam)))` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      CONV_TAC REAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `lam:real`;
                 `\t. exp(--(&2 * lam * t)) * ns_l49r_Rb lam Amp c1 c2 t eta pow 2`]
                NS_T46A4B_PULSE_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL
     [NS_T46A4B_C_TAC; MATCH_MP_TAC NS_T46A4B_C_POW THEN REWRITE_TAC[NS_T46A4B_C_RB]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(REAL_ARITH `x = (a * b) * c ==> x = a * b * c`) THEN
  MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC NS_T46A4B_C_INTEGRABLE THEN
  MATCH_MP_TAC NS_T46A4B_C_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_C_MUL THEN CONJ_TAC THENL
     [NS_T46A4B_C_TAC; MATCH_MP_TAC NS_T46A4B_C_POW THEN REWRITE_TAC[NS_T46A4B_C_RB]];
    NS_T46A4B_C_TAC]);;

(* S(x) tends to SA(Amp) at infinity.                                         *)
let NS_T46A4B_S_INF = prove
 (`!Md Pstar lam h eta.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> ((\x. ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta) --->
          ns_l49r_SA Md Pstar lam h (ns_l49r_Amp Md Pstar lam h eta) eta) at_posinfinity`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  ABBREV_TAC `a1s = ns_l49r_a1 Md Pstar lam h` THEN
  ABBREV_TAC `a2s = ns_l49r_a2 Md Pstar lam h` THEN
  ABBREV_TAC `Ams = ns_l49r_Amp Md Pstar lam h` THEN
  ABBREV_TAC `c1s = ns_l49r_c1 Md Pstar lam h` THEN
  ABBREV_TAC `c2s = ns_l49r_c2 Md Pstar lam h` THEN
  SUBGOAL_THEN `ns_l49r_Fn Md Pstar lam h = ns_l49r_FT Md Pstar lam h a1s a2s /\
                ns_l49r_Un Md Pstar lam h = ns_l49r_UT Md Pstar lam h Ams c1s c2s a1s a2s /\
                (!y. ns_l49r_E Md Pstar lam h y eta = ns_l49r_Et Md Pstar lam h a1s a2s y eta)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a1s"; "a2s"; "Ams"; "c1s"; "c2s"] THEN
    REWRITE_TAC[ns_l49r_Fn; ns_l49r_FT; ns_l49r_E; ns_l49r_Un; ns_l49r_UT; ns_l49r_U];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `g = \y. (ns_l49r_Ut Md Pstar lam h Ams c1s c2s a1s a2s y eta pow 2 -
                       ns_l49r_Et Md Pstar lam h a1s a2s y eta pow 2 / &2) * exp y` THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Ams:real->real`;
                `c1s:real->real`; `c2s:real->real`; `a1s:real->real`; `a2s:real->real`;
                `eta:real`] NS_T46A4B_U2_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\y. ns_l49r_Et Md Pstar lam h a1s a2s y eta pow 2 * exp y) real_integrable_on
                {y | &0 <= y}` ASSUME_TAC THENL
   [MP_TAC(SPECL [`\y. ns_l49r_Et Md Pstar lam h a1s a2s y eta pow 2 * exp y`;
                  `ns_l49r_cex Md Pstar lam h pow 2`; `&2 * h`;
                  `ns_l49r_ytail Md lam h + &3`] NS_T46A4B_HALF_TAIL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46A4B_C_MUL THEN
        ASM_SIMP_TAC[NS_T46A4B_C_POW; NS_T46A4B_C_ET; ETA_AX; NS_T46A4B_C_EXP0];
        ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1s:real->real`;
                      `a2s:real->real`; `y:real`; `eta:real`] NS_T46A4B_E_FAR) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
        REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N; GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
        AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `g real_integrable_on {y | &0 <= y} /\
                real_integral {y | &0 <= y} g =
                real_integral {y | &0 <= y}
                  (\y. ns_l49r_Ut Md Pstar lam h Ams c1s c2s a1s a2s y eta pow 2 * exp y) -
                inv(&2) * real_integral {y | &0 <= y}
                  (\y. ns_l49r_Et Md Pstar lam h a1s a2s y eta pow 2 * exp y)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `g = (\y. (\y. ns_l49r_Ut Md Pstar lam h Ams c1s c2s a1s a2s y eta pow 2 * exp y) y -
                           inv(&2) * (\y. ns_l49r_Et Md Pstar lam h a1s a2s y eta pow 2 * exp y) y)`
    SUBST1_TAC THENL
     [EXPAND_TAC "g" THEN REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INTEGRABLE_SUB; REAL_INTEGRABLE_LMUL; REAL_INTEGRAL_SUB;
                 REAL_INTEGRAL_LMUL; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_a4b_C g` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC NS_T46A4B_C_MUL THEN REWRITE_TAC[NS_T46A4B_C_EXP0; ETA_AX] THEN
    MATCH_MP_TAC NS_T46A4B_C_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_C_POW THEN ASM_SIMP_TAC[NS_T46A4B_C_UT];
      MATCH_MP_TAC NS_T46A4B_C_DIVC THEN MATCH_MP_TAC NS_T46A4B_C_POW THEN
      ASM_SIMP_TAC[NS_T46A4B_C_ET]];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\x. (&16 * eta pow 2 - &5 / &12 * Pstar pow 2 * ns_l49r_f eta pow 2) +
                  real_integral (real_interval[&0,log x]) g` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN EXISTS_TAC `&1` THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Ams:real->real`;
                  `c1s:real->real`; `c2s:real->real`; `a1s:real->real`; `a2s:real->real`;
                  `x:real`; `eta:real`] NS_T46A4B_MOMENTS_X) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "g" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_l49r_SA Md Pstar lam h (Ams eta) eta =
    (&16 * eta pow 2 - &5 / &12 * Pstar pow 2 * ns_l49r_f eta pow 2) +
    real_integral {y | &0 <= y} g` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_l49r_SA; ns_l49r_Etot; ns_a4b_W; ns_l49r_Rb] THEN
    SUBGOAL_THEN `(c1s:real->real) eta = ns_l49r_cc1 Md Pstar lam h (Ams eta) eta /\
                  (c2s:real->real) eta = ns_l49r_cc2 Md Pstar lam h (Ams eta) eta`
    (fun th -> REWRITE_TAC[th]) THENL
     [MAP_EVERY EXPAND_TAC ["c1s"; "c2s"; "Ams"] THEN REWRITE_TAC[ns_l49r_c1; ns_l49r_c2];
      ALL_TAC] THEN
    NS_T46A4B_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_REAL_INTEGRAL_HALFLINE_LIM) THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; real_ge] THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN EXISTS_TAC `exp B` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT]);;

(* ========================================================================= *)
(* Fragment f11: the lag through the exterior transition: Qp ~ rho, Qre >= *)
(* (1 - h) Tl / e, hence T7 >= 4 for every h < lam / 2 < 1/2000.            *)
(* ========================================================================= *)

let NS_T46A4B_RHO_FACTS = prove
 (`!h. &0 < h /\ h < &1 / &2000
       ==> &0 < ns_l49r_rho h /\ ns_l49r_rho h < &1 / &1000 /\ ns_l49r_rho h = h / &1000`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_rho] THEN ASM_REAL_ARITH_TAC);;

(* Qp = rho (1 + (1-h) int_0^3 e^((1-h)v) psi_o(v) dv) / (1 - rho).          *)
let NS_T46A4B_QP_BOUNDS = prove
 (`!h. &0 < h /\ h < &1 / &2000
       ==> ns_l49r_rho h / (&1 - ns_l49r_rho h) <= ns_l49r_Qp h /\
           ns_l49r_Qp h <= &100 * ns_l49r_rho h`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_l49r_rho h /\ ns_l49r_rho h < &1 / &1000` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_rho] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `r = ns_l49r_rho h` THEN
  ABBREV_TAC `Jp = real_integral (real_interval[&0,&3])
                     (\v. exp((&1 - h) * v) * (&1 - ns_l49_sig((v - &1) / &2)))` THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,&3]) (\v. exp((&1 - h) * v) * ns_l49_fo r v) =
                (exp((&1 - h) * &3) - exp((&1 - h) * &0)) / (&1 - h) - r * Jp` ASSUME_TAC THENL
   [EXPAND_TAC "Jp" THEN REWRITE_TAC[ns_l49_fo] THEN
    MP_TAC(SPECL [`&1 - h`; `&0`; `&3`] NS_T46A4B_EXP_INT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE)] THEN
    MP_TAC(ISPECL [`\v. exp((&1 - h) * v)`;
                   `\v. exp((&1 - h) * v) * (&1 - ns_l49_sig((v - &1) / &2))`;
                   `&1`; `--r`; `&0`; `&3`] NS_T46A4B_INT_LIN2) THEN
    ANTS_TAC THENL [CONJ_TAC THEN NS_T46A4B_C_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LID] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REAL_ARITH `a - r * b = a + --r * b`; GSYM th]) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Jp /\ Jp <= &3 * exp(&3)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Jp" THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_INT_POS THEN CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MP_TAC(SPEC `(x - &1) / &2` NS_T46A4A_SIG_BASIC) THEN REAL_ARITH_TAC;
      MP_TAC(ISPECL [`\v. exp((&1 - h) * v) * (&1 - ns_l49_sig((v - &1) / &2))`; `&0`; `&3`;
                     `exp(&3)`] NS_T46A4B_INT_UPPER) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        REWRITE_TAC[REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN
        MP_TAC(SPEC `(x - &1) / &2` NS_T46A4A_SIG_BASIC) THEN
        SUBGOAL_THEN `(&1 - h) * x <= &3` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &3` THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
          REAL_ARITH_TAC];
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_Qp h = r * (&1 + (&1 - h) * Jp) / (&1 - r)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_l49r_Qp] THEN REWRITE_TAC[REAL_MUL_RZERO; REAL_EXP_0] THEN
    SUBGOAL_THEN `~(&1 - h = &0) /\ ~(&1 - r = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `(&1 - h) * &3 = &3 * (&1 - h)`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(&3) <= &21` ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(&3) = exp(&1) pow 3` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2719 / &1000) pow 3` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MP_TAC E_APPROX_32 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 - h) * Jp /\ (&1 - h) * Jp <= &63` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &63` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SPEC_TAC(`(&1 - h) * Jp`, `P:real`) THEN GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `&0 < &1 - r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `r * (&1 + P) / (&1 - r) = (r * (&1 + P)) / (&1 - r)`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= r * x ==> r <= r * (&1 + x)`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `r * &64` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&100 * r) * &999 / &1000` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]]);;

(* The transition slope rs on the pieces of [0, oo).                        *)
let NS_T46A4B_RS_PIECES = prove
 (`!lam h t. &0 < h /\ h < lam /\ lam < &1 /\ &0 < ns_l49r_Tl h
     ==> (t <= &1 + ns_l49r_Tl h ==> --lam - (&1 - lam) <= ns_l49r_rs lam h t /\
                                    ns_l49r_rs lam h t <= --lam) /\
         (&1 <= t /\ t <= &1 + ns_l49r_Tl h ==> ns_l49r_rs lam h t = --(&1)) /\
         (&1 + ns_l49r_Tl h <= t ==> --(&1) <= ns_l49r_rs lam h t /\
                                    ns_l49r_rs lam h t <= --h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_rs] THEN
  MP_TAC(SPEC `t:real` NS_T46A4A_SIG_BASIC) THEN
  MP_TAC(SPEC `t - (&1 + ns_l49r_Tl h)` NS_T46A4A_SIG_BASIC) THEN
  SPEC_TAC(`ns_l49_sig(t - (&1 + ns_l49r_Tl h))`, `s2:real`) THEN
  SPEC_TAC(`ns_l49_sig t`, `s1:real`) THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `s2 = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&1 - lam) * s1 <= (&1 - lam) * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `s2 = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (&1 - lam) * s1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `s2 = &0 /\ s1 = &1` (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `s1 = &1` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (&1 - h) * s2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `s1 = &1` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&1 - h) * s2 <= (&1 - h) * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

let NS_T46A4B_EXPRINT_CONT_ON = prove
 (`!lam h T2. &0 <= T2 ==> (\s. exp(ns_l49r_rint lam h s)) real_continuous_on real_interval[&0,T2]`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_WITHINREAL THEN
  EXISTS_TAC `exp(ns_l49r_rint lam h x) * (&1 + ns_l49r_rs lam h x)` THEN
  ASM_SIMP_TAC[NS_T46A4B_RINT_DERIV]);;

(* rint is constant on the hold [1, 1 + Tl] and grows by at most 1 after it. *)
let NS_T46A4B_RINT_HOLD = prove
 (`!lam h s. &0 < h /\ h < lam /\ lam < &1 /\ &0 < ns_l49r_Tl h
     ==> (&1 <= s /\ s <= &1 + ns_l49r_Tl h ==> ns_l49r_rint lam h s = ns_l49r_rint lam h (&1)) /\
         ns_l49r_rint lam h (&2 + ns_l49r_Tl h) <= ns_l49r_rint lam h (&1) + &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_C_RS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a b. &0 <= a /\ a <= b
                      ==> ns_l49r_rint lam h b =
                          ns_l49r_rint lam h a +
                          real_integral (real_interval[a,b]) (\s. &1 + ns_l49r_rs lam h s)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_rint] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`&1`; `s:real`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `b = &0 ==> a + b = a`) THEN
    MATCH_MP_TAC NS_T46A4B_INT_ZERO THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`lam:real`; `h:real`; `x:real`] NS_T46A4B_RS_PIECES) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`&1`; `&1 + ns_l49r_Tl h`]) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`&1 + ns_l49r_Tl h`; `&2 + ns_l49r_Tl h`]) THEN
  REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  SUBGOAL_THEN `real_integral (real_interval[&1,&1 + ns_l49r_Tl h]) (\s. &1 + ns_l49r_rs lam h s) = &0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_ZERO THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`lam:real`; `h:real`; `x:real`] NS_T46A4B_RS_PIECES) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= &1 ==> (a + &0) + b <= a + &1`) THEN
  MP_TAC(ISPECL [`\s. &1 + ns_l49r_rs lam h s`; `&1 + ns_l49r_Tl h`; `&2 + ns_l49r_Tl h`; `&1`]
                NS_T46A4B_INT_UPPER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`lam:real`; `h:real`; `x:real`] NS_T46A4B_RS_PIECES) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

(* Qre >= (1 - h) Tl / e.                                                    *)
let NS_T46A4B_QRE_LOWER = prove
 (`!lam h. &0 < h /\ &2 * h < lam /\ lam < &1 / &1000 /\ &0 < ns_l49r_Tl h
           ==> (&1 - h) * ns_l49r_Tl h * exp(--(&1)) <= ns_l49r_Qre lam h`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `T2 = &2 + ns_l49r_Tl h` THEN
  SUBGOAL_THEN `&0 < T2` ASSUME_TAC THENL [EXPAND_TAC "T2" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_C_RS) THEN STRIP_TAC THEN
  ABBREV_TAC `g = \s. exp(ns_l49r_rint lam h s) * (--(ns_l49r_rs lam h s) - h)` THEN
  SUBGOAL_THEN `!a b. &0 <= a /\ a <= b /\ b <= T2 ==> g real_integrable_on real_interval[a,b]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN
    EXISTS_TAC `real_interval[&0,T2]` THEN
    REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN EXPAND_TAC "g" THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
    ASM_SIMP_TAC[NS_T46A4B_EXPRINT_CONT_ON; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC NS_T46A4B_C_ON THEN NS_T46A4B_C_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. &0 <= s /\ s <= T2 ==> &0 <= g s` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MP_TAC(SPECL [`lam:real`; `h:real`; `s:real`] NS_T46A4B_RS_PIECES) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `s <= &1 + ns_l49r_Tl h` THEN ASM_REWRITE_TAC[] THEN
    TRY(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN STRIP_TAC THEN
    TRY(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
        [ASM_REAL_ARITH_TAC; STRIP_TAC]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `h:real`; `&1`] NS_T46A4B_RINT_HOLD) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `ns_l49r_Tl h * (&1 - h) * exp(ns_l49r_rint lam h (&1)) <=
                real_integral (real_interval[&0,T2]) g` ASSUME_TAC THENL
   [SUBGOAL_THEN `real_integral (real_interval[&0,T2]) g =
                  real_integral (real_interval[&0,&1]) g +
                  real_integral (real_interval[&1,&1 + ns_l49r_Tl h]) g +
                  real_integral (real_interval[&1 + ns_l49r_Tl h,T2]) g` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`g:real->real`; `&0`; `T2:real`; `&1`] REAL_INTEGRAL_COMBINE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
         [EXPAND_TAC "T2" THEN ASM_REAL_ARITH_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
       [EXPAND_TAC "T2" THEN ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "T2" THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ b = x /\ &0 <= c ==> x <= a + b + c`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_POS THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "T2" THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        EXPAND_TAC "T2" THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `real_integral (real_interval[&1,&1 + ns_l49r_Tl h])
                    (\s. (&1 - h) * exp(ns_l49r_rint lam h (&1)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
        REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
        MP_TAC(SPECL [`lam:real`; `h:real`; `x:real`] NS_T46A4B_RINT_HOLD) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
        MP_TAC(SPECL [`lam:real`; `h:real`; `x:real`] NS_T46A4B_RS_PIECES) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN REAL_ARITH_TAC;
        SUBGOAL_THEN `&1 <= &1 + ns_l49r_Tl h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THEN REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_INTEGRAL_POS THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "T2" THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        EXPAND_TAC "T2" THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_Qre] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= (lam - h) / (&1 - lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(--(ns_l49r_rint lam h T2)) *
              (ns_l49r_Tl h * (&1 - h) * exp(ns_l49r_rint lam h (&1)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `exp(--(ns_l49r_rint lam h T2)) *
                (ns_l49r_Tl h * (&1 - h) * exp(ns_l49r_rint lam h (&1))) =
                (&1 - h) * ns_l49r_Tl h *
                exp(ns_l49r_rint lam h (&1) - ns_l49r_rint lam h T2)` SUBST1_TAC THENL
   [REWRITE_TAC[real_sub; REAL_EXP_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC);;

(* T7 >= 4 (and Qre, Qp > 0) for every h with 2h < lam < 1/1000.            *)
let NS_T46A4B_T7_GE4 = prove
 (`!lam h. &0 < h /\ &2 * h < lam /\ lam < &1 / &1000
           ==> &0 < ns_l49r_Tl h /\ &0 < ns_l49r_Qre lam h /\ &0 < ns_l49r_Qp h /\
               &4 <= ns_l49r_T7 lam h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `h < &1 / &2000` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `exp(&1) <= &2719 / &1000` ASSUME_TAC THENL
   [MP_TAC E_APPROX_32 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= log(inv h)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    REWRITE_TAC[REAL_EXP_POS_LT] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&2000` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RINV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 <= ns_l49r_Tl h` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_Tl] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_QRE_LOWER) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPEC `h:real` NS_T46A4B_QP_BOUNDS) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_l49r_rho h /\ ns_l49r_rho h < &1 / &1000 /\ ns_l49r_rho h <= h / &1000`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[ns_l49r_rho] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_l49r_Qp h` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `ns_l49r_rho h / (&1 - ns_l49r_rho h)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_l49r_Qre lam h` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 - h) * ns_l49r_Tl h * exp(--(&1))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `exp(--(&1)) * exp(&1) = &1` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_ADD_LINV; REAL_EXP_0]; ALL_TAC] THEN
    SUBGOAL_THEN `&1000 / &2719 <= exp(--(&1))` ASSUME_TAC THENL
     [MP_TAC(SPEC `--(&1)` REAL_EXP_POS_LT) THEN MP_TAC(SPEC `&1` REAL_EXP_POS_LT) THEN
      UNDISCH_TAC `exp(--(&1)) * exp(&1) = &1` THEN UNDISCH_TAC `exp(&1) <= &2719 / &1000` THEN
      SPEC_TAC(`exp(--(&1))`, `u:real`) THEN SPEC_TAC(`exp(&1)`, `v:real`) THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `u = inv v` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_MUL_LINV_UNIQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `&1000 / &2719 = inv(&2719 / &1000)` SUBST1_TAC THENL
       [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&99 / &100 * &4 <= (&1 - h) * ns_l49r_Tl h` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&99 / &100 * &4) * (&1000 / &2719) <= ((&1 - h) * ns_l49r_Tl h) * exp(--(&1))`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_l49r_Qre lam h /\ &0 < ns_l49r_Tl h` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_l49r_T7] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `h < &1 / &2000 ==> &0 < &1 - h`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < h ==> &4 * (&1 - h) <= &4`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  REWRITE_TAC[REAL_EXP_POS_LT] THEN
  SUBGOAL_THEN `exp(&4) <= &55` ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(&4) = exp(&1) pow 4` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2719 / &1000) pow 4` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&55` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&55 * (&100 * ns_l49r_rho h)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f12: calculus of the closed-form roots.  A differentiation      *)
(* conversion that also uses given derivative theorems for abstract         *)
(* functions (REAL_DIFF_CONV with a temporarily extended theorem list), the *)
(* derivative of the small root -2 ga / (be - sqrt(be^2 - 4 al ga)) and of  *)
(* the root (-g1 + sqrt(g1^2 - c g0)) / c, in the implicit forms            *)
(* (be' a + ga') / s and -(2 g1' A + g0') / (2 s), with bounds.             *)
(* ========================================================================= *)

let NS_T46A4B_ETA_DERIV = prove
 (`!(f:real->real) f' net. (f has_real_derivative f') net
                           ==> ((\x. f x) has_real_derivative f') net`,
  REWRITE_TAC[ETA_AX]);;

let NS_T46A4B_DIFF_CONV ths tm =
  let old = !real_differentiation_theorems in
  let extra = ths @ map (MATCH_MP NS_T46A4B_ETA_DERIV) ths in
  real_differentiation_theorems := extra @ old;
  try let res = REAL_DIFF_CONV tm in
      real_differentiation_theorems := old; res
  with e -> (real_differentiation_theorems := old; raise e);;

(* Differentiate the goal (f has_real_derivative D) net, using also the     *)
(* derivative assumptions; leaves the side conditions and D' = D.            *)
let NS_T46A4B_DIFF_TAC : tactic =
  let pth = MESON[]
   `((f:real->real) has_real_derivative f') net ==> f' = g' ==> (f has_real_derivative g') net` in
  fun (asl,w) ->
    let ths = filter (fun th -> can (term_match []
                `((f:real->real) has_real_derivative (f':real)) (net:(real)net)`) (concl th))
                (map snd asl) in
    let th = MATCH_MP pth (NS_T46A4B_DIFF_CONV ths w) in
    MATCH_MP_TAC (repeat (GEN_REWRITE_RULE I [IMP_IMP]) (DISCH_ALL th)) (asl,w);;

let NS_T46A4B_ALG_SR = prove
 (`!al b g b' g' s.
     s pow 2 = b pow 2 - &4 * al * g /\ &0 < s /\ ~(b - s = &0)
     ==> (--(&2 * g') * (b - s) - --(&2 * g) * (b' - (&2 * b * b' - &4 * al * g') * inv(&2 * s))) /
         (b - s) pow 2 =
         (b' * (--(&2 * g) / (b - s)) + g') / s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(s = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 * al * g = b pow 2 - s pow 2` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `s pow 2 = b pow 2 - &4 * al * g` THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  CONV_TAC REAL_FIELD);;

(* The derivative of the small root.                                          *)
let NS_T46A4B_SMALL_ROOT_DERIV = prove
 (`!al (be:real->real) (ga:real->real) be' ga' x.
     (be has_real_derivative be') (atreal x) /\ (ga has_real_derivative ga') (atreal x) /\
     &0 < be x pow 2 - &4 * al * ga x /\ ~(be x - sqrt(be x pow 2 - &4 * al * ga x) = &0)
     ==> ((\x. --(&2 * ga x) / (be x - sqrt(be x pow 2 - &4 * al * ga x)))
          has_real_derivative
          ((be' * (--(&2 * ga x) / (be x - sqrt(be x pow 2 - &4 * al * ga x))) + ga') /
           sqrt(be x pow 2 - &4 * al * ga x))) (atreal x)`,
  REPEAT STRIP_TAC THEN NS_T46A4B_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
  MATCH_MP_TAC NS_T46A4B_ALG_SR THEN
  ASM_SIMP_TAC[SQRT_POW_2; SQRT_POS_LT; REAL_LT_IMP_LE]);;

(* Bounds for the small root when be < 0, al >= 0 and 8 al |ga| <= be^2.     *)
let NS_T46A4B_DIV_LE_TWO = prove
 (`!N s b. &0 <= N /\ &0 < s /\ &0 < b /\ b <= &2 * s ==> N / s <= &2 * N / b`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN
  REWRITE_TAC[real_div] THEN
  SUBGOAL_THEN `(&2 * N * inv b) * s = (N * inv b) * (&2 * s)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(N * inv b) * b` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_RID; REAL_LE_REFL];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]]);;

let NS_T46A4B_SMALL_ROOT_BOUNDS = prove
 (`!al be ga be' ga'.
     be < &0 /\ &0 <= al /\ &8 * al * abs ga <= be pow 2
     ==> &0 < be pow 2 - &4 * al * ga /\
         be - sqrt(be pow 2 - &4 * al * ga) < &0 /\
         abs(--(&2 * ga) / (be - sqrt(be pow 2 - &4 * al * ga))) <= &2 * abs ga / abs be /\
         abs((be' * (--(&2 * ga) / (be - sqrt(be pow 2 - &4 * al * ga))) + ga') /
             sqrt(be pow 2 - &4 * al * ga)) <=
         &2 * (abs be' * abs(--(&2 * ga) / (be - sqrt(be pow 2 - &4 * al * ga))) + abs ga') /
         abs be`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&4 * al * ga <= &4 * al * abs ga` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < be pow 2` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = be pow 2 - &4 * al * ga` THEN
  SUBGOAL_THEN `be pow 2 / &2 <= d /\ &0 < d` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `s = sqrt d` THEN
  SUBGOAL_THEN `&0 < s /\ s pow 2 = d` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `abs be <= &2 * s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[ARITH_EQ; REAL_POW2_ABS] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs be <= abs(be - s) /\ be - s < &0 /\ &0 < abs be` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs(--(&2 * ga) / (be - s)) <= &2 * abs ga / abs be` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NEG; REAL_ABS_MUL; REAL_ABS_NUM] THEN
    REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = --(&2 * ga) / (be - s)` THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN
  SUBGOAL_THEN `abs s = s` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(abs be' * abs a + abs ga') / s` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN REWRITE_TAC[GSYM REAL_ABS_MUL] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_T46A4B_DIV_LE_TWO THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS]]);;

(* The root (-g1 + sqrt(g1^2 - c g0)) / c with a constant c > 0.            *)
let NS_T46A4B_ALG_PR = prove
 (`!c g1 g0 g1' g0' s.
     s pow 2 = g1 pow 2 - c * g0 /\ &0 < s /\ &0 < c
     ==> (--g1' + (&2 * g1 * g1' - c * g0') * inv(&2 * s)) / c =
         --(&2 * g1' * ((--g1 + s) / c) + g0') / (&2 * s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(s = &0) /\ ~(c = &0)` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  CONV_TAC REAL_FIELD);;

let NS_T46A4B_POS_ROOT_DERIV = prove
 (`!c (g1:real->real) (g0:real->real) g1' g0' x.
     &0 < c /\ (g1 has_real_derivative g1') (atreal x) /\
     (g0 has_real_derivative g0') (atreal x) /\ &0 < g1 x pow 2 - c * g0 x
     ==> ((\x. (--(g1 x) + sqrt(g1 x pow 2 - c * g0 x)) / c) has_real_derivative
          --(&2 * g1' * ((--(g1 x) + sqrt(g1 x pow 2 - c * g0 x)) / c) + g0') /
          (&2 * sqrt(g1 x pow 2 - c * g0 x))) (atreal x)`,
  REPEAT STRIP_TAC THEN NS_T46A4B_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
  MATCH_MP_TAC NS_T46A4B_ALG_PR THEN EXISTS_TAC `(g0:real->real) x` THEN
  ASM_SIMP_TAC[SQRT_POW_2; SQRT_POS_LT; REAL_LT_IMP_LE]);;

(* Range and derivative bound for the root, from two-sided bounds on -g0.  *)
let NS_T46A4B_POS_ROOT_BOUNDS = prove
 (`!c g1 g0 lo hi g1' g0'.
     &0 < c /\ g0 < &0 /\ &0 <= lo /\
     c * lo pow 2 + &2 * lo * g1 <= --g0 /\ --g0 <= c * hi pow 2 + &2 * hi * g1 /\
     &0 <= c * hi + g1
     ==> &0 < g1 pow 2 - c * g0 /\
         sqrt(g1 pow 2 - c * g0) = c * ((--g1 + sqrt(g1 pow 2 - c * g0)) / c) + g1 /\
         lo <= (--g1 + sqrt(g1 pow 2 - c * g0)) / c /\
         (--g1 + sqrt(g1 pow 2 - c * g0)) / c <= hi /\
         abs(--(&2 * g1' * ((--g1 + sqrt(g1 pow 2 - c * g0)) / c) + g0') /
             (&2 * sqrt(g1 pow 2 - c * g0))) <=
         (&2 * abs g1' * abs((--g1 + sqrt(g1 pow 2 - c * g0)) / c) + abs g0') /
         (&2 * sqrt(g1 pow 2 - c * g0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < --(c * g0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `--(c * g0) = c * --g0`] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < g1 pow 2 - c * g0` ASSUME_TAC THENL
   [MP_TAC(SPEC `g1:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `s = sqrt(g1 pow 2 - c * g0)` THEN
  SUBGOAL_THEN `&0 < s /\ s pow 2 = g1 pow 2 - c * g0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `c * ((--g1 + s) / c) = --g1 + s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_DIV_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c * lo + g1 <= s` ASSUME_TAC THENL
   [ASM_CASES_TAC `c * lo + g1 <= &0` THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "s" THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
    SUBGOAL_THEN `(c * lo + g1) pow 2 = c * (c * lo pow 2 + &2 * lo * g1) + g1 pow 2`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `c * x <= c * --g0 ==> c * x + g1 pow 2 <= g1 pow 2 - c * g0`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s <= c * hi + g1` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC REAL_LE_LSQRT THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c * hi + g1) pow 2 = c * (c * hi pow 2 + &2 * hi * g1) + g1 pow 2`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `c * --g0 <= c * x ==> g1 pow 2 - c * g0 <= c * x + g1 pow 2`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN
  SUBGOAL_THEN `abs(&2 * s) = &2 * s` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
  REWRITE_TAC[REAL_ABS_NEG] THEN
  MATCH_MP_TAC(REAL_ARITH `abs x <= a ==> abs(x + y) <= a + abs y`) THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_DIV; REAL_LE_REFL]);;

(* ========================================================================= *)
(* Fragment f13: the angular discrepancy is tiny.  Integral comparison with *)
(* exponentials, the bounds of the base slope and amplitude before the      *)
(* release, cpatch >= Pstar, and bounds for D0 and Z1 (aD = D0 - f Z1)      *)
(* relative to ap1.                                                          *)
(* ========================================================================= *)

let NS_T46A4B_INT_EXP_LE = prove
 (`!g K c a b. a <= b /\ ~(c = &0) /\ ns_a4b_C g /\
               (!y. a <= y /\ y <= b ==> g y <= K * exp(c * y))
               ==> real_integral (real_interval[a,b]) g <= K * (exp(c * b) - exp(c * a)) / c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `a:real`; `b:real`] NS_T46A4B_EXP_INT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `K:real` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_LE THEN
  MAP_EVERY EXISTS_TAC [`g:real->real`; `\y. K * exp(c * y)`; `real_interval[a,b]`] THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_INTEGRAL; NS_T46A4B_C_INTEGRABLE; IN_REAL_INTERVAL]);;

let NS_T46A4B_INT_EXP_GE = prove
 (`!g K c a b. a <= b /\ ~(c = &0) /\ ns_a4b_C g /\
               (!y. a <= y /\ y <= b ==> K * exp(c * y) <= g y)
               ==> K * (exp(c * b) - exp(c * a)) / c <= real_integral (real_interval[a,b]) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `a:real`; `b:real`] NS_T46A4B_EXP_INT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `K:real` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_LE THEN
  MAP_EVERY EXISTS_TAC [`\y. K * exp(c * y)`; `g:real->real`; `real_interval[a,b]`] THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_INTEGRAL; NS_T46A4B_C_INTEGRABLE; IN_REAL_INTERVAL]);;

(* Three-piece splitting of an integral of a continuous function.          *)
let NS_T46A4B_SPLIT3C = prove
 (`!g a b c d. a <= b /\ b <= c /\ c <= d /\ ns_a4b_C g
               ==> real_integral (real_interval[a,d]) g =
                   real_integral (real_interval[a,b]) g + real_integral (real_interval[b,c]) g +
                   real_integral (real_interval[c,d]) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `real_integral (real_interval[b,c]) g + real_integral (real_interval[c,d]) g =
                real_integral (real_interval[b,d]) (g:real->real)` SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN
  ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE] THEN ASM_REAL_ARITH_TAC);;

(* The base slope before the release lies in [-lam, 3/5].                   *)
let NS_T46A4B_L0_BOUNDS = prove
 (`!Md lam h y. ns_a4b_B Md lam h /\ y <= ns_l49r_yrel Md lam
                ==> --lam <= ns_l49r_l0 Md lam h y /\ ns_l49r_l0 Md lam h y <= &3 / &5`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  REWRITE_TAC[ns_l49r_l0] THEN
  SUBGOAL_THEN `ns_l49_sig(y - ns_l49r_yrel Md lam) = &0 /\
                ns_l49_sig(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)) = &0`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC(MESON[NS_T46A4A_SIG_BASIC] `t <= &0 ==> ns_l49_sig t = &0`) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `y:real` NS_T46A4A_SIG_BASIC) THEN
  MP_TAC(SPEC `y - (ns_l49r_Td Md + &1)` NS_T46A4A_SIG_BASIC) THEN
  SPEC_TAC(`ns_l49_sig y`,`s1:real`) THEN SPEC_TAC(`ns_l49_sig(y - (ns_l49r_Td Md + &1))`,`s2:real`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 <= lam * s2 /\ lam * s2 <= lam` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `lam * s2 <= lam * &1 ==> lam * s2 <= lam`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* Hence bounds for LA and A on [0, yrel].                                  *)
let NS_T46A4B_LA_BOUNDS = prove
 (`!Md Pstar lam h y. ns_a4b_B Md lam h /\ &0 < Pstar /\ &0 <= y /\ y <= ns_l49r_yrel Md lam
                ==> --(&1 / &2 + lam) * y <= ns_l49r_LA Md lam h y /\
                    ns_l49r_LA Md lam h y <= y / &10 /\
                    Pstar * exp(--(&1 / &2 + lam) * y) <= ns_l49r_A Md Pstar lam h y /\
                    ns_l49r_A Md Pstar lam h y <= Pstar * exp(y / &10)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  SUBGOAL_THEN `ns_a4b_C (\s. ns_l49r_l0 Md lam h s - &1 / &2)` ASSUME_TAC THENL
   [NS_T46A4B_C_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `--(&1 / &2 + lam) * y <= ns_l49r_LA Md lam h y /\
                ns_l49r_LA Md lam h y <= y / &10` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `&0`; `y:real`] NS_T46A4B_LA_INT) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_l49r_LA Md lam h (&0) = &0` SUBST1_TAC THENL
     [REWRITE_TAC[ns_l49r_LA; REAL_LE_REFL] THEN MATCH_MP_TAC REAL_INTEGRAL_NULL THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_LID] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\s. ns_l49r_l0 Md lam h s - &1 / &2`; `&0`; `y:real`;
                     `--(&1 / &2 + lam)`] NS_T46A4B_INT_LOWER) THEN
      ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN
      ANTS_TAC THENL [ALL_TAC; NS_T46A4B_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `x:real`] NS_T46A4B_L0_BOUNDS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[] THEN REAL_ARITH_TAC];
      MP_TAC(ISPECL [`\s. ns_l49r_l0 Md lam h s - &1 / &2`; `&0`; `y:real`;
                     `&1 / &10`] NS_T46A4B_INT_UPPER) THEN
      ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN
      ANTS_TAC THENL [ALL_TAC; NS_T46A4B_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `x:real`] NS_T46A4B_L0_BOUNDS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_l49r_A] THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE]);;

let NS_T46A4B_CPATCH_GE = prove
 (`!Md Pstar lam h. ns_a4b_B Md lam h /\ &0 < Pstar
                    ==> Pstar <= ns_l49r_cpatch Md Pstar lam h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_Td Md + &2`]
               NS_T46A4B_LA_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[ns_l49r_cpatch] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(Pstar * exp(--(&1 / &2 + lam) * (ns_l49r_Td Md + &2))) *
              exp((&1 / &2 + lam) * (ns_l49r_Td Md + &2))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
    REWRITE_TAC[REAL_ARITH `--a * b + a * b = &0`; REAL_EXP_0; REAL_MUL_RID; REAL_LE_REFL];
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]]);;

(* Gr = (sqrt 2 / 2) cpatch e^((1 - lam) yrel).                               *)
let NS_T46A4B_GR_FORM = prove
 (`!Md Pstar lam h.
     ns_a4b_Gr Md Pstar lam h =
     sqrt(&2) / &2 * ns_l49r_cpatch Md Pstar lam h * exp((&1 - lam) * ns_l49r_yrel Md lam)`,
  REWRITE_TAC[ns_a4b_Gr; ns_a4b_er] THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `exp((&1 - lam) * ns_l49r_yrel Md lam) =
                exp(&3 * ns_l49r_yrel Md lam / &2) * exp(--(&1 / &2 + lam) * ns_l49r_yrel Md lam)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* On the intermediate hold the weight sqrt2 e^(3y/2) A Tm is a pure exponential. *)
let NS_T46A4B_HOLD_WEIGHT = prove
 (`!Md Pstar lam h y.
     ns_a4b_B Md lam h /\ ns_l49r_Td Md + &2 <= y /\ y <= ns_l49r_yrel Md lam
     ==> sqrt(&2) * exp(&3 * y / &2) * ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y =
         sqrt(&2) * ns_l49r_cpatch Md Pstar lam h * exp((&1 - lam) * y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_A_HOLD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`; `&0`] NS_T46A4B_SH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_Tm Md lam h y = &1` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_T7_GE4) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_RID] THEN
  SUBGOAL_THEN `exp((&1 - lam) * y) = exp(&3 * y / &2) * exp(--(&1 / &2 + lam) * y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* 0 <= D0 <= (sqrt2/2) cpatch e^((1-lam)(yend+200)) / (1 - lam).              *)
let NS_T46A4B_D0_BOUNDS = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> &0 <= ns_a4b_D0 Md Pstar lam h /\
         ns_a4b_D0 Md Pstar lam h <=
         (sqrt(&2) / &2 * ns_l49r_cpatch Md Pstar lam h) *
         exp((&1 - lam) * (ns_l49r_yend Md lam + &200)) / (&1 - lam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= sqrt(&2) / &2 * ns_l49r_cpatch Md Pstar lam h` ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_CPATCH_GE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `&2` SQRT_POS_LE) THEN REWRITE_TAC[REAL_POS] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `K = sqrt(&2) / &2 * ns_l49r_cpatch Md Pstar lam h` THEN
  ABBREV_TAC `Y = ns_l49r_yrel Md lam` THEN
  ABBREV_TAC `ye = ns_l49r_yend Md lam` THEN
  ABBREV_TAC `g = \y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_A Md Pstar lam h y *
                      ns_l49r_Tm Md lam h y * (&1 - ns_l49r_th Md lam y) / &2` THEN
  SUBGOAL_THEN `ns_a4b_C g` ASSUME_TAC THENL [EXPAND_TAC "g" THEN NS_T46A4B_C_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_a4b_D0 Md Pstar lam h = K * exp((&1 - lam) * Y) / (&1 - lam) -
                real_integral (real_interval[&0,Y]) g` SUBST1_TAC THENL
   [REWRITE_TAC[ns_a4b_D0; ns_a4b_Z0; NS_T46A4B_GR_FORM] THEN
    MAP_EVERY EXPAND_TAC ["K"; "Y"; "g"] THEN REWRITE_TAC[] THEN
    NS_T46A4B_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= log(inv lam) /\ ye + &200 + &30 * log(inv lam) = Y`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. ye <= y /\ y <= Y ==> g y = K * exp((&1 - lam) * y) * (&1 - ns_l49r_th Md lam y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_HOLD_WEIGHT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REAL_ARITH
      `a * b * c * d * t / &2 = (a * b * c * d) * t / &2`; th]) THEN
    EXPAND_TAC "K" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ye /\ &0 < &1 - lam /\ ~(&1 - lam = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,Y]) g =
                real_integral (real_interval[&0,ye]) g + real_integral (real_interval[ye,ye + &200]) g +
                real_integral (real_interval[ye + &200,Y]) g` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_SPLIT3C THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,ye]) g = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_ZERO THEN REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_l49r_th Md lam x = &1` SUBST1_TAC THENL
     [ASM_MESON_TAC[NS_T46A4A_TH_VALUES]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[ye + &200,Y]) g =
                K * (exp((&1 - lam) * Y) - exp((&1 - lam) * (ye + &200))) / (&1 - lam)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `!y. ye + &200 <= y /\ y <= Y ==> g y = K * exp((&1 - lam) * y)` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ns_l49r_th Md lam y = &0` ASSUME_TAC THENL
       [ASM_MESON_TAC[NS_T46A4A_TH_VALUES]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:real`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_INT_EXP_LE; MATCH_MP_TAC NS_T46A4B_INT_EXP_GE] THEN
    ASM_SIMP_TAC[REAL_LE_REFL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= real_integral (real_interval[ye,ye + &200]) g /\
                real_integral (real_interval[ye,ye + &200]) g <=
                K * (exp((&1 - lam) * (ye + &200)) - exp((&1 - lam) * ye)) / (&1 - lam)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!y. ye <= y /\ y <= ye + &200
                      ==> &0 <= g y /\ g y <= K * exp((&1 - lam) * y)` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:real`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= K * exp((&1 - lam) * y)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]; ALL_TAC] THEN
      ONCE_REWRITE_TAC[REAL_MUL_ASSOC] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `x * t <= x * &1 ==> x * t <= x`) THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_INT_POS THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_T46A4B_INT_EXP_LE THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K * exp((&1 - lam) * ye) / (&1 - lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_T46A4B_A_POS = prove
 (`!Md Pstar lam h y. &0 < Pstar ==> &0 < ns_l49r_A Md Pstar lam h y`,
  SIMP_TAC[ns_l49r_A; REAL_LT_MUL; REAL_EXP_POS_LT]);;

(* 0 <= Z1 <= sqrt2 cpatch ((5/8 + T2 e^(8 T2/5)) + e^((1-lam)(yend+200))/(1-lam)). *)
let NS_T46A4B_Z1_BOUNDS = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> &0 <= ns_a4b_Z1 Md Pstar lam h /\
         ns_a4b_Z1 Md Pstar lam h <=
         (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h) *
         ((&5 / &8 + (ns_l49r_Td Md + &2) * exp(&8 / &5 * (ns_l49r_Td Md + &2))) +
          exp((&1 - lam) * (ns_l49r_yend Md lam + &200)) / (&1 - lam))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_CPATCH_GE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_T7_GE4) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y <= ns_l49r_yrel Md lam ==> ns_l49r_Tm Md lam h y = &1` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`; `&0`] NS_T46A4B_SH_TM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `g = \y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_A Md Pstar lam h y *
                      ns_l49r_Tm Md lam h y * ns_l49r_th Md lam y` THEN
  SUBGOAL_THEN `ns_a4b_C g` ASSUME_TAC THENL [EXPAND_TAC "g" THEN NS_T46A4B_C_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_a4b_Z1 Md Pstar lam h =
                &5 / &8 * sqrt(&2) * Pstar + real_integral (real_interval[&0,ns_l49r_yrel Md lam]) g`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_a4b_Z1] THEN EXPAND_TAC "g" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. &0 <= y /\ y <= ns_l49r_yrel Md lam ==> &0 <= g y` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_A_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_LID] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  ABBREV_TAC `Y = ns_l49r_yrel Md lam` THEN
  ABBREV_TAC `ye = ns_l49r_yend Md lam` THEN
  ABBREV_TAC `T2 = ns_l49r_Td Md + &2` THEN
  ABBREV_TAC `cp = ns_l49r_cpatch Md Pstar lam h` THEN
  SUBGOAL_THEN `&0 < T2 /\ T2 <= ye /\ ye + &200 <= Y /\ &0 < &1 - lam /\ ~(&1 - lam = &0)`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= real_integral (real_interval[&0,Y]) g` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_POS THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,Y]) g =
                real_integral (real_interval[&0,T2]) g + real_integral (real_interval[T2,ye + &200]) g +
                real_integral (real_interval[ye + &200,Y]) g` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_SPLIT3C THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[ye + &200,Y]) g = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_ZERO THEN REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_l49r_th Md lam x = &0` SUBST1_TAC THENL
     [ASM_MESON_TAC[NS_T46A4A_TH_VALUES]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,T2]) g <=
                (sqrt(&2) * Pstar * exp(&8 / &5 * T2)) * (T2 - &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_UPPER THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_LA_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_A_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_l49r_Tm Md lam h y = &1` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sqrt(&2) * exp(&3 * y / &2) * ns_l49r_A Md Pstar lam h y` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `a * t <= a * &1 ==> a * t <= a`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sqrt(&2) * exp(&3 * y / &2) * Pstar * exp(y / &10)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `exp(&3 * y / &2) * Pstar * exp(y / &10) = Pstar * exp(&8 / &5 * y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ARITH `a * p * b = p * a * b`; GSYM REAL_EXP_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[T2,ye + &200]) g <=
                (sqrt(&2) * cp) * (exp((&1 - lam) * (ye + &200)) - exp((&1 - lam) * T2)) / (&1 - lam)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_EXP_LE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_HOLD_WEIGHT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REAL_ARITH
      `a * b * c * d * t = (a * b * c * d) * t`; th]) THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_ARITH `(a * c * e) * t = (a * c) * e * t`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a * t <= a * &1 ==> a * t <= a`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= exp((&1 - lam) * T2) / (&1 - lam) /\
                &0 <= &5 / &8 + T2 * exp(&8 / &5 * T2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sqrt(&2) * Pstar) * (&5 / &8 + T2 * exp(&8 / &5 * T2)) <=
                (sqrt(&2) * cp) * (&5 / &8 + T2 * exp(&8 / &5 * T2)) /\
                &0 <= (sqrt(&2) * cp) * exp((&1 - lam) * T2) / (&1 - lam)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  UNDISCH_TAC `real_integral (real_interval[T2,ye + &200]) g <=
               (sqrt(&2) * cp) * (exp((&1 - lam) * (ye + &200)) - exp((&1 - lam) * T2)) / (&1 - lam)` THEN
  UNDISCH_TAC `real_integral (real_interval[&0,T2]) g <=
               (sqrt(&2) * Pstar * exp(&8 / &5 * T2)) * (T2 - &0)` THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f14: "eventually for small lam" (ns_a4b_evl) and the elementary *)
(* asymptotics used to pick lam: K lam^n <= lam^m (m < n),                 *)
(* K e^(-c/lam) <= lam^m, K lam (1 + log(1/lam)) <= e and <= lam^(3/4).      *)
(* ========================================================================= *)

let ns_a4b_evl = new_definition
 `ns_a4b_evl (P:real->bool) <=> ?l. &0 < l /\ !lam. &0 < lam /\ lam < l ==> P lam`;;

let NS_T46A4B_EVL_AND = prove
 (`!P Q. ns_a4b_evl P /\ ns_a4b_evl Q ==> ns_a4b_evl (\lam. P lam /\ Q lam)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_a4b_evl] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `l1:real` STRIP_ASSUME_TAC)
                             (X_CHOOSE_THEN `l2:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `min l1 l2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4B_EVL_MONO = prove
 (`!P Q. ns_a4b_evl P /\ (!lam. &0 < lam /\ P lam ==> Q lam) ==> ns_a4b_evl Q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_a4b_evl] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `l:real`) ASSUME_TAC) THEN
  EXISTS_TAC `l:real` THEN ASM_MESON_TAC[]);;

let NS_T46A4B_EVL_LT = prove
 (`!a. &0 < a ==> ns_a4b_evl (\lam. lam < a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4b_evl] THEN EXISTS_TAC `a:real` THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* K lam^n <= lam^m for m < n.                                               *)
let NS_T46A4B_EVL_POW = prove
 (`!K m n. m < n ==> ns_a4b_evl (\lam. K * lam pow n <= lam pow m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4b_evl] THEN
  EXISTS_TAC `min (&1 / &2) (inv(abs K + &1))` THEN
  SUBGOAL_THEN `&0 < inv(abs K + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `lam:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `lam pow n <= lam * lam pow m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(abs K + &1) * lam <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(abs K + &1) * inv(abs K + &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[REAL_MUL_RINV; REAL_ARITH `~(abs K + &1 = &0)`; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lam pow m /\ &0 <= lam pow n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs K * lam pow n` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs K * lam * lam pow m` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `((abs K + &1) * lam) * p <= &1 * p /\ &0 <= lam * p
                           ==> abs K * lam * p <= p`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* exp(c/lam) >= (c/(N lam))^N.                                              *)
let NS_T46A4B_EXP_POW_LOWER = prove
 (`!x N. &0 <= x /\ ~(N = 0) ==> (x / &N) pow N <= exp x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `exp x = exp(x / &N) pow N` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  MP_TAC(SPEC `x / &N` REAL_EXP_LE_X) THEN REAL_ARITH_TAC);;

(* K e^(-c/lam) <= lam^m.                                                    *)
let NS_T46A4B_EVL_EXP = prove
 (`!K c m. &0 < c ==> ns_a4b_evl (\lam. K * exp(--(c / lam)) <= lam pow m)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_T46A4B_EVL_MONO THEN
  EXISTS_TAC `\lam. (abs K * (&(m + 1) / c) pow (m + 1)) * lam pow (m + 1) <= lam pow m` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_EVL_POW THEN ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `lam:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(abs K * (&(m + 1) / c) pow (m + 1)) * lam pow (m + 1)` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs K * exp(--(c / lam))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN
  MP_TAC(SPECL [`c / lam`; `m + 1`] NS_T46A4B_EXP_POW_LOWER) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (c / lam / &(m + 1)) pow (m + 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN
    REPEAT(MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(&(m + 1) / c * lam) pow (m + 1) = inv((c / lam / &(m + 1)) pow (m + 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_INV] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(c = &0) /\ ~(lam = &0) /\ ~(&(m + 1) = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_RULE `~(m + 1 = 0)`] THEN ASM_REAL_ARITH_TAC;
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]);;

let NS_T46A4B_ALG_LOG = prove
 (`!K s L e. &0 < s /\ s < &1 /\ &0 <= L /\ L <= &2 * inv s /\ &3 * abs K * s <= e
             ==> K * s pow 2 * (&1 + L) <= e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s pow 2 * L <= &2 * s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `s pow 2 * &2 * inv s` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
      REWRITE_TAC[REAL_POW_2] THEN
      SUBGOAL_THEN `(s * s) * &2 * inv s = &2 * s * (s * inv s)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_RID; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `s pow 2 <= s` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC(REAL_ARITH `s * s <= s * &1 ==> s * s <= s`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= s pow 2 * (&1 + L)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs K * s pow 2 * (&1 + L)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs K * &3 * s` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* K lam (1 + log(1/lam)) <= e eventually.                                   *)
let NS_T46A4B_EVL_LOG = prove
 (`!K e. &0 < e ==> ns_a4b_evl (\lam. K * lam * (&1 + log(inv lam)) <= e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4b_evl] THEN
  ABBREV_TAC `d = e / (&3 * abs K + &1)` THEN
  SUBGOAL_THEN `&0 < d /\ &3 * abs K * d <= e` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&3 * k * e / c = (&3 * k * e) / c`] THEN
    SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &3 * abs K + &1`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `min (&1 / &2) (d pow 2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> &0 < min (&1 / &2) x`) THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `lam:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  ABBREV_TAC `s = sqrt lam` THEN
  SUBGOAL_THEN `&0 < s /\ s pow 2 = lam` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `s < &1 /\ s <= d` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_POW_LT2_REV THEN
      EXISTS_TAC `2` THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXPAND_TAC "lam" THEN MATCH_MP_TAC NS_T46A4B_ALG_LOG THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `log(inv(s pow 2)) = &2 * log(inv s)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_INV] THEN MATCH_MP_TAC LOG_POW THEN
    ASM_SIMP_TAC[REAL_LT_INV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LOG_POS THEN MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC LOG_LT_X THEN ASM_SIMP_TAC[REAL_LT_INV];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * abs K * d` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

let NS_T46A4B_ALG_RPOW = prove
 (`!K t L. &0 < t /\ t < &1 /\ &0 <= L /\ L <= inv t /\ &9 * abs K * t <= &1
           ==> K * t pow 8 * (&1 + &8 * L) <= t pow 6`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= t pow 6 /\ &0 <= t pow 7` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `t pow 8 * L <= t pow 7` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `t pow 8 * inv t` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
      SUBGOAL_THEN `t pow 8 * inv t = t pow 7 * (t * inv t)` SUBST1_TAC THENL
       [REWRITE_TAC[ARITH_RULE `8 = SUC 7`; real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_RID; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `t pow 8 <= t pow 7 /\ t pow 7 = t * t pow 6` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `8 = SUC 7`; real_pow] THEN
      MATCH_MP_TAC(REAL_ARITH `t * x <= &1 * x ==> t * x <= x`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ARITH_RULE `7 = SUC 6`; real_pow]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= t pow 8 * (&1 + &8 * L)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs K * t pow 8 * (&1 + &8 * L)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs K * &9 * t pow 7` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `(&9 * k * t) * x <= &1 * x ==> k * &9 * t * x <= x`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]);;

(* K lam (1 + log(1/lam)) <= lam^(3/4) eventually.                            *)
let NS_T46A4B_EVL_RPOW = prove
 (`!K. ns_a4b_evl (\lam. K * lam * (&1 + log(inv lam)) <= lam rpow (&3 / &4))`,
  GEN_TAC THEN REWRITE_TAC[ns_a4b_evl] THEN
  ABBREV_TAC `d = inv(&9 * abs K + &1)` THEN
  SUBGOAL_THEN `&0 < d /\ &9 * abs K * d <= &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&9 * k * x = (&9 * k) * x`; GSYM real_div] THEN
    SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &9 * abs K + &1`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `min (&1 / &2) (d pow 8)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> &0 < min (&1 / &2) x`) THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `lam:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  ABBREV_TAC `t = lam rpow (&1 / &8)` THEN
  SUBGOAL_THEN `&0 < t /\ t pow 8 = lam /\ t pow 6 = lam rpow (&3 / &4)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[RPOW_POS_LT; GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `t < &1 /\ t <= d` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `8` THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_POW_LT2_REV THEN
      EXISTS_TAC `8` THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> rand(concl th) = `lam rpow (&3 / &4)`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> rand(concl th) = `lam:real`)) THEN
  SUBGOAL_THEN `log(inv(t pow 8)) = &8 * log(inv t)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_INV] THEN MATCH_MP_TAC LOG_POW THEN
    ASM_SIMP_TAC[REAL_LT_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4B_ALG_RPOW THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC LOG_LT_X THEN ASM_SIMP_TAC[REAL_LT_INV];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&9 * abs K * d` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

(* Versions with a positive constant on the right.                          *)
let NS_T46A4B_EVL_POW2 = prove
 (`!K K' m n. &0 < K' /\ m < n ==> ns_a4b_evl (\lam. K * lam pow n <= K' * lam pow m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4B_EVL_MONO THEN
  EXISTS_TAC `\lam. (K / K') * lam pow n <= lam pow m` THEN
  ASM_SIMP_TAC[NS_T46A4B_EVL_POW] THEN X_GEN_TAC `lam:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K' * (K / K') * lam pow n` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ; REAL_LE_REFL];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let NS_T46A4B_EVL_EXP2 = prove
 (`!K K' c m. &0 < K' /\ &0 < c
              ==> ns_a4b_evl (\lam. K * exp(--(c / lam)) <= K' * lam pow m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4B_EVL_MONO THEN
  EXISTS_TAC `\lam. (K / K') * exp(--(c / lam)) <= lam pow m` THEN
  ASM_SIMP_TAC[NS_T46A4B_EVL_EXP] THEN X_GEN_TAC `lam:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K' * (K / K') * exp(--(c / lam))` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ; REAL_LE_REFL];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* ========================================================================= *)
(* Fragment f15: the angular coefficients a1, a2 are O(lam^21) with their  *)
(* eta-derivatives.  delta = aD / ap1 = D0 / ap1 - f Z1 / ap1 is tiny; the  *)
(* small root of the angular quadratic and a1 = delta - rho a2 follow.     *)
(* ========================================================================= *)

(* exp(-30 (1 - lam) log(1/lam)) <= lam^29.                                  *)
let NS_T46A4B_EXP_LOGLAM = prove
 (`!lam. &0 < lam /\ lam < &1 / &1000
         ==> exp(--(&30 * (&1 - lam) * log(inv lam))) <= lam pow 29`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= log(inv lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(--(&29 * log(inv lam)))` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `&29 * l <= &30 * (&1 - lam) * l ==> --(&30 * (&1 - lam) * l) <= --(&29 * l)`) THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[LOG_INV; REAL_NEG_NEG; REAL_ARITH `--(a * --b) = a * b`; REAL_EXP_N; EXP_LOG;
                 REAL_LE_REFL]]);;

let NS_T46A4B_DELTA = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar /\
     (&4 * exp(&3)) * lam pow 29 <= (&3 / &160 * exp(--(&33))) * lam pow 21 /\
     (&2 * exp(&3) * (&5 / &8 + (ns_l49r_Td Md + &2) * exp(&8 / &5 * (ns_l49r_Td Md + &2)))) *
       exp(--(&12 / lam)) <= (&3 / &160 * exp(--(&33))) * lam pow 21
     ==> &0 < ns_l49r_ap1 Md Pstar lam h /\
         abs(ns_a4b_D0 Md Pstar lam h) <= lam pow 21 / &2 * ns_l49r_ap1 Md Pstar lam h /\
         abs(ns_a4b_Z1 Md Pstar lam h) <= lam pow 21 / &2 * ns_l49r_ap1 Md Pstar lam h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_D0_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_Z1_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_CPATCH_GE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `&1 - lam` NS_T46A4B_BM_BOUNDS) THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC `lam:real` NS_T46A4B_EXP_LOGLAM) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ABBREV_TAC `m1 = ns_a4b_bmh (\u. u) (&1 - lam)` THEN
  ABBREV_TAC `cp = ns_l49r_cpatch Md Pstar lam h` THEN
  ABBREV_TAC `Y = ns_l49r_yrel Md lam` THEN
  ABBREV_TAC `ye = ns_l49r_yend Md lam` THEN
  ABBREV_TAC `L = log(inv lam)` THEN
  ABBREV_TAC `KM = &5 / &8 + (ns_l49r_Td Md + &2) * exp(&8 / &5 * (ns_l49r_Td Md + &2))` THEN
  ABBREV_TAC `c = &1 - lam` THEN
  SUBGOAL_THEN `&1 / &2 <= c /\ c <= &1 /\ ~(c = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&3 / &20 * exp(--(&33)) <= m1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&3 / &20 * exp(--(&32)) * exp(--abs c)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `G = sqrt(&2) / &2 * cp * exp(c * Y) * exp(c * --(&3))` THEN
  SUBGOAL_THEN `&0 < G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    SUBGOAL_THEN `&0 < sqrt(&2)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_ap1 Md Pstar lam h = G * m1` SUBST1_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_APQR) THEN
    ASM_REWRITE_TAC[NS_T46A4B_GR_FORM] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    EXPAND_TAC "G" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < m1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&3 / &20 * exp(--(&33))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `R = exp(&3 * c - &30 * c * L)` THEN
  SUBGOAL_THEN `exp(c * (ye + &200)) = exp(c * Y) * exp(c * --(&3)) * R` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `ye + &200 + &30 * L = Y` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `R <= exp(&3) * lam pow 29 /\ &0 <= R` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[REAL_EXP_POS_LE; real_sub; REAL_EXP_ADD] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `R / c <= &2 * R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 / &2 <= c ==> &0 < c`] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= R * (&2 * c - &1) ==> R <= (&2 * R) * c`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&3 / &40 * exp(--(&33))) * lam pow 21 <= lam pow 21 / &2 * m1` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `(&3 / &40 * e) * l = l / &2 * (&3 / &20 * e)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&3 / &160 * exp(--(&33))) * lam pow 21` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `abs(ns_a4b_D0 Md Pstar lam h) <= G * (R / c)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(sqrt(&2) / &2 * cp) * exp(c * (ye + &200)) / c` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "G" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `G * (R / c)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `l / &2 * G * m = G * (l / &2 * m)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(c * Y)) * exp(c * Y) = &1 /\ exp(&3 * c) * exp(c * --(&3)) = &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_ARITH `--x + x = &0 /\ &3 * c + c * --(&3) = &0`;
                REAL_EXP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(c * Y)) <= exp(--(&12 / lam)) /\ exp(&3 * c) <= exp(&3)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> --b <= --a`) THEN
    SUBGOAL_THEN `&13 / lam <= Y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c * &13 / lam` THEN CONJ_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_a4b_Z1 Md Pstar lam h) <=
                G * (&2 * KM * exp(--(c * Y)) * exp(&3 * c) + &2 * (R / c))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(sqrt(&2) * cp) * (KM + exp(c * (ye + &200)) / c)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "G" THEN
    MAP_EVERY (fun t -> UNDISCH_TAC t)
      [`exp(--(c * Y)) * exp(c * Y) = &1`; `exp(&3 * c) * exp(c * --(&3)) = &1`;
       `~(c = &0)`] THEN
    SPEC_TAC(`exp(--(c * Y))`,`u1:real`) THEN SPEC_TAC(`exp(c * Y)`,`u2:real`) THEN
    SPEC_TAC(`exp(&3 * c)`,`u3:real`) THEN SPEC_TAC(`exp(c * --(&3))`,`u4:real`) THEN
    REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `G * (&2 * KM * exp(--(c * Y)) * exp(&3 * c) + &2 * (R / c))` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ARITH `l / &2 * G * m = G * (l / &2 * m)`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `&0 <= KM` ASSUME_TAC THENL
   [EXPAND_TAC "KM" THEN MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * KM * exp(--(c * Y)) * exp(&3 * c) <=
                (&2 * exp(&3) * KM) * exp(--(&12 / lam))` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `&2 * K * a * b = (&2 * K) * (b * a)`;
                REAL_ARITH `(&2 * e * K) * x = (&2 * K) * (e * x)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  UNDISCH_TAC `(&2 * exp(&3) * KM) * exp(--(&12 / lam)) <= (&3 / &160 * exp(--(&33))) * lam pow 21` THEN
  UNDISCH_TAC `(&4 * exp(&3)) * lam pow 29 <= (&3 / &160 * exp(--(&33))) * lam pow 21` THEN
  UNDISCH_TAC `R <= exp(&3) * lam pow 29` THEN
  UNDISCH_TAC `R / c <= &2 * R` THEN
  UNDISCH_TAC `(&3 / &40 * exp(--(&33))) * lam pow 21 <= lam pow 21 / &2 * m1` THEN
  UNDISCH_TAC `&2 * KM * exp(--(c * Y)) * exp(&3 * c) <= (&2 * exp(&3) * KM) * exp(--(&12 / lam))` THEN
  UNDISCH_TAC `&0 <= (&3 / &160 * exp(--(&33))) * lam pow 21` THEN
  REAL_ARITH_TAC);;

(* The angular quadratic in normalized form: coefficients from aq1, ar1,    *)
(* rho = ap2/ap1, om = aq2/aq1 and delta = aD/ap1, with the derivatives in  *)
(* eta through delta'.                                                       *)
let NS_T46A4B_QUAD_GEN = prove
 (`!aq1 ar1 rho om d d' al be ga be' ga'.
     &0 < aq1 /\ &0 < ar1 /\ ar1 <= aq1 /\ &2 <= rho /\ rho <= &16 /\
     &0 <= om /\ om <= &1 / &3 /\ abs d <= &1 / &1000 /\
     al = ar1 * rho pow 2 + ar1 * om /\
     be = &2 * aq1 * om - &2 * aq1 * rho - &2 * ar1 * d * rho /\
     ga = &2 * aq1 * d + ar1 * d pow 2 /\
     be' = --(&2 * ar1 * rho * d') /\ ga' = &2 * aq1 * d' + &2 * ar1 * d * d'
     ==> &0 < be pow 2 - &4 * al * ga /\
         be - sqrt(be pow 2 - &4 * al * ga) < &0 /\
         abs(--(&2 * ga) / (be - sqrt(be pow 2 - &4 * al * ga))) <= &2 * abs d /\
         abs((be' * (--(&2 * ga) / (be - sqrt(be pow 2 - &4 * al * ga))) + ga') /
             sqrt(be pow 2 - &4 * al * ga)) <= &3 * abs d'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th -> let c = concl th in
                   if is_eq c && is_var(lhand c) then SYM th else th) THEN
  SUBGOAL_THEN `&0 <= abs d * rho /\ abs d * rho <= &16 / &1000` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &1000) * rho` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * ar1 * d * rho) <= &2 * aq1 * (&16 / &1000)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `abs ar1 = ar1 /\ abs rho = rho` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&2 * a * x * r = &2 * (a * (x * r))`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `be < &0 /\ &3 * aq1 <= abs be` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(&2 * aq1) * om <= (&2 * aq1) * (&1 / &3) /\ (&2 * aq1) * &2 <= (&2 * aq1) * rho`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= al /\ al <= &257 * aq1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `rho pow 2 <= &256` ASSUME_TAC THENL
     [SUBGOAL_THEN `&256 = &16 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `ar1 * &256 + ar1 * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs ga <= &3 * aq1 * abs d` ASSUME_TAC THENL
   [EXPAND_TAC "ga" THEN
    SUBGOAL_THEN `abs(ar1 * d pow 2) <= aq1 * abs d` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
      SUBGOAL_THEN `abs ar1 = ar1` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE; REAL_ABS_POS] THEN
      REWRITE_TAC[REAL_POW_2] THEN
      MATCH_MP_TAC(REAL_ARITH `x * y <= x * &1 ==> x * y <= x`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&3 * a * x = &2 * a * x + a * x`] THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= u /\ abs y <= v ==> abs(x + y) <= u + v`) THEN
    ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `abs aq1 = aq1` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&8 * al * abs ga <= be pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&3 * aq1) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&8 * (&257 * aq1) * (&3 * aq1 * abs d)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        REWRITE_TAC[REAL_POW_2] THEN
        REWRITE_TAC[REAL_ARITH `&8 * (&257 * a) * (&3 * a * x) = (a * a) * (&6168 * x)`;
                    REAL_ARITH `(&3 * a) * (&3 * a) = (a * a) * &9`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_SQUARE] THEN ASM_REAL_ARITH_TAC];
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`al:real`; `be:real`; `ga:real`; `be':real`; `ga':real`]
               NS_T46A4B_SMALL_ROOT_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = --(&2 * ga) / (be - sqrt(be pow 2 - &4 * al * ga))` THEN
  SUBGOAL_THEN `abs a <= &2 * abs d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * abs ga / abs be` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < abs be` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&2 * x / y = (&2 * x) / y`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * (&3 * aq1 * abs d)` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `(&2 * x) * (&3 * a) <= (&2 * x) * b ==> &2 * &3 * a * x <= (&2 * x) * b`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 * (abs be' * abs a + abs ga') / abs be` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < abs be` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&2 * x / y = (&2 * x) / y`] THEN
  SUBGOAL_THEN `abs be' <= &32 * aq1 * abs d' /\ abs ga' <= &3 * aq1 * abs d'`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "be'" THEN EXPAND_TAC "ga'" THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL; REAL_ABS_NUM] THEN
      SUBGOAL_THEN `abs ar1 = ar1 /\ abs rho = rho` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `&2 * a * r * x = (a * r) * (&2 * x)`;
                  REAL_ARITH `&32 * a * x = (a * &16) * (&2 * x)`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `!u v. abs x <= u /\ abs y <= v /\ u + v <= w ==> abs(x + y) <= w`) THEN
      EXISTS_TAC `&2 * aq1 * abs d'` THEN EXISTS_TAC `&2 * aq1 * (&1 / &1000) * abs d'` THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
      SUBGOAL_THEN `abs aq1 = aq1 /\ abs ar1 = ar1` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ABS_POS; REAL_LE_MUL] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        MATCH_MP_TAC(REAL_ARITH `&0 <= a * x ==> &2 * a * x + &2 * a * (&1 / &1000) * x <= &3 * a * x`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ABS_POS]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs be' * abs a <= (&32 * aq1 * abs d') * (&2 / &1000)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= aq1 * abs d'` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(&3 * abs d') * (&3 * aq1) <= (&3 * abs d') * abs be` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  UNDISCH_TAC `abs ga' <= &3 * aq1 * abs d'` THEN REAL_ARITH_TAC);;

let NS_T46A4B_BMH_SQ_LE = prove
 (`!s. ns_a4b_bmh (\u. u pow 2) s <= ns_a4b_bmh (\u. u) s`,
  GEN_TAC THEN REWRITE_TAC[ns_a4b_bmh] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_C_INTEGRABLE THEN NS_T46A4B_C_TAC;
    MATCH_MP_TAC NS_T46A4B_C_INTEGRABLE THEN NS_T46A4B_C_TAC;
    X_GEN_TAC `v:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MP_TAC NS_T46A4A_BUMP THEN DISCH_THEN(MP_TAC o SPEC `v:real` o CONJUNCT2) THEN
    STRIP_TAC THEN REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC(REAL_ARITH `b * b <= b * &1 ==> b * b <= b`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

(* The eta-shape f = 1/(1 + eta^2): range and derivative.                   *)
let NS_T46A4B_F_DERIV = prove
 (`!eta. (ns_l49r_f has_real_derivative (--(&2 * eta) / (&1 + eta pow 2) pow 2)) (atreal eta)`,
  GEN_TAC THEN
  SUBGOAL_THEN `ns_l49r_f = \eta. inv(&1 + eta pow 2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_l49r_f]; ALL_TAC] THEN
  REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_T46A4B_F_BOUNDS = prove
 (`!eta. &0 < ns_l49r_f eta /\ ns_l49r_f eta <= &1 /\
         abs(--(&2 * eta) / (&1 + eta pow 2) pow 2) <= &1`,
  GEN_TAC THEN REWRITE_TAC[ns_l49r_f] THEN
  MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NEG; REAL_ABS_POW; REAL_ABS_MUL; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `abs(&1 + eta pow 2) = &1 + eta pow 2` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (&1 + eta pow 2) pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 + eta pow 2` THEN CONJ_TAC THENL
     [MP_TAC(SPEC `abs eta - &1` REAL_LE_POW_2) THEN
      REWRITE_TAC[REAL_POW_2; GSYM REAL_ABS_MUL] THEN
      SUBGOAL_THEN `abs eta * abs eta = eta * eta` (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[GSYM REAL_ABS_MUL; REAL_ABS_REFL; REAL_LE_SQUARE]; ALL_TAC] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_2] THEN
      MATCH_MP_TAC(REAL_ARITH `a * &1 <= a * a ==> a <= a * a`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[GSYM REAL_POW_2] THEN ASM_REAL_ARITH_TAC]]);;

(* aD = D0 - f Z1 as a function, and its derivative.                         *)
let NS_T46A4B_AD_DERIV = prove
 (`!Md Pstar lam h eta.
     ns_a4b_B Md lam h
     ==> (ns_l49r_aD Md Pstar lam h has_real_derivative
          --((--(&2 * eta) / (&1 + eta pow 2) pow 2) * ns_a4b_Z1 Md Pstar lam h)) (atreal eta)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_aD Md Pstar lam h =
                (\eta. ns_a4b_D0 Md Pstar lam h - ns_l49r_f eta * ns_a4b_Z1 Md Pstar lam h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `e:real` THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`] NS_T46A4B_IOLD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `eta:real` NS_T46A4B_F_DERIV) THEN DISCH_TAC THEN
  NS_T46A4B_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_T46A4B_EXP1_LE4 = prove
 (`exp(&1) <= &4`,
  MP_TAC(SPEC `&1 / &2` REAL_EXP_BOUND_LEMMA) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_TAC THEN SUBGOAL_THEN `exp(&1) = exp(&1 / &2) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 = &2 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]);;

(* The window integrals of the two angular bumps differ by fixed factors.   *)
let NS_T46A4B_RATIOS = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> ns_l49r_ap2 Md Pstar lam h = ns_l49r_ap1 Md Pstar lam h * exp(&2 * (&1 - lam)) /\
         ns_l49r_aq2 Md Pstar lam h = ns_l49r_aq1 Md Pstar lam h * exp(--(&2 * (&1 + &2 * lam))) /\
         ns_l49r_ar2 Md Pstar lam h = ns_l49r_ar1 Md Pstar lam h * exp(--(&2 * (&1 + &2 * lam))) /\
         &0 < ns_l49r_aq1 Md Pstar lam h /\ &0 < ns_l49r_ar1 Md Pstar lam h /\
         ns_l49r_ar1 Md Pstar lam h <= ns_l49r_aq1 Md Pstar lam h /\
         &2 <= exp(&2 * (&1 - lam)) /\ exp(&2 * (&1 - lam)) <= &16 /\
         &0 <= exp(--(&2 * (&1 + &2 * lam))) /\ exp(--(&2 * (&1 + &2 * lam))) <= &1 / &3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_APQR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_CPATCH_GE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_a4b_er Md Pstar lam h pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[ns_a4b_er] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `--(&1 + &2 * lam)` NS_T46A4B_BM_BOUNDS) THEN STRIP_TAC THEN
  MP_TAC(SPEC `--(&1 + &2 * lam)` NS_T46A4B_BMH_SQ_LE) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_a4b_bmh (\u. u pow 2) (--(&1 + &2 * lam))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `&3 / &20 * exp(--(&64)) * exp(--abs(--(&1 + &2 * lam)))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `exp((&1 - lam) * --(&1)) = exp((&1 - lam) * --(&3)) * exp(&2 * (&1 - lam))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `exp(--(&1 + &2 * lam) * --(&1)) =
                  exp(--(&1 + &2 * lam) * --(&3)) * exp(--(&2 * (&1 + &2 * lam)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `exp(--(&1 + &2 * lam) * --(&1)) =
                  exp(--(&1 + &2 * lam) * --(&3)) * exp(--(&2 * (&1 + &2 * lam)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    MP_TAC(SPEC `&2 * (&1 - lam)` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&1) pow 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_N; REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&16 = &4 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_EXP_POS_LE; NS_T46A4B_EXP1_LE4]];
    REWRITE_TAC[REAL_EXP_POS_LE];
    REWRITE_TAC[REAL_EXP_NEG] THEN
    SUBGOAL_THEN `&1 / &3 = inv(&3)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `&2 * (&1 + &2 * lam)` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC]);;

(* Derivatives of the angular quadratic's coefficients in eta.              *)
let NS_T46A4B_ABE_AGA_DERIV = prove
 (`!Md Pstar lam h eta X.
     ~(ns_l49r_ap1 Md Pstar lam h = &0) /\
     (ns_l49r_aD Md Pstar lam h has_real_derivative X) (atreal eta)
     ==> (ns_l49r_abe Md Pstar lam h has_real_derivative
          --(&2 * ns_l49r_ar1 Md Pstar lam h * X * ns_l49r_ap2 Md Pstar lam h /
             ns_l49r_ap1 Md Pstar lam h pow 2)) (atreal eta) /\
         (ns_l49r_aga Md Pstar lam h has_real_derivative
          (&2 * ns_l49r_aq1 Md Pstar lam h * X / ns_l49r_ap1 Md Pstar lam h +
           ns_l49r_ar1 Md Pstar lam h * (&2 * ns_l49r_aD Md Pstar lam h eta * X) /
           ns_l49r_ap1 Md Pstar lam h pow 2)) (atreal eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ns_l49r_abe Md Pstar lam h =
                  (\e. &2 * ns_l49r_aq2 Md Pstar lam h -
                       &2 * ns_l49r_aq1 Md Pstar lam h * ns_l49r_ap2 Md Pstar lam h /
                       ns_l49r_ap1 Md Pstar lam h -
                       &2 * ns_l49r_ar1 Md Pstar lam h * ns_l49r_aD Md Pstar lam h e *
                       ns_l49r_ap2 Md Pstar lam h / ns_l49r_ap1 Md Pstar lam h pow 2)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_abe]; ALL_TAC] THEN
    NS_T46A4B_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `ns_l49r_aga Md Pstar lam h =
                  (\e. &2 * ns_l49r_aq1 Md Pstar lam h * ns_l49r_aD Md Pstar lam h e /
                       ns_l49r_ap1 Md Pstar lam h +
                       ns_l49r_ar1 Md Pstar lam h * ns_l49r_aD Md Pstar lam h e pow 2 /
                       ns_l49r_ap1 Md Pstar lam h pow 2)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_aga]; ALL_TAC] THEN
    NS_T46A4B_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1; real_div] THEN REAL_ARITH_TAC]);;

(* For a goal (f has_real_derivative b) net with an assumption              *)
(* (f has_real_derivative a) net, reduce the goal to a = b.                  *)
let NS_T46A4B_DERIV_ASM_TAC : tactic = fun (asl,w) ->
  let hd = rator(rator w) and net = rand w and b = rand(rator w) in
  let th = snd(find (fun (_,th) -> let c = concl th in
                       is_comb c && is_comb(rator c) && is_comb(rator(rator c)) &&
                       rator(rator c) = hd && rand c = net) asl) in
  let a = rand(rator(concl th)) in
  SUBGOAL_THEN (mk_eq(a,b))
    (fun eq -> ACCEPT_TAC(EQ_MP (AP_THM (AP_TERM hd eq) net) th)) (asl,w);;

(* The angular coefficients and their derivatives are O(lam^21).             *)
let NS_T46A4B_A_EST = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar /\
     (&4 * exp(&3)) * lam pow 29 <= (&3 / &160 * exp(--(&33))) * lam pow 21 /\
     (&2 * exp(&3) * (&5 / &8 + (ns_l49r_Td Md + &2) * exp(&8 / &5 * (ns_l49r_Td Md + &2)))) *
       exp(--(&12 / lam)) <= (&3 / &160 * exp(--(&33))) * lam pow 21
     ==> ~(ns_l49r_ap1 Md Pstar lam h = &0) /\
         !eta. &0 < ns_l49r_abe Md Pstar lam h eta pow 2 -
                    &4 * ns_l49r_aal Md Pstar lam h * ns_l49r_aga Md Pstar lam h eta /\
               ns_l49r_abe Md Pstar lam h eta -
               sqrt(ns_l49r_abe Md Pstar lam h eta pow 2 -
                    &4 * ns_l49r_aal Md Pstar lam h * ns_l49r_aga Md Pstar lam h eta) < &0 /\
               abs(ns_l49r_a2 Md Pstar lam h eta) <= &2 * lam pow 21 /\
               abs(ns_l49r_a1 Md Pstar lam h eta) <= &33 * lam pow 21 /\
               ns_l49r_dbound (ns_l49r_a2 Md Pstar lam h) eta (&3 * lam pow 21) /\
               ns_l49r_dbound (ns_l49r_a1 Md Pstar lam h) eta (&49 * lam pow 21)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_DELTA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_RATIOS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ns_l49r_ap1 Md Pstar lam h = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `eta:real` THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_AD_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_IOLD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPEC `eta:real` NS_T46A4B_F_BOUNDS) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`;
                `--((--(&2 * eta) / (&1 + eta pow 2) pow 2) * ns_a4b_Z1 Md Pstar lam h)`]
               NS_T46A4B_ABE_AGA_DERIV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `p1 = ns_l49r_ap1 Md Pstar lam h` THEN
  ABBREV_TAC `q1 = ns_l49r_aq1 Md Pstar lam h` THEN
  ABBREV_TAC `r1 = ns_l49r_ar1 Md Pstar lam h` THEN
  ABBREV_TAC `rho = exp(&2 * (&1 - lam))` THEN
  ABBREV_TAC `om = exp(--(&2 * (&1 + &2 * lam)))` THEN
  ABBREV_TAC `Z1 = ns_a4b_Z1 Md Pstar lam h` THEN
  ABBREV_TAC `D0 = ns_a4b_D0 Md Pstar lam h` THEN
  ABBREV_TAC `fd = --(&2 * eta) / (&1 + eta pow 2) pow 2` THEN
  ABBREV_TAC `ad = ns_l49r_aD Md Pstar lam h eta` THEN
  ABBREV_TAC `fe = ns_l49r_f eta` THEN
  SUBGOAL_THEN `&0 < p1` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `d = ad / p1` THEN ABBREV_TAC `d' = --(fd * Z1) / p1` THEN
  SUBGOAL_THEN `d * p1 = ad` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `abs d <= lam pow 21 /\ abs d' <= lam pow 21 / &2` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["d"; "d'"] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < p ==> abs p = p`; REAL_LE_LDIV_EQ] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `ad = D0 - fe * Z1` THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs D0 + abs Z1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `abs(fe * Z1) <= abs Z1 ==> abs(D0 - fe * Z1) <= abs D0 + abs Z1`) THEN
        REWRITE_TAC[REAL_ABS_MUL] THEN
        MATCH_MP_TAC(REAL_ARITH `a * z <= &1 * z ==> a * z <= z`) THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs Z1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `a * z <= &1 * z ==> a * z <= z`) THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs d <= &1 / &1000` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `lam pow 21` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `lam pow 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
      ARITH_TAC;
      REWRITE_TAC[REAL_POW_1] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `al = ns_l49r_aal Md Pstar lam h` THEN
  ABBREV_TAC `be = ns_l49r_abe Md Pstar lam h` THEN
  ABBREV_TAC `ga = ns_l49r_aga Md Pstar lam h` THEN
  SUBGOAL_THEN `(al = r1 * rho pow 2 + r1 * om /\
                 (be:real->real) eta = &2 * q1 * om - &2 * q1 * rho - &2 * r1 * d * rho /\
                 (ga:real->real) eta = &2 * q1 * d + r1 * d pow 2) /\
                --(&2 * r1 * --(fd * Z1) * ns_l49r_ap2 Md Pstar lam h / p1 pow 2) =
                --(&2 * r1 * rho * d') /\
                &2 * q1 * --(fd * Z1) / p1 + r1 * (&2 * ad * --(fd * Z1)) / p1 pow 2 =
                &2 * q1 * d' + &2 * r1 * d * d'`
  (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [UNDISCH_TAC `ad = D0 - fe * Z1` THEN DISCH_THEN(K ALL_TAC) THEN
    MAP_EVERY EXPAND_TAC ["al"; "be"; "ga"] THEN
    REWRITE_TAC[ns_l49r_aal; ns_l49r_abe; ns_l49r_aga] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "d'" THEN
    UNDISCH_TAC `d * p1 = ad` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `&0 < p1` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`q1:real`; `r1:real`; `rho:real`; `om:real`; `d:real`; `d':real`; `al:real`;
                `(be:real->real) eta`; `(ga:real->real) eta`; `--(&2 * r1 * rho * d')`;
                `&2 * q1 * d' + &2 * r1 * d * d'`] NS_T46A4B_QUAD_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_conj(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `A2 = --(&2 * (ga:real->real) eta) /
                   ((be:real->real) eta - sqrt(be eta pow 2 - &4 * al * ga eta))` THEN
  SUBGOAL_THEN `ns_l49r_a2 Md Pstar lam h =
                (\x. --(&2 * (ga:real->real) x) /
                     ((be:real->real) x - sqrt(be x pow 2 - &4 * al * ga x)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_l49r_a2] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_a2 Md Pstar lam h eta = A2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_a1 Md Pstar lam h eta = d - rho * A2` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_a1] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `d * p1 = ad` THEN UNDISCH_TAC `ad = D0 - fe * Z1` THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `&0 < p1` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs A2 <= &2 * lam pow 21` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(rho * A2) <= &16 * (&2 * lam pow 21)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `DA = (--(&2 * r1 * rho * d') * A2 + (&2 * q1 * d' + &2 * r1 * d * d')) /
                   sqrt((be:real->real) eta pow 2 - &4 * al * (ga:real->real) eta)` THEN
  SUBGOAL_THEN `(ns_l49r_a2 Md Pstar lam h has_real_derivative DA) (atreal eta)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "DA" THEN
    UNDISCH_TAC `--(&2 * (ga:real->real) eta) /
                 ((be:real->real) eta - sqrt(be eta pow 2 - &4 * al * ga eta)) = A2` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC NS_T46A4B_SMALL_ROOT_DERIV THEN
    REPEAT CONJ_TAC THENL
     [NS_T46A4B_DERIV_ASM_TAC THEN EXPAND_TAC "d'" THEN
      UNDISCH_TAC `&0 < p1` THEN CONV_TAC REAL_FIELD;
      NS_T46A4B_DERIV_ASM_TAC THEN EXPAND_TAC "d'" THEN
      UNDISCH_TAC `d * p1 = ad` THEN UNDISCH_TAC `ad = D0 - fe * Z1` THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `&0 < p1` THEN CONV_TAC REAL_FIELD;
      ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs DA <= &3 * abs d'` ASSUME_TAC THENL
   [EXPAND_TAC "DA" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_l49r_dbound] THEN EXISTS_TAC `DA:real` THEN CONJ_TAC THENL
     [UNDISCH_TAC `(ns_l49r_a2 Md Pstar lam h has_real_derivative DA) (atreal eta)` THEN
      ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_dbound] THEN EXISTS_TAC `d' - rho * DA` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ns_l49r_a1 Md Pstar lam h =
                  (\x. (ns_l49r_aD Md Pstar lam h x - ns_l49r_a2 Md Pstar lam h x *
                        ns_l49r_ap2 Md Pstar lam h) / p1)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_l49r_a1] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(ns_l49r_a2 Md Pstar lam h has_real_derivative DA) (atreal eta)` THEN
    UNDISCH_TAC `(ns_l49r_aD Md Pstar lam h has_real_derivative --(fd * Z1)) (atreal eta)` THEN
    REPEAT DISCH_TAC THEN NS_T46A4B_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "d'" THEN UNDISCH_TAC `&0 < p1` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(rho * DA) <= &16 * (&3 * abs d')` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f16: the pulse corrections.  The Cramer coefficients al_i (the  *)
(* R0-part) are O(e^(-1/lam)/lam) and ga_i (the history part) are           *)
(* O(e^(3 yps) e^(-6.5/lam)/lam).                                            *)
(* ========================================================================= *)

let NS_T46A4B_R0_ZERO = prove
 (`!z. &11 <= z ==> ns_l49r_R0 z = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_R0] THEN
  SUBGOAL_THEN `ns_l49_sig(z - &10) = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46A4A_SIG1 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* The R0-weights: 0 <= int_0^(13/lam) e^(ct) R0(lam t) <= 23 e^(11c/lam).   *)
let NS_T46A4B_P0_BOUND = prove
 (`!lam c. &0 < lam /\ lam < &1 / &1000 /\ &1 / &2 - &1 / &500 <= c /\ c <= &1 / &2
     ==> &0 <= ns_l49r_pint lam (\t. exp(c * t) * ns_l49r_R0(lam * t)) /\
         ns_l49r_pint lam (\t. exp(c * t) * ns_l49r_R0(lam * t)) <=
         &23 * exp(c * (&11 / lam))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_pint] THEN
  SUBGOAL_THEN `ns_a4b_C (\t. exp(c * t) * ns_l49r_R0(lam * t))` ASSUME_TAC THENL
   [NS_T46A4B_C_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &11 / lam /\ &11 / lam <= &13 / lam` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_POS THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE; NS_T46A4B_R0_BOUNDS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. exp(c * t) * ns_l49r_R0(lam * t)`; `&0`; `&13 / lam`; `&11 / lam`]
                REAL_INTEGRAL_COMBINE) THEN
  ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE; REAL_LT_IMP_LE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `real_integral (real_interval[&11 / lam,&13 / lam])
                  (\t. exp(c * t) * ns_l49r_R0(lam * t)) = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_ZERO THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_l49r_R0(lam * x) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_R0_ZERO THEN
      UNDISCH_TAC `&11 / lam <= x` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RID] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&11 * (exp(c * (&11 / lam)) - exp(c * &0)) / c` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_INT_EXP_LE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE; NS_T46A4B_R0_BOUNDS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_EXP_0] THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&11 * x / c = (&11 * x) / c`] THEN
  ABBREV_TAC `E = exp(c * &11 / lam)` THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL [EXPAND_TAC "E" THEN REWRITE_TAC[REAL_EXP_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `E * (&1 / &2 - &1 / &500) <= E * c` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* The pulse weights in terms of pm1 and pj2.                               *)
let NS_T46A4B_PULSE_FORMS = prove
 (`!lam. &0 < lam /\ lam < &1 / &1000
     ==> ns_l49r_pm2 lam = ns_l49r_pm1 lam * exp(&1 - &2 * lam) /\
         ns_l49r_pj1 lam = ns_l49r_pj2 lam * exp(--(&1 - &4 * lam)) /\
         ns_a4b_det lam = ns_l49r_pm1 lam * ns_l49r_pj2 lam * (&1 - exp(&2 * lam)) /\
         &3 / &20 * exp(--(&33)) * exp((&1 / &2 - lam) * (&13 / lam - &3)) <= ns_l49r_pm1 lam /\
         &3 / &20 * exp(--(&33)) * exp((&1 / &2 - &2 * lam) * (&13 / lam - &1)) <=
         ns_l49r_pj2 lam /\
         &0 < ns_l49r_pm1 lam /\ &0 < ns_l49r_pj2 lam`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `lam:real` NS_T46A4B_PM_PJ) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `&1 / &2 - lam` NS_T46A4B_BM_BOUNDS) THEN
  MP_TAC(SPEC `&1 / &2 - &2 * lam` NS_T46A4B_BM_BOUNDS) THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&3 / &20 * exp(--(&33)) <= ns_a4b_bmh (\u. u) (&1 / &2 - lam) /\
                &3 / &20 * exp(--(&33)) <= ns_a4b_bmh (\u. u) (&1 / &2 - &2 * lam)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `&3 / &20 * exp(--(&32)) * exp(--abs(&1 / &2 - lam))`;
      EXISTS_TAC `&3 / &20 * exp(--(&32)) * exp(--abs(&1 / &2 - &2 * lam))`] THEN
    ASM_REWRITE_TAC[GSYM REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &3 / &20 * exp(--(&33))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `(a * b) * c = (a * c) * b`; GSYM REAL_EXP_ADD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH `(a * b) * c = (a * c) * b`; GSYM REAL_EXP_ADD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_a4b_det] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `exp((&1 / &2 - lam) * (&13 / lam - &1)) =
                  exp((&1 / &2 - lam) * (&13 / lam - &3)) * exp(&1 - &2 * lam) /\
                  exp((&1 / &2 - &2 * lam) * (&13 / lam - &3)) =
                  exp((&1 / &2 - &2 * lam) * (&13 / lam - &1)) * exp(--(&1 - &4 * lam)) /\
                  exp(&1 - &2 * lam) * exp(--(&1 - &4 * lam)) = exp(&2 * lam)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN REPEAT CONJ_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `exp(&1 - &2 * lam) * exp(--(&1 - &4 * lam)) = exp(&2 * lam)` THEN
    CONV_TAC REAL_RING;
    REWRITE_TAC[REAL_MUL_ASSOC] THEN GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC]);;

(* The Cramer coefficients in normalized form.                              *)
let NS_T46A4B_AL_GA_FORMS = prove
 (`!Md Pstar lam h.
     &0 < lam /\ lam < &1 / &1000
     ==> ns_a4b_al1 lam =
         (exp(&1 - &2 * lam) * (ns_l49r_pj0 lam / ns_l49r_pj2 lam) -
          ns_l49r_pm0 lam / ns_l49r_pm1 lam) / (&1 - exp(&2 * lam)) /\
         ns_a4b_al2 lam =
         (exp(--(&1 - &4 * lam)) * (ns_l49r_pm0 lam / ns_l49r_pm1 lam) -
          ns_l49r_pj0 lam / ns_l49r_pj2 lam) / (&1 - exp(&2 * lam)) /\
         ns_a4b_ga1 Md Pstar lam h =
         (exp(&1 - &2 * lam) * (ns_a4b_JJ Md Pstar lam h / ns_l49r_pj2 lam) -
          ns_a4b_KK Md Pstar lam h / ns_l49r_pm1 lam) / (&1 - exp(&2 * lam)) /\
         ns_a4b_ga2 Md Pstar lam h =
         (exp(--(&1 - &4 * lam)) * (ns_a4b_KK Md Pstar lam h / ns_l49r_pm1 lam) -
          ns_a4b_JJ Md Pstar lam h / ns_l49r_pj2 lam) / (&1 - exp(&2 * lam))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `lam:real` NS_T46A4B_PULSE_FORMS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&1 - exp(&2 * lam) = &0)` ASSUME_TAC THENL
   [MP_TAC(SPEC `&2 * lam` REAL_EXP_LT_1) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_a4b_al1; ns_a4b_al2; ns_a4b_ga1; ns_a4b_ga2] THEN ASM_REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SPEC_TAC(`exp(&2 * lam)`,`e2:real`) THEN SPEC_TAC(`exp(&1 - &2 * lam)`,`e1:real`) THEN
  SPEC_TAC(`exp(--(&1 - &4 * lam))`,`e3:real`) THEN
  SPEC_TAC(`ns_l49r_pm1 lam`,`pm1:real`) THEN SPEC_TAC(`ns_l49r_pj2 lam`,`pj2:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(pm1 = &0) /\ ~(pj2 = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(&1 - e2 = &0)` THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  CONV_TAC REAL_FIELD);;

(* |(a u - v)/(1 - e^(2 lam))| <= (4u + v)/(2 lam) for 0 <= a <= 4.        *)
let NS_T46A4B_RATIO_BOUND = prove
 (`!lam a u v. &0 < lam /\ &0 <= a /\ a <= &4 /\ &0 <= u /\ &0 <= v
               ==> abs((a * u - v) / (&1 - exp(&2 * lam))) <= (&4 * u + v) / (&2 * lam)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 * lam <= exp(&2 * lam) - &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `&2 * lam` REAL_EXP_LE_X) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN
  SUBGOAL_THEN `abs(&1 - exp(&2 * lam)) = exp(&2 * lam) - &1` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(a * u - v) <= &4 * u + v` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= a * u /\ a * u <= &4 * u` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&4 * u + v) / (exp(&2 * lam) - &1)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]);;

(* pm0/pm1 and pj0/pj2 are O(e^(-1/lam)).                                    *)
let NS_T46A4B_U0_V0 = prove
 (`!lam. &0 < lam /\ lam < &1 / &1000
     ==> &0 <= ns_l49r_pm0 lam / ns_l49r_pm1 lam /\
         ns_l49r_pm0 lam / ns_l49r_pm1 lam <= (&160 * exp(&38)) * exp(--(&1 / lam)) /\
         &0 <= ns_l49r_pj0 lam / ns_l49r_pj2 lam /\
         ns_l49r_pj0 lam / ns_l49r_pj2 lam <= (&160 * exp(&38)) * exp(--(&1 / lam))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `lam:real` NS_T46A4B_PULSE_FORMS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lam:real`; `&1 / &2 - lam`] NS_T46A4B_P0_BOUND) THEN
  MP_TAC(SPECL [`lam:real`; `&1 / &2 - &2 * lam`] NS_T46A4B_P0_BOUND) THEN
  REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ns_l49r_pm0; GSYM ns_l49r_pj0; GSYM ns_l49r_pint]) THEN
  SUBGOAL_THEN `&0 <= ns_l49r_pm0 lam /\
                ns_l49r_pm0 lam <= &23 * exp((&1 / &2 - lam) * (&11 / lam)) /\
                &0 <= ns_l49r_pj0 lam /\
                ns_l49r_pj0 lam <= &23 * exp((&1 / &2 - &2 * lam) * (&11 / lam))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(lam = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `lam * inv lam = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&1 / &2 - lam) * (&11 / lam) <= &5 - &1 / lam + (&1 / &2 - lam) * (&13 / lam - &3) /\
    (&1 / &2 - &2 * lam) * (&11 / lam) <=
    &5 - &1 / lam + (&1 / &2 - &2 * lam) * (&13 / lam - &1)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[real_div] THEN UNDISCH_TAC `lam * inv lam = &1` THEN
    UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((&160 * exp(&38)) * exp(--(&1 / lam))) *
      (&3 / &20 * exp(--(&33)) * exp((&1 / &2 - lam) * (&13 / lam - &3))) =
    &24 * exp(&5 - &1 / lam + (&1 / &2 - lam) * (&13 / lam - &3)) /\
    ((&160 * exp(&38)) * exp(--(&1 / lam))) *
      (&3 / &20 * exp(--(&33)) * exp((&1 / &2 - &2 * lam) * (&13 / lam - &1))) =
    &24 * exp(&5 - &1 / lam + (&1 / &2 - &2 * lam) * (&13 / lam - &1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[real_sub; REAL_EXP_ADD; REAL_EXP_NEG] THEN
    SUBGOAL_THEN `exp(&38) * inv(exp(&33)) = exp(&5)` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_NEG; GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&160 * exp(&38)) * exp(--(&1 / lam))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `((&160 * exp(&38)) * exp(--(&1 / lam))) *
                (&3 / &20 * exp(--(&33)) * exp((&1 / &2 - lam) * (&13 / lam - &3)))` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&23 * exp((&1 / &2 - lam) * (&11 / lam))` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y /\ &0 <= y ==> &23 * x <= &24 * y`) THEN
      ASM_REWRITE_TAC[REAL_EXP_MONO_LE; REAL_EXP_POS_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `((&160 * exp(&38)) * exp(--(&1 / lam))) *
                (&3 / &20 * exp(--(&33)) * exp((&1 / &2 - &2 * lam) * (&13 / lam - &1)))` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&23 * exp((&1 / &2 - &2 * lam) * (&11 / lam))` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y /\ &0 <= y ==> &23 * x <= &24 * y`) THEN
      ASM_REWRITE_TAC[REAL_EXP_MONO_LE; REAL_EXP_POS_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]]);;

let NS_T46A4B_AL_BOUND = prove
 (`!lam. &0 < lam /\ lam < &1 / &1000
         ==> abs(ns_a4b_al1 lam) <= (&400 * exp(&38)) * exp(--(&1 / lam)) / lam /\
             abs(ns_a4b_al2 lam) <= (&400 * exp(&38)) * exp(--(&1 / lam)) / lam`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&1`; `&1`; `lam:real`; `&1`] NS_T46A4B_AL_GA_FORMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o CONJUNCT1)) THEN
  MP_TAC(SPEC `lam:real` NS_T46A4B_U0_V0) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `M = (&160 * exp(&38)) * exp(--(&1 / lam))` THEN
  SUBGOAL_THEN `(&400 * exp(&38)) * exp(--(&1 / lam)) / lam = (&4 * M + M) / (&2 * lam)`
  SUBST1_TAC THENL
   [EXPAND_TAC "M" THEN UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `exp(&1 - &2 * lam) <= &4 /\ exp(--(&1 - &4 * lam)) <= &4` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&1)` THEN
    REWRITE_TAC[NS_T46A4B_EXP1_LE4; REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!u v. &0 <= u /\ u <= M /\ &0 <= v /\ v <= M
                      ==> (&4 * u + v) / (&2 * lam) <= (&4 * M + M) / (&2 * lam)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
   [EXISTS_TAC `(&4 * (ns_l49r_pj0 lam / ns_l49r_pj2 lam) + ns_l49r_pm0 lam / ns_l49r_pm1 lam) /
                (&2 * lam)`;
    EXISTS_TAC `(&4 * (ns_l49r_pm0 lam / ns_l49r_pm1 lam) + ns_l49r_pj0 lam / ns_l49r_pj2 lam) /
                (&2 * lam)`] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC NS_T46A4B_RATIO_BOUND THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]));;

(* The histories: 0 <= KK <= 4 e^(3 yps)/Pstar, 0 <= JJ <= 5 e^(3 yps)/Pstar. *)
let NS_T46A4B_KK_BOUND = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> &0 <= ns_a4b_KK Md Pstar lam h /\
         ns_a4b_KK Md Pstar lam h <= &4 * exp(&3 * ns_l49r_yps Md lam) / Pstar`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `Md:real` NS_T46A4B_C_K0) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_CPATCH_GE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_a4b_KK; ns_l49r_Kp] THEN
  ABBREV_TAC `ys = ns_l49r_yps Md lam` THEN
  ABBREV_TAC `cp = ns_l49r_cpatch Md Pstar lam h` THEN
  SUBGOAL_THEN `&0 <= ys /\ ns_l49r_Td Md + &2 <= ys /\ ys <= ns_l49r_yrel Md lam`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Iv = real_integral (real_interval[&0,ys]) (\y. ns_l49r_k Md y * exp y)` THEN
  SUBGOAL_THEN `&0 <= Iv /\ Iv <= &4 * (exp ys - &1)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Iv" THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_INT_POS THEN CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      MP_TAC(ISPECL [`\y. ns_l49r_k Md y * exp y`; `&4`; `&1`; `&0`; `ys:real`]
                    NS_T46A4B_INT_EXP_LE) THEN
      REWRITE_TAC[REAL_MUL_LID; REAL_MUL_RZERO; REAL_EXP_0; REAL_DIV_1] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_A Md Pstar lam h ys * exp ys = cp * exp((&1 / &2 - lam) * ys)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ys:real`] NS_T46A4B_A_HOLD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Pstar <= cp * exp((&1 / &2 - lam) * ys)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `cp * &1` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `(&1 / &2 - lam) * ys` REAL_EXP_LE_X) THEN
    SUBGOAL_THEN `&0 <= (&1 / &2 - lam) * ys` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp ys <= exp(&3 * ys)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&4 + Iv) / Pstar` THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[real_div] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC]);;

let NS_T46A4B_JJ_BOUND = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> &0 <= ns_a4b_JJ Md Pstar lam h /\
         ns_a4b_JJ Md Pstar lam h <= &5 * exp(&3 * ns_l49r_yps Md lam) / Pstar`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_C_TH_TM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `Md:real` NS_T46A4B_C_K0) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_CPATCH_GE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_a4b_JJ; ns_l49r_Jp] THEN
  ABBREV_TAC `ys = ns_l49r_yps Md lam` THEN
  ABBREV_TAC `cp = ns_l49r_cpatch Md Pstar lam h` THEN
  SUBGOAL_THEN `&0 <= ys /\ ns_l49r_Td Md + &2 <= ys /\ ys <= ns_l49r_yrel Md lam`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Iv = real_integral (real_interval[&0,ys])
                    (\y. ns_l49r_k Md y * ns_l49r_A Md Pstar lam h y * sqrt(&2) * exp(&3 * y / &2))` THEN
  SUBGOAL_THEN `!y. &0 <= y /\ y <= ys
                    ==> &0 <= ns_l49r_k Md y * ns_l49r_A Md Pstar lam h y * sqrt(&2) *
                             exp(&3 * y / &2) /\
                        ns_l49r_k Md y * ns_l49r_A Md Pstar lam h y * sqrt(&2) * exp(&3 * y / &2) <=
                        (&4 * sqrt(&2) * Pstar) * exp(&8 / &5 * y)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_LA_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4B_A_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `y:real`) THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&4 * sqrt(&2) * Pstar) * exp(&8 / &5 * y) =
                  &4 * (Pstar * exp(y / &10)) * sqrt(&2) * exp(&3 * y / &2)` SUBST1_TAC THENL
     [SUBGOAL_THEN `exp(&8 / &5 * y) = exp(y / &10) * exp(&3 * y / &2)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Iv /\ Iv <= (&4 * sqrt(&2) * Pstar) * (exp(&8 / &5 * ys) - &1) / (&8 / &5)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Iv" THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4B_INT_POS THEN CONJ_TAC THENL [NS_T46A4B_C_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`\y. ns_l49r_k Md y * ns_l49r_A Md Pstar lam h y * sqrt(&2) * exp(&3 * y / &2)`;
                     `&4 * sqrt(&2) * Pstar`; `&8 / &5`; `&0`; `ys:real`] NS_T46A4B_INT_EXP_LE) THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_EXP_0] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; NS_T46A4B_C_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_A Md Pstar lam h ys pow 2 * sqrt(&2) * exp(&3 * ys / &2) =
                sqrt(&2) * cp pow 2 * exp((&1 / &2 - &2 * lam) * ys)` SUBST1_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ys:real`] NS_T46A4B_A_HOLD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN
    SUBGOAL_THEN `exp((&1 / &2 - &2 * lam) * ys) =
                  exp(&2 * --(&1 / &2 + lam) * ys) * exp(&3 * ys / &2)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Dj = sqrt(&2) * cp pow 2 * exp((&1 / &2 - &2 * lam) * ys)` THEN
  SUBGOAL_THEN `sqrt(&2) * Pstar pow 2 <= Dj /\ &0 < sqrt(&2) * Pstar pow 2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Dj" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `cp pow 2 * &1` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_RID] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MP_TAC(SPEC `(&1 / &2 - &2 * lam) * ys` REAL_EXP_LE_X) THEN
      SUBGOAL_THEN `&0 <= (&1 / &2 - &2 * lam) * ys` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&5 / &2 * sqrt(&2) * Pstar + Iv <= &5 * sqrt(&2) * Pstar * exp(&3 * ys)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= sqrt(&2) * Pstar /\ &1 <= exp(&3 * ys) /\
                  exp(&8 / &5 * ys) <= exp(&3 * ys)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MP_TAC(SPEC `&3 * ys` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(sqrt(&2) * Pstar) * &1 <= (sqrt(&2) * Pstar) * exp(&3 * ys) /\
                  (sqrt(&2) * Pstar) * exp(&8 / &5 * ys) <= (sqrt(&2) * Pstar) * exp(&3 * ys)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `Iv <= (&4 * sqrt(&2) * Pstar) * (exp(&8 / &5 * ys) - &1) / (&8 / &5)` THEN
    UNDISCH_TAC `&0 <= sqrt(&2) * Pstar` THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&5 * sqrt(&2) * Pstar * exp(&3 * ys)) / (sqrt(&2) * Pstar pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&5 / &2 * sqrt(&2) * Pstar + Iv) / (sqrt(&2) * Pstar pow 2)` THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]];
      ONCE_REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[REAL_POW_2] THEN
    UNDISCH_TAC `&0 < sqrt(&2)` THEN UNDISCH_TAC `&0 < Pstar` THEN CONV_TAC REAL_FIELD]);;

(* KK/pm1 and JJ/pj2 are O(e^(3 yps) e^(-6.5/lam) / Pstar).                    *)
let NS_T46A4B_UK_VJ = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> &0 <= ns_a4b_KK Md Pstar lam h / ns_l49r_pm1 lam /\
         ns_a4b_KK Md Pstar lam h / ns_l49r_pm1 lam <=
         (&34 * exp(&60) * exp(&3 * ns_l49r_yps Md lam) / Pstar) * exp(--((&13 / &2) / lam)) /\
         &0 <= ns_a4b_JJ Md Pstar lam h / ns_l49r_pj2 lam /\
         ns_a4b_JJ Md Pstar lam h / ns_l49r_pj2 lam <=
         (&34 * exp(&60) * exp(&3 * ns_l49r_yps Md lam) / Pstar) * exp(--((&13 / &2) / lam))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPEC `lam:real` NS_T46A4B_PULSE_FORMS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_KK_BOUND) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_JJ_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN
  ABBREV_TAC `Q = exp(&3 * ns_l49r_yps Md lam) / Pstar` THEN
  SUBGOAL_THEN `&0 <= Q` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 * exp(&3 * ns_l49r_yps Md lam) / Pstar = &4 * Q /\
                &5 * exp(&3 * ns_l49r_yps Md lam) / Pstar = &5 * Q`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(lam = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `lam * inv lam = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `--(&29 / &2) <= --((&13 / &2) / lam) + (&1 / &2 - lam) * (&13 / lam - &3) /\
    --(&53 / &2) <= --((&13 / &2) / lam) + (&1 / &2 - &2 * lam) * (&13 / lam - &1)`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[real_div] THEN UNDISCH_TAC `lam * inv lam = &1` THEN
    UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&34 * exp(&60) * Q) * exp(--((&13 / &2) / lam))` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 * Q` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `((&34 * exp(&60) * Q) * exp(--((&13 / &2) / lam))) *
                (&3 / &20 * exp(--(&33)) * exp((&1 / &2 - lam) * (&13 / lam - &3)))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `((&34 * exp(&60) * Q) * exp(--((&13 / &2) / lam))) *
                    (&3 / &20 * exp(--(&33)) * exp((&1 / &2 - lam) * (&13 / lam - &3))) =
                    (&51 / &10 * Q) * exp(&27 + --((&13 / &2) / lam) +
                                         (&1 / &2 - lam) * (&13 / lam - &3))` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_EXP_ADD] THEN
        SUBGOAL_THEN `exp(&27) = exp(&60) * exp(--(&33))` SUBST1_TAC THENL
         [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `exp(&12) <= exp(&27 + --((&13 / &2) / lam) +
                                   (&1 / &2 - lam) * (&13 / lam - &3)) /\ &1 <= exp(&12)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[REAL_EXP_MONO_LE] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPEC `&12` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&51 / &10 * Q) * &1` THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&5 * Q` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `((&34 * exp(&60) * Q) * exp(--((&13 / &2) / lam))) *
                (&3 / &20 * exp(--(&33)) * exp((&1 / &2 - &2 * lam) * (&13 / lam - &1)))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `((&34 * exp(&60) * Q) * exp(--((&13 / &2) / lam))) *
                    (&3 / &20 * exp(--(&33)) * exp((&1 / &2 - &2 * lam) * (&13 / lam - &1))) =
                    (&51 / &10 * Q) * exp(&27 + --((&13 / &2) / lam) +
                                         (&1 / &2 - &2 * lam) * (&13 / lam - &1))` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_EXP_ADD] THEN
        SUBGOAL_THEN `exp(&27) = exp(&60) * exp(--(&33))` SUBST1_TAC THENL
         [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `&1 <= exp(&27 + --((&13 / &2) / lam) + (&1 / &2 - &2 * lam) * (&13 / lam - &1))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 + &1 / &2` THEN CONJ_TAC THENL
         [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&1 / &2)` THEN CONJ_TAC THENL
         [REWRITE_TAC[REAL_EXP_LE_X]; REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `&3 / &2 <= exp(&27 + --((&13 / &2) / lam) + (&1 / &2 - &2 * lam) * (&13 / lam - &1))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&1 / &2)` THEN CONJ_TAC THENL
         [MP_TAC(SPEC `&1 / &2` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
          REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&51 / &10 * Q) * &3 / &2` THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_ARITH `a * &3 / &2 = a * (&3 / &2)`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]]);;

let NS_T46A4B_GA_BOUND = prove
 (`!Md Pstar lam h.
     ns_a4b_B Md lam h /\ &0 < Pstar
     ==> abs(ns_a4b_ga1 Md Pstar lam h) <=
         (&85 * exp(&60) * exp(&3 * ns_l49r_yps Md lam) / Pstar) * exp(--((&13 / &2) / lam)) / lam /\
         abs(ns_a4b_ga2 Md Pstar lam h) <=
         (&85 * exp(&60) * exp(&3 * ns_l49r_yps Md lam) / Pstar) * exp(--((&13 / &2) / lam)) / lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4B_STAGES) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_AL_GA_FORMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_UK_VJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `M = (&34 * exp(&60) * exp(&3 * ns_l49r_yps Md lam) / Pstar) *
                  exp(--((&13 / &2) / lam))` THEN
  SUBGOAL_THEN `(&85 * exp(&60) * exp(&3 * ns_l49r_yps Md lam) / Pstar) *
                exp(--((&13 / &2) / lam)) / lam = (&4 * M + M) / (&2 * lam)` SUBST1_TAC THENL
   [EXPAND_TAC "M" THEN UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `&0 < Pstar` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(&1 - &2 * lam) <= &4 /\ exp(--(&1 - &4 * lam)) <= &4` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&1)` THEN
    REWRITE_TAC[NS_T46A4B_EXP1_LE4; REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!u v. &0 <= u /\ u <= M /\ &0 <= v /\ v <= M
                      ==> (&4 * u + v) / (&2 * lam) <= (&4 * M + M) / (&2 * lam)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
   [EXISTS_TAC `(&4 * (ns_a4b_JJ Md Pstar lam h / ns_l49r_pj2 lam) +
                 ns_a4b_KK Md Pstar lam h / ns_l49r_pm1 lam) / (&2 * lam)`;
    EXISTS_TAC `(&4 * (ns_a4b_KK Md Pstar lam h / ns_l49r_pm1 lam) +
                 ns_a4b_JJ Md Pstar lam h / ns_l49r_pj2 lam) / (&2 * lam)`] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC NS_T46A4B_RATIO_BOUND THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]));;

(* ========================================================================= *)
(* Fragment f17: the pulse energies.  Kb = int_0^13 e^(-2s) R0(s)^2 lies in *)
(* [23/100, 1/4]; lam P2 = Kb + O(al), P1 = O(ga/lam), P0 = O(ga^2/lam).     *)
(* ========================================================================= *)

let ns_a4b_Kb = new_definition
 `ns_a4b_Kb = real_integral (real_interval[&0,&13]) (\s. exp(--(&2 * s)) * ns_l49r_R0 s pow 2)`;;

(* int_a^b e^(-2s) (s - a)^2 by an explicit antiderivative.                *)
let NS_T46A4B_KB_ANTI = prove
 (`!a b. a <= b
         ==> ((\s. exp(--(&2 * s)) * (s - a) pow 2) has_real_integral
              (exp(--(&2 * a)) / &4 -
               exp(--(&2 * b)) * ((b - a) pow 2 / &2 + (b - a) / &2 + &1 / &4)))
             (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\s. --(exp(--(&2 * s)) * ((s - a) pow 2 / &2 + (s - a) / &2 + &1 / &4))`;
                 `\s. exp(--(&2 * s)) * (s - a) pow 2`; `a:real`; `b:real`]
                REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p /\ (q ==> r)) ==> ((p ==> q) ==> r)`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC(MESON[] `(x:real) = y ==> (((g:real->real) has_real_integral x) s
                                              ==> (g has_real_integral y) s)`) THEN
    REWRITE_TAC[REAL_SUB_REFL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REAL_ARITH_TAC]);;

let NS_T46A4B_KB_BOUNDS = prove
 (`&23 / &100 <= ns_a4b_Kb /\ ns_a4b_Kb <= &1 / &4`,
  SUBGOAL_THEN `ns_a4b_C (\s. exp(--(&2 * s)) * ns_l49r_R0 s pow 2)` ASSUME_TAC THENL
   [NS_T46A4B_C_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!a. ns_a4b_C (\s. exp(--(&2 * s)) * (s - a) pow 2)` ASSUME_TAC THENL
   [GEN_TAC THEN NS_T46A4B_C_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_a4b_Kb] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\s. exp(--(&2 * s)) * ns_l49r_R0 s pow 2`; `&0`; `&1 / &50`; `&10`; `&13`]
                  NS_T46A4B_SPLIT3C) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `&0 <= real_integral (real_interval[&0,&1 / &50]) (\s. exp(--(&2 * s)) * ns_l49r_R0 s pow 2) /\
      &0 <= real_integral (real_interval[&10,&13]) (\s. exp(--(&2 * s)) * ns_l49r_R0 s pow 2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4B_INT_POS THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `real_integral (real_interval[&1 / &50,&10]) (\s. exp(--(&2 * s)) * (s - &1 / &50) pow 2) <=
      real_integral (real_interval[&1 / &50,&10]) (\s. exp(--(&2 * s)) * ns_l49r_R0 s pow 2)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE] THEN
      X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46A4B_R0_LOWER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`&1 / &50`; `&10`] NS_T46A4B_KB_ANTI) THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_THEN(MP_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE)] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    SUBGOAL_THEN `&24 / &25 <= exp(--(&2 * &1 / &50)) /\
                  exp(--(&2 * &10)) <= inv(&2 pow 20) /\ &0 <= exp(--(&2 * &10))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPEC `--(&2 * &1 / &50)` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
        REWRITE_TAC[REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
        CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
        SUBGOAL_THEN `exp(&2 * &10) = exp(&1) pow 20` SUBST1_TAC THENL
         [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        MP_TAC(SPEC `&1` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
        REWRITE_TAC[REAL_EXP_POS_LE]];
      ALL_TAC] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN
    SPEC_TAC(`exp(--(&2 * &1 / &50))`,`u:real`) THEN SPEC_TAC(`exp(--(&2 * &10))`,`v:real`) THEN
    NS_T46A4B_GEN_INTEGRALS_TAC THEN REPEAT GEN_TAC THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&0,&13]) (\s. exp(--(&2 * s)) * (s - &0) pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_SIMP_TAC[NS_T46A4B_C_INTEGRABLE] THEN
      X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NS_T46A4B_R0_BOUNDS] THEN
      MP_TAC(SPEC `s:real` NS_T46A4B_R0_BOUNDS) THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`&0`; `&13`] NS_T46A4B_KB_ANTI) THEN
      ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE)] THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= e * x ==> &1 / &4 - e * x <= &1 / &4`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV]]);;

(* ========================================================================= *)
(* Fragment fpress: the regime wrapper and NS_T46L49R_PRESSURE (Lemma A.5   *)
(* and Pi0 = - int_0^oo Fn^2).                                               *)
(* ========================================================================= *)

(* A regime statement from "eventually in lam" for each Md, Pstar >= 1,      *)
(* uniformly in 0 < h < lam/2.                                               *)
let NS_T46A4B_EV_INTRO = prove
 (`!P. (!Md Pstar. &1 <= Md /\ &1 <= Pstar
                   ==> ns_a4b_evl (\lam. !h. &0 < h /\ &2 * h < lam ==> P Md Pstar lam h))
       ==> ns_l49r_ev P`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_l49r_ev] THEN
  EXISTS_TAC `&1` THEN X_GEN_TAC `Md:real` THEN DISCH_TAC THEN
  EXISTS_TAC `&1` THEN X_GEN_TAC `Pstar:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Md:real`; `Pstar:real`]) THEN ASM_REWRITE_TAC[ns_a4b_evl] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `l:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `lam:real` THEN STRIP_TAC THEN EXISTS_TAC `lam / &2` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `h:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lam:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* The lam-conditions of the angular estimate hold eventually.              *)
let NS_T46A4B_EVL_ANGULAR = prove
 (`!Md. ns_a4b_evl (\lam.
          lam < &1 / &1000 /\
          (&4 * exp(&3)) * lam pow 29 <= (&3 / &160 * exp(--(&33))) * lam pow 21 /\
          (&2 * exp(&3) * (&5 / &8 + (ns_l49r_Td Md + &2) * exp(&8 / &5 * (ns_l49r_Td Md + &2)))) *
            exp(--(&12 / lam)) <= (&3 / &160 * exp(--(&33))) * lam pow 21)`,
  GEN_TAC THEN
  SUBGOAL_THEN `&0 < &3 / &160 * exp(--(&33))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4B_EVL_AND THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_EVL_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4B_EVL_AND THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4B_EVL_POW2 THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC NS_T46A4B_EVL_EXP2 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* The angular bumps are pressure neutral in the regime.                     *)
let NS_T46A4B_NEUTRAL = prove
 (`!Md Pstar lam h eta.
     ns_a4b_B Md lam h /\ &0 < Pstar /\
     (&4 * exp(&3)) * lam pow 29 <= (&3 / &160 * exp(--(&33))) * lam pow 21 /\
     (&2 * exp(&3) * (&5 / &8 + (ns_l49r_Td Md + &2) * exp(&8 / &5 * (ns_l49r_Td Md + &2)))) *
       exp(--(&12 / lam)) <= (&3 / &160 * exp(--(&33))) * lam pow 21
     ==> ns_l49r_a1 Md Pstar lam h eta * ns_l49r_ap1 Md Pstar lam h +
         ns_l49r_a2 Md Pstar lam h eta * ns_l49r_ap2 Md Pstar lam h = ns_l49r_aD Md Pstar lam h eta /\
         &2 * ns_l49r_a1 Md Pstar lam h eta * ns_l49r_aq1 Md Pstar lam h +
         &2 * ns_l49r_a2 Md Pstar lam h eta * ns_l49r_aq2 Md Pstar lam h +
         ns_l49r_a1 Md Pstar lam h eta pow 2 * ns_l49r_ar1 Md Pstar lam h +
         ns_l49r_a2 Md Pstar lam h eta pow 2 * ns_l49r_ar2 Md Pstar lam h = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_A_EST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `eta:real`)) THEN
  STRIP_TAC THEN MATCH_MP_TAC NS_T46A4B_A_ROOTS THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L49R_PRESSURE = prove
 (`ns_l49r_ev (\Md Pstar lam h.
     (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
          smooth_map_on O (lift o ns_l49r_Pi0 Md Pstar lam h o drop)) /\
     (?Om G. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\ G holomorphic_on Om /\
             (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(ns_l49r_Pi0 Md Pstar lam h eta))) /\
     (!eta. abs eta <= &1
            ==> ns_l49r_Pi0 Md Pstar lam h (--eta) = ns_l49r_Pi0 Md Pstar lam h eta /\
                ns_l49r_Pi0 Md Pstar lam h eta <=
                --(&5 / &2 * Pstar pow 2 * inv(&1 + eta pow 2) pow 2)) /\
     (!eta. abs eta <= &1 /\ ~(eta = &0)
            ==> ?D. (ns_l49r_Pi0 Md Pstar lam h has_real_derivative D) (atreal eta) /\
                    &0 < eta * D) /\
     (!eta. abs eta <= &1
            ==> (\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t eta pow 2) real_integrable_on
                  {t | &0 <= t} /\
                ns_l49r_Pi0 Md Pstar lam h eta =
                --(real_integral {t | &0 <= t}
                     (\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t eta pow 2))))`,
  MATCH_MP_TAC NS_T46A4B_EV_INTRO THEN
  MAP_EVERY X_GEN_TAC [`Md:real`; `Pstar:real`] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46A4B_EVL_MONO THEN EXISTS_TAC
   `\lam. lam < &1 / &1000 /\
          (&4 * exp(&3)) * lam pow 29 <= (&3 / &160 * exp(--(&33))) * lam pow 21 /\
          (&2 * exp(&3) * (&5 / &8 + (ns_l49r_Td Md + &2) * exp(&8 / &5 * (ns_l49r_Td Md + &2)))) *
            exp(--(&12 / lam)) <= (&3 / &160 * exp(--(&33))) * lam pow 21` THEN
  REWRITE_TAC[NS_T46A4B_EVL_ANGULAR] THEN
  X_GEN_TAC `lam:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `h:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4b_B Md lam h /\ &0 < Pstar` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4b_B] THEN
    MP_TAC(SPECL [`lam:real`; `h:real`] NS_T46A4B_T7_GE4) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4B_PI0_SOFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXISTS_TAC `O:real^1->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`Om:complex->bool`; `G:complex->complex`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_l49r_Fn; GSYM ns_l49r_FT; ns_l49r_E] THEN
  MATCH_MP_TAC NS_T46A4B_PI0_EQ THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`] NS_T46A4B_NEUTRAL) THEN
  ASM_SIMP_TAC[]);;

