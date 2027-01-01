(* ========================================================================= *)
(* ns_pf_stagebounds_wave.ml (part of ns_pf_stagebounds): the wave layer of  *)
(* Lemma 9.8. Physical jets of the wave fields of the Section 9 states       *)
(* with constants uniform in all bands and labels: NS_PF_SB_WAVE_PHYS,       *)
(* NS_PF_SB_WAVE_PR_PHYS and NS_PF_SB_WCUT_JETS_GEN, with the mean, frame,   *)
(* angle and chart layers they use (fragments f11-f26 and f29-f35; the       *)
(* base-jet layer is in ns_pf_sb_basejets.ml). The only theorem about the    *)
(* phase used here is NS_PF_PHASE_LABEL_CONST_BOUNDS of ns_pf_phase_lcb.ml.  *)
(* ========================================================================= *)

needs "src/ns_pf_stagebounds_l97.ml";;
needs "src/ns_pf_phase_lcb.ml";;
needs "src/ns_pf_sb_basejets.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f11: jet bounds of complex products, real parts, linear images  *)
(* and of exponential-like factors E with d_i E = c_i E, |E| <= 1 (phase    *)
(* factors e^(i Phi) without a global phase).                                *)
(* ========================================================================= *)

let NS_PF_SB_JET_CMUL = prove
 (`!m s (f:real^M->complex) g A B.
     open s /\ smooth_map_on s f /\ smooth_map_on s g /\
     ns_jet_bound m s f A /\ ns_jet_bound m s g B
     ==> ns_jet_bound m s (\x. f x * g x) (&2 pow m * A * B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_jet_bound] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `( * ):complex->complex->complex`; `&1`; `s:real^M->bool`; `x:real^M`]
         NS_PF_CLASSES_LEIBNIZ_AT) THEN
  ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL; REAL_POS; REAL_MUL_LID; COMPLEX_NORM_MUL; REAL_LE_REFL] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:real^M->complex`; `g:real^M->complex`; `A:real`; `B:real`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `l':num list` THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns_jet_bound]) THEN ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[REAL_MUL_LID]]);;



let NS_PF_SB_JET_RE = prove
 (`!m s (f:real^M->complex) A.
     open s /\ smooth_map_on s f /\ ns_jet_bound m s f A
     ==> ns_jet_bound m s (\x. lift(Re(f x))) A`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `s:real^M->bool`; `f:real^M->complex`; `\z:complex. lift(Re z)`;
                 `A:real`; `&1`] NS_PF_SB_JET_LINEAR_IMAGE) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_POS] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[linear; RE_ADD; RE_CMUL; LIFT_ADD; LIFT_CMUL];
    REWRITE_TAC[NORM_LIFT; COMPLEX_NORM_GE_RE_IM]]);;

(* Exponential-like factors: d_i E = c_i E with |E| <= 1.                     *)
let NS_PF_SB_JET_EXPLIKE = prove
 (`!m s (E:real^M->complex) (cf:num->real^M->complex) K.
     open s /\ smooth_map_on s E /\ (!i. 1 <= i /\ i <= dimindex(:M) ==> smooth_map_on s (cf i)) /\
     (!x. x IN s ==> norm(E x) <= &1) /\
     (!i x. 1 <= i /\ i <= dimindex(:M) /\ x IN s ==> partial_derivative i E x = cf i x * E x) /\
     (!i. 1 <= i /\ i <= dimindex(:M) ==> ns_jet_bound m s (cf i) K) /\ &0 <= K
     ==> ns_jet_bound m s E (&2 pow (m * m) * (&1 + K) pow m)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[NS_JET_BOUND_0; MULT_CLAUSES; real_pow; REAL_MUL_LID] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NS_JET_BOUND_SUC] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN TRANS_TAC REAL_LE_TRANS `&1` THEN
    ASM_SIMP_TAC[] THEN TRANS_TAC REAL_LE_TRANS `&1 * &1` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN TRY REAL_ARITH_TAC THEN
    MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
  EXISTS_TAC `\x. (cf:num->real^M->complex) i x * (E:real^M->complex) x` THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s:real^M->bool`; `E:real^M->complex`; `cf:num->real^M->complex`;
                                `K:real`]) THEN
  ASM_SIMP_TAC[NS_JET_BOUND_SUC_IMP] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `&2 pow m * K * &2 pow (m * m) * (&1 + K) pow m` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_JET_CMUL THEN ASM_SIMP_TAC[ETA_AX; NS_JET_BOUND_SUC_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 pow (m * m) * &2 pow m * (&1 + K) pow m /\ &1 <= &2 pow (m + 1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN MATCH_MP_TAC REAL_POW_LE THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow (SUC m * SUC m) * (&1 + K) pow SUC m =
                (&2 pow (m * m) * &2 pow m * (&1 + K) pow m) * (&2 pow (m + 1) * (&1 + K)) /\
                &2 pow m * K * &2 pow (m * m) * (&1 + K) pow m =
                (&2 pow (m * m) * &2 pow m * (&1 + K) pow m) * K`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[ARITH_RULE `SUC m * SUC m = (m * m + m) + (m + 1)`; REAL_POW_ADD; real_pow] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= K /\ (&1 + K) * &1 <= (&1 + K) * p ==> K <= p * (&1 + K)`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_SB_F11_LOADED\n";;

(* ========================================================================= *)
(* Fragment f12: weights.  If the label growth rate llam0 is >= 0 then the  *)
(* envelope P(v) = lenv lies in (0, 1] on the pulse interval [0, L_s] (the  *)
(* rate is >= 0 before L_s / 2 and <= 0 after it); the shell weights        *)
(* satisfy delta^(-b) sqrt(zeta) <= C.                                       *)
(* ========================================================================= *)

let NS_PF_SB_RPOW_THREE_HALVES = prove
 (`!b. &0 < b ==> b rpow (&3 / &2) = b * sqrt b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&3 / &2 = &1 + &1 / &2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_ADD; RPOW_POW; REAL_POW_1; RPOW_SQRT; REAL_LT_IMP_LE]);;

let NS_PF_SB_LRATE_FORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 <= ns_llam0 c g lab
     ==> ns_lrate c g us lab v =
         ns_llam0 c g lab *
         (inv(sqrt(&1 + ns_lslope c g us lab v pow 2)) -
          (&1 + ns_lslope c g us lab v pow 2) / ((&1 + us pow 2) * sqrt(&1 + us pow 2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_lrate; ns_lBs] THEN
  SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_SB_RPOW_THREE_HALVES] THEN
  SUBGOAL_THEN `&0 < ns_beps (ns69_h c) (ns_lband lab)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_beps] THEN SIMP_TAC[RPOW_POS_LT; NS_PF_LABELS_BQ_POS]; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_KFREQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&1 + us pow 2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&1 + ns_lslope c g us lab v pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN
    MP_TAC(SPEC `ns_lslope c g us lab v` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sqrt(ns_llam0 c g lab /
         (ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
          (&1 + us pow 2) * sqrt(&1 + us pow 2))) pow 2 =
    ns_llam0 c g lab /
         (ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
          (&1 + us pow 2) * sqrt(&1 + us pow 2))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let NS_PF_SB_RATE_SIGN = prove
 (`!L a b. &0 <= L /\ &1 <= a /\ &1 <= b
     ==> (a <= b ==> &0 <= L * (inv(sqrt a) - a / (b * sqrt b))) /\
         (b <= a ==> L * (inv(sqrt a) - a / (b * sqrt b)) <= &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt a /\ &0 < sqrt b` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv(sqrt a) - a / (b * sqrt b) = (b * sqrt b - a * sqrt a) / (sqrt a * (b * sqrt b))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < sqrt a` THEN UNDISCH_TAC `&0 < sqrt b` THEN UNDISCH_TAC `&1 <= b` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt a * (b * sqrt b)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_SUB_LE] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[SQRT_MONO_LE; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `&0 <= L * --t ==> L * t <= &0`) THEN
    SUBGOAL_THEN `--((b * sqrt b - a * sqrt a) / (sqrt a * (b * sqrt b))) =
                  (a * sqrt a - b * sqrt b) / (sqrt a * (b * sqrt b))` SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_SUB_LE] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[SQRT_MONO_LE; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_SB_LSLOPE_SQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     ns_lslope c g us lab v pow 2 = (us * (&1 / &2 + v / ns_Ls c g lab)) pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_lslope; ns_lsign] THEN COND_CASES_TAC THEN
  CONV_TAC REAL_RING);;

let NS_PF_SB_LRATE_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab s.
     &0 <= ns_llam0 c g lab ==> ns_lrate c g us lab real_continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_lrate c g us lab =
    (\v. ns_llam0 c g lab *
         (inv(sqrt(&1 + (us * (&1 / &2 + v / ns_Ls c g lab)) pow 2)) -
          (&1 + (us * (&1 / &2 + v / ns_Ls c g lab)) pow 2) /
          ((&1 + us pow 2) * sqrt(&1 + us pow 2))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[NS_PF_SB_LRATE_FORM; NS_PF_SB_LSLOPE_SQ]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID]] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_INV THEN CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `v:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
    MP_TAC(SPEC `us * (&1 / &2 + v / ns_Ls c g lab)` REAL_LE_POW_2) THEN REAL_ARITH_TAC] THEN
  SUBGOAL_THEN
   `(\v. sqrt(&1 + (us * (&1 / &2 + v / ns_Ls c g lab)) pow 2)) =
    sqrt o (\v. &1 + (us * (&1 / &2 + v / ns_Ls c g lab)) pow 2)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC[REAL_CONTINUOUS_ON_SQRT] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_ID]);;

let NS_PF_SB_LENV_LE1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 <= ns_llam0 c g lab /\ &0 < us /\ &0 < ns_Ls c g lab /\ &0 <= v /\ v <= ns_Ls c g lab
     ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `L = ns_Ls c g lab` THEN
  SUBGOAL_THEN
   `!w. ns_lrate c g us lab w =
        ns_llam0 c g lab *
        (inv(sqrt(&1 + (us * (&1 / &2 + w / L)) pow 2)) -
         (&1 + (us * (&1 / &2 + w / L)) pow 2) / ((&1 + us pow 2) * sqrt(&1 + us pow 2)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "L" THEN ASM_SIMP_TAC[NS_PF_SB_LRATE_FORM; NS_PF_SB_LSLOPE_SQ]; ALL_TAC] THEN
  SUBGOAL_THEN `!w. -- L / &2 <= w /\ w <= L / &2 ==> &0 <= ns_lrate c g us lab w` ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ns_llam0 c g lab`; `&1 + (us * (&1 / &2 + w / L)) pow 2`; `&1 + us pow 2`]
           NS_PF_SB_RATE_SIGN) THEN
    ASM_REWRITE_TAC[REAL_LE_ADDR; REAL_LE_POW_2] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC(REAL_ARITH `x <= y ==> &1 + x <= &1 + y`) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN
    SUBGOAL_THEN `-- &1 / &2 <= w / L /\ w / L <= &1 / &2` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&1 / &2 + w / L) pow 2 <= &1 pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_POW_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. L / &2 <= w ==> ns_lrate c g us lab w <= &0` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ns_llam0 c g lab`; `&1 + (us * (&1 / &2 + w / L)) pow 2`; `&1 + us pow 2`]
           NS_PF_SB_RATE_SIGN) THEN
    ASM_REWRITE_TAC[REAL_LE_ADDR; REAL_LE_POW_2] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC(REAL_ARITH `x <= y ==> &1 + x <= &1 + y`) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN
    SUBGOAL_THEN `&1 / &2 <= w / L` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 pow 2 <= (&1 / &2 + w / L) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_POW_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. ns_lrate c g us lab real_integrable_on real_interval[a,b]` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    ASM_SIMP_TAC[NS_PF_SB_LRATE_CONT];
    ALL_TAC] THEN
  REWRITE_TAC[ns_lenv] THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[REAL_EXP_POS_LT] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THENL
   [TRANS_TAC REAL_LE_TRANS `real_integral (real_interval[L / &2,v]) (\w. &0)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_LE THEN REWRITE_TAC[REAL_INTEGRABLE_0; IN_REAL_INTERVAL] THEN
      CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_INTEGRAL_0; REAL_LE_REFL]];
    REWRITE_TAC[REAL_ARITH `--x <= &0 <=> &0 <= x`] THEN MATCH_MP_TAC REAL_INTEGRAL_POS THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_SB_F12_LOADED\n";;

(* ========================================================================= *)
(* Fragment f13: class bounds as uniform jet bounds on the whole chart       *)
(* domain.  The shell weight delta^(-b) sqrt(zeta) is bounded; jets vanish  *)
(* off the open shell; mean classes give C eps^alpha S^b; cut wave classes   *)
(* give the same with the envelope bounded on [0, L_s].                      *)
(* ========================================================================= *)

let NS_PF_SB_SHELL_WEIGHT = prove
 (`!(c:ns69ctx) b. ns69_fixed c
     ==> ?C. &1 <= C /\ !p. p IN ns_cshell c ==> ns_shelld c p pow b * sqrt(ns_shellw c p) <= C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MP_TAC(SPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`; `b:num`; `&1`] NS_PF_CLASSES_EDGE_1D) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN(X_CHOOSE_THEN `eta0:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `eta = min eta0 ((ns69_Xb c - ns69_Xa c) / &2)` THEN
  SUBGOAL_THEN `&0 < eta /\ eta <= eta0 /\ eta <= (ns69_Xb c - ns69_Xa c) / &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "eta" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `d0 = min (&1) (min (log((ns69_Xa c + eta) / ns69_Xa c))
                                 (log(ns69_Xb c / (ns69_Xb c - eta))))` THEN
  SUBGOAL_THEN `&0 < d0` ASSUME_TAC THENL
   [EXPAND_TAC "d0" THEN REWRITE_TAC[REAL_LT_MIN; REAL_LT_01] THEN
    SUBGOAL_THEN `&0 < ns69_Xb c - eta` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `&1 + inv(d0) pow b` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 <= &1 + x`) THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_shelld; ns_shellw] THEN
  ABBREV_TAC `X = ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` THEN
  ASM_CASES_TAC `X < ns69_Xa c + eta \/ ns69_Xb c - eta < X` THENL
   [MATCH_MP_TAC(REAL_ARITH `x < &1 /\ &0 <= y ==> x <= &1 + y`) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= &1 + y`) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
    MP_TAC(SPECL [`ns69_Xa c`; `ns69_Xb c`; `X:real`] NS_PF_CLASSES_DELTA_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(SPECL [`ns69_Xa c`; `ns69_Xb c`; `X:real`] NS_PF_CLASSES_DELTA_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "d0" THEN REWRITE_TAC[ns_delta] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= a' /\ b <= b' ==> min (&1) (min a b) <= min (&1) (min a' b')`) THEN
    SUBGOAL_THEN `&0 < ns69_Xb c - eta /\ &0 < X /\ ns69_Xa c + eta <= X /\ X <= ns69_Xb c - eta`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~(X < ns69_Xa c + eta \/ ns69_Xb c - eta < X)`; `ns69_Xa c < X`;
                             `&0 < ns69_Xa c`; `eta <= (ns69_Xb c - ns69_Xa c) / &2`; `&0 < eta`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC LOG_MONO_LE_IMP THENL
     [ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`&0 < ns69_Xa c`; `&0 < eta`] THEN REAL_ARITH_TAC;
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY UNDISCH_TAC [`&0 < ns69_Xa c`; `ns69_Xa c < ns69_Xb c`] THEN REAL_ARITH_TAC;
        REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [MAP_EVERY UNDISCH_TAC [`&0 < ns69_Xa c`; `ns69_Xa c < ns69_Xb c`] THEN REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]]]];
    MATCH_MP_TAC SQRT_POS_LE THEN MP_TAC(ISPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`; `X:real`]
      NS_PF_CLASSES_FLATW_BOUNDS) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    GEN_REWRITE_TAC RAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    MP_TAC(ISPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`; `X:real`]
      NS_PF_CLASSES_FLATW_BOUNDS) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC]);;

print_string "NS_PF_SB_F13_LOADED\n";;

(* Jets of a field vanishing on the chart domain off the open shell vanish   *)
(* there too.                                                                 *)
let NS_PF_SB_ITER_VANISH = prove
 (`!h Xa Xb (f:real^(3,2)finite_sum->real^N) l.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) f /\
     (!p. p IN ns_ldom h /\ ~(p IN ns_shell h Xa Xb) ==> f p = vec 0)
     ==> !p. p IN ns_ldom h /\ ~(p IN ns_shell h Xa Xb) ==> iterated_partial l f p = vec 0`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[iterated_partial] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `iterated_partial t (f:real^(3,2)finite_sum->real^N)`;
                 `h':num`] NS_PF_CLASSES_PARTIAL_VANISH) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL; NS_PF_CLASSES_OPEN_LDOM]);;

(* Mean classes: uniform jet bounds on the whole chart domain.               *)
let NS_PF_SB_MCLS_JETS = prove
 (`!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f
     ==> !m. ?C b. &0 <= C /\
               !n. n0 <= n
                   ==> ns_jet_bound m (ns_ldom (ns69_h c)) (f n)
                         (C * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_CLASSES_MDOM) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `ns_mcls c n0 alpha (f:num->real^(3,2)finite_sum->real^N)` THEN
  REWRITE_TAC[ns_mcls] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sv") ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`; `ns_beps (ns69_h c)`; `ns_bS`;
                 `\n:num. ns_shelld c`; `\n:num. ns_shellw c`; `alpha:real`;
                 `f:num->real^(3,2)finite_sum->real^N`] NS_PF_CLASSES_WB_UNIFORM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) o SPEC `m:num`) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `b:num`] NS_PF_SB_SHELL_WEIGHT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`C * W:real`; `b:num`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[ns_jet_bound] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) n rpow alpha /\ &0 <= ns_bS n pow b` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_MESON_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THENL
   [ALL_TAC;
    USE_THEN "sv" (MP_TAC o C MP (ASSUME `n0:num <= n`) o SPEC `n:num`) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `(f:num->real^(3,2)finite_sum->real^N) n`;
                   `l:num list`] NS_PF_SB_ITER_VANISH) THEN
    ASM_REWRITE_TAC[GSYM ns_cshell] THEN
    DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_0] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `n:num`; `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_shelld c p pow b * ns_shellw c p <= W` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `ns_shelld c p pow b * sqrt(ns_shellw c p)` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RSQRT THEN REWRITE_TAC[REAL_POW_2] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `C * ns_beps (ns69_h c) n rpow alpha * (ns_bS n pow b * ns_shelld c p pow b) *
                ns_shellw c p =
                (C * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b) * (ns_shelld c p pow b * ns_shellw c p)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(C * W) * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b =
                (C * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b) * W` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_SB_F13B_LOADED\n";;

(* Rescaling the weight of a weighted bound by a positive constant.          *)
let NS_PF_SB_WB_RESCALE = prove
 (`!(s:A->real^M->bool) E S lg w w' alpha (f:A->real^M->real^N) K.
    &0 < K /\ (!j x. x IN s j ==> w' j x = w j x / K) /\ ns_wbound s E S lg w alpha f
    ==> ns_wbound s E S lg w' alpha f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN STRIP_TAC THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`C * K:real`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
  REWRITE_TAC[real_div; REAL_ARITH
   `(C * K) * e * t * w * inv K = (C * e * t * w) * (K * inv K)`] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_RID]);;

(* The envelope normalized by a bound P0 on [0, L_s], extended by 1.         *)
let NS_PF_SB_WCLS_RESCALE = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) P0.
     &0 < P0 /\ ns_wcls c g P alpha a
     ==> ns_wcls c g (\lab v. if lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
                              then P lab v / P0 else &1) alpha a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_SB_WB_RESCALE THEN
  EXISTS_TAC `\lab (p:real^(3,2)finite_sum).
                sqrt(ns_shellw c p) * (P:num#(int#int#int)#bool->real->real) lab
                                        (ns_vcoord c g lab (sndcart p))` THEN
  EXISTS_TAC `P0:real` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[real_div; REAL_MUL_ASSOC]);;

let NS_PF_SB_WCUT_RESCALE = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) P0.
     &0 < P0 /\ ns_wcls_cut c g P alpha a
     ==> ns_wcls_cut c g (\lab v. if lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
                                  then P lab v / P0 else &1) alpha a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls_cut] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_SB_WCLS_RESCALE THEN ASM_REWRITE_TAC[]);;

(* Cut amplitudes vanish on the chart domain off the open shell when the    *)
(* envelope is positive and bounded on [0, L_s].                             *)
let NS_PF_SB_CUT_ZERO_EDGE = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) P0 lab p.
     ns69_fixed c /\ ns_slot_system c g /\ &0 < P0 /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < P lab v /\ P lab v <= P0) /\
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\
     p IN ns_ldom (ns69_h c) /\ ~(p IN ns_cshell c)
     ==> a lab p = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CLASSES_CUT_EDGE_ZERO THEN
  MAP_EVERY EXISTS_TAC
   [`c:ns69ctx`; `g:ns69geo`;
    `\lab v. if lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
             then (P:num#(int#int#int)#bool->real->real) lab v / P0 else &1`; `alpha:real`] THEN
  ASM_SIMP_TAC[NS_PF_SB_WCUT_RESCALE] THEN
  MAP_EVERY X_GEN_TAC [`lab':num#(int#int#int)#bool`; `v:real`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_LT_01; REAL_LE_REFL] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`lab':num#(int#int#int)#bool`; `v:real`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_MUL_LID]);;

print_string "NS_PF_SB_F13C_LOADED\n";;

(* Jets vanish where the function vanishes on an open neighbourhood.         *)
let NS_PF_SB_ITER_ZERO_OPEN = prove
 (`!l s (f:real^M->real^N) x.
     open s /\ x IN s /\ (!y. y IN s ==> f y = vec 0) ==> iterated_partial l f x = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `f:real^M->real^N`; `\y:real^M. vec 0:real^N`;
                 `x:real^M`] NS_JET_ITERATED_PARTIAL_LOCAL_AT) THEN
  ASM_REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST; COND_ID]);;

(* Cut wave classes: uniform jet bounds on the whole chart domain, given an  *)
(* envelope bound P0 on [0, L_s].                                             *)
let NS_PF_SB_WCUT_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) P0.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ ns_slot_system c g /\ &0 < P0 /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < P lab v /\ P lab v <= P0) /\
     ns_wcls_cut c g P alpha a
     ==> !m. ?C b. &0 <= C /\
               !lab. lab IN ns_labels c g
                     ==> ns_jet_bound m (ns_ldom (ns69_h c)) (a lab)
                           (C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                            ns_bS (ns_lband lab) pow b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `ns_wcls_cut c g P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N)` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[ns_wcls_cut; ns_wcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "cut") ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`\lab:num#(int#int#int)#bool.
       {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
              &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}`;
    `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_shelld c`;
    `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
       sqrt(ns_shellw c p) * (P:num#(int#int#int)#bool->real->real) lab (ns_vcoord c g lab (sndcart p))`;
    `alpha:real`; `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`]
   NS_PF_CLASSES_WB_UNIFORM) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_CLASSES_GROWTH THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
        REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN UNDISCH_TAC `1 <= ns69g_n0 g` THEN ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[SQRT_POS_LE] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
          FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`;
                                        `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))`]) THEN
          ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]];
      GEN_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) o SPEC `m:num`) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `b:num`] NS_PF_SB_SHELL_WEIGHT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`C * W * P0:real`; `b:num`] THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[ns_jet_bound] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) (ns_lband lab) rpow alpha /\ &0 <= ns_bS (ns_lband lab) pow b`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (C * W * P0) * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                       ns_bS (ns_lband lab) pow b` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) ((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab)`
  ASSUME_TAC THENL
   [USE_THEN "cut" (MP_TAC o C MP (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c g`) o
                    SPEC `lab:num#(int#int#int)#bool`) THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`;
                   `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab`;
                   `l:num list`] NS_PF_SB_ITER_VANISH) THEN
    ASM_REWRITE_TAC[GSYM ns_cshell] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_CUT_ZERO_EDGE THEN
      MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                            `alpha:real`; `P0:real`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[NORM_0]]] THEN
  ASM_CASES_TAC `sndcart(p:real^(3,2)finite_sum) IN ns_rect c g (ns69g_r0 g) lab` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`l:num list`;
                   `{q:real^(3,2)finite_sum | ~(sndcart q IN ns_rect c g (ns69g_r0 g) lab)}`;
                   `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab`;
                   `p:real^(3,2)finite_sum`] NS_PF_SB_ITER_ZERO_OPEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `{q:real^(3,2)finite_sum | ~(sndcart q IN ns_rect c g (ns69g_r0 g) lab)} =
                      {q | sndcart q IN (UNIV DIFF ns_rect c g (ns69g_r0 g) lab)}` SUBST1_TAC THENL
         [SET_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
        REWRITE_TAC[GSYM closed; NS_PF_CLASSES_CLOSED_RECT] THEN
        SIMP_TAC[LINEAR_SNDCART; LINEAR_CONTINUOUS_AT];
        X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                       `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                       `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_SUPPORT) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[NORM_0]]] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart(p:real^(3,2)finite_sum)`] NS_PF_CLASSES_VCOORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Ecl c g lab` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_Ecl; IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`;
                                `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  ABBREV_TAC `Pv = (P:num#(int#int#int)#bool->real->real) lab (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))` THEN
  ABBREV_TAC `ep = ns_beps (ns69_h c) (ns_lband lab) rpow alpha` THEN
  ABBREV_TAC `Sb = ns_bS (ns_lband lab) pow b` THEN
  ABBREV_TAC `db = ns_shelld c p pow b` THEN
  ABBREV_TAC `sw = sqrt(ns_shellw c p)` THEN
  SUBGOAL_THEN `C * ep * (Sb * db) * sw * Pv = (C * ep * Sb) * ((db * sw) * Pv)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(C * W * P0) * ep * Sb = (C * ep * Sb) * (W * P0)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN EXPAND_TAC "db" THEN EXPAND_TAC "sw" THEN
  REWRITE_TAC[SQRT_POS_LE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_SB_F13D_LOADED\n";;

(* ========================================================================= *)
(* Fragment f14: jets of linear and affine maps and of scalar fields times   *)
(* constant vectors; jets of powers of r^2 on annuli (n independent).        *)
(* ========================================================================= *)





(* A scalar field times a constant vector.                                   *)
let NS_PF_SB_JET_SCALE_VEC = prove
 (`!m s (f:real^M->real^1) (a:real^N) A.
     open s /\ smooth_map_on s f /\ ns_jet_bound m s f A
     ==> ns_jet_bound m s (\x. drop(f x) % a) (norm a * A)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `s:real^M->bool`; `f:real^M->real^1`; `\v:real^1. drop v % (a:real^N)`;
                 `A:real`; `norm(a:real^N)`] NS_PF_SB_JET_LINEAR_IMAGE) THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN REAL_ARITH_TAC]);;

(* The planar projection and r^2 as a dot product.                           *)
let NS_PF_SB_PPROJ_NORM = prove
 (`!v:real^(3,1)finite_sum. norm(vector[fstcart v$1; fstcart v$2]:real^2) <= norm v`,
  GEN_TAC THEN TRANS_TAC REAL_LE_TRANS `norm(fstcart(v:real^(3,1)finite_sum))` THEN
  REWRITE_TAC[NORM_FSTCART] THEN REWRITE_TAC[NORM_LE; DOT_2; DOT_3; VECTOR_2] THEN
  MP_TAC(SPEC `fstcart(v:real^(3,1)finite_sum)$3` REAL_LE_SQUARE) THEN REAL_ARITH_TAC);;

let NS_PF_SB_PPROJ_LINEAR = prove
 (`linear (\v:real^(3,1)finite_sum. vector[fstcart v$1; fstcart v$2]:real^2)`,
  REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT]);;

let NS_PF_SB_RR2_DOT = prove
 (`!w:real^(3,1)finite_sum.
     lift(ns_rr2 w) = lift(vector[fstcart w$1; fstcart w$2] dot vector[fstcart w$1; fstcart w$2]:real^2)`,
  REWRITE_TAC[ns_rr2; DOT_2; VECTOR_2; REAL_POW_2]);;

let NS_PF_SB_RR2_JETS = prove
 (`!m R2 l w. ALL (\i. 1 <= i /\ i <= dimindex(:(3,1)finite_sum)) l /\ LENGTH l <= m /\
              &0 <= R2 /\ ns_rr2 w <= R2
              ==> norm(iterated_partial l (\w:real^(3,1)finite_sum. lift(ns_rr2 w)) w) <=
                  &2 pow m * (&1 + sqrt R2) * (&1 + sqrt R2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^(3,1)finite_sum. lift(ns_rr2 w)) =
                (\w. (\u v:real^2. lift(u dot v)) (vector[fstcart w$1; fstcart w$2])
                                                 (vector[fstcart w$1; fstcart w$2]))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; NS_PF_SB_RR2_DOT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `\u v:real^2. lift(u dot v)`; `&1`; `(:real^(3,1)finite_sum)`;
                 `w:real^(3,1)finite_sum`] NS_PF_CLASSES_LEIBNIZ_AT) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; BILINEAR_DOT; REAL_POS; REAL_MUL_LID; NORM_LIFT;
              NORM_CAUCHY_SCHWARZ_ABS] THEN
  DISCH_THEN(MP_TAC o SPECL [`\v:real^(3,1)finite_sum. vector[fstcart v$1; fstcart v$2]:real^2`;
                             `\v:real^(3,1)finite_sum. vector[fstcart v$1; fstcart v$2]:real^2`;
                             `&1 + sqrt R2`; `&1 + sqrt R2`]) THEN
  SUBGOAL_THEN
   `!l. ALL (\i. 1 <= i /\ i <= dimindex(:(3,1)finite_sum)) l /\ LENGTH l <= m
        ==> norm(iterated_partial l (\v:real^(3,1)finite_sum. vector[fstcart v$1; fstcart v$2]:real^2) w)
            <= &1 + sqrt R2`
  ASSUME_TAC THENL
   [X_GEN_TAC `l':num list` THEN STRIP_TAC THEN ASM_CASES_TAC `l':num list = []` THENL
     [ASM_REWRITE_TAC[iterated_partial] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y /\ &0 <= y ==> x <= &1 + y`) THEN
      ASM_SIMP_TAC[SQRT_POS_LE] THEN
      SUBGOAL_THEN `norm(vector[fstcart(w:real^(3,1)finite_sum)$1; fstcart w$2]:real^2) = sqrt(ns_rr2 w)`
      SUBST1_TAC THENL
       [REWRITE_TAC[vector_norm; DOT_2; VECTOR_2; ns_rr2; REAL_POW_2]; ALL_TAC] THEN
      MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[NS_PF_SB_RR2_POS];
      MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ &0 <= y ==> x <= &1 + y`) THEN
      ASM_SIMP_TAC[SQRT_POS_LE] THEN MATCH_MP_TAC NS_PF_SB_LINEAR_JETS THEN
      ASM_REWRITE_TAC[NS_PF_SB_PPROJ_LINEAR; REAL_POS; REAL_MUL_LID; NS_PF_SB_PPROJ_NORM]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_SB_PH_SMOOTH_LINEAR; OPEN_UNIV; NS_PF_SB_PPROJ_LINEAR] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_SB_F14_LOADED\n";;

let NS_PF_SB_OPEN_ANNULUS = prove
 (`!R1 R2. open {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2} =
                {w | (\w. lift(ns_rr2 w)) w IN ({y:real^1 | y$1 > R1} INTER {y:real^1 | y$1 < R2})}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; GSYM drop; LIFT_DROP; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT] THEN
  X_GEN_TAC `x:real^(3,1)finite_sum` THEN MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_PF_SB_RR2_SMOOTH_ON]);;

(* Jets of (r^2)^e on an annulus R1 < r^2 < R2 (constants independent of    *)
(* the band).                                                                 *)
let NS_PF_SB_RR2_RPOW_JETS = prove
 (`!e R1 R2 m. &0 < R1 /\ R1 < R2
     ==> ?J. &0 <= J /\
             !l w. ALL (\i. 1 <= i /\ i <= dimindex(:(3,1)finite_sum)) l /\ LENGTH l <= m /\
                   R1 < ns_rr2 w /\ ns_rr2 w < R2
                   ==> norm(iterated_partial l (\w:real^(3,1)finite_sum. lift(ns_rr2 w rpow e)) w) <= J`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `B = sum(0..m) (\k. abs(product(1..k) (\j. e - &j + &1)) *
                                  (R1 rpow (e - &k) + R2 rpow (e - &k)))` THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `A = &2 pow m * (&1 + sqrt R2) * (&1 + sqrt R2)` THEN
  SUBGOAL_THEN `&0 <= A` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN MATCH_MP_TAC SQRT_POS_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `{w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2}`;
    `real_interval(R1,R2)`; `\w:real^(3,1)finite_sum. lift(ns_rr2 w)`;
    `\k x. product(1..k) (\j. e - &j + &1) * x rpow (e - &k)`; `A:real`; `B:real`]
   NS_JET_BOUND_COMPOSE_REAL_EXPLICIT) THEN
  REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; LIFT_DROP; NS_PF_SB_OPEN_ANNULUS; NS_PF_SB_RR2_SMOOTH_ON] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[IN_ELIM_THM; IN_REAL_INTERVAL];
      REPEAT GEN_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_PF_CLASSES_RPOW_SEQ THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "B" THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_SEQ_BOUND THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`l:num list`; `w:real^(3,1)finite_sum`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN EXPAND_TAC "A" THEN
      MATCH_MP_TAC NS_PF_SB_RR2_JETS THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; PRODUCT_CLAUSES_NUMSEG; ARITH_EQ; REAL_SUB_RZERO; REAL_MUL_LID] THEN
  DISCH_TAC THEN EXISTS_TAC `&2 pow (m * m) * B * (&1 + A) pow m` THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]]);;

print_string "NS_PF_SB_F14B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f15: scaled band coordinates.  zeta_n is the affine map          *)
(* (x1, x2, x3, t) |-> (x1 / sqrt Q, x2 / sqrt Q, x3 / Q^D, (1 - t) / Q),     *)
(* and cpt_n reads the lifted chart point from scaled coordinates, so that   *)
(* the lifted chart point of band n is lpt_n = cpt_n o zeta_n.  In scaled    *)
(* coordinates the radius, angle and frames do not depend on the band.       *)
(* ========================================================================= *)

let ns_pf_sb_zeta = new_definition
 `ns_pf_sb_zeta h n (z:real^(3,1)finite_sum) =
    pastecart (vector[fstcart z$1 / sqrt(ns_bQ n); fstcart z$2 / sqrt(ns_bQ n);
                      fstcart z$3 / ns_bQ n rpow ns_dexp h]:real^3)
              (lift((&1 - drop(sndcart z)) / ns_bQ n)):real^(3,1)finite_sum`;;

let ns_pf_sb_cpt = new_definition
 `ns_pf_sb_cpt h n (w:real^(3,1)finite_sum) =
    pastecart (vector[sqrt(ns_rr2 w); fstcart w$3; drop(sndcart w)]:real^3)
              (ns_Jpow (ns_clev h n)
                 ((sqrt(ns_bQ n) * sqrt(ns_rr2 w)) rpow ns_dr h % ns_vr +
                  (&1 - ns_bQ n * drop(sndcart w)) % ns_vt)):real^(3,2)finite_sum`;;

let NS_PF_SB_UNCHART_CHART = prove
 (`!h n (m:real^3). ns_unchart h n (ns_chart h n m) = m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_unchart; ns_chart; VECTOR_3; CART_EQ; DIMINDEX_3; FORALL_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(ns_bQ n) /\ &0 < ns_bQ n rpow ns_dexp h` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; RPOW_POS_LT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let NS_PF_SB_RR2_ZETA = prove
 (`!h n (z:real^(3,1)finite_sum). ns_rr2 (ns_pf_sb_zeta h n z) = ns_rr2 z / ns_bQ n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_rr2; ns_pf_sb_zeta; FSTCART_PASTECART; VECTOR_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_POW_DIV] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[real_div; REAL_ADD_RDISTRIB]);;

let NS_PF_SB_SQRT_RR2_ZETA = prove
 (`!h n (z:real^(3,1)finite_sum).
     sqrt(ns_rr2 (ns_pf_sb_zeta h n z)) = sqrt(ns_rr2 z) / sqrt(ns_bQ n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_SB_RR2_ZETA; SQRT_DIV]);;

let NS_PF_SB_LPT_CPT = prove
 (`!h n (z:real^(3,1)finite_sum). ns_lpt h n z = ns_pf_sb_cpt h n (ns_pf_sb_zeta h n z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_lpt; ns_hph; NS_PF_SB_UNCHART_CHART] THEN
  REWRITE_TAC[ns_pf_sb_cpt; NS_PF_SB_SQRT_RR2_ZETA; NS_PF_SB_CHART_MER] THEN
  REWRITE_TAC[ns_pf_sb_zeta; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP] THEN
  REWRITE_TAC[ns_yph; ns_mer; VECTOR_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(ns_bQ n)` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(ns_bQ n) * sqrt(ns_rr2 z) / sqrt(ns_bQ n) = sqrt(ns_rr2 (z:real^(3,1)finite_sum)) /\
                &1 - ns_bQ n * (&1 - drop(sndcart z)) / ns_bQ n = drop(sndcart z)`
  (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

print_string "NS_PF_SB_F15_LOADED\n";;

(* The linear part of zeta_n and its norm (at most 4 / Q).                   *)
let ns_pf_sb_zlin = new_definition
 `ns_pf_sb_zlin h n (v:real^(3,1)finite_sum) =
    pastecart (vector[fstcart v$1 / sqrt(ns_bQ n); fstcart v$2 / sqrt(ns_bQ n);
                      fstcart v$3 / ns_bQ n rpow ns_dexp h]:real^3)
              (lift(--(drop(sndcart v)) / ns_bQ n)):real^(3,1)finite_sum`;;

let NS_PF_SB_ZETA_EQ = prove
 (`!h n. ns_pf_sb_zeta h n =
         (\z. ns_pf_sb_zlin h n z + pastecart (vec 0:real^3) (lift(&1 / ns_bQ n)))`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_sb_zeta; ns_pf_sb_zlin; PASTECART_ADD; VECTOR_ADD_RID;
              GSYM LIFT_ADD] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN
  REAL_ARITH_TAC);;

let NS_PF_SB_ZLIN_LINEAR = prove
 (`!h n. linear (ns_pf_sb_zlin h n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[linear; ns_pf_sb_zlin] THEN
  REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
  REWRITE_TAC[FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL; DROP_ADD; DROP_CMUL] THEN
  REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;


let NS_PF_SB_ZLIN_NORM = prove
 (`!h n v. &0 < h /\ h < &1 / &2
           ==> norm(ns_pf_sb_zlin h n v) <= (&4 * inv(ns_bQ n)) * norm v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_BQ_SCALES) THEN
  REWRITE_TAC[ns_pf_sb_zlin] THEN
  SUBGOAL_THEN `abs(fstcart(v:real^(3,1)finite_sum)$1) <= norm v /\ abs(fstcart v$2) <= norm v /\
                abs(fstcart v$3) <= norm v /\ abs(drop(sndcart v)) <= norm v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NORM_1] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_ACCEPT_TAC NORM_SNDCART) THEN
    TRANS_TAC REAL_LE_TRANS `norm(fstcart(v:real^(3,1)finite_sum))` THEN
    REWRITE_TAC[NORM_FSTCART; COMPONENT_LE_NORM];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs(fstcart(v:real^(3,1)finite_sum)$1 / sqrt(ns_bQ n)) + abs(fstcart v$2 / sqrt(ns_bQ n)) +
    abs(fstcart v$3 / ns_bQ n rpow ns_dexp h) + abs(--(drop(sndcart v)) / ns_bQ n)` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `norm(vector[fstcart(v:real^(3,1)finite_sum)$1 / sqrt(ns_bQ n); fstcart v$2 / sqrt(ns_bQ n);
                  fstcart v$3 / ns_bQ n rpow ns_dexp h]:real^3) +
      norm(lift(--(drop(sndcart v)) / ns_bQ n))` THEN
    REWRITE_TAC[NORM_PASTECART_LE] THEN REWRITE_TAC[NORM_LIFT] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= x1 + x2 + x3 ==> a + b <= x1 + x2 + x3 + b`) THEN
    W(MP_TAC o PART_MATCH lhand NORM_LE_L1 o lhand o snd) THEN
    REWRITE_TAC[DIMINDEX_3; SUM_3; VECTOR_3];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NEG] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN REWRITE_TAC[real_div] THEN
  SUBGOAL_THEN `abs(fstcart(v:real^(3,1)finite_sum)$1) * inv(sqrt(ns_bQ n)) <= norm v * inv(ns_bQ n) /\
                abs(fstcart v$2) * inv(sqrt(ns_bQ n)) <= norm v * inv(ns_bQ n) /\
                abs(fstcart v$3) * inv(ns_bQ n rpow ns_dexp h) <= norm v * inv(ns_bQ n) /\
                abs(drop(sndcart v)) * inv(ns_bQ n) <= norm v * inv(ns_bQ n)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS; REAL_LE_REFL] THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; SQRT_POS_LE; REAL_LT_IMP_LE; RPOW_POS_LE];
    REAL_ARITH_TAC]);;

(* Jets of zeta_n: smooth, all first partials bounded by 4 / Q, no higher.   *)
let NS_PF_SB_ZETA_SMOOTH = prove
 (`!h n s. open s ==> smooth_map_on s (ns_pf_sb_zeta h n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_SB_ZETA_EQ] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; ETA_AX] THEN
  MATCH_MP_TAC NS_PF_SB_PH_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[NS_PF_SB_ZLIN_LINEAR]);;

let NS_PF_SB_ZETA_JETS = prove
 (`!h n l z. &0 < h /\ h < &1 / &2 /\ ~(l = [])
             ==> norm(iterated_partial l (ns_pf_sb_zeta h n) z) <= &4 * inv(ns_bQ n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_SB_ZETA_EQ] THEN
  MATCH_MP_TAC NS_PF_SB_AFFINE_JETS THEN
  ASM_SIMP_TAC[NS_PF_SB_ZLIN_LINEAR; NS_PF_SB_ZLIN_NORM; ETA_AX] THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_SB_BQ_SCALES) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

print_string "NS_PF_SB_F15B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f16: jets of the chart point map cpt_n on annuli of the scaled   *)
(* coordinates: all partials of order >= 1 are O(6^clev) = O(Q^(-3)).        *)
(* ========================================================================= *)

let NS_PF_SB_JPOW_VNORM = prove
 (`!i. norm(ns_Jpow i ns_vr) <= &2 * &6 pow i /\ norm(ns_Jpow i ns_vt) <= &2 * &6 pow i`,
  GEN_TAC THEN
  MP_TAC NS_PF_SB_PH_BG THEN STRIP_TAC THEN
  MP_TAC(SPECL [`i:num`; `ns_vr`; `&1`] NS_PF_SB_PH_JPOW_BOUND) THEN
  MP_TAC(SPECL [`i:num`; `ns_vt`; `&1`] NS_PF_SB_PH_JPOW_BOUND) THEN
  REWRITE_TAC[ns_vr; ns_vt; VECTOR_2] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < b /\ b < &1 ==> abs b <= &1 /\ abs(--b) <= &1`; REAL_ABS_NUM; REAL_LE_REFL] THEN
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH lhand NORM_LE_L1 o lhand o snd) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_SB_SIX_CLEV = prove
 (`!h n. &0 < h /\ h < &1 / &100 /\ 4 <= n
         ==> &6 pow (ns_clev h n) <= (&1 + &6 pow (@i:num. F)) * ns_bQ n rpow (-- &3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_bQ n <= &1` ASSUME_TAC THENL [REWRITE_TAC[NS_PF_CLASSES_BQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bQ n rpow (-- &3)` ASSUME_TAC THENL
   [REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_1_LE THEN
    ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &6 pow (@i:num. F)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_clev] THEN
  MP_TAC(SPECL [`h:real`; `n - 2`] NS_PF_CLASSES_ILEV_CASES) THEN STRIP_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `(&1 + &6 pow (@i:num. F)) * &1` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]] THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_CLASSES_TG_LEVEL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC NS_PF_CLASSES_RHOG THEN STRIP_TAC THEN
  ABBREV_TAC `t = ns_Tg pow ns_ilev h (n - 2)` THEN
  SUBGOAL_THEN `&6 pow ns_ilev h (n - 2) <= t pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[GSYM REAL_POW_MUL; REAL_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM REAL_POW_POW] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN
    TRANS_TAC REAL_LE_TRANS `&5 * &5` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `t pow 2 <= ns_bQ n rpow (-- &3)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(ns_bQ n rpow (--(&1 + h))) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `ns_bQ n rpow (-- &3)` THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_SB_F16_LOADED\n";;

(* cpt_n as r-power terms times constant vectors plus an affine map.         *)
let ns_pf_sb_clin = new_definition
 `ns_pf_sb_clin h n (w:real^(3,1)finite_sum) =
    pastecart (vector[&0; fstcart w$3; drop(sndcart w)]:real^3)
              (--(ns_bQ n * drop(sndcart w)) % ns_Jpow (ns_clev h n) ns_vt):real^(3,2)finite_sum`;;

let NS_PF_SB_CLIN_LINEAR = prove
 (`!h n. linear (ns_pf_sb_clin h n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[linear; ns_pf_sb_clin] THEN
  REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
  REWRITE_TAC[FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL; DROP_ADD; DROP_CMUL] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; DIMINDEX_2; FORALL_3; FORALL_2; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; VECTOR_NEG_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_SB_CLIN_NORM = prove
 (`!h n v. norm(ns_pf_sb_clin h n v) <= (&2 + &2 * &6 pow (ns_clev h n)) * norm v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_sb_clin] THEN
  SUBGOAL_THEN `abs(fstcart(v:real^(3,1)finite_sum)$3) <= norm v /\ abs(drop(sndcart v)) <= norm v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NORM_1; NORM_SNDCART] THEN
    TRANS_TAC REAL_LE_TRANS `norm(fstcart(v:real^(3,1)finite_sum))` THEN
    REWRITE_TAC[NORM_FSTCART; COMPONENT_LE_NORM];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm(vector[&0; fstcart(v:real^(3,1)finite_sum)$3; drop(sndcart v)]:real^3) +
    norm(--(ns_bQ n * drop(sndcart v)) % ns_Jpow (ns_clev h n) ns_vt)` THEN
  REWRITE_TAC[NORM_PASTECART_LE] THEN
  SUBGOAL_THEN `norm(vector[&0; fstcart(v:real^(3,1)finite_sum)$3; drop(sndcart v)]:real^3) <=
                &2 * norm v` ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH lhand NORM_LE_L1 o lhand o snd) THEN
    REWRITE_TAC[DIMINDEX_3; SUM_3; VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(--(ns_bQ n * drop(sndcart(v:real^(3,1)finite_sum))) % ns_Jpow (ns_clev h n) ns_vt) <=
                (&2 * &6 pow (ns_clev h n)) * norm v` ASSUME_TAC THENL
   [REWRITE_TAC[NORM_MUL; REAL_ABS_NEG; REAL_ABS_MUL] THEN
    MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_bQ n <= &1` ASSUME_TAC THENL [REWRITE_TAC[NS_PF_CLASSES_BQ]; ALL_TAC] THEN
    MP_TAC(SPEC `ns_clev h n` NS_PF_SB_JPOW_VNORM) THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * c:real = (a * b) * c`] THEN
    TRANS_TAC REAL_LE_TRANS `(&1 * norm(v:real^(3,1)finite_sum)) * (&2 * &6 pow ns_clev h n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_SB_CPT_EQ = prove
 (`!h n. ns_pf_sb_cpt h n =
         (\w. (drop(lift(ns_rr2 w rpow (&1 / &2))) % pastecart (basis 1:real^3) (vec 0:real^2) +
               drop(lift(ns_rr2 w rpow (ns_dr h / &2))) %
                 pastecart (vec 0:real^3) (sqrt(ns_bQ n) rpow ns_dr h % ns_Jpow (ns_clev h n) ns_vr)) +
              (ns_pf_sb_clin h n w + pastecart (vec 0:real^3) (ns_Jpow (ns_clev h n) ns_vt)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:real^(3,1)finite_sum` THEN
  REWRITE_TAC[ns_pf_sb_cpt; ns_pf_sb_clin; LIFT_DROP] THEN
  REWRITE_TAC[GSYM PASTECART_CMUL; PASTECART_ADD; PASTECART_INJ] THEN
  SUBGOAL_THEN `&0 <= ns_rr2 (w:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_SB_RR2_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_SQRT] THEN CONJ_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                VEC_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_SB_PH_JPOW_ADD; NS_PF_SB_PH_JPOW_CMUL; VECTOR_MUL_RZERO; VECTOR_ADD_LID] THEN
  SUBGOAL_THEN `(sqrt(ns_bQ n) * sqrt(ns_rr2 (w:real^(3,1)finite_sum))) rpow ns_dr h =
                ns_rr2 w rpow (ns_dr h / &2) * sqrt(ns_bQ n) rpow ns_dr h` SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_MUL] THEN ASM_SIMP_TAC[GSYM RPOW_SQRT; RPOW_RPOW] THEN
    REWRITE_TAC[REAL_ARITH `&1 / &2 * d = d / &2`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC] THEN VECTOR_ARITH_TAC);;

print_string "NS_PF_SB_F16B_LOADED\n";;

let NS_PF_SB_CPT_SMOOTH = prove
 (`!h n s. open s /\ (!w:real^(3,1)finite_sum. w IN s ==> &0 < ns_rr2 w)
           ==> smooth_map_on s (ns_pf_sb_cpt h n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_SB_CPT_EQ] THEN
  SUBGOAL_THEN `!e. smooth_map_on s (\w:real^(3,1)finite_sum. lift(ns_rr2 w rpow e))` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `\w:real^(3,1)finite_sum. lift(ns_rr2 w)`; `e:real`]
           SMOOTH_MAP_ON_LIFT_RPOW) THEN
    ASM_SIMP_TAC[LIFT_DROP; NS_PF_SB_RR2_SMOOTH_ON];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  TRY(MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN NO_TAC) THEN
  REWRITE_TAC[SMOOTH_MAP_ON_CONST; ETA_AX] THEN
  MATCH_MP_TAC NS_PF_SB_PH_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[NS_PF_SB_CLIN_LINEAR]);;

let NS_PF_SB_ITER_SCALE_VEC = prove
 (`!l s (f:real^M->real^1) (a:real^N) y.
     open s /\ smooth_map_on s f /\ y IN s
     ==> norm(iterated_partial l (\x. drop(f x) % a) y) <= norm(iterated_partial l f y) * norm a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `f:real^M->real^1`; `\v:real^1. drop v % (a:real^N)`]
         NS_PF_SB_ITER_LINEAR_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:real^M`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NORM_MUL; GSYM NORM_1; REAL_LE_REFL]);;

(* Jets of cpt_n on an annulus R1 < r^2 < R2 of the scaled coordinates.      *)
let NS_PF_SB_CPT_JETS = prove
 (`!h R1 R2 m. &0 < h /\ h < &1 / &100 /\ &0 < R1 /\ R1 < R2
     ==> ?C. &0 <= C /\
             !n l w. 4 <= n /\ ALL (\i. 1 <= i /\ i <= dimindex(:(3,1)finite_sum)) l /\
                     ~(l = []) /\ LENGTH l <= m /\ R1 < ns_rr2 w /\ ns_rr2 w < R2
                     ==> norm(iterated_partial l (ns_pf_sb_cpt h n) w) <= C * ns_bQ n rpow (-- &3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&1 / &2`; `R1:real`; `R2:real`; `m:num`] NS_PF_SB_RR2_RPOW_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `J1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`ns_dr h / &2`; `R1:real`; `R2:real`; `m:num`] NS_PF_SB_RR2_RPOW_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `J2:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `K6 = &1 + &6 pow (@i:num. F)` THEN
  SUBGOAL_THEN `&1 <= K6` ASSUME_TAC THENL
   [EXPAND_TAC "K6" THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 <= &1 + x`) THEN
    MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `J1 + &2 + (&2 * J2 + &2) * K6` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&0 <= (&2 * J2 + &2) * K6` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `l:num list`; `w:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  ABBREV_TAC `s = {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2}` THEN
  SUBGOAL_THEN `open (s:real^(3,1)finite_sum->bool) /\ w IN s /\ (!x. x IN s ==> &0 < ns_rr2 x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[NS_PF_SB_OPEN_ANNULUS; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. smooth_map_on s (\w:real^(3,1)finite_sum. lift(ns_rr2 w rpow e))` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `\w:real^(3,1)finite_sum. lift(ns_rr2 w)`; `e:real`]
           SMOOTH_MAP_ON_LIFT_RPOW) THEN
    ASM_SIMP_TAC[LIFT_DROP; NS_PF_SB_RR2_SMOOTH_ON];
    ALL_TAC] THEN
  ABBREV_TAC `a1 = pastecart (basis 1:real^3) (vec 0:real^2)` THEN
  ABBREV_TAC `a2 = pastecart (vec 0:real^3) (sqrt(ns_bQ n) rpow ns_dr h % ns_Jpow (ns_clev h n) ns_vr)` THEN
  ABBREV_TAC `a0 = pastecart (vec 0:real^3) (ns_Jpow (ns_clev h n) ns_vt)` THEN
  REWRITE_TAC[NS_PF_SB_CPT_EQ] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `smooth_map_on s (\w:real^(3,1)finite_sum. drop(lift(ns_rr2 w rpow (&1 / &2))) % (a1:real^(3,2)finite_sum)) /\
    smooth_map_on s (\w:real^(3,1)finite_sum. drop(lift(ns_rr2 w rpow (ns_dr h / &2))) % (a2:real^(3,2)finite_sum)) /\
    smooth_map_on s (\w:real^(3,1)finite_sum. ns_pf_sb_clin h n w + (a0:real^(3,2)finite_sum))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST];
      MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST];
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; ETA_AX] THEN
      MATCH_MP_TAC NS_PF_SB_PH_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[NS_PF_SB_CLIN_LINEAR]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^(3,1)finite_sum->bool`;
                 `\w:real^(3,1)finite_sum. drop(lift(ns_rr2 w rpow (&1 / &2))) % (a1:real^(3,2)finite_sum) +
                                           drop(lift(ns_rr2 w rpow (ns_dr h / &2))) % (a2:real^(3,2)finite_sum)`;
                 `\w:real^(3,1)finite_sum. ns_pf_sb_clin h n w + (a0:real^(3,2)finite_sum)`] NS_JET_ITERATED_PARTIAL_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `w:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^(3,1)finite_sum->bool`;
                 `\w:real^(3,1)finite_sum. drop(lift(ns_rr2 w rpow (&1 / &2))) % (a1:real^(3,2)finite_sum)`;
                 `\w:real^(3,1)finite_sum. drop(lift(ns_rr2 w rpow (ns_dr h / &2))) % (a2:real^(3,2)finite_sum)`]
         NS_JET_ITERATED_PARTIAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:real^(3,1)finite_sum`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `iterated_partial l (\w:real^(3,1)finite_sum. ns_pf_sb_clin h n w + (a0:real^(3,2)finite_sum)) w =
                iterated_partial l (ns_pf_sb_clin h n) w` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_AFFINE_ITER THEN ASM_REWRITE_TAC[NS_PF_SB_CLIN_LINEAR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^(3,1)finite_sum->bool`;
                 `\w:real^(3,1)finite_sum. lift(ns_rr2 w rpow (&1 / &2))`; `a1:real^(3,2)finite_sum`;
                 `w:real^(3,1)finite_sum`] NS_PF_SB_ITER_SCALE_VEC) THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^(3,1)finite_sum->bool`;
                 `\w:real^(3,1)finite_sum. lift(ns_rr2 w rpow (ns_dr h / &2))`; `a2:real^(3,2)finite_sum`;
                 `w:real^(3,1)finite_sum`] NS_PF_SB_ITER_SCALE_VEC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`ns_pf_sb_clin h n`; `&2 + &2 * &6 pow (ns_clev h n)`; `l:num list`;
                 `w:real^(3,1)finite_sum`] NS_PF_SB_LINEAR_JETS) THEN
  ASM_REWRITE_TAC[NS_PF_SB_CLIN_LINEAR; NS_PF_SB_CLIN_NORM] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &2 + &2 * x`) THEN
    MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `w:real^(3,1)finite_sum`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `w:real^(3,1)finite_sum`]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `norm(a1:real^(3,2)finite_sum) <= &1` ASSUME_TAC THENL
   [EXPAND_TAC "a1" THEN TRANS_TAC REAL_LE_TRANS `norm(basis 1:real^3) + norm(vec 0:real^2)` THEN
    REWRITE_TAC[NORM_PASTECART_LE; NORM_0; REAL_ADD_RID; NS_PF_SB_NORM_BASIS_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC `ns_clev h n` NS_PF_SB_JPOW_VNORM) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_SB_SIX_CLEV) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_bQ n <= &1` ASSUME_TAC THENL [REWRITE_TAC[NS_PF_CLASSES_BQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bQ n rpow (-- &3)` ASSUME_TAC THENL
   [REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_1_LE THEN
    ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(a2:real^(3,2)finite_sum) <= &2 * &6 pow ns_clev h n` ASSUME_TAC THENL
   [EXPAND_TAC "a2" THEN
    TRANS_TAC REAL_LE_TRANS
     `norm(vec 0:real^3) + norm(sqrt(ns_bQ n) rpow ns_dr h % ns_Jpow (ns_clev h n) ns_vr)` THEN
    REWRITE_TAC[NORM_PASTECART_LE; NORM_0; REAL_ADD_LID; NORM_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
    SUBGOAL_THEN `&0 <= sqrt(ns_bQ n) /\ sqrt(ns_bQ n) <= &1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE] THEN GEN_REWRITE_TAC RAND_CONV [GSYM SQRT_1] THEN
      MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `h:real` NS_PF_CLASSES_DR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= sqrt(ns_bQ n) rpow ns_dr h` ASSUME_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    MATCH_MP_TAC RPOW_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `j1 = norm(iterated_partial l (\w:real^(3,1)finite_sum. lift(ns_rr2 w rpow (&1 / &2))) w)` THEN
  ABBREV_TAC `j2 = norm(iterated_partial l (\w:real^(3,1)finite_sum. lift(ns_rr2 w rpow (ns_dr h / &2))) w)` THEN
  ABBREV_TAC `sx = &6 pow ns_clev h n` THEN
  ABBREV_TAC `qq = ns_bQ n rpow (-- &3)` THEN
  SUBGOAL_THEN `&0 <= j1 /\ &0 <= j2 /\ &0 <= sx` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j1" THEN EXPAND_TAC "j2" THEN EXPAND_TAC "sx" THEN
    REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(GEN_ALL(NORM_ARITH
   `norm(x:real^N) <= a /\ norm(y:real^N) <= b /\ norm(z:real^N) <= c /\
    a + b + c <= C ==> norm((x + y) + z) <= C`)) THEN
  MAP_EVERY EXISTS_TAC [`j1 * norm(a1:real^(3,2)finite_sum)`;
                        `j2 * norm(a2:real^(3,2)finite_sum)`; `&2 + &2 * sx`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `sx <= K6 * qq /\ &1 <= qq` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sx" THEN EXPAND_TAC "K6" THEN EXPAND_TAC "qq" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `j1 * norm(a1:real^(3,2)finite_sum) <= J1 * qq` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `J1 * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `j2 * norm(a2:real^(3,2)finite_sum) <= J2 * &2 * K6 * qq` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `J2 * (&2 * sx)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 + &2 * sx <= &2 * qq + &2 * K6 * qq` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`sx <= K6 * qq`; `&1 <= qq`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`j1 * norm(a1:real^(3,2)finite_sum) <= J1 * qq`;
                         `j2 * norm(a2:real^(3,2)finite_sum) <= J2 * &2 * K6 * qq`;
                         `&2 + &2 * sx <= &2 * qq + &2 * K6 * qq`] THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_SB_F16C_LOADED\n";;

(* ========================================================================= *)
(* Fragment f17: band compositions.  Jets of V o cpt_n on annuli of the      *)
(* scaled coordinates lose Q^(-3) per order, jets of W o zeta_n lose Q^(-1) *)
(* per order; together V o lpt_n loses Q^(-4) per order, uniformly in n.    *)
(* ========================================================================= *)

let NS_PF_SB_JET_BOUND_MONO_IMP = prove
 (`!m s (f:real^M->real^N) A B. A <= B ==> ns_jet_bound m s f A ==> ns_jet_bound m s f B`,
  MESON_TAC[NS_JET_BOUND_LE]);;

let NS_PF_SB_OPEN_CPT_PRE = prove
 (`!h n R1 R2 (t:real^(3,2)finite_sum->bool).
     &0 < R1 /\ open t
     ==> open {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2 /\ ns_pf_sb_cpt h n w IN t}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2 /\ ns_pf_sb_cpt h n w IN t} =
                {w | w IN {w | R1 < ns_rr2 w /\ ns_rr2 w < R2} /\ ns_pf_sb_cpt h n w IN t}`
  SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_REWRITE_TAC[NS_PF_SB_OPEN_ANNULUS; ETA_AX] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC NS_PF_SB_CPT_SMOOTH THEN
  REWRITE_TAC[NS_PF_SB_OPEN_ANNULUS; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_PF_SB_BQ_NEGPOW = prove
 (`!n a. &0 <= a ==> &1 <= ns_bQ n rpow (--a)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_1_LE THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_1_LE THEN
  ASM_REWRITE_TAC[NS_PF_CLASSES_BQ] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_SB_BQ_RPOW_POW = prove
 (`!n a m. (ns_bQ n rpow a) pow m = ns_bQ n rpow (a * &m)`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE]);;

let NS_PF_SB_CPT_COMPOSE = prove
 (`!h R1 R2 m. &0 < h /\ h < &1 / &100 /\ &0 < R1 /\ R1 < R2
     ==> ?C. &1 <= C /\
             !n (V:real^(3,2)finite_sum->real^N) A t.
               4 <= n /\ open t /\ smooth_map_on t V /\ &0 <= A /\
               (!l p. ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ LENGTH l <= m /\ p IN t
                      ==> norm(iterated_partial l V p) <= A)
               ==> ns_jet_bound m {w | R1 < ns_rr2 w /\ ns_rr2 w < R2 /\ ns_pf_sb_cpt h n w IN t}
                     (V o ns_pf_sb_cpt h n) (C * A * ns_bQ n rpow (--(&3 * &m)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `m:num` (INST_TYPE [`:(3,1)finite_sum`,`:M`; `:(3,2)finite_sum`,`:K`]
                        NS_PF_SB_PH_JET_COMPOSE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:real`; `R1:real`; `R2:real`; `m:num`] NS_PF_SB_CPT_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Cc:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C0 * (&1 + Cc) pow m` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `V:real^(3,2)finite_sum->real^N`; `A:real`;
                       `t:real^(3,2)finite_sum->bool`] THEN STRIP_TAC THEN
  ABBREV_TAC `s = {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2 /\ ns_pf_sb_cpt h n w IN t}` THEN
  SUBGOAL_THEN `open (s:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC NS_PF_SB_OPEN_CPT_PRE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (ns_pf_sb_cpt h n)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_CPT_SMOOTH THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s:real^(3,1)finite_sum->bool`; `t:real^(3,2)finite_sum->bool`;
                                `ns_pf_sb_cpt h n`; `V:real^(3,2)finite_sum->real^N`; `A:real`;
                                `Cc * ns_bQ n rpow (-- &3)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(x:real^(3,1)finite_sum) IN s` THEN EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM];
      MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(x:real^(3,1)finite_sum) IN s` THEN EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`n:num`; `&3`] NS_PF_SB_BQ_NEGPOW) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `C0 * A * (&1 + Cc * ns_bQ n rpow (-- &3)) pow m` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `&3`] NS_PF_SB_BQ_NEGPOW) THEN REWRITE_TAC[REAL_POS] THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ARITH `--(&3 * x) = -- &3 * x`; GSYM NS_PF_SB_BQ_RPOW_POW] THEN
  ABBREV_TAC `qq = ns_bQ n rpow (-- &3)` THEN
  SUBGOAL_THEN `(&1 + Cc * qq) pow m <= ((&1 + Cc) * qq) pow m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  SUBGOAL_THEN `(C0 * (&1 + Cc) pow m) * A * qq pow m = C0 * A * ((&1 + Cc) pow m * qq pow m)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[GSYM REAL_POW_MUL]);;

print_string "NS_PF_SB_F17_LOADED\n";;

let NS_PF_SB_ZETA_COMPOSE = prove
 (`!h m. &0 < h /\ h < &1 / &2
     ==> ?C. &1 <= C /\
             !n (W:real^(3,1)finite_sum->real^N) A Om U.
               open Om /\ open U /\ smooth_map_on Om W /\ ns_jet_bound m Om W A /\ &0 <= A /\
               (!z. z IN U ==> ns_pf_sb_zeta h n z IN Om)
               ==> ns_jet_bound m U (W o ns_pf_sb_zeta h n) (C * A * ns_bQ n rpow (--(&m)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `m:num` (INST_TYPE [`:(3,1)finite_sum`,`:M`; `:(3,1)finite_sum`,`:K`]
                        NS_PF_SB_PH_JET_COMPOSE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C0 * &5 pow m` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `W:real^(3,1)finite_sum->real^N`; `A:real`;
                       `Om:real^(3,1)finite_sum->bool`; `U:real^(3,1)finite_sum->bool`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`U:real^(3,1)finite_sum->bool`; `Om:real^(3,1)finite_sum->bool`;
                                `ns_pf_sb_zeta h n`; `W:real^(3,1)finite_sum->real^N`; `A:real`;
                                `&4 * inv(ns_bQ n)`]) THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_SB_BQ_SCALES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_ZETA_SMOOTH] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
      UNDISCH_TAC `ns_jet_bound m Om (W:real^(3,1)finite_sum->real^N) A` THEN
      REWRITE_TAC[ns_jet_bound] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_ZETA_JETS THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `C0 * A * (&1 + &4 * inv(ns_bQ n)) pow m` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&1 + &4 * inv(ns_bQ n)) pow m <= &5 pow m * ns_bQ n rpow (--(&m))` ASSUME_TAC THENL
   [REWRITE_TAC[RPOW_NEG; RPOW_POW; GSYM REAL_POW_INV; GSYM REAL_POW_MUL] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + &4 * x`) THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(C0 * &5 pow m) * A * ns_bQ n rpow (--(&m)) = C0 * A * (&5 pow m * ns_bQ n rpow (--(&m)))`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

(* The lifted chart point of band n: V o lpt_n, with constants uniform in n.  *)
let NS_PF_SB_LPT_COMPOSE = prove
 (`!h R1 R2 m. &0 < h /\ h < &1 / &100 /\ &0 < R1 /\ R1 < R2
     ==> ?C. &1 <= C /\
             !n (V:real^(3,2)finite_sum->real^N) A t U.
               4 <= n /\ open t /\ smooth_map_on t V /\ &0 <= A /\
               (!l p. ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ LENGTH l <= m /\ p IN t
                      ==> norm(iterated_partial l V p) <= A) /\
               open U /\
               (!z. z IN U ==> R1 < ns_rr2 (ns_pf_sb_zeta h n z) /\ ns_rr2 (ns_pf_sb_zeta h n z) < R2 /\
                               ns_lpt h n z IN t)
               ==> ns_jet_bound m U (V o ns_lpt h n) (C * A * ns_bQ n rpow (--(&4 * &m)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `R1:real`; `R2:real`; `m:num`]
         (INST_TYPE [`:N`,`:N`] NS_PF_SB_CPT_COMPOSE)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:real`; `m:num`] (INST_TYPE [`:N`,`:N`] NS_PF_SB_ZETA_COMPOSE)) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C2 * C1:real` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `V:real^(3,2)finite_sum->real^N`; `A:real`;
                       `t:real^(3,2)finite_sum->bool`; `U:real^(3,1)finite_sum->bool`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `V:real^(3,2)finite_sum->real^N`; `A:real`;
                                `t:real^(3,2)finite_sum->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `Om = {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2 /\ ns_pf_sb_cpt h n w IN t}` THEN
  SUBGOAL_THEN `open (Om:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Om" THEN MATCH_MP_TAC NS_PF_SB_OPEN_CPT_PRE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on Om ((V:real^(3,2)finite_sum->real^N) o ns_pf_sb_cpt h n)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `t:real^(3,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "Om" THEN SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_SB_CPT_SMOOTH THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "Om" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `(V:real^(3,2)finite_sum->real^N) o ns_pf_sb_cpt h n`;
                                `C1 * A * ns_bQ n rpow (--(&3 * &m))`;
                                `Om:real^(3,1)finite_sum->bool`; `U:real^(3,1)finite_sum->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY ASM_REAL_ARITH_TAC THEN
      MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[NS_PF_CLASSES_BQ] THEN
      MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN REAL_ARITH_TAC;
      EXPAND_TAC "Om" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
      ASM_REWRITE_TAC[NS_PF_SB_LPT_CPT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `((V:real^(3,2)finite_sum->real^N) o ns_pf_sb_cpt h n) o ns_pf_sb_zeta h n = V o ns_lpt h n`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; NS_PF_SB_LPT_CPT]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SB_JET_BOUND_MONO_IMP THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= y`) THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_bQ n rpow (--(&4 * &m)) = ns_bQ n rpow (--(&3 * &m)) * ns_bQ n rpow (--(&m))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_SB_F17B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f18: from band scales to the physical q: Q_n^g <= C q^g for the *)
(* covering band, S_n <= 4 (1 + |log q|)^2; the generic physical jet bound   *)
(* of a field read in band charts from a mean class (local compatibility    *)
(* with band views, zero on the axis).                                       *)
(* ========================================================================= *)

let NS_PF_SB_BQ_VS_Q = prove
 (`!n q g. &0 < q /\ ns_bQ n / &2 <= q /\ q < ns_bQ n
           ==> ns_bQ n rpow g <= (&1 + &2 rpow g) * q rpow g`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= q rpow g /\ &0 <= &2 rpow g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= g` THENL
   [TRANS_TAC REAL_LE_TRANS `(&2 * q) rpow g` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[RPOW_MUL; REAL_ADD_RDISTRIB] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `q rpow g` THEN CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x <= x + y`) THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ns_bQ n rpow g = inv(ns_bQ n rpow (--g)) /\ q rpow g = inv(q rpow (--g))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[GSYM RPOW_NEG; REAL_NEG_NEG]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_SB_BS_QLOG = prove
 (`!n q. &0 < q /\ q < ns_bQ n ==> ns_bS n <= &4 * (&1 + abs(log q)) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&n * log(&2) <= --(log q)` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x < y ==> x <= y`) THEN
    SUBGOAL_THEN `log q < log(ns_bQ n)` MP_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LT_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_bQ] THEN SIMP_TAC[LOG_INV; REAL_POW_LT; REAL_OF_NUM_LT; ARITH; LOG_POW] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC NS_PF_CLASSES_LOG2 THEN DISCH_TAC THEN
  SUBGOAL_THEN `&n <= &2 * (&1 + abs(log q))` ASSUME_TAC THENL
   [SUBGOAL_THEN `&n * (&1 / &2) <= &n * log(&2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    UNDISCH_TAC `&n * log(&2) <= --(log q)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_bS] THEN
  SUBGOAL_THEN `&4 * (&1 + abs(log q)) pow 2 = (&2 * (&1 + abs(log q))) pow 2` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS]);;

print_string "NS_PF_SB_F18_LOADED\n";;

let NS_PF_SB_OPEN_RR2_POS = prove
 (`open {w:real^(3,1)finite_sum | &0 < ns_rr2 w}`,
  SUBGOAL_THEN `{w:real^(3,1)finite_sum | &0 < ns_rr2 w} =
                {w | (\w. lift(ns_rr2 w)) w IN {y:real^1 | y$1 > &0}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN
  X_GEN_TAC `x:real^(3,1)finite_sum` THEN MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_PF_SB_RR2_SMOOTH_ON]);;

let NS_PF_SB_LPT_SMOOTH_ON = prove
 (`!h n (U:real^(3,1)finite_sum->bool).
     open U /\ (!z. z IN U ==> &0 < ns_rr2 z) ==> smooth_map_on U (ns_lpt h n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_lpt h n = ns_pf_sb_cpt h n o ns_pf_sb_zeta h n` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; NS_PF_SB_LPT_CPT]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{w:real^(3,1)finite_sum | &0 < ns_rr2 w}` THEN
  ASM_SIMP_TAC[NS_PF_SB_OPEN_RR2_POS; NS_PF_SB_ZETA_SMOOTH] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; NS_PF_SB_RR2_ZETA] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[NS_PF_LABELS_BQ_POS];
    MATCH_MP_TAC NS_PF_SB_CPT_SMOOTH THEN REWRITE_TAC[NS_PF_SB_OPEN_RR2_POS; IN_ELIM_THM]]);;

(* The band neighbourhood of a physical point in the shell window.          *)
let ns_pf_sb_bnbhd = new_definition
 `ns_pf_sb_bnbhd h n R1 R2 =
    {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_bQ n / &4 < ns_qq h z /\
                              ns_qq h z < &4 * ns_bQ n /\
                              R1 * ns_bQ n < ns_rr2 z /\ ns_rr2 z < R2 * ns_bQ n}`;;

let NS_PF_SB_BNBHD = prove
 (`!h n R1 R2. &0 < h /\ h < &1 / &2 /\ &0 < R1
     ==> open (ns_pf_sb_bnbhd h n R1 R2) /\
         !z. z IN ns_pf_sb_bnbhd h n R1 R2
             ==> &0 < ns_rr2 z /\ R1 < ns_rr2 (ns_pf_sb_zeta h n z) /\
                 ns_rr2 (ns_pf_sb_zeta h n z) < R2 /\ ns_lpt h n z IN ns_ldom h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ns_pf_sb_bnbhd h n R1 R2 =
      {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_bQ n / &4 < ns_qq h z /\ ns_qq h z < &4 * ns_bQ n}
      INTER {w | R1 * ns_bQ n < ns_rr2 w /\ ns_rr2 w < R2 * ns_bQ n}`
    SUBST1_TAC THENL
     [REWRITE_TAC[ns_pf_sb_bnbhd; EXTENSION; IN_INTER; IN_ELIM_THM; CONJ_ASSOC]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_QBAND; NS_PF_SB_OPEN_ANNULUS];
    ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN REWRITE_TAC[ns_pf_sb_bnbhd; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_rr2 (z:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `R1 * ns_bQ n` THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[NS_PF_SB_RR2_ZETA] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ] THEN
  REWRITE_TAC[NS_PF_SB_LPT_LPT2] THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `z:real^(3,1)finite_sum`; `ns_yph h (ns_mer z)`] NS_PF_SB_LPT2_LDOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_SB_F18B_LOADED\n";;

(* A field compatible with the band views of a mean class vanishes where     *)
(* X < Xa or X > Xb (on the axis by assumption).                             *)
let NS_PF_SB_MEAN_VANISH = prove
 (`!(c:ns69ctx) n0 a alpha (f:num->real^(3,2)finite_sum->real^N) (Fd:real^(3,1)finite_sum->real^N) z.
     ns69_fixed c /\ ns_mcls c n0 alpha f /\
     (!n z. n0 <= n /\ drop(sndcart z) < &1 /\ &0 < ns_rr2 z /\
            ns_bQ n / &4 < ns_qq (ns69_h c) z /\ ns_qq (ns69_h c) z < &4 * ns_bQ n
            ==> Fd z = ns_bQ n rpow (--a) % f n (ns_lpt (ns69_h c) n z)) /\
     (!z. drop(sndcart z) < &1 /\ ns_rr2 z = &0 ==> Fd z = vec 0) /\
     z IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2) /\
     (ns_XX (ns69_h c) z <= ns69_Xa c \/ ns69_Xb c <= ns_XX (ns69_h c) z)
     ==> Fd z = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  UNDISCH_TAC `(z:real^(3,1)finite_sum) IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2)` THEN
  REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN STRIP_TAC THEN
  (ASM_CASES_TAC `ns_rr2 (z:real^(3,1)finite_sum) = &0` THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `&0 < ns_rr2 (z:real^(3,1)finite_sum)` ASSUME_TAC THENL
    [MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_SB_RR2_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   MP_TAC(SPECL [`ns69_h c`; `n0:num`; `z:real^(3,1)finite_sum`] NS_PF_SB_COVER) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
   MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `z:real^(3,1)finite_sum`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
   REWRITE_TAC[VECTOR_MUL_EQ_0] THEN DISJ2_TAC THEN
   UNDISCH_TAC `ns_mcls c n0 alpha (f:num->real^(3,2)finite_sum->real^N)` THEN
   REWRITE_TAC[ns_mcls] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
   REWRITE_TAC[NS_PF_SB_LPT_LPT2] THEN
   MP_TAC(SPECL [`ns69_h c`; `n:num`; `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`]
          NS_PF_SB_LPT2_LDOM) THEN
   MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`]
          NS_PF_SB_LPT2_CSHELL) THEN
   ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC));;

print_string "NS_PF_SB_F18C_LOADED\n";;


(* Physical jet bounds of a field read in band charts from a mean class.     *)
let NS_PF_SB_MEAN_PHYS = prove
 (`!(c:ns69ctx) n0 a alpha (f:num->real^(3,2)finite_sum->real^N) (Fd:real^(3,1)finite_sum->real^N) m.
     ns69_fixed c /\ 4 <= n0 /\ ns_mcls c n0 alpha f /\
     (!n z. n0 <= n /\ drop(sndcart z) < &1 /\ &0 < ns_rr2 z /\
            ns_bQ n / &4 < ns_qq (ns69_h c) z /\ ns_qq (ns69_h c) z < &4 * ns_bQ n
            ==> Fd z = ns_bQ n rpow (--a) % f n (ns_lpt (ns69_h c) n z)) /\
     (!z. drop(sndcart z) < &1 /\ ns_rr2 z = &0 ==> Fd z = vec 0)
     ==> ?C b. !l z. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= m /\
                     z IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2)
                     ==> norm(iterated_partial l Fd z) <=
                         C * ns_qlog (ns69_h c) z pow b *
                         ns_qq (ns69_h c) z rpow (ns69_h c * alpha - a - &4 * &m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `f:num->real^(3,2)finite_sum->real^N`]
         NS_PF_SB_MCLS_JETS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `b0:num` STRIP_ASSUME_TAC) o SPEC `m:num`) THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c / &2`; `&2 * ns69_Xb c + &1`; `m:num`]
         (INST_TYPE [`:N`,`:N`] NS_PF_SB_LPT_COMPOSE)) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `C1:real` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC `gam = ns69_h c * alpha - a - &4 * &m` THEN
  SUBGOAL_THEN `&0 <= &2 rpow gam` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`C1 * C0 * (&1 + &2 rpow gam) * &4 pow b0`; `2 * b0`] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1 /\ ns_qq (ns69_h c) z < ns_bQ n0 / &2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(z:real^(3,1)finite_sum) IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2)` THEN
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C1 * C0 * (&1 + &2 rpow gam) * &4 pow b0` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (C1 * C0 * (&1 + &2 rpow gam) * &4 pow b0) * ns_qlog (ns69_h c) z pow (2 * b0) *
                       ns_qq (ns69_h c) z rpow gam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_qlog] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_XX (ns69_h c) z < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) z \/
                (ns69_Xa c <= ns_XX (ns69_h c) z /\ ns_XX (ns69_h c) z <= ns69_Xb c)` MP_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL [`l:num list`;
                   `{y:real^(3,1)finite_sum | y IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2) /\
                                              ns_XX (ns69_h c) y < ns69_Xa c}`;
                   `Fd:real^(3,1)finite_sum->real^N`; `z:real^(3,1)finite_sum`] NS_PF_SB_ITER_ZERO_OPEN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XLT; IN_ELIM_THM] THEN X_GEN_TAC `y:real^(3,1)finite_sum` THEN
      STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_MEAN_VANISH THEN
      MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `n0:num`; `a:real`; `alpha:real`;
                            `f:num->real^(3,2)finite_sum->real^N`] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[NORM_0]];
    MP_TAC(ISPECL [`l:num list`;
                   `{y:real^(3,1)finite_sum | y IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2) /\
                                              ns69_Xb c < ns_XX (ns69_h c) y}`;
                   `Fd:real^(3,1)finite_sum->real^N`; `z:real^(3,1)finite_sum`] NS_PF_SB_ITER_ZERO_OPEN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XGT; IN_ELIM_THM] THEN X_GEN_TAC `y:real^(3,1)finite_sum` THEN
      STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_MEAN_VANISH THEN
      MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `n0:num`; `a:real`; `alpha:real`;
                            `f:num->real^(3,2)finite_sum->real^N`] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[NORM_0]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `n0:num`; `z:real^(3,1)finite_sum`] NS_PF_SB_COVER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  ABBREV_TAC `U = ns_pf_sb_bnbhd (ns69_h c) n (ns69_Xa c / &2) (&2 * ns69_Xb c + &1)` THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`; `ns69_Xa c / &2`; `&2 * ns69_Xb c + &1`] NS_PF_SB_BNBHD) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN U` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[ns_pf_sb_bnbhd; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns69_Xa c <= ns_XX (ns69_h c) z` THEN UNDISCH_TAC `ns_XX (ns69_h c) z <= ns69_Xb c` THEN
    REWRITE_TAC[ns_XX] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ; REAL_LT_MUL; REAL_OF_NUM_LT;
                                         ARITH] THEN
    MAP_EVERY UNDISCH_TAC [`ns_bQ n / &2 <= ns_qq (ns69_h c) z`; `ns_qq (ns69_h c) z < ns_bQ n`;
                           `&0 < ns_bQ n`; `&0 < ns69_Xa c`; `ns69_Xa c < ns69_Xb c`] THEN
    REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `ns69_Xa c * ns_bQ n` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `ns69_Xa c * (&2 * ns_qq (ns69_h c) z)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `ns69_Xb c * (&2 * ns_qq (ns69_h c) z)` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ns69_Xb c * (&2 * ns_qq (ns69_h c) z) < (&2 * ns69_Xb c) * ns_bQ n` MP_TAC THENL
       [REWRITE_TAC[REAL_ARITH `x * (&2 * y) = (&2 * x) * y`] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
        ASM_REAL_ARITH_TAC;
        MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN U ==> (Fd:real^(3,1)finite_sum->real^N) y =
                               ns_bQ n rpow (--a) % (f n o ns_lpt (ns69_h c) n) y` ASSUME_TAC THENL
   [X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(y:real^(3,1)finite_sum) IN U` THEN EXPAND_TAC "U" THEN
    REWRITE_TAC[ns_pf_sb_bnbhd; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c)) /\ smooth_map_on (ns_ldom (ns69_h c)) ((f:num->real^(3,2)finite_sum->real^N) n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ns_mcls c n0 alpha (f:num->real^(3,2)finite_sum->real^N)` THEN
    REWRITE_TAC[ns_mcls] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on U ((f:num->real^(3,2)finite_sum->real^N) n o ns_lpt (ns69_h c) n)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_SB_LPT_SMOOTH_ON THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `U:real^(3,1)finite_sum->bool`; `Fd:real^(3,1)finite_sum->real^N`;
                 `\y. ns_bQ n rpow (--a) % ((f:num->real^(3,2)finite_sum->real^N) n o ns_lpt (ns69_h c) n) y`;
                 `z:real^(3,1)finite_sum`] NS_JET_ITERATED_PARTIAL_LOCAL_AT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`l:num list`; `U:real^(3,1)finite_sum->bool`; `ns_bQ n rpow (--a)`;
                 `(f:num->real^(3,2)finite_sum->real^N) n o ns_lpt (ns69_h c) n`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th -> is_forall(concl th) &&
     (try fst(dest_var(fst(dest_forall(concl th)))) = "n" with _ -> false) &&
     can (find_term (fun t -> try fst(dest_const t) = "ns_jet_bound" with _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(f:num->real^(3,2)finite_sum->real^N) n`;
                                `C0 * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b0`;
                                `ns_ldom (ns69_h c)`; `U:real^(3,1)finite_sum->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THENL
       [MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2]];
      UNDISCH_TAC `!n. n0 <= n
                       ==> ns_jet_bound m (ns_ldom (ns69_h c)) ((f:num->real^(3,2)finite_sum->real^N) n)
                             (C0 * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b0)` THEN
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[ns_jet_bound] THEN MESON_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; NS_PF_SB_DIMINDEX_31] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_bQ n rpow (--a)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  TRANS_TAC REAL_LE_TRANS
   `ns_bQ n rpow (--a) * C1 * (C0 * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b0) *
    ns_bQ n rpow (--(&4 * &m))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bQ n rpow (--a) * ns_beps (ns69_h c) n rpow alpha * ns_bQ n rpow (--(&4 * &m)) =
                ns_bQ n rpow gam` ASSUME_TAC THENL
   [EXPAND_TAC "gam" THEN REWRITE_TAC[ns_beps] THEN
    MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN
    SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE; GSYM RPOW_ADD] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `ns_qq (ns69_h c) z`; `gam:real`] NS_PF_SB_BQ_VS_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `ns_qq (ns69_h c) z`] NS_PF_SB_BS_QLOG) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_bS n pow b0 <= &4 pow b0 * ns_qlog (ns69_h c) z pow (2 * b0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_POW; GSYM REAL_POW_MUL; ns_qlog] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REWRITE_TAC[ns_bS; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_bS n pow b0 /\ &0 <= ns_bQ n rpow gam` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2];
                    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bQ n rpow (--a) * C1 * (C0 * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b0) *
                ns_bQ n rpow (--(&4 * &m)) =
                (C1 * C0) * ns_bS n pow b0 * ns_bQ n rpow gam` SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(C1 * C0 * (&1 + &2 rpow gam) * &4 pow b0) * ns_qlog (ns69_h c) z pow (2 * b0) *
                ns_qq (ns69_h c) z rpow gam =
                (C1 * C0) * (&4 pow b0 * ns_qlog (ns69_h c) z pow (2 * b0)) *
                ((&1 + &2 rpow gam) * ns_qq (ns69_h c) z rpow gam)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_SB_F18D_LOADED\n";;

(* Physical restrictions of global lifted fields of a mean class.            *)
let NS_PF_SB_RESTRICT_PHYS = prove
 (`!(c:ns69ctx) n0 a alpha (G:real^(3,2)finite_sum->real^N) m.
     ns69_fixed c /\ 4 <= n0 /\ ns_Mcls c n0 a alpha G /\
     (!p. (fstcart p)$1 = &0 ==> G p = vec 0)
     ==> ?C b. !l z. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= m /\
                     z IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2)
                     ==> norm(iterated_partial l (ns_restrict (ns69_h c) G) z) <=
                         C * ns_qlog (ns69_h c) z pow b *
                         ns_qq (ns69_h c) z rpow (ns69_h c * alpha - a - &4 * &m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_MEAN_PHYS THEN
  EXISTS_TAC `\n. ns_view (ns69_h c) n a (G:real^(3,2)finite_sum->real^N)` THEN
  UNDISCH_TAC `ns_Mcls c n0 a alpha (G:real^(3,2)finite_sum->real^N)` THEN
  REWRITE_TAC[ns_Mcls] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[NS_PF_SB_LPT_LPT2; NS_PF_SB_VIEW_LPT2; ns_restrict; VECTOR_MUL_ASSOC] THEN
    MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_ADD_LINV; RPOW_0; VECTOR_MUL_LID];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_restrict] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; ns_mer; VECTOR_3; SQRT_0]]);;

print_string "NS_PF_SB_F18E_LOADED\n";;

(* ========================================================================= *)
(* Fragment f19: the frames e_r, e_theta.  Their jets on annuli of scaled    *)
(* coordinates are band independent; they are invariant under zeta_n; so     *)
(* their physical jets in the band-n window are O(Q_n^(-m)).  Mean-class     *)
(* restrictions times e_theta.                                               *)
(* ========================================================================= *)

let NS_PF_SB_LTH_LINEAR = prove
 (`linear (\w:real^(3,1)finite_sum. vector[--(fstcart w$2); fstcart w$1; &0]:real^3) /\
   linear (\w:real^(3,1)finite_sum. vector[fstcart w$1; fstcart w$2; &0]:real^3)`,
  REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_SB_LTH_NORM = prove
 (`!w:real^(3,1)finite_sum.
     norm(vector[--(fstcart w$2); fstcart w$1; &0]:real^3) = sqrt(ns_rr2 w) /\
     norm(vector[fstcart w$1; fstcart w$2; &0]:real^3) = sqrt(ns_rr2 w)`,
  GEN_TAC THEN REWRITE_TAC[vector_norm; DOT_3; VECTOR_3; ns_rr2] THEN
  CONJ_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_PF_SB_LTH_JETS = prove
 (`!m R2 (w:real^(3,1)finite_sum).
     &0 <= R2 /\ ns_rr2 w <= R2
     ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:(3,1)finite_sum)) l /\ LENGTH l <= m
             ==> norm(iterated_partial l (\w:real^(3,1)finite_sum. vector[--(fstcart w$2); fstcart w$1; &0]:real^3) w)
                 <= &1 + sqrt R2 /\
                 norm(iterated_partial l (\w:real^(3,1)finite_sum. vector[fstcart w$1; fstcart w$2; &0]:real^3) w)
                 <= &1 + sqrt R2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= sqrt R2 /\ sqrt(ns_rr2 (w:real^(3,1)finite_sum)) <= sqrt R2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LE] THEN MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[NS_PF_SB_RR2_POS];
    ALL_TAC] THEN
  ASM_CASES_TAC `l:num list = []` THENL
   [ASM_REWRITE_TAC[iterated_partial; NS_PF_SB_LTH_NORM] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ &0 <= y ==> x <= &1 + y`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SB_LINEAR_JETS THEN
  ASM_REWRITE_TAC[NS_PF_SB_LTH_LINEAR; REAL_POS; REAL_MUL_LID; NS_PF_SB_LTH_NORM] THEN
  GEN_TAC THEN TRANS_TAC REAL_LE_TRANS `norm(vector[fstcart(v:real^(3,1)finite_sum)$1; fstcart v$2]:real^2)` THEN
  REWRITE_TAC[NS_PF_SB_PPROJ_NORM] THEN REWRITE_TAC[vector_norm; DOT_2; VECTOR_2; ns_rr2; REAL_POW_2] THEN
  REWRITE_TAC[REAL_LE_REFL]);;

let NS_PF_SB_ETH_ER_EQ = prove
 (`(\w:real^(3,1)finite_sum. ns_eth (fstcart w)) =
   (\w. drop(lift(ns_rr2 w rpow (--(&1 / &2)))) % vector[--(fstcart w$2); fstcart w$1; &0]) /\
   (\w:real^(3,1)finite_sum. ns_er (fstcart w)) =
   (\w. drop(lift(ns_rr2 w rpow (--(&1 / &2)))) % vector[fstcart w$1; fstcart w$2; &0])`,
  REWRITE_TAC[FUN_EQ_THM; ns_eth; ns_er; LIFT_DROP; GSYM ns_rr2] THEN
  REWRITE_TAC[RPOW_NEG] THEN SIMP_TAC[RPOW_SQRT; NS_PF_SB_RR2_POS]);;

let NS_PF_SB_FRAME_JETS = prove
 (`!R1 R2 m. &0 < R1 /\ R1 < R2
     ==> ?J. &0 <= J /\
             ns_jet_bound m {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2}
               (\w. ns_eth (fstcart w)) J /\
             ns_jet_bound m {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2}
               (\w. ns_er (fstcart w)) J`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`--(&1 / &2)`; `R1:real`; `R2:real`; `m:num`] NS_PF_SB_RR2_RPOW_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `J0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `&2 pow m * J0 * (&1 + sqrt R2)` THEN
  ABBREV_TAC `s = {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2}` THEN
  SUBGOAL_THEN `open (s:real^(3,1)finite_sum->bool) /\ (!w. w IN s ==> &0 < ns_rr2 w /\ ns_rr2 w <= R2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[NS_PF_SB_OPEN_ANNULUS; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt R2` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (\w:real^(3,1)finite_sum. lift(ns_rr2 w rpow (--(&1 / &2))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `\w:real^(3,1)finite_sum. lift(ns_rr2 w)`;
                   `--(&1 / &2)`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
    ASM_SIMP_TAC[LIFT_DROP; NS_PF_SB_RR2_SMOOTH_ON];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_jet_bound m s (\w:real^(3,1)finite_sum. lift(ns_rr2 w rpow (--(&1 / &2)))) J0` ASSUME_TAC THENL
   [REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(x:real^(3,1)finite_sum) IN s` THEN EXPAND_TAC "s" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_SB_ETH_ER_EQ] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_MUL THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NS_PF_SB_PH_SMOOTH_LINEAR; NS_PF_SB_LTH_LINEAR] THEN
  REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `R2:real`; `x:real^(3,1)finite_sum`] NS_PF_SB_LTH_JETS) THEN
  (SUBGOAL_THEN `&0 <= R2 /\ ns_rr2 (x:real^(3,1)finite_sum) <= R2` (fun th -> REWRITE_TAC[th]) THENL
    [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]]; ALL_TAC]) THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_SIMP_TAC[]);;

print_string "NS_PF_SB_F19_LOADED\n";;

(* The frames are invariant under the scaled coordinates.                    *)
let NS_PF_SB_FRAME_ZETA = prove
 (`!h n (z:real^(3,1)finite_sum).
     ns_eth (fstcart (ns_pf_sb_zeta h n z)) = ns_eth (fstcart z) /\
     ns_er (fstcart (ns_pf_sb_zeta h n z)) = ns_er (fstcart z)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(ns_bQ n)` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `z:real^(3,1)finite_sum`] NS_PF_SB_SQRT_RR2_ZETA) THEN
  REWRITE_TAC[ns_eth; ns_er; ns_rr2] THEN
  REWRITE_TAC[ns_pf_sb_zeta; FSTCART_PASTECART; VECTOR_3] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT; REAL_INV_DIV] THEN
  REPEAT CONJ_TAC THEN REWRITE_TAC[real_div; REAL_MUL_RZERO] THEN
  UNDISCH_TAC `&0 < sqrt(ns_bQ n)` THEN CONV_TAC REAL_FIELD);;

(* Physical jets of the frames in the band neighbourhood of band n.          *)
let NS_PF_SB_FRAME_PHYS = prove
 (`!h R1 R2 m. &0 < h /\ h < &1 / &2 /\ &0 < R1 /\ R1 < R2
     ==> ?C. &0 <= C /\
             !n. ns_jet_bound m (ns_pf_sb_bnbhd h n R1 R2) (\z. ns_eth (fstcart z))
                   (C * ns_bQ n rpow (--(&m))) /\
                 ns_jet_bound m (ns_pf_sb_bnbhd h n R1 R2) (\z. ns_er (fstcart z))
                   (C * ns_bQ n rpow (--(&m)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`R1:real`; `R2:real`; `m:num`] NS_PF_SB_FRAME_JETS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:real`; `m:num`] (INST_TYPE [`:3`,`:N`] NS_PF_SB_ZETA_COMPOSE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Cz:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `Cz * J:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `R1:real`; `R2:real`] NS_PF_SB_BNBHD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2}
                              (\w. ns_eth (fstcart w)) /\
                smooth_map_on {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2}
                              (\w. ns_er (fstcart w))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
    REWRITE_TAC[NS_PF_SB_ETH_SMOOTH; NS_PF_SB_ER_SMOOTH; SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\z:real^(3,1)finite_sum. ns_eth (fstcart z)) = (\w. ns_eth (fstcart w)) o ns_pf_sb_zeta h n /\
                (\z:real^(3,1)finite_sum. ns_er (fstcart z)) = (\w. ns_er (fstcart w)) o ns_pf_sb_zeta h n`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; NS_PF_SB_FRAME_ZETA]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `{w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2}` THEN
  ASM_REWRITE_TAC[NS_PF_SB_OPEN_ANNULUS; IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

print_string "NS_PF_SB_F19B_LOADED\n";;

(* A scalar physical field with q-power jet bounds, vanishing off the shell  *)
(* window, times a frame: the frame costs Q^(-1) <= q^(-1) per order.       *)
let NS_PF_SB_FRAME_PRODUCT = prove
 (`!(c:ns69ctx) n0 (g:real^(3,1)finite_sum->real^1) (Fr:real^(3,1)finite_sum->real^3) gam m C0 b0 Cf.
     ns69_fixed c /\ 4 <= n0 /\
     smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ n0 / &2)) g /\
     (!l z. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= m /\
            z IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2)
            ==> norm(iterated_partial l g z) <=
                C0 * ns_qlog (ns69_h c) z pow b0 * ns_qq (ns69_h c) z rpow gam) /\
     (!z. z IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2) /\
          (ns_XX (ns69_h c) z < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) z)
          ==> g z = vec 0) /\
     smooth_map_on {z | &0 < ns_rr2 z} Fr /\ &0 <= Cf /\
     (!n. ns_jet_bound m (ns_pf_sb_bnbhd (ns69_h c) n (ns69_Xa c / &2) (&2 * ns69_Xb c + &1)) Fr
            (Cf * ns_bQ n rpow (--(&m))))
     ==> !l z. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= m /\
               z IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2)
               ==> norm(iterated_partial l (\z. drop(g z) % Fr z) z) <=
                   (&2 pow m * C0 * Cf) * ns_qlog (ns69_h c) z pow b0 *
                   ns_qq (ns69_h c) z rpow (gam - &m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`l:num list`; `z:real^(3,1)finite_sum`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `D = ns_local_domain (ns69_h c) (ns_bQ n0 / &2)` THEN
  SUBGOAL_THEN `open (D:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN MATCH_MP_TAC NS_LOC_DOMAIN_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1 /\ ns_qq (ns69_h c) z < ns_bQ n0 / &2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(z:real^(3,1)finite_sum) IN D` THEN EXPAND_TAC "D" THEN
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C0` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < ns_qlog (ns69_h c) z pow b0 * ns_qq (ns69_h c) z rpow gam` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC REAL_POW_LT THEN
      REWRITE_TAC[ns_qlog] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 * (ns_qlog (ns69_h c) z pow b0 * ns_qq (ns69_h c) z rpow gam) <=
                  C0 * (ns_qlog (ns69_h c) z pow b0 * ns_qq (ns69_h c) z rpow gam)` MP_TAC THENL
     [REWRITE_TAC[REAL_MUL_LZERO] THEN
      TRANS_TAC REAL_LE_TRANS `norm(iterated_partial [] (g:real^(3,1)finite_sum->real^1) z)` THEN
      REWRITE_TAC[NORM_POS_LE] THEN
      UNDISCH_TAC `!l z. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= m /\ z IN D
                         ==> norm(iterated_partial l (g:real^(3,1)finite_sum->real^1) z) <=
                             C0 * ns_qlog (ns69_h c) z pow b0 * ns_qq (ns69_h c) z rpow gam` THEN
      DISCH_THEN(MP_TAC o SPECL [`[]:num list`; `z:real^(3,1)finite_sum`]) THEN
      ASM_REWRITE_TAC[ALL; LENGTH; LE_0];
      ASM_SIMP_TAC[REAL_LE_RMUL_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&2 pow m * C0 * Cf) * ns_qlog (ns69_h c) z pow b0 * ns_qq (ns69_h c) z rpow (gam - &m)`
  ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POS; RPOW_POS_LE; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_qlog] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_XX (ns69_h c) z < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) z \/
                (ns69_Xa c <= ns_XX (ns69_h c) z /\ ns_XX (ns69_h c) z <= ns69_Xb c)` MP_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `{y:real^(3,1)finite_sum | y IN D /\ ns_XX (ns69_h c) y < ns69_Xa c}`;
                   `\z:real^(3,1)finite_sum. drop(g z) % (Fr:real^(3,1)finite_sum->real^3) z`;
                   `z:real^(3,1)finite_sum`] NS_PF_SB_ITER_ZERO_OPEN) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "D" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XLT; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(g:real^(3,1)finite_sum->real^1) y = vec 0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO]];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[NORM_0]];
    MP_TAC(ISPECL [`l:num list`; `{y:real^(3,1)finite_sum | y IN D /\ ns69_Xb c < ns_XX (ns69_h c) y}`;
                   `\z:real^(3,1)finite_sum. drop(g z) % (Fr:real^(3,1)finite_sum->real^3) z`;
                   `z:real^(3,1)finite_sum`] NS_PF_SB_ITER_ZERO_OPEN) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "D" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XGT; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(g:real^(3,1)finite_sum->real^1) y = vec 0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO]];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[NORM_0]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `n0:num`; `z:real^(3,1)finite_sum`] NS_PF_SB_COVER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`; `ns69_Xa c / &2`; `&2 * ns69_Xb c + &1`] NS_PF_SB_BNBHD) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN ns_pf_sb_bnbhd (ns69_h c) n (ns69_Xa c / &2) (&2 * ns69_Xb c + &1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_sb_bnbhd; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns69_Xa c <= ns_XX (ns69_h c) z` THEN UNDISCH_TAC `ns_XX (ns69_h c) z <= ns69_Xb c` THEN
    REWRITE_TAC[ns_XX] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN
    MAP_EVERY UNDISCH_TAC [`ns_bQ n / &2 <= ns_qq (ns69_h c) z`; `ns_qq (ns69_h c) z < ns_bQ n`;
                           `&0 < ns_bQ n`; `&0 < ns69_Xa c`; `ns69_Xa c < ns69_Xb c`] THEN
    REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `ns69_Xa c * ns_bQ n` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `ns69_Xa c * (&2 * ns_qq (ns69_h c) z)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `ns69_Xb c * (&2 * ns_qq (ns69_h c) z)` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ns69_Xb c * (&2 * ns_qq (ns69_h c) z) < (&2 * ns69_Xb c) * ns_bQ n` MP_TAC THENL
       [REWRITE_TAC[REAL_ARITH `x * (&2 * y) = (&2 * x) * y`] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
        ASM_REAL_ARITH_TAC;
        MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?U. open (U:real^(3,1)finite_sum->bool) /\ z IN U /\ U SUBSET D /\
                    U SUBSET ns_pf_sb_bnbhd (ns69_h c) n (ns69_Xa c / &2) (&2 * ns69_Xb c + &1)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `D INTER ns_pf_sb_bnbhd (ns69_h c) n (ns69_Xa c / &2) (&2 * ns69_Xb c + &1)` THEN
    ASM_SIMP_TAC[OPEN_INTER; IN_INTER; INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on U (g:real^(3,1)finite_sum->real^1) /\
                smooth_map_on U (Fr:real^(3,1)finite_sum->real^3)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THENL
     [EXISTS_TAC `D:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:real^(3,1)finite_sum) IN ns_pf_sb_bnbhd (ns69_h c) n (ns69_Xa c / &2) (&2 * ns69_Xb c + &1)`
      MP_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `\x:real^1 y:real^3. drop x % y`; `&1`; `U:real^(3,1)finite_sum->bool`;
                 `z:real^(3,1)finite_sum`] NS_PF_CLASSES_LEIBNIZ_AT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BILINEAR_DROP_MUL; REAL_POS] THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`g:real^(3,1)finite_sum->real^1`; `Fr:real^(3,1)finite_sum->real^3`;
                             `C0 * ns_qlog (ns69_h c) z pow b0 * ns_qq (ns69_h c) z rpow gam`;
                             `Cf * ns_bQ n rpow (--(&m))`]) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[NS_PF_SB_DIMINDEX_31]) THEN REWRITE_TAC[NS_PF_SB_DIMINDEX_31] THEN
    CONJ_TAC THEN X_GEN_TAC `l':num list` THEN STRIP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ns_jet_bound] o SPEC `n:num`) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[NS_PF_SB_DIMINDEX_31]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[REAL_MUL_LID; NS_PF_SB_DIMINDEX_31] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  SUBGOAL_THEN `ns_bQ n rpow (--(&m)) <= ns_qq (ns69_h c) z rpow (--(&m))` ASSUME_TAC THENL
   [REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_qq (ns69_h c) z rpow (gam - &m) =
                ns_qq (ns69_h c) z rpow gam * ns_qq (ns69_h c) z rpow (--(&m))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_qlog (ns69_h c) z pow b0 * ns_qq (ns69_h c) z rpow gam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_qlog] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow m * (C0 * ns_qlog (ns69_h c) z pow b0 * ns_qq (ns69_h c) z rpow gam) *
                Cf * ns_bQ n rpow (--(&m)) =
                (&2 pow m * C0 * Cf) * (ns_qlog (ns69_h c) z pow b0 * ns_qq (ns69_h c) z rpow gam) *
                ns_bQ n rpow (--(&m))` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 pow m * C0 * Cf) * ns_qlog (ns69_h c) z pow b0 *
                ns_qq (ns69_h c) z rpow gam * ns_qq (ns69_h c) z rpow (--(&m)) =
                (&2 pow m * C0 * Cf) * (ns_qlog (ns69_h c) z pow b0 * ns_qq (ns69_h c) z rpow gam) *
                ns_qq (ns69_h c) z rpow (--(&m))` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_SB_F19C_LOADED\n";;

(* Mean-class restrictions times e_theta (potential and azimuthal fields).   *)
let NS_PF_SB_MEAN_ETH_PHYS = prove
 (`!(c:ns69ctx) n0 a alpha (G:real^(3,2)finite_sum->real^1) m.
     ns69_fixed c /\ 4 <= n0 /\ ns_Mcls c n0 a alpha G /\ (!p. (fstcart p)$1 = &0 ==> G p = vec 0)
     ==> ?C b. !l z. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= m /\
                     z IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2)
                     ==> norm(iterated_partial l
                                (\z. drop(ns_restrict (ns69_h c) G z) % ns_eth (fstcart z)) z) <=
                         C * ns_qlog (ns69_h c) z pow b *
                         ns_qq (ns69_h c) z rpow (ns69_h c * alpha - a - &5 * &m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `alpha:real`; `G:real^(3,2)finite_sum->real^1`; `m:num`]
         NS_PF_SB_RESTRICT_PHYS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `b0:num` ASSUME_TAC)) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns69_Xa c / &2`; `&2 * ns69_Xb c + &1`; `m:num`] NS_PF_SB_FRAME_PHYS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cf:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`&2 pow m * C0 * Cf`; `b0:num`] THEN
  REWRITE_TAC[REAL_ARITH `h * alpha - a - &5 * &m = (h * alpha - a - &4 * &m) - &m`] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`c:ns69ctx`; `n0:num`; `ns_restrict (ns69_h c) (G:real^(3,2)finite_sum->real^1)`;
    `\z:real^(3,1)finite_sum. ns_eth (fstcart z)`; `ns69_h c * alpha - a - &4 * &m`; `m:num`;
    `C0:real`; `b0:num`; `Cf:real`] NS_PF_SB_FRAME_PRODUCT)) THEN
  ASM_REWRITE_TAC[NS_PF_SB_ETH_SMOOTH] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_MEAN_RESTRICT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`n0:num`; `a:real`; `alpha:real`] THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[ns_local_domain; IN_ELIM_THM; ns_restrict] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_SB_MEAN_ZERO THEN
  MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `n0:num`; `a:real`; `alpha:real`] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

print_string "NS_PF_SB_F19D_LOADED\n";;

(* ========================================================================= *)
(* Fragment f20: exponential phase factors e^(i psi): the derivative formula *)
(* d_i e^(i psi) = (i d_i psi) e^(i psi), and the jet bound by the exp-like *)
(* lemma from the jets of psi.                                               *)
(* ========================================================================= *)

let NS_PF_SB_IICX_LINEAR = prove
 (`linear (\v:real^1. ii * Cx(drop v))`,
  REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL] THEN
  CONV_TAC COMPLEX_RING);;

let NS_PF_SB_PD_CEXP_II = prove
 (`!(psi:real^M->real^1) i x.
     psi differentiable at x
     ==> partial_derivative i (\x. cexp(ii * Cx(drop(psi x)))) x =
         (ii * Cx(drop(partial_derivative i psi x))) * cexp(ii * Cx(drop(psi x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[FRECHET_DERIVATIVE_WORKS]) THEN
  ABBREV_TAC `D = frechet_derivative (psi:real^M->real^1) (at x)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `((\x. ii * Cx(drop((psi:real^M->real^1) x))) has_derivative (\v. ii * Cx(drop(D v)))) (at x)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\x. ii * Cx(drop((psi:real^M->real^1) x))) = (\v:real^1. ii * Cx(drop v)) o psi /\
                  (\v. ii * Cx(drop((D:real^M->real^1) v))) = (\v:real^1. ii * Cx(drop v)) o D`
    (CONJUNCTS_THEN SUBST1_TAC) THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[NS_PF_SB_IICX_LINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\x. cexp(ii * Cx(drop((psi:real^M->real^1) x)))) has_derivative
                 (\v. cexp(ii * Cx(drop(psi x))) * (ii * Cx(drop(D v))))) (at x)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(\x. cexp(ii * Cx(drop((psi:real^M->real^1) x)))) =
                  cexp o (\x. ii * Cx(drop(psi x))) /\
                  (\v. cexp(ii * Cx(drop((psi:real^M->real^1) x))) * (ii * Cx(drop((D:real^M->real^1) v)))) =
                  (\w. cexp(ii * Cx(drop(psi x))) * w) o (\v. ii * Cx(drop(D v)))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `ii * Cx(drop((psi:real^M->real^1) x))` HAS_COMPLEX_DERIVATIVE_CEXP) THEN
    REWRITE_TAC[has_complex_derivative];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT) THEN
  EXPAND_TAC "D" THEN REWRITE_TAC[GSYM partial_derivative] THEN
  REWRITE_TAC[COMPLEX_MUL_SYM]);;

print_string "NS_PF_SB_F20_LOADED\n";;

let NS_PF_SB_IICX_NORM = prove
 (`!v:real^1. norm(ii * Cx(drop v)) = norm v`,
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_II; COMPLEX_NORM_CX; REAL_MUL_LID; NORM_1]);;

(* Jets of e^(i psi) from the jets of the first partials of psi.             *)
let NS_PF_SB_JET_CEXP_II = prove
 (`!m s (psi:real^M->real^1) K.
     open s /\ smooth_map_on s psi /\ &0 <= K /\
     (!i. 1 <= i /\ i <= dimindex(:M) ==> ns_jet_bound m s (partial_derivative i psi) K)
     ==> ns_jet_bound m s (\x. cexp(ii * Cx(drop(psi x)))) (&2 pow (m * m) * (&1 + K) pow m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_JET_EXPLIKE THEN
  EXISTS_TAC `\i x. ii * Cx(drop(partial_derivative i (psi:real^M->real^1) x))` THEN
  ASM_REWRITE_TAC[NORM_CEXP_II; REAL_LE_REFL] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:real^M->bool`; `\x. drop((psi:real^M->real^1) x)`] NS_PF_SB_CEXP_PHASE_SMOOTH) THEN
    ASM_REWRITE_TAC[LIFT_DROP; ETA_AX];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\x. ii * Cx(drop(partial_derivative i (psi:real^M->real^1) x))) =
                  (\v:real^1. ii * Cx(drop v)) o partial_derivative i psi` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN
    ASM_SIMP_TAC[NS_PF_SB_IICX_LINEAR; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_PD_CEXP_II THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:num`; `s:real^M->bool`; `partial_derivative i (psi:real^M->real^1)`;
                   `\v:real^1. ii * Cx(drop v)`; `K:real`; `&1`] NS_PF_SB_JET_LINEAR_IMAGE) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NS_PF_SB_IICX_LINEAR; NS_PF_SB_IICX_NORM;
                 REAL_POS; REAL_MUL_LID; REAL_LE_REFL]]);;

print_string "NS_PF_SB_F20B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f21: the angle factor e^(i N theta) on annuli of the scaled      *)
(* coordinates (N an integer): it is u^n or cnj(u^n) with u the unit complex *)
(* (x1 + i x2) / r, so the exp-like lemma bounds its jets by                 *)
(* 2^(m^2) (1 + |N| J)^m with J independent of the band.                    *)
(* ========================================================================= *)

let ns_pf_sb_uc = new_definition
 `ns_pf_sb_uc (w:real^(3,1)finite_sum) =
    complex(fstcart w$1, fstcart w$2) / Cx(norm(complex(fstcart w$1, fstcart w$2)))`;;

let NS_PF_SB_UC_EQ = prove
 (`ns_pf_sb_uc = (\w. drop(lift(ns_rr2 w rpow (--(&1 / &2)))) % (vector[fstcart w$1; fstcart w$2]:real^2))`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_sb_uc; LIFT_DROP] THEN X_GEN_TAC `w:real^(3,1)finite_sum` THEN
  REWRITE_TAC[complex_norm; RE; IM; complex_div; GSYM CX_INV] THEN
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
  REWRITE_TAC[RPOW_NEG; ns_rr2] THEN SIMP_TAC[RPOW_SQRT; REAL_LE_ADD; REAL_LE_POW_2] THEN
  REWRITE_TAC[complex]);;

let NS_PF_SB_UC_NORM = prove
 (`!w:real^(3,1)finite_sum. &0 < ns_rr2 w ==> norm(ns_pf_sb_uc w) = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_sb_uc] THEN
  SUBGOAL_THEN `~(complex(fstcart(w:real^(3,1)finite_sum)$1,fstcart w$2) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_SB_COMPLEX_RR2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NORM; REAL_DIV_REFL; COMPLEX_NORM_ZERO]);;

let NS_PF_SB_UC_SMOOTH = prove
 (`!s. open s /\ (!w:real^(3,1)finite_sum. w IN s ==> &0 < ns_rr2 w) ==> smooth_map_on s ns_pf_sb_uc`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
  ASM_SIMP_TAC[SUBSET; IN_ELIM_THM] THEN
  MP_TAC NS_PF_SB_UNITC_SMOOTH THEN REWRITE_TAC[GSYM ns_pf_sb_uc; ETA_AX]);;

let NS_PF_SB_UC_JETS = prove
 (`!R1 R2 m. &0 < R1 /\ R1 < R2
     ==> ?J. &0 <= J /\
             ns_jet_bound m {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2} ns_pf_sb_uc J`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`--(&1 / &2)`; `R1:real`; `R2:real`; `m:num`] NS_PF_SB_RR2_RPOW_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `J0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `&2 pow m * J0 * (&1 + sqrt R2)` THEN
  ABBREV_TAC `s = {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2}` THEN
  SUBGOAL_THEN `open (s:real^(3,1)finite_sum->bool) /\ (!w. w IN s ==> &0 < ns_rr2 w /\ ns_rr2 w <= R2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[NS_PF_SB_OPEN_ANNULUS; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt R2` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_SB_UC_EQ] THEN MATCH_MP_TAC NS_JET_BOUND_MUL THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `\w:real^(3,1)finite_sum. lift(ns_rr2 w)`;
                   `--(&1 / &2)`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
    ASM_SIMP_TAC[LIFT_DROP; NS_PF_SB_RR2_SMOOTH_ON];
    MATCH_MP_TAC NS_PF_SB_PH_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[NS_PF_SB_PPROJ_LINEAR];
    REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(x:real^(3,1)finite_sum) IN s` THEN EXPAND_TAC "s" THEN
    SIMP_TAC[IN_ELIM_THM];
    REWRITE_TAC[ns_jet_bound] THEN MAP_EVERY X_GEN_TAC [`l:num list`; `w:real^(3,1)finite_sum`] THEN
    STRIP_TAC THEN ASM_CASES_TAC `l:num list = []` THENL
     [ASM_REWRITE_TAC[iterated_partial] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y /\ &0 <= y ==> x <= &1 + y`) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `norm(vector[fstcart(w:real^(3,1)finite_sum)$1; fstcart w$2]:real^2) = sqrt(ns_rr2 w)`
      SUBST1_TAC THENL [REWRITE_TAC[vector_norm; DOT_2; VECTOR_2; ns_rr2; REAL_POW_2]; ALL_TAC] THEN
      MATCH_MP_TAC SQRT_MONO_LE THEN ASM_SIMP_TAC[NS_PF_SB_RR2_POS];
      MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ &0 <= y ==> x <= &1 + y`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_SB_LINEAR_JETS THEN
      ASM_REWRITE_TAC[NS_PF_SB_PPROJ_LINEAR; REAL_POS; REAL_MUL_LID; NS_PF_SB_PPROJ_NORM]]]);;

print_string "NS_PF_SB_F21_LOADED\n";;

let NS_PF_SB_PD_CPOW = prove
 (`!(u:real^M->complex) n j x.
     u differentiable at x
     ==> partial_derivative j (\x. u x pow n) x = Cx(&n) * u x pow (n - 1) * partial_derivative j u x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[FRECHET_DERIVATIVE_WORKS]) THEN
  ABBREV_TAC `D = frechet_derivative (u:real^M->complex) (at x)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `((\x. (u:real^M->complex) x pow n) has_derivative
                 (\v. (Cx(&n) * u x pow (n - 1)) * (D:real^M->complex) v)) (at x)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(\x. (u:real^M->complex) x pow n) = (\z. z pow n) o u /\
                  (\v. (Cx(&n) * (u:real^M->complex) x pow (n - 1)) * (D:real^M->complex) v) =
                  (\w. (Cx(&n) * u x pow (n - 1)) * w) o D`
    (CONJUNCTS_THEN SUBST1_TAC) THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\z:complex. z`; `Cx(&1)`; `(u:real^M->complex) x`; `n:num`]
           HAS_COMPLEX_DERIVATIVE_POW_AT) THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID; COMPLEX_MUL_RID; has_complex_derivative];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT) THEN
  EXPAND_TAC "D" THEN REWRITE_TAC[GSYM partial_derivative; COMPLEX_MUL_ASSOC]);;

(* The angle factor equals u^n or cnj(u^n) off the axis.                     *)
let NS_PF_SB_ANGLE_UC = prove
 (`!w:real^(3,1)finite_sum n.
     &0 < ns_rr2 w
     ==> cexp(ii * Cx(&n * ns_angle w)) = ns_pf_sb_uc w pow n /\
         cexp(ii * Cx(--(&n) * ns_angle w)) = cnj(ns_pf_sb_uc w pow n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(complex(fstcart(w:real^(3,1)finite_sum)$1,fstcart w$2) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_SB_COMPLEX_RR2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_angle; ns_pf_sb_uc; REAL_MUL_LNEG; NS_PF_SB_CEXP_NEG] THEN
  ASM_SIMP_TAC[NS_PF_SB_CEXP_ARG_POW]);;

print_string "NS_PF_SB_F21B_LOADED\n";;

let NS_PF_SB_CPOW_DERIV_FORM = prove
 (`!(u:complex) d n. cnj u * u = Cx(&1)
       ==> Cx(&n) * u pow (n - 1) * d = (Cx(&n) * d * cnj u) * u pow n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; complex_pow; ARITH_RULE `SUC n - 1 = n`] THEN
  UNDISCH_TAC `cnj u * u = Cx(&1)` THEN CONV_TAC COMPLEX_RING);;

(* Jets of the angle factor e^(i N theta) on an annulus, N an integer.       *)
let NS_PF_SB_ANGLE_JETS = prove
 (`!R1 R2 m. &0 < R1 /\ R1 < R2
     ==> ?J. &0 <= J /\
             !N. integer N
                 ==> ns_jet_bound m {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2}
                       (\w. cexp(ii * Cx(N * ns_angle w))) (&2 pow (m * m) * (&1 + abs N * J) pow m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`R1:real`; `R2:real`; `SUC m`] NS_PF_SB_UC_JETS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ju:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `&2 pow m * Ju * Ju` THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
  ABBREV_TAC `s = {w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2}` THEN
  SUBGOAL_THEN `open (s:real^(3,1)finite_sum->bool) /\ (!w. w IN s ==> &0 < ns_rr2 w)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[NS_PF_SB_OPEN_ANNULUS; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s ns_pf_sb_uc` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_UC_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ns_jet_bound (SUC m) s ns_pf_sb_uc Ju` THEN
  REWRITE_TAC[NS_JET_BOUND_SUC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_jet_bound m s ns_pf_sb_uc Ju` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_JET_BOUND_SUC_IMP THEN ASM_REWRITE_TAC[NS_JET_BOUND_SUC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ns_jet_bound m s (\w. ns_pf_sb_uc w pow n) (&2 pow (m * m) * (&1 + &n * (&2 pow m * Ju * Ju)) pow m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN MATCH_MP_TAC NS_PF_SB_JET_EXPLIKE THEN
    EXISTS_TAC `\j w. Cx(&n) * partial_derivative j ns_pf_sb_uc w * cnj(ns_pf_sb_uc w)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_CPOW_SMOOTH THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_SB_CMUL_SMOOTH THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
      MATCH_MP_TAC NS_PF_SB_CMUL_SMOOTH THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN
      SUBGOAL_THEN `(\w. cnj(ns_pf_sb_uc w)) = cnj o ns_pf_sb_uc` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[LINEAR_CNJ];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_NORM_POW; NS_PF_SB_UC_NORM; REAL_POW_ONE; REAL_LE_REFL];
      MAP_EVERY X_GEN_TAC [`j:num`; `w:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ns_pf_sb_uc`; `n:num`; `j:num`; `w:real^(3,1)finite_sum`] NS_PF_SB_PD_CPOW) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC NS_PF_SB_CPOW_DERIV_FORM THEN
      REWRITE_TAC[COMPLEX_MUL_CNJ] THEN ASM_SIMP_TAC[NS_PF_SB_UC_NORM] THEN
      REWRITE_TAC[COMPLEX_POW_ONE];
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ns_jet_bound m s (\w. partial_derivative j ns_pf_sb_uc w * cnj(ns_pf_sb_uc w))
                      (&2 pow m * Ju * Ju)` ASSUME_TAC THENL
       [MATCH_MP_TAC(BETA_RULE(ISPECL
         [`m:num`; `s:real^(3,1)finite_sum->bool`; `partial_derivative j ns_pf_sb_uc`;
          `\w. cnj(ns_pf_sb_uc w)`; `Ju:real`; `Ju:real`] NS_PF_SB_JET_CMUL)) THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN CONJ_TAC THENL
         [SUBGOAL_THEN `(\w. cnj(ns_pf_sb_uc w)) = cnj o ns_pf_sb_uc` SUBST1_TAC THENL
           [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
          MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[LINEAR_CNJ];
          MP_TAC(ISPECL [`m:num`; `s:real^(3,1)finite_sum->bool`; `ns_pf_sb_uc`; `cnj`; `Ju:real`; `&1`]
                 NS_PF_SB_JET_LINEAR_IMAGE) THEN
          ASM_REWRITE_TAC[LINEAR_CNJ; REAL_POS; COMPLEX_NORM_CNJ; REAL_MUL_LID; REAL_LE_REFL]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`m:num`; `s:real^(3,1)finite_sum->bool`;
                     `\w. partial_derivative j ns_pf_sb_uc w * cnj(ns_pf_sb_uc w)`;
                     `\z:complex. Cx(&n) * z`; `&2 pow m * Ju * Ju`; `&n`] NS_PF_SB_JET_LINEAR_IMAGE) THEN
      ASM_REWRITE_TAC[REAL_POS; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC NS_PF_SB_CMUL_SMOOTH THEN
          ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN
          SUBGOAL_THEN `(\w. cnj(ns_pf_sb_uc w)) = cnj o ns_pf_sb_uc` SUBST1_TAC THENL
           [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
          MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[LINEAR_CNJ];
          REWRITE_TAC[linear; COMPLEX_CMUL] THEN CONV_TAC COMPLEX_RING];
        REWRITE_TAC[COMPLEX_MUL_ASSOC]];
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS]];
    ALL_TAC] THEN
  X_GEN_TAC `N:real` THEN REWRITE_TAC[INTEGER_CASES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_ABS_NEG] THENL
   [MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN EXISTS_TAC `\w. ns_pf_sb_uc w pow n` THEN
    ASM_SIMP_TAC[NS_PF_SB_ANGLE_UC];
    MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN EXISTS_TAC `\w. cnj(ns_pf_sb_uc w pow n)` THEN
    ASM_SIMP_TAC[NS_PF_SB_ANGLE_UC] THEN
    MP_TAC(ISPECL [`m:num`; `s:real^(3,1)finite_sum->bool`; `\w. ns_pf_sb_uc w pow n`; `cnj`;
                   `&2 pow (m * m) * (&1 + &n * (&2 pow m * Ju * Ju)) pow m`; `&1`]
           NS_PF_SB_JET_LINEAR_IMAGE) THEN
    ASM_SIMP_TAC[LINEAR_CNJ; REAL_POS; COMPLEX_NORM_CNJ; REAL_MUL_LID; REAL_LE_REFL;
                 NS_PF_SB_CPOW_SMOOTH]]);;

print_string "NS_PF_SB_F21C_LOADED\n";;

let NS_PF_SB_ANGLE_ZETA = prove
 (`!h n (z:real^(3,1)finite_sum). ns_angle (ns_pf_sb_zeta h n z) = ns_angle z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_angle; ns_pf_sb_zeta; FSTCART_PASTECART; VECTOR_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < inv(sqrt(ns_bQ n))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `complex(fstcart(z:real^(3,1)finite_sum)$1 / sqrt(ns_bQ n), fstcart z$2 / sqrt(ns_bQ n)) =
                Cx(inv(sqrt(ns_bQ n))) * complex(fstcart z$1, fstcart z$2)` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_MUL_CX; IM_MUL_CX; real_div] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[ARG_MUL_CX]]);;

(* Physical jets of the angle factor in band neighbourhoods.                 *)
let NS_PF_SB_ANGLE_PHYS = prove
 (`!h R1 R2 m. &0 < h /\ h < &1 / &2 /\ &0 < R1 /\ R1 < R2
     ==> ?C J. &0 <= C /\ &0 <= J /\
               !n N. integer N
                     ==> ns_jet_bound m (ns_pf_sb_bnbhd h n R1 R2) (\z. cexp(ii * Cx(N * ns_angle z)))
                           (C * (&2 pow (m * m) * (&1 + abs N * J) pow m) * ns_bQ n rpow (--(&m)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`R1:real`; `R2:real`; `m:num`] NS_PF_SB_ANGLE_JETS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:real`; `m:num`] (INST_TYPE [`:2`,`:N`] NS_PF_SB_ZETA_COMPOSE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Cz:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`Cz:real`; `J:real`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `N:real`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `R1:real`; `R2:real`] NS_PF_SB_BNBHD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(\z:real^(3,1)finite_sum. cexp(ii * Cx(N * ns_angle z))) =
                (\w. cexp(ii * Cx(N * ns_angle w))) o ns_pf_sb_zeta h n` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; NS_PF_SB_ANGLE_ZETA]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `{w:real^(3,1)finite_sum | R1 < ns_rr2 w /\ ns_rr2 w < R2}` THEN
  ASM_SIMP_TAC[NS_PF_SB_OPEN_ANNULUS; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
    ASM_SIMP_TAC[NS_PF_SB_ANGLE_FACTOR_SMOOTH; SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [SIMP_TAC[REAL_POW_LE; REAL_POS];
      MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]]);;

print_string "NS_PF_SB_F21D_LOADED\n";;

(* ========================================================================= *)
(* Fragment f22: the wave chart functions.  The slow coordinate v is locally *)
(* affine on the enlarged rectangle, so its jets are bounded by             *)
(* (3 r0 + 2 6^d) / c_band; smoothness on unions of open sets.               *)
(* ========================================================================= *)

let NS_PF_SB_SMOOTH_UNION = prove
 (`!s t (f:real^M->real^N).
     open s /\ open t /\ smooth_map_on s f /\ smooth_map_on t f ==> smooth_map_on (s UNION t) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[smooth_map_on] THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`n:num`; `s UNION t:real^M->bool`; `f:real^M->real^N`]
         CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN) THEN
  ASM_SIMP_TAC[OPEN_UNION] THEN DISCH_THEN(K ALL_TAC) THEN
  X_GEN_TAC `x:real^M` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
   [EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[SUBSET_UNION];
    EXISTS_TAC `t:real^M->bool` THEN ASM_REWRITE_TAC[SUBSET_UNION]]);;

let NS_PF_SB_VCOORD_ABS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab H.
     H IN ns_orect c g (&2 * ns69g_r0 g) lab
     ==> abs(ns_vcoord c g lab H) <= (&3 * ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`] NS_PF_CLASSES_RPAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN DISCH_TAC THEN
  REWRITE_TAC[ns_vcoord; REAL_ABS_DIV] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_DIV2_EQ] THEN
  UNDISCH_TAC `abs(SND(ns_rpair c g lab H)) < &2 * ns69g_r0 g` THEN REAL_ARITH_TAC);;

let NS_PF_SB_VLIN_NORM = prove
 (`!d (v:real^(3,2)finite_sum).
     abs(ns_pf_sb_cb(ns_Jpow d (sndcart v))) <= (&2 * &6 pow d) * norm v`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`d:num`; `sndcart(v:real^(3,2)finite_sum)`; `norm(v:real^(3,2)finite_sum)`]
         NS_PF_SB_PH_JPOW_BOUND) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN TRANS_TAC REAL_LE_TRANS `norm(sndcart(v:real^(3,2)finite_sum))` THEN
    REWRITE_TAC[NORM_SNDCART; COMPONENT_LE_NORM];
    ALL_TAC] THEN
  MP_TAC(SPEC `ns_Jpow d (sndcart(v:real^(3,2)finite_sum))` NS_PF_SB_PH_CACB_BOUND) THEN
  REAL_ARITH_TAC);;

let NS_PF_SB_VCOORD_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab m.
     ns_slot_system c g
     ==> ns_jet_bound m {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
           (\p. lift(ns_vcoord c g lab (sndcart p)))
           ((&3 * ns69g_r0 g + &2 * &6 pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))) /
            ns_cband (ns69_h c) (ns_lband lab))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_jet_bound; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `cb = ns_cband (ns69_h c) (ns_lband lab)` THEN
  SUBGOAL_THEN `&0 < cb` ASSUME_TAC THENL
   [EXPAND_TAC "cb" THEN REWRITE_TAC[NS_PF_CLASSES_CBAND_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g /\ &0 <= &6 pow d` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[ns_slot_system]; MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `l:num list = []` THENL
   [ASM_REWRITE_TAC[iterated_partial; NORM_LIFT] THEN
    TRANS_TAC REAL_LE_TRANS `(&3 * ns69g_r0 g) / cb` THEN CONJ_TAC THENL
     [EXPAND_TAC "cb" THEN MATCH_MP_TAC NS_PF_SB_VCOORD_ABS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `sndcart(p:real^(3,2)finite_sum)`]
         NS_PF_SB_PH_ORECT_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `H0 = sndcart(p:real^(3,2)finite_sum)` THEN
  MP_TAC(ISPECL [`l:num list`; `{q:real^(3,2)finite_sum | norm(sndcart q - H0) < e}`;
                 `\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p))`;
                 `\p:real^(3,2)finite_sum. lift(ns_pf_sb_cb(ns_Jpow d (sndcart p)) / cb) +
                                          lift(ns_vcoord c g lab H0 - ns_pf_sb_cb(ns_Jpow d H0) / cb)`;
                 `p:real^(3,2)finite_sum`] NS_JET_ITERATED_PARTIAL_LOCAL_AT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `{q:real^(3,2)finite_sum | norm(sndcart q - H0) < e} =
                    {q | sndcart q IN ball(H0,e)}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_BALL; dist; NORM_SUB]; ALL_TAC] THEN
      MATCH_MP_TAC NS_PF_SB_PH_OPEN_SNDCART THEN REWRITE_TAC[OPEN_BALL];
      EXPAND_TAC "H0" THEN ASM_REWRITE_TAC[VECTOR_SUB_REFL; NORM_0];
      X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "d" THEN EXPAND_TAC "cb" THEN
      REWRITE_TAC[GSYM LIFT_ADD; LIFT_EQ; NS_PF_SB_PH_JPOW_ADD; GSYM VECTOR_SUB] THEN
      REWRITE_TAC[VECTOR_SUB; NS_PF_SB_PH_JPOW_ADD; NS_PF_SB_PH_CACB_LINEAR; GSYM VECTOR_NEG_MINUS1] THEN
      REWRITE_TAC[VECTOR_ARITH `--x:real^2 = (-- &1) % x`; NS_PF_SB_PH_JPOW_CMUL; NS_PF_SB_PH_CACB_LINEAR] THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&2 * &6 pow d) / cb` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_AFFINE_JETS THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[linear; SNDCART_ADD; SNDCART_CMUL; NS_PF_SB_PH_JPOW_ADD; NS_PF_SB_PH_JPOW_CMUL;
                  NS_PF_SB_PH_CACB_LINEAR; GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      GEN_TAC THEN REWRITE_TAC[NORM_LIFT; REAL_ABS_DIV] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
      MP_TAC(SPECL [`d:num`; `v:real^(3,2)finite_sum`] NS_PF_SB_VLIN_NORM) THEN
      MATCH_MP_TAC(REAL_ARITH `y = z ==> x <= y ==> x <= z`) THEN
      UNDISCH_TAC `&0 < cb` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_SB_F22_LOADED\n";;



print_string "NS_PF_SB_F22B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f23: jets of the chart phase remainder crem on                   *)
(* O = {p | fstcart p IN W, sndcart p IN orect} (W a base-jet region), from  *)
(* jets of F, G on W, and of the phase factor e^(i crem).                   *)
(* ========================================================================= *)


let NS_PF_SB_JET_FSTCART = prove
 (`!m. ?C. &1 <= C /\
       !s (F1:real^3->real^1) A.
         open s /\ smooth_map_on s F1 /\ ns_jet_bound m s F1 A /\ &0 <= A
         ==> ns_jet_bound m {p:real^(3,2)finite_sum | fstcart p IN s} (\p. F1(fstcart p)) (C * A)`,
  GEN_TAC THEN
  MP_TAC(SPEC `m:num` (INST_TYPE [`:(3,2)finite_sum`,`:M`; `:3`,`:K`; `:1`,`:N`] NS_PF_SB_PH_JET_COMPOSE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C0 * &2 pow m` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`{p:real^(3,2)finite_sum | fstcart p IN s}`; `s:real^3->bool`;
                                `fstcart:real^(3,2)finite_sum->real^3`; `F1:real^3->real^1`;
                                `A:real`; `&1`]) THEN
  ASM_SIMP_TAC[NS_PF_SB_OPEN_FST_PRE; IN_ELIM_THM; REAL_POS] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_PH_SMOOTH_LINEAR THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_FST_PRE; LINEAR_FSTCART];
      UNDISCH_TAC `ns_jet_bound m s (F1:real^3->real^1) A` THEN REWRITE_TAC[ns_jet_bound] THEN
      MESON_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_LINEAR_JETS THEN
      ASM_REWRITE_TAC[LINEAR_FSTCART; REAL_POS; REAL_MUL_LID; NORM_FSTCART]];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF; REAL_ARITH `&1 + &1 = &2`] THEN
  MATCH_MP_TAC NS_PF_SB_JET_BOUND_MONO_IMP THEN REAL_ARITH_TAC);;

print_string "NS_PF_SB_F23_LOADED\n";;


let NS_PF_SB_CREM_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (mh:int).
     (\p. lift(ns_pf_sb_crem c g us lab mh p)) =
     (\p. (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int mh) %
          (lift(ns_lpz c g us lab / ns_beps (ns69_h c) (ns_lband lab) * (fstcart p)$2 +
                ns_lx0 c g us lab * (fstcart p)$1) +
           --(&1) % (drop(lift(ns_vcoord c g lab (sndcart p))) %
                     (ns_lp c g us lab % lift(ns_bF c (ns_lband lab) (fstcart p)) +
                      ns_lpz c g us lab % lift(ns_bG c (ns_lband lab) (fstcart p))))))`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_sb_crem; LIFT_DROP; GSYM LIFT_CMUL; GSYM LIFT_ADD; LIFT_EQ] THEN
  REAL_ARITH_TAC);;

let ns_pf_sb_cregion = new_definition
 `ns_pf_sb_cregion (c:ns69ctx) (g:ns69geo) lab (W:real^3->bool) =
    {p:real^(3,2)finite_sum | fstcart p IN W /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}`;;

let NS_PF_SB_CREGION_OPEN = prove
 (`!(c:ns69ctx) (g:ns69geo) lab W. open W ==> open(ns_pf_sb_cregion c g lab W)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_sb_cregion c g lab W =
                {p:real^(3,2)finite_sum | fstcart p IN W} INTER
                {p | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_sb_cregion; EXTENSION; IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_FST_PRE] THEN
  MATCH_MP_TAC NS_PF_SB_PH_OPEN_SNDCART THEN REWRITE_TAC[NS_PF_SB_PH_ORECT_OPEN]);;

print_string "NS_PF_SB_F23B_LOADED\n";;

(* Jets of the phase remainder on the chart region of a label.               *)
let NS_PF_SB_CREM_JETS = prove
 (`!m. ?C. &1 <= C /\
     !(c:ns69ctx) (g:ns69geo) us lab (mh:int) r1 r2 ze t1 c1 c2 A.
       ns69_fixed c /\ ns_slot_system c g /\ &0 <= r1 /\ &0 <= ze /\ &0 <= A /\
       ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (lift o ns_bF c (ns_lband lab)) A /\
       ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (lift o ns_bG c (ns_lband lab)) A
       ==> ns_jet_bound m (ns_pf_sb_cregion c g lab (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2))
             (\p. lift(ns_pf_sb_crem c g us lab mh p))
             (abs(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int mh) *
              ((abs(ns_lpz c g us lab / ns_beps (ns69_h c) (ns_lband lab)) + abs(ns_lx0 c g us lab)) *
               (&1 + ze + abs r2) +
               C * ((&3 * ns69g_r0 g + &2 * &6 pow (ns_ilev (ns69_h c) (ns_lband lab) -
                                                    ns_clev (ns69_h c) (ns_lband lab))) /
                    ns_cband (ns69_h c) (ns_lband lab)) *
               (abs(ns_lp c g us lab) + abs(ns_lpz c g us lab)) * A))`,
  GEN_TAC THEN MP_TAC(SPEC `m:num` NS_PF_SB_JET_FSTCART) THEN
  DISCH_THEN(X_CHOOSE_THEN `CF:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `&2 pow m * CF` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `Wr = ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2` THEN
  ABBREV_TAC `O1 = ns_pf_sb_cregion c g lab Wr` THEN
  SUBGOAL_THEN `open (Wr:real^3->bool) /\ open (O1:real^(3,2)finite_sum->bool)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "O1" THEN EXPAND_TAC "Wr" THEN
    ASM_SIMP_TAC[NS_PF_SB_WREG_OPEN; NS_PF_SB_CREGION_OPEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p:real^(3,2)finite_sum. p IN O1
                ==> fstcart p IN Wr /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
                    &0 < (fstcart p)$1 /\ &0 < (fstcart p)$3 /\ abs((fstcart p)$1) <= abs r2 /\
                    abs((fstcart p)$2) <= ze`
  (LABEL_TAC "reg") THENL
   [X_GEN_TAC `p:real^(3,2)finite_sum` THEN EXPAND_TAC "O1" THEN
    REWRITE_TAC[ns_pf_sb_cregion; IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`ns69_h c`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                  `fstcart(p:real^(3,2)finite_sum)`] NS_PF_SB_WREG_POS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `a2 = ns_lpz c g us lab / ns_beps (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `a1 = ns_lx0 c g us lab` THEN
  (* the linear part *)
  SUBGOAL_THEN `smooth_map_on O1 (\p:real^(3,2)finite_sum. lift(a2 * (fstcart p)$2 + a1 * (fstcart p)$1)) /\
                ns_jet_bound m O1 (\p:real^(3,2)finite_sum. lift(a2 * (fstcart p)$2 + a1 * (fstcart p)$1))
                  ((abs a2 + abs a1) * (&1 + ze + abs r2))` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `linear (\p:real^(3,2)finite_sum. lift(a2 * (fstcart p)$2 + a1 * (fstcart p)$1)) /\
                  (!v:real^(3,2)finite_sum. norm(lift(a2 * (fstcart v)$2 + a1 * (fstcart v)$1)) <=
                                            (abs a2 + abs a1) * norm v)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                    GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC;
        GEN_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
        SUBGOAL_THEN `abs((fstcart(v:real^(3,2)finite_sum))$2) <= norm v /\ abs((fstcart v)$1) <= norm v`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN TRANS_TAC REAL_LE_TRANS `norm(fstcart(v:real^(3,2)finite_sum))` THEN
          REWRITE_TAC[NORM_FSTCART; COMPONENT_LE_NORM];
          ALL_TAC] THEN
        REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
        MATCH_MP_TAC(REAL_ARITH `abs(x) <= a /\ abs(y) <= b ==> abs(x + y) <= a + b`) THEN
        REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
      ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC NS_PF_SB_PH_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_jet_bound] THEN MAP_EVERY X_GEN_TAC [`l:num list`; `p:real^(3,2)finite_sum`] THEN
    STRIP_TAC THEN ASM_CASES_TAC `l:num list = []` THENL
     [ASM_REWRITE_TAC[iterated_partial; NORM_LIFT] THEN
      USE_THEN "reg" (MP_TAC o C MP (ASSUME `(p:real^(3,2)finite_sum) IN O1`) o SPEC `p:real^(3,2)finite_sum`) THEN
      STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS `abs a2 * ze + abs a1 * abs r2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `abs(x) <= a /\ abs(y) <= b ==> abs(x + y) <= a + b`) THEN
        REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REWRITE_TAC[REAL_ABS_POS];
        REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_ADD_LDISTRIB] THEN
        MP_TAC(SPEC `a2:real` REAL_ABS_POS) THEN MP_TAC(SPEC `a1:real` REAL_ABS_POS) THEN
        MP_TAC(SPEC `r2:real` REAL_ABS_POS) THEN
        SUBGOAL_THEN `&0 <= abs a2 * ze /\ &0 <= abs a1 * abs r2 /\ &0 <= abs a2 * abs r2 /\ &0 <= abs a1 * ze`
        MP_TAC THENL
         [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
          REAL_ARITH_TAC]];
      TRANS_TAC REAL_LE_TRANS `abs a2 + abs a1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_SB_LINEAR_JETS THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        MP_TAC(SPEC `r2:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `Vb = (&3 * ns69g_r0 g + &2 * &6 pow (ns_ilev (ns69_h c) (ns_lband lab) -
                                               ns_clev (ns69_h c) (ns_lband lab))) /
                   ns_cband (ns69_h c) (ns_lband lab)` THEN
  SUBGOAL_THEN `smooth_map_on O1 (\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p))) /\
                ns_jet_bound m O1 (\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p))) Vb`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(O1:real^(3,2)finite_sum->bool) SUBSET
                  {p | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
      ASM_SIMP_TAC[NS_PF_SB_PH_VCOORD_SMOOTH];
      MATCH_MP_TAC NS_PF_SB_JET_BOUND_SUBSET THEN
      EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "Vb" THEN MATCH_MP_TAC NS_PF_SB_VCOORD_JETS THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!B:real^3->real^1. smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3} B /\ ns_jet_bound m Wr B A
                ==> smooth_map_on O1 (\p:real^(3,2)finite_sum. B(fstcart p)) /\
                    ns_jet_bound m O1 (\p:real^(3,2)finite_sum. B(fstcart p)) (CF * A)`
  ASSUME_TAC THENL
   [X_GEN_TAC `B:real^3->real^1` THEN STRIP_TAC THEN
    SUBGOAL_THEN `smooth_map_on Wr (B:real^3->real^1)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`ns69_h c`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                    `x:real^3`] NS_PF_SB_WREG_POS) THEN
      EXPAND_TAC "Wr" THEN ASM_SIMP_TAC[] THEN UNDISCH_TAC `(x:real^3) IN Wr` THEN EXPAND_TAC "Wr" THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(\p:real^(3,2)finite_sum. (B:real^3->real^1)(fstcart p)) = B o fstcart` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `Wr:real^3->bool` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC NS_PF_SB_PH_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_FSTCART]];
      MATCH_MP_TAC NS_PF_SB_JET_BOUND_SUBSET THEN
      EXISTS_TAC `{p:real^(3,2)finite_sum | fstcart p IN Wr}` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3} (lift o ns_bF c (ns_lband lab)) /\
                smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3} (lift o ns_bG c (ns_lband lab))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[o_DEF] THEN ASM_SIMP_TAC[NS_PF_SB_BF_SMOOTH; NS_PF_SB_BG_SMOOTH]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `lift o ns_bF c (ns_lband lab)`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lift o ns_bG c (ns_lband lab)`) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `lp = ns_lp c g us lab` THEN ABBREV_TAC `lpz = ns_lpz c g us lab` THEN
  SUBGOAL_THEN
   `smooth_map_on O1 (\p:real^(3,2)finite_sum. lp % lift(ns_bF c (ns_lband lab) (fstcart p)) +
                                             lpz % lift(ns_bG c (ns_lband lab) (fstcart p))) /\
    ns_jet_bound m O1 (\p:real^(3,2)finite_sum. lp % lift(ns_bF c (ns_lband lab) (fstcart p)) +
                                             lpz % lift(ns_bG c (ns_lband lab) (fstcart p)))
      (abs lp * (CF * A) + abs lpz * (CF * A))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_JET_BOUND_ADD THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      MATCH_MP_TAC NS_PF_SB_JET_RSCALE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `WW = \p:real^(3,2)finite_sum. lp % lift(ns_bF c (ns_lband lab) (fstcart p)) +
                                          lpz % lift(ns_bG c (ns_lband lab) (fstcart p))` THEN
  ABBREV_TAC `VV = \p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p))` THEN
  ABBREV_TAC `LL = \p:real^(3,2)finite_sum. lift(a2 * (fstcart p)$2 + a1 * (fstcart p)$1)` THEN
  SUBGOAL_THEN `smooth_map_on O1 (\p:real^(3,2)finite_sum. drop((VV:real^(3,2)finite_sum->real^1) p) %
                                                         (WW:real^(3,2)finite_sum->real^1) p) /\
                ns_jet_bound m O1 (\p:real^(3,2)finite_sum. drop((VV:real^(3,2)finite_sum->real^1) p) %
                                                         (WW:real^(3,2)finite_sum->real^1) p)
                  (&2 pow m * Vb * (abs lp * CF * A + abs lpz * CF * A))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC NS_JET_BOUND_MUL THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_jet_bound m O1
      (\p:real^(3,2)finite_sum. (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int mh) %
          ((LL:real^(3,2)finite_sum->real^1) p +
           --(&1) % (drop((VV:real^(3,2)finite_sum->real^1) p) % (WW:real^(3,2)finite_sum->real^1) p)))
      (abs(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int mh) *
       ((abs a2 + abs a1) * (&1 + ze + abs r2) +
        abs(--(&1)) * (&2 pow m * Vb * (abs lp * CF * A + abs lpz * CF * A))))`
  MP_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`m:num`; `O1:real^(3,2)finite_sum->bool`;
      `\p:real^(3,2)finite_sum. (LL:real^(3,2)finite_sum->real^1) p +
           --(&1) % (drop((VV:real^(3,2)finite_sum->real^1) p) % (WW:real^(3,2)finite_sum->real^1) p)`]
     NS_PF_SB_JET_RSCALE)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_JET_BOUND_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(BETA_RULE(ISPECL
         [`m:num`; `O1:real^(3,2)finite_sum->bool`;
          `\p:real^(3,2)finite_sum. drop((VV:real^(3,2)finite_sum->real^1) p) % (WW:real^(3,2)finite_sum->real^1) p`]
         NS_PF_SB_JET_RSCALE)) THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(ns_pf_sb_crem c g us lab mh p)) =
                (\p. (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int mh) %
                     ((LL:real^(3,2)finite_sum->real^1) p +
                      --(&1) % (drop((VV:real^(3,2)finite_sum->real^1) p) % (WW:real^(3,2)finite_sum->real^1) p)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[NS_PF_SB_CREM_EQ] THEN EXPAND_TAC "LL" THEN EXPAND_TAC "VV" THEN EXPAND_TAC "WW" THEN
    EXPAND_TAC "a2" THEN EXPAND_TAC "a1" THEN EXPAND_TAC "lp" THEN EXPAND_TAC "lpz" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SB_JET_BOUND_MONO_IMP THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= y`) THEN REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_NUM] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f24: the wave chart functions V = a * e^(i crem): smooth on the  *)
(* chart region {p | fstcart p IN W} (zero where the H-slot leaves the       *)
(* rectangle), with jets 2^m A_a E, from the cut class bound A_a and the     *)
(* phase factor bound E on the label region.                                 *)
(* ========================================================================= *)

let NS_PF_SB_EXP_CREM_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (mh:int) (W:real^3->bool) m K.
     ns69_fixed c /\ ns_slot_system c g /\ open W /\
     (!x. x IN W ==> &0 < x$1 /\ &0 < x$3) /\ &0 <= K /\
     ns_jet_bound (SUC m) (ns_pf_sb_cregion c g lab W) (\p. lift(ns_pf_sb_crem c g us lab mh p)) K
     ==> smooth_map_on (ns_pf_sb_cregion c g lab W) (\p. cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))) /\
         ns_jet_bound m (ns_pf_sb_cregion c g lab W) (\p. cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p)))
           (&2 pow (m * m) * (&1 + K) pow m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_sb_cregion c g lab W) /\
                smooth_map_on (ns_pf_sb_cregion c g lab W) (\p. lift(ns_pf_sb_crem c g us lab mh p))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_CREGION_OPEN] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | (&0 < (fstcart p)$1 /\ &0 < (fstcart p)$3) /\
                                         sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
    ASM_SIMP_TAC[NS_PF_SB_CREM_SMOOTH] THEN
    REWRITE_TAC[SUBSET; ns_pf_sb_cregion; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `ns_pf_sb_cregion c g lab W`;
                 `\p:real^(3,2)finite_sum. lift(ns_pf_sb_crem c g us lab mh p)`; `K:real`]
         NS_PF_SB_JET_CEXP_II) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [UNDISCH_TAC `ns_jet_bound (SUC m) (ns_pf_sb_cregion c g lab W)
                   (\p. lift(ns_pf_sb_crem c g us lab mh p)) K` THEN
    SIMP_TAC[NS_JET_BOUND_SUC];
    DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`ns_pf_sb_cregion c g lab W`; `\p:real^(3,2)finite_sum. ns_pf_sb_crem c g us lab mh p`]
         NS_PF_SB_CEXP_PHASE_SMOOTH) THEN ASM_REWRITE_TAC[]);;

let NS_PF_SB_WV_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    lab (mh:int) (W:real^3->bool) m Aa Eb.
     ns69_fixed c /\ ns_slot_system c g /\ ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\
     open W /\ W SUBSET ns_cdom (ns69_h c) /\ &0 <= Aa /\ &0 <= Eb /\
     ns_jet_bound m (ns_ldom (ns69_h c)) (a lab) Aa /\
     smooth_map_on (ns_pf_sb_cregion c g lab W) (\p. cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))) /\
     ns_jet_bound m (ns_pf_sb_cregion c g lab W) (\p. cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))) Eb
     ==> smooth_map_on {p:real^(3,2)finite_sum | fstcart p IN W}
           (\p. a lab p * cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))) /\
         ns_jet_bound m {p:real^(3,2)finite_sum | fstcart p IN W}
           (\p. a lab p * cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))) (&2 pow m * Aa * Eb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`; `lab:num#(int#int#int)#bool`]
         NS_PF_SB_SUPPORT_OF_CUT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (ns_pf_sb_cregion c g lab W) /\
                open {p:real^(3,2)finite_sum | fstcart p IN W /\ ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab)} /\
                {p:real^(3,2)finite_sum | fstcart p IN W} =
                ns_pf_sb_cregion c g lab W UNION
                {p | fstcart p IN W /\ ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab)} /\
                ns_pf_sb_cregion c g lab W SUBSET ns_ldom (ns69_h c) /\
                (!p. p IN {p:real^(3,2)finite_sum | fstcart p IN W /\
                                                    ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab)}
                     ==> (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p = vec 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_CREGION_OPEN] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `{p:real^(3,2)finite_sum | fstcart p IN W /\ ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab)} =
                    {p | fstcart p IN W} INTER {p | sndcart p IN (UNIV DIFF ns_rect c g (ns69g_r0 g) lab)}`
      SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_FST_PRE] THEN
      MATCH_MP_TAC NS_PF_SB_PH_OPEN_SNDCART THEN REWRITE_TAC[GSYM closed; NS_PF_CLASSES_CLOSED_RECT];
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_pf_sb_cregion] THEN SET_TAC[];
      REWRITE_TAC[ns_pf_sb_cregion; SUBSET; IN_ELIM_THM; ns_ldom] THEN ASM SET_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `O1 = ns_pf_sb_cregion c g lab W` THEN
  ABBREV_TAC `Z = {p:real^(3,2)finite_sum | fstcart p IN W /\ ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab)}` THEN
  SUBGOAL_THEN `smooth_map_on (O1:real^(3,2)finite_sum->bool)
                  (\p. (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p *
                       cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_CMUL_SMOOTH THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (Z:real^(3,2)finite_sum->bool)
                  (\p. (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p *
                       cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\p:real^(3,2)finite_sum. vec 0:complex` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST; COMPLEX_VEC_0; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SMOOTH_UNION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; IN_UNION] THEN MAP_EVERY X_GEN_TAC [`l:num list`; `p:real^(3,2)finite_sum`] THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL [`m:num`; `O1:real^(3,2)finite_sum->bool`;
                   `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`;
                   `\p:real^(3,2)finite_sum. cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))`;
                   `Aa:real`; `Eb:real`] NS_PF_SB_JET_CMUL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_PF_SB_JET_BOUND_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[ns_jet_bound] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`l:num list`; `Z:real^(3,2)finite_sum->bool`;
                   `\p. (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p *
                        cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))`;
                   `p:real^(3,2)finite_sum`] NS_PF_SB_ITER_ZERO_OPEN) THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; NORM_0; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    DISCH_THEN(K ALL_TAC) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS]]);;

print_string "NS_PF_SB_F24_LOADED\n";;

(* ========================================================================= *)
(* Fragment f25: the wave term of one label and harmonic, decomposed as      *)
(* Re(V_i(lpt) e^(i N theta)) e_i with the chart functions V_i = a_i e^(i    *)
(* crem); product jets of such terms.                                        *)
(* ========================================================================= *)

let ns_pf_sb_wv = new_definition
 `ns_pf_sb_wv (c:ns69ctx) (g:ns69geo) us
              (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (m:int) i p =
    f lab m i p * cexp(ii * Cx(ns_pf_sb_crem c g us lab m p))`;;

let ns_pf_sb_ang = new_definition
 `ns_pf_sb_ang (c:ns69ctx) (g:ns69geo) us lab (m:int) (z:real^(3,1)finite_sum) =
    cexp(ii * Cx(ns_pf_sb_aint c g us lab m * ns_angle z))`;;

let NS_PF_SB_WTERM_DECOMP = prove
 (`!(c:ns69ctx) (g:ns69geo) us (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    lab (m:int) (z:real^(3,1)finite_sum) (y:real^2).
     ns_wave_term (ns_kmphase c g us lab m z y)
                  (\i. f lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z) =
     drop(lift(Re(ns_pf_sb_wv c g us f lab m 1 (ns_lpt2 (ns69_h c) (ns_lband lab) z y) *
                  ns_pf_sb_ang c g us lab m z))) % ns_er (fstcart z) +
     drop(lift(Re(ns_pf_sb_wv c g us f lab m 2 (ns_lpt2 (ns69_h c) (ns_lband lab) z y) *
                  ns_pf_sb_ang c g us lab m z))) % ns_eth (fstcart z) +
     drop(lift(Re(ns_pf_sb_wv c g us f lab m 3 (ns_lpt2 (ns69_h c) (ns_lband lab) z y) *
                  ns_pf_sb_ang c g us lab m z))) % basis 3`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NS_PF_SB_WAVE_TERM_EQ; NS_PF_SB_KMPHASE_SPLIT; NS_PF_SB_CEXP_SPLIT; ns_pf_sb_wv;
              ns_pf_sb_ang] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* Jets of Re(V E) times a frame.                                            *)
let NS_PF_SB_TERM3_JETS = prove
 (`!m s (V:real^M->complex) (E:real^M->complex) (Fr:real^M->real^N) A B D.
     open s /\ smooth_map_on s V /\ smooth_map_on s E /\ smooth_map_on s Fr /\
     ns_jet_bound m s V A /\ ns_jet_bound m s E B /\ ns_jet_bound m s Fr D
     ==> smooth_map_on s (\z. drop(lift(Re(V z * E z))) % Fr z) /\
         ns_jet_bound m s (\z. drop(lift(Re(V z * E z))) % Fr z) (&2 pow m * (&2 pow m * A * B) * D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on s (\z:real^M. lift(Re((V:real^M->complex) z * (E:real^M->complex) z)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:real^M->bool`; `\z:real^M. (V:real^M->complex) z * (E:real^M->complex) z`]
           NS_PF_SB_RE_SMOOTH) THEN ASM_SIMP_TAC[NS_PF_SB_CMUL_SMOOTH];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MP_TAC(ISPECL [`m:num`; `s:real^M->bool`; `\z:real^M. (V:real^M->complex) z * (E:real^M->complex) z`;
                 `&2 pow m * A * B`] NS_PF_SB_JET_RE) THEN
  ASM_SIMP_TAC[NS_PF_SB_CMUL_SMOOTH] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC NS_PF_SB_JET_CMUL THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_SB_F25_LOADED\n";;

(* Chart points of band windows lie in a fixed base-jet region.              *)
let NS_PF_SB_CHART_COORD_BOUNDS = prove
 (`!h (x:real^3). &0 < h /\ h < &1 / &2 /\ &0 < x$3 /\ ns_qs h x < &4
     ==> abs(x$2) < &2 /\ x$3 < &4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_LOWER) THEN
  MP_TAC(SPECL [`h:real`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ns_qs h x < &4` THEN REWRITE_TAC[ns_qs] THEN
  ABBREV_TAC `q = ns_q h ((x:real^3)$2) ((x:real^3)$3)` THEN REPEAT STRIP_TAC THENL
   [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `((x:real^3)$2) pow 2 < q rpow (&1 - &2 * h)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < q rpow (&1 - &2 * h)` ASSUME_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `q rpow (&2 * h - &1) = inv(q rpow (&1 - &2 * h))` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM RPOW_NEG] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `((x:real^3)$2) pow 2 * inv(q rpow (&1 - &2 * h)) < &1` THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LT_LDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `q rpow (&1 - &2 * h) <= &4` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&4) rpow (&1 - &2 * h)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `(&4) rpow &1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_LE_REFL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `((x:real^3)$2) pow 2 < &2 pow 2` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LT_SQUARE_ABS] THEN REAL_ARITH_TAC);;

let NS_PF_SB_BNBHD_WREG = prove
 (`!h n R1 R2 (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ &0 < R1 /\ z IN ns_pf_sb_bnbhd h n R1 R2
     ==> ns_chart h n (ns_mer z) IN
         ns_pf_phase_wreg h (sqrt R1 / &2) (sqrt R2 + &1) (&2) (&4) (&1 / &4) (&4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_sb_bnbhd; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `z:real^(3,1)finite_sum`] NS_PF_SB_QS_CHART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `x = ns_chart h n (ns_mer z)` THEN
  SUBGOAL_THEN `(x:real^3)$1 = sqrt(ns_rr2 (z:real^(3,1)finite_sum) / ns_bQ n) /\
                &0 < x$3` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[NS_PF_SB_CHART_MER; VECTOR_3; SQRT_DIV] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_SUB_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &4 < ns_qs h x /\ ns_qs h x < &4` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `x:real^3`] NS_PF_SB_CHART_COORD_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `R1 < ns_rr2 (z:real^(3,1)finite_sum) / ns_bQ n /\ ns_rr2 z / ns_bQ n < R2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt R1 / &2 < (x:real^3)$1 /\ (x:real^3)$1 < sqrt R2 + &1` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `sqrt R1` THEN CONJ_TAC THENL
       [MP_TAC(SPEC `R1:real` SQRT_POS_LT) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `sqrt R2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC SQRT_MONO_LT THEN ASM_REWRITE_TAC[];
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_phase_wreg; ns_pf_phase_gam; ns_pf_phase_vbox; IN_ELIM_THM; PASTECART_IN_PCROSS;
              IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3; DIMINDEX_1; FORALL_1; GSYM drop; LIFT_DROP] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`abs((x:real^3)$2) < &2`; `&0 < (x:real^3)$3`] THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_SB_F25B_LOADED\n";;

let NS_PF_SB_ONE_LE_MUL = prove
 (`!a b. &1 <= a /\ &1 <= b ==> &1 <= a * b`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC);;

(* One harmonic and component of a label term, physical jets on the band    *)
(* window: V o lpt (Q^(-4M)) times the angle factor (Q^(-M)) times a frame.  *)
let NS_PF_SB_TERMPHYS = prove
 (`!h R1 R2 M. &0 < h /\ h < &1 / &100 /\ &0 < R1 /\ R1 < R2
     ==> ?C J. &1 <= C /\ &0 <= J /\
               !n (V:real^(3,2)finite_sum->complex) Av t N (Fr:real^(3,1)finite_sum->real^3) Cf.
                 4 <= n /\ open t /\ smooth_map_on t V /\ &0 <= Av /\
                 (!l p. ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ LENGTH l <= M /\ p IN t
                        ==> norm(iterated_partial l V p) <= Av) /\
                 (!z. z IN ns_pf_sb_bnbhd h n R1 R2 ==> ns_lpt h n z IN t) /\
                 integer N /\
                 smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} Fr /\ &0 <= Cf /\
                 ns_jet_bound M (ns_pf_sb_bnbhd h n R1 R2) Fr (Cf * ns_bQ n rpow (--(&M)))
                 ==> smooth_map_on (ns_pf_sb_bnbhd h n R1 R2)
                       (\z. drop(lift(Re(V(ns_lpt h n z) * cexp(ii * Cx(N * ns_angle z))))) % Fr z) /\
                     ns_jet_bound M (ns_pf_sb_bnbhd h n R1 R2)
                       (\z. drop(lift(Re(V(ns_lpt h n z) * cexp(ii * Cx(N * ns_angle z))))) % Fr z)
                       (C * Av * (&1 + abs N * J) pow M * Cf * ns_bQ n rpow (--(&6 * &M)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `R1:real`; `R2:real`; `M:num`] (INST_TYPE [`:2`,`:N`] NS_PF_SB_LPT_COMPOSE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `CL:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:real`; `R1:real`; `R2:real`; `M:num`] NS_PF_SB_ANGLE_PHYS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `CA:real` (X_CHOOSE_THEN `J:real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`&2 pow M * &2 pow M * CL * (CA + &1) * &2 pow (M * M)`; `J:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC NS_PF_SB_ONE_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_POW_LE_1) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `V:real^(3,2)finite_sum->complex`; `Av:real`; `t:real^(3,2)finite_sum->bool`;
                       `N:real`; `Fr:real^(3,1)finite_sum->real^3`; `Cf:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `R1:real`; `R2:real`] NS_PF_SB_BNBHD) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `U = ns_pf_sb_bnbhd h n R1 R2` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `V:real^(3,2)finite_sum->complex`; `Av:real`;
                                `t:real^(3,2)finite_sum->bool`; `U:real^(3,1)finite_sum->bool`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `N:real`]) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on U ((V:real^(3,2)finite_sum->complex) o ns_lpt h n) /\
                smooth_map_on U (\z:real^(3,1)finite_sum. cexp(ii * Cx(N * ns_angle z))) /\
                smooth_map_on U (Fr:real^(3,1)finite_sum->real^3)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `U SUBSET {z:real^(3,1)finite_sum | &0 < ns_rr2 z}` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `t:real^(3,2)finite_sum->bool` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC NS_PF_SB_LPT_SMOOTH_ON THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
      ASM_SIMP_TAC[NS_PF_SB_ANGLE_FACTOR_SMOOTH];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `U:real^(3,1)finite_sum->bool`; `(V:real^(3,2)finite_sum->complex) o ns_lpt h n`;
                 `\z:real^(3,1)finite_sum. cexp(ii * Cx(N * ns_angle z))`; `Fr:real^(3,1)finite_sum->real^3`;
                 `CL * Av * ns_bQ n rpow (--(&4 * &M))`;
                 `CA * (&2 pow (M * M) * (&1 + abs N * J) pow M) * ns_bQ n rpow (--(&M))`;
                 `Cf * ns_bQ n rpow (--(&M))`] NS_PF_SB_TERM3_JETS) THEN
  ASM_REWRITE_TAC[o_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `&2 pow M * (&2 pow M * (CL * Av * ns_bQ n rpow (--(&4 * &M))) *
              (CA * (&2 pow (M * M) * (&1 + abs N * J) pow M) * ns_bQ n rpow (--(&M)))) *
              (Cf * ns_bQ n rpow (--(&M)))` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_bQ n rpow (--(&6 * &M)) =
                ns_bQ n rpow (--(&4 * &M)) * ns_bQ n rpow (--(&M)) * ns_bQ n rpow (--(&M))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 pow M * &2 pow M * CL * Av * &2 pow (M * M) * (&1 + abs N * J) pow M * Cf *
                       ns_bQ n rpow (--(&4 * &M)) * ns_bQ n rpow (--(&M)) * ns_bQ n rpow (--(&M))`
  ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POS; RPOW_POS_LE; REAL_LT_IMP_LE] THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC(GEN_ALL(REAL_ARITH `a = x * ca /\ b = x * (ca + &1) /\ x * ca <= x * (ca + &1) ==> a <= b`)) THEN
  EXISTS_TAC `&2 pow M * &2 pow M * CL * Av * &2 pow (M * M) * (&1 + abs N * J) pow M * Cf *
              ns_bQ n rpow (--(&4 * &M)) * ns_bQ n rpow (--(&M)) * ns_bQ n rpow (--(&M))` THEN
  EXISTS_TAC `CA:real` THEN REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC; REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f26: cut classes with a per-label envelope sup.  Scaling a cut   *)
(* class by positive label constants; edge vanishing and uniform jets on the *)
(* chart domain with the bound C eps^alpha S^b Psup lab (generic weights,    *)
(* e.g. exp(-c S) P0).                                                       *)
(* ========================================================================= *)

let NS_PF_SB_WCUT_SCALE = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) K.
     ns69_fixed c /\ (!lab. &0 < K lab) /\ ns_wcls_cut c g P alpha a
     ==> ns_wcls_cut c g (\lab v. P lab v / K lab) alpha (\lab p. inv(K lab) % a lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c)) /\ (!lab. open(ns_Edom c g lab))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ns_wcls_cut c g P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N)` THEN
  REWRITE_TAC[ns_wcls_cut; ns_wcls; ns_cdesc] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "e") (LABEL_TAC "w"))
    (CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "d"))) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "e" (MP_TAC o C MP (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c g`) o
                  SPEC `lab:num#(int#int#int)#bool`) THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
    REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    USE_THEN "w" (MP_TAC o REWRITE_RULE[ns_wbound]) THEN
    DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "b"))) THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "c" (MP_TAC o C MP (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c g`) o
                  SPEC `lab:num#(int#int#int)#bool`) THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:real^(3,2)finite_sum) IN ns_Ecl c g lab` THEN SIMP_TAC[ns_Ecl; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:num list`; `ns_ldom (ns69_h c)`; `inv((K:num#(int#int#int)#bool->real) lab)`;
                   `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab`]
           NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real^(3,2)finite_sum`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "b" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `&0 < (K:num#(int#int#int)#bool->real) lab` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NORM_MUL] THEN ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < x ==> abs x = x`] THEN
    TRANS_TAC REAL_LE_TRANS
     `inv((K:num#(int#int#int)#bool->real) lab) *
      (C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
       (ns_bS (ns_lband lab) * ns_shelld c x) pow b *
       sqrt(ns_shellw c x) * (P:num#(int#int#int)#bool->real->real) lab (ns_vcoord c g lab (sndcart x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= y`) THEN REAL_ARITH_TAC];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "c" (MP_TAC o C MP (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c g`) o
                  SPEC `lab:num#(int#int#int)#bool`) THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC NS_PF_CLASSES_ZPER_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
    USE_THEN "d" (MP_TAC o C MP (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c g`) o
                  SPEC `lab:num#(int#int#int)#bool`) THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`; `k:real^2`]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let NS_PF_SB_CUT_ZERO_EDGE_GEN = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N)
    (Psup:num#(int#int#int)#bool->real) lab p.
     ns69_fixed c /\ ns_slot_system c g /\ (!lab. &0 < Psup lab) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < P lab v /\ P lab v <= Psup lab) /\
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\
     p IN ns_ldom (ns69_h c) /\ ~(p IN ns_cshell c)
     ==> a lab p = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                 `Psup:num#(int#int#int)#bool->real`] NS_PF_SB_WCUT_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `\lab v. (P:num#(int#int#int)#bool->real->real) lab v /
                                                     (Psup:num#(int#int#int)#bool->real) lab`;
                 `alpha:real`;
                 `\lab p. inv((Psup:num#(int#int#int)#bool->real) lab) %
                          (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p`;
                 `&1`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_SB_CUT_ZERO_EDGE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`lab':num#(int#int#int)#bool`; `v:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`lab':num#(int#int#int)#bool`; `v:real`]) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (Psup:num#(int#int#int)#bool->real) lab'` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_MUL_LID];
    REWRITE_TAC[VECTOR_MUL_EQ_0; REAL_INV_EQ_0] THEN
    SUBGOAL_THEN `~((Psup:num#(int#int#int)#bool->real) lab = &0)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[REAL_LT_IMP_NZ]]);;

(* Cut classes, per-label envelope sup: uniform jets on the chart domain.    *)
let NS_PF_SB_WCUT_JETS_GEN = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N)
    (Psup:num#(int#int#int)#bool->real).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ ns_slot_system c g /\ (!lab. &0 < Psup lab) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < P lab v /\ P lab v <= Psup lab) /\
     ns_wcls_cut c g P alpha a
     ==> !m. ?C b. &0 <= C /\
               !lab. lab IN ns_labels c g
                     ==> ns_jet_bound m (ns_ldom (ns69_h c)) (a lab)
                           (C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                            ns_bS (ns_lband lab) pow b * Psup lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `ns_wcls_cut c g P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N)` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[ns_wcls_cut; ns_wcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "cut") ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`\lab:num#(int#int#int)#bool.
       {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
              &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}`;
    `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_shelld c`;
    `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
       sqrt(ns_shellw c p) * (P:num#(int#int#int)#bool->real->real) lab (ns_vcoord c g lab (sndcart p))`;
    `alpha:real`; `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`]
   NS_PF_CLASSES_WB_UNIFORM) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_CLASSES_GROWTH THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
        REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN UNDISCH_TAC `1 <= ns69g_n0 g` THEN ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[SQRT_POS_LE] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
          FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`;
                                        `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))`]) THEN
          ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]];
      GEN_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) o SPEC `m:num`) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `b:num`] NS_PF_SB_SHELL_WEIGHT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`C * W:real`; `b:num`] THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[ns_jet_bound] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) (ns_lband lab) rpow alpha /\ &0 <= ns_bS (ns_lband lab) pow b`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (Psup:num#(int#int#int)#bool->real) lab` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (C * W) * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                       ns_bS (ns_lband lab) pow b * (Psup:num#(int#int#int)#bool->real) lab` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) ((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab)`
  ASSUME_TAC THENL
   [USE_THEN "cut" (MP_TAC o C MP (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c g`) o
                    SPEC `lab:num#(int#int#int)#bool`) THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`;
                   `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab`;
                   `l:num list`] NS_PF_SB_ITER_VANISH) THEN
    ASM_REWRITE_TAC[GSYM ns_cshell] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_CUT_ZERO_EDGE_GEN THEN
      MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                            `alpha:real`; `Psup:num#(int#int#int)#bool->real`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[NORM_0]]] THEN
  ASM_CASES_TAC `sndcart(p:real^(3,2)finite_sum) IN ns_rect c g (ns69g_r0 g) lab` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`l:num list`;
                   `{q:real^(3,2)finite_sum | ~(sndcart q IN ns_rect c g (ns69g_r0 g) lab)}`;
                   `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab`;
                   `p:real^(3,2)finite_sum`] NS_PF_SB_ITER_ZERO_OPEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `{q:real^(3,2)finite_sum | ~(sndcart q IN ns_rect c g (ns69g_r0 g) lab)} =
                      {q | sndcart q IN (UNIV DIFF ns_rect c g (ns69g_r0 g) lab)}` SUBST1_TAC THENL
         [SET_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
        REWRITE_TAC[GSYM closed; NS_PF_CLASSES_CLOSED_RECT] THEN
        SIMP_TAC[LINEAR_SNDCART; LINEAR_CONTINUOUS_AT];
        X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                       `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                       `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_SUPPORT) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[NORM_0]]] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart(p:real^(3,2)finite_sum)`] NS_PF_CLASSES_VCOORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Ecl c g lab` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_Ecl; IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`;
                                `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  ABBREV_TAC `Pv = (P:num#(int#int#int)#bool->real->real) lab (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))` THEN
  ABBREV_TAC `ep = ns_beps (ns69_h c) (ns_lband lab) rpow alpha` THEN
  ABBREV_TAC `Sb = ns_bS (ns_lband lab) pow b` THEN
  ABBREV_TAC `db = ns_shelld c p pow b` THEN
  ABBREV_TAC `sw = sqrt(ns_shellw c p)` THEN
  SUBGOAL_THEN `C * ep * (Sb * db) * sw * Pv = (C * ep * Sb) * ((db * sw) * Pv)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(C * W) * ep * Sb * (Psup:num#(int#int#int)#bool->real) lab = (C * ep * Sb) * (W * Psup lab)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN EXPAND_TAC "db" THEN EXPAND_TAC "sw" THEN
  REWRITE_TAC[SQRT_POS_LE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_SB_F26_LOADED\n";;

(* ========================================================================= *)
(* Fragment f29: generic jet tools for the wave assembly: constants, finite *)
(* vector sums, and the chart wave function of an amplitude given only by   *)
(* its support (no cut-class hypothesis).                                    *)
(* ========================================================================= *)

let NS_PF_SB_JET_CONST = prove
 (`!m s (v:real^N). ns_jet_bound m s (\x:real^M. v) (norm v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_jet_bound; NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[NORM_0; NORM_POS_LE; REAL_LE_REFL]);;

let NS_PF_SB_JET_VSUM_FIN = prove
 (`!m u (f:A->real^M->real^N) B k.
     FINITE k /\ open u /\
     (!i. i IN k ==> smooth_map_on u (f i) /\ ns_jet_bound m u (f i) (B i))
     ==> smooth_map_on u (\x. vsum k (\i. f i x)) /\
         ns_jet_bound m u (\x. vsum k (\i. f i x)) (sum k B)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT DISCH_TAC THEN REWRITE_TAC[VSUM_CLAUSES; SUM_CLAUSES; SMOOTH_MAP_ON_CONST] THEN
    MP_TAC(ISPECL [`m:num`; `u:real^M->bool`; `vec 0:real^N`] NS_PF_SB_JET_CONST) THEN
    REWRITE_TAC[NORM_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `k:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on u (\x. vsum k (\i. (f:A->real^M->real^N) i x)) /\
                ns_jet_bound m u (\x. vsum k (\i. f i x)) (sum k B)` STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on u ((f:A->real^M->real^N) a) /\ ns_jet_bound m u (f a) (B a)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; SUM_CLAUSES] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC NS_JET_BOUND_ADD THEN ASM_REWRITE_TAC[ETA_AX]]);;

print_string "NS_PF_SB_F29A_LOADED\n";;

(* The chart wave function of an amplitude known only through its support. *)
let NS_PF_SB_WV_JETS_G = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Wl:real^(3,2)finite_sum->complex) lab (mh:int)
    (W:real^3->bool) m Aa Eb.
     ns69_fixed c /\ ns_slot_system c g /\
     smooth_map_on (ns_ldom (ns69_h c)) Wl /\
     (!p. ~(Wl p = vec 0) ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab) /\
     open W /\ W SUBSET ns_cdom (ns69_h c) /\ &0 <= Aa /\ &0 <= Eb /\
     ns_jet_bound m (ns_ldom (ns69_h c)) Wl Aa /\
     smooth_map_on (ns_pf_sb_cregion c g lab W) (\p. cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))) /\
     ns_jet_bound m (ns_pf_sb_cregion c g lab W) (\p. cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))) Eb
     ==> smooth_map_on {p:real^(3,2)finite_sum | fstcart p IN W}
           (\p. Wl p * cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))) /\
         ns_jet_bound m {p:real^(3,2)finite_sum | fstcart p IN W}
           (\p. Wl p * cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))) (&2 pow m * Aa * Eb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `open (ns_pf_sb_cregion c g lab W) /\
                open {p:real^(3,2)finite_sum | fstcart p IN W /\ ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab)} /\
                {p:real^(3,2)finite_sum | fstcart p IN W} =
                ns_pf_sb_cregion c g lab W UNION
                {p | fstcart p IN W /\ ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab)} /\
                ns_pf_sb_cregion c g lab W SUBSET ns_ldom (ns69_h c) /\
                (!p. p IN {p:real^(3,2)finite_sum | fstcart p IN W /\
                                                    ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab)}
                     ==> (Wl:real^(3,2)finite_sum->complex) p = vec 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_CREGION_OPEN] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `{p:real^(3,2)finite_sum | fstcart p IN W /\ ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab)} =
                    {p | fstcart p IN W} INTER {p | sndcart p IN (UNIV DIFF ns_rect c g (ns69g_r0 g) lab)}`
      SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_FST_PRE] THEN
      MATCH_MP_TAC NS_PF_SB_PH_OPEN_SNDCART THEN REWRITE_TAC[GSYM closed; NS_PF_CLASSES_CLOSED_RECT];
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_pf_sb_cregion] THEN SET_TAC[];
      REWRITE_TAC[ns_pf_sb_cregion; SUBSET; IN_ELIM_THM; ns_ldom] THEN ASM SET_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `O1 = ns_pf_sb_cregion c g lab W` THEN
  ABBREV_TAC `Z = {p:real^(3,2)finite_sum | fstcart p IN W /\ ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab)}` THEN
  SUBGOAL_THEN `smooth_map_on (O1:real^(3,2)finite_sum->bool)
                  (\p. (Wl:real^(3,2)finite_sum->complex) p *
                       cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_CMUL_SMOOTH THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (Z:real^(3,2)finite_sum->bool)
                  (\p. (Wl:real^(3,2)finite_sum->complex) p *
                       cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\p:real^(3,2)finite_sum. vec 0:complex` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST; COMPLEX_VEC_0; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SMOOTH_UNION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; IN_UNION] THEN MAP_EVERY X_GEN_TAC [`l:num list`; `p:real^(3,2)finite_sum`] THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL [`m:num`; `O1:real^(3,2)finite_sum->bool`;
                   `Wl:real^(3,2)finite_sum->complex`;
                   `\p:real^(3,2)finite_sum. cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))`;
                   `Aa:real`; `Eb:real`] NS_PF_SB_JET_CMUL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_PF_SB_JET_BOUND_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[ns_jet_bound] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`l:num list`; `Z:real^(3,2)finite_sum->bool`;
                   `\p. (Wl:real^(3,2)finite_sum->complex) p *
                        cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))`;
                   `p:real^(3,2)finite_sum`] NS_PF_SB_ITER_ZERO_OPEN) THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; NORM_0; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    DISCH_THEN(K ALL_TAC) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS]]);;

print_string "NS_PF_SB_F29_LOADED\n";;

(* ========================================================================= *)
(* Fragment f30: label constants bounded uniformly over all labels of the   *)
(* fixed geometry (eventual bound plus finitely many low labels), and the   *)
(* numeric band bounds used by the wave estimates.                           *)
(* ========================================================================= *)

let NS_PF_SB_WITHN0_LCONST = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns_lp c (ns69g_with_n0 g n1) = ns_lp c g /\
     ns_lpz c (ns69g_with_n0 g n1) = ns_lpz c g /\
     ns_lx0 c (ns69g_with_n0 g n1) = ns_lx0 c g`,
  REWRITE_TAC[FUN_EQ_THM; ns_lp; ns_lpz; ns_lx0; ns_lptil; ns_lBs; ns_llam0; ns_lF0; ns_lN; ns_lK;
              ns_Ls; NS_PF_LABELS_WITH_N0]);;

let NS_PF_SB_LABELS_WITHN0_IN = prove
 (`!(c:ns69ctx) (g:ns69geo) n1 lab.
     lab IN ns_labels c g /\ n1 <= ns_lband lab ==> lab IN ns_labels c (ns69g_with_n0 g n1)`,
  REWRITE_TAC[ns_labels; IN_ELIM_THM; NS_PF_LABELS_WITH_N0] THEN MESON_TAC[]);;

let NS_PF_SB_BQ_STRICT = prove
 (`!m n. m < n ==> ns_bQ n < ns_bQ m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bQ] THEN MATCH_MP_TAC REAL_LT_INV2 THEN
  SIMP_TAC[REAL_POW_LT; REAL_ARITH `&0 < &2`] THEN MATCH_MP_TAC REAL_POW_MONO_LT THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_SB_LCONST_ALL = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ?Cl. &0 <= Cl /\
              !lab. lab IN ns_labels c g
                    ==> abs(ns_lp c g us lab) + abs(ns_lpz c g us lab) + abs(ns_lx0 c g us lab) <= Cl`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_LABEL_CONST_BOUNDS) THEN
  REWRITE_TAC[ns_eventually_g] THEN BETA_TAC THEN REWRITE_TAC[NS_PF_SB_WITHN0_LCONST] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N + ns69g_n0 g`) THEN REWRITE_TAC[LE_ADD] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (LABEL_TAC "hi")) THEN
  UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\lab C. abs(ns_lp c g us lab) + abs(ns_lpz c g us lab) + abs(ns_lx0 c g us lab) <= C`;
    `{lab | lab IN ns_labels c g /\ ns_bQ (N + ns69g_n0 g) < ns_bQ (ns_lband lab)}`]
   NS_PF_SB_PH_FINITE_UNIFORM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_LABELS_NEAR_FINITE THEN ASM_REWRITE_TAC[NS_PF_LABELS_BQ_POS];
      REPEAT GEN_TAC THEN BETA_TAC THEN REAL_ARITH_TAC;
      GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN MESON_TAC[REAL_LE_REFL]];
    BETA_TAC THEN DISCH_THEN(X_CHOOSE_THEN `C2:real` (LABEL_TAC "lo"))] THEN
  EXISTS_TAC `abs C1 + abs C2` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC `N + ns69g_n0 g <= ns_lband lab` THENL
   [USE_THEN "hi" (MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
    ANTS_TAC THENL [MATCH_MP_TAC NS_PF_SB_LABELS_WITHN0_IN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(REAL_ARITH `&0 <= abs(ns_lBs c (ns69g_with_n0 g (N + ns69g_n0 g)) us lab)`) THEN
    REAL_ARITH_TAC;
    USE_THEN "lo" (MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SB_BQ_STRICT THEN
      UNDISCH_TAC `~(N + ns69g_n0 g <= ns_lband lab)` THEN ARITH_TAC;
      REAL_ARITH_TAC]]);;

print_string "NS_PF_SB_F30A_LOADED\n";;

let NS_PF_SB_BQ_LE1 = prove
 (`!n. ns_bQ n <= &1`,
  GEN_TAC THEN REWRITE_TAC[ns_bQ] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
  MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC);;

let NS_PF_SB_BQ_NEG_GE1 = prove
 (`!n e. &0 <= e ==> &1 <= ns_bQ n rpow (--e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_1_LE THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS];
    MATCH_MP_TAC RPOW_1_LE THEN ASM_SIMP_TAC[NS_PF_SB_BQ_LE1; REAL_LT_IMP_LE; NS_PF_LABELS_BQ_POS]]);;

let NS_PF_SB_KFREQ_LE = prove
 (`!h n. &0 < h
     ==> &1 <= ns_kfreq h n /\ ns_kfreq h n <= &2 * ns_bQ n rpow (--(h / &2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_beps h n rpow (--(&1 / &2)) = ns_bQ n rpow (--(h / &2))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_beps] THEN SIMP_TAC[RPOW_RPOW; NS_PF_LABELS_BQ_POS; REAL_LT_IMP_LE] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bQ n rpow (--(h / &2))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_BQ_NEG_GE1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_kfreq] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `--(ns_bQ n rpow (--(h / &2)))` FLOOR) THEN ASM_REAL_ARITH_TAC);;

let NS_PF_SB_CBAND_INV = prove
 (`!h n. &0 < h /\ h < &1 /\ 4 <= n
     ==> &0 < ns_cband h n /\ inv(ns_cband h n) <= ns_Tg * ns_bS n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_LABELS_ILEV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  REWRITE_TAC[real_pow] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_Tg pow (ns_ilev h n) /\ &0 < ns_bQ n rpow (&1 + h) /\ &0 < ns_bS n /\
                &1 < ns_Tg`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_LABELS_TG THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS];
      REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN
      REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      REWRITE_TAC[NS_PF_LABELS_TG]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cband] THEN CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  ABBREV_TAC `T0 = ns_Tg pow (ns_ilev h n)` THEN
  ABBREV_TAC `X = ns_bQ n rpow (&1 + h)` THEN
  ABBREV_TAC `S = ns_bS n` THEN
  UNDISCH_TAC `ns_bQ n rpow --(&1 + h) / S < ns_Tg * T0` THEN
  REWRITE_TAC[RPOW_NEG] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_INV_MUL] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  UNDISCH_TAC `inv X < (ns_Tg * T0) * S` THEN REAL_ARITH_TAC);;

let NS_PF_SB_ILEV_CLEV = prove
 (`!h. &0 <= h /\ h <= &1 ==> ?G. !n. 4 <= n ==> ns_ilev h n - ns_clev h n <= G`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `2 + ns_ilev h 4 + ns_ilev h 5` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[ns_clev] THEN
  ASM_CASES_TAC `6 <= n` THENL
   [MP_TAC(SPECL [`h:real`; `n - 2`; `n:num`] NS_PF_LABELS_ILEV_LIP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `6 <= n` THEN ARITH_TAC;
      UNDISCH_TAC `6 <= n` THEN ARITH_TAC];
    SUBGOAL_THEN `n = 4 \/ n = 5` (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [UNDISCH_TAC `~(6 <= n)` THEN UNDISCH_TAC `4 <= n` THEN ARITH_TAC; ARITH_TAC; ARITH_TAC]]);;

let NS_PF_SB_BS_BQ = prove
 (`!n. 4 <= n ==> ns_bS n * ns_bQ n <= &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bS; ns_bQ] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_SQ_LE_2POW) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &2 pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_LID]);;

(* Band value versus the point value of q, within a factor 4.                *)
let NS_PF_SB_BQ_VS_Q4 = prove
 (`!Q q e. &0 < Q /\ Q / &4 < q /\ q < &4 * Q ==> Q rpow e <= &4 rpow (abs e) * q rpow e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= e` THENL
   [ASM_SIMP_TAC[REAL_ARITH `&0 <= e ==> abs e = e`] THEN
    TRANS_TAC REAL_LE_TRANS `(&4 * q) rpow e` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[RPOW_MUL; REAL_LE_REFL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `~(&0 <= e) ==> abs e = --e`] THEN
  SUBGOAL_THEN `Q rpow e = inv(Q rpow (--e)) /\ q rpow e = inv(q rpow (--e))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[GSYM RPOW_NEG; REAL_NEG_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN `&4 rpow (--e) * inv(q rpow (--e)) = inv((q / &4) rpow (--e))` SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_DIV; real_div; REAL_INV_MUL; REAL_INV_INV; RPOW_INV] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_SB_F30_LOADED\n";;

(* ========================================================================= *)
(* Fragment f31: chart wave functions of all labels with uniform constants.  *)
(* The label base-jet region lwreg (the image of the label band windows),   *)
(* the crude bound of the remainder phase jets by Q^(-2) (all label         *)
(* constants bounded, k ~ Q^(-h/2), 1/eps <= 1/Q, 1/c <= Tg S <= Tg / Q),   *)
(* and the chart wave function a e^(i crem) of a supported amplitude.       *)
(* ========================================================================= *)

let ns_pf_sb_lwreg = new_definition
 `ns_pf_sb_lwreg (c:ns69ctx) =
    ns_pf_phase_wreg (ns69_h c) (sqrt(ns69_Xa c / &2) / &2) (sqrt(&4 * ns69_Xb c + &1) + &1)
                     (&2) (&4) (&1 / &4) (&4)`;;

let NS_PF_SB_LWREG_FACTS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> open (ns_pf_sb_lwreg c) /\ ns_pf_sb_lwreg c SUBSET ns_cdom (ns69_h c) /\
         (!x. x IN ns_pf_sb_lwreg c ==> &0 < x$1 /\ &0 < x$3) /\
         &0 < sqrt(ns69_Xa c / &2) / &2 /\
         sqrt(ns69_Xa c / &2) / &2 < sqrt(&4 * ns69_Xb c + &1) + &1 /\
         &0 < sqrt(&4 * ns69_Xb c + &1) + &1`,
  GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < sqrt(ns69_Xa c / &2) /\ sqrt(ns69_Xa c / &2) < sqrt(&4 * ns69_Xb c + &1) /\
                &0 <= sqrt(&4 * ns69_Xb c + &1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_MONO_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ns_pf_sb_lwreg c
        ==> &0 < x$1 /\ &0 < x$3 /\ &1 / &4 < ns_qs (ns69_h c) x /\ ns_qs (ns69_h c) x < &4`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^3` THEN REWRITE_TAC[ns_pf_sb_lwreg] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ns69_h c`; `sqrt(ns69_Xa c / &2) / &2`; `sqrt(&4 * ns69_Xb c + &1) + &1`;
                  `&2`; `&4`; `&1 / &4`; `&4`; `x:real^3`] NS_PF_SB_WREG_POS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_sb_lwreg] THEN MATCH_MP_TAC NS_PF_SB_WREG_OPEN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; ns_cdom; IN_ELIM_THM] THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_MESON_TAC[];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_SB_F31A_LOADED\n";;

(* The crude Q^(-2) bound of the remainder phase jet bound of CREM_JETS.     *)
let NS_PF_SB_KLAB_BOUND = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (mh:int) Cl Mh Ccr G A r2.
     ns69_fixed c /\ ns_slot_system c g /\ 4 <= ns_lband lab /\
     abs(ns_lp c g us lab) + abs(ns_lpz c g us lab) + abs(ns_lx0 c g us lab) <= Cl /\
     abs(real_of_int mh) <= Mh /\ &1 <= Ccr /\ &0 <= A /\ &0 <= r2 /\
     ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab) <= G
     ==> abs(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int mh) *
         ((abs(ns_lpz c g us lab / ns_beps (ns69_h c) (ns_lband lab)) + abs(ns_lx0 c g us lab)) *
          (&1 + &2 + abs r2) +
          Ccr * ((&3 * ns69g_r0 g + &2 * &6 pow (ns_ilev (ns69_h c) (ns_lband lab) -
                                                 ns_clev (ns69_h c) (ns_lband lab))) /
                 ns_cband (ns69_h c) (ns_lband lab)) *
          (abs(ns_lp c g us lab) + abs(ns_lpz c g us lab)) * A)
         <= (&2 * Mh * (&2 * Cl * (&3 + r2) +
                        Ccr * ((&3 * ns69g_r0 g + &2 * &6 pow G) * ns_Tg) * Cl * A)) *
            inv(ns_bQ (ns_lband lab)) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  ABBREV_TAC `n = ns_lband lab` THEN ABBREV_TAC `h = ns69_h c` THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_SB_KFREQ_LE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_SB_CBAND_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPEC `n:num` NS_PF_SB_BS_BQ) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` NS_PF_SB_BQ_LE1) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_bQ n <= ns_beps h n /\ &0 < ns_beps h n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_beps] THEN ASM_SIMP_TAC[RPOW_POS_LT] THEN
    TRANS_TAC REAL_LE_TRANS `ns_bQ n rpow &1` THEN CONJ_TAC THENL
     [REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_LE_REFL];
      MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bQ n rpow (--(h / &2)) <= inv(ns_bQ n)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `ns_bQ n rpow (--(&1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1; REAL_LE_REFL]];
    ALL_TAC] THEN
  ABBREV_TAC `P = inv(ns_bQ n)` THEN
  SUBGOAL_THEN `&1 <= P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bS n <= P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ONCE_REWRITE_TAC[REAL_ARITH `inv x = &1 / x`] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `inv(ns_beps h n) <= P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the four elementary bounds *)
  SUBGOAL_THEN `abs(ns_kfreq h n * real_of_int mh) <= &2 * Mh * P` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs(ns_kfreq h n) = ns_kfreq h n` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(&2 * P) * Mh` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_lpz c g us lab / ns_beps h n) + abs(ns_lx0 c g us lab) <= &2 * Cl * P`
  ASSUME_TAC THENL
   [REWRITE_TAC[real_div; REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs(inv(ns_beps h n)) = inv(ns_beps h n)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_INV] THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs(ns_lpz c g us lab) * inv(ns_beps h n) <= Cl * P` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `Cl <= Cl * P` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN MP_TAC(REAL_ARITH `&0 <= abs(ns_lp c g us lab) /\
        &0 <= abs(ns_lpz c g us lab) /\ &0 <= abs(ns_lx0 c g us lab)`) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&3 * ns69g_r0 g + &2 * &6 pow (ns_ilev h n - ns_clev h n)) / ns_cband h n <=
    ((&3 * ns69g_r0 g + &2 * &6 pow G) * ns_Tg) * P`
  ASSUME_TAC THENL
   [REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LE_MUL) THEN
      REWRITE_TAC[REAL_POS] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `x <= y ==> a + &2 * x <= a + &2 * y`) THEN
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      TRANS_TAC REAL_LE_TRANS `ns_Tg * ns_bS n` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC NS_PF_LABELS_TG THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_lp c g us lab) + abs(ns_lpz c g us lab) <= Cl` ASSUME_TAC THENL
   [MP_TAC(REAL_ARITH `&0 <= abs(ns_lx0 c g us lab)`) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* combine *)
  ABBREV_TAC `Vb = (&3 * ns69g_r0 g + &2 * &6 pow (ns_ilev h n - ns_clev h n)) / ns_cband h n` THEN
  ABBREV_TAC `Bv = (&3 * ns69g_r0 g + &2 * &6 pow G) * ns_Tg` THEN
  SUBGOAL_THEN `&0 <= Vb` ASSUME_TAC THENL
   [EXPAND_TAC "Vb" THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_POS] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Cl` ASSUME_TAC THENL
   [MP_TAC(REAL_ARITH `&0 <= abs(ns_lp c g us lab) /\
        &0 <= abs(ns_lpz c g us lab) /\ &0 <= abs(ns_lx0 c g us lab)`) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abs(ns_lpz c g us lab / ns_beps h n) + abs(ns_lx0 c g us lab)) * (&1 + &2 + abs r2) +
    Ccr * Vb * (abs(ns_lp c g us lab) + abs(ns_lpz c g us lab)) * A
    <= (&2 * Cl * (&3 + r2) + Ccr * Bv * Cl * A) * P`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 + &2 + abs r2 = &3 + r2` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(abs(ns_lpz c g us lab / ns_beps h n) + abs(ns_lx0 c g us lab)) * (&3 + r2) <=
      (&2 * Cl * P) * (&3 + r2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `Ccr * Vb * (abs(ns_lp c g us lab) + abs(ns_lpz c g us lab)) * A <= Ccr * (Bv * P) * Cl * A`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_2] THEN
  TRANS_TAC REAL_LE_TRANS `(&2 * Mh * P) * ((&2 * Cl * (&3 + r2) + Ccr * Bv * Cl * A) * P)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

print_string "NS_PF_SB_F31B_LOADED\n";;

let NS_PF_SB_KLAB_BOUND_K = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (mh:int) Cl Mh Ccr G A r2 Kc.
     ns69_fixed c /\ ns_slot_system c g /\ 4 <= ns_lband lab /\
     abs(ns_lp c g us lab) + abs(ns_lpz c g us lab) + abs(ns_lx0 c g us lab) <= Cl /\
     abs(real_of_int mh) <= Mh /\ &1 <= Ccr /\ &0 <= A /\ &0 <= r2 /\
     ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab) <= G /\
     &2 * Mh * (&2 * Cl * (&3 + r2) +
                Ccr * ((&3 * ns69g_r0 g + &2 * &6 pow G) * ns_Tg) * Cl * A) <= Kc
     ==> abs(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int mh) *
         ((abs(ns_lpz c g us lab / ns_beps (ns69_h c) (ns_lband lab)) + abs(ns_lx0 c g us lab)) *
          (&1 + &2 + abs r2) +
          Ccr * ((&3 * ns69g_r0 g + &2 * &6 pow (ns_ilev (ns69_h c) (ns_lband lab) -
                                                 ns_clev (ns69_h c) (ns_lband lab))) /
                 ns_cband (ns69_h c) (ns_lband lab)) *
          (abs(ns_lp c g us lab) + abs(ns_lpz c g us lab)) * A)
         <= Kc * inv(ns_bQ (ns_lband lab)) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `mh:int`;
                `Cl:real`; `Mh:real`; `Ccr:real`; `G:num`; `A:real`; `r2:real`] NS_PF_SB_KLAB_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]);;

let NS_PF_SB_NN_TAC =
  REPEAT(FIRST [ASM_REAL_ARITH_TAC;
                MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC;
                MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC;
                MATCH_MP_TAC REAL_POW_LE]);;

let NS_PF_SB_LWV_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us M Mh.
     ns69_setup c g us /\ &0 <= Mh
     ==> ?Cw. &0 <= Cw /\
           !lab (mh:int) (Wl:real^(3,2)finite_sum->complex) Aa.
             lab IN ns_labels c g /\ abs(real_of_int mh) <= Mh /\
             smooth_map_on (ns_ldom (ns69_h c)) Wl /\
             (!p. ~(Wl p = vec 0) ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab) /\
             &0 <= Aa /\ ns_jet_bound M (ns_ldom (ns69_h c)) Wl Aa
             ==> smooth_map_on {p:real^(3,2)finite_sum | fstcart p IN ns_pf_sb_lwreg c}
                   (\p. Wl p * cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))) /\
                 ns_jet_bound M {p:real^(3,2)finite_sum | fstcart p IN ns_pf_sb_lwreg c}
                   (\p. Wl p * cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p)))
                   (Cw * Aa * ns_bQ (ns_lband lab) rpow (--(&2 * &M)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `Cl:real` STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_LCONST_ALL) THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_LWREG_FACTS) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g /\ &0 < ns69g_r0 g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_geo_base; ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `sqrt(ns69_Xa c / &2) / &2`; `sqrt(&4 * ns69_Xb c + &1) + &1`;
                `&2`; `&4`; `&1 / &4`; `&4`; `SUC M`] NS_PF_SB_FG_ALL_JETS) THEN
  ASM_REWRITE_TAC[GSYM ns_pf_sb_lwreg] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `SUC M` NS_PF_SB_CREM_JETS) THEN
  DISCH_THEN(X_CHOOSE_THEN `Ccr:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "crem"))) THEN
  MP_TAC(SPEC `ns69_h c` NS_PF_SB_ILEV_CLEV) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `G:num`)] THEN
  MP_TAC NS_PF_LABELS_TG THEN DISCH_TAC THEN
  ABBREV_TAC `Kc = &2 * Mh * (&2 * Cl * (&3 + (sqrt(&4 * ns69_Xb c + &1) + &1)) +
                    Ccr * ((&3 * ns69g_r0 g + &2 * &6 pow G) * ns_Tg) * Cl * A)` THEN
  SUBGOAL_THEN `&0 <= Kc` ASSUME_TAC THENL [EXPAND_TAC "Kc" THEN NS_PF_SB_NN_TAC; ALL_TAC] THEN
  EXISTS_TAC `&2 pow M * &2 pow (M * M) * (&1 + Kc) pow M` THEN CONJ_TAC THENL
   [NS_PF_SB_NN_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `mh:int`; `Wl:real^(3,2)finite_sum->complex`;
                       `Aa:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `4 <= ns_lband lab` ASSUME_TAC THENL
   [UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
    REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN STRIP_TAC THEN
    UNDISCH_TAC `ns69g_n0 g <= ns_lband lab` THEN UNDISCH_TAC `4 <= ns69g_n0 g` THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `P = inv(ns_bQ (ns_lband lab))` THEN
  SUBGOAL_THEN `&1 <= P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC REAL_INV_1_LE THEN
    REWRITE_TAC[NS_PF_LABELS_BQ_POS; NS_PF_SB_BQ_LE1];
    ALL_TAC] THEN
  (* the remainder phase jets *)
  SUBGOAL_THEN `ns_jet_bound (SUC M) (ns_pf_sb_cregion c g lab (ns_pf_sb_lwreg c))
                  (\p. lift(ns_pf_sb_crem c g us lab mh p)) (Kc * P pow 2)`
  ASSUME_TAC THENL
   [USE_THEN "crem" (MP_TAC o SPECL
      [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `mh:int`;
       `sqrt(ns69_Xa c / &2) / &2`; `sqrt(&4 * ns69_Xb c + &1) + &1`; `&2`; `&4`; `&1 / &4`; `&4`;
       `A:real`]) THEN
    REWRITE_TAC[GSYM ns_pf_sb_lwreg] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
    FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN REWRITE_TAC[th]) THEN
    EXPAND_TAC "P" THEN MATCH_MP_TAC NS_PF_SB_KLAB_BOUND_K THEN
    MAP_EVERY EXISTS_TAC [`Cl:real`; `Mh:real`; `G:num`] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN EXPAND_TAC "Kc" THEN REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `mh:int`;
                `ns_pf_sb_lwreg c`; `M:num`; `Kc * P pow 2`] NS_PF_SB_EXP_CREM_JETS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    STRIP_TAC] THEN
  SUBGOAL_THEN `&2 pow (M * M) * (&1 + Kc * P pow 2) pow M <=
                &2 pow (M * M) * (&1 + Kc) pow M * P pow (2 * M)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_POW_POW; GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= P pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `Kc * &1 <= Kc * P pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Wl:real^(3,2)finite_sum->complex`;
                `lab:num#(int#int#int)#bool`; `mh:int`; `ns_pf_sb_lwreg c`; `M:num`; `Aa:real`;
                `&2 pow (M * M) * (&1 + Kc) pow M * P pow (2 * M)`] NS_PF_SB_WV_JETS_G) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [NS_PF_SB_NN_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_JET_BOUND_LE THEN
    EXISTS_TAC `&2 pow (M * M) * (&1 + Kc * P pow 2) pow M` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_bQ (ns_lband lab) rpow (--(&2 * &M)) = P pow (2 * M)` SUBST1_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[RPOW_NEG; REAL_OF_NUM_MUL; RPOW_POW; REAL_POW_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `&2 pow M * Aa * &2 pow (M * M) * (&1 + Kc) pow M * P pow (2 * M)` THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

print_string "NS_PF_SB_F31_LOADED\n";;

(* ========================================================================= *)
(* Fragment f32: physical jets of one harmonic and frame component of a     *)
(* label wave term, uniformly over all labels: C A Q^(-9M) on the label     *)
(* band windows (TERMPHYS with the chart bound of f31 and |N| <= C / Q).    *)
(* ========================================================================= *)

let NS_PF_SB_BQ_NEG_MUL = prove
 (`!n a b. ns_bQ n rpow (--(&a * &b)) = inv(ns_bQ n) pow (a * b)`,
  REWRITE_TAC[RPOW_NEG; REAL_OF_NUM_MUL; RPOW_POW; REAL_POW_INV]);;

let NS_PF_SB_KFREQ_LE_P = prove
 (`!h n. &0 < h /\ h <= &2 ==> ns_kfreq h n <= &2 * inv(ns_bQ n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_SB_KFREQ_LE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&2 * ns_bQ n rpow (--(h / &2))` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  TRANS_TAC REAL_LE_TRANS `ns_bQ n rpow (--(&1))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_MONO_INV THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS; NS_PF_SB_BQ_LE1] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1; REAL_LE_REFL]]);;

let NS_PF_SB_AINT_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab m.
     ns_pf_sb_aint c g us lab m =
     real_of_int m * ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_sb_aint; ns_lp] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_KFREQ_POS) THEN CONV_TAC REAL_FIELD);;

let NS_PF_SB_AINT_BOUND = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (mh:int) Mh Cl.
     ns69_fixed c /\ abs(real_of_int mh) <= Mh /\ abs(ns_lp c g us lab) <= Cl
     ==> abs(ns_pf_sb_aint c g us lab mh) <= (&2 * Mh * Cl) * inv(ns_bQ (ns_lband lab))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  REWRITE_TAC[NS_PF_SB_AINT_EQ; REAL_ABS_MUL] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_KFREQ_LE_P) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_KFREQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(ns_kfreq (ns69_h c) (ns_lband lab)) = ns_kfreq (ns69_h c) (ns_lband lab)`
  SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * Mh * Cl) * inv(ns_bQ (ns_lband lab)) =
                Mh * (&2 * inv(ns_bQ (ns_lband lab))) * Cl` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_SB_F32A_LOADED\n";;

let NS_PF_SB_LTERM_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us M Mh.
     ns69_setup c g us /\ &0 <= Mh
     ==> ?Ct. &0 <= Ct /\
           !(f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (mh:int) i Aa
            (Fr:real^(3,1)finite_sum->real^3).
             lab IN ns_labels c g /\ abs(real_of_int mh) <= Mh /\
             smooth_map_on (ns_ldom (ns69_h c)) (f lab mh i) /\
             (!p. ~(f lab mh i p = vec 0)
                  ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab) /\
             &0 <= Aa /\ ns_jet_bound M (ns_ldom (ns69_h c)) (f lab mh i) Aa /\
             (Fr = (\z. ns_er (fstcart z)) \/ Fr = (\z. ns_eth (fstcart z)) \/ Fr = (\z. basis 3))
             ==> smooth_map_on (ns_pf_sb_bnbhd (ns69_h c) (ns_lband lab) (ns69_Xa c / &2)
                                 (&4 * ns69_Xb c + &1))
                   (\z. drop(lift(Re(ns_pf_sb_wv c g us f lab mh i (ns_lpt (ns69_h c) (ns_lband lab) z) *
                                     ns_pf_sb_ang c g us lab mh z))) % Fr z) /\
                 ns_jet_bound M (ns_pf_sb_bnbhd (ns69_h c) (ns_lband lab) (ns69_Xa c / &2)
                                  (&4 * ns69_Xb c + &1))
                   (\z. drop(lift(Re(ns_pf_sb_wv c g us f lab mh i (ns_lpt (ns69_h c) (ns_lband lab) z) *
                                     ns_pf_sb_ang c g us lab mh z))) % Fr z)
                   (Ct * Aa * ns_bQ (ns_lband lab) rpow (--(&9 * &M)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `Cl:real` STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_LCONST_ALL) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `M:num`; `Mh:real`] NS_PF_SB_LWV_JETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cw:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wv"))) THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_LWREG_FACTS) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_geo_base]; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns69_Xa c / &2`; `&4 * ns69_Xb c + &1`; `M:num`] NS_PF_SB_TERMPHYS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `CT:real` (X_CHOOSE_THEN `J:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tp"))))) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns69_Xa c / &2`; `&4 * ns69_Xb c + &1`; `M:num`] NS_PF_SB_FRAME_PHYS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `CF:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fr"))) THEN
  SUBGOAL_THEN
   `!(Fr:real^(3,1)finite_sum->real^3) n.
     (Fr = (\z. ns_er (fstcart z)) \/ Fr = (\z. ns_eth (fstcart z)) \/ Fr = (\z. basis 3))
     ==> smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} Fr /\
         ns_jet_bound M (ns_pf_sb_bnbhd (ns69_h c) n (ns69_Xa c / &2) (&4 * ns69_Xb c + &1)) Fr
           ((CF + &1) * ns_bQ n rpow (--(&M)))`
  (LABEL_TAC "frc") THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN `&1 <= ns_bQ n rpow (--(&M))` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_BQ_NEGPOW THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    USE_THEN "fr" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[NS_PF_SB_ER_SMOOTH; NS_PF_SB_ETH_SMOOTH; SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC NS_JET_BOUND_LE THENL
     [EXISTS_TAC `CF * ns_bQ n rpow (--(&M))` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      EXISTS_TAC `CF * ns_bQ n rpow (--(&M))` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      EXISTS_TAC `norm(basis 3:real^3)` THEN REWRITE_TAC[NS_PF_SB_JET_CONST] THEN
      SIMP_TAC[NORM_BASIS; DIMINDEX_3; ARITH] THEN MATCH_MP_TAC NS_PF_SB_ONE_LE_MUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `CT * Cw * (&1 + &2 * Mh * Cl * J) pow M * (CF + &1)` THEN
  CONJ_TAC THENL [NS_PF_SB_NN_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                       `lab:num#(int#int#int)#bool`; `mh:int`; `i:num`; `Aa:real`;
                       `Fr:real^(3,1)finite_sum->real^3`] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `4 <= ns_lband lab` ASSUME_TAC THENL
   [UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
    REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN STRIP_TAC THEN
    UNDISCH_TAC `ns69g_n0 g <= ns_lband lab` THEN UNDISCH_TAC `4 <= ns69g_n0 g` THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "frc" (MP_TAC o SPECL [`Fr:real^(3,1)finite_sum->real^3`; `ns_lband lab`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "wv" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `mh:int`;
       `(f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab mh i`; `Aa:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(\p. (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab mh i p *
                     cexp(ii * Cx(ns_pf_sb_crem c g us lab mh p))) = ns_pf_sb_wv c g us f lab mh i`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_sb_wv]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_sb_ang] THEN
  USE_THEN "tp" (MP_TAC o SPECL [`ns_lband lab`; `ns_pf_sb_wv c g us f lab mh i`;
       `Cw * Aa * ns_bQ (ns_lband lab) rpow (--(&2 * &M))`;
       `{p:real^(3,2)finite_sum | fstcart p IN ns_pf_sb_lwreg c}`;
       `ns_pf_sb_aint c g us lab mh`; `Fr:real^(3,1)finite_sum->real^3`; `CF + &1`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM ns_jet_bound] THEN ASM_REWRITE_TAC[NS_PF_SB_AINT_INTEGER] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[NS_PF_SB_OPEN_FST_PRE];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      MP_TAC(SPEC `ns_lband lab` NS_PF_LABELS_BQ_POS) THEN REAL_ARITH_TAC;
      X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_ELIM_THM; ns_lpt; FSTCART_PASTECART; ns_pf_sb_lwreg] THEN
      MATCH_MP_TAC NS_PF_SB_BNBHD_WREG THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  FIRST_X_ASSUM((fun th -> EXISTS_TAC (rand(concl th)) THEN REWRITE_TAC[th]) o
                check (fun th -> can (term_match [] `ns_jet_bound M U (V:real^(3,1)finite_sum->real^3) B`)
                                     (concl th) &&
                                 free_in `ns_pf_sb_aint c g us lab mh` (concl th))) THEN
  REWRITE_TAC[NS_PF_SB_BQ_NEG_MUL] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `mh:int`;
                `Mh:real`; `Cl:real`] NS_PF_SB_AINT_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o check (is_forall o concl) o
                  check (fun th -> free_in `ns_lpz c g us` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(REAL_ARITH `&0 <= abs(ns_lpz c g us lab) /\ &0 <= abs(ns_lx0 c g us lab)`) THEN
    REAL_ARITH_TAC;
    DISCH_TAC] THEN
  ABBREV_TAC `P = inv(ns_bQ (ns_lband lab))` THEN
  SUBGOAL_THEN `&1 <= P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC REAL_INV_1_LE THEN
    REWRITE_TAC[NS_PF_LABELS_BQ_POS; NS_PF_SB_BQ_LE1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + abs(ns_pf_sb_aint c g us lab mh) * J) pow M <=
                (&1 + &2 * Mh * Cl * J) pow M * P pow M` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&1 + ((&2 * Mh * Cl) * P) * J` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= y ==> &1 + x <= &1 + y`) THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `&0 <= Mh * Cl * J * (P - &1)` MP_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&1 <= P` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `P pow (9 * M) = P pow (2 * M) * P pow M * P pow (6 * M)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= P pow (2 * M) /\ &0 <= P pow (6 * M) /\ &0 <= P pow M` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `CT * (Cw * Aa * P pow (2 * M)) * ((&1 + &2 * Mh * Cl * J) pow M * P pow M) * (CF + &1) *
    P pow (6 * M)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [NS_PF_SB_NN_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN NS_PF_SB_NN_TAC;
    REAL_ARITH_TAC]);;

print_string "NS_PF_SB_F32_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The physical term of one label (normalization, harmonics, frame).         *)
(* ------------------------------------------------------------------------- *)

let ns_pf_sb_tlab = new_definition
 `ns_pf_sb_tlab (c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
               (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab
               (w:real^(3,1)finite_sum) =
    ns_bQ (ns_lband lab) rpow (--a) %
    vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m w (ns_yph (ns69_h c) (ns_mer w)))
                   (\i. f lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) w (ns_yph (ns69_h c) (ns_mer w))))
                   (fstcart w))`;;

let NS_PF_SB_TLAB_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab.
     ns_pf_sb_tlab c g us Hs a f lab =
     (\w. ns_bQ (ns_lband lab) rpow (--a) %
          vsum Hs (\m. drop(lift(Re(ns_pf_sb_wv c g us f lab m 1 (ns_lpt (ns69_h c) (ns_lband lab) w) *
                                    ns_pf_sb_ang c g us lab m w))) % ns_er (fstcart w) +
                       drop(lift(Re(ns_pf_sb_wv c g us f lab m 2 (ns_lpt (ns69_h c) (ns_lband lab) w) *
                                    ns_pf_sb_ang c g us lab m w))) % ns_eth (fstcart w) +
                       drop(lift(Re(ns_pf_sb_wv c g us f lab m 3 (ns_lpt (ns69_h c) (ns_lband lab) w) *
                                    ns_pf_sb_ang c g us lab m w))) % basis 3))`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_sb_tlab; NS_PF_SB_WTERM_DECOMP; GSYM NS_PF_SB_LPT_LPT2]);;

let NS_PF_SB_JET_ADD3 = prove
 (`!M u (f1:real^M->real^N) f2 f3 B.
     open u /\ smooth_map_on u f1 /\ smooth_map_on u f2 /\ smooth_map_on u f3 /\
     ns_jet_bound M u f1 B /\ ns_jet_bound M u f2 B /\ ns_jet_bound M u f3 B
     ==> smooth_map_on u (\x. f1 x + f2 x + f3 x) /\
         ns_jet_bound M u (\x. f1 x + f2 x + f3 x) (&3 * B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on u (\x. (f2:real^M->real^N) x + f3 x) /\
                ns_jet_bound M u (\x. f2 x + f3 x) (B + B)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_JET_BOUND_ADD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`u:real^M->bool`; `f1:real^M->real^N`; `\x. (f2:real^M->real^N) x + f3 x`]
           SMOOTH_MAP_ON_ADD_OPEN) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`M:num`; `u:real^M->bool`; `f1:real^M->real^N`; `\x. (f2:real^M->real^N) x + f3 x`;
                   `B:real`; `B + B`] NS_JET_BOUND_ADD) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(p ==> q) ==> p ==> q`) THEN MATCH_MP_TAC NS_PF_SB_JET_BOUND_MONO_IMP THEN
    REAL_ARITH_TAC]);;

let NS_PF_SB_JET_SCALED_VSUM = prove
 (`!M u k (g:A->real^M->real^N) s B.
     FINITE s /\ open u /\
     (!m. m IN s ==> smooth_map_on u (g m) /\ ns_jet_bound M u (g m) B)
     ==> smooth_map_on u (\x. k % vsum s (\m. g m x)) /\
         ns_jet_bound M u (\x. k % vsum s (\m. g m x)) (abs k * &(CARD s) * B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `u:real^M->bool`; `g:A->real^M->real^N`; `\m:A. (B:real)`; `s:A->bool`]
         NS_PF_SB_JET_VSUM_FIN) THEN
  ASM_SIMP_TAC[SUM_CONST] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`u:real^M->bool`; `k:real`; `\x. vsum s (\m. (g:A->real^M->real^N) m x)`]
           SMOOTH_MAP_ON_CMUL_OPEN) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`M:num`; `u:real^M->bool`; `\x. vsum s (\m. (g:A->real^M->real^N) m x)`;
                   `&(CARD(s:A->bool)) * B`; `k:real`] NS_PF_SB_JET_RSCALE) THEN
    ASM_REWRITE_TAC[]]);;

print_string "NS_PF_SB_F32B_LOADED\n";;

let NS_PF_SB_JET_SCALED_VSUM_LE = prove
 (`!M u k (g:A->real^M->real^N) s B D.
     FINITE s /\ open u /\
     (!m. m IN s ==> smooth_map_on u (g m) /\ ns_jet_bound M u (g m) B) /\
     abs k * &(CARD s) * B <= D
     ==> smooth_map_on u (\x. k % vsum s (\m. g m x)) /\
         ns_jet_bound M u (\x. k % vsum s (\m. g m x)) D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `u:real^M->bool`; `k:real`; `g:A->real^M->real^N`; `s:A->bool`; `B:real`]
         NS_PF_SB_JET_SCALED_VSUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `abs k * &(CARD(s:A->bool)) * B` THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_SB_JET_ADD3_LE = prove
 (`!M u (f1:real^M->real^N) f2 f3 B D.
     open u /\ smooth_map_on u f1 /\ smooth_map_on u f2 /\ smooth_map_on u f3 /\
     ns_jet_bound M u f1 B /\ ns_jet_bound M u f2 B /\ ns_jet_bound M u f3 B /\ &3 * B <= D
     ==> smooth_map_on u (\x. f1 x + f2 x + f3 x) /\
         ns_jet_bound M u (\x. f1 x + f2 x + f3 x) D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `u:real^M->bool`; `f1:real^M->real^N`; `f2:real^M->real^N`;
                 `f3:real^M->real^N`; `B:real`] NS_PF_SB_JET_ADD3) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `&3 * B` THEN ASM_REWRITE_TAC[]);;

(* Jets of the physical term of one label on its band window, uniformly.     *)
let NS_PF_SB_TLAB_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (Av:num#(int#int#int)#bool->real) M.
     ns69_setup c g us /\ FINITE Hs /\
     (!lab m i. lab IN ns_labels c g /\ m IN Hs /\ 1 <= i /\ i <= 3
                ==> smooth_map_on (ns_ldom (ns69_h c)) (f lab m i) /\
                    (!p. ~(f lab m i p = vec 0)
                         ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab) /\
                    ns_jet_bound M (ns_ldom (ns69_h c)) (f lab m i) (Av lab)) /\
     (!lab. &0 <= Av lab)
     ==> ?C. &0 <= C /\
             !lab. lab IN ns_labels c g
                   ==> smooth_map_on (ns_pf_sb_bnbhd (ns69_h c) (ns_lband lab) (ns69_Xa c / &2)
                                       (&4 * ns69_Xb c + &1))
                         (ns_pf_sb_tlab c g us Hs a f lab) /\
                       ns_jet_bound M (ns_pf_sb_bnbhd (ns69_h c) (ns_lband lab) (ns69_Xa c / &2)
                                        (&4 * ns69_Xb c + &1))
                         (ns_pf_sb_tlab c g us Hs a f lab)
                         (C * Av lab * ns_bQ (ns_lband lab) rpow (--a - &9 * &M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\m:int C. abs(real_of_int m) <= C`; `Hs:int->bool`] NS_PF_SB_PH_FINITE_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN BETA_TAC THEN CONJ_TAC THENL [REAL_ARITH_TAC; MESON_TAC[REAL_LE_REFL]];
    DISCH_THEN(X_CHOOSE_TAC `Mh0:real` o BETA_RULE)] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `M:num`; `abs Mh0`] NS_PF_SB_LTERM_JETS) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ct:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lt"))) THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  EXISTS_TAC `&(CARD(Hs:int->bool)) * &3 * Ct` THEN CONJ_TAC THENL [NS_PF_SB_NN_TAC; ALL_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`; `ns69_Xa c / &2`; `&4 * ns69_Xb c + &1`] NS_PF_SB_BNBHD) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bQ (ns_lband lab)` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_LABELS_BQ_POS]; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_SB_TLAB_EQ] THEN MATCH_MP_TAC NS_PF_SB_JET_SCALED_VSUM_LE THEN
  EXISTS_TAC `&3 * (Ct * Av lab * ns_bQ (ns_lband lab) rpow (--(&9 * &M)))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `abs(ns_bQ (ns_lband lab) rpow (--a)) = ns_bQ (ns_lband lab) rpow (--a) /\
                  ns_bQ (ns_lband lab) rpow (--a - &9 * &M) =
                  ns_bQ (ns_lband lab) rpow (--a) * ns_bQ (ns_lband lab) rpow (--(&9 * &M))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
      REAL_ARITH_TAC]] THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> lab IN ns_labels c g /\ abs(real_of_int m) <= abs Mh0 /\
            smooth_map_on (ns_ldom (ns69_h c))
              ((f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i) /\
            (!p. ~(f lab m i p = vec 0)
                 ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab) /\
            &0 <= Av lab /\ ns_jet_bound M (ns_ldom (ns69_h c)) (f lab m i) (Av lab)`
  (LABEL_TAC "hi") THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= abs y`) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`; `i:num`] o
                  check (fun th -> free_in `ns_rect c g (ns69g_r0 g)` (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SB_JET_ADD3_LE THEN
  EXISTS_TAC `Ct * Av lab * ns_bQ (ns_lband lab) rpow (--(&9 * &M))` THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  USE_THEN "hi" (MP_TAC o SPEC `1`) THEN REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  USE_THEN "lt" (MP_TAC o BETA_RULE o SPECL
    [`f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
     `lab:num#(int#int#int)#bool`; `m:int`; `1`; `(Av:num#(int#int#int)#bool->real) lab`;
     `\z:real^(3,1)finite_sum. ns_er (fstcart z)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "hi" (MP_TAC o SPEC `2`) THEN REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  USE_THEN "lt" (MP_TAC o BETA_RULE o SPECL
    [`f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
     `lab:num#(int#int#int)#bool`; `m:int`; `2`; `(Av:num#(int#int#int)#bool->real) lab`;
     `\z:real^(3,1)finite_sum. ns_eth (fstcart z)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "hi" (MP_TAC o SPEC `3`) THEN REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  USE_THEN "lt" (MP_TAC o BETA_RULE o SPECL
    [`f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
     `lab:num#(int#int#int)#bool`; `m:int`; `3`; `(Av:num#(int#int#int)#bool->real) lab`;
     `\z:real^(3,1)finite_sum. basis 3:real^3`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[]);;

print_string "NS_PF_SB_F32_LOADED\n";;

(* ========================================================================= *)
(* Fragment f33: assembly of the physical wave estimate.  Near a point z of *)
(* the domain the physical wave field is the finite sum of the label terms  *)
(* of the labels with Q > q(z) / 8; a label term vanishes near z unless the *)
(* meridional point lies in the label's physical support and Xa <= X <= Xb, *)
(* in which case z lies in the label band window.                            *)
(* ========================================================================= *)

let NS_PF_SB_TLAB_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (w:real^(3,1)finite_sum).
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> f lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) w (ns_yph (ns69_h c) (ns_mer w))) = vec 0)
     ==> ns_pf_sb_tlab c g us Hs a f lab w = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_sb_tlab; VECTOR_MUL_EQ_0] THEN DISJ2_TAC THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_SB_WAVE_TERM_ZERO THEN ASM_SIMP_TAC[]);;

(* Away from the active case a label term vanishes near z.                   *)
let NS_PF_SB_TLAB_VANISH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (Wa:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (z:real^(3,1)finite_sum).
     ns69_fixed c /\
     (!m i p. m IN Hs /\ 1 <= i /\ i <= 3 /\ ~(Wa lab m i p = vec 0)
              ==> fstcart p IN ns_Kstar c g lab /\
                  ns69_Xa c <= ns_Xc (ns69_h c) (fstcart p) /\
                  ns_Xc (ns69_h c) (fstcart p) <= ns69_Xb c) /\
     z IN ns69_dom c g /\
     ~(ns_mer z IN ns_Kphys c g lab /\ ns69_Xa c <= ns_XX (ns69_h c) z /\
       ns_XX (ns69_h c) z <= ns69_Xb c)
     ==> ?O. open O /\ z IN O /\ O SUBSET ns69_dom c g /\
             !w. w IN O ==> ns_pf_sb_tlab c g us Hs a Wa lab w = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `!w:real^(3,1)finite_sum. w IN ns69_dom c g ==> drop(sndcart w) < &1` ASSUME_TAC THENL
   [SIMP_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^(3,1)finite_sum m i.
      w IN ns69_dom c g /\ m IN (Hs:int->bool) /\ 1 <= i /\ i <= 3 /\
      ~((Wa:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
          (ns_lpt2 (ns69_h c) (ns_lband lab) w (ns_yph (ns69_h c) (ns_mer w))) = vec 0)
      ==> ns_chart (ns69_h c) (ns_lband lab) (ns_mer w) IN ns_Kstar c g lab /\
          ns69_Xa c <= ns_XX (ns69_h c) w /\ ns_XX (ns69_h c) w <= ns69_Xb c`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`m:int`; `i:num`; `ns_lpt2 (ns69_h c) (ns_lband lab) w (ns_yph (ns69_h c) (ns_mer w))`] o
      check (fun th -> free_in `ns_Kstar c g lab` (concl th) && is_forall (concl th))) THEN
    ASM_REWRITE_TAC[NS_PF_SB_LPT2_PARTS] THEN
    MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`; `w:real^(3,1)finite_sum`;
                  `ns_yph (ns69_h c) (ns_mer w)`] NS_PF_SB_LPT2_XC) THEN
    ASM_SIMP_TAC[NS_PF_SB_LPT2_PARTS];
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_XX (ns69_h c) z < ns69_Xa c` THENL
   [EXISTS_TAC `{w:real^(3,1)finite_sum | w IN ns69_dom c g /\ ns_XX (ns69_h c) w < ns69_Xa c}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns69_dom] THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XLT]; ALL_TAC] THEN
    X_GEN_TAC `w:real^(3,1)finite_sum` THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_TLAB_ZERO THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`w:real^(3,1)finite_sum`; `m:int`; `i:num`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ns69_Xb c < ns_XX (ns69_h c) z` THENL
   [EXISTS_TAC `{w:real^(3,1)finite_sum | w IN ns69_dom c g /\ ns69_Xb c < ns_XX (ns69_h c) w}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns69_dom] THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XGT]; ALL_TAC] THEN
    X_GEN_TAC `w:real^(3,1)finite_sum` THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_TLAB_ZERO THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`w:real^(3,1)finite_sum`; `m:int`; `i:num`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the remaining case: Xa <= X <= Xb and the meridional point is outside Kphys *)
  SUBGOAL_THEN `~(ns_mer z IN ns_Kphys c g lab)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_NOT_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_rr2 (z:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(ns_XX (ns69_h c) z < ns69_Xa c)` THEN REWRITE_TAC[ns_XX; REAL_NOT_LT] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < q ==> &0 < &2 * q`] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `ns69_Xa c * &2 * ns_qq (ns69_h c) z` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `U = {w:real^(3,1)finite_sum | w IN ns69_dom c g /\ &0 < ns_rr2 w}` THEN
  SUBGOAL_THEN `open (U:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[ns69_dom] THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_OFFAXIS]; ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^(3,1)finite_sum. ns_chart (ns69_h c) (ns_lband lab) (ns_mer w)) continuous_on U`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
    REWRITE_TAC[NS_PF_SB_CHART_MER_SMOOTH] THEN EXPAND_TAC "U" THEN SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `{w:real^(3,1)finite_sum | w IN U /\
                 (\w. ns_chart (ns69_h c) (ns_lband lab) (ns_mer w)) w IN (UNIV DIFF ns_Kstar c g lab)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM closed; ns_Kstar; CLOSED_CLOSURE];
    EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(ns_mer z IN ns_Kphys c g lab)` THEN
    REWRITE_TAC[ns_Kphys; IN_IMAGE] THEN
    EXISTS_TAC `ns_chart (ns69_h c) (ns_lband lab) (ns_mer z)` THEN
    ASM_REWRITE_TAC[NS_PF_LABELS_UNCHART];
    EXPAND_TAC "U" THEN SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:real^(3,1)finite_sum` THEN EXPAND_TAC "U" THEN
  REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_SB_TLAB_ZERO THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`w:real^(3,1)finite_sum`; `m:int`; `i:num`]) THEN
  ASM_REWRITE_TAC[]);;

print_string "NS_PF_SB_F33A_LOADED\n";;

(* In the active case z lies in the label band window, q ~ Q.               *)
let NS_PF_SB_ACTIVE_BNBHD = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (z:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_geo_base c g /\ z IN ns69_dom c g /\
     ns_mer z IN ns_Kphys c g lab /\ ns69_Xa c <= ns_XX (ns69_h c) z /\
     ns_XX (ns69_h c) z <= ns69_Xb c
     ==> z IN ns_pf_sb_bnbhd (ns69_h c) (ns_lband lab) (ns69_Xa c / &2) (&4 * ns69_Xb c + &1) /\
         ns_bQ (ns_lband lab) / &2 <= ns_qq (ns69_h c) z /\
         ns_qq (ns69_h c) z <= &2 * ns_bQ (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  MP_TAC(SPEC `ns_lband lab` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP NS_PF_LABELS_KPHYS) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                `ns_chart (ns69_h c) (ns_lband lab) (ns_mer z)`] NS_PF_SB_KSTAR_QS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_SB_CHART_MER; VECTOR_3] THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_qs (ns69_h c) (ns_chart (ns69_h c) (ns_lband lab) (ns_mer z)) =
                ns_qq (ns69_h c) z / ns_bQ (ns_lband lab)` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QS_CHART THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ns_bQ (ns_lband lab) / &2 <= ns_qq (ns69_h c) z /\
                ns_qq (ns69_h c) z <= &2 * ns_bQ (ns_lband lab)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1 / &2`; `ns_qq (ns69_h c) z`; `ns_bQ (ns_lband lab)`] REAL_LE_RDIV_EQ) THEN
    MP_TAC(SPECL [`ns_qq (ns69_h c) z`; `&2`; `ns_bQ (ns_lband lab)`] REAL_LE_LDIV_EQ) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_sb_bnbhd; IN_ELIM_THM] THEN
  SUBGOAL_THEN `ns69_Xa c * (&2 * ns_qq (ns69_h c) z) <= ns_rr2 z /\
                ns_rr2 z <= ns69_Xb c * (&2 * ns_qq (ns69_h c) z)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_Xa c <= ns_XX (ns69_h c) z` THEN
    UNDISCH_TAC `ns_XX (ns69_h c) z <= ns69_Xb c` THEN REWRITE_TAC[ns_XX] THEN
    MP_TAC(SPECL [`ns69_Xa c`; `ns_rr2 (z:real^(3,1)finite_sum)`; `&2 * ns_qq (ns69_h c) z`]
           REAL_LE_RDIV_EQ) THEN
    MP_TAC(SPECL [`ns_rr2 (z:real^(3,1)finite_sum)`; `ns69_Xb c`; `&2 * ns_qq (ns69_h c) z`]
           REAL_LE_LDIV_EQ) THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < q ==> &0 < &2 * q`] THEN REPEAT DISCH_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns69_Xa c * ns_bQ (ns_lband lab) <= ns69_Xa c * (&2 * ns_qq (ns69_h c) z) /\
                ns69_Xb c * (&2 * ns_qq (ns69_h c) z) <= ns69_Xb c * (&4 * ns_bQ (ns_lband lab)) /\
                &0 < ns69_Xa c * ns_bQ (ns_lband lab)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* Near z the physical wave field is a finite sum of label terms.            *)
let NS_PF_SB_PHYS_WAVE_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (Wa:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) q0 (w:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_slot_system c g /\
     (!lab m i p. lab IN ns_labels c g /\ m IN Hs /\ 1 <= i /\ i <= 3 /\ ~(Wa lab m i p = vec 0)
                  ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab) /\
     drop(sndcart w) < &1 /\ q0 / &2 < ns_qq (ns69_h c) w
     ==> ns_phys (ns69_h c) (ns_wave_field c g us Hs a Wa) w =
         vsum {lab | lab IN ns_labels c g /\ q0 / &8 < ns_bQ (ns_lband lab)}
              (\lab. ns_pf_sb_tlab c g us Hs a Wa lab w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  REWRITE_TAC[ns_phys; ns_wave_field; GSYM ns_pf_sb_tlab] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_LABS_AT_NEAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[IN_ELIM_THM; ns_labs_at] THEN
  STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_TLAB_ZERO THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `i:num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_lpt2 (ns69_h c) (ns_lband lab) w (ns_yph (ns69_h c) (ns_mer w)) IN ns_Edom c g lab`
  MP_TAC THENL
   [REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`; `i:num`;
       `ns_lpt2 (ns69_h c) (ns_lband lab) w (ns_yph (ns69_h c) (ns_mer w))`] o
       check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
    ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;

print_string "NS_PF_SB_F33B_LOADED\n";;

(* Jets at a point of a function that is, near the point, a finite sum of   *)
(* terms each smooth with bounded jets on some neighbourhood of the point.   *)
let NS_PF_SB_JET_AT_FINITE_SUM = prove
 (`!M (Fn:real^M->real^N) (Tm:A->real^M->real^N) L B z O0.
     FINITE L /\ open O0 /\ z IN O0 /\ (!w. w IN O0 ==> Fn w = vsum L (\lab. Tm lab w)) /\
     (!lab. lab IN L ==> ?O. open O /\ z IN O /\ smooth_map_on O (Tm lab) /\
                             ns_jet_bound M O (Tm lab) (B lab))
     ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= M
             ==> norm(iterated_partial l Fn z) <= sum L B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `Of:A->real^M->bool`) THEN
  ABBREV_TAC `O = O0 INTER INTERS (IMAGE (Of:A->real^M->bool) L)` THEN
  SUBGOAL_THEN `open (O:real^M->bool) /\ (z:real^M) IN O /\ O SUBSET O0 /\
                (!lab. lab IN L ==> O SUBSET (Of:A->real^M->bool) lab)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC OPEN_INTERS THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE];
      ASM_REWRITE_TAC[IN_INTER; IN_INTERS; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
      SET_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_INTERS; FORALL_IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `O:real^M->bool`; `Tm:A->real^M->real^N`; `B:A->real`; `L:A->bool`]
         NS_PF_SB_JET_VSUM_FIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(Of:A->real^M->bool) lab` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_SB_JET_BOUND_SUBSET THEN EXISTS_TAC `(Of:A->real^M->bool) lab` THEN
      ASM_SIMP_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN `ns_jet_bound M O (Fn:real^M->real^N) (sum L (B:A->real))` MP_TAC THENL
   [MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
    EXISTS_TAC `\x. vsum L (\lab. (Tm:A->real^M->real^N) lab x)` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    REWRITE_TAC[ns_jet_bound] THEN DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th) THEN
    ASM_REWRITE_TAC[]]);;

print_string "NS_PF_SB_F33C_LOADED\n";;

(* ========================================================================= *)
(* Fragment f34: NS_PF_SB_WAVE_PHYS, the physical jet bound of a wave field. *)
(* ========================================================================= *)

let NS_PF_SB_WAVE_PHYS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
 (Wa:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (Av:num#(int#int#int)#bool->real) M.
  ns69_setup c g us /\ FINITE Hs /\
  (!lab m i. lab IN ns_labels c g /\ m IN Hs /\ 1 <= i /\ i <= 3
             ==> smooth_map_on (ns_ldom (ns69_h c)) (Wa lab m i) /\
                 (!p. ~(Wa lab m i p = vec 0)
                      ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                          fstcart p IN ns_Kstar c g lab /\
                          ns69_Xa c <= ns_Xc (ns69_h c) (fstcart p) /\
                          ns_Xc (ns69_h c) (fstcart p) <= ns69_Xb c) /\
                 ns_jet_bound M (ns_ldom (ns69_h c)) (Wa lab m i) (Av lab)) /\
  (!lab. &0 <= Av lab)
  ==> ?C b. !l z. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= M /\ z IN ns69_dom c g
                  ==> norm(iterated_partial l (ns_phys (ns69_h c) (ns_wave_field c g us Hs a Wa)) z) <=
                      C * ns_qlog (ns69_h c) z pow b * ns_qq (ns69_h c) z rpow (--a - &10 * &M) *
                      sum {lab | lab IN ns_labels c g /\ ns_mer z IN ns_Kphys c g lab} Av`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g /\ &0 < ns69g_r0 g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC;
      UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]];
    ALL_TAC] THEN
  LABEL_TAC "hyp" (ASSUME
   `!lab m i. lab IN ns_labels c g /\ m IN (Hs:int->bool) /\ 1 <= i /\ i <= 3
              ==> smooth_map_on (ns_ldom (ns69_h c))
                    ((Wa:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i) /\
                  (!p. ~(Wa lab m i p = vec 0)
                       ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                           fstcart p IN ns_Kstar c g lab /\
                           ns69_Xa c <= ns_Xc (ns69_h c) (fstcart p) /\
                           ns_Xc (ns69_h c) (fstcart p) <= ns69_Xb c) /\
                  ns_jet_bound M (ns_ldom (ns69_h c)) (Wa lab m i)
                    ((Av:num#(int#int#int)#bool->real) lab)`) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `a:real`;
                `Wa:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `Av:num#(int#int#int)#bool->real`; `M:num`] NS_PF_SB_TLAB_JETS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "hyp" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`; `i:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `C1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tj")))] THEN
  MAP_EVERY EXISTS_TAC [`C1 * &4 rpow (abs(--a - &9 * &M))`; `0`] THEN
  REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1 /\
                ns_qq (ns69_h c) z < ns_bQ (ns69g_n0 g) / &2` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_qq (ns69_h c) z <= &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns69g_n0 g` NS_PF_SB_BQ_LE1) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q0 = ns_qq (ns69_h c) z` THEN
  ABBREV_TAC `L = {lab | lab IN ns_labels c g /\ q0 / &8 < ns_bQ (ns_lband lab)}` THEN
  SUBGOAL_THEN `FINITE (L:(num#(int#int#int)#bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN MATCH_MP_TAC NS_PF_SB_LABELS_NEAR_FINITE THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Sz = {lab | lab IN ns_labels c g /\ ns_mer z IN ns_Kphys c g lab}` THEN
  SUBGOAL_THEN `FINITE (Sz:(num#(int#int#int)#bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Sz" THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_LABELS_POINT_COUNT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Cc:real` (MP_TAC o SPEC `ns_mer (z:real^(3,1)finite_sum)`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `K0 = C1 * &4 rpow (abs(--a - &9 * &M)) * q0 rpow (--a - &10 * &M)` THEN
  SUBGOAL_THEN `&0 <= K0` ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the pointwise bound by the finite sum of label bounds *)
  MP_TAC(ISPECL
   [`M:num`; `ns_phys (ns69_h c) (ns_wave_field c g us Hs a Wa)`;
    `ns_pf_sb_tlab c g us Hs a Wa`; `L:(num#(int#int#int)#bool)->bool`;
    `\lab. if ns_mer z IN ns_Kphys c g lab /\ ns69_Xa c <= ns_XX (ns69_h c) z /\
              ns_XX (ns69_h c) z <= ns69_Xb c
           then C1 * Av lab * ns_bQ (ns_lband lab) rpow (--a - &9 * &M) else &0`;
    `z:real^(3,1)finite_sum`;
    `{w:real^(3,1)finite_sum | w IN ns69_dom c g /\ q0 / &2 < drop(lift(ns_qq (ns69_h c) w))}`]
   NS_PF_SB_JET_AT_FINITE_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_LOC_OPEN_GT THEN ASM_SIMP_TAC[NS_PF_SB_DOM_OPEN] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[ns69_dom] THEN
      ASM_SIMP_TAC[NS_PF_SB_QQ_SMOOTH_DOM];
      REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `w:real^(3,1)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN STRIP_TAC THEN
      EXPAND_TAC "L" THEN MATCH_MP_TAC NS_PF_SB_PHYS_WAVE_LOCAL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "hyp" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`; `i:num`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum` o CONJUNCT1 o CONJUNCT2) THEN
          ASM_SIMP_TAC[]];
        ASM_MESON_TAC[NS_PF_SB_DOM]];
      ALL_TAC] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL
     [EXISTS_TAC `ns_pf_sb_bnbhd (ns69_h c) (ns_lband lab) (ns69_Xa c / &2) (&4 * ns69_Xb c + &1)` THEN
      USE_THEN "tj" (MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`; `ns69_Xa c / &2`; `&4 * ns69_Xb c + &1`]
               NS_PF_SB_BNBHD) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`]
               NS_PF_SB_ACTIVE_BNBHD) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `a:real`;
                    `Wa:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                    `lab:num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`] NS_PF_SB_TLAB_VANISH) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "hyp" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`; `i:num`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum` o CONJUNCT1 o CONJUNCT2) THEN
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `Ov:real^(3,1)finite_sum->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `Ov:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
        EXISTS_TAC `\w:real^(3,1)finite_sum. vec 0:real^3` THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST];
        REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`l':num list`; `Ov:real^(3,1)finite_sum->bool`;
                       `ns_pf_sb_tlab c g us Hs a Wa lab`; `x:real^(3,1)finite_sum`]
               NS_PF_SB_ITER_ZERO_OPEN) THEN
        ASM_SIMP_TAC[NORM_0; REAL_LE_REFL]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[NS_PF_SB_DIMINDEX_31] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  (* the sum estimate *)
  TRANS_TAC REAL_LE_TRANS
   `sum L (\lab:num#(int#int#int)#bool. K0 * (if lab IN Sz then (Av:num#(int#int#int)#bool->real) lab else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL]] THEN
    SUBGOAL_THEN `(lab:num#(int#int#int)#bool) IN Sz` ASSUME_TAC THENL
     [EXPAND_TAC "Sz" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`]
           NS_PF_SB_ACTIVE_BNBHD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXPAND_TAC "K0" THEN
    SUBGOAL_THEN
     `ns_bQ (ns_lband lab) rpow (--a - &9 * &M) <=
      &4 rpow (abs(--a - &9 * &M)) * q0 rpow (--a - &10 * &M)`
    MP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&4 rpow (abs(--a - &9 * &M)) * q0 rpow (--a - &9 * &M)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_SB_BQ_VS_Q4 THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS] THEN
        MP_TAC(SPEC `ns_lband lab` NS_PF_LABELS_BQ_POS) THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC;
          MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= C1 * (Av:num#(int#int#int)#bool->real) lab` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o C CONJ (ASSUME
     `ns_bQ (ns_lband lab) rpow (--a - &9 * &M) <=
      &4 rpow (abs(--a - &9 * &M)) * q0 rpow (--a - &10 * &M)`)) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  SUBGOAL_THEN
   `sum L (\lab:num#(int#int#int)#bool. if lab IN Sz then (Av:num#(int#int#int)#bool->real) lab else &0) <=
    sum (Sz:(num#(int#int#int)#bool)->bool) Av`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o CONJ (ASSUME `&0 <= K0`)) THEN
  EXPAND_TAC "K0" THEN REAL_ARITH_TAC);;

print_string "NS_PF_SB_F34_LOADED\n";;

(* ========================================================================= *)
(* Fragment f35: the scalar (pressure) version: label terms of a wave        *)
(* pressure, their jets on the band windows (through the third frame        *)
(* component of the vector machinery), vanishing, localization, and          *)
(* NS_PF_SB_WAVE_PR_PHYS.                                                    *)
(* ========================================================================= *)

let ns_pf_sb_tlabp = new_definition
 `ns_pf_sb_tlabp (c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
     (Wp:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab (w:real^(3,1)finite_sum) =
    lift(ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c))) *
         sum Hs (\m. Re(Wp lab m (ns_lpt2 (ns69_h c) (ns_lband lab) w (ns_yph (ns69_h c) (ns_mer w))) *
                        cexp(ii * Cx(ns_kmphase c g us lab m w (ns_yph (ns69_h c) (ns_mer w)))))))`;;

let NS_PF_SB_TLABP_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (Wp:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab.
     ns_pf_sb_tlabp c g us Hs Wp lab =
     (\w. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c))) %
          vsum Hs (\m. lift(Re(ns_pf_sb_wv c g us (\l0 m0 i0. Wp l0 m0) lab m 3
                                 (ns_lpt (ns69_h c) (ns_lband lab) w) *
                               ns_pf_sb_ang c g us lab m w))))`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_sb_tlabp; LIFT_CMUL; LIFT_SUM; o_DEF] THEN
  REWRITE_TAC[NS_PF_SB_KMPHASE_SPLIT; NS_PF_SB_CEXP_SPLIT; ns_pf_sb_wv; ns_pf_sb_ang;
              GSYM NS_PF_SB_LPT_LPT2] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let NS_PF_SB_TLABP_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (Wp:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab (w:real^(3,1)finite_sum).
     (!m. m IN Hs
          ==> Wp lab m (ns_lpt2 (ns69_h c) (ns_lband lab) w (ns_yph (ns69_h c) (ns_mer w))) = vec 0)
     ==> ns_pf_sb_tlabp c g us Hs Wp lab w = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_sb_tlabp; GSYM LIFT_NUM; LIFT_EQ] THEN
  REWRITE_TAC[REAL_ENTIRE] THEN DISJ2_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; RE_CX]);;

print_string "NS_PF_SB_F35A_LOADED\n";;

let NS_PF_SB_TLABP_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (Wp:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Av:num#(int#int#int)#bool->real) M.
     ns69_setup c g us /\ FINITE Hs /\
     (!lab m. lab IN ns_labels c g /\ m IN Hs
              ==> smooth_map_on (ns_ldom (ns69_h c)) (Wp lab m) /\
                  (!p. ~(Wp lab m p = vec 0)
                       ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab) /\
                  ns_jet_bound M (ns_ldom (ns69_h c)) (Wp lab m) (Av lab)) /\
     (!lab. &0 <= Av lab)
     ==> ?C. &0 <= C /\
             !lab. lab IN ns_labels c g
                   ==> smooth_map_on (ns_pf_sb_bnbhd (ns69_h c) (ns_lband lab) (ns69_Xa c / &2)
                                       (&4 * ns69_Xb c + &1))
                         (ns_pf_sb_tlabp c g us Hs Wp lab) /\
                       ns_jet_bound M (ns_pf_sb_bnbhd (ns69_h c) (ns_lband lab) (ns69_Xa c / &2)
                                        (&4 * ns69_Xb c + &1))
                         (ns_pf_sb_tlabp c g us Hs Wp lab)
                         (C * Av lab * ns_bQ (ns_lband lab) rpow
                            (--(&2 * ns_aexp (ns69_h c)) - &9 * &M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\m:int C. abs(real_of_int m) <= C`; `Hs:int->bool`] NS_PF_SB_PH_FINITE_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN BETA_TAC THEN CONJ_TAC THENL [REAL_ARITH_TAC; MESON_TAC[REAL_LE_REFL]];
    DISCH_THEN(X_CHOOSE_TAC `Mh0:real` o BETA_RULE)] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `M:num`; `abs Mh0`] NS_PF_SB_LTERM_JETS) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ct:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lt"))) THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  EXISTS_TAC `&(CARD(Hs:int->bool)) * Ct` THEN CONJ_TAC THENL [NS_PF_SB_NN_TAC; ALL_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`; `ns69_Xa c / &2`; `&4 * ns69_Xb c + &1`] NS_PF_SB_BNBHD) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bQ (ns_lband lab)` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_LABELS_BQ_POS]; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_SB_TLABP_EQ] THEN MATCH_MP_TAC NS_PF_SB_JET_SCALED_VSUM_LE THEN
  EXISTS_TAC `Ct * Av lab * ns_bQ (ns_lband lab) rpow (--(&9 * &M))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `abs(ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c)))) =
      ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c))) /\
      ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c)) - &9 * &M) =
      ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c))) * ns_bQ (ns_lband lab) rpow (--(&9 * &M))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
      REAL_ARITH_TAC]] THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(real_of_int m) <= abs Mh0` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= abs y`) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`] o
                check (fun th -> is_forall(concl th) && free_in `ns_rect c g (ns69g_r0 g)` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "lt" (MP_TAC o BETA_RULE o SPECL
    [`\l0 m0 (i0:num). (Wp:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) l0 m0`;
     `lab:num#(int#int#int)#bool`; `m:int`; `3`; `(Av:num#(int#int#int)#bool->real) lab`;
     `\z:real^(3,1)finite_sum. basis 3:real^3`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(\w:real^(3,1)finite_sum.
       lift(Re(ns_pf_sb_wv c g us (\l0 m0 i0. (Wp:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) l0 m0)
                 lab m 3 (ns_lpt (ns69_h c) (ns_lband lab) w) *
               ns_pf_sb_ang c g us lab m w))) =
    (\w. lift((drop(lift(Re(ns_pf_sb_wv c g us (\l0 m0 i0. Wp l0 m0) lab m 3
                               (ns_lpt (ns69_h c) (ns_lband lab) w) *
                             ns_pf_sb_ang c g us lab m w))) % basis 3:real^3)$3))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH; REAL_MUL_RID; LIFT_DROP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC NS_PF_SB_PH_JET_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX]]);;

print_string "NS_PF_SB_F35B_LOADED\n";;

let NS_PF_SB_TLABP_VANISH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (Wa:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab (z:real^(3,1)finite_sum).
     ns69_fixed c /\
     (!m p. m IN Hs /\ ~(Wa lab m p = vec 0)
              ==> fstcart p IN ns_Kstar c g lab /\
                  ns69_Xa c <= ns_Xc (ns69_h c) (fstcart p) /\
                  ns_Xc (ns69_h c) (fstcart p) <= ns69_Xb c) /\
     z IN ns69_dom c g /\
     ~(ns_mer z IN ns_Kphys c g lab /\ ns69_Xa c <= ns_XX (ns69_h c) z /\
       ns_XX (ns69_h c) z <= ns69_Xb c)
     ==> ?O. open O /\ z IN O /\ O SUBSET ns69_dom c g /\
             !w. w IN O ==> ns_pf_sb_tlabp c g us Hs Wa lab w = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `!w:real^(3,1)finite_sum. w IN ns69_dom c g ==> drop(sndcart w) < &1` ASSUME_TAC THENL
   [SIMP_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^(3,1)finite_sum m.
      w IN ns69_dom c g /\ m IN (Hs:int->bool) /\
      ~((Wa:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m
          (ns_lpt2 (ns69_h c) (ns_lband lab) w (ns_yph (ns69_h c) (ns_mer w))) = vec 0)
      ==> ns_chart (ns69_h c) (ns_lband lab) (ns_mer w) IN ns_Kstar c g lab /\
          ns69_Xa c <= ns_XX (ns69_h c) w /\ ns_XX (ns69_h c) w <= ns69_Xb c`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`m:int`; `ns_lpt2 (ns69_h c) (ns_lband lab) w (ns_yph (ns69_h c) (ns_mer w))`] o
      check (fun th -> free_in `ns_Kstar c g lab` (concl th) && is_forall (concl th))) THEN
    ASM_REWRITE_TAC[NS_PF_SB_LPT2_PARTS] THEN
    MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`; `w:real^(3,1)finite_sum`;
                  `ns_yph (ns69_h c) (ns_mer w)`] NS_PF_SB_LPT2_XC) THEN
    ASM_SIMP_TAC[NS_PF_SB_LPT2_PARTS];
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_XX (ns69_h c) z < ns69_Xa c` THENL
   [EXISTS_TAC `{w:real^(3,1)finite_sum | w IN ns69_dom c g /\ ns_XX (ns69_h c) w < ns69_Xa c}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns69_dom] THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XLT]; ALL_TAC] THEN
    X_GEN_TAC `w:real^(3,1)finite_sum` THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_TLABP_ZERO THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`w:real^(3,1)finite_sum`; `m:int`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ns69_Xb c < ns_XX (ns69_h c) z` THENL
   [EXISTS_TAC `{w:real^(3,1)finite_sum | w IN ns69_dom c g /\ ns69_Xb c < ns_XX (ns69_h c) w}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns69_dom] THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XGT]; ALL_TAC] THEN
    X_GEN_TAC `w:real^(3,1)finite_sum` THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_TLABP_ZERO THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`w:real^(3,1)finite_sum`; `m:int`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the remaining case: Xa <= X <= Xb and the meridional point is outside Kphys *)
  SUBGOAL_THEN `~(ns_mer z IN ns_Kphys c g lab)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_NOT_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_rr2 (z:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(ns_XX (ns69_h c) z < ns69_Xa c)` THEN REWRITE_TAC[ns_XX; REAL_NOT_LT] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < q ==> &0 < &2 * q`] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `ns69_Xa c * &2 * ns_qq (ns69_h c) z` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `U = {w:real^(3,1)finite_sum | w IN ns69_dom c g /\ &0 < ns_rr2 w}` THEN
  SUBGOAL_THEN `open (U:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[ns69_dom] THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_OFFAXIS]; ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^(3,1)finite_sum. ns_chart (ns69_h c) (ns_lband lab) (ns_mer w)) continuous_on U`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
    REWRITE_TAC[NS_PF_SB_CHART_MER_SMOOTH] THEN EXPAND_TAC "U" THEN SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `{w:real^(3,1)finite_sum | w IN U /\
                 (\w. ns_chart (ns69_h c) (ns_lband lab) (ns_mer w)) w IN (UNIV DIFF ns_Kstar c g lab)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM closed; ns_Kstar; CLOSED_CLOSURE];
    EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(ns_mer z IN ns_Kphys c g lab)` THEN
    REWRITE_TAC[ns_Kphys; IN_IMAGE] THEN
    EXISTS_TAC `ns_chart (ns69_h c) (ns_lband lab) (ns_mer z)` THEN
    ASM_REWRITE_TAC[NS_PF_LABELS_UNCHART];
    EXPAND_TAC "U" THEN SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:real^(3,1)finite_sum` THEN EXPAND_TAC "U" THEN
  REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_SB_TLABP_ZERO THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`w:real^(3,1)finite_sum`; `m:int`]) THEN
  ASM_REWRITE_TAC[]);;


let NS_PF_SB_PHYS_PR_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (Wa:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) q0 (w:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_slot_system c g /\
     (!lab m p. lab IN ns_labels c g /\ m IN Hs /\ ~(Wa lab m p = vec 0)
                ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab) /\
     drop(sndcart w) < &1 /\ q0 / &2 < ns_qq (ns69_h c) w
     ==> ns_phys (ns69_h c) (ns_wave_pr c g us Hs Wa) w =
         vsum {lab | lab IN ns_labels c g /\ q0 / &8 < ns_bQ (ns_lband lab)}
              (\lab. ns_pf_sb_tlabp c g us Hs Wa lab w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  REWRITE_TAC[ns_phys; ns_wave_pr; LIFT_SUM; o_DEF; GSYM ns_pf_sb_tlabp] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_LABS_AT_NEAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[IN_ELIM_THM; ns_labs_at] THEN
  STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_TLABP_ZERO THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_lpt2 (ns69_h c) (ns_lband lab) w (ns_yph (ns69_h c) (ns_mer w)) IN ns_Edom c g lab`
  MP_TAC THENL
   [REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`;
       `ns_lpt2 (ns69_h c) (ns_lband lab) w (ns_yph (ns69_h c) (ns_mer w))`] o
       check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
    ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;

let NS_PF_SB_WAVE_PR_PHYS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
 (Wa:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) (Av:num#(int#int#int)#bool->real) M.
  ns69_setup c g us /\ FINITE Hs /\
  (!lab m. lab IN ns_labels c g /\ m IN Hs
           ==> smooth_map_on (ns_ldom (ns69_h c)) (Wa lab m) /\
               (!p. ~(Wa lab m p = vec 0)
                    ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                        fstcart p IN ns_Kstar c g lab /\
                        ns69_Xa c <= ns_Xc (ns69_h c) (fstcart p) /\
                        ns_Xc (ns69_h c) (fstcart p) <= ns69_Xb c) /\
               ns_jet_bound M (ns_ldom (ns69_h c)) (Wa lab m) (Av lab)) /\
  (!lab. &0 <= Av lab)
  ==> ?C b. !l z. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= M /\ z IN ns69_dom c g
                  ==> norm(iterated_partial l (ns_phys (ns69_h c) (ns_wave_pr c g us Hs Wa)) z) <=
                      C * ns_qlog (ns69_h c) z pow b *
                      ns_qq (ns69_h c) z rpow (--(&2 * ns_aexp (ns69_h c)) - &10 * &M) *
                      sum {lab | lab IN ns_labels c g /\ ns_mer z IN ns_Kphys c g lab} Av`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g /\ &0 < ns69g_r0 g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC;
      UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]];
    ALL_TAC] THEN
  LABEL_TAC "hyp" (ASSUME
   `!lab m. lab IN ns_labels c g /\ m IN (Hs:int->bool)
              ==> smooth_map_on (ns_ldom (ns69_h c))
                    ((Wa:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m) /\
                  (!p. ~(Wa lab m p = vec 0)
                       ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                           fstcart p IN ns_Kstar c g lab /\
                           ns69_Xa c <= ns_Xc (ns69_h c) (fstcart p) /\
                           ns_Xc (ns69_h c) (fstcart p) <= ns69_Xb c) /\
                  ns_jet_bound M (ns_ldom (ns69_h c)) (Wa lab m)
                    ((Av:num#(int#int#int)#bool->real) lab)`) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `Wa:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Av:num#(int#int#int)#bool->real`; `M:num`] NS_PF_SB_TLABP_JETS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "hyp" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `C1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tj")))] THEN
  MAP_EVERY EXISTS_TAC [`C1 * &4 rpow (abs(--(&2 * ns_aexp (ns69_h c)) - &9 * &M))`; `0`] THEN
  REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1 /\
                ns_qq (ns69_h c) z < ns_bQ (ns69g_n0 g) / &2` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_qq (ns69_h c) z <= &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns69g_n0 g` NS_PF_SB_BQ_LE1) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q0 = ns_qq (ns69_h c) z` THEN
  ABBREV_TAC `L = {lab | lab IN ns_labels c g /\ q0 / &8 < ns_bQ (ns_lband lab)}` THEN
  SUBGOAL_THEN `FINITE (L:(num#(int#int#int)#bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN MATCH_MP_TAC NS_PF_SB_LABELS_NEAR_FINITE THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Sz = {lab | lab IN ns_labels c g /\ ns_mer z IN ns_Kphys c g lab}` THEN
  SUBGOAL_THEN `FINITE (Sz:(num#(int#int#int)#bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Sz" THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_LABELS_POINT_COUNT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Cc:real` (MP_TAC o SPEC `ns_mer (z:real^(3,1)finite_sum)`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `K0 = C1 * &4 rpow (abs(--(&2 * ns_aexp (ns69_h c)) - &9 * &M)) * q0 rpow (--(&2 * ns_aexp (ns69_h c)) - &10 * &M)` THEN
  SUBGOAL_THEN `&0 <= K0` ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the pointwise bound by the finite sum of label bounds *)
  MP_TAC(ISPECL
   [`M:num`; `ns_phys (ns69_h c) (ns_wave_pr c g us Hs Wa)`;
    `ns_pf_sb_tlabp c g us Hs Wa`; `L:(num#(int#int#int)#bool)->bool`;
    `\lab. if ns_mer z IN ns_Kphys c g lab /\ ns69_Xa c <= ns_XX (ns69_h c) z /\
              ns_XX (ns69_h c) z <= ns69_Xb c
           then C1 * Av lab * ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c)) - &9 * &M) else &0`;
    `z:real^(3,1)finite_sum`;
    `{w:real^(3,1)finite_sum | w IN ns69_dom c g /\ q0 / &2 < drop(lift(ns_qq (ns69_h c) w))}`]
   NS_PF_SB_JET_AT_FINITE_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_LOC_OPEN_GT THEN ASM_SIMP_TAC[NS_PF_SB_DOM_OPEN] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[ns69_dom] THEN
      ASM_SIMP_TAC[NS_PF_SB_QQ_SMOOTH_DOM];
      REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `w:real^(3,1)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN STRIP_TAC THEN
      EXPAND_TAC "L" THEN MATCH_MP_TAC NS_PF_SB_PHYS_PR_LOCAL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "hyp" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum` o CONJUNCT1 o CONJUNCT2) THEN
          ASM_SIMP_TAC[]];
        ASM_MESON_TAC[NS_PF_SB_DOM]];
      ALL_TAC] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL
     [EXISTS_TAC `ns_pf_sb_bnbhd (ns69_h c) (ns_lband lab) (ns69_Xa c / &2) (&4 * ns69_Xb c + &1)` THEN
      USE_THEN "tj" (MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`; `ns69_Xa c / &2`; `&4 * ns69_Xb c + &1`]
               NS_PF_SB_BNBHD) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`]
               NS_PF_SB_ACTIVE_BNBHD) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                    `Wa:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                    `lab:num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`] NS_PF_SB_TLABP_VANISH) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "hyp" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum` o CONJUNCT1 o CONJUNCT2) THEN
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `Ov:real^(3,1)finite_sum->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `Ov:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
        EXISTS_TAC `\w:real^(3,1)finite_sum. vec 0:real^1` THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST];
        REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`l':num list`; `Ov:real^(3,1)finite_sum->bool`;
                       `ns_pf_sb_tlabp c g us Hs Wa lab`; `x:real^(3,1)finite_sum`]
               NS_PF_SB_ITER_ZERO_OPEN) THEN
        ASM_SIMP_TAC[NORM_0; REAL_LE_REFL]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[NS_PF_SB_DIMINDEX_31] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  (* the sum estimate *)
  TRANS_TAC REAL_LE_TRANS
   `sum L (\lab:num#(int#int#int)#bool. K0 * (if lab IN Sz then (Av:num#(int#int#int)#bool->real) lab else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL]] THEN
    SUBGOAL_THEN `(lab:num#(int#int#int)#bool) IN Sz` ASSUME_TAC THENL
     [EXPAND_TAC "Sz" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`]
           NS_PF_SB_ACTIVE_BNBHD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXPAND_TAC "K0" THEN
    SUBGOAL_THEN
     `ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c)) - &9 * &M) <=
      &4 rpow (abs(--(&2 * ns_aexp (ns69_h c)) - &9 * &M)) * q0 rpow (--(&2 * ns_aexp (ns69_h c)) - &10 * &M)`
    MP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&4 rpow (abs(--(&2 * ns_aexp (ns69_h c)) - &9 * &M)) * q0 rpow (--(&2 * ns_aexp (ns69_h c)) - &9 * &M)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_SB_BQ_VS_Q4 THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS] THEN
        MP_TAC(SPEC `ns_lband lab` NS_PF_LABELS_BQ_POS) THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC;
          MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= C1 * (Av:num#(int#int#int)#bool->real) lab` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o C CONJ (ASSUME
     `ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c)) - &9 * &M) <=
      &4 rpow (abs(--(&2 * ns_aexp (ns69_h c)) - &9 * &M)) * q0 rpow (--(&2 * ns_aexp (ns69_h c)) - &10 * &M)`)) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  SUBGOAL_THEN
   `sum L (\lab:num#(int#int#int)#bool. if lab IN Sz then (Av:num#(int#int#int)#bool->real) lab else &0) <=
    sum (Sz:(num#(int#int#int)#bool)->bool) Av`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o CONJ (ASSUME `&0 <= K0`)) THEN
  EXPAND_TAC "K0" THEN REAL_ARITH_TAC);;

print_string "NS_PF_SB_F35_LOADED\n";;

print_string "NS_PF_STAGEBOUNDS_WAVE_LOADED\n";;
