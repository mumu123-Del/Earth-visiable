(* ========================================================================= *)
(* Unit ns_p55_asm: the assembly of Proposition 5.5.  NS_P55_BASE_FIELD      *)
(* (Prop 5.5 with the exterior gauge, from the Theorem 4.6 interface plus    *)
(* the facts G1-G3) and NS_P55_PROPOSITION_FROM_GAPS, from the four          *)
(* component units ns_p55_l51, ns_p55_l52, ns_p55_p53 and ns_p55_l54.        *)
(* ========================================================================= *)

needs "src/ns_p55_base.ml";;
needs "src/ns_p55_l51.ml";;
needs "src/ns_p55_l52.ml";;
needs "src/ns_p55_p53.ml";;
needs "src/ns_p55_l54.ml";;

prioritize_real();;

type_invention_error := true;;


(* ========================================================================= *)
(* Fragment f2 (assembly): the realized base fields, the chart               *)
(* ns_sim_point, openness of q- and X-sublevel sets, the cutoff chi, and    *)
(* local finiteness of the cutoff sums.                                     *)
(* ========================================================================= *)

(* The realized fields of Proposition 5.5 for a cutoff schedule a:           *)
(* A_B = A_0 + sum chi(a_n q) A_n, and so on; E_B = F_slow(realized).        *)
let ns_p55_AB = new_definition
 `ns_p55_AB h (a:num->real) (Us:num->real^2->real^1) (z:real^(3,1)finite_sum) =
    ns_p55_A h Us 0 z + ns_p55_cutsum h a (ns_p55_A h Us) z`;;

let ns_p55_BB = new_definition
 `ns_p55_BB h (a:num->real) (Fs:num->real^2->real^1) (z:real^(3,1)finite_sum) =
    ns_p55_B h Fs 0 z + ns_p55_cutsum h a (ns_p55_B h Fs) z`;;

let ns_p55_pB = new_definition
 `ns_p55_pB h (a:num->real) (Ps:num->real^2->real^1) (z:real^(3,1)finite_sum) =
    ns_p55_p h Ps 0 z + ns_p55_cutsum h a (ns_p55_p h Ps) z`;;

let ns_p55_ThB = new_definition
 `ns_p55_ThB h (a:num->real) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
             (z:real^(3,1)finite_sum) =
    ns_p55_Sth h Fs Us 0 z + ns_p55_cutsum h a (ns_p55_Sth h Fs Us) z`;;

let ns_p55_TzB = new_definition
 `ns_p55_TzB h (a:num->real) (Us:num->real^2->real^1) (Ps:num->real^2->real^1)
             (z:real^(3,1)finite_sum) =
    ns_p55_Sz h Us Ps 0 z + ns_p55_cutsum h a (ns_p55_Sz h Us Ps) z`;;

let ns_p55_EB = new_definition
 `ns_p55_EB h (a:num->real) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
            (Ps:num->real^2->real^1) (z:real^(3,1)finite_sum) =
    ns_p55_Fslow (ns_p55_AB h a Us) (ns_p55_BB h a Fs) (ns_p55_pB h a Ps)
                 (ns_p55_ThB h a Fs Us) (ns_p55_TzB h a Us Ps) z`;;

(* ------------------------------------------------------------------------- *)
(* The chart w = (q, X, eta) |-> ns_sim_point h w.                           *)
(* ------------------------------------------------------------------------- *)

let NS_P55_SIM_COORDS = prove
 (`!h (w:real^3).
     fstcart(ns_sim_point h w)$1 = sqrt(&2 * w$1 * w$2) /\
     fstcart(ns_sim_point h w)$2 = &0 /\
     fstcart(ns_sim_point h w)$3 = w$1 rpow (&1 / &2 - h) * w$3 /\
     drop(sndcart(ns_sim_point h w)) = &1 - w$1 * (&1 - w$3 pow 2)`,
  REWRITE_TAC[ns_sim_point; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  REWRITE_TAC[VECTOR_3]);;

let NS_P55_ETA_SQ_LT = prove
 (`!eta. abs eta < &1 ==> eta pow 2 < &1`,
  REWRITE_TAC[ABS_SQUARE_LT_1]);;

let NS_P55_SIM_T1 = prove
 (`!h (w:real^3). &0 < w$1 /\ abs(w$3) < &1
                  ==> drop(sndcart(ns_sim_point h w)) < &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_P55_SIM_COORDS] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < a ==> &1 - a < &1`) THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x < &1 ==> &0 < &1 - x`) THEN
  ASM_SIMP_TAC[NS_P55_ETA_SQ_LT]);;

let NS_P55_RPOW_D_SQ = prove
 (`!h q. &0 < q ==> (q rpow (&1 / &2 - h)) pow 2 * q rpow (&2 * h) = q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POW_2] THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
  REWRITE_TAC[REAL_ARITH `(&1 / &2 - h) + (&1 / &2 - h) + &2 * h = &1`] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
  REWRITE_TAC[REAL_ARITH `((&1 / &2 - h) + (&1 / &2 - h)) + &2 * h = &1`] THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1]);;

let NS_P55_SIM_QQ = prove
 (`!h (w:real^3). &0 < h /\ h < &1 / &2 /\ &0 < w$1 /\ abs(w$3) < &1
                  ==> ns_qq h (ns_sim_point h w) = w$1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_qq; NS_P55_SIM_COORDS] THEN
  REWRITE_TAC[REAL_ARITH `&1 - (&1 - x) = x`] THEN
  MATCH_MP_TAC NS_Q_UNIQUE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x < &1 ==> &0 < &1 - x`) THEN
    ASM_SIMP_TAC[NS_P55_ETA_SQ_LT];
    REWRITE_TAC[REAL_POW_MUL] THEN
    REWRITE_TAC[REAL_ARITH `(a * b) * c = b * (a * c)`] THEN
    ASM_SIMP_TAC[NS_P55_RPOW_D_SQ] THEN REAL_ARITH_TAC]);;

let NS_P55_SIM_XX = prove
 (`!h (w:real^3). &0 < h /\ h < &1 / &2 /\ &0 < w$1 /\ &0 <= w$2 /\ abs(w$3) < &1
                  ==> ns_XX h (ns_sim_point h w) = w$2`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_XX; NS_P55_SIM_QQ] THEN
  REWRITE_TAC[ns_rr2; NS_P55_SIM_COORDS] THEN
  SUBGOAL_THEN `&0 <= &2 * (w:real^3)$1 * w$2` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_POW_2] THEN UNDISCH_TAC `&0 < (w:real^3)$1` THEN CONV_TAC REAL_FIELD);;

let NS_P55_SIM_ETA = prove
 (`!h (w:real^3). &0 < h /\ h < &1 / &2 /\ &0 < w$1 /\ abs(w$3) < &1
                  ==> ns_eta h (ns_sim_point h w) = w$3`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_eta; NS_P55_SIM_QQ] THEN
  REWRITE_TAC[NS_P55_SIM_COORDS] THEN
  REWRITE_TAC[REAL_ARITH `(a * b) * c = b * (a * c)`] THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
  REWRITE_TAC[REAL_ARITH `(&1 / &2 - h) + --(&1 / &2 - h) = &0`; RPOW_0] THEN
  REAL_ARITH_TAC);;

let NS_P55_SIM_MAP = prove
 (`!h (w:real^3). &0 < h /\ h < &1 / &2 /\ &0 < w$1 /\ &0 <= w$2 /\ abs(w$3) < &1
                  ==> ns_sim_map h (ns_sim_point h w) = vector[w$2; w$3]`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_sim_map; NS_P55_SIM_XX; NS_P55_SIM_ETA]);;

(* ------------------------------------------------------------------------- *)
(* Openness of sublevel sets of smooth scalar fields on T1.                  *)
(* ------------------------------------------------------------------------- *)

let NS_P55_OPEN_PREIMAGE = prove
 (`!(f:real^(3,1)finite_sum->real^1) t.
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} f /\ open t
     ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ f z IN t}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^(3,1)finite_sum->real^1`;
                 `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`; `t:real^1->bool`]
         CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; NS_QSCALE_OPEN_TIME; IN_ELIM_THM]);;

let NS_P55_OPEN_QQ_GT = prove
 (`!h c. &0 < h /\ h < &1 / &2
         ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ c < ns_qq h z}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^(3,1)finite_sum. lift(ns_qq h z)`; `{y:real^1 | y$1 > c}`]
         NS_P55_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[NS_QQ_SMOOTH; OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM drop; LIFT_DROP; real_gt]);;

let NS_P55_OPEN_QQ_LT = prove
 (`!h c. &0 < h /\ h < &1 / &2
         ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z < c}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^(3,1)finite_sum. lift(ns_qq h z)`; `{y:real^1 | y$1 < c}`]
         NS_P55_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[NS_QQ_SMOOTH; OPEN_HALFSPACE_COMPONENT_LT; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM drop; LIFT_DROP]);;

let NS_P55_OPEN_XX_GT = prove
 (`!h c. &0 < h /\ h < &1 / &2
         ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ c < ns_XX h z}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^(3,1)finite_sum. lift(ns_XX h z)`; `{y:real^1 | y$1 > c}`]
         NS_P55_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[NS_SIM_XX_SMOOTH; OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM drop; LIFT_DROP; real_gt]);;

let NS_P55_OPEN_XX_LT = prove
 (`!h c. &0 < h /\ h < &1 / &2
         ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_XX h z < c}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^(3,1)finite_sum. lift(ns_XX h z)`; `{y:real^1 | y$1 < c}`]
         NS_P55_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[NS_SIM_XX_SMOOTH; OPEN_HALFSPACE_COMPONENT_LT; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM drop; LIFT_DROP]);;

(* ------------------------------------------------------------------------- *)
(* The cutoff chi.                                                           *)
(* ------------------------------------------------------------------------- *)

let NS_P55_CHI_1 = prove
 (`!s. s <= &1 / &2 ==> ns_p55_chi s = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_chi] THEN MATCH_MP_TAC SMOOTH_STEP_1 THEN
  ASM_REAL_ARITH_TAC);;

let NS_P55_CHI_0 = prove
 (`!s. &1 <= s ==> ns_p55_chi s = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_chi] THEN MATCH_MP_TAC SMOOTH_STEP_0 THEN
  ASM_REAL_ARITH_TAC);;

let NS_P55_CHI_BOUNDS = prove
 (`!s. &0 <= ns_p55_chi s /\ ns_p55_chi s <= &1`,
  REWRITE_TAC[ns_p55_chi; SMOOTH_STEP_BOUNDS]);;

let NS_P55_CHI_SMOOTH = prove
 (`smooth_map_on (:real^1) (lift o ns_p55_chi o drop)`,
  SUBGOAL_THEN `(lift o ns_p55_chi o drop) =
                (lift o smooth_step o drop) o (\x:real^1. lift(&2) - &2 % x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_p55_chi; DROP_SUB; DROP_CMUL; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; SMOOTH_STEP_SMOOTH; IN_UNIV] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
  REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
  REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_ID]);;

(* ------------------------------------------------------------------------- *)
(* Schedules: positive, doubling scales are monotone and unbounded.          *)
(* ------------------------------------------------------------------------- *)

let NS_P55_SCALE_MONO = prove
 (`!a:num->real. (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j))
                 ==> !m n. m <= n ==> a m <= a n`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `\m n. (a:num->real) m <= a n` TRANSITIVE_STEPWISE_LE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC);;

let NS_P55_SCALE_POW = prove
 (`!a:num->real. (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j))
                 ==> !n. &2 pow n * a 0 <= a n`,
  GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[real_pow; REAL_MUL_LID; REAL_LE_REFL] THEN
  TRANS_TAC REAL_LE_TRANS `&2 * a(n:num)` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_P55_SCALE_EXCEEDS = prove
 (`!a:num->real. (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j))
                 ==> !M. ?N. M < a N`,
  GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(SPECL [`&2`; `M / a(0:num)`] REAL_ARCH_POW) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  TRANS_TAC REAL_LTE_TRANS `&2 pow N * a(0:num)` THEN
  ASM_SIMP_TAC[NS_P55_SCALE_POW; GSYM REAL_LT_LDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Local finiteness: where inv(a N) < q, the cutoff sum is a sum over 1..N. *)
(* ------------------------------------------------------------------------- *)

let NS_P55_CUTSUM_FINITE = prove
 (`!h (a:num->real) (Z:num->real^(3,1)finite_sum->real^N) n z.
     (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\ inv(a n) < ns_qq h z
     ==> ns_p55_cutsum h a Z z =
         vsum(1..n) (\j. ns_p55_chi(a j * ns_qq h z) % Z j z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_cutsum] THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
   [TRANS_TAC REAL_LT_TRANS `inv((a:num->real) n)` THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 < (a:num->real) n * ns_qq h z` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `ns_qq h z`; `(a:num->real) n`] REAL_LT_LDIV_EQ) THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_LID] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `a:num->real` NS_P55_SCALE_MONO) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:num->real) n * ns_qq h z <= a j * ns_qq h z` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ns_p55_chi((a:num->real) j * ns_qq h z) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_P55_CHI_0 THEN ASM_MESON_TAC[REAL_NOT_LT];
      REWRITE_TAC[VECTOR_MUL_LZERO]]]);;

(* ========================================================================= *)
(* Fragment f3 (assembly): local finiteness on neighbourhoods, rotations,   *)
(* the leading field in coefficient form, and physical supports.            *)
(* ========================================================================= *)

let NS_P55_CUTSUM_LOCAL = prove
 (`!h (a:num->real) (Z:num->real^(3,1)finite_sum->real^N) z0.
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     drop(sndcart z0) < &1
     ==> ?n. !z. drop(sndcart z) < &1 /\ ns_qq h z0 / &2 < ns_qq h z
                 ==> ns_p55_cutsum h a Z z =
                     vsum(1..n) (\j. ns_p55_chi(a j * ns_qq h z) % Z j z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq h z0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_SIM_QQ_POS]; ALL_TAC] THEN
  MP_TAC(ISPEC `a:num->real` NS_P55_SCALE_EXCEEDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `&2 / ns_qq h z0`) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55_CUTSUM_FINITE THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LTE_TRANS `ns_qq h z0 / &2` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `&0 < (a:num->real) n` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `&2 / ns_qq h z0 < (a:num->real) n` THEN
  UNDISCH_TAC `&0 < ns_qq h z0` THEN UNDISCH_TAC `&0 < (a:num->real) n` THEN
  SPEC_TAC(`(a:num->real) n`,`an:real`) THEN SPEC_TAC(`ns_qq h z0`,`q0:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`&2 / q0`; `an:real`] REAL_LT_INV2) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &2`; REAL_INV_DIV]);;

(* ------------------------------------------------------------------------- *)
(* Rotations about the z-axis.                                               *)
(* ------------------------------------------------------------------------- *)

let NS_P55_ROT_COORDS = prove
 (`!c s (z:real^(3,1)finite_sum).
     fstcart(ns_rot c s z)$1 = c * fstcart z$1 - s * fstcart z$2 /\
     fstcart(ns_rot c s z)$2 = s * fstcart z$1 + c * fstcart z$2 /\
     fstcart(ns_rot c s z)$3 = fstcart z$3 /\
     sndcart(ns_rot c s z) = sndcart z`,
  REWRITE_TAC[ns_rot; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3]);;

let NS_P55_ROT_QQ = prove
 (`!h c s (z:real^(3,1)finite_sum). ns_qq h (ns_rot c s z) = ns_qq h z`,
  REWRITE_TAC[ns_qq; NS_P55_ROT_COORDS]);;

let NS_P55_ROT_RR2 = prove
 (`!c s (z:real^(3,1)finite_sum).
     c pow 2 + s pow 2 = &1 ==> ns_rr2 (ns_rot c s z) = ns_rr2 z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rr2; NS_P55_ROT_COORDS] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING);;

let NS_P55_ROT_XX = prove
 (`!h c s (z:real^(3,1)finite_sum).
     c pow 2 + s pow 2 = &1 ==> ns_XX h (ns_rot c s z) = ns_XX h z`,
  SIMP_TAC[ns_XX; NS_P55_ROT_RR2; NS_P55_ROT_QQ]);;

let NS_P55_ROT_ETA = prove
 (`!h c s (z:real^(3,1)finite_sum). ns_eta h (ns_rot c s z) = ns_eta h z`,
  REWRITE_TAC[ns_eta; NS_P55_ROT_QQ; NS_P55_ROT_COORDS]);;

let NS_P55_ROT_SIM_MAP = prove
 (`!h c s (z:real^(3,1)finite_sum).
     c pow 2 + s pow 2 = &1 ==> ns_sim_map h (ns_rot c s z) = ns_sim_map h z`,
  SIMP_TAC[ns_sim_map; NS_P55_ROT_XX; NS_P55_ROT_ETA]);;

let NS_P55_ROT_AZI = prove
 (`!c s (z:real^(3,1)finite_sum).
     vector[--(fstcart(ns_rot c s z)$2); fstcart(ns_rot c s z)$1; &0]:real^3 =
     ns_rot3 c s (vector[--(fstcart z$2); fstcart z$1; &0])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_rot3; NS_P55_ROT_COORDS] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC);;

let NS_P55_ROT3_LINEAR = prove
 (`!c s. linear(ns_rot3 c s)`,
  REWRITE_TAC[linear; ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_P55_ROT3_CMUL = prove
 (`!c s k (v:real^3). ns_rot3 c s (k % v) = k % ns_rot3 c s v`,
  MESON_TAC[NS_P55_ROT3_LINEAR; LINEAR_CMUL]);;

let NS_P55_ROT_A = prove
 (`!h (Us:num->real^2->real^1) n c s (z:real^(3,1)finite_sum).
     c pow 2 + s pow 2 = &1
     ==> ns_p55_A h Us n (ns_rot c s z) = ns_rot3 c s (ns_p55_A h Us n z)`,
  SIMP_TAC[ns_p55_A; NS_P55_ROT_QQ; NS_P55_ROT_XX; NS_P55_ROT_ETA; NS_P55_ROT_AZI;
           NS_P55_ROT3_CMUL]);;

let NS_P55_ROT_B = prove
 (`!h (Fs:num->real^2->real^1) n c s (z:real^(3,1)finite_sum).
     c pow 2 + s pow 2 = &1
     ==> ns_p55_B h Fs n (ns_rot c s z) = ns_rot3 c s (ns_p55_B h Fs n z)`,
  SIMP_TAC[ns_p55_B; NS_P55_ROT_QQ; NS_P55_ROT_SIM_MAP; NS_P55_ROT_AZI;
           NS_P55_ROT3_CMUL]);;

let NS_P55_ROT_P = prove
 (`!h (Ps:num->real^2->real^1) n c s (z:real^(3,1)finite_sum).
     c pow 2 + s pow 2 = &1 ==> ns_p55_p h Ps n (ns_rot c s z) = ns_p55_p h Ps n z`,
  SIMP_TAC[ns_p55_p; NS_P55_ROT_QQ; NS_P55_ROT_SIM_MAP]);;

let NS_P55_ROT_STH = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n c s (z:real^(3,1)finite_sum).
     c pow 2 + s pow 2 = &1
     ==> ns_p55_Sth h Fs Us n (ns_rot c s z) = ns_p55_Sth h Fs Us n z`,
  SIMP_TAC[ns_p55_Sth; NS_P55_ROT_QQ; NS_P55_ROT_XX; NS_P55_ROT_ETA]);;

let NS_P55_ROT_SZ = prove
 (`!h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n c s (z:real^(3,1)finite_sum).
     c pow 2 + s pow 2 = &1
     ==> ns_p55_Sz h Us Ps n (ns_rot c s z) = ns_p55_Sz h Us Ps n z`,
  SIMP_TAC[ns_p55_Sz; NS_P55_ROT_QQ; NS_P55_ROT_XX; NS_P55_ROT_ETA]);;

let NS_P55_CUTSUM_INDEX_FINITE = prove
 (`!(a:num->real) q.
     (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\ &0 < q
     ==> FINITE {j | 1 <= j /\ a j * q < &1}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `a:num->real` NS_P55_SCALE_EXCEEDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num` o SPEC `inv q`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..N` THEN
  REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `a:num->real` NS_P55_SCALE_MONO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`N:num`; `j:num`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `inv q * q = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv q * q <= (a:num->real) j * q` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NS_P55_ROT_CUTSUM3 = prove
 (`!h (a:num->real) (Z:num->real^(3,1)finite_sum->real^3) c s (z:real^(3,1)finite_sum).
     (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\ &0 < ns_qq h z /\
     (!j. Z j (ns_rot c s z) = ns_rot3 c s (Z j z))
     ==> ns_p55_cutsum h a Z (ns_rot c s z) = ns_rot3 c s (ns_p55_cutsum h a Z z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_cutsum; NS_P55_ROT_QQ] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:num->real`; `ns_qq h z`] NS_P55_CUTSUM_INDEX_FINITE) THEN
  ASM_SIMP_TAC[LINEAR_VSUM; NS_P55_ROT3_LINEAR; o_DEF; NS_P55_ROT3_CMUL]);;

let NS_P55_ROT_CUTSUM1 = prove
 (`!h (a:num->real) (Z:num->real^(3,1)finite_sum->real^1) c s (z:real^(3,1)finite_sum).
     (!j. Z j (ns_rot c s z) = Z j z)
     ==> ns_p55_cutsum h a Z (ns_rot c s z) = ns_p55_cutsum h a Z z`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_p55_cutsum; NS_P55_ROT_QQ]);;

(* ------------------------------------------------------------------------- *)
(* Clauses of the Theorem 4.6 interface used below.                          *)
(* ------------------------------------------------------------------------- *)

let NS_P55_LP_BASIC = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> &0 < h /\ h < &1 / &100 /\ &0 < Xa /\ Xa < Xan /\ Xan < Xb /\
         Xa < Xv /\ Xv < Xb /\ Xa < p1 /\ p1 < p2 /\ p2 < m1 /\ m1 < m2 /\ m2 < Xv`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_P55_LP_T0SUPP = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !X eta. &0 < X /\ abs eta < &1 /\ (X <= Xa \/ Xb <= X)
                 ==> ns_profT0th h Fp U X eta = &0 /\ ns_profT0z h Fp U Pi X eta = &0`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let NS_P55_LP_SMOOTH = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> ?V. open V /\ {w:real^2 | &0 <= w$1 /\ abs(w$2) < &1} SUBSET V /\
             smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
             smooth_map_on V (\w. lift(ns_profV0X h U (w$1) (w$2)))`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The leading field (4.3) in the coefficient form of f0.  The coordinate   *)
(* lemma is NS_P42_CYL_COORDS of ns_prop42.ml (not loaded here), restated.  *)
(* ------------------------------------------------------------------------- *)

let NS_P55_CYL_COORDS = prove
 (`!h (z:real^(3,1)finite_sum).
     ns_w_q h (ns_cyl_map z) = ns_qq h z /\
     ns_w_X h (ns_cyl_map z) = ns_XX h z /\
     ns_w_eta h (ns_cyl_map z) = ns_eta h z /\
     vector[ns_w_X h (ns_cyl_map z); ns_w_eta h (ns_cyl_map z)] = ns_sim_map h z`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_w_q h (ns_cyl_map z) = ns_qq h z` ASSUME_TAC THENL
   [REWRITE_TAC[ns_w_q; ns_qq; NS_CYL_MAP_COMPONENTS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_w_X; ns_w_eta; ns_sim_map; ns_XX; ns_eta; ns_rr2;
                  NS_CYL_MAP_COMPONENTS]);;

let NS_P55_LAM_0 = prove
 (`!h. ns_p55_lam h 0 = &0`,
  REWRITE_TAC[ns_p55_lam] THEN REAL_ARITH_TAC);;

let NS_P55_V0X_0 = prove
 (`!h (u:real^2->real^1) X eta. ns_p55_V0X h 0 u X eta = ns_profV0X h u X eta`,
  REWRITE_TAC[ns_p55_V0X; ns_profV0X; NS_P55_LAM_0; REAL_ADD_RID; real_div] THEN
  REAL_ARITH_TAC);;

let NS_P55_LEAD_VELOCITY = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Fp:real^2->real^1)
    (U:real^2->real^1) (z:real^(3,1)finite_sum).
     Fs 0 = Fp /\ Us 0 = U /\ &0 < ns_qq h z
     ==> ns_p55_umer h Us 0 z + ns_p55_B h Fs 0 z = ns_lead_velocity h Fp U z`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_lead_velocity; ns_axisym_field; ns_lead_al; ns_lead_be; ns_lead_ga;
                  ns_w_prof; NS_P55_CYL_COORDS; ns_p55_umer; ns_p55_B; NS_P55_LAM_0;
                  NS_P55_V0X_0; LIFT_DROP; REAL_ADD_RID] THEN
  REWRITE_TAC[REAL_ARITH `&0 - &1 = --(&1)`] THEN
  ASM_SIMP_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

let NS_P55_LEAD_PRESSURE = prove
 (`!h (Ps:num->real^2->real^1) (Pi:real^2->real^1) (z:real^(3,1)finite_sum).
     Ps 0 = Pi ==> ns_p55_p h Ps 0 z = ns_lead_pressure h Pi z`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_lead_pressure; ns_lead_pr; ns_w_prof; NS_P55_CYL_COORDS;
                  ns_p55_p; NS_P55_LAM_0; REAL_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* Physical supports of the coefficient fields.                              *)
(* ------------------------------------------------------------------------- *)

let NS_P55_VEC3_ZERO = prove
 (`vector[&0; &0; &0]:real^3 = vec 0`,
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT]);;

let NS_P55_FINAL_XP = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n
    (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
     drop(sndcart z) < &1 /\ Xp <= ns_XX h z
     ==> ns_p55_A h Us n z = vec 0 /\ ns_p55_B h Fs n z = vec 0 /\
         ns_p55_p h Ps n z = vec 0 /\ ns_p55_umer h Us n z = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55_final] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_X_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ns_XX h z`; `ns_eta h z`] o
    check (fun th -> can (find_term ((=) `Xp:real`)) (concl th) &&
                     can (find_term ((=) `ns_p55_V0X`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55_A; ns_p55_B; ns_p55_p; ns_p55_umer; ns_sim_map] THEN
  REWRITE_TAC[GSYM ns_pv] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_MUL_RZERO; VECTOR_MUL_LZERO; LIFT_NUM; NS_P55_VEC3_ZERO]);;

let NS_P55_FINAL_P2 = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n
    (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
     drop(sndcart z) < &1 /\ p2 <= ns_XX h z
     ==> ns_p55_A h Us n z = vec 0 /\ ns_p55_B h Fs n z = vec 0 /\
         ns_p55_umer h Us n z = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55_final] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_X_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ns_XX h z`; `ns_eta h z`] o
    check (fun th -> can (find_term ((=) `p2:real`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55_A; ns_p55_B; ns_p55_umer; ns_sim_map] THEN
  REWRITE_TAC[GSYM ns_pv] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_MUL_RZERO; VECTOR_MUL_LZERO; LIFT_NUM; NS_P55_VEC3_ZERO]);;

let NS_P55_FSTRESS_SUPP = prove
 (`!h Xa Xb (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xm Xp
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n
    (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n /\
     drop(sndcart z) < &1 /\ (ns_XX h z <= Xm \/ Xb <= ns_XX h z \/ (2 <= n /\ Xp <= ns_XX h z))
     ==> ns_p55_Sth h Fs Us n z = vec 0 /\ ns_p55_Sz h Us Ps n z = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55_fstress] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_X_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55_Sth; ns_p55_Sz] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`ns_XX h z`; `ns_eta h z`] o
      check (fun th -> can (find_term ((=) `Xm:real`)) (concl th)));
    FIRST_X_ASSUM(MP_TAC o SPECL [`ns_XX h z`; `ns_eta h z`] o
      check (fun th -> can (find_term ((=) `Xm:real`)) (concl th)));
    FIRST_X_ASSUM(MP_TAC o SPECL [`ns_XX h z`; `ns_eta h z`] o
      check (fun th -> can (find_term ((=) `Xp:real`)) (concl th)) o
      MATCH_MP (ASSUME `2 <= n ==> !X eta. Xp <= X /\ abs eta < &1
                        ==> ns_p55_Tth h Fs Us n X eta = &0 /\
                            ns_p55_Tz h Us Ps n X eta = &0`))] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; LIFT_NUM]);;

let NS_P55_STRESS0_SUPP = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1)
    (z:real^(3,1)finite_sum).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     (!X eta. &0 < X /\ abs eta < &1
              ==> ns_p55_Tth h Fs Us 0 X eta = ns_profT0th h Fp U X eta /\
                  ns_p55_Tz h Us Ps 0 X eta = ns_profT0z h Fp U Pi X eta) /\
     drop(sndcart z) < &1 /\ (ns_XX h z <= Xa \/ Xb <= ns_XX h z)
     ==> ns_p55_Sth h Fs Us 0 z = vec 0 /\ ns_p55_Sz h Us Ps 0 z = vec 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC) THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_X_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[ns_p55_Sth; ns_p55_Sz] THEN
  ASM_CASES_TAC `ns_XX h z = &0` THENL
   [ASM_REWRITE_TAC[ns_p55_Tth; ns_p55_Tz; real_div; REAL_INV_0; REAL_MUL_RZERO;
                    REAL_MUL_LZERO; SQRT_0; LIFT_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_XX h z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPEC_ALL NS_P55_LP_T0SUPP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ns_XX h z`; `ns_eta h z`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; LIFT_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Azimuthal fields: no axial or radial component, zero divergence.         *)
(* ------------------------------------------------------------------------- *)

let NS_P55_AZI_LINEAR = prove
 (`linear (\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3)`,
  REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_P55_AZI_DIV = prove
 (`!z:real^(3,1)finite_sum.
     ns_div (\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3) z = &0`,
  GEN_TAC THEN REWRITE_TAC[ns_div] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; NS_P55_AZI_LINEAR] THEN
  REWRITE_TAC[NUMSEG_CONV `1..3`] THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 3
                    ==> fstcart(basis i:real^(3,1)finite_sum) = basis i:real^3`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(ISPEC `i:num` (INST_TYPE [`:3`,`:M`; `:1`,`:N`] TEXT_BASIS_LOW)) THEN
    REWRITE_TAC[DIMINDEX_3] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH; VECTOR_3; BASIS_COMPONENT; DIMINDEX_3] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC);;

let NS_P55_DIV_SWIRL = prove
 (`!h b V (f:real^2->real^1) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V f /\
     drop(sndcart z) < &1 /\ ns_sim_map h z IN V
     ==> ns_div (\z. (ns_qq h z rpow b * drop(f(ns_sim_map h z))) %
                     vector[--(fstcart z$2); fstcart z$1; &0]:real^3) z = &0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S = {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_sim_map h z IN V}` THEN
  SUBGOAL_THEN `open (S:real^(3,1)finite_sum->bool) /\ (z:real^(3,1)finite_sum) IN S`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[NS_SIM_OPEN_DOMAIN; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`;
                 `\z:real^(3,1)finite_sum. lift(ns_qq h z rpow b * drop(f(ns_sim_map h z)))`;
                 `\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3`;
                 `z:real^(3,1)finite_sum`] NS_DIV_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_SIM_PROFILE_SMOOTH THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[smooth_map_on; CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN;
                   NS_P55_AZI_LINEAR]];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_P55_AZI_DIV; REAL_MUL_RZERO; REAL_ADD_LID] THEN
  MATCH_MP_TAC NS_GRAD_DOT_AZIMUTHAL THEN
  EXISTS_TAC `ns_qq h z rpow (b - &1) * drop(partial_derivative 1 f (ns_sim_map h z))` THEN
  REWRITE_TAC[VECTOR_3] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `b:real`; `V:real^2->bool`; `f:real^2->real^1`;
                `z:real^(3,1)finite_sum`] NS_SIM_PROFILE_DX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LIFT_DROP; ARITH_EQ] THEN REAL_ARITH_TAC);;

let NS_P55_B_DIV = prove
 (`!h (Fs:num->real^2->real^1) n V (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V (Fs n) /\
     drop(sndcart z) < &1 /\ ns_sim_map h z IN V
     ==> ns_div (ns_p55_B h Fs n) z = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_p55_B h Fs n =
                (\z. (ns_qq h z rpow (--(&1 + h) + ns_p55_lam h n) * drop(Fs n (ns_sim_map h z))) %
                     vector[--(fstcart z$2); fstcart z$1; &0]:real^3)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55_B]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55_DIV_SWIRL THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let NS_P55_B_AZI = prove
 (`!h (Fs:num->real^2->real^1) n (z:real^(3,1)finite_sum).
     ns_p55_B h Fs n z$3 = &0 /\
     fstcart z$1 * ns_p55_B h Fs n z$1 + fstcart z$2 * ns_p55_B h Fs n z$2 = &0`,
  REWRITE_TAC[ns_p55_B; VECTOR_MUL_COMPONENT; VECTOR_3] THEN REAL_ARITH_TAC);;

let NS_P55_CUTSUM_B_AZI = prove
 (`!h (a:num->real) (Fs:num->real^2->real^1) (z:real^(3,1)finite_sum).
     (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\ &0 < ns_qq h z
     ==> ns_p55_cutsum h a (ns_p55_B h Fs) z$3 = &0 /\
         fstcart z$1 * ns_p55_cutsum h a (ns_p55_B h Fs) z$1 +
         fstcart z$2 * ns_p55_cutsum h a (ns_p55_B h Fs) z$2 = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->real`; `ns_qq h z`] NS_P55_CUTSUM_INDEX_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_p55_cutsum; VSUM_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[NS_P55_B_AZI; REAL_MUL_RZERO; SUM_0] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN ASM_SIMP_TAC[GSYM SUM_ADD] THEN
  MATCH_MP_TAC SUM_EQ_0 THEN REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Fs:num->real^2->real^1`; `x:num`; `z:real^(3,1)finite_sum`]
         NS_P55_B_AZI) THEN
  CONV_TAC REAL_RING);;

let NS_P55_DIV_ADD = prove
 (`!(f:real^(3,1)finite_sum->real^3) g z.
     f differentiable at z /\ g differentiable at z
     ==> ns_div (\z. f z + g z) z = ns_div f z + ns_div g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_div] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; VECTOR_ADD_COMPONENT; SUM_ADD_NUMSEG]);;

(* ========================================================================= *)
(* Fragment f4 (assembly): curl of sums and of cut terms, the cutoff fields *)
(* chi(a q), vanishing cut sums; the axis velocity, the exterior and the    *)
(* mean patch (Prop 5.5, Step 2).                                            *)
(* ========================================================================= *)

let NS_P55_CURL_ADD = prove
 (`!(f:real^(3,1)finite_sum->real^3) g z.
     f differentiable at z /\ g differentiable at z
     ==> ns_curl (\z. f z + g z) z = ns_curl f z + ns_curl g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_curl] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; VECTOR_ADD_COMPONENT] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_P55_CURL_VSUM = prove
 (`!(FF:num->real^(3,1)finite_sum->real^3) n z.
     (!j. j IN 1..n ==> FF j differentiable at z)
     ==> ns_curl (\z. vsum(1..n) (\j. FF j z)) z = vsum(1..n) (\j. ns_curl (FF j) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_curl] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_VSUM; FINITE_NUMSEG; ETA_AX] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VSUM_COMPONENT] THEN
  SIMP_TAC[SUM_SUB; FINITE_NUMSEG]);;

let NS_P55_CHIQ_SMOOTH = prove
 (`!h c. &0 < h /\ h < &1 / &2
         ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                           (\z. lift(ns_p55_chi(c * ns_qq h z)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z:real^(3,1)finite_sum. lift(ns_p55_chi(c * ns_qq h z))) =
                (lift o ns_p55_chi o drop) o (\z. c % lift(ns_qq h z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_CMUL; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_P55_CHI_SMOOTH; NS_QSCALE_OPEN_TIME] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
  ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; NS_QQ_SMOOTH]);;

let NS_P55_CUT_TERM_SMOOTH = prove
 (`!h c (Z:real^(3,1)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Z
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                       (\z. ns_p55_chi(c * ns_qq h z) % Z z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                 `\z:real^(3,1)finite_sum. lift(ns_p55_chi(c * ns_qq h z))`;
                 `Z:real^(3,1)finite_sum->real^N`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; NS_P55_CHIQ_SMOOTH; LIFT_DROP]);;

let NS_P55_CUTSUM_ZERO = prove
 (`!h (a:num->real) (Z:num->real^(3,1)finite_sum->real^N) z.
     (!j. 1 <= j ==> Z j z = vec 0) ==> ns_p55_cutsum h a Z z = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_cutsum] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VECTOR_MUL_RZERO]);;

(* The cut sum agrees with a finite sum of smooth cut terms near each point. *)
let NS_P55_CUTSUM_NEAR = prove
 (`!h (a:num->real) (Z:num->real^(3,1)finite_sum->real^N) z0.
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     drop(sndcart z0) < &1
     ==> ?n O. inv(a n) < ns_qq h z0 /\
               open O /\ z0 IN O /\ O SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1} /\
               !z. z IN O ==> ns_p55_cutsum h a Z z =
                              vsum(1..n) (\j. ns_p55_chi(a j * ns_qq h z) % Z j z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq h z0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_SIM_QQ_POS]; ALL_TAC] THEN
  MP_TAC(ISPEC `a:num->real` NS_P55_SCALE_EXCEEDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `&2 / ns_qq h z0`) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `inv((a:num->real) n) < ns_qq h z0 / &2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2 / ns_qq h z0`; `(a:num->real) n`] REAL_LT_INV2) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &2`; REAL_INV_DIV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z0 / &2 < ns_qq h z}`] THEN
  ASM_SIMP_TAC[NS_P55_OPEN_QQ_GT; IN_ELIM_THM; SUBSET] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55_CUTSUM_FINITE THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* The curl of a realized potential: the base term plus the cut terms.      *)
let NS_P55_CURL_REALIZED = prove
 (`!h (a:num->real) (A:num->real^(3,1)finite_sum->real^3) z0.
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     drop(sndcart z0) < &1 /\
     (!j. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (A j))
     ==> ?n. inv(a n) < ns_qq h z0 /\
             ns_curl (\z. A 0 z + ns_p55_cutsum h a A z) z0 =
             ns_curl (A 0) z0 +
             vsum(1..n) (\j. ns_p55_chi(a j * ns_qq h z0) % ns_curl (A j) z0 +
                             ns_grad (\z. lift(ns_p55_chi(a j * ns_qq h z))) z0 cross A j z0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `a:num->real`; `A:num->real^(3,1)finite_sum->real^3`;
                `z0:real^(3,1)finite_sum`] NS_P55_CUTSUM_NEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `O:real^(3,1)finite_sum->bool`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_curl (\z. (A:num->real^(3,1)finite_sum->real^3) 0 z + ns_p55_cutsum h a A z) z0 =
    ns_curl (\z. A 0 z + vsum(1..n) (\j. (\j z. ns_p55_chi(a j * ns_qq h z) % A j z) j z)) z0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_CURL_LOCAL THEN EXISTS_TAC `O:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                      (\z. ns_p55_chi((a:num->real) j * ns_qq h z) %
                           (A:num->real^(3,1)finite_sum->real^3) j z)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_P55_CUT_TERM_SMOOTH THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `z0 IN {z:real^(3,1)finite_sum | drop(sndcart z) < &1}` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NS_P55_CURL_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_REWRITE_TAC[NS_QSCALE_OPEN_TIME; ETA_AX];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_REWRITE_TAC[NS_QSCALE_OPEN_TIME; ETA_AX] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
      ASM_REWRITE_TAC[NS_QSCALE_OPEN_TIME; FINITE_NUMSEG; ETA_AX]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NS_P55_CURL_VSUM o lhand o snd) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[NS_QSCALE_OPEN_TIME; ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                 `\z:real^(3,1)finite_sum. lift(ns_p55_chi((a:num->real) j * ns_qq h z))`;
                 `(A:num->real^(3,1)finite_sum->real^3) j`; `z0:real^(3,1)finite_sum`]
         NS_CURL_MUL) THEN
  ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; NS_P55_CHIQ_SMOOTH; LIFT_DROP; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The axis velocity (an addition to the printed statement of Prop 5.5):     *)
(* positive orders vanish on the axis, so                                    *)
(* u_B(0, t) = (1 - t)^(-A) U(0, 0) e_z.                                     *)
(* ------------------------------------------------------------------------- *)

let NS_P55_AXIS_POINT = prove
 (`!h t. &0 < h /\ h < &1 / &2 /\ t < &1
         ==> drop(sndcart(pastecart (vec 0:real^3) (lift t))) < &1 /\
             fstcart(pastecart (vec 0:real^3) (lift t)) = vec 0 /\
             ns_qq h (pastecart (vec 0:real^3) (lift t)) = &1 - t /\
             ns_XX h (pastecart (vec 0:real^3) (lift t)) = &0 /\
             ns_eta h (pastecart (vec 0:real^3) (lift t)) = &0 /\
             ns_sim_map h (pastecart (vec 0:real^3) (lift t)) = vector[&0; &0]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SNDCART_PASTECART; FSTCART_PASTECART; LIFT_DROP] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_qq h (pastecart (vec 0:real^3) (lift t)) = &1 - t` ASSUME_TAC THENL
   [REWRITE_TAC[ns_qq; FSTCART_PASTECART; SNDCART_PASTECART; VEC_COMPONENT; LIFT_DROP] THEN
    MATCH_MP_TAC NS_Q_ZERO THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_sim_map; ns_XX; ns_eta; ns_rr2; FSTCART_PASTECART; VEC_COMPONENT] THEN
  REWRITE_TAC[REAL_POW_2; REAL_MUL_LZERO; REAL_ADD_LID; real_div; REAL_MUL_LZERO]);;

let NS_P55_AXIS_VELOCITY = prove
 (`!h (a:num->real) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (U:real^2->real^1) t.
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     t < &1 /\ Us 0 = U /\
     (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n)) /\
     (!n (z:real^(3,1)finite_sum).
         drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z) /\
     (!n eta. 1 <= n /\ abs eta < &1 ==> ns_pv (Us n) (&0) eta = &0)
     ==> ns_curl (ns_p55_AB h a Us) (pastecart (vec 0) (lift t)) +
         ns_p55_BB h a Fs (pastecart (vec 0) (lift t)) =
         ((&1 - t) rpow (--(&1 / &2 + h)) * ns_pv U (&0) (&0)) % basis 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `t:real`] NS_P55_AXIS_POINT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!n. ns_p55_B h Fs n (pastecart (vec 0:real^3) (lift t)) = vec 0 /\
                    ns_p55_A h Us n (pastecart (vec 0:real^3) (lift t)) = vec 0`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_p55_B; ns_p55_A; VEC_COMPONENT; REAL_NEG_0; NS_P55_VEC3_ZERO;
                    VECTOR_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55_BB h a Fs (pastecart (vec 0:real^3) (lift t)) = vec 0` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_p55_BB; VECTOR_ADD_LID] THEN MATCH_MP_TAC NS_P55_CUTSUM_ZERO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_ADD_RID] THEN
  SUBGOAL_THEN `ns_p55_AB h a Us = (\z. ns_p55_A h Us 0 z + ns_p55_cutsum h a (ns_p55_A h Us) z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55_AB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `a:num->real`; `ns_p55_A h Us`;
                 `pastecart (vec 0:real^3) (lift t)`] NS_P55_CURL_REALIZED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` (SUBST1_TAC o CONJUNCT2)) THEN
  ASM_SIMP_TAC[CROSS_RZERO; VECTOR_ADD_RID] THEN
  SUBGOAL_THEN
   `vsum(1..n) (\j. ns_p55_chi(a j * (&1 - t)) %
                    ns_p55_umer h Us j (pastecart (vec 0:real^3) (lift t))) = vec 0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[ns_p55_umer; VEC_COMPONENT; REAL_MUL_LZERO] THEN
    REWRITE_TAC[GSYM ns_pv] THEN
    SUBGOAL_THEN `ns_pv (Us (x:num)) (&0) (&0) = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_RZERO; NS_P55_VEC3_ZERO; VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VECTOR_ADD_RID; ns_p55_umer; VEC_COMPONENT; REAL_MUL_LZERO;
                  NS_P55_LAM_0; REAL_ADD_RID] THEN
  REWRITE_TAC[GSYM ns_pv] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Exterior agreement (X > Xp) and the mean patch (X > p2).                  *)
(* ------------------------------------------------------------------------- *)

let NS_P55_EXTERIOR = prove
 (`!h (a:num->real) (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
    p2 Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1)
    (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\
     Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
     (!n (z:real^(3,1)finite_sum).
         drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z) /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n) /\
     drop(sndcart z) < &1 /\ Xp < ns_XX h z
     ==> ns_curl (ns_p55_AB h a Us) z + ns_p55_BB h a Fs z = ns_lead_velocity h Fp U z /\
         ns_p55_pB h a Ps z = ns_lead_pressure h Pi z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `O = {y:real^(3,1)finite_sum | drop(sndcart y) < &1 /\ Xp < ns_XX h y}` THEN
  SUBGOAL_THEN `open (O:real^(3,1)finite_sum->bool) /\ (z:real^(3,1)finite_sum) IN O`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN ASM_SIMP_TAC[NS_P55_OPEN_XX_GT; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN O ==> ns_p55_AB h a Us y = ns_p55_A h Us 0 y /\
                   ns_p55_BB h a Fs y = ns_p55_B h Fs 0 y /\
                   ns_p55_pB h a Ps y = ns_p55_p h Ps 0 y`
  ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ns_p55_AB; ns_p55_BB; ns_p55_pB] THEN
    REWRITE_TAC[VECTOR_ARITH `a + b:real^N = a <=> b = vec 0`] THEN
    MATCH_MP_TAC NS_P55_CUTSUM_ZERO THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `p2:real`; `Xm:real`; `Xp:real`; `Fi:num->real^2->real^1`;
                  `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                  `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                  `Ps:num->real^2->real^1`; `j:num`; `y:real^(3,1)finite_sum`]
           NS_P55_FINAL_XP) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `ns_curl (ns_p55_AB h a Us) z = ns_curl (ns_p55_A h Us 0) z` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_CURL_LOCAL THEN EXISTS_TAC `O:real^(3,1)finite_sum->bool` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_P55_LEAD_VELOCITY THEN
    ASM_SIMP_TAC[NS_SIM_QQ_POS];
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_P55_LEAD_PRESSURE THEN ASM_REWRITE_TAC[]]);;

let NS_P55_MEAN_PATCH = prove
 (`!h (a:num->real) (Fp:real^2->real^1) (U:real^2->real^1)
    p2 Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1)
    (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ Fs 0 = Fp /\ Us 0 = U /\
     (!n (z:real^(3,1)finite_sum).
         drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z) /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n) /\
     drop(sndcart z) < &1 /\ p2 < ns_XX h z
     ==> ns_curl (ns_p55_AB h a Us) z + ns_p55_BB h a Fs z = ns_lead_velocity h Fp U z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `O = {y:real^(3,1)finite_sum | drop(sndcart y) < &1 /\ p2 < ns_XX h y}` THEN
  SUBGOAL_THEN `open (O:real^(3,1)finite_sum->bool) /\ (z:real^(3,1)finite_sum) IN O`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN ASM_SIMP_TAC[NS_P55_OPEN_XX_GT; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN O ==> ns_p55_AB h a Us y = ns_p55_A h Us 0 y /\
                   ns_p55_BB h a Fs y = ns_p55_B h Fs 0 y`
  ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ns_p55_AB; ns_p55_BB] THEN
    REWRITE_TAC[VECTOR_ARITH `a + b:real^N = a <=> b = vec 0`] THEN
    MATCH_MP_TAC NS_P55_CUTSUM_ZERO THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `p2:real`; `Xm:real`; `Xp:real`; `Fi:num->real^2->real^1`;
                  `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                  `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                  `Ps:num->real^2->real^1`; `j:num`; `y:real^(3,1)finite_sum`]
           NS_P55_FINAL_P2) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_curl (ns_p55_AB h a Us) z = ns_curl (ns_p55_A h Us 0) z` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_CURL_LOCAL THEN EXISTS_TAC `O:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_P55_LEAD_VELOCITY THEN
  ASM_SIMP_TAC[NS_SIM_QQ_POS]);;

(* ========================================================================= *)
(* Fragment f5 (assembly): smoothness of the slow residual of smooth fields *)
(* whose stresses vanish near the axis, its locality, and the exact         *)
(* exterior E_B = 0 for X >= Xb.                                             *)
(* ========================================================================= *)

let NS_P55_SMOOTH_UNION = prove
 (`!s1 s2 (f:real^M->real^N).
     open s1 /\ open s2 /\ smooth_map_on s1 f /\ smooth_map_on s2 f
     ==> smooth_map_on (s1 UNION s2) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN; OPEN_UNION] THEN
  X_GEN_TAC `x:real^M` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
   [EXISTS_TAC `s1:real^M->bool`; EXISTS_TAC `s2:real^M->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_UNION] THEN ASM_MESON_TAC[smooth_map_on]);;

(* SMOOTH_MAP_ON_NS_RESIDUAL of ns_localize.ml (not loaded here), restated. *)
let NS_P55_RESIDUAL_SMOOTH = prove
 (`!nu s (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1).
     open s /\ smooth_map_on s u /\ smooth_map_on s p
     ==> smooth_map_on s (ns_residual nu u p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_residual nu u p = (\z. ns_residual nu u p z)` SUBST1_TAC THENL
   [REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[ns_residual] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `ns_grad p = (\z. (lambda k. drop(partial_derivative k p z)):real^3)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_grad]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LAMBDA THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX]] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                   `\j z. (u:real^(3,1)finite_sum->real^3) z$j % partial_derivative j u z`;
                   `1..3`] SMOOTH_MAP_ON_VSUM_OPEN) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                   `\z. lift((u:real^(3,1)finite_sum->real^3) z$j)`;
                   `partial_derivative j (u:real^(3,1)finite_sum->real^3)`]
           SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
    ASM_SIMP_TAC[LIFT_DROP; SMOOTH_MAP_ON_LIFT_COMPONENT; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE;
                 ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN `ns_laplacian (u:real^(3,1)finite_sum->real^3) =
                (\z. vsum(1..3) (\j. partial_derivative j (partial_derivative j u) z))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_laplacian]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                 `\j. partial_derivative j (partial_derivative j (u:real^(3,1)finite_sum->real^3))`;
                 `1..3`] SMOOTH_MAP_ON_VSUM_OPEN) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

let NS_P55_SMOOTH_SQRT = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`]
         SMOOTH_MAP_ON_LIFT_SQRT) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

(* A tactic for smoothness of lifted real expressions in space coordinates,  *)
(* values and partials of real^1 fields, with + - * / (nonzero) and sqrt.    *)
let NS_P55_SMOOTH_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC SMOOTH_MAP_ON_CONST;
    MATCH_MP_TAC NS_SIM_SPACE_COORD_SMOOTH THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_PD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_DROP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_ADD THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_SUB THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_DIV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_P55_SMOOTH_SQRT THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_POW THEN ASM_REWRITE_TAC[]]);;

let NS_P55_STRESS_DIV_SMOOTH = prove
 (`!s (Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1).
     open s /\ (!z. z IN s ==> &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2) /\
     smooth_map_on s Tt /\ smooth_map_on s Tw
     ==> smooth_map_on s (ns_stress_div Tt Tw)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z:real^(3,1)finite_sum.
                  z IN s ==> &0 < sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:real^(3,1)finite_sum.
                  z IN s ==> ~(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) = &0)`
  ASSUME_TAC THENL [ASM_MESON_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_stress_div Tt Tw =
     (\z. drop((\z. lift(--((ns_radial_d Tt z + &2 / sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) *
                             drop(Tt z)) / sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)))) z) %
          (\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3) z -
          drop((\z. lift(ns_radial_d Tw z + &1 / sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) *
                          drop(Tw z))) z) %
          (\z:real^(3,1)finite_sum. vector[&0; &0; &1]:real^3) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_stress_div; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  TRY(CONJ_TAC THENL
       [ALL_TAC;
        ASM_SIMP_TAC[smooth_map_on; CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN;
                     NS_P55_AZI_LINEAR]]) THEN
  REWRITE_TAC[ns_radial_d; REAL_ARITH `!x. --x = &0 - x`] THEN
  NS_P55_SMOOTH_TAC THEN ASM_SIMP_TAC[]);;

let NS_P55_STRESS_DIV_LOCAL_ZERO = prove
 (`!s (Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1) z.
     open s /\ z IN s /\ (!y. y IN s ==> Tt y = vec 0 /\ Tw y = vec 0)
     ==> ns_stress_div Tt Tw z = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (Tt:real^(3,1)finite_sum->real^1) z = vec 0 /\
                    partial_derivative i (Tw:real^(3,1)finite_sum->real^1) z = vec 0`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`[i:num]`; `s:real^(3,1)finite_sum->bool`;
                     `Tt:real^(3,1)finite_sum->real^1`; `z:real^(3,1)finite_sum`]
             TEXT_ITERATED_PARTIAL_ZERO_OPEN);
      MP_TAC(ISPECL [`[i:num]`; `s:real^(3,1)finite_sum->bool`;
                     `Tw:real^(3,1)finite_sum->real^1`; `z:real^(3,1)finite_sum`]
             TEXT_ITERATED_PARTIAL_ZERO_OPEN)] THEN
    ASM_SIMP_TAC[iterated_partial];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_stress_div; ns_radial_d; DROP_VEC; REAL_MUL_RZERO; REAL_ADD_LID;
               real_div; REAL_MUL_LZERO; REAL_NEG_0; VECTOR_MUL_LZERO; VECTOR_SUB_RZERO]);;

let NS_P55_STRESS_DIV_AXIS = prove
 (`!(Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1) z.
     fstcart z$1 pow 2 + fstcart z$2 pow 2 = &0 ==> ns_stress_div Tt Tw z = vec 0`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_stress_div; ns_radial_d; SQRT_0; real_div; REAL_INV_0;
                  REAL_MUL_RZERO; REAL_ADD_LID; REAL_MUL_LZERO; REAL_NEG_0;
                  VECTOR_MUL_LZERO; VECTOR_SUB_RZERO]);;

let NS_P55_OPEN_RR2_POS = prove
 (`open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                                  &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}`,
  MP_TAC(ISPECL [`\z:real^(3,1)finite_sum. lift(ns_rr2 z)`; `{y:real^1 | y$1 > &0}`]
         NS_P55_OPEN_PREIMAGE) THEN
  SIMP_TAC[NS_SIM_RR2_SMOOTH; NS_QSCALE_OPEN_TIME; OPEN_HALFSPACE_COMPONENT_GT] THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt; ns_rr2]);;

(* E_B = F_slow(realized fields) is smooth on T1 when the stresses vanish   *)
(* near the axis (X < X0): there F_slow is the residual; off the axis the   *)
(* stress divergence is smooth.                                              *)
let NS_P55_FSLOW_SMOOTH = prove
 (`!h X0 (AA:real^(3,1)finite_sum->real^3) (BB:real^(3,1)finite_sum->real^3)
    (pp:real^(3,1)finite_sum->real^1) (Tt:real^(3,1)finite_sum->real^1)
    (Tw:real^(3,1)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < X0 /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} AA /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} BB /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} pp /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tt /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tw /\
     (!z. drop(sndcart z) < &1 /\ ns_XX h z < X0 ==> Tt z = vec 0 /\ Tw z = vec 0)
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                       (ns_p55_Fslow AA BB pp Tt Tw)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_XX h z < X0} /\
    open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                                   &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2} /\
    {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_XX h z < X0} SUBSET
    {z:real^(3,1)finite_sum | drop(sndcart z) < &1} /\
    {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                              &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2} SUBSET
    {z:real^(3,1)finite_sum | drop(sndcart z) < &1} /\
    {z:real^(3,1)finite_sum | drop(sndcart z) < &1} =
    {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_XX h z < X0} UNION
    {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                              &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_P55_OPEN_XX_LT; NS_P55_OPEN_RR2_POS] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN
    ASM_CASES_TAC `drop(sndcart(z:real^(3,1)finite_sum)) < &1` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `&0 < fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_XX h z = &0` (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[ns_XX; ns_rr2] THEN
    SUBGOAL_THEN `fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2 = &0`
      SUBST1_TAC THENL
     [MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$1` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$2` REAL_LE_POW_2) THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_div; REAL_MUL_LZERO]];
    ALL_TAC] THEN
  ABBREV_TAC `T1 = {z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ABBREV_TAC `s1 = {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_XX h z < X0}` THEN
  ABBREV_TAC `s2 = {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                                             &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}` THEN
  SUBGOAL_THEN `open (T1:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "T1" THEN REWRITE_TAC[NS_QSCALE_OPEN_TIME]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "UNION")) (concl th))) THEN
  SUBGOAL_THEN `smooth_map_on T1 (\z:real^(3,1)finite_sum. ns_curl AA z + BB z)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on T1 (ns_residual (&1) (\z:real^(3,1)finite_sum. ns_curl AA z + BB z) pp)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55_RESIDUAL_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55_SMOOTH_UNION THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `ns_residual (&1) (\z:real^(3,1)finite_sum. ns_curl AA z + BB z) pp` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      REWRITE_TAC[ns_p55_Fslow; VECTOR_ARITH `a:real^N = a - b <=> b = vec 0`] THEN
      MATCH_MP_TAC NS_P55_STRESS_DIV_LOCAL_ZERO THEN
      EXISTS_TAC `s1:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "s1" THEN REWRITE_TAC[IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `T1:real^(3,1)finite_sum->bool` THEN
      ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `ns_p55_Fslow AA BB pp Tt Tw =
                  (\z. ns_residual (&1) (\z:real^(3,1)finite_sum. ns_curl AA z + BB z) pp z -
                       ns_stress_div Tt Tw z)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_p55_Fslow]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `T1:real^(3,1)finite_sum->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_P55_STRESS_DIV_SMOOTH THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [EXPAND_TAC "s2" THEN SIMP_TAC[IN_ELIM_THM];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `T1:real^(3,1)finite_sum->bool` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `T1:real^(3,1)finite_sum->bool` THEN
        ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The residual identities of ns_base_field, and locality of F_slow.        *)
(* ------------------------------------------------------------------------- *)

let NS_P55_FSLOW_IDENTITY = prove
 (`!(AA:real^(3,1)finite_sum->real^3) (BB:real^(3,1)finite_sum->real^3)
    (pp:real^(3,1)finite_sum->real^1) (Tt:real^(3,1)finite_sum->real^1)
    (Tw:real^(3,1)finite_sum->real^1) z.
     ns_residual (&1) (\z. ns_curl AA z + BB z) pp z =
     ns_stress_div Tt Tw z + ns_p55_Fslow AA BB pp Tt Tw z /\
     (fstcart z$1 pow 2 + fstcart z$2 pow 2 = &0
      ==> ns_residual (&1) (\z. ns_curl AA z + BB z) pp z = ns_p55_Fslow AA BB pp Tt Tw z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55_Fslow] THEN
  CONJ_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[NS_P55_STRESS_DIV_AXIS; VECTOR_SUB_RZERO]);;

let NS_P55_FSLOW_LOCAL = prove
 (`!s (AA:real^(3,1)finite_sum->real^3) AA' (BB:real^(3,1)finite_sum->real^3) BB'
    (pp:real^(3,1)finite_sum->real^1) pp' (Tt:real^(3,1)finite_sum->real^1) Tt'
    (Tw:real^(3,1)finite_sum->real^1) Tw' z.
     open s /\ z IN s /\
     (!y. y IN s ==> AA y = AA' y /\ BB y = BB' y /\ pp y = pp' y /\
                     Tt y = Tt' y /\ Tw y = Tw' y)
     ==> ns_p55_Fslow AA BB pp Tt Tw z = ns_p55_Fslow AA' BB' pp' Tt' Tw' z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_Fslow] THEN BINOP_TAC THENL
   [MP_TAC(ISPECL [`&1`; `\z:real^(3,1)finite_sum. ns_curl AA z + BB z`; `pp:real^(3,1)finite_sum->real^1`;
                   `\z:real^(3,1)finite_sum. ns_curl AA' z + BB' z`; `pp':real^(3,1)finite_sum->real^1`;
                   `s:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`] NS_RESIDUAL_LOCAL) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_CURL_LOCAL THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN `!i. partial_derivative i (Tt:real^(3,1)finite_sum->real^1) z =
                      partial_derivative i Tt' z /\
                      partial_derivative i (Tw:real^(3,1)finite_sum->real^1) z =
                      partial_derivative i Tw' z`
    ASSUME_TAC THENL
     [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[ns_stress_div; ns_radial_d]]]);;

(* ------------------------------------------------------------------------- *)
(* Radial dilation of a space-time point (used for the boundary X = Xb).    *)
(* ------------------------------------------------------------------------- *)

let NS_P55_DILATE_FIXED = prove
 (`!t x. &0 < t /\ (&1 + t) * x = x ==> x = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t * x = &0` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC);;

let ns_p55_rscale = new_definition
 `ns_p55_rscale t0 (z:real^(3,1)finite_sum) =
    pastecart (vector[(&1 + t0) * fstcart z$1; (&1 + t0) * fstcart z$2; fstcart z$3]:real^3)
              (sndcart z)`;;

let NS_P55_RSCALE = prove
 (`!h t0 (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1 /\ &0 < t0
     ==> drop(sndcart(ns_p55_rscale t0 z)) < &1 /\
         ns_qq h (ns_p55_rscale t0 z) = ns_qq h z /\
         ns_XX h (ns_p55_rscale t0 z) = (&1 + t0) pow 2 * ns_XX h z /\
         dist(ns_p55_rscale t0 z, z) <= t0 * (abs(fstcart z$1) + abs(fstcart z$2)) /\
         (&0 < ns_XX h z ==> ~(ns_p55_rscale t0 z = z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_qq h (ns_p55_rscale t0 z) = ns_qq h z` ASSUME_TAC THENL
   [REWRITE_TAC[ns_qq; ns_p55_rscale; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_p55_rscale; SNDCART_PASTECART] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_XX; ns_rr2] THEN
    FIRST_ASSUM(SUBST1_TAC o REWRITE_RULE[ns_p55_rscale]) THEN
    REWRITE_TAC[FSTCART_PASTECART; VECTOR_3; real_div] THEN CONV_TAC REAL_RING;
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [GSYM PASTECART_FST_SND] THEN
    REWRITE_TAC[DIST_PASTECART_CANCEL; dist] THEN
    W(MP_TAC o PART_MATCH lhand NORM_LE_L1 o lhand o snd) THEN
    MATCH_MP_TAC(REAL_ARITH `y = z ==> x <= y ==> x <= z`) THEN
    REWRITE_TAC[DIMINDEX_3; SUM_3; VECTOR_SUB_COMPONENT; VECTOR_3] THEN
    REWRITE_TAC[REAL_ARITH `!t x. (&1 + t) * x - x = t * x`; REAL_SUB_REFL; REAL_ABS_0;
                REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> abs t = t`] THEN REAL_ARITH_TAC;
    DISCH_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM PASTECART_FST_SND] THEN
    REWRITE_TAC[PASTECART_INJ; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `&0 < ns_XX h z` THEN REWRITE_TAC[ns_XX; ns_rr2] THEN
    SUBGOAL_THEN `fstcart(z:real^(3,1)finite_sum)$1 = &0 /\ fstcart z$2 = &0`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_P55_DILATE_FIXED THEN
      EXISTS_TAC `t0:real` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A continuous field vanishing on {X > Xb} vanishes on {X >= Xb} (X > 0).  *)
(* ------------------------------------------------------------------------- *)

let NS_P55_ZERO_BOUNDARY = prove
 (`!h Xb (f:real^(3,1)finite_sum->real^N) z.
     &0 < h /\ h < &1 / &2 /\ &0 < Xb /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} f /\
     (!y. drop(sndcart y) < &1 /\ Xb < ns_XX h y ==> f y = vec 0) /\
     drop(sndcart z) < &1 /\ Xb <= ns_XX h z
     ==> f z = vec 0`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `Xb < ns_XX h z` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_XX h z = Xb` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^(3,1)finite_sum->real^N) continuous at z` MP_TAC THENL
   [MP_TAC(ISPECL [`f:real^(3,1)finite_sum->real^N`;
                   `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`]
           CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
    REWRITE_TAC[NS_QSCALE_OPEN_TIME] THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[CONTINUOUS_AT; LIM_AT] THEN
  DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `norm((f:real^(3,1)finite_sum->real^N) z)`) THEN
  ASM_REWRITE_TAC[NORM_POS_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `M = &1 + abs(fstcart(z:real^(3,1)finite_sum)$1) + abs(fstcart z$2)` THEN
  SUBGOAL_THEN `&0 < M` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `d / (&2 * M)`; `z:real^(3,1)finite_sum`] NS_P55_RSCALE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
  STRIP_TAC THEN
  ABBREV_TAC `y = ns_p55_rscale (d / (&2 * M)) (z:real^(3,1)finite_sum)` THEN
  SUBGOAL_THEN `&0 < d / (&2 * M)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^(3,1)finite_sum->real^N) y = vec 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&1 < (&1 + d / (&2 * M)) pow 2` MP_TAC THENL
     [REWRITE_TAC[REAL_ARITH `(&1 + t) pow 2 = &1 + t * (&2 + t)`] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> &1 < &1 + x`) THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `&0 < Xb` THEN SPEC_TAC(`(&1 + d / (&2 * M)) pow 2`,`a:real`) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&1 * Xb < a * Xb` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < dist(y:real^(3,1)finite_sum,z) /\ dist(y,z) < d` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIST_POS_LT THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LET_TRANS
        `d / (&2 * M) * (abs(fstcart(z:real^(3,1)finite_sum)$1) + abs(fstcart z$2))` THEN
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LET_TRANS `d / (&2 * M) * M` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        EXPAND_TAC "M" THEN REAL_ARITH_TAC;
        SUBGOAL_THEN `d / (&2 * M) * M = d / &2` SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < M` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC]]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  ASM_REWRITE_TAC[DIST_0; REAL_LT_REFL]);;

(* E_B = 0 for X >= Xb: beyond Xb the realized fields are the leading ones *)
(* (all increments vanish there) and the leading slow residual is zero.     *)
let NS_P55_EB_ZERO_BEYOND = prove
 (`!h (a:num->real) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1) Xb (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ &0 < Xb /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_EB h a Fs Us Ps) /\
     (!j y. 1 <= j /\ drop(sndcart y) < &1 /\ Xb <= ns_XX h y
            ==> ns_p55_A h Us j y = vec 0 /\ ns_p55_B h Fs j y = vec 0 /\
                ns_p55_p h Ps j y = vec 0 /\ ns_p55_Sth h Fs Us j y = vec 0 /\
                ns_p55_Sz h Us Ps j y = vec 0) /\
     (!y. drop(sndcart y) < &1 /\ Xb <= ns_XX h y
          ==> ns_p55_Fslow (ns_p55_A h Us 0) (ns_p55_B h Fs 0) (ns_p55_p h Ps 0)
                           (ns_p55_Sth h Fs Us 0) (ns_p55_Sz h Us Ps 0) y = vec 0) /\
     drop(sndcart z) < &1 /\ Xb <= ns_XX h z
     ==> ns_p55_EB h a Fs Us Ps z = vec 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55_ZERO_BOUNDARY THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `Xb:real`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  ABBREV_TAC `O = {y:real^(3,1)finite_sum | drop(sndcart y) < &1 /\ Xb < ns_XX h y}` THEN
  SUBGOAL_THEN `open (O:real^(3,1)finite_sum->bool) /\ (y:real^(3,1)finite_sum) IN O`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN ASM_SIMP_TAC[NS_P55_OPEN_XX_GT; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[ns_p55_EB] THEN
  TRANS_TAC EQ_TRANS
   `ns_p55_Fslow (ns_p55_A h Us 0) (ns_p55_B h Fs 0) (ns_p55_p h Ps 0)
                 (ns_p55_Sth h Fs Us 0) (ns_p55_Sz h Us Ps 0) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55_FSLOW_LOCAL THEN EXISTS_TAC `O:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `w:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    REWRITE_TAC[ns_p55_AB; ns_p55_BB; ns_p55_pB; ns_p55_ThB; ns_p55_TzB] THEN
    REWRITE_TAC[VECTOR_ARITH `a + b:real^N = a <=> b = vec 0`] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_P55_CUTSUM_ZERO THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `w:real^(3,1)finite_sum`]) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* ========================================================================= *)
(* Fragment f6 (assembly): rotations about the z-axis commute with the      *)
(* residual, the curl and the stress divergence, for equivariant velocity   *)
(* and potential fields and invariant scalar fields.                        *)
(* ========================================================================= *)

let NS_P55_ROT_LINEAR = prove
 (`!c s. linear(ns_rot c s)`,
  REWRITE_TAC[linear; ns_rot] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL] THEN
  REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_P55_ROT_T1 = prove
 (`!c s (z:real^(3,1)finite_sum).
     drop(sndcart(ns_rot c s z)) = drop(sndcart z)`,
  REWRITE_TAC[NS_P55_ROT_COORDS]);;

let NS_P55_BASIS_SPLIT = prove
 (`!i. 1 <= i /\ i <= 3
       ==> fstcart(basis i:real^(3,1)finite_sum) = basis i:real^3 /\
           sndcart(basis i:real^(3,1)finite_sum) = vec 0:real^1`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `i:num` (INST_TYPE [`:3`,`:M`; `:1`,`:N`] TEXT_BASIS_LOW)) THEN
  ASM_REWRITE_TAC[DIMINDEX_3]);;

let NS_P55_BASIS4_SPLIT = prove
 (`fstcart(basis 4:real^(3,1)finite_sum) = vec 0:real^3 /\
   sndcart(basis 4:real^(3,1)finite_sum) = basis 1:real^1`,
  MP_TAC(ISPEC `1` (INST_TYPE [`:3`,`:M`; `:1`,`:N`] TEXT_BASIS_HIGH)) THEN
  REWRITE_TAC[DIMINDEX_3; DIMINDEX_1; ARITH]);;

let NS_P55_ROT_BASIS = prove
 (`!c s. ns_rot c s (basis 1) = c % basis 1 + s % basis 2 /\
         ns_rot c s (basis 2) = --s % basis 1 + c % basis 2 /\
         ns_rot c s (basis 3) = basis 3:real^(3,1)finite_sum /\
         ns_rot c s (basis 4) = basis 4:real^(3,1)finite_sum`,
  REPEAT GEN_TAC THEN
  REPEAT CONJ_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
  REWRITE_TAC[ns_rot; PASTECART_INJ; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL] THEN
  SIMP_TAC[NS_P55_BASIS_SPLIT; NS_P55_BASIS4_SPLIT; ARITH] THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID; VEC_COMPONENT] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; VEC_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

(* The chain rule through a rotation of the argument. *)
let NS_P55_ROT_PD = prove
 (`!c s (Fd:real^(3,1)finite_sum->real^N) z.
     Fd differentiable at (ns_rot c s z)
     ==> partial_derivative 1 (\y. Fd(ns_rot c s y)) z =
         c % partial_derivative 1 Fd (ns_rot c s z) + s % partial_derivative 2 Fd (ns_rot c s z) /\
         partial_derivative 2 (\y. Fd(ns_rot c s y)) z =
         --s % partial_derivative 1 Fd (ns_rot c s z) + c % partial_derivative 2 Fd (ns_rot c s z) /\
         partial_derivative 3 (\y. Fd(ns_rot c s y)) z = partial_derivative 3 Fd (ns_rot c s z) /\
         partial_derivative 4 (\y. Fd(ns_rot c s y)) z = partial_derivative 4 Fd (ns_rot c s z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\y. (Fd:real^(3,1)finite_sum->real^N)(ns_rot c s y)) = Fd o ns_rot c s`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. partial_derivative i ((Fd:real^(3,1)finite_sum->real^N) o ns_rot c s) z =
                    frechet_derivative Fd (at (ns_rot c s z)) (ns_rot c s (basis i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; NS_P55_ROT_LINEAR; PARTIAL_DERIVATIVE_LINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `linear(frechet_derivative (Fd:real^(3,1)finite_sum->real^N) (at (ns_rot c s z)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[NS_P55_ROT_BASIS; partial_derivative] THEN
  ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL]);;

let NS_P55_PD_LINEAR_COMPOSE = prove
 (`!i (L:real^N->real^P) (G:real^M->real^N) z.
     linear L /\ G differentiable at z
     ==> partial_derivative i (\y. L(G y)) z = L(partial_derivative i G z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. (L:real^N->real^P)((G:real^M->real^N) y)) = L o G` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `frechet_derivative (L:real^N->real^P) (at ((G:real^M->real^N) z)) = L`
    (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
  ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR]);;

let NS_P55_PD_LCOMB = prove
 (`!i a b (L:real^N->real^N) (G:real^M->real^N) K z.
     linear L /\ G differentiable at z /\ K differentiable at z
     ==> partial_derivative i (\y. a % L(G y) + b % L(K y)) z =
         a % L(partial_derivative i G z) + b % L(partial_derivative i K z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. (L:real^N->real^N)((G:real^M->real^N) y)) differentiable at z /\
                (\y. (L:real^N->real^N)((K:real^M->real^N) y)) differentiable at z`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM o_DEF] THEN CONJ_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `a:real`; `\y. (L:real^N->real^N)((G:real^M->real^N) y)`;
                 `z:real^M`] PARTIAL_DERIVATIVE_CMUL) THEN
  MP_TAC(ISPECL [`i:num`; `b:real`; `\y. (L:real^N->real^N)((K:real^M->real^N) y)`;
                 `z:real^M`] PARTIAL_DERIVATIVE_CMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[NS_P55_PD_LINEAR_COMPOSE]);;

let NS_P55_SOLVE2 = prove
 (`!c s (a1:real^N) a2 b1 b2.
     c pow 2 + s pow 2 = &1 /\ c % a1 + s % a2 = b1 /\ --s % a1 + c % a2 = b2
     ==> a1 = c % b1 - s % b2 /\ a2 = s % b1 + c % b2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_SUB_COMPONENT] THEN
  CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\v:real^N. v$i`) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\v:real^N. v$i`) THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  UNDISCH_TAC `c pow 2 + s pow 2 = &1` THEN CONV_TAC REAL_RING);;

(* First partials of an equivariant field F(R y) = L(F y) on T1.            *)
let NS_P55_ROT_EQUIV_PD1 = prove
 (`!c s (L:real^N->real^N) (Fd:real^(3,1)finite_sum->real^N) z.
     c pow 2 + s pow 2 = &1 /\ linear L /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Fd /\
     (!y. drop(sndcart y) < &1 ==> Fd(ns_rot c s y) = L(Fd y)) /\ drop(sndcart z) < &1
     ==> partial_derivative 1 Fd (ns_rot c s z) =
         c % L(partial_derivative 1 Fd z) - s % L(partial_derivative 2 Fd z) /\
         partial_derivative 2 Fd (ns_rot c s z) =
         s % L(partial_derivative 1 Fd z) + c % L(partial_derivative 2 Fd z) /\
         partial_derivative 3 Fd (ns_rot c s z) = L(partial_derivative 3 Fd z) /\
         partial_derivative 4 Fd (ns_rot c s z) = L(partial_derivative 4 Fd z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. drop(sndcart y) < &1 ==> (Fd:real^(3,1)finite_sum->real^N) differentiable at y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[NS_QSCALE_OPEN_TIME; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. partial_derivative i (\y. (Fd:real^(3,1)finite_sum->real^N)(ns_rot c s y)) z =
                    (L:real^N->real^N)(partial_derivative i Fd z)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS `partial_derivative i (\y. (L:real^N->real^N)((Fd:real^(3,1)finite_sum->real^N) y)) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; IN_ELIM_THM];
      MATCH_MP_TAC NS_P55_PD_LINEAR_COMPOSE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `Fd:real^(3,1)finite_sum->real^N`; `z:real^(3,1)finite_sum`]
         NS_P55_ROT_PD) THEN
  ANTS_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[NS_P55_ROT_T1]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_P55_SOLVE2 THEN ASM_REWRITE_TAC[]);;

let NS_P55_VEC_IDENT_ROT2 = prove
 (`!c s (P11:real^N) P12 P21 P22.
     c pow 2 + s pow 2 = &1
     ==> (c % (c % P11 + --s % P12) - s % (c % P21 + --s % P22)) +
         (s % (s % P11 + c % P12) + c % (s % P21 + c % P22)) = P11 + P22`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_SUB_COMPONENT] THEN
  REPEAT STRIP_TAC THEN UNDISCH_TAC `c pow 2 + s pow 2 = &1` THEN CONV_TAC REAL_RING);;

(* Second partials: the transverse Laplacian and d_3^2 commute with R.      *)
let NS_P55_ROT_EQUIV_PD2 = prove
 (`!c s (L:real^N->real^N) (Fd:real^(3,1)finite_sum->real^N) z.
     c pow 2 + s pow 2 = &1 /\ linear L /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Fd /\
     (!y. drop(sndcart y) < &1 ==> Fd(ns_rot c s y) = L(Fd y)) /\ drop(sndcart z) < &1
     ==> partial_derivative 1 (partial_derivative 1 Fd) (ns_rot c s z) +
         partial_derivative 2 (partial_derivative 2 Fd) (ns_rot c s z) =
         L(partial_derivative 1 (partial_derivative 1 Fd) z +
           partial_derivative 2 (partial_derivative 2 Fd) z) /\
         partial_derivative 3 (partial_derivative 3 Fd) (ns_rot c s z) =
         L(partial_derivative 3 (partial_derivative 3 Fd) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `T1 = {z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  SUBGOAL_THEN `open (T1:real^(3,1)finite_sum->bool) /\ (z:real^(3,1)finite_sum) IN T1 /\
                ns_rot c s z IN T1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "T1" THEN ASM_REWRITE_TAC[NS_QSCALE_OPEN_TIME; IN_ELIM_THM; NS_P55_ROT_T1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. smooth_map_on T1 (partial_derivative i (Fd:real^(3,1)finite_sum->real^N))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN `!i y. y IN T1 ==> partial_derivative i (Fd:real^(3,1)finite_sum->real^N) differentiable at y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `T1:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN T1
        ==> partial_derivative 1 (Fd:real^(3,1)finite_sum->real^N) (ns_rot c s y) =
            c % (L:real^N->real^N)(partial_derivative 1 Fd y) + --s % L(partial_derivative 2 Fd y) /\
            partial_derivative 2 Fd (ns_rot c s y) =
            s % L(partial_derivative 1 Fd y) + c % L(partial_derivative 2 Fd y) /\
            partial_derivative 3 Fd (ns_rot c s y) = L(partial_derivative 3 Fd y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:real`; `s:real`; `L:real^N->real^N`; `Fd:real^(3,1)finite_sum->real^N`;
                   `y:real^(3,1)finite_sum`] NS_P55_ROT_EQUIV_PD1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(y:real^(3,1)finite_sum) IN T1` THEN
      EXPAND_TAC "T1" THEN SIMP_TAC[IN_ELIM_THM];
      SIMP_TAC[VECTOR_MUL_LNEG; VECTOR_SUB]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j a b K. (!y. y IN T1 ==> partial_derivative j (Fd:real^(3,1)finite_sum->real^N) (ns_rot c s y) =
                                a % (L:real^N->real^N)(partial_derivative 1 Fd y) +
                                b % L(partial_derivative K Fd y))
                ==> partial_derivative i (\y. partial_derivative j Fd (ns_rot c s y)) z =
                    a % L(partial_derivative i (partial_derivative 1 Fd) z) +
                    b % L(partial_derivative i (partial_derivative K Fd) z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `partial_derivative i (\y. a % (L:real^N->real^N)(partial_derivative 1 (Fd:real^(3,1)finite_sum->real^N) y) +
                                b % L(partial_derivative K Fd y)) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `T1:real^(3,1)finite_sum->bool` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_P55_PD_LCOMB THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `partial_derivative 1 (Fd:real^(3,1)finite_sum->real^N)`;
                 `z:real^(3,1)finite_sum`] NS_P55_ROT_PD) THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `partial_derivative 2 (Fd:real^(3,1)finite_sum->real^N)`;
                 `z:real^(3,1)finite_sum`] NS_P55_ROT_PD) THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `partial_derivative 3 (Fd:real^(3,1)finite_sum->real^N)`;
                 `z:real^(3,1)finite_sum`] NS_P55_ROT_PD) THEN
  ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `partial_derivative 1 (\y. partial_derivative 1 (Fd:real^(3,1)finite_sum->real^N) (ns_rot c s y)) z =
    c % (L:real^N->real^N)(partial_derivative 1 (partial_derivative 1 Fd) z) +
    --s % L(partial_derivative 1 (partial_derivative 2 Fd) z) /\
    partial_derivative 2 (\y. partial_derivative 1 Fd (ns_rot c s y)) z =
    c % L(partial_derivative 2 (partial_derivative 1 Fd) z) +
    --s % L(partial_derivative 2 (partial_derivative 2 Fd) z) /\
    partial_derivative 1 (\y. partial_derivative 2 Fd (ns_rot c s y)) z =
    s % L(partial_derivative 1 (partial_derivative 1 Fd) z) +
    c % L(partial_derivative 1 (partial_derivative 2 Fd) z) /\
    partial_derivative 2 (\y. partial_derivative 2 Fd (ns_rot c s y)) z =
    s % L(partial_derivative 2 (partial_derivative 1 Fd) z) +
    c % L(partial_derivative 2 (partial_derivative 2 Fd) z)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:real`; `s:real`;
                   `partial_derivative 1 (partial_derivative 1 (Fd:real^(3,1)finite_sum->real^N)) (ns_rot c s z)`;
                   `partial_derivative 2 (partial_derivative 1 (Fd:real^(3,1)finite_sum->real^N)) (ns_rot c s z)`;
                   `c % (L:real^N->real^N)(partial_derivative 1 (partial_derivative 1 (Fd:real^(3,1)finite_sum->real^N)) z) +
                    --s % L(partial_derivative 1 (partial_derivative 2 Fd) z)`;
                   `c % (L:real^N->real^N)(partial_derivative 2 (partial_derivative 1 (Fd:real^(3,1)finite_sum->real^N)) z) +
                    --s % L(partial_derivative 2 (partial_derivative 2 Fd) z)`] NS_P55_SOLVE2) THEN
    MP_TAC(ISPECL [`c:real`; `s:real`;
                   `partial_derivative 1 (partial_derivative 2 (Fd:real^(3,1)finite_sum->real^N)) (ns_rot c s z)`;
                   `partial_derivative 2 (partial_derivative 2 (Fd:real^(3,1)finite_sum->real^N)) (ns_rot c s z)`;
                   `s % (L:real^N->real^N)(partial_derivative 1 (partial_derivative 1 (Fd:real^(3,1)finite_sum->real^N)) z) +
                    c % L(partial_derivative 1 (partial_derivative 2 Fd) z)`;
                   `s % (L:real^N->real^N)(partial_derivative 2 (partial_derivative 1 (Fd:real^(3,1)finite_sum->real^N)) z) +
                    c % L(partial_derivative 2 (partial_derivative 2 Fd) z)`] NS_P55_SOLVE2) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LINEAR_ADD] THEN
    MATCH_MP_TAC NS_P55_VEC_IDENT_ROT2 THEN ASM_REWRITE_TAC[];
    TRANS_TAC EQ_TRANS
     `partial_derivative 3 (\y. partial_derivative 3 (Fd:real^(3,1)finite_sum->real^N) (ns_rot c s y)) z` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `partial_derivative 3 (\y. (L:real^N->real^N)(partial_derivative 3 (Fd:real^(3,1)finite_sum->real^N) y)) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `T1:real^(3,1)finite_sum->bool` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_P55_PD_LINEAR_COMPOSE THEN ASM_SIMP_TAC[]]]);;

let NS_P55_ROT3_COMPONENTS = prove
 (`!c s (v:real^3). ns_rot3 c s v$1 = c * v$1 - s * v$2 /\
                    ns_rot3 c s v$2 = s * v$1 + c * v$2 /\
                    ns_rot3 c s v$3 = v$3`,
  REWRITE_TAC[ns_rot3; VECTOR_3]);;

let NS_P55_ROT_CURL = prove
 (`!c s (a:real^(3,1)finite_sum->real^3) z.
     c pow 2 + s pow 2 = &1 /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} a /\
     (!y. drop(sndcart y) < &1 ==> a(ns_rot c s y) = ns_rot3 c s (a y)) /\
     drop(sndcart z) < &1
     ==> ns_curl a (ns_rot c s z) = ns_rot3 c s (ns_curl a z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `ns_rot3 c s`; `a:real^(3,1)finite_sum->real^3`;
                 `z:real^(3,1)finite_sum`] NS_P55_ROT_EQUIV_PD1) THEN
  ASM_REWRITE_TAC[NS_P55_ROT3_LINEAR] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_curl] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; NS_P55_ROT3_COMPONENTS;
              VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  UNDISCH_TAC `c pow 2 + s pow 2 = &1` THEN CONV_TAC REAL_RING);;

let NS_P55_ROT_LAPLACIAN = prove
 (`!c s (u:real^(3,1)finite_sum->real^3) z.
     c pow 2 + s pow 2 = &1 /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} u /\
     (!y. drop(sndcart y) < &1 ==> u(ns_rot c s y) = ns_rot3 c s (u y)) /\
     drop(sndcart z) < &1
     ==> ns_laplacian u (ns_rot c s z) = ns_rot3 c s (ns_laplacian u z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `ns_rot3 c s`; `u:real^(3,1)finite_sum->real^3`;
                 `z:real^(3,1)finite_sum`] NS_P55_ROT_EQUIV_PD2) THEN
  ASM_REWRITE_TAC[NS_P55_ROT3_LINEAR] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_laplacian; VSUM_3] THEN
  ASM_REWRITE_TAC[VECTOR_ADD_ASSOC] THEN
  SIMP_TAC[LINEAR_ADD; NS_P55_ROT3_LINEAR]);;

let NS_P55_ROT_ADVECTION = prove
 (`!c s (u:real^(3,1)finite_sum->real^3) z.
     c pow 2 + s pow 2 = &1 /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} u /\
     (!y. drop(sndcart y) < &1 ==> u(ns_rot c s y) = ns_rot3 c s (u y)) /\
     drop(sndcart z) < &1
     ==> vsum(1..3) (\j. u (ns_rot c s z)$j % partial_derivative j u (ns_rot c s z)) =
         ns_rot3 c s (vsum(1..3) (\j. u z$j % partial_derivative j u z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `ns_rot3 c s`; `u:real^(3,1)finite_sum->real^3`;
                 `z:real^(3,1)finite_sum`] NS_P55_ROT_EQUIV_PD1) THEN
  ASM_REWRITE_TAC[NS_P55_ROT3_LINEAR] THEN STRIP_TAC THEN
  REWRITE_TAC[VSUM_3] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; NS_P55_ROT3_COMPONENTS;
              VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  UNDISCH_TAC `c pow 2 + s pow 2 = &1` THEN CONV_TAC REAL_RING);;

let NS_P55_ROT_SCALAR_PD = prove
 (`!c s (p:real^(3,1)finite_sum->real^1) z.
     c pow 2 + s pow 2 = &1 /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} p /\
     (!y. drop(sndcart y) < &1 ==> p(ns_rot c s y) = p y) /\ drop(sndcart z) < &1
     ==> partial_derivative 1 p (ns_rot c s z) =
         c % partial_derivative 1 p z - s % partial_derivative 2 p z /\
         partial_derivative 2 p (ns_rot c s z) =
         s % partial_derivative 1 p z + c % partial_derivative 2 p z /\
         partial_derivative 3 p (ns_rot c s z) = partial_derivative 3 p z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `\x:real^1. x`; `p:real^(3,1)finite_sum->real^1`;
                 `z:real^(3,1)finite_sum`] NS_P55_ROT_EQUIV_PD1) THEN
  ASM_REWRITE_TAC[LINEAR_ID] THEN SIMP_TAC[]);;

let NS_P55_ROT_GRAD = prove
 (`!c s (p:real^(3,1)finite_sum->real^1) z.
     c pow 2 + s pow 2 = &1 /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} p /\
     (!y. drop(sndcart y) < &1 ==> p(ns_rot c s y) = p y) /\ drop(sndcart z) < &1
     ==> ns_grad p (ns_rot c s z) = ns_rot3 c s (ns_grad p z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `p:real^(3,1)finite_sum->real^1`;
                 `z:real^(3,1)finite_sum`] NS_P55_ROT_SCALAR_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_grad; CART_EQ; DIMINDEX_3; FORALL_3; NS_P55_ROT3_COMPONENTS] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH] THEN
  ASM_REWRITE_TAC[DROP_ADD; DROP_SUB; DROP_CMUL]);;

let NS_P55_ROT_RESIDUAL = prove
 (`!nu c s (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) z.
     c pow 2 + s pow 2 = &1 /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} u /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} p /\
     (!y. drop(sndcart y) < &1 ==> u(ns_rot c s y) = ns_rot3 c s (u y)) /\
     (!y. drop(sndcart y) < &1 ==> p(ns_rot c s y) = p y) /\ drop(sndcart z) < &1
     ==> ns_residual nu u p (ns_rot c s z) = ns_rot3 c s (ns_residual nu u p z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_residual] THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `ns_rot3 c s`; `u:real^(3,1)finite_sum->real^3`;
                 `z:real^(3,1)finite_sum`] NS_P55_ROT_EQUIV_PD1) THEN
  ASM_REWRITE_TAC[NS_P55_ROT3_LINEAR] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_P55_ROT_ADVECTION; NS_P55_ROT_LAPLACIAN; NS_P55_ROT_GRAD] THEN
  SIMP_TAC[LINEAR_ADD; LINEAR_SUB; LINEAR_CMUL; NS_P55_ROT3_LINEAR]);;

let NS_P55_ROT_RADIAL_D = prove
 (`!c s (Tt:real^(3,1)finite_sum->real^1) z.
     c pow 2 + s pow 2 = &1 /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tt /\
     (!y. drop(sndcart y) < &1 ==> Tt(ns_rot c s y) = Tt y) /\ drop(sndcart z) < &1
     ==> ns_radial_d Tt (ns_rot c s z) = ns_radial_d Tt z /\
         fstcart(ns_rot c s z)$1 pow 2 + fstcart(ns_rot c s z)$2 pow 2 =
         fstcart z$1 pow 2 + fstcart z$2 pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `fstcart(ns_rot c s z)$1 pow 2 + fstcart(ns_rot c s z)$2 pow 2 =
                fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55_ROT_COORDS] THEN UNDISCH_TAC `c pow 2 + s pow 2 = &1` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_radial_d] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `Tt:real^(3,1)finite_sum->real^1`;
                 `z:real^(3,1)finite_sum`] NS_P55_ROT_SCALAR_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[NS_P55_ROT_COORDS; DROP_ADD; DROP_SUB; DROP_CMUL] THEN
  UNDISCH_TAC `c pow 2 + s pow 2 = &1` THEN CONV_TAC REAL_RING);;

let NS_P55_ROT_STRESS_DIV = prove
 (`!c s (Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1) z.
     c pow 2 + s pow 2 = &1 /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tt /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tw /\
     (!y. drop(sndcart y) < &1 ==> Tt(ns_rot c s y) = Tt y) /\
     (!y. drop(sndcart y) < &1 ==> Tw(ns_rot c s y) = Tw y) /\ drop(sndcart z) < &1
     ==> ns_stress_div Tt Tw (ns_rot c s z) = ns_rot3 c s (ns_stress_div Tt Tw z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `Tt:real^(3,1)finite_sum->real^1`;
                 `z:real^(3,1)finite_sum`] NS_P55_ROT_RADIAL_D) THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `Tw:real^(3,1)finite_sum->real^1`;
                 `z:real^(3,1)finite_sum`] NS_P55_ROT_RADIAL_D) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(Tt:real^(3,1)finite_sum->real^1)(ns_rot c s z) = Tt z /\
                (Tw:real^(3,1)finite_sum->real^1)(ns_rot c s z) = Tw z`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_stress_div] THEN
  REWRITE_TAC[NS_P55_ROT_AZI] THEN
  SIMP_TAC[LINEAR_SUB; LINEAR_CMUL; NS_P55_ROT3_LINEAR] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_rot3; VECTOR_3; REAL_MUL_RZERO; REAL_SUB_REFL; REAL_ADD_LID]);;

let NS_P55_FSLOW_ROT = prove
 (`!c s (AA:real^(3,1)finite_sum->real^3) (BB:real^(3,1)finite_sum->real^3)
    (pp:real^(3,1)finite_sum->real^1) (Tt:real^(3,1)finite_sum->real^1)
    (Tw:real^(3,1)finite_sum->real^1) z.
     c pow 2 + s pow 2 = &1 /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} AA /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} BB /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} pp /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tt /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tw /\
     (!y. drop(sndcart y) < &1
          ==> AA(ns_rot c s y) = ns_rot3 c s (AA y) /\ BB(ns_rot c s y) = ns_rot3 c s (BB y) /\
              pp(ns_rot c s y) = pp y /\ Tt(ns_rot c s y) = Tt y /\ Tw(ns_rot c s y) = Tw y) /\
     drop(sndcart z) < &1
     ==> ns_p55_Fslow AA BB pp Tt Tw (ns_rot c s z) =
         ns_rot3 c s (ns_p55_Fslow AA BB pp Tt Tw z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_Fslow] THEN
  SUBGOAL_THEN `smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                  (\z. ns_curl AA z + BB z)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL; NS_QSCALE_OPEN_TIME; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. drop(sndcart y) < &1
                    ==> (\z. ns_curl AA z + BB z) (ns_rot c s y) =
                        ns_rot3 c s ((\z. ns_curl AA z + BB z) y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:real`; `s:real`; `AA:real^(3,1)finite_sum->real^3`; `y:real^(3,1)finite_sum`]
           NS_P55_ROT_CURL) THEN
    ASM_SIMP_TAC[LINEAR_ADD; NS_P55_ROT3_LINEAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1`; `c:real`; `s:real`; `\z. ns_curl AA z + BB z`; `pp:real^(3,1)finite_sum->real^1`;
                 `z:real^(3,1)finite_sum`] NS_P55_ROT_RESIDUAL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`c:real`; `s:real`; `Tt:real^(3,1)finite_sum->real^1`;
                 `Tw:real^(3,1)finite_sum->real^1`; `z:real^(3,1)finite_sum`]
         NS_P55_ROT_STRESS_DIV) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[LINEAR_SUB; NS_P55_ROT3_LINEAR]);;

(* Rotation properties of the realized fields (pointwise).                  *)
let NS_P55_REALIZED_ROT = prove
 (`!h (a:num->real) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1) c s (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     c pow 2 + s pow 2 = &1 /\ drop(sndcart z) < &1
     ==> ns_p55_AB h a Us (ns_rot c s z) = ns_rot3 c s (ns_p55_AB h a Us z) /\
         ns_p55_BB h a Fs (ns_rot c s z) = ns_rot3 c s (ns_p55_BB h a Fs z) /\
         ns_p55_pB h a Ps (ns_rot c s z) = ns_p55_pB h a Ps z /\
         ns_p55_ThB h a Fs Us (ns_rot c s z) = ns_p55_ThB h a Fs Us z /\
         ns_p55_TzB h a Us Ps (ns_rot c s z) = ns_p55_TzB h a Us Ps z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_SIM_QQ_POS]; ALL_TAC] THEN
  REWRITE_TAC[ns_p55_AB; ns_p55_BB; ns_p55_pB; ns_p55_ThB; ns_p55_TzB] THEN
  ASM_SIMP_TAC[NS_P55_ROT_A; NS_P55_ROT_B; NS_P55_ROT_P; NS_P55_ROT_STH; NS_P55_ROT_SZ;
               NS_P55_ROT_CUTSUM1] THEN
  CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NS_P55_ROT_CUTSUM3 o rand o lhand o snd) THEN
  ASM_SIMP_TAC[NS_P55_ROT_A; NS_P55_ROT_B; LINEAR_ADD; NS_P55_ROT3_LINEAR]);;

(* ========================================================================= *)
(* Fragment f7 (assembly): derivatives of psi(a x) x^g, uniformly in the   *)
(* scale a (Prop 5.5 Step 1: (q d_q)^j chi(c_n q) = (s d_s)^j chi(s)).      *)
(* The k-th derivative is x^(g-k) Q_k(a x) with Q_k smooth, constant left   *)
(* of 1/2 and right of 1, hence bounded.                                    *)
(* ========================================================================= *)

(* The derivative of a smooth map real^1 -> real^1, as a real function.      *)
let NS_P55_PD1_REAL = prove
 (`!(f:real->real) d u.
     (f has_real_derivative d) (atreal (drop u))
     ==> partial_derivative 1 (lift o f o drop) u = lift d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`1`; `lift o (f:real->real) o drop`; `\h:real^1. d % h`; `u:real^1`]
    PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(f has_real_derivative d) (atreal (drop u))` THEN
    REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT; LIFT_DROP];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[TEXT_BASIS_1_LIFT; GSYM LIFT_CMUL; REAL_MUL_RID]]);;

let NS_P55_SMOOTH1_DERIV = prove
 (`!(f:real->real) x.
     smooth_map_on (:real^1) (lift o f o drop)
     ==> (f has_real_derivative drop(partial_derivative 1 (lift o f o drop) (lift x))) (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(lift o (f:real->real) o drop) differentiable at (lift x)` MP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[differentiable] THEN DISCH_THEN(X_CHOOSE_TAC `f':real^1->real^1`) THEN
  SUBGOAL_THEN `linear(f':real^1->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[has_derivative]; ALL_TAC] THEN
  SUBGOAL_THEN `f' = (\h:real^1. drop((f':real^1->real^1)(lift(&1))) % h)` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `h:real^1` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM LIFT_DROP] THEN
    SUBGOAL_THEN `lift(drop(h:real^1)) = drop h % lift(&1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LIFT_CMUL; REAL_MUL_RID]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_CMUL th]) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_1; FORALL_1; VECTOR_MUL_COMPONENT; GSYM drop] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative 1 (lift o (f:real->real) o drop) (lift x) =
                (f':real^1->real^1)(basis 1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT; TEXT_BASIS_1_LIFT] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(ONCE_REWRITE_RULE[th]
      (ASSUME `(lift o (f:real->real) o drop has_derivative f') (at (lift x))`))) THEN
  REWRITE_TAC[]);;

(* A smooth real function constant on an open interval has zero derivative *)
(* there.                                                                   *)
let NS_P55_CONST_DERIV = prove
 (`!(f:real->real) s x c.
     smooth_map_on (:real^1) (lift o f o drop) /\ real_open s /\ x IN s /\
     (!y. y IN s ==> f y = c)
     ==> drop(partial_derivative 1 (lift o f o drop) (lift x)) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `partial_derivative 1 (lift o (f:real->real) o drop) (lift x) =
                partial_derivative 1 (\y:real^1. lift c) (lift x)` SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `IMAGE lift s` THEN
    ASM_REWRITE_TAC[GSYM REAL_OPEN] THEN REWRITE_TAC[FORALL_IN_IMAGE; o_THM; LIFT_DROP] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    REWRITE_TAC[PARTIAL_DERIVATIVE_CONST; DROP_VEC]]);;

let NS_P55_OPEN_POS1 = prove
 (`open {y:real^1 | &0 < drop y}`,
  REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]);;

(* One differentiation step: d/dx [x^(g-k) Q(a x)] = x^(g-k-1) Q1(a x),     *)
(* Q1(s) = s Q'(s) + (g - k) Q(s).                                           *)
let NS_P55_CUTPOW_STEP = prove
 (`!(Q:real->real) r a x.
     smooth_map_on (:real^1) (lift o Q o drop) /\ &0 < x
     ==> ((\t. t rpow r * Q(a * t)) has_real_derivative
          x rpow (r - &1) *
          ((a * x) * drop(partial_derivative 1 (lift o Q o drop) (lift(a * x))) + r * Q(a * x)))
         (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\t. Q(a * t)) has_real_derivative
                 a * drop(partial_derivative 1 (lift o (Q:real->real) o drop) (lift(a * x))))
                (atreal x)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\t:real. a * t`; `Q:real->real`]
      (INST [`\t:real. drop(partial_derivative 1 (lift o (Q:real->real) o drop) (lift t))`,
             `g':real->real`; `a:real`,`f':real`] HAS_REAL_DERIVATIVE_CHAIN_UNIV)) THEN
    ASM_SIMP_TAC[NS_P55_SMOOTH1_DERIV] THEN DISCH_THEN(MP_TAC o SPEC `x:real` o CONJUNCT2) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`\t:real. t`; `&1`; `a:real`; `x:real`] HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. t rpow r`; `r * x rpow (r - &1)`; `\t. (Q:real->real)(a * t)`;
                 `a * drop(partial_derivative 1 (lift o (Q:real->real) o drop) (lift(a * x)))`;
                 `x:real`] HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_RPOW] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `x rpow r = x * x rpow (r - &1)` SUBST1_TAC THENL
   [SUBGOAL_THEN `x = x rpow &1` (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THENL
     [REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_P55_CUTPOW = prove
 (`!(psi:real->real) g.
     smooth_map_on (:real^1) (lift o psi o drop) /\
     (!x y. x < &1 / &2 /\ y < &1 / &2 ==> psi x = psi y) /\
     (!x y. &1 < x /\ &1 < y ==> psi x = psi y)
     ==> !k. ?Q:real->real.
               smooth_map_on (:real^1) (lift o Q o drop) /\
               (!x y. x < &1 / &2 /\ y < &1 / &2 ==> Q x = Q y) /\
               (!x y. &1 < x /\ &1 < y ==> Q x = Q y) /\
               !a x. &0 < x
                     ==> iterated_partial (REPLICATE k 1)
                           (\y:real^1. lift(psi(a * drop y) * drop y rpow g)) (lift x) =
                         lift(x rpow (g - &k) * Q(a * x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `psi:real->real` THEN ASM_REWRITE_TAC[REPLICATE; iterated_partial] THEN
    REWRITE_TAC[LIFT_DROP; REAL_SUB_RZERO; REAL_MUL_SYM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Q:real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\s. s * drop(partial_derivative 1 (lift o (Q:real->real) o drop) (lift s)) +
                 (g - &k) * Q s` THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `lift o (\s. s * drop(partial_derivative 1 (lift o (Q:real->real) o drop) (lift s)) +
                 (g - &k) * Q s) o drop =
      (\y:real^1. lift(drop y * drop(partial_derivative 1 (lift o Q o drop) y) +
                       (g - &k) * drop((lift o Q o drop) y)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC NS_SIM_SMOOTH_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
    REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV; SMOOTH_MAP_ON_ID];
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!t. t < &1 / &2
                      ==> drop(partial_derivative 1 (lift o (Q:real->real) o drop) (lift t)) = &0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55_CONST_DERIV THEN
      MAP_EVERY EXISTS_TAC [`{t:real | t < &1 / &2}`; `(Q:real->real) (&0)`] THEN
      ASM_REWRITE_TAC[REAL_OPEN_HALFSPACE_LT; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ASSUME `!x y. x < &1 / &2 /\ y < &1 / &2 ==> (Q:real->real) x = Q y`) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC(ASSUME `!x y. x < &1 / &2 /\ y < &1 / &2 ==> (Q:real->real) x = Q y`) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!t. &1 < t
                      ==> drop(partial_derivative 1 (lift o (Q:real->real) o drop) (lift t)) = &0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55_CONST_DERIV THEN
      MAP_EVERY EXISTS_TAC [`{t:real | t > &1}`; `(Q:real->real) (&2)`] THEN
      ASM_REWRITE_TAC[REAL_OPEN_HALFSPACE_GT; IN_ELIM_THM; real_gt] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ASSUME `!x y. &1 < x /\ &1 < y ==> (Q:real->real) x = Q y`) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC(ASSUME `!x y. &1 < x /\ &1 < y ==> (Q:real->real) x = Q y`) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:real`; `x:real`] THEN DISCH_TAC THEN
    REWRITE_TAC[REPLICATE; iterated_partial] THEN
    TRANS_TAC EQ_TRANS
     `partial_derivative 1
        (lift o (\t. t rpow (g - &k) * (Q:real->real)(a * t)) o drop) (lift x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `{y:real^1 | &0 < drop y}` THEN
      ASM_REWRITE_TAC[NS_P55_OPEN_POS1; IN_ELIM_THM; LIFT_DROP] THEN
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`a:real`; `drop(y:real^1)`]) THEN
      ASM_REWRITE_TAC[LIFT_DROP; o_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_P55_PD1_REAL THEN REWRITE_TAC[LIFT_DROP] THEN
    MP_TAC(ISPECL [`Q:real->real`; `g - &k`; `a:real`; `x:real`] NS_P55_CUTPOW_STEP) THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    REWRITE_TAC[REAL_ARITH `g - (k + &1) = (g - k) - &1`] THEN
    REWRITE_TAC[REAL_ADD_SYM]]);;

let NS_P55_STEPLIKE_BOUNDED = prove
 (`!Q:real->real.
     smooth_map_on (:real^1) (lift o Q o drop) /\
     (!x y. x < &1 / &2 /\ y < &1 / &2 ==> Q x = Q y) /\
     (!x y. &1 < x /\ &1 < y ==> Q x = Q y)
     ==> ?D. !x. abs(Q x) <= D`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `bounded(IMAGE (lift o (Q:real->real) o drop) (interval[lift(&1 / &2),lift(&1)]))`
  MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    REWRITE_TAC[COMPACT_INTERVAL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; OPEN_UNIV; SUBSET_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; o_THM; NORM_LIFT] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `M + abs((Q:real->real)(&0)) + abs(Q(&2))` THEN X_GEN_TAC `x:real` THEN
  ASM_CASES_TAC `x < &1 / &2` THENL
   [SUBGOAL_THEN `(Q:real->real) x = Q(&0)` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `&1 / &2`)) (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `&1 < x` THENL
   [SUBGOAL_THEN `(Q:real->real) x = Q(&2)` SUBST1_TAC THENL
     [MATCH_MP_TAC(ASSUME `!x y. &1 < x /\ &1 < y ==> (Q:real->real) x = Q y`) THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lift x`) THEN
  REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let NS_P55_CUTPOW_BOUND = prove
 (`!(psi:real->real) g.
     smooth_map_on (:real^1) (lift o psi o drop) /\
     (!x y. x < &1 / &2 /\ y < &1 / &2 ==> psi x = psi y) /\
     (!x y. &1 < x /\ &1 < y ==> psi x = psi y)
     ==> !k. ?D. !a x. &0 < x
                       ==> norm(iterated_partial (REPLICATE k 1)
                                  (\y:real^1. lift(psi(a * drop y) * drop y rpow g)) (lift x))
                           <= D * x rpow (g - &k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  MP_TAC(ISPECL [`psi:real->real`; `g:real`] NS_P55_CUTPOW) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `Q:real->real` NS_P55_STEPLIKE_BOUNDED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `D:real`) THEN EXISTS_TAC `D:real` THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NORM_LIFT; REAL_ABS_MUL] THEN
  SUBGOAL_THEN `&0 < x rpow (g - &k)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* ========================================================================= *)
(* Fragment f8 (assembly): iterated partials, in the chart w = (q, X, eta), *)
(* of separated products f(q) G(X, eta), and the bound of a cut term        *)
(* psi(a q) q^g G(X, eta) uniform in the scale a.                            *)
(* ========================================================================= *)

(* The (X, eta) part of a chart derivative list, renumbered to 1, 2.        *)
let ns_p55_shift = new_definition
 `ns_p55_shift (l:num list) = MAP (\i. i - 1) (FILTER (\i. ~(i = 1)) l)`;;

let NS_P55_QCOUNT_CLAUSES = prove
 (`ns_qcount [] = 0 /\
   (!i l. ns_qcount (CONS i l) = if i = 1 then SUC(ns_qcount l) else ns_qcount l)`,
  REWRITE_TAC[ns_qcount; FILTER; LENGTH] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH]);;

let NS_P55_SHIFT_CLAUSES = prove
 (`ns_p55_shift [] = [] /\
   (!i l. ns_p55_shift (CONS i l) =
          if i = 1 then ns_p55_shift l else CONS (i - 1) (ns_p55_shift l))`,
  REWRITE_TAC[ns_p55_shift; FILTER; MAP] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MAP]);;

let NS_P55_SHIFT_ALL = prove
 (`!l. ALL (\i. 1 <= i /\ i <= 3) l ==> ALL (\i. 1 <= i /\ i <= 2) (ns_p55_shift l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NS_P55_SHIFT_CLAUSES; ALL] THEN
  STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[ALL] THEN ASM_ARITH_TAC);;

let NS_P55_LENGTH_SHIFT = prove
 (`!l. LENGTH(ns_p55_shift l) <= LENGTH l /\ ns_qcount l <= LENGTH l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NS_P55_SHIFT_CLAUSES; NS_P55_QCOUNT_CLAUSES; LENGTH; LE_REFL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC);;

let NS_P55_P23_LINEAR = prove
 (`linear (\w:real^3. vector[w$2; w$3]:real^2)`,
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT]);;

let NS_P55_P1_LINEAR = prove
 (`linear (\w:real^3. lift(w$1))`,
  REWRITE_TAC[linear; LIFT_ADD; LIFT_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT]);;

let NS_P55_BASIS3_P23 = prove
 (`!i. 1 <= i /\ i <= 3
       ==> vector[(basis i:real^3)$2; (basis i:real^3)$3]:real^2 =
           (if i = 1 then vec 0 else basis (i - 1)) /\
           lift((basis i:real^3)$1) = (if i = 1 then basis 1 else vec 0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; DIMINDEX_1; FORALL_2; FORALL_1; VECTOR_2; VEC_COMPONENT;
              LIFT_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; DIMINDEX_3; DIMINDEX_1; ARITH]);;

(* One chart partial of a separated product.                                 *)
let NS_P55_SEP_PD = prove
 (`!(f:real->real) (G:real^2->real^1) V i (w:real^3).
     smooth_map_on {x:real^1 | &0 < drop x} (lift o f o drop) /\
     open V /\ smooth_map_on V G /\
     &0 < w$1 /\ vector[w$2; w$3] IN V /\ 1 <= i /\ i <= 3
     ==> partial_derivative i (\w:real^3. f(w$1) % G(vector[w$2; w$3])) w =
         (if i = 1 then drop(partial_derivative 1 (lift o f o drop) (lift(w$1))) %
                        G(vector[w$2; w$3])
          else f(w$1) % partial_derivative (i - 1) G (vector[w$2; w$3]))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(lift o (f:real->real) o drop) differentiable at (lift((w:real^3)$1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{x:real^1 | &0 < drop x}` THEN
    ASM_REWRITE_TAC[NS_P55_OPEN_POS1; IN_ELIM_THM; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(G:real^2->real^1) differentiable at (vector[(w:real^3)$2; w$3])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^3. (f:real->real)(w$1) % (G:real^2->real^1)(vector[w$2; w$3])) =
                (\w. drop(((lift o f o drop) o (\w:real^3. lift(w$1))) w) %
                     (G o (\w:real^3. vector[w$2; w$3]:real^2)) w)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `((lift o (f:real->real) o drop) o (\w:real^3. lift(w$1))) differentiable at w /\
                ((G:real^2->real^1) o (\w:real^3. vector[w$2; w$3]:real^2)) differentiable at w`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; NS_P55_P1_LINEAR; NS_P55_P23_LINEAR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_MUL; ETA_AX] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; DIFFERENTIABLE_LINEAR; NS_P55_P1_LINEAR; ETA_AX;
               NS_P55_P23_LINEAR; PARTIAL_DERIVATIVE_LINEAR] THEN
  ASM_SIMP_TAC[NS_P55_BASIS3_P23] THEN REWRITE_TAC[o_THM; LIFT_DROP] THEN
  SUBGOAL_THEN `linear(frechet_derivative (G:real^2->real^1) (at (vector[(w:real^3)$2; w$3]))) /\
                linear(frechet_derivative (lift o (f:real->real) o drop) (at (lift((w:real^3)$1))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frechet_derivative (G:real^2->real^1) (at (vector[(w:real^3)$2; w$3]:real^2)) (vec 0) = vec 0 /\
    frechet_derivative (lift o (f:real->real) o drop) (at (lift((w:real^3)$1))) (vec 0) = vec 0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ISPEC `frechet_derivative (G:real^2->real^1)
                            (at (vector[(w:real^3)$2; w$3]:real^2))` LINEAR_0);
      MATCH_MP_TAC(ISPEC `frechet_derivative (lift o (f:real->real) o drop)
                            (at (lift((w:real^3)$1)))` LINEAR_0)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_MUL_RZERO; VECTOR_ADD_LID;
                  VECTOR_ADD_RID; partial_derivative]);;

let NS_P55_OPEN_SEP = prove
 (`!V:real^2->bool. open V ==> open {w:real^3 | &0 < w$1 /\ vector[w$2; w$3] IN V}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{w:real^3 | &0 < w$1 /\ vector[w$2; w$3] IN V} =
                {w:real^3 | w$1 > &0} INTER {w | (\w:real^3. vector[w$2; w$3]:real^2) w IN V}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; NS_P55_P23_LINEAR]);;

let NS_P55_SEP_ITER = prove
 (`!(f:real->real) (G:real^2->real^1) V.
     smooth_map_on {x:real^1 | &0 < drop x} (lift o f o drop) /\ open V /\ smooth_map_on V G
     ==> !l. ALL (\i. 1 <= i /\ i <= 3) l
             ==> !w:real^3. &0 < w$1 /\ vector[w$2; w$3] IN V
                     ==> iterated_partial l (\w:real^3. f(w$1) % G(vector[w$2; w$3])) w =
                         drop(iterated_partial (REPLICATE (ns_qcount l) 1) (lift o f o drop)
                                (lift(w$1))) %
                         iterated_partial (ns_p55_shift l) G (vector[w$2; w$3])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[iterated_partial; NS_P55_QCOUNT_CLAUSES; NS_P55_SHIFT_CLAUSES; REPLICATE] THEN
    REWRITE_TAC[o_THM; LIFT_DROP];
    ALL_TAC] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN X_GEN_TAC `w:real^3` THEN STRIP_TAC THEN
  REWRITE_TAC[iterated_partial] THEN
  ABBREV_TAC `k = ns_qcount t` THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h
      (\w:real^3. drop(iterated_partial (REPLICATE k 1) (lift o (f:real->real) o drop) (lift(w$1))) %
                  iterated_partial (ns_p55_shift t) (G:real^2->real^1) (vector[w$2; w$3])) w` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^3 | &0 < w$1 /\ (vector[w$2; w$3]:real^2) IN (V:real^2->bool)}` THEN
    ASM_SIMP_TAC[NS_P55_OPEN_SEP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. drop(iterated_partial (REPLICATE k 1) (lift o (f:real->real) o drop) (lift x))`;
    `iterated_partial (ns_p55_shift t) (G:real^2->real^1)`; `V:real^2->bool`; `h:num`; `w:real^3`]
   NS_P55_SEP_PD) THEN
  SUBGOAL_THEN
   `lift o (\x. drop(iterated_partial (REPLICATE k 1) (lift o (f:real->real) o drop) (lift x))) o drop =
    iterated_partial (REPLICATE k 1) (lift o f o drop)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL; NS_P55_OPEN_POS1] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_P55_QCOUNT_CLAUSES; NS_P55_SHIFT_CLAUSES] THEN
  ASM_CASES_TAC `h = 1` THEN ASM_REWRITE_TAC[REPLICATE; iterated_partial]);;

let NS_P55_CUTPOW_SMOOTH = prove
 (`!(psi:real->real) a g.
     smooth_map_on (:real^1) (lift o psi o drop)
     ==> smooth_map_on {x:real^1 | &0 < drop x}
                       (lift o (\x. psi(a * x) * x rpow g) o drop)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lift o (\x. (psi:real->real)(a * x) * x rpow g) o drop =
                (\y:real^1. lift(drop((lift o psi o drop) (a % y)) * drop(lift(drop y rpow g))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP; DROP_CMUL]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_MUL THEN REWRITE_TAC[NS_P55_OPEN_POS1] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\y:real^1. (lift o (psi:real->real) o drop) (a % y)) =
                  (lift o psi o drop) o (\y. a % y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[NS_P55_OPEN_POS1; OPEN_UNIV; SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    REWRITE_TAC[NS_P55_OPEN_POS1; SMOOTH_MAP_ON_ID];
    REWRITE_TAC[LIFT_DROP] THEN
    MP_TAC(ISPECL [`{x:real^1 | &0 < drop x}`; `\x:real^1. x`; `g:real`]
           SMOOTH_MAP_ON_LIFT_RPOW) THEN
    REWRITE_TAC[NS_P55_OPEN_POS1; SMOOTH_MAP_ON_ID; IN_ELIM_THM] THEN SIMP_TAC[]]);;

let NS_P55_TERM_BOUND = prove
 (`!(psi:real->real) g (G:real^2->real^1) V.
     smooth_map_on (:real^1) (lift o psi o drop) /\
     (!x y. x < &1 / &2 /\ y < &1 / &2 ==> psi x = psi y) /\
     (!x y. &1 < x /\ &1 < y ==> psi x = psi y) /\
     open V /\ smooth_map_on V G
     ==> !l. ALL (\i. 1 <= i /\ i <= 3) l
             ==> ?D. !a w:real^3.
                       &0 < w$1 /\ vector[w$2; w$3] IN V
                       ==> norm(iterated_partial l
                                  (\w:real^3. (psi(a * w$1) * w$1 rpow g) % G(vector[w$2; w$3])) w)
                           <= D * w$1 rpow (g - &(ns_qcount l)) *
                              norm(iterated_partial (ns_p55_shift l) G (vector[w$2; w$3]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`psi:real->real`; `g:real`] NS_P55_CUTPOW_BOUND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `D:real` o SPEC `ns_qcount l`) THEN
  EXISTS_TAC `D:real` THEN MAP_EVERY X_GEN_TAC [`a:real`; `w:real^3`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (psi:real->real)(a * x) * x rpow g`; `G:real^2->real^1`; `V:real^2->bool`]
         NS_P55_SEP_ITER) THEN
  ASM_SIMP_TAC[NS_P55_CUTPOW_SMOOTH] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `w:real^3`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `lift o (\x. (psi:real->real)(a * x) * x rpow g) o drop =
                (\y:real^1. lift(psi(a * drop y) * drop y rpow g))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[NORM_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f9 (assembly): chart-coordinate cutoff sums                     *)
(*   csum(w) = sum_j psi(a_j q) q^(g_j) G_j(X, eta),   w = (q, X, eta),      *)
(* and their weighted derivative bounds: the extra tests (5.40), (5.46) of   *)
(* Lemma 5.4 / Prop 5.5 Step 3, summed with a diagonal choice of scales.    *)
(* ========================================================================= *)

let ns_p55_csum = new_definition
 `ns_p55_csum (psi:real->real) (a:num->real) (gam:num->real) (G:num->real^2->real^1)
              (w:real^3) =
    vsum {j | 1 <= j /\ a j * w$1 < &1}
         (\j. (psi(a j * w$1) * w$1 rpow gam j) % G j (vector[w$2; w$3]))`;;

(* Local finiteness of csum near points with q > 0.                          *)
let NS_P55_CSUM_FINITE = prove
 (`!(psi:real->real) (a:num->real) gam (G:num->real^2->real^1) n (w:real^3).
     (!x. &1 <= x ==> psi x = &0) /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     inv(a n) < w$1
     ==> ns_p55_csum psi a gam G w =
         vsum(1..n) (\j. (psi(a j * w$1) * w$1 rpow gam j) % G j (vector[w$2; w$3]))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_csum] THEN
  SUBGOAL_THEN `&0 < (w:real^3)$1` ASSUME_TAC THENL
   [TRANS_TAC REAL_LT_TRANS `inv((a:num->real) n)` THEN ASM_SIMP_TAC[REAL_LT_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 < (a:num->real) n * (w:real^3)$1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `(w:real^3)$1`; `(a:num->real) n`] REAL_LT_LDIV_EQ) THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_LID] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `a:num->real` NS_P55_SCALE_MONO) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:num->real) n * (w:real^3)$1 <= a j * w$1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(psi:real->real)((a:num->real) j * (w:real^3)$1) = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[REAL_NOT_LT];
      REWRITE_TAC[REAL_MUL_LZERO; VECTOR_MUL_LZERO]]]);;

(* Iterated partials of finite sums of smooth maps.                          *)
let NS_P55_ITERATED_PARTIAL_VSUM = prove
 (`!l s (FF:num->real^M->real^N) n.
     open s /\ (!j. j IN 1..n ==> smooth_map_on s (FF j))
     ==> !x. x IN s
             ==> iterated_partial l (\x. vsum(1..n) (\j. FF j x)) x =
                 vsum(1..n) (\j. iterated_partial l (FF j) x)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[iterated_partial]; ALL_TAC] THEN
  REWRITE_TAC[iterated_partial] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s:real^M->bool`; `FF:num->real^M->real^N`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h (\x. vsum(1..n) (\j. iterated_partial t ((FF:num->real^M->real^N) j) x)) x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`h:num`; `\j. iterated_partial t ((FF:num->real^M->real^N) j)`; `1..n`; `x:real^M`]
           PARTIAL_DERIVATIVE_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

let NS_P55_SEP_TERM_SMOOTH = prove
 (`!(psi:real->real) b g (G:real^2->real^1) V.
     smooth_map_on (:real^1) (lift o psi o drop) /\ open V /\ smooth_map_on V G
     ==> smooth_map_on {w:real^3 | &0 < w$1 /\ vector[w$2; w$3] IN V}
                       (\w:real^3. (psi(b * w$1) * w$1 rpow g) % G(vector[w$2; w$3]))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^3. ((psi:real->real)(b * w$1) * w$1 rpow g) % (G:real^2->real^1)(vector[w$2; w$3])) =
                (\w. drop(((lift o (\x. psi(b * x) * x rpow g) o drop) o (\w:real^3. lift(w$1))) w) %
                     (G o (\w:real^3. vector[w$2; w$3]:real^2)) w)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_SIMP_TAC[NS_P55_OPEN_SEP; ETA_AX] THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THENL
   [EXISTS_TAC `{x:real^1 | &0 < drop x}` THEN
    ASM_SIMP_TAC[NS_P55_OPEN_SEP; NS_P55_OPEN_POS1; NS_P55_CUTPOW_SMOOTH] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; LIFT_DROP] THEN
    ASM_SIMP_TAC[smooth_map_on; CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN; NS_P55_P1_LINEAR;
                 NS_P55_OPEN_SEP];
    EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[NS_P55_OPEN_SEP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[smooth_map_on; CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN; NS_P55_P23_LINEAR;
                 NS_P55_OPEN_SEP]]);;

let NS_P55_CSUM_PARTIAL = prove
 (`!(psi:real->real) (a:num->real) gam (G:num->real^2->real^1) V l (w:real^3).
     smooth_map_on (:real^1) (lift o psi o drop) /\ (!x. &1 <= x ==> psi x = &0) /\
     (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     open V /\ (!j. smooth_map_on V (G j)) /\ &0 < w$1 /\ vector[w$2; w$3] IN V
     ==> ?n. iterated_partial l (ns_p55_csum psi a gam G) w =
             vsum(1..n) (\j. iterated_partial l
                               (\w:real^3. (psi(a j * w$1) * w$1 rpow gam j) % G j (vector[w$2; w$3])) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `a:num->real` NS_P55_SCALE_EXCEEDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num` o SPEC `&2 / (w:real^3)$1`) THEN EXISTS_TAC `n:num` THEN
  ABBREV_TAC `O = {y:real^3 | (w:real^3)$1 / &2 < y$1 /\ (vector[y$2; y$3]:real^2) IN (V:real^2->bool)}` THEN
  SUBGOAL_THEN `open (O:real^3->bool) /\ (w:real^3) IN O /\
                O SUBSET {y:real^3 | &0 < y$1 /\ (vector[y$2; y$3]:real^2) IN (V:real^2->bool)}`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `{y:real^3 | (w:real^3)$1 / &2 < y$1 /\ (vector[y$2; y$3]:real^2) IN (V:real^2->bool)} =
                    {y:real^3 | y$1 > w$1 / &2} INTER {y | (\y:real^3. vector[y$2; y$3]:real^2) y IN V}`
      SUBST1_TAC THENL [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
      MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN
      MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[LINEAR_CONTINUOUS_AT; NS_P55_P23_LINEAR];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `iterated_partial l (\y:real^3. vsum(1..n)
       (\j. (\j (y:real^3). ((psi:real->real)(a j * y$1) * y$1 rpow gam j) % (G:num->real^2->real^1) j (vector[y$2; y$3])) j y)) w` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `O:real^3->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_P55_CSUM_FINITE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(y:real^3) IN O` THEN EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN TRANS_TAC REAL_LT_TRANS `(w:real^3)$1 / &2` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < (a:num->real) n` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`&2 / (w:real^3)$1`; `(a:num->real) n`] REAL_LT_INV2) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &2`; REAL_INV_DIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `O:real^3->bool`;
                 `\j (y:real^3). ((psi:real->real)(a j * y$1) * y$1 rpow gam j) % (G:num->real^2->real^1) j (vector[y$2; y$3])`;
                 `n:num`] NS_P55_ITERATED_PARTIAL_VSUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{y:real^3 | &0 < y$1 /\ (vector[y$2; y$3]:real^2) IN (V:real^2->bool)}` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55_SEP_TERM_SMOOTH THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `w:real^3`) THEN ASM_REWRITE_TAC[]]);;

let NS_P55_CSUM_TERM_VANISH = prove
 (`!(psi:real->real) b g (G:real^2->real^1) l (w:real^3).
     (!x. &1 <= x ==> psi x = &0) /\ &0 < b /\ &1 < b * w$1
     ==> iterated_partial l (\w:real^3. (psi(b * w$1) * w$1 rpow g) % G(vector[w$2; w$3])) w = vec 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TEXT_ITERATED_PARTIAL_ZERO_OPEN THEN
  EXISTS_TAC `{y:real^3 | y$1 > inv b}` THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[real_gt] THEN
    MP_TAC(SPECL [`&1`; `(w:real^3)$1`; `b:real`] REAL_LT_LDIV_EQ) THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `y:real^3` THEN REWRITE_TAC[real_gt] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(psi:real->real)(b * (y:real^3)$1) = &0`
      (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; VECTOR_MUL_LZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPECL [`&1`; `(y:real^3)$1`; `b:real`] REAL_LT_LDIV_EQ) THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC]);;

let NS_P55_RPOW_SMALL = prove
 (`!E d j. &0 < d
           ==> ?B. &0 < B /\
                   !q. &0 < q /\ q <= inv B ==> E * q rpow d <= inv(&2) pow j`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = (inv(&2) pow j / (abs E + &1)) rpow (inv d)` THEN
  SUBGOAL_THEN `&0 < inv(&2) pow j / (abs E + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `inv c` THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_INV_INV] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q rpow d <= inv(&2) pow j / (abs E + &1)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `c rpow d` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "c" THEN ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
      ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; RPOW_POW; REAL_POW_1; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= q rpow d` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs E * q rpow d` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(abs E + &1) * (inv(&2) pow j / (abs E + &1))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MP_TAC(SPEC `E:real` REAL_ABS_POS) THEN CONV_TAC REAL_FIELD]);;

let NS_P55_FINITE_LISTS_BOUND = prove
 (`!(FF:num->(num)list->real) j.
     ?E. !k l. k <= j /\ LENGTH l <= j /\ ALL (\i. 1 <= i /\ i <= 3) l ==> FF k l <= E`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `L = {l:num list | LENGTH l <= j /\ ALL (\i. 1 <= i /\ i <= 3) l}` THEN
  SUBGOAL_THEN `FINITE (L:(num)list->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[TEXT_FINITE_LISTS]; ALL_TAC] THEN
  EXISTS_TAC `sum(0..j) (\k. sum L (\l. abs((FF:num->(num)list->real) k l)))` THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `abs((FF:num->(num)list->real) k l)` THEN
  REWRITE_TAC[REAL_ABS_LE] THEN
  TRANS_TAC REAL_LE_TRANS `sum L (\l. abs((FF:num->(num)list->real) k l))` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\l. abs((FF:num->(num)list->real) k l)`;
                   `sum L (\l. abs((FF:num->(num)list->real) k l))`; `L:(num)list->bool`]
           SUM_POS_BOUND) THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXPAND_TAC "L" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    MP_TAC(ISPECL [`\k. sum L (\l. abs((FF:num->(num)list->real) k l))`;
                   `sum(0..j) (\k. sum L (\l. abs((FF:num->(num)list->real) k l)))`; `0..j`]
           SUM_POS_BOUND) THEN
    SIMP_TAC[FINITE_NUMSEG; SUM_POS_LE; REAL_ABS_POS; REAL_LE_REFL] THEN
    ASM_SIMP_TAC[SUM_POS_LE; REAL_ABS_POS] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC]);;

let NS_P55_GEOM_SUM = prove
 (`!n. sum(1..n) (\j. inv(&2) pow j) <= &1`,
  GEN_TAC THEN REWRITE_TAC[SUM_GP] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_POS] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_POW_1] THEN
  MP_TAC(SPECL [`inv(&2)`; `SUC n`] REAL_POW_LE) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN REAL_ARITH_TAC);;

let NS_P55_SPLIT_SUM = prove
 (`!J n (A:num->real) (B:num->real).
     (!j. &0 <= A j) /\ (!j. &0 <= B j)
     ==> sum(1..n) (\j. if j < J then A j else B j) <= sum(1..J) A + sum(1..n) B`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum(1..n) (\j. (if j < J then A j else &0) + B j)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_ARITH `&0 <= b ==> a <= a + b`; REAL_ADD_LID;
                                    REAL_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_ADD_NUMSEG] THEN MATCH_MP_TAC(REAL_ARITH `x <= y ==> x + z <= y + z`) THEN
  REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC);;

let NS_P55_TERM_ARITH = prove
 (`!q Tm Dd Cc Ng Wp g1 gj c.
     &0 < q /\ q <= &1 /\ Tm <= Dd * q rpow (gj - c) * Ng /\ &0 <= Ng /\ Ng <= Cc * Wp /\
     &0 <= Wp /\ g1 <= gj
     ==> Tm <= (abs Dd * abs Cc) * (q rpow (g1 - c) * Wp) /\
         Tm <= (abs Dd * abs Cc) * q rpow (gj - g1) * (q rpow (g1 - c) * Wp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= q rpow (gj - c) /\ q rpow (gj - c) <= q rpow (g1 - c) /\
                q rpow (gj - c) = q rpow (gj - g1) * q rpow (g1 - c)` MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `Tm <= Dd * q rpow (gj - c) * Ng` THEN
  SPEC_TAC(`q rpow (gj - c)`,`x:real`) THEN SPEC_TAC(`q rpow (g1 - c)`,`y:real`) THEN
  SPEC_TAC(`q rpow (gj - g1)`,`z:real`) THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `Tm <= (abs Dd * abs Cc) * (x * Wp)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `Dd * x * Ng` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `abs Dd * (x * Ng)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `abs Dd * (x * (abs Cc * Wp))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS `Cc * Wp` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `b /\ (e ==> c) ==> (e ==> b /\ c)`) THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(abs Dd * abs Cc) * (x * Wp)` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `Tm <= (abs Dd * abs Cc) * ((z * y) * Wp)` THEN REAL_ARITH_TAC]);;

(* The weighted bound of a chart cutoff sum, for a diagonal choice of the    *)
(* scales: one schedule serves every set S k of the increasing family (the  *)
(* rectangles of (5.42), the annulus of (5.43)), every derivative order.    *)
let NS_P55_CSUM_BOUND = prove
 (`!(psi:real->real) (gam:num->real) (G:num->real^2->real^1) V (S:num->real^2->bool)
    (W:(num)list->real^2->real).
     smooth_map_on (:real^1) (lift o psi o drop) /\
     (!x y. x < &1 / &2 /\ y < &1 / &2 ==> psi x = psi y) /\
     (!x. &1 <= x ==> psi x = &0) /\
     (!j. 1 <= j ==> gam 1 <= gam j) /\ (!j. 2 <= j ==> gam 1 < gam j) /\
     open V /\ (!j. smooth_map_on V (G j)) /\ (!k. S k SUBSET V) /\
     (!j k l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 2) l
              ==> ?C. !x. x IN S k ==> norm(iterated_partial l (G j) x) <= C * W l x) /\
     (!l x. &0 <= W l x)
     ==> ?b. (!j. &0 < b j) /\
             !a. (!j. b j <= a j) /\ (!j. &2 * a j <= a (SUC j))
                 ==> !k l. ALL (\i. 1 <= i /\ i <= 3) l
                           ==> ?C. !w:real^3.
                                     &0 < w$1 /\ w$1 <= &1 /\ vector[w$2; w$3] IN S k
                                     ==> norm(iterated_partial l (ns_p55_csum psi a gam G) w)
                                         <= C * w$1 rpow (gam 1 - &(ns_qcount l)) *
                                            W (ns_p55_shift l) (vector[w$2; w$3])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x y. &1 < x /\ &1 < y ==> (psi:real->real) x = psi y` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j l. ?d. ALL (\i. 1 <= i /\ i <= 3) l
              ==> !a w:real^3. &0 < w$1 /\ (vector[w$2; w$3]:real^2) IN (V:real^2->bool)
                  ==> norm(iterated_partial l
                             (\w:real^3. ((psi:real->real)(a * w$1) * w$1 rpow gam j) %
                                         (G:num->real^2->real^1) j (vector[w$2; w$3])) w)
                      <= d * w$1 rpow (gam j - &(ns_qcount l)) *
                         norm(iterated_partial (ns_p55_shift l) (G j) (vector[w$2; w$3]))`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`psi:real->real`; `(gam:num->real) j`; `(G:num->real^2->real^1) j`;
                   `V:real^2->bool`] NS_P55_TERM_BOUND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `D:num->(num)list->real`)] THEN
  SUBGOAL_THEN
   `!j k l. ?c. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 3) l
                ==> !x. x IN (S:num->real^2->bool) k
                        ==> norm(iterated_partial (ns_p55_shift l) ((G:num->real^2->real^1) j) x)
                            <= c * (W:(num)list->real^2->real) (ns_p55_shift l) x`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `W:(num)list->real^2->real`)) (concl th) &&
                                                  is_forall(concl th))) THEN
    ASM_SIMP_TAC[NS_P55_SHIFT_ALL];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `Cg:num->num->(num)list->real`)] THEN
  SUBGOAL_THEN
   `?E. !j k l. k <= j /\ LENGTH l <= j /\ ALL (\i. 1 <= i /\ i <= 3) l
                ==> abs((D:num->(num)list->real) j l) * abs((Cg:num->num->(num)list->real) j k l) <= E j`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN GEN_TAC THEN
    MP_TAC(ISPECL [`\k l. abs((D:num->(num)list->real) j l) * abs((Cg:num->num->(num)list->real) j k l)`;
                   `j:num`] NS_P55_FINITE_LISTS_BOUND) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. !j. &0 < b j /\
            (2 <= j ==> !q. &0 < q /\ q <= inv(b j)
                            ==> (E:num->real) j * q rpow ((gam:num->real) j - gam 1) <= inv(&2) pow j)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `2 <= j` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(SPECL [`(E:num->real) j`; `(gam:num->real) j - gam 1`; `j:num`] NS_P55_RPOW_SMALL) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `a < b ==> &0 < b - a`) THEN ASM_SIMP_TAC[];
        REWRITE_TAC[]];
      EXISTS_TAC `&1` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `b:num->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:num->real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. &0 < (a:num->real) j` ASSUME_TAC THENL
   [GEN_TAC THEN TRANS_TAC REAL_LTE_TRANS `(b:num->real) j` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num list`] THEN DISCH_TAC THEN
  ABBREV_TAC `J = MAX k (LENGTH(l:num list)) + 2` THEN
  EXISTS_TAC `sum(1..J) (\j. abs((D:num->(num)list->real) j l) *
                             abs((Cg:num->num->(num)list->real) j k l)) + &1` THEN
  X_GEN_TAC `w:real^3` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(vector[(w:real^3)$2; w$3]:real^2) IN (V:real^2->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `Y = (w:real^3)$1 rpow ((gam:num->real) 1 - &(ns_qcount l)) *
                  (W:(num)list->real^2->real) (ns_p55_shift l) (vector[w$2; w$3])` THEN
  SUBGOAL_THEN `&0 <= Y` ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`psi:real->real`; `a:num->real`; `gam:num->real`; `G:num->real^2->real^1`;
                 `V:real^2->bool`; `l:num list`; `w:real^3`] NS_P55_CSUM_PARTIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..n) (\j. (if j < J then abs((D:num->(num)list->real) j l) *
                                  abs((Cg:num->num->(num)list->real) j k l)
                    else inv(&2) pow j) * Y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `&1 < (a:num->real) j * (w:real^3)$1` THENL
     [MP_TAC(ISPECL [`psi:real->real`; `(a:num->real) j`; `(gam:num->real) j`;
                     `(G:num->real^2->real^1) j`; `l:num list`; `w:real^3`]
             NS_P55_CSUM_TERM_VANISH) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_0] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_POW_LE; REAL_LE_INV_EQ; REAL_POS];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`(w:real^3)$1`;
      `norm(iterated_partial l (\w:real^3. ((psi:real->real)((a:num->real) j * w$1) * w$1 rpow (gam:num->real) j) %
                                           (G:num->real^2->real^1) j (vector[w$2; w$3])) w)`;
      `(D:num->(num)list->real) j l`; `(Cg:num->num->(num)list->real) j k l`;
      `norm(iterated_partial (ns_p55_shift l) ((G:num->real^2->real^1) j) (vector[(w:real^3)$2; w$3]))`;
      `(W:(num)list->real^2->real) (ns_p55_shift l) (vector[(w:real^3)$2; w$3])`;
      `(gam:num->real) 1`; `(gam:num->real) j`; `&(ns_qcount l)`] NS_P55_TERM_ARITH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NORM_POS_LE] THEN REPEAT CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `D:num->(num)list->real`)) (concl th) &&
                                                     is_forall (concl th) &&
                                                     not (can (find_term ((=) `E:num->real`)) (concl th)))) THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `Cg:num->num->(num)list->real`)) (concl th) &&
                                                      not (can (find_term ((=) `E:num->real`)) (concl th)))) THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      STRIP_TAC] THEN
    COND_CASES_TAC THENL
     [EXPAND_TAC "Y" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `2 <= j /\ k <= j /\ LENGTH(l:num list) <= j` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(w:real^3)$1 <= inv((b:num->real) j)` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `inv((a:num->real) j)` THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`(w:real^3)$1`; `&1`; `(a:num->real) j`] REAL_LE_RDIV_EQ) THEN
        ASM_REWRITE_TAC[real_div; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(E:num->real) j * (w:real^3)$1 rpow ((gam:num->real) j - gam 1) <= inv(&2) pow j`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th -> can (find_term ((=) `inv(&2)`)) (concl th) &&
                                                         can (find_term ((=) `b:num->real`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs((D:num->(num)list->real) j l) * abs((Cg:num->num->(num)list->real) j k l) <= (E:num->real) j`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `E:num->real`)) (concl th) &&
                                                   not (can (find_term ((=) `inv(&2)`)) (concl th)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (w:real^3)$1 rpow ((gam:num->real) j - gam 1)` ASSUME_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `norm(iterated_partial l (\w:real^3. ((psi:real->real)((a:num->real) j * w$1) * w$1 rpow (gam:num->real) j) %
                                           (G:num->real^2->real^1) j (vector[w$2; w$3])) w) <=
                 (abs((D:num->(num)list->real) j l) * abs((Cg:num->num->(num)list->real) j k l)) *
                 (w:real^3)$1 rpow (gam j - gam 1) *
                 ((w:real^3)$1 rpow (gam 1 - &(ns_qcount l)) *
                  (W:(num)list->real^2->real) (ns_p55_shift l) (vector[w$2; w$3]))` THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`norm(iterated_partial l (\w:real^3. ((psi:real->real)((a:num->real) j * w$1) * w$1 rpow (gam:num->real) j) %
                                                (G:num->real^2->real^1) j (vector[w$2; w$3])) w)`,`Tm:real`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `((E:num->real) j * (w:real^3)$1 rpow ((gam:num->real) j - gam 1)) * Y` THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `(abs((D:num->(num)list->real) j l) * abs((Cg:num->num->(num)list->real) j k l)) *
        (w:real^3)$1 rpow ((gam:num->real) j - gam 1) * Y` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..J) (\j. abs((D:num->(num)list->real) j l) * abs((Cg:num->num->(num)list->real) j k l)) +
    sum(1..n) (\j. inv(&2) pow j)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55_SPLIT_SUM THEN
    SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_POW_LE; REAL_LE_INV_EQ; REAL_POS];
    MP_TAC(SPEC `n:num` NS_P55_GEOM_SUM) THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f10 (assembly): jet bounds by compactness and for products,     *)
(* smoothness of chart cutoff sums, the derivative chi' of the cutoff and   *)
(* the companion cutoff s chi'(s), and the gradient of chi(a q).            *)
(* ========================================================================= *)

let NS_P55_COMPACT_JET = prove
 (`!(f:real^M->real^N) t K.
     open t /\ smooth_map_on t f /\ compact K /\ K SUBSET t
     ==> !l. ?M. !x. x IN K ==> norm(iterated_partial l f x) <= M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `bounded(IMAGE (iterated_partial l (f:real^M->real^N)) K)` MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `t:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]]);;

(* Per-list bounds on a set give jet bounds of every order.                  *)
let NS_P55_JET_FROM_LISTS = prove
 (`!s (f:real^M->real^N).
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
          ==> ?M. !x. x IN s ==> norm(iterated_partial l f x) <= M)
     ==> !m. ?A. ns_jet_bound m s f A`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!l. ?M. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
                        ==> !x. x IN s ==> norm(iterated_partial l (f:real^M->real^N) x) <= M`
  MP_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `Mb:(num)list->real`)] THEN
  ABBREV_TAC `L = {l:num list | LENGTH l <= m /\ ALL (\i. 1 <= i /\ i <= dimindex(:M)) l}` THEN
  SUBGOAL_THEN `FINITE (L:(num)list->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[TEXT_FINITE_LISTS]; ALL_TAC] THEN
  EXISTS_TAC `sum L (\l. abs((Mb:(num)list->real) l))` THEN
  REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `abs((Mb:(num)list->real) l)` THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(Mb:(num)list->real) l` THEN
    REWRITE_TAC[REAL_ABS_LE] THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`\l. abs((Mb:(num)list->real) l)`; `sum L (\l. abs((Mb:(num)list->real) l))`;
                   `L:(num)list->bool`] SUM_POS_BOUND) THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXPAND_TAC "L" THEN ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* Products: per-list bounds of a product of a real^1 factor and a field.  *)
let NS_P55_PROD_LISTS = prove
 (`!s (f:real^M->real^1) (g:real^M->real^N).
     open s /\ smooth_map_on s f /\ smooth_map_on s g /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
          ==> ?M. !x. x IN s ==> norm(iterated_partial l f x) <= M) /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
          ==> ?M. !x. x IN s ==> norm(iterated_partial l g x) <= M)
     ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
             ==> ?M. !x. x IN s ==> norm(iterated_partial l (\x. drop(f x) % g x) x) <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `f:real^M->real^1`] NS_P55_JET_FROM_LISTS) THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `g:real^M->real^N`] NS_P55_JET_FROM_LISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real` o SPEC `LENGTH(l:num list)`) THEN
  DISCH_THEN(X_CHOOSE_TAC `A:real` o SPEC `LENGTH(l:num list)`) THEN
  MP_TAC(ISPECL [`LENGTH(l:num list)`; `s:real^M->bool`; `f:real^M->real^1`;
                 `g:real^M->real^N`; `A:real`; `B:real`] NS_JET_BOUND_MUL) THEN
  ASM_REWRITE_TAC[ns_jet_bound] THEN DISCH_TAC THEN
  EXISTS_TAC `&2 pow LENGTH(l:num list) * A * B` THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL]);;

(* Chart cutoff sums are smooth where q > 0.                                 *)
let NS_P55_CSUM_SMOOTH = prove
 (`!(psi:real->real) (a:num->real) gam (G:num->real^2->real^1) V.
     smooth_map_on (:real^1) (lift o psi o drop) /\ (!x. &1 <= x ==> psi x = &0) /\
     (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     open V /\ (!j. smooth_map_on V (G j))
     ==> smooth_map_on {w:real^3 | &0 < w$1 /\ vector[w$2; w$3] IN V}
                       (ns_p55_csum psi a gam G)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN; NS_P55_OPEN_SEP] THEN
  X_GEN_TAC `w:real^3` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `a:num->real` NS_P55_SCALE_EXCEEDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num` o SPEC `&2 / (w:real^3)$1`) THEN
  EXISTS_TAC `{y:real^3 | (w:real^3)$1 / &2 < y$1 /\ (vector[y$2; y$3]:real^2) IN (V:real^2->bool)}` THEN
  SUBGOAL_THEN `open {y:real^3 | (w:real^3)$1 / &2 < y$1 /\ (vector[y$2; y$3]:real^2) IN (V:real^2->bool)}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `{y:real^3 | (w:real^3)$1 / &2 < y$1 /\ (vector[y$2; y$3]:real^2) IN (V:real^2->bool)} =
                  {y:real^3 | y$1 > w$1 / &2} INTER {y | (\y:real^3. vector[y$2; y$3]:real^2) y IN V}`
    SUBST1_TAC THENL [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; NS_P55_P23_LINEAR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {y:real^3 | (w:real^3)$1 / &2 < y$1 /\ (vector[y$2; y$3]:real^2) IN (V:real^2->bool)}
                  (ns_p55_csum (psi:real->real) (a:num->real) gam (G:num->real^2->real^1))`
    (fun th -> MESON_TAC[th; smooth_map_on]) THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\y:real^3. vsum(1..N) (\j. ((psi:real->real)((a:num->real) j * y$1) * y$1 rpow gam j) %
                                          (G:num->real^2->real^1) j (vector[y$2; y$3]))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real^3` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_P55_CSUM_FINITE THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LT_TRANS `(w:real^3)$1 / &2` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < (a:num->real) N` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`&2 / (w:real^3)$1`; `(a:num->real) N`] REAL_LT_INV2) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &2`; REAL_INV_DIV];
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{y:real^3 | &0 < y$1 /\ (vector[y$2; y$3]:real^2) IN (V:real^2->bool)}` THEN
    ASM_SIMP_TAC[NS_P55_SEP_TERM_SMOOTH] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of the cutoff and the companion cutoff s chi'(s).          *)
(* ------------------------------------------------------------------------- *)

let ns_p55_dchi = new_definition
 `ns_p55_dchi s = drop(partial_derivative 1 (lift o ns_p55_chi o drop) (lift s))`;;

let ns_p55_psic = new_definition
 `ns_p55_psic s = s * ns_p55_dchi s`;;

(* A smooth real function constant on a closed half-line [c, oo) has zero    *)
(* derivative there (at c by continuity of the derivative).                  *)
let NS_P55_DERIV_CONST_RIGHT = prove
 (`!(f:real->real) c d.
     smooth_map_on (:real^1) (lift o f o drop) /\ (!x. c <= x ==> f x = d)
     ==> !x. c <= x ==> drop(partial_derivative 1 (lift o f o drop) (lift x)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. c < x ==> drop(partial_derivative 1 (lift o (f:real->real) o drop) (lift x)) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55_CONST_DERIV THEN
    MAP_EVERY EXISTS_TAC [`{t:real | t > c}`; `d:real`] THEN
    ASM_SIMP_TAC[REAL_OPEN_HALFSPACE_GT; IN_ELIM_THM; real_gt; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `c < x` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:real) = c` SUBST_ALL_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative 1 (lift o (f:real->real) o drop) continuous at (lift c)` MP_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN
  ABBREV_TAC `v = drop(partial_derivative 1 (lift o (f:real->real) o drop) (lift c))` THEN
  DISCH_THEN(MP_TAC o SPEC `abs v`) THEN
  ASM_CASES_TAC `v = &0` THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < abs v <=> ~(v = &0)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lift(c + e / &2)`) THEN
  REWRITE_TAC[DIST_LIFT; NOT_IMP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist; NORM_1; DROP_SUB] THEN
  SUBGOAL_THEN `drop(partial_derivative 1 (lift o (f:real->real) o drop) (lift(c + e / &2))) = &0`
    (fun th -> ASM_REWRITE_TAC[th]) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let NS_P55_DERIV_CONST_LEFT = prove
 (`!(f:real->real) c d.
     smooth_map_on (:real^1) (lift o f o drop) /\ (!x. x <= c ==> f x = d)
     ==> !x. x <= c ==> drop(partial_derivative 1 (lift o f o drop) (lift x)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x < c ==> drop(partial_derivative 1 (lift o (f:real->real) o drop) (lift x)) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55_CONST_DERIV THEN
    MAP_EVERY EXISTS_TAC [`{t:real | t < c}`; `d:real`] THEN
    ASM_SIMP_TAC[REAL_OPEN_HALFSPACE_LT; IN_ELIM_THM; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `x < c` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:real) = c` SUBST_ALL_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative 1 (lift o (f:real->real) o drop) continuous at (lift c)` MP_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN
  ABBREV_TAC `v = drop(partial_derivative 1 (lift o (f:real->real) o drop) (lift c))` THEN
  DISCH_THEN(MP_TAC o SPEC `abs v`) THEN
  ASM_CASES_TAC `v = &0` THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < abs v <=> ~(v = &0)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lift(c - e / &2)`) THEN
  REWRITE_TAC[DIST_LIFT; NOT_IMP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist; NORM_1; DROP_SUB] THEN
  SUBGOAL_THEN `drop(partial_derivative 1 (lift o (f:real->real) o drop) (lift(c - e / &2))) = &0`
    (fun th -> ASM_REWRITE_TAC[th]) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let NS_P55_DCHI_ZERO = prove
 (`!s. s <= &1 / &2 \/ &1 <= s ==> ns_p55_dchi s = &0`,
  GEN_TAC THEN REWRITE_TAC[ns_p55_dchi] THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`ns_p55_chi`; `&1 / &2`; `&1`] NS_P55_DERIV_CONST_LEFT) THEN
    REWRITE_TAC[NS_P55_CHI_SMOOTH] THEN ASM_SIMP_TAC[NS_P55_CHI_1];
    MP_TAC(SPECL [`ns_p55_chi`; `&1`; `&0`] NS_P55_DERIV_CONST_RIGHT) THEN
    REWRITE_TAC[NS_P55_CHI_SMOOTH] THEN ASM_SIMP_TAC[NS_P55_CHI_0]]);;

let NS_P55_DCHI_SMOOTH = prove
 (`smooth_map_on (:real^1) (lift o ns_p55_dchi o drop)`,
  SUBGOAL_THEN `lift o ns_p55_dchi o drop = partial_derivative 1 (lift o ns_p55_chi o drop)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_p55_dchi; LIFT_DROP]; ALL_TAC] THEN
  SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV; NS_P55_CHI_SMOOTH]);;

let NS_P55_PSIC_PROPS = prove
 (`smooth_map_on (:real^1) (lift o ns_p55_psic o drop) /\
   (!x y. x < &1 / &2 /\ y < &1 / &2 ==> ns_p55_psic x = ns_p55_psic y) /\
   (!x. &1 <= x ==> ns_p55_psic x = &0)`,
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `lift o ns_p55_psic o drop =
                  (\y:real^1. lift(drop y * drop((lift o ns_p55_dchi o drop) y)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_p55_psic; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN REWRITE_TAC[OPEN_UNIV; LIFT_DROP; ETA_AX] THEN
    REWRITE_TAC[SMOOTH_MAP_ON_ID; NS_P55_DCHI_SMOOTH];
    SIMP_TAC[ns_p55_psic; NS_P55_DCHI_ZERO; REAL_LT_IMP_LE; REAL_MUL_RZERO];
    SIMP_TAC[ns_p55_psic; NS_P55_DCHI_ZERO; REAL_MUL_RZERO]]);;

let NS_P55_CHI_PROPS = prove
 (`smooth_map_on (:real^1) (lift o ns_p55_chi o drop) /\
   (!x y. x < &1 / &2 /\ y < &1 / &2 ==> ns_p55_chi x = ns_p55_chi y) /\
   (!x. &1 <= x ==> ns_p55_chi x = &0)`,
  SIMP_TAC[NS_P55_CHI_SMOOTH; NS_P55_CHI_0; NS_P55_CHI_1; REAL_LT_IMP_LE]);;

(* ========================================================================= *)
(* Fragment f11 (assembly): the realized velocity at the chart points       *)
(* ns_sim_point h w, w = (q, X, eta) (Prop 5.5 Step 2, (5.45)):             *)
(*   r u_r = q^(2nh) [chi V_n - (2 eta / L)(c_n q) chi'(c_n q) F_n] summed,  *)
(*   u_theta, u_z the cut sums of the coefficients.                          *)
(* ========================================================================= *)

let NS_P55_FD1_APPLY = prove
 (`!(f:real^1->real^N) u v.
     f differentiable at u
     ==> frechet_derivative f (at u) v = drop v % partial_derivative 1 f u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `linear(frechet_derivative (f:real^1->real^N) (at u))` ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `v:real^1 = drop v % basis 1` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_1; FORALL_1; VECTOR_MUL_COMPONENT; drop] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_1; LE_REFL] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[LINEAR_CMUL; partial_derivative]]);;

let NS_P55_PD_CHIQ = prove
 (`!h c (z:real^(3,1)finite_sum) i.
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> partial_derivative i (\z. lift(ns_p55_chi(c * ns_qq h z))) z =
         (ns_p55_dchi(c * ns_qq h z) * c) % partial_derivative i (\z. lift(ns_qq h z)) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z:real^(3,1)finite_sum. lift(ns_p55_chi(c * ns_qq h z))) =
                (lift o ns_p55_chi o drop) o (\z. c % lift(ns_qq h z))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_CMUL; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `(\z:real^(3,1)finite_sum. lift(ns_qq h z)) differentiable at z` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_SIM_QQ_DIFF]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
      REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_P55_CHI_SMOOTH]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(lift o ns_p55_chi o drop) differentiable at (c % lift(ns_qq h z))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_P55_CHI_SMOOTH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_P55_FD1_APPLY] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CMUL; ETA_AX] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; LIFT_DROP; ns_p55_dchi] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_1; FORALL_1; VECTOR_MUL_COMPONENT; DROP_CMUL; GSYM drop] THEN
  REAL_ARITH_TAC);;

let NS_P55_GRAD_CHIQ = prove
 (`!h c (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> ns_grad (\z. lift(ns_p55_chi(c * ns_qq h z))) z =
         vector[&0; &0; ns_p55_dchi(c * ns_qq h z) * c *
                        drop(partial_derivative 3 (\z. lift(ns_qq h z)) z)]:real^3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_grad] THEN
  ASM_SIMP_TAC[NS_P55_PD_CHIQ] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH] THEN
  ASM_SIMP_TAC[NS_SIM_PD_QQ_X; ARITH; DROP_CMUL; DROP_VEC; REAL_MUL_RZERO] THEN
  REAL_ARITH_TAC);;

(* d_3 q at a chart point: 2 eta q^(1/2 + h) / L.                            *)
let NS_P55_PD3_QQ_CHART = prove
 (`!h (w:real^3).
     &0 < h /\ h < &1 / &2 /\ &0 < w$1 /\ abs(w$3) < &1
     ==> drop(partial_derivative 3 (\z. lift(ns_qq h z)) (ns_sim_point h w)) =
         &2 * w$3 * w$1 rpow (&1 / &2 + h) / ns_Lh h (w$3)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NS_SIM_PD_QQ_Z; NS_P55_SIM_T1; LIFT_DROP; NS_P55_SIM_QQ] THEN
  REWRITE_TAC[NS_P55_SIM_COORDS; ns_Lh] THEN
  SUBGOAL_THEN `(w:real^3)$1 rpow (&1 / &2 - h) * w$1 rpow (&2 * h) = w$1 rpow (&1 / &2 + h)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((w:real^3)$1 rpow (&1 / &2 - h)) pow 2 * w$1 rpow (&2 * h - &1) = &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2; GSYM REAL_MUL_ASSOC] THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
    SUBGOAL_THEN `(&1 / &2 - h) + (&1 / &2 - h) + (&2 * h - &1) = &0` SUBST1_TAC THENL
     [REAL_ARITH_TAC; REWRITE_TAC[RPOW_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * ((w:real^3)$1 rpow (&1 / &2 - h) * w$3) * w$1 rpow (&2 * h) =
    &2 * w$3 * w$1 rpow (&1 / &2 + h) /\
    &1 - &2 * h * ((w:real^3)$1 rpow (&1 / &2 - h) * w$3) pow 2 * w$1 rpow (&2 * h - &1) =
    &1 - &2 * h * w$3 pow 2`
  (fun th -> REWRITE_TAC[th] THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(K ALL_TAC) THEN
    UNDISCH_TAC `(w:real^3)$1 rpow (&1 / &2 - h) * w$1 rpow (&2 * h) = w$1 rpow (&1 / &2 + h)` THEN
    CONV_TAC REAL_RING;
    UNDISCH_TAC `((w:real^3)$1 rpow (&1 / &2 - h)) pow 2 * w$1 rpow (&2 * h - &1) = &1` THEN
    CONV_TAC REAL_RING]);;

let NS_P55_UB_CHART = prove
 (`!h (a:num->real) (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (w:real^3).
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n)) /\
     (!n (z:real^(3,1)finite_sum).
         drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z) /\
     &0 < w$1 /\ &0 <= w$2 /\ abs(w$3) < &1
     ==> ?n. inv(a n) < w$1 /\
             (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) + ns_p55_BB h a Fs (ns_sim_point h w))$1 =
             sqrt(&2 * w$1 * w$2) *
             (&1 / &2 * w$1 rpow (ns_p55_lam h 0 - &1) * ns_p55_V0X h 0 (Us 0) (w$2) (w$3)) +
             sum(1..n) (\j. ns_p55_chi(a j * w$1) *
                            (sqrt(&2 * w$1 * w$2) *
                             (&1 / &2 * w$1 rpow (ns_p55_lam h j - &1) *
                              ns_p55_V0X h j (Us j) (w$2) (w$3))) -
                            (ns_p55_dchi(a j * w$1) * a j *
                             (&2 * w$3 * w$1 rpow (&1 / &2 + h) / ns_Lh h (w$3))) *
                            ((&1 / &2 * w$1 rpow (--(&1 / &2 + h) + ns_p55_lam h j) *
                              ns_avg (Us j) (w$2) (w$3)) * sqrt(&2 * w$1 * w$2))) /\
             (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) + ns_p55_BB h a Fs (ns_sim_point h w))$2 =
             (w$1 rpow (--(&1 + h) + ns_p55_lam h 0) * drop(Fs 0 (vector[w$2; w$3]))) *
             sqrt(&2 * w$1 * w$2) +
             sum(1..n) (\j. ns_p55_chi(a j * w$1) *
                            ((w$1 rpow (--(&1 + h) + ns_p55_lam h j) * drop(Fs j (vector[w$2; w$3]))) *
                             sqrt(&2 * w$1 * w$2))) /\
             (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) + ns_p55_BB h a Fs (ns_sim_point h w))$3 =
             w$1 rpow (--(&1 / &2 + h) + ns_p55_lam h 0) * drop(Us 0 (vector[w$2; w$3])) +
             sum(1..n) (\j. ns_p55_chi(a j * w$1) *
                            (w$1 rpow (--(&1 / &2 + h) + ns_p55_lam h j) *
                             drop(Us j (vector[w$2; w$3]))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `z = ns_sim_point h (w:real^3)` THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1 /\ ns_qq h z = (w:real^3)$1 /\
                ns_XX h z = w$2 /\ ns_eta h z = w$3 /\ ns_sim_map h z = vector[w$2; w$3] /\
                fstcart z$1 = sqrt(&2 * w$1 * w$2) /\ fstcart z$2 = &0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    ASM_SIMP_TAC[NS_P55_SIM_T1; NS_P55_SIM_QQ; NS_P55_SIM_XX; NS_P55_SIM_ETA; NS_P55_SIM_MAP;
                 NS_P55_SIM_COORDS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55_AB h a Us = (\z. ns_p55_A h Us 0 z + ns_p55_cutsum h a (ns_p55_A h Us) z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55_AB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `a:num->real`; `ns_p55_A h Us`; `z:real^(3,1)finite_sum`]
         NS_P55_CURL_REALIZED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `n:num` THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_p55_BB h a Fs z =
                ns_p55_B h Fs 0 z + vsum(1..n) (\j. ns_p55_chi(a j * ns_qq h z) % ns_p55_B h Fs j z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_p55_BB] THEN AP_TERM_TAC THEN MATCH_MP_TAC NS_P55_CUTSUM_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_P55_GRAD_CHIQ] THEN
  ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VSUM_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  ASM_REWRITE_TAC[ns_p55_umer; ns_p55_B; ns_p55_A; cross; VECTOR_3; VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0; REAL_SUB_RZERO; REAL_SUB_LZERO;
              REAL_ADD_RID; REAL_ADD_LID; SUM_0] THEN
  MP_TAC(SPECL [`h:real`; `w:real^3`] NS_P55_PD3_QQ_CHART) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `b = c ==> a + b = a + c`) THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f12 (assembly): the profile families of the normalized chart    *)
(* estimates (5.42), (5.43) (Prop 5.5 Step 3): the rectangles               *)
(* inv(k+1) < X < k+1, |eta| < 1, the families sqrt(2X) Fp_n,               *)
(* (sqrt(2X)/2) V_n/X and (eta/L) sqrt(2X) F_n/X, their smoothness for       *)
(* X > 0 and their derivative bounds on the rectangles.                     *)
(* ========================================================================= *)

let ns_p55_rect = new_definition
 `ns_p55_rect k = {x:real^2 | inv(&k + &1) < x$1 /\ x$1 < &k + &1 /\ abs(x$2) < &1}`;;

let NS_P55_OPEN_STRIP2 = prove
 (`!c r. open {x:real^2 | c < x$1 /\ abs(x$2) < r}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{x:real^2 | c < x$1 /\ abs(x$2) < r} =
                {x | x$1 > c} INTER {x | x$2 < r} INTER {x | x$2 > --r}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN GEN_TAC THEN REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

let NS_P55_RECT_OPEN = prove
 (`!k. open(ns_p55_rect k)`,
  GEN_TAC THEN REWRITE_TAC[ns_p55_rect] THEN
  SUBGOAL_THEN `{x:real^2 | inv(&k + &1) < x$1 /\ x$1 < &k + &1 /\ abs(x$2) < &1} =
                {x | x$1 > inv(&k + &1)} INTER {x | x$1 < &k + &1} INTER
                {x | x$2 < &1} INTER {x | x$2 > --(&1)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN GEN_TAC THEN REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

let NS_P55_RECT_COMPACT = prove
 (`!k. compact {x:real^2 | inv(&k + &1) <= x$1 /\ x$1 <= &k + &1 /\ abs(x$2) <= &1}`,
  GEN_TAC THEN
  SUBGOAL_THEN `{x:real^2 | inv(&k + &1) <= x$1 /\ x$1 <= &k + &1 /\ abs(x$2) <= &1} =
                interval[vector[inv(&k + &1); --(&1)], vector[&k + &1; &1]]`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTERVAL; IN_ELIM_THM; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    GEN_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[COMPACT_INTERVAL]]);;

let NS_P55_RECT_FACTS = prove
 (`!k. ns_p55_rect k SUBSET {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} /\
       ns_p55_rect k SUBSET
         {x:real^2 | inv(&k + &1) <= x$1 /\ x$1 <= &k + &1 /\ abs(x$2) <= &1} /\
       {x:real^2 | inv(&k + &1) <= x$1 /\ x$1 <= &k + &1 /\ abs(x$2) <= &1} SUBSET
         {x:real^2 | &0 < x$1 /\ abs(x$2) < &2}`,
  GEN_TAC THEN
  SUBGOAL_THEN `&0 < inv(&k + &1)` MP_TAC THENL
   [REWRITE_TAC[REAL_LT_INV_EQ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_p55_rect] THEN
  REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

(* Every bounded X-range [Xlo, Xhi] with Xlo > 0 lies in some rectangle.     *)
let NS_P55_RECT_COVER = prove
 (`!Xlo Xhi. &0 < Xlo
             ==> ?k. !x:real^2. Xlo <= x$1 /\ x$1 <= Xhi /\ abs(x$2) < &1
                                ==> x IN ns_p55_rect k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Xhi:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  MP_TAC(SPEC `Xlo:real` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N2:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N1 + N2:num` THEN X_GEN_TAC `x:real^2` THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55_rect; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  MP_TAC(SPEC `N1:num` REAL_POS) THEN MP_TAC(SPEC `N2:num` REAL_POS) THEN
  SUBGOAL_THEN `inv((&N1 + &N2) + &1) <= inv(&N2)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN
    UNDISCH_TAC `~(N2 = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    MP_TAC(SPEC `N1:num` REAL_POS) THEN MP_TAC(SPEC `N2:num` REAL_POS) THEN
    REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The profile families.                                                     *)
(* ------------------------------------------------------------------------- *)

let ns_p55_GE = new_definition
 `ns_p55_GE (Fs:num->real^2->real^1) j (x:real^2) = sqrt(&2 * x$1) % Fs j x`;;

let ns_p55_GV = new_definition
 `ns_p55_GV h (Us:num->real^2->real^1) j (x:real^2) =
    (sqrt(&2 * x$1) / &2) % ns_p55_V0Xm h j (Us j) x`;;

let ns_p55_GA = new_definition
 `ns_p55_GA h (Us:num->real^2->real^1) j (x:real^2) =
    (x$2 / ns_Lh h (x$2) * sqrt(&2 * x$1)) % ns_p55_avgm (Us j) x`;;

(* Only the entries j >= 1 of a family enter a chart cutoff sum.             *)
let ns_p55_pos = new_definition
 `ns_p55_pos (G:num->real^2->real^1) j = if j = 0 then (\x:real^2. vec 0:real^1) else G j`;;

let NS_P55_CSUM_POS = prove
 (`!(psi:real->real) (a:num->real) gam (G:num->real^2->real^1).
     ns_p55_csum psi a gam (ns_p55_pos G) = ns_p55_csum psi a gam G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_p55_csum] THEN X_GEN_TAC `w:real^3` THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_p55_pos]);;

(* Products of a factor smooth on X > 0, |eta| < 2 with a profile smooth on *)
(* X > 0, |eta| < 1 and bounded on the rectangles.                           *)
let NS_P55_FAMILY_PROD = prove
 (`!(f:real^2->real^1) (g:real^2->real^1).
     smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &2} f /\
     smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} g /\
     (!k l. ALL (\i. 1 <= i /\ i <= 2) l
            ==> ?M. !x. x IN ns_p55_rect k ==> norm(iterated_partial l g x) <= M)
     ==> smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (\x. drop(f x) % g x) /\
         !k l. ALL (\i. 1 <= i /\ i <= 2) l
               ==> ?C. !x. x IN ns_p55_rect k
                           ==> norm(iterated_partial l (\x. drop(f x) % g x) x) <= C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (f:real^2->real^1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{x:real^2 | &0 < x$1 /\ abs(x$2) < &2}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_REWRITE_TAC[NS_P55_OPEN_STRIP2];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  MP_TAC(SPEC `k:num` NS_P55_RECT_FACTS) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_p55_rect k`; `f:real^2->real^1`; `g:real^2->real^1`]
         NS_P55_PROD_LISTS) THEN
  REWRITE_TAC[DIMINDEX_2; NS_P55_RECT_OPEN] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{x:real^2 | &0 < x$1 /\ abs(x$2) < &1}` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{x:real^2 | &0 < x$1 /\ abs(x$2) < &1}` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:real^2->real^1`; `{x:real^2 | &0 < x$1 /\ abs(x$2) < &2}`;
                     `{x:real^2 | inv(&k + &1) <= x$1 /\ x$1 <= &k + &1 /\ abs(x$2) <= &1}`]
             NS_P55_COMPACT_JET) THEN
      ASM_REWRITE_TAC[NS_P55_OPEN_STRIP2; NS_P55_RECT_COMPACT] THEN
      DISCH_THEN(X_CHOOSE_TAC `M:real` o SPEC `l:num list`) THEN
      EXISTS_TAC `M:real` THEN ASM SET_TAC[];
      ASM_SIMP_TAC[]];
    SIMP_TAC[]]);;

let NS_P55_RECT_IN = prove
 (`!k x:real^2. x IN ns_p55_rect k
                ==> &0 < x$1 /\ &0 <= x$1 /\ x$1 <= &k + &1 /\ abs(x$2) < &1`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `&0 < inv(&k + &1)` MP_TAC THENL
   [REWRITE_TAC[REAL_LT_INV_EQ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_p55_rect; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let NS_P55_STRIP_STAR = prove
 (`!d. &0 < d
       ==> !w s. w IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1} /\ s IN real_interval[&0,&1]
                 ==> vector[s * w$1; w$2]:real^2 IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; VECTOR_2; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&0 <= (w:real^2)$1` THENL
   [MP_TAC(SPECL [`s:real`; `(w:real^2)$1`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`&1 - s`; `--((w:real^2)$1)`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC]);;

let NS_P55_VEC2_ETA = prove
 (`!w:real^2. vector[w$1; w$2] = w`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

(* A tactic for smoothness of lifted real expressions in the coordinates of  *)
(* a point and values of real^1 maps, with + - * and powers.                *)
let NS_P55_SMOOTH2_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC SMOOTH_MAP_ON_CONST;
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_DROP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_ADD THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_SUB THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_POW THEN ASM_REWRITE_TAC[]]);;

(* The radial average and V_n / X of a profile smooth on a strip X > -d.    *)
let NS_P55_STRIP_AVG_SMOOTH = prove
 (`!d h n (u:real^2->real^1).
     &0 < d /\ &0 < h /\ h < &1 / &2 /\
     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} u
     ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (ns_p55_avgm u) /\
         smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (ns_p55_V0Xm h n u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `d:real` NS_P55_STRIP_STAR) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `S = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (S:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[NS_P55_OPEN_STRIP2]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (\w:real^2. lift(ns_avg u (w$1) (w$2))) /\
                smooth_map_on S (\w:real^2. lift(ns_avg_eta u (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_AVG_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_AVG_ETA_SMOOTH THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `ns_p55_avgm (u:real^2->real^1) = (\w:real^2. lift(ns_avg u (w$1) (w$2)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55_avgm]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55_V0Xm h n (u:real^2->real^1) =
    (\w:real^2. lift((&2 * w$2 * drop(u w) -
                      &2 * w$2 * ((&1 / &2 - h) + ns_p55_lam h n) * ns_avg u (w$1) (w$2) -
                      (&1 - w$2 pow 2) * ns_avg_eta u (w$1) (w$2)) /
                     (&1 - &2 * h * w$2 pow 2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55_V0Xm; ns_p55_V0X; ns_pv; ns_dd; ns_Lh; NS_P55_VEC2_ETA];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_DIV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [NS_P55_SMOOTH2_TAC;
    NS_P55_SMOOTH2_TAC;
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2)$2 pow 2 < &1` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ABS_SQUARE_LT_1]; ALL_TAC] THEN
    SUBGOAL_THEN `h * (w:real^2)$2 pow 2 <= h * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let NS_P55_LH_POS2 = prove
 (`!h x. &0 < h /\ h < &1 / &8 /\ abs x < &2 ==> &0 < &1 - &2 * h * x pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x pow 2 < &4` ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:real`; `&2`] REAL_LT_SQUARE_ABS) THEN
    ASM_REWRITE_TAC[REAL_ABS_NUM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `h * x pow 2 <= h * &4` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

(* The scalar factors sqrt(2X), sqrt(2X)/2 and (eta/L) sqrt(2X).             *)
let NS_P55_FACTORS_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &8
       ==> smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &2} (\x. lift(sqrt(&2 * x$1))) /\
           smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &2} (\x. lift(sqrt(&2 * x$1) / &2)) /\
           smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &2}
             (\x. lift(x$2 / ns_Lh h (x$2) * sqrt(&2 * x$1)))`,
  GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `T2 = {x:real^2 | &0 < x$1 /\ abs(x$2) < &2}` THEN
  SUBGOAL_THEN `open (T2:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "T2" THEN REWRITE_TAC[NS_P55_OPEN_STRIP2]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on T2 (\x:real^2. lift(sqrt(&2 * x$1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55_SMOOTH_SQRT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [NS_P55_SMOOTH2_TAC;
      EXPAND_TAC "T2" THEN REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_SIM_SMOOTH_DIV THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_Lh] THEN MATCH_MP_TAC NS_SIM_SMOOTH_DIV THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [NS_P55_SMOOTH2_TAC;
    NS_P55_SMOOTH2_TAC;
    EXPAND_TAC "T2" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:real^2` THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `(x:real^2)$2`] NS_P55_LH_POS2) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

(* Smoothness for X > 0 and bounds on the rectangles from Lemma 5.2.         *)
let NS_P55_FINAL_V2 = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n.
     &0 < h /\ h < &1 / &2 /\ ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n
     ==> smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (Fs n) /\
         smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (Us n) /\
         smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (ns_p55_V0Xm h n (Us n)) /\
         smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (ns_p55_avgm (Us n)) /\
         (!k l. ALL (\i. 1 <= i /\ i <= 2) l
                ==> ?M. !x. x IN ns_p55_rect k ==> norm(iterated_partial l (Fs n) x) <= M) /\
         (!k l. ALL (\i. 1 <= i /\ i <= 2) l
                ==> ?M. !x. x IN ns_p55_rect k ==> norm(iterated_partial l (Us n) x) <= M) /\
         (!k l. ALL (\i. 1 <= i /\ i <= 2) l
                ==> ?M. !x. x IN ns_p55_rect k
                            ==> norm(iterated_partial l (ns_p55_V0Xm h n (Us n)) x) <= M) /\
         (!k l. ALL (\i. 1 <= i /\ i <= 2) l
                ==> ?M. !x. x IN ns_p55_rect k
                            ==> norm(iterated_partial l (ns_p55_avgm (Us n)) x) <= M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55_final] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`d0:real`; `h:real`; `n:num`; `(Us:num->real^2->real^1) n`]
         NS_P55_STRIP_AVG_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{x:real^2 | &0 < x$1 /\ abs(x$2) < &1} SUBSET
                {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN ASM_REWRITE_TAC[] THEN
      NO_TAC) THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o
    check (fun th -> is_forall(concl th) &&
                     can (find_term ((=) `ns_p55_avgm`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN EXISTS_TAC `M:real` THEN
  X_GEN_TAC `x:real^2` THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP NS_P55_RECT_IN) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^2`) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let NS_P55_FAMILIES_FINAL = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n.
     &0 < h /\ h < &1 / &8 /\ ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n
     ==> (smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (ns_p55_GE Fs n) /\
          !k l. ALL (\i. 1 <= i /\ i <= 2) l
                ==> ?C. !x. x IN ns_p55_rect k
                            ==> norm(iterated_partial l (ns_p55_GE Fs n) x) <= C) /\
         (smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (Us n) /\
          !k l. ALL (\i. 1 <= i /\ i <= 2) l
                ==> ?C. !x. x IN ns_p55_rect k ==> norm(iterated_partial l (Us n) x) <= C) /\
         (smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (ns_p55_GV h Us n) /\
          !k l. ALL (\i. 1 <= i /\ i <= 2) l
                ==> ?C. !x. x IN ns_p55_rect k
                            ==> norm(iterated_partial l (ns_p55_GV h Us n) x) <= C) /\
         (smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (ns_p55_GA h Us n) /\
          !k l. ALL (\i. 1 <= i /\ i <= 2) l
                ==> ?C. !x. x IN ns_p55_rect k
                            ==> norm(iterated_partial l (ns_p55_GA h Us n) x) <= C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_P55_FACTORS_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `p2:real`; `Xm:real`; `Xp:real`; `Fi:num->real^2->real^1`;
                 `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`; `Fs:num->real^2->real^1`;
                 `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`; `n:num`] NS_P55_FINAL_V2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `ns_p55_GE (Fs:num->real^2->real^1) n =
                  (\x. drop((\x:real^2. lift(sqrt(&2 * x$1))) x) % Fs n x)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_p55_GE; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC NS_P55_FAMILY_PROD THEN REWRITE_TAC[ETA_AX] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `ns_p55_GV h (Us:num->real^2->real^1) n =
                  (\x. drop((\x:real^2. lift(sqrt(&2 * x$1) / &2)) x) % ns_p55_V0Xm h n (Us n) x)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55_GV; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC NS_P55_FAMILY_PROD THEN REWRITE_TAC[ETA_AX] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55_GA h (Us:num->real^2->real^1) n =
                (\x. drop((\x:real^2. lift(x$2 / ns_Lh h (x$2) * sqrt(&2 * x$1))) x) %
                     ns_p55_avgm (Us n) x)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55_GA; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55_FAMILY_PROD THEN REWRITE_TAC[ETA_AX] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* Bounds on the leading profile on the rectangles (Theorem 4.6(i)).         *)
let NS_P55_LP_BOUNDS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !k l. ALL (\i. 1 <= i /\ i <= 2) l
               ==> ?M. !x. x IN ns_p55_rect k
                           ==> norm(iterated_partial l Fp x) <= M /\
                               norm(iterated_partial l U x) <= M /\
                               norm(iterated_partial l Pi x) <= M /\
                               norm(iterated_partial l
                                      (\w. lift(ns_profV0X h U (w$1) (w$2))) x) <= M`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&k + &1`; `l:num list`] o
    check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_strip`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN EXISTS_TAC `M:real` THEN
  X_GEN_TAC `x:real^2` THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP NS_P55_RECT_IN) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ns_strip; IN_ELIM_THM]);;

let NS_P55_GV0_PROPS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) (Us:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\ Us 0 = U
     ==> smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (ns_p55_GV h Us 0) /\
         !k l. ALL (\i. 1 <= i /\ i <= 2) l
               ==> ?C. !x. x IN ns_p55_rect k
                           ==> norm(iterated_partial l (ns_p55_GV h Us 0) x) <= C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_SMOOTH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55_LP_BOUNDS) THEN
  MP_TAC(SPEC `h:real` NS_P55_FACTORS_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_p55_GV h (Us:num->real^2->real^1) 0 =
                (\x. drop((\x:real^2. lift(sqrt(&2 * x$1) / &2)) x) %
                     (\w:real^2. lift(ns_profV0X h U (w$1) (w$2))) x)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; ns_p55_GV; ns_p55_V0Xm; NS_P55_V0X_0; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55_FAMILY_PROD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `{w:real^2 | &0 <= w$1 /\ abs(w$2) < &1}` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `l:num list`] o
      check (fun th -> can (find_term ((=) `ns_p55_rect`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The normalized chart velocity and stresses as chart cutoff sums.          *)
(* ------------------------------------------------------------------------- *)

let NS_P55_INDEX_EXISTS = prove
 (`!(a:num->real) q. (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\ &0 < q
                     ==> ?n. inv(a n) < q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `a:num->real` NS_P55_SCALE_EXCEEDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num` o SPEC `inv q`) THEN EXISTS_TAC `n:num` THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
  MATCH_MP_TAC REAL_LT_INV2 THEN ASM_SIMP_TAC[REAL_LT_INV_EQ]);;

let NS_P55_SQRT_SPLIT = prove
 (`!q X. &0 < q ==> sqrt(&2 * q * X) = q rpow (&1 / &2) * sqrt(&2 * X)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[GSYM SQRT_MUL] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_P55_X_SQRT = prove
 (`!X. &0 < X ==> X / sqrt(&2 * X) = sqrt(&2 * X) / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * X) /\ sqrt(&2 * X) pow 2 = &2 * X` MP_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POW_2] THEN ASM_REAL_ARITH_TAC;
    CONV_TAC REAL_FIELD]);;

let NS_P55_TERM_TH = prove
 (`!h q X c s FF.
     &0 < q
     ==> q rpow (&1 / &2 + h) * (s * ((q rpow (--(&1 + h) + c) * FF) * sqrt(&2 * q * X))) =
         (s * q rpow c) * (sqrt(&2 * X) * FF)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_P55_SQRT_SPLIT] THEN
  SUBGOAL_THEN `q rpow (&1 / &2 + h) * q rpow (--(&1 + h) + c) * q rpow (&1 / &2) = q rpow c`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; CONV_TAC REAL_RING]);;

let NS_P55_TERM_Z = prove
 (`!h q c s FF.
     &0 < q
     ==> q rpow (&1 / &2 + h) * (s * (q rpow (--(&1 / &2 + h) + c) * FF)) = (s * q rpow c) * FF`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q rpow (&1 / &2 + h) * q rpow (--(&1 / &2 + h) + c) = q rpow c` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; CONV_TAC REAL_RING]);;

let NS_P55_TERM_S = prove
 (`!h q c s FF.
     &0 < q
     ==> q rpow (&1 + h) * (s * (q rpow (--(&1 + h) + c) * FF)) = (s * q rpow c) * FF`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q rpow (&1 + h) * q rpow (--(&1 + h) + c) = q rpow c` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; CONV_TAC REAL_RING]);;

let NS_P55_TERM_RV = prove
 (`!q X c p s V.
     &0 < q
     ==> q rpow (&1 / &2 + p) * (s * (sqrt(&2 * q * X) * (&1 / &2 * q rpow (c - &1) * V))) =
         (s * q rpow (p + c)) * (sqrt(&2 * X) / &2 * V)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_P55_SQRT_SPLIT] THEN
  SUBGOAL_THEN `q rpow (&1 / &2 + p) * q rpow (&1 / &2) * q rpow (c - &1) = q rpow (p + c)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; CONV_TAC REAL_RING]);;

let NS_P55_TERM_RA = prove
 (`!h q X c p s aj e L A.
     &0 < q
     ==> q rpow (&1 / &2 + p) *
         ((s * aj * (&2 * e * q rpow (&1 / &2 + h) / L)) *
          ((&1 / &2 * q rpow (--(&1 / &2 + h) + c) * A) * sqrt(&2 * q * X))) =
         (((aj * q) * s) * q rpow (p + c)) * ((e / L * sqrt(&2 * X)) * A)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_P55_SQRT_SPLIT] THEN
  SUBGOAL_THEN `q rpow (&1 / &2 + p) * q rpow (&1 / &2 + h) * q rpow (--(&1 / &2 + h) + c) *
                q rpow (&1 / &2) = q * q rpow (p + c)`
  MP_TAC THENL
   [SUBGOAL_THEN `q = q rpow (&1)` (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THENL
     [REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING]);;

(* ========================================================================= *)
(* Fragment f13 (assembly): the normalized chart velocity components and    *)
(* stresses at w = (q, X, eta) as the leading profiles plus chart cutoff    *)
(* sums (Prop 5.5 Step 3, the left sides of (5.42) and (5.43)).             *)
(* ========================================================================= *)

let NS_P55_ID_TH = prove
 (`!h (a:num->real) (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (w:real^3).
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n)) /\
     (!n (z:real^(3,1)finite_sum).
         drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z) /\
     &0 < w$1 /\ &0 <= w$2 /\ abs(w$3) < &1
     ==> w$1 rpow (&1 / &2 + h) *
         (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) + ns_p55_BB h a Fs (ns_sim_point h w))$2 -
         ns_profE (Fs 0) (w$2) (w$3) =
         drop(ns_p55_csum ns_p55_chi a (ns_p55_lam h) (ns_p55_GE Fs) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `a:num->real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `w:real^3`] NS_P55_UB_CHART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ns_p55_chi`; `a:num->real`; `ns_p55_lam h`; `ns_p55_GE Fs`; `n:num`;
                 `w:real^3`] NS_P55_CSUM_FINITE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NS_P55_CHI_PROPS]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DROP_VSUM; o_DEF; DROP_CMUL; ns_p55_GE; VECTOR_2] THEN
  MATCH_MP_TAC(REAL_ARITH `p * a = e /\ p * s = t ==> p * (a + s) - e = t`) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`h:real`; `(w:real^3)$1`; `(w:real^3)$2`; `ns_p55_lam h 0`; `&1`;
                  `drop((Fs:num->real^2->real^1) 0 (vector[(w:real^3)$2; w$3]))`]
           NS_P55_TERM_TH) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NS_P55_LAM_0; RPOW_0; REAL_MUL_LID; ns_profE; ns_pv];
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_P55_TERM_TH]]);;

let NS_P55_ID_Z = prove
 (`!h (a:num->real) (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (w:real^3).
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n)) /\
     (!n (z:real^(3,1)finite_sum).
         drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z) /\
     &0 < w$1 /\ &0 <= w$2 /\ abs(w$3) < &1
     ==> w$1 rpow (&1 / &2 + h) *
         (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) + ns_p55_BB h a Fs (ns_sim_point h w))$3 -
         ns_pv (Us 0) (w$2) (w$3) =
         drop(ns_p55_csum ns_p55_chi a (ns_p55_lam h) Us w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `a:num->real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `w:real^3`] NS_P55_UB_CHART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ns_p55_chi`; `a:num->real`; `ns_p55_lam h`; `Us:num->real^2->real^1`; `n:num`;
                 `w:real^3`] NS_P55_CSUM_FINITE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NS_P55_CHI_PROPS]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DROP_VSUM; o_DEF; DROP_CMUL] THEN
  MATCH_MP_TAC(REAL_ARITH `p * a = e /\ p * s = t ==> p * (a + s) - e = t`) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`h:real`; `(w:real^3)$1`; `ns_p55_lam h 0`; `&1`;
                  `drop((Us:num->real^2->real^1) 0 (vector[(w:real^3)$2; w$3]))`]
           NS_P55_TERM_Z) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NS_P55_LAM_0; RPOW_0; REAL_MUL_LID; ns_pv];
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_P55_TERM_Z]]);;

let NS_P55_ID_R = prove
 (`!h (a:num->real) (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (w:real^3).
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n)) /\
     (!n (z:real^(3,1)finite_sum).
         drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z) /\
     &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1
     ==> w$1 rpow (&1 / &2) *
         (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) + ns_p55_BB h a Fs (ns_sim_point h w))$1 -
         ns_profV0X h (Us 0) (w$2) (w$3) * w$2 / sqrt(&2 * w$2) =
         drop(ns_p55_csum ns_p55_chi a (ns_p55_lam h) (ns_p55_GV h Us) w) -
         drop(ns_p55_csum ns_p55_psic a (ns_p55_lam h) (ns_p55_GA h Us) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `a:num->real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `w:real^3`] NS_P55_UB_CHART) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ns_p55_chi`; `a:num->real`; `ns_p55_lam h`; `ns_p55_GV h Us`; `n:num`;
                 `w:real^3`] NS_P55_CSUM_FINITE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NS_P55_CHI_PROPS]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`ns_p55_psic`; `a:num->real`; `ns_p55_lam h`; `ns_p55_GA h Us`; `n:num`;
                 `w:real^3`] NS_P55_CSUM_FINITE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NS_P55_PSIC_PROPS]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DROP_VSUM; o_DEF; DROP_CMUL; ns_p55_GV; ns_p55_GA; ns_p55_V0Xm; ns_p55_avgm;
              LIFT_DROP; VECTOR_2] THEN
  REWRITE_TAC[GSYM SUM_SUB_NUMSEG] THEN
  MATCH_MP_TAC(REAL_ARITH `p * a = e /\ p * s = t ==> p * (a + s) - e = t`) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`(w:real^3)$1`; `(w:real^3)$2`; `ns_p55_lam h 0`; `&0`; `&1`;
                  `ns_p55_V0X h 0 ((Us:num->real^2->real^1) 0) ((w:real^3)$2) (w$3)`]
           NS_P55_TERM_RV) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID; REAL_ADD_RID; REAL_ADD_LID] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[NS_P55_LAM_0; RPOW_0; REAL_MUL_LID; NS_P55_V0X_0; NS_P55_X_SQRT] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`(w:real^3)$1`; `(w:real^3)$2`; `ns_p55_lam h j`; `&0`;
                  `ns_p55_chi((a:num->real) j * (w:real^3)$1)`;
                  `ns_p55_V0X h j ((Us:num->real^2->real^1) j) ((w:real^3)$2) (w$3)`]
           NS_P55_TERM_RV) THEN
    MP_TAC(SPECL [`h:real`; `(w:real^3)$1`; `(w:real^3)$2`; `ns_p55_lam h j`; `&0`;
                  `ns_p55_dchi((a:num->real) j * (w:real^3)$1)`; `(a:num->real) j`;
                  `(w:real^3)$3`; `ns_Lh h ((w:real^3)$3)`;
                  `ns_avg ((Us:num->real^2->real^1) j) ((w:real^3)$2) (w$3)`] NS_P55_TERM_RA) THEN
    ASM_REWRITE_TAC[REAL_ADD_RID; REAL_ADD_LID; ns_p55_psic] THEN REAL_ARITH_TAC]);;

let NS_P55_ID_R4 = prove
 (`!h (a:num->real) (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (w:real^3).
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n)) /\
     (!n (z:real^(3,1)finite_sum).
         drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z) /\
     &0 < w$1 /\ &0 <= w$2 /\ abs(w$3) < &1
     ==> w$1 rpow (&1 / &2 + h) *
         (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) + ns_p55_BB h a Fs (ns_sim_point h w))$1 =
         (&1 * w$1 rpow h) * drop(ns_p55_GV h Us 0 (vector[w$2; w$3])) +
         (drop(ns_p55_csum ns_p55_chi a (\j. h + ns_p55_lam h j) (ns_p55_GV h Us) w) -
          drop(ns_p55_csum ns_p55_psic a (\j. h + ns_p55_lam h j) (ns_p55_GA h Us) w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `a:num->real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `w:real^3`] NS_P55_UB_CHART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ns_p55_chi`; `a:num->real`; `\j. h + ns_p55_lam h j`; `ns_p55_GV h Us`;
                 `n:num`; `w:real^3`] NS_P55_CSUM_FINITE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NS_P55_CHI_PROPS]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`ns_p55_psic`; `a:num->real`; `\j. h + ns_p55_lam h j`; `ns_p55_GA h Us`;
                 `n:num`; `w:real^3`] NS_P55_CSUM_FINITE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NS_P55_PSIC_PROPS]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DROP_VSUM; o_DEF; DROP_CMUL; ns_p55_GV; ns_p55_GA; ns_p55_V0Xm; ns_p55_avgm;
              LIFT_DROP; VECTOR_2] THEN
  REWRITE_TAC[GSYM SUM_SUB_NUMSEG] THEN
  MATCH_MP_TAC(REAL_ARITH `p * a = e /\ p * s = t ==> p * (a + s) = e + t`) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`(w:real^3)$1`; `(w:real^3)$2`; `ns_p55_lam h 0`; `h:real`; `&1`;
                  `ns_p55_V0X h 0 ((Us:num->real^2->real^1) 0) ((w:real^3)$2) (w$3)`]
           NS_P55_TERM_RV) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NS_P55_LAM_0; REAL_ADD_RID];
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`(w:real^3)$1`; `(w:real^3)$2`; `ns_p55_lam h j`; `h:real`;
                  `ns_p55_chi((a:num->real) j * (w:real^3)$1)`;
                  `ns_p55_V0X h j ((Us:num->real^2->real^1) j) ((w:real^3)$2) (w$3)`]
           NS_P55_TERM_RV) THEN
    MP_TAC(SPECL [`h:real`; `(w:real^3)$1`; `(w:real^3)$2`; `ns_p55_lam h j`; `h:real`;
                  `ns_p55_dchi((a:num->real) j * (w:real^3)$1)`; `(a:num->real) j`;
                  `(w:real^3)$3`; `ns_Lh h ((w:real^3)$3)`;
                  `ns_avg ((Us:num->real^2->real^1) j) ((w:real^3)$2) (w$3)`] NS_P55_TERM_RA) THEN
    ASM_REWRITE_TAC[ns_p55_psic] THEN REAL_ARITH_TAC]);;

let NS_P55_ID_STH = prove
 (`!h (a:num->real) (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (w:real^3).
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     &0 < w$1 /\ &0 <= w$2 /\ abs(w$3) < &1
     ==> w$1 rpow (&1 + h) * drop(ns_p55_ThB h a Fs Us (ns_sim_point h w)) -
         ns_p55_Tth h Fs Us 0 (w$2) (w$3) =
         drop(ns_p55_csum ns_p55_chi a (ns_p55_lam h) (ns_p55_Tthm h Fs Us) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->real`; `(w:real^3)$1`] NS_P55_INDEX_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `ns_qq h (ns_sim_point h w) = (w:real^3)$1 /\ ns_XX h (ns_sim_point h w) = w$2 /\
                ns_eta h (ns_sim_point h w) = w$3` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_P55_SIM_QQ; NS_P55_SIM_XX; NS_P55_SIM_ETA]; ALL_TAC] THEN
  REWRITE_TAC[ns_p55_ThB] THEN
  MP_TAC(ISPECL [`h:real`; `a:num->real`; `ns_p55_Sth h Fs Us`; `n:num`; `ns_sim_point h w`]
         NS_P55_CUTSUM_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ns_p55_chi`; `a:num->real`; `ns_p55_lam h`; `ns_p55_Tthm h Fs Us`; `n:num`;
                 `w:real^3`] NS_P55_CSUM_FINITE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NS_P55_CHI_PROPS]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[ns_p55_Sth; DROP_ADD; DROP_VSUM; o_DEF; DROP_CMUL; LIFT_DROP; ns_p55_Tthm;
                  VECTOR_2] THEN
  MATCH_MP_TAC(REAL_ARITH `p * a = e /\ p * s = t ==> p * (a + s) - e = t`) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`h:real`; `(w:real^3)$1`; `ns_p55_lam h 0`; `&1`;
                  `ns_p55_Tth h Fs Us 0 ((w:real^3)$2) (w$3)`] NS_P55_TERM_S) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NS_P55_LAM_0; RPOW_0; REAL_MUL_LID];
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_P55_TERM_S]]);;

let NS_P55_ID_SZ = prove
 (`!h (a:num->real) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) (w:real^3).
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     &0 < w$1 /\ &0 <= w$2 /\ abs(w$3) < &1
     ==> w$1 rpow (&1 + h) * drop(ns_p55_TzB h a Us Ps (ns_sim_point h w)) -
         ns_p55_Tz h Us Ps 0 (w$2) (w$3) =
         drop(ns_p55_csum ns_p55_chi a (ns_p55_lam h) (ns_p55_Tzm h Us Ps) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->real`; `(w:real^3)$1`] NS_P55_INDEX_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `ns_qq h (ns_sim_point h w) = (w:real^3)$1 /\ ns_XX h (ns_sim_point h w) = w$2 /\
                ns_eta h (ns_sim_point h w) = w$3` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_P55_SIM_QQ; NS_P55_SIM_XX; NS_P55_SIM_ETA]; ALL_TAC] THEN
  REWRITE_TAC[ns_p55_TzB] THEN
  MP_TAC(ISPECL [`h:real`; `a:num->real`; `ns_p55_Sz h Us Ps`; `n:num`; `ns_sim_point h w`]
         NS_P55_CUTSUM_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ns_p55_chi`; `a:num->real`; `ns_p55_lam h`; `ns_p55_Tzm h Us Ps`; `n:num`;
                 `w:real^3`] NS_P55_CSUM_FINITE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NS_P55_CHI_PROPS]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[ns_p55_Sz; DROP_ADD; DROP_VSUM; o_DEF; DROP_CMUL; LIFT_DROP; ns_p55_Tzm;
                  VECTOR_2] THEN
  MATCH_MP_TAC(REAL_ARITH `p * a = e /\ p * s = t ==> p * (a + s) - e = t`) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`h:real`; `(w:real^3)$1`; `ns_p55_lam h 0`; `&1`;
                  `ns_p55_Tz h Us Ps 0 ((w:real^3)$2) (w$3)`] NS_P55_TERM_S) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NS_P55_LAM_0; RPOW_0; REAL_MUL_LID];
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_P55_TERM_S]]);;

(* ========================================================================= *)
(* Fragment f14 (assembly): tools for the normalized estimates: the cutoff  *)
(* sum bound with unit weight on the rectangles, smoothness of the sums,    *)
(* transfer of iterated partials through the chart identities, the joint   *)
(* schedule of several scale conditions, and the order-n profile families. *)
(* ========================================================================= *)

let NS_P55_LAM_MONO = prove
 (`!h. &0 < h
       ==> (!j. 1 <= j ==> ns_p55_lam h 1 <= ns_p55_lam h j) /\
           (!j. 2 <= j ==> ns_p55_lam h 1 < ns_p55_lam h j) /\
           (!j. 1 <= j ==> h + ns_p55_lam h 1 <= h + ns_p55_lam h j) /\
           (!j. 2 <= j ==> h + ns_p55_lam h 1 < h + ns_p55_lam h j)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(!j. 1 <= j ==> ns_p55_lam h 1 <= ns_p55_lam h j) /\
                (!j. 2 <= j ==> ns_p55_lam h 1 < ns_p55_lam h j)`
  (fun th -> STRIP_ASSUME_TAC th THEN ASM_SIMP_TAC[REAL_LE_LADD; REAL_LT_LADD]) THEN
  REWRITE_TAC[ns_p55_lam] THEN CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THENL
   [SUBGOAL_THEN `&0 <= (&2 * h) * (&j - &1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `1 <= j` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    SUBGOAL_THEN `&0 < (&2 * h) * (&j - &1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `2 <= j` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

let NS_P55_ONE_SMOOTH = prove
 (`smooth_map_on (:real^1) (lift o (\x:real. &1) o drop)`,
  SUBGOAL_THEN `lift o (\x:real. &1) o drop = (\x:real^1. lift(&1))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; REWRITE_TAC[SMOOTH_MAP_ON_CONST]]);;

(* Two scale conditions, each holding above its own lower bound, hold      *)
(* together above the pointwise maximum.                                    *)
let NS_P55_SCHEDULE_AND = prove
 (`!P Q:(num->real)->bool.
     (?b1:num->real. (!j. &0 < b1 j) /\
                     !a. (!j. b1 j <= a j) /\ (!j. &2 * a j <= a (SUC j)) ==> P a) /\
     (?b2:num->real. (!j. &0 < b2 j) /\
                     !a. (!j. b2 j <= a j) /\ (!j. &2 * a j <= a (SUC j)) ==> Q a)
     ==> ?b:num->real. (!j. &0 < b j) /\
                       !a. (!j. b j <= a j) /\ (!j. &2 * a j <= a (SUC j)) ==> P a /\ Q a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `b1:num->real` STRIP_ASSUME_TAC)
                             (X_CHOOSE_THEN `b2:num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\j. max ((b1:num->real) j) ((b2:num->real) j)` THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN
    MP_TAC(SPEC `j:num` (ASSUME `!j. &0 < (b1:num->real) j`)) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `a:num->real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!j. (b1:num->real) j <= (a:num->real) j) /\ (!j. (b2:num->real) j <= a j)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `j:num` THEN
    UNDISCH_TAC `!j. max ((b1:num->real) j) ((b2:num->real) j) <= (a:num->real) j` THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[]]);;

(* The chart cutoff sum bound with unit weight on the rectangles.            *)
let NS_P55_CSUM_BOUND1 = prove
 (`!(psi:real->real) (gam:num->real) (G:num->real^2->real^1).
     smooth_map_on (:real^1) (lift o psi o drop) /\
     (!x y. x < &1 / &2 /\ y < &1 / &2 ==> psi x = psi y) /\
     (!x. &1 <= x ==> psi x = &0) /\
     (!j. 1 <= j ==> gam 1 <= gam j) /\ (!j. 2 <= j ==> gam 1 < gam j) /\
     (!j. 1 <= j ==> smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (G j)) /\
     (!j k l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 2) l
              ==> ?C. !x. x IN ns_p55_rect k ==> norm(iterated_partial l (G j) x) <= C)
     ==> ?b. (!j. &0 < b j) /\
             !a. (!j. b j <= a j) /\ (!j. &2 * a j <= a (SUC j))
                 ==> !Xlo Xhi l. &0 < Xlo /\ ALL (\i. 1 <= i /\ i <= 3) l
                     ==> ?C. !w:real^3.
                               &0 < w$1 /\ w$1 <= &1 /\ Xlo <= w$2 /\ w$2 <= Xhi /\
                               abs(w$3) < &1
                               ==> norm(iterated_partial l (ns_p55_csum psi a gam G) w)
                                   <= C * w$1 rpow (gam 1 - &(ns_qcount l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`psi:real->real`; `gam:num->real`; `ns_p55_pos (G:num->real^2->real^1)`;
                 `{x:real^2 | &0 < x$1 /\ abs(x$2) < &1}`; `ns_p55_rect`;
                 `\(l:num list) (x:real^2). &1`] NS_P55_CSUM_BOUND) THEN
  REWRITE_TAC[NS_P55_CSUM_POS; REAL_MUL_RID; REAL_POS] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_P55_OPEN_STRIP2] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[ns_p55_pos] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[NS_P55_RECT_FACTS];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ns_p55_pos (G:num->real^2->real^1) j = G j` SUBST1_TAC THENL
       [REWRITE_TAC[ns_p55_pos] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:num->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:num->real` THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`Xlo:real`; `Xhi:real`; `l:num list`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Xlo:real`; `Xhi:real`] NS_P55_RECT_COVER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:num->real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`k:num`; `l:num list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN EXISTS_TAC `C:real` THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[VECTOR_2]);;

(* Smoothness of a chart cutoff sum whose entries j >= 1 are smooth.          *)
let NS_P55_CSUM_SMOOTH1 = prove
 (`!(psi:real->real) (a:num->real) gam (G:num->real^2->real^1).
     smooth_map_on (:real^1) (lift o psi o drop) /\ (!x. &1 <= x ==> psi x = &0) /\
     (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     (!j. 1 <= j ==> smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (G j))
     ==> smooth_map_on {w:real^3 | &0 < w$1 /\
                                   vector[w$2; w$3] IN {x:real^2 | &0 < x$1 /\ abs(x$2) < &1}}
                       (ns_p55_csum psi a gam G)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM NS_P55_CSUM_POS] THEN
  MATCH_MP_TAC NS_P55_CSUM_SMOOTH THEN ASM_REWRITE_TAC[NS_P55_OPEN_STRIP2] THEN
  GEN_TAC THEN REWRITE_TAC[ns_p55_pos] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let NS_P55_ITERATED_PARTIAL_CMUL = prove
 (`!l s c (f:real^M->real^N).
      open s /\ smooth_map_on s f
      ==> !x. x IN s ==> iterated_partial l (\x. c % f x) x = c % iterated_partial l f x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  MAP_EVERY X_GEN_TAC [`s:real^M->bool`; `c:real`; `f:real^M->real^N`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h (\y. c % iterated_partial t (f:real^M->real^N) y) (x:real^M)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s:real^M->bool`; `c:real`; `f:real^M->real^N`]) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

(* Transfer of iterated partials through identities on X > 0.                *)
let NS_P55_TRANSFER = prove
 (`!(f:real^3->real) (g:real^3->real^1) l w.
     (!w. &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1 ==> f w = drop(g w)) /\
     &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1
     ==> abs(drop(iterated_partial l (\w. lift(f w)) w)) = norm(iterated_partial l g w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NORM_1] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
  EXISTS_TAC `{w:real^3 | &0 < w$1 /\
                          vector[w$2; w$3] IN {x:real^2 | &0 < x$1 /\ abs(x$2) < &1}}` THEN
  SIMP_TAC[NS_P55_OPEN_SEP; NS_P55_OPEN_STRIP2] THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_P55_TRANSFER2 = prove
 (`!(f:real^3->real) (g1:real^3->real^1) (g2:real^3->real^1) (g0:real^3->real^1) c l w.
     smooth_map_on {w:real^3 | &0 < w$1 /\
                               vector[w$2; w$3] IN {x:real^2 | &0 < x$1 /\ abs(x$2) < &1}} g0 /\
     smooth_map_on {w:real^3 | &0 < w$1 /\
                               vector[w$2; w$3] IN {x:real^2 | &0 < x$1 /\ abs(x$2) < &1}} g1 /\
     smooth_map_on {w:real^3 | &0 < w$1 /\
                               vector[w$2; w$3] IN {x:real^2 | &0 < x$1 /\ abs(x$2) < &1}} g2 /\
     (!w. &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1
          ==> f w = c * drop(g0 w) + (drop(g1 w) - drop(g2 w))) /\
     &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1
     ==> abs(drop(iterated_partial l (\w. lift(f w)) w)) <=
         abs c * norm(iterated_partial l g0 w) + norm(iterated_partial l g1 w) +
         norm(iterated_partial l g2 w)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `O = {w:real^3 | &0 < w$1 /\
                              vector[w$2; w$3] IN {x:real^2 | &0 < x$1 /\ abs(x$2) < &1}}` THEN
  SUBGOAL_THEN `open (O:real^3->bool) /\ (w:real^3) IN O` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN SIMP_TAC[NS_P55_OPEN_SEP; NS_P55_OPEN_STRIP2] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM NORM_1] THEN
  SUBGOAL_THEN `iterated_partial l (\w. lift((f:real^3->real) w)) w =
                iterated_partial l (\w. c % (g0:real^3->real^1) w + (g1 w - g2 w)) w`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `O:real^3->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[LIFT_ADD; LIFT_SUB; LIFT_CMUL; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on O (\w. c % (g0:real^3->real^1) w) /\
                smooth_map_on O (\w. (g1:real^3->real^1) w - g2 w)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `O:real^3->bool`; `\w. c % (g0:real^3->real^1) w`;
                 `\w. (g1:real^3->real^1) w - g2 w`] NS_JET_ITERATED_PARTIAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:real^3`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `O:real^3->bool`; `g1:real^3->real^1`; `g2:real^3->real^1`]
         TEXT_ITERATED_PARTIAL_SUB_OPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:real^3`) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `iterated_partial l (\w. c % (g0:real^3->real^1) w) w =
                c % iterated_partial l g0 w` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `O:real^3->bool`; `c:real`; `g0:real^3->real^1`]
           NS_P55_ITERATED_PARTIAL_CMUL) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[NORM_MUL] THEN
    MP_TAC(ISPECL [`c % iterated_partial l (g0:real^3->real^1) w`;
                   `iterated_partial l (g1:real^3->real^1) w - iterated_partial l g2 w`]
           NORM_TRIANGLE) THEN
    MP_TAC(ISPECL [`iterated_partial l (g1:real^3->real^1) w`;
                   `--(iterated_partial l (g2:real^3->real^1) w)`] NORM_TRIANGLE) THEN
    REWRITE_TAC[NORM_MUL; NORM_NEG; GSYM VECTOR_SUB] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f15 (assembly): the normalized chart estimates (5.42) of the    *)
(* realized velocity (Prop 5.5 Step 3), each for all scale schedules above  *)
(* a lower bound.                                                            *)
(* ========================================================================= *)

let NS_P55_SEQ_FAMILIES = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1)
    (Pin:num->real^2->real^1) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n)
     ==> (!j. 1 <= j
              ==> smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (ns_p55_GE Fs j)) /\
         (!j k l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 2) l
                  ==> ?C. !x. x IN ns_p55_rect k
                              ==> norm(iterated_partial l (ns_p55_GE Fs j) x) <= C) /\
         (!j. 1 <= j ==> smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (Us j)) /\
         (!j k l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 2) l
                  ==> ?C. !x. x IN ns_p55_rect k ==> norm(iterated_partial l (Us j) x) <= C) /\
         (!j. 1 <= j
              ==> smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (ns_p55_GV h Us j)) /\
         (!j k l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 2) l
                  ==> ?C. !x. x IN ns_p55_rect k
                              ==> norm(iterated_partial l (ns_p55_GV h Us j) x) <= C) /\
         (!j. 1 <= j
              ==> smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (ns_p55_GA h Us j)) /\
         (!j k l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 2) l
                  ==> ?C. !x. x IN ns_p55_rect k
                              ==> norm(iterated_partial l (ns_p55_GA h Us j) x) <= C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC) THEN
  SUBGOAL_THEN
   `!j. 1 <= j
        ==> (smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (ns_p55_GE Fs j) /\
             !k l. ALL (\i. 1 <= i /\ i <= 2) l
                   ==> ?C. !x. x IN ns_p55_rect k
                               ==> norm(iterated_partial l (ns_p55_GE Fs j) x) <= C) /\
            (smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (Us j) /\
             !k l. ALL (\i. 1 <= i /\ i <= 2) l
                   ==> ?C. !x. x IN ns_p55_rect k ==> norm(iterated_partial l (Us j) x) <= C) /\
            (smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (ns_p55_GV h Us j) /\
             !k l. ALL (\i. 1 <= i /\ i <= 2) l
                   ==> ?C. !x. x IN ns_p55_rect k
                               ==> norm(iterated_partial l (ns_p55_GV h Us j) x) <= C) /\
            (smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (ns_p55_GA h Us j) /\
             !k l. ALL (\i. 1 <= i /\ i <= 2) l
                   ==> ?C. !x. x IN ns_p55_rect k
                               ==> norm(iterated_partial l (ns_p55_GA h Us j) x) <= C)`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC NS_P55_FAMILIES_FINAL THEN
    MAP_EVERY EXISTS_TAC [`p2:real`; `Xm:real`; `Xp:real`; `Fi:num->real^2->real^1`;
                          `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                          `Ps:num->real^2->real^1`] THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    MESON_TAC[]]);;

(* (5.42), azimuthal component: q^(1/2+h) u_theta - E.                       *)
let NS_P55_BOUND_TH = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1)
    (Pin:num->real^2->real^1) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     Fs 0 = Fp /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n) /\
     (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n)) /\
     (!n (z:real^(3,1)finite_sum).
         drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z)
     ==> ?b. (!j. &0 < b j) /\
             !a. (!j. b j <= a j) /\ (!j. &2 * a j <= a (SUC j))
                 ==> !Xlo Xhi l. &0 < Xlo /\ ALL (\i. 1 <= i /\ i <= 3) l
                       ==> ?C. !w:real^3.
                                 &0 < w$1 /\ w$1 <= &1 /\ Xlo <= w$2 /\ w$2 <= Xhi /\
                                 abs(w$3) < &1
                                 ==> abs(drop(iterated_partial l
                                        (\w. lift(w$1 rpow (&1 / &2 + h) *
                                                  (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) +
                                                   ns_p55_BB h a Fs (ns_sim_point h w))$2 -
                                                  ns_profE Fp (w$2) (w$3))) w))
                                     <= C * w$1 rpow (&2 * h - &(ns_qcount l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC) THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_P55_SEQ_FAMILIES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_P55_LAM_MONO) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(Fs:num->real^2->real^1) 0 = Fp` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`ns_p55_chi`; `ns_p55_lam h`; `ns_p55_GE (Fs:num->real^2->real^1)`]
         NS_P55_CSUM_BOUND1) THEN
  ASM_REWRITE_TAC[NS_P55_CHI_PROPS] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:num->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:num->real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. &0 < (a:num->real) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LTE_TRANS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:num->real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`Xlo:real`; `Xhi:real`; `l:num list`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `w:real^3` THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\w:real^3. w$1 rpow (&1 / &2 + h) *
                     (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) +
                      ns_p55_BB h a Fs (ns_sim_point h w))$2 -
                     ns_profE ((Fs:num->real^2->real^1) 0) (w$2) (w$3)`;
                 `ns_p55_csum ns_p55_chi a (ns_p55_lam h) (ns_p55_GE (Fs:num->real^2->real^1))`;
                 `l:num list`; `w:real^3`] NS_P55_TRANSFER)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55_ID_TH THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `ns_p55_lam h 1 = &2 * h` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[ns_p55_lam] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* (5.42), axial component: q^(1/2+h) u_z - U.                               *)
let NS_P55_BOUND_Z = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1)
    (Pin:num->real^2->real^1) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     Us 0 = U /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n) /\
     (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n)) /\
     (!n (z:real^(3,1)finite_sum).
         drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z)
     ==> ?b. (!j. &0 < b j) /\
             !a. (!j. b j <= a j) /\ (!j. &2 * a j <= a (SUC j))
                 ==> !Xlo Xhi l. &0 < Xlo /\ ALL (\i. 1 <= i /\ i <= 3) l
                       ==> ?C. !w:real^3.
                                 &0 < w$1 /\ w$1 <= &1 /\ Xlo <= w$2 /\ w$2 <= Xhi /\
                                 abs(w$3) < &1
                                 ==> abs(drop(iterated_partial l
                                        (\w. lift(w$1 rpow (&1 / &2 + h) *
                                                  (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) +
                                                   ns_p55_BB h a Fs (ns_sim_point h w))$3 -
                                                  ns_pv U (w$2) (w$3))) w))
                                     <= C * w$1 rpow (&2 * h - &(ns_qcount l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC) THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_P55_SEQ_FAMILIES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_P55_LAM_MONO) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(Us:num->real^2->real^1) 0 = U` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`ns_p55_chi`; `ns_p55_lam h`; `Us:num->real^2->real^1`]
         NS_P55_CSUM_BOUND1) THEN
  ASM_REWRITE_TAC[NS_P55_CHI_PROPS] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:num->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:num->real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. &0 < (a:num->real) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LTE_TRANS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:num->real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`Xlo:real`; `Xhi:real`; `l:num list`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `w:real^3` THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\w:real^3. w$1 rpow (&1 / &2 + h) *
                     (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) +
                      ns_p55_BB h a Fs (ns_sim_point h w))$3 -
                     ns_pv ((Us:num->real^2->real^1) 0) (w$2) (w$3)`;
                 `ns_p55_csum ns_p55_chi a (ns_p55_lam h) (Us:num->real^2->real^1)`;
                 `l:num list`; `w:real^3`] NS_P55_TRANSFER)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55_ID_Z THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `ns_p55_lam h 1 = &2 * h` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[ns_p55_lam] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_P55_ABS_MUL_LE = prove
 (`!c s t. &0 <= s /\ s <= t ==> c * s <= abs c * t`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `abs c * s` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

let NS_P55_BOUND_ARITH = prove
 (`!x D t N C0. &0 <= t /\ &0 <= N /\ N <= C0 /\ x <= D * t * N ==> x <= (abs D * C0) * t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `D * t * N <= abs D * t * N` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs D * t * N <= abs D * t * C0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs D * t * C0 = (abs D * C0) * t` ASSUME_TAC THENL
   [REAL_ARITH_TAC; ASM_MESON_TAC[REAL_LE_TRANS]]);;

(* (5.42), radial component normalized by q^(1/2): q^(1/2) u_r - V0 / R.     *)
let NS_P55_BOUND_R = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1)
    (Pin:num->real^2->real^1) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     Us 0 = U /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n) /\
     (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n)) /\
     (!n (z:real^(3,1)finite_sum).
         drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z)
     ==> ?b. (!j. &0 < b j) /\
             !a. (!j. b j <= a j) /\ (!j. &2 * a j <= a (SUC j))
                 ==> !Xlo Xhi l. &0 < Xlo /\ ALL (\i. 1 <= i /\ i <= 3) l
                       ==> ?C. !w:real^3.
                                 &0 < w$1 /\ w$1 <= &1 /\ Xlo <= w$2 /\ w$2 <= Xhi /\
                                 abs(w$3) < &1
                                 ==> abs(drop(iterated_partial l
                                        (\w. lift(w$1 rpow (&1 / &2) *
                                                  (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) +
                                                   ns_p55_BB h a Fs (ns_sim_point h w))$1 -
                                                  ns_profV0X h U (w$2) (w$3) * w$2 /
                                                  sqrt(&2 * w$2))) w))
                                     <= C * w$1 rpow (&2 * h - &(ns_qcount l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC) THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_P55_SEQ_FAMILIES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_P55_LAM_MONO) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(Us:num->real^2->real^1) 0 = U` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`ns_p55_chi`; `ns_p55_lam h`; `ns_p55_GV h (Us:num->real^2->real^1)`]
         NS_P55_CSUM_BOUND1) THEN
  ASM_REWRITE_TAC[NS_P55_CHI_PROPS] THEN DISCH_THEN(LABEL_TAC "c1") THEN
  MP_TAC(ISPECL [`ns_p55_psic`; `ns_p55_lam h`; `ns_p55_GA h (Us:num->real^2->real^1)`]
         NS_P55_CSUM_BOUND1) THEN
  ASM_REWRITE_TAC[NS_P55_PSIC_PROPS] THEN DISCH_THEN(LABEL_TAC "c2") THEN
  USE_THEN "c1" (fun th1 -> USE_THEN "c2" (fun th2 ->
    MP_TAC(BETA_RULE(MATCH_MP NS_P55_SCHEDULE_AND (CONJ th1 th2))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:num->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:num->real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. &0 < (a:num->real) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LTE_TRANS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:num->real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1") (LABEL_TAC "d2")) THEN
  MAP_EVERY X_GEN_TAC [`Xlo:real`; `Xhi:real`; `l:num list`] THEN STRIP_TAC THEN
  REMOVE_THEN "d1" (MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C1:real` (LABEL_TAC "e1")) THEN
  REMOVE_THEN "d2" (MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C2:real` (LABEL_TAC "e2")) THEN
  EXISTS_TAC `C1 + C2:real` THEN X_GEN_TAC `w:real^3` THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\w:real^3. w$1 rpow (&1 / &2) *
                (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) +
                 ns_p55_BB h a Fs (ns_sim_point h w))$1 -
                ns_profV0X h ((Us:num->real^2->real^1) 0) (w$2) (w$3) * w$2 / sqrt(&2 * w$2)`;
    `ns_p55_csum ns_p55_chi a (ns_p55_lam h) (ns_p55_GV h (Us:num->real^2->real^1))`;
    `ns_p55_csum ns_p55_psic a (ns_p55_lam h) (ns_p55_GA h (Us:num->real^2->real^1))`;
    `\w:real^3. vec 0:real^1`; `&0`; `l:num list`; `w:real^3`] NS_P55_TRANSFER2)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55_CSUM_SMOOTH1 THEN ASM_REWRITE_TAC[NS_P55_CHI_PROPS];
      MATCH_MP_TAC NS_P55_CSUM_SMOOTH1 THEN ASM_REWRITE_TAC[NS_P55_PSIC_PROPS];
      REPEAT STRIP_TAC THEN REWRITE_TAC[DROP_VEC; REAL_MUL_LZERO; REAL_ADD_LID] THEN
      MATCH_MP_TAC NS_P55_ID_R THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55_lam h 1 = &2 * h` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[ns_p55_lam] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "e1" (MP_TAC o SPEC `w:real^3`) THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "e2" (MP_TAC o SPEC `w:real^3`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ABS_0; REAL_MUL_LZERO; REAL_ADD_LID] THEN REAL_ARITH_TAC);;

(* (5.42), radial component: q^(1/2+h) u_r = O(q^h).                         *)
let NS_P55_BOUND_R4 = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1)
    (Pin:num->real^2->real^1) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     Us 0 = U /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n) /\
     (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n)) /\
     (!n (z:real^(3,1)finite_sum).
         drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z)
     ==> ?b. (!j. &0 < b j) /\
             !a. (!j. b j <= a j) /\ (!j. &2 * a j <= a (SUC j))
                 ==> !Xlo Xhi l. &0 < Xlo /\ ALL (\i. 1 <= i /\ i <= 3) l
                       ==> ?C. !w:real^3.
                                 &0 < w$1 /\ w$1 <= &1 /\ Xlo <= w$2 /\ w$2 <= Xhi /\
                                 abs(w$3) < &1
                                 ==> abs(drop(iterated_partial l
                                        (\w. lift(w$1 rpow (&1 / &2 + h) *
                                                  (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) +
                                                   ns_p55_BB h a Fs (ns_sim_point h w))$1)) w))
                                     <= C * w$1 rpow (h - &(ns_qcount l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC) THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_P55_SEQ_FAMILIES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_P55_LAM_MONO) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55_GV0_PROPS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g0")) THEN
  MP_TAC(ISPECL [`ns_p55_chi`; `\j. h + ns_p55_lam h j`; `ns_p55_GV h (Us:num->real^2->real^1)`]
         NS_P55_CSUM_BOUND1) THEN
  ASM_REWRITE_TAC[NS_P55_CHI_PROPS] THEN DISCH_THEN(LABEL_TAC "c1") THEN
  MP_TAC(ISPECL [`ns_p55_psic`; `\j. h + ns_p55_lam h j`; `ns_p55_GA h (Us:num->real^2->real^1)`]
         NS_P55_CSUM_BOUND1) THEN
  ASM_REWRITE_TAC[NS_P55_PSIC_PROPS] THEN DISCH_THEN(LABEL_TAC "c2") THEN
  MP_TAC(BETA_RULE(ISPECL [`\x:real. &1`; `h:real`; `ns_p55_GV h (Us:num->real^2->real^1) 0`;
                           `{x:real^2 | &0 < x$1 /\ abs(x$2) < &1}`] NS_P55_TERM_BOUND)) THEN
  ASM_REWRITE_TAC[NS_P55_ONE_SMOOTH; NS_P55_OPEN_STRIP2] THEN DISCH_THEN(LABEL_TAC "t0") THEN
  USE_THEN "c1" (fun th1 -> USE_THEN "c2" (fun th2 ->
    MP_TAC(BETA_RULE(MATCH_MP NS_P55_SCHEDULE_AND (CONJ th1 th2))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:num->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:num->real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. &0 < (a:num->real) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LTE_TRANS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:num->real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1") (LABEL_TAC "d2")) THEN
  MAP_EVERY X_GEN_TAC [`Xlo:real`; `Xhi:real`; `l:num list`] THEN STRIP_TAC THEN
  REMOVE_THEN "d1" (MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C1:real` (LABEL_TAC "e1")) THEN
  REMOVE_THEN "d2" (MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C2:real` (LABEL_TAC "e2")) THEN
  REMOVE_THEN "t0" (MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:real` (LABEL_TAC "t1")) THEN
  MP_TAC(SPECL [`Xlo:real`; `Xhi:real`] NS_P55_RECT_COVER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (LABEL_TAC "k")) THEN
  REMOVE_THEN "g0" (MP_TAC o SPECL [`k:num`; `ns_p55_shift l`]) THEN
  ASM_SIMP_TAC[NS_P55_SHIFT_ALL] THEN DISCH_THEN(X_CHOOSE_THEN `C0:real` (LABEL_TAC "g1")) THEN
  EXISTS_TAC `abs D * C0 + abs C1 + abs C2` THEN X_GEN_TAC `w:real^3` THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\w:real^3. w$1 rpow (&1 / &2 + h) *
                (ns_curl (ns_p55_AB h a Us) (ns_sim_point h w) +
                 ns_p55_BB h a Fs (ns_sim_point h w))$1`;
    `ns_p55_csum ns_p55_chi a (\j. h + ns_p55_lam h j) (ns_p55_GV h (Us:num->real^2->real^1))`;
    `ns_p55_csum ns_p55_psic a (\j. h + ns_p55_lam h j) (ns_p55_GA h (Us:num->real^2->real^1))`;
    `\w:real^3. (&1 * w$1 rpow h) % ns_p55_GV h (Us:num->real^2->real^1) 0 (vector[w$2; w$3])`;
    `&1`; `l:num list`; `w:real^3`] NS_P55_TRANSFER2)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL [`\x:real. &1`; `&0`; `h:real`;
                               `ns_p55_GV h (Us:num->real^2->real^1) 0`;
                               `{x:real^2 | &0 < x$1 /\ abs(x$2) < &1}`] NS_P55_SEP_TERM_SMOOTH)) THEN
      ASM_REWRITE_TAC[NS_P55_ONE_SMOOTH; NS_P55_OPEN_STRIP2];
      MATCH_MP_TAC NS_P55_CSUM_SMOOTH1 THEN ASM_REWRITE_TAC[NS_P55_CHI_PROPS];
      MATCH_MP_TAC NS_P55_CSUM_SMOOTH1 THEN ASM_REWRITE_TAC[NS_P55_PSIC_PROPS];
      X_GEN_TAC `v:real^3` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`h:real`; `a:num->real`; `Fs:num->real^2->real^1`;
                    `Us:num->real^2->real^1`; `v:real^3`] NS_P55_ID_R4) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; DROP_CMUL; REAL_MUL_LID];
      ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tr") THEN
  REMOVE_THEN "t1" (MP_TAC o SPEC `w:real^3`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "f0")] THEN
  REMOVE_THEN "g1" (MP_TAC o SPEC `vector[(w:real^3)$2; w$3]:real^2`) THEN
  ANTS_TAC THENL
   [REMOVE_THEN "k" MATCH_MP_TAC THEN ASM_REWRITE_TAC[VECTOR_2];
    DISCH_THEN(LABEL_TAC "fc")] THEN
  REMOVE_THEN "e1" (MP_TAC o SPEC `w:real^3`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "f1") THEN
  REMOVE_THEN "e2" (MP_TAC o SPEC `w:real^3`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "f2") THEN
  SUBGOAL_THEN
   `&0 <= (w:real^3)$1 rpow ((h + ns_p55_lam h 1) - &(ns_qcount l)) /\
    (w:real^3)$1 rpow ((h + ns_p55_lam h 1) - &(ns_qcount l)) <=
    (w:real^3)$1 rpow (h - &(ns_qcount l)) /\
    &0 <= (w:real^3)$1 rpow (h - &(ns_qcount l))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[ns_p55_lam] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`C1:real`; `(w:real^3)$1 rpow ((h + ns_p55_lam h 1) - &(ns_qcount l))`;
                 `(w:real^3)$1 rpow (h - &(ns_qcount l))`] NS_P55_ABS_MUL_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "b1") THEN
  MP_TAC(ISPECL [`C2:real`; `(w:real^3)$1 rpow ((h + ns_p55_lam h 1) - &(ns_qcount l))`;
                 `(w:real^3)$1 rpow (h - &(ns_qcount l))`] NS_P55_ABS_MUL_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "b2") THEN
  MP_TAC(ISPECL
   [`norm(iterated_partial l
      (\w:real^3. (&1 * w$1 rpow h) % ns_p55_GV h (Us:num->real^2->real^1) 0 (vector[w$2; w$3])) w)`;
    `D:real`; `(w:real^3)$1 rpow (h - &(ns_qcount l))`;
    `norm(iterated_partial (ns_p55_shift l) (ns_p55_GV h (Us:num->real^2->real^1) 0)
           (vector[(w:real^3)$2; w$3]))`; `C0:real`] NS_P55_BOUND_ARITH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "b0")] THEN
  REMOVE_THEN "tr" MP_TAC THEN REMOVE_THEN "b0" MP_TAC THEN
  REMOVE_THEN "f1" MP_TAC THEN REMOVE_THEN "f2" MP_TAC THEN
  REMOVE_THEN "b1" MP_TAC THEN REMOVE_THEN "b2" MP_TAC THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[REAL_ABS_1; REAL_MUL_LID] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f16 (assembly): the normalized stress estimate (5.43) of the    *)
(* realized stresses on the annulus Xa < X < Xb (Prop 5.5 Step 3), with the *)
(* weight |T0| delta^(-m) of (5.13).                                         *)
(* ========================================================================= *)

(* The weight |T0| |delta|^(-N l), delta = min(1, log(X/Xa), log(Xb/X)).     *)
let ns_p55_sweight = new_definition
 `ns_p55_sweight h Xa Xb (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
                 (N:(num)list->num) (l:num list) (x:real^2) =
    sqrt(ns_profT0th h Fp U (x$1) (x$2) pow 2 + ns_profT0z h Fp U Pi (x$1) (x$2) pow 2) *
    abs(min (&1) (min (log(x$1 / Xa)) (log(Xb / x$1)))) rpow (--(&(N l)))`;;

let NS_P55_SWEIGHT_POS = prove
 (`!h Xa Xb (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) N l x.
     &0 <= ns_p55_sweight h Xa Xb Fp U Pi N l x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55_sweight] THEN MATCH_MP_TAC REAL_LE_MUL THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN MATCH_MP_TAC REAL_LE_ADD THEN
    REWRITE_TAC[REAL_LE_POW_2];
    MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_ABS_POS]]);;

let NS_P55_DELTA_PROPS = prove
 (`!Xa Xb X. &0 < Xa /\ Xa < X /\ X < Xb
             ==> &0 < min (&1) (min (log(X / Xa)) (log(Xb / X))) /\
                 min (&1) (min (log(X / Xa)) (log(Xb / X))) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log(X / Xa) /\ &0 < log(Xb / X)` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LOG_POS_LT THENL
     [MP_TAC(SPECL [`&1`; `X:real`; `Xa:real`] REAL_LT_RDIV_EQ);
      MP_TAC(SPECL [`&1`; `Xb:real`; `X:real`] REAL_LT_RDIV_EQ)] THEN
    ANTS_TAC THEN TRY ASM_REAL_ARITH_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_P55_RPOW_NEG_GE1 = prove
 (`!d N. &0 < d /\ d <= &1 ==> &1 <= d rpow (--(&N))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `--(&N)`; `d:real`] RPOW_MONO_INV) THEN
  ASM_REWRITE_TAC[RPOW_0; REAL_NEG_LE0; REAL_POS]);;

(* The pointwise arithmetic of the weight on the annulus.                    *)
let NS_P55_SW_ARITH = prove
 (`!a b C s d N.
     &0 <= a /\ &0 <= b /\ &0 <= s /\ &0 < d /\ d <= &1
     ==> (a + b <= C * s * d rpow (--(&N))
          ==> a <= C * (s * abs d rpow (--(&N))) /\ b <= C * (s * abs d rpow (--(&N)))) /\
         (a + b <= C * s
          ==> a <= abs C * (s * abs d rpow (--(&N))) /\
              b <= abs C * (s * abs d rpow (--(&N))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs d = d` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`d:real`; `N:num`] NS_P55_RPOW_NEG_GE1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `C * s <= abs C * (s * d rpow (--(&N)))` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs C * s` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN CONJ_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_MUL_ASSOC]) THEN ASM_REAL_ARITH_TAC);;

(* Lemma 5.2's stress bounds with one weight for all orders j >= 1.          *)
let NS_P55_STRESS_WEIGHT_BOUNDS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) Xm Xp (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     (!n. 1 <= n ==> ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n)
     ==> ?N. (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 2) l
                    ==> ?C. !x:real^2. Xa < x$1 /\ x$1 < Xb /\ abs(x$2) < &1
                                ==> norm(iterated_partial l (ns_p55_Tthm h Fs Us j) x) <=
                                    C * ns_p55_sweight h Xa Xb Fp U Pi N l x) /\
             (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 2) l
                    ==> ?C. !x:real^2. Xa < x$1 /\ x$1 < Xb /\ abs(x$2) < &1
                                ==> norm(iterated_partial l (ns_p55_Tzm h Us Ps j) x) <=
                                    C * ns_p55_sweight h Xa Xb Fp U Pi N l x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `1`) THEN REWRITE_TAC[LE_REFL; ns_p55_fstress] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
             CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cf:(num)list->real` (X_CHOOSE_TAC `Nf:(num)list->num`)) THEN
  EXISTS_TAC `Nf:(num)list->num` THEN
  SUBGOAL_THEN
   `!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 2) l
          ==> ?C. !x:real^2. Xa < x$1 /\ x$1 < Xb /\ abs(x$2) < &1
                  ==> norm(iterated_partial l (ns_p55_Tthm h Fs Us j) x) <=
                      C * ns_p55_sweight h Xa Xb Fp U Pi Nf l x /\
                      norm(iterated_partial l (ns_p55_Tzm h Us Ps j) x) <=
                      C * ns_p55_sweight h Xa Xb Fp U Pi Nf l x`
  MP_TAC THENL
   [ALL_TAC; MESON_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `l:num list`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `j = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN EXISTS_TAC `(Cf:(num)list->real) l` THEN
    X_GEN_TAC `x:real^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o
      check (fun th -> can (find_term ((=) `Cf:(num)list->real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`(x:real^2)$1`; `(x:real^2)$2`]) THEN
    ASM_REWRITE_TAC[NS_P55_VEC2_ETA] THEN
    MP_TAC(SPECL [`Xa:real`; `Xb:real`; `(x:real^2)$1`] NS_P55_DELTA_PROPS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`norm(iterated_partial l (ns_p55_Tthm h Fs Us 1) (x:real^2))`;
      `norm(iterated_partial l (ns_p55_Tzm h Us Ps 1) (x:real^2))`;
      `(Cf:(num)list->real) l`;
      `sqrt(ns_profT0th h Fp U ((x:real^2)$1) (x$2) pow 2 +
            ns_profT0z h Fp U Pi ((x:real^2)$1) (x$2) pow 2)`;
      `min (&1) (min (log((x:real^2)$1 / Xa)) (log(Xb / x$1)))`;
      `(Nf:(num)list->num) l`] NS_P55_SW_ARITH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC SQRT_POS_LE THEN
      MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    REWRITE_TAC[ns_p55_sweight] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= j` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
    check (fun th -> can (find_term ((=) `ns_p55_fstress`)) (concl th))) THEN
  ASM_REWRITE_TAC[ns_p55_fstress] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `abs C` THEN X_GEN_TAC `x:real^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(x:real^2)$1`; `(x:real^2)$2`]) THEN
  ASM_REWRITE_TAC[NS_P55_VEC2_ETA] THEN
  MP_TAC(SPECL [`Xa:real`; `Xb:real`; `(x:real^2)$1`] NS_P55_DELTA_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`norm(iterated_partial l (ns_p55_Tthm h Fs Us j) (x:real^2))`;
    `norm(iterated_partial l (ns_p55_Tzm h Us Ps j) (x:real^2))`;
    `C:real`;
    `sqrt(ns_profT0th h Fp U ((x:real^2)$1) (x$2) pow 2 +
          ns_profT0z h Fp U Pi ((x:real^2)$1) (x$2) pow 2)`;
    `min (&1) (min (log((x:real^2)$1 / Xa)) (log(Xb / x$1)))`;
    `(Nf:(num)list->num) l`] NS_P55_SW_ARITH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC SQRT_POS_LE THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55_sweight] THEN MESON_TAC[]);;

(* The two stress cutoff sums, bounded with the weight on the annulus.       *)
let NS_P55_STRESS_CSUM = prove
 (`!h Xa Xb (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) (N:(num)list->num)
    (G:num->real^2->real^1).
     &0 < h /\ &0 < Xa /\
     (!j. 1 <= j ==> smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1} (G j)) /\
     (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 2) l
            ==> ?C. !x:real^2. Xa < x$1 /\ x$1 < Xb /\ abs(x$2) < &1
                        ==> norm(iterated_partial l (G j) x) <=
                            C * ns_p55_sweight h Xa Xb Fp U Pi N l x)
     ==> ?b. (!j. &0 < b j) /\
             !a. (!j. b j <= a j) /\ (!j. &2 * a j <= a (SUC j))
                 ==> !l. ALL (\i. 1 <= i /\ i <= 3) l
                         ==> ?C. !w:real^3.
                                   &0 < w$1 /\ w$1 <= &1 /\ Xa < w$2 /\ w$2 < Xb /\
                                   abs(w$3) < &1
                                   ==> norm(iterated_partial l
                                              (ns_p55_csum ns_p55_chi a (ns_p55_lam h) G) w)
                                       <= C * w$1 rpow (&2 * h - &(ns_qcount l)) *
                                          ns_p55_sweight h Xa Xb Fp U Pi N (ns_p55_shift l)
                                                         (vector[w$2; w$3])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_P55_LAM_MONO) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_p55_chi`; `ns_p55_lam h`; `ns_p55_pos (G:num->real^2->real^1)`;
                 `{x:real^2 | &0 < x$1 /\ abs(x$2) < &1}`;
                 `\k:num. {x:real^2 | Xa < x$1 /\ x$1 < Xb /\ abs(x$2) < &1}`;
                 `ns_p55_sweight h Xa Xb (Fp:real^2->real^1) U Pi N`] NS_P55_CSUM_BOUND) THEN
  REWRITE_TAC[NS_P55_CSUM_POS; NS_P55_SWEIGHT_POS] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_P55_OPEN_STRIP2; NS_P55_CHI_PROPS; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[ns_p55_pos] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ns_p55_pos (G:num->real^2->real^1) j = G j` SUBST1_TAC THENL
       [REWRITE_TAC[ns_p55_pos] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:num->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:num->real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:num->real`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_p55_lam h 1 = &2 * h` SUBST1_TAC THENL
   [REWRITE_TAC[ns_p55_lam] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN MESON_TAC[]);;

(* (5.43): the realized stresses against the leading stress T0.               *)
let NS_P55_BOUND_STRESS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) Xm Xp (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     (!n. 1 <= n ==> ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n) /\
     (!X eta. &0 < X /\ abs eta < &1
              ==> ns_p55_Tth h Fs Us 0 X eta = ns_profT0th h Fp U X eta /\
                  ns_p55_Tz h Us Ps 0 X eta = ns_profT0z h Fp U Pi X eta)
     ==> ?b. (!j. &0 < b j) /\
             !a. (!j. b j <= a j) /\ (!j. &2 * a j <= a (SUC j))
                 ==> !l. ALL (\i. 1 <= i /\ i <= 3) l
                         ==> ?C m. !w. &0 < w$1 /\ w$1 <= &1 /\ Xa < w$2 /\ w$2 < Xb /\
                                       abs(w$3) < &1
                                   ==> abs(drop(iterated_partial l
                                          (\w. lift(w$1 rpow (&1 + h) *
                                                    drop(ns_p55_ThB h a Fs Us (ns_sim_point h w)) -
                                                    ns_profT0th h Fp U (w$2) (w$3))) w)) +
                                       abs(drop(iterated_partial l
                                          (\w. lift(w$1 rpow (&1 + h) *
                                                    drop(ns_p55_TzB h a Us Ps (ns_sim_point h w)) -
                                                    ns_profT0z h Fp U Pi (w$2) (w$3))) w))
                                       <= C * w$1 rpow (&2 * h - &(ns_qcount l)) *
                                          sqrt(ns_profT0th h Fp U (w$2) (w$3) pow 2 +
                                               ns_profT0z h Fp U Pi (w$2) (w$3) pow 2) *
                                          min (&1) (min (log(w$2 / Xa)) (log(Xb / w$2)))
                                          rpow (--(&m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC) THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_P55_STRESS_WEIGHT_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:(num)list->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!j. 1 <= j ==> smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1}
                                  (ns_p55_Tthm h Fs Us j)) /\
    (!j. 1 <= j ==> smooth_map_on {x:real^2 | &0 < x$1 /\ abs(x$2) < &1}
                                  (ns_p55_Tzm h Us Ps j))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
      check (fun th -> can (find_term ((=) `ns_p55_fstress`)) (concl th))) THEN
    ASM_REWRITE_TAC[ns_p55_fstress] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pi:real^2->real^1`; `N:(num)list->num`; `ns_p55_Tthm h Fs Us`]
         NS_P55_STRESS_CSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "s1") THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pi:real^2->real^1`; `N:(num)list->num`; `ns_p55_Tzm h Us Ps`]
         NS_P55_STRESS_CSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "s2") THEN
  USE_THEN "s1" (fun th1 -> USE_THEN "s2" (fun th2 ->
    MP_TAC(BETA_RULE(MATCH_MP NS_P55_SCHEDULE_AND (CONJ th1 th2))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:num->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:num->real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. &0 < (a:num->real) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LTE_TRANS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:num->real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1") (LABEL_TAC "d2")) THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  REMOVE_THEN "d1" (MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (LABEL_TAC "e1")) THEN
  REMOVE_THEN "d2" (MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (LABEL_TAC "e2")) THEN
  MAP_EVERY EXISTS_TAC [`C1 + C2:real`; `(N:(num)list->num) (ns_p55_shift l)`] THEN
  X_GEN_TAC `w:real^3` THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\w:real^3. w$1 rpow (&1 + h) * drop(ns_p55_ThB h a Fs Us (ns_sim_point h w)) -
                ns_profT0th h Fp U (w$2) (w$3)`;
    `ns_p55_csum ns_p55_chi a (ns_p55_lam h) (ns_p55_Tthm h Fs Us)`;
    `l:num list`; `w:real^3`] NS_P55_TRANSFER)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `v:real^3` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`h:real`; `a:num->real`; `Fs:num->real^2->real^1`;
                    `Us:num->real^2->real^1`; `v:real^3`] NS_P55_ID_STH) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\w:real^3. w$1 rpow (&1 + h) * drop(ns_p55_TzB h a Us Ps (ns_sim_point h w)) -
                ns_profT0z h Fp U Pi (w$2) (w$3)`;
    `ns_p55_csum ns_p55_chi a (ns_p55_lam h) (ns_p55_Tzm h Us Ps)`;
    `l:num list`; `w:real^3`] NS_P55_TRANSFER)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `v:real^3` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`h:real`; `a:num->real`; `Us:num->real^2->real^1`;
                    `Ps:num->real^2->real^1`; `v:real^3`] NS_P55_ID_SZ) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "e1" (MP_TAC o SPEC `w:real^3`) THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "e2" (MP_TAC o SPEC `w:real^3`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_p55_sweight; VECTOR_2] THEN
  MP_TAC(SPECL [`Xa:real`; `Xb:real`; `(w:real^3)$2`] NS_P55_DELTA_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(min (&1) (min (log((w:real^3)$2 / Xa)) (log(Xb / w$2)))) =
                min (&1) (min (log(w$2 / Xa)) (log(Xb / w$2)))` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f17 (assembly): the exterior gauge of the vector potential:     *)
(* A_B = 0 for X >= Xb, from the construction ((5.27): A_n is a multiple of *)
(* the radial average F_n / X, which vanishes beyond Xp for n >= 1 by       *)
(* (5.12), and for n = 0 beyond Xv since M = X A_X(U) = 0 there, Theorem    *)
(* 4.6(v)).  No rebundling of the potential is needed.                       *)
(* ========================================================================= *)

let NS_P55_LP_STRIP = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> ?d0. &0 < d0 /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} Fp /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} U /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} Pi`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `d0:real` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[]);;

(* The radial average of the leading U vanishes beyond Xv.                    *)
let NS_P55_LP_AVG_ZERO = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta.
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     Xv <= X /\ abs eta < &1
     ==> ns_avg U X eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_STRIP) THEN
  SUBGOAL_THEN `ns_momM U X eta = &0` MP_TAC THENL
   [UNDISCH_TAC `ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi` THEN
    REWRITE_TAC[ns_leading_profiles] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `d0:real` NS_P55_STRIP_STAR) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}`; `Fp:real^2->real^1`;
                 `U:real^2->real^1`; `vector[X; eta]:real^2`] NS_MOMS_AVG) THEN
  ASM_REWRITE_TAC[NS_P55_OPEN_STRIP2] THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VECTOR_2] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[REAL_ENTIRE] THEN
  ASM_REAL_ARITH_TAC);;

let NS_P55_GAUGE = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) (a:num->real) Xm Xp (Fi:num->real^2->real^1)
    (Ui:num->real^2->real^1) (Pin:num->real^2->real^1) (Fs:num->real^2->real^1)
    (Us:num->real^2->real^1) (Ps:num->real^2->real^1) (z:real^(3,1)finite_sum).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     Us 0 = U /\ Xp < Xb /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n) /\
     drop(sndcart z) < &1 /\ Xb <= ns_XX h z
     ==> ns_p55_AB h a Us z = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC) THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_X_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55_AB] THEN
  SUBGOAL_THEN `ns_p55_cutsum h a (ns_p55_A h Us) z = vec 0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_P55_CUTSUM_ZERO THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`h:real`; `p2:real`; `Xm:real`; `Xp:real`; `Fi:num->real^2->real^1`;
                  `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                  `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                  `Ps:num->real^2->real^1`; `j:num`; `z:real^(3,1)finite_sum`]
           NS_P55_FINAL_XP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_ADD_RID; ns_p55_A] THEN
  MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                `ns_XX h z`; `ns_eta h z`] NS_P55_LP_AVG_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MUL_RZERO; VECTOR_MUL_LZERO]);;

(* ========================================================================= *)
(* Fragment f18 (assembly): the clauses of ns_base_field for the realized   *)
(* fields (smoothness, azimuthal B, stress supports, E_B beyond Xb,          *)
(* rotations, flatness of E_B and local bounds from Lemma 5.4).             *)
(* ========================================================================= *)

let NS_P55_REALIZED_EQS = prove
 (`!h (a:num->real) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1).
     ns_p55_AB h a Us = (\z. ns_p55_A h Us 0 z + ns_p55_cutsum h a (ns_p55_A h Us) z) /\
     ns_p55_BB h a Fs = (\z. ns_p55_B h Fs 0 z + ns_p55_cutsum h a (ns_p55_B h Fs) z) /\
     ns_p55_pB h a Ps = (\z. ns_p55_p h Ps 0 z + ns_p55_cutsum h a (ns_p55_p h Ps) z) /\
     ns_p55_ThB h a Fs Us =
       (\z. ns_p55_Sth h Fs Us 0 z + ns_p55_cutsum h a (ns_p55_Sth h Fs Us) z) /\
     ns_p55_TzB h a Us Ps =
       (\z. ns_p55_Sz h Us Ps 0 z + ns_p55_cutsum h a (ns_p55_Sz h Us Ps) z) /\
     ns_p55_EB h a Fs Us Ps =
       ns_p55_Fslow (ns_p55_AB h a Us) (ns_p55_BB h a Fs) (ns_p55_pB h a Ps)
                    (ns_p55_ThB h a Fs Us) (ns_p55_TzB h a Us Ps)`,
  REWRITE_TAC[FUN_EQ_THM; ns_p55_AB; ns_p55_BB; ns_p55_pB; ns_p55_ThB; ns_p55_TzB;
              ns_p55_EB]);;

let NS_P55_FIN_SMOOTH = prove
 (`!h (a:num->real) Xa (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\
     (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n) /\
          smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_B h Fs n) /\
          smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_p h Ps n) /\
          smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_Sth h Fs Us n) /\
          smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_Sz h Us Ps n)) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                   (ns_p55_cutsum h a (ns_p55_A h Us)) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                   (ns_p55_cutsum h a (ns_p55_B h Fs)) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                   (ns_p55_cutsum h a (ns_p55_p h Ps)) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                   (ns_p55_cutsum h a (ns_p55_Sth h Fs Us)) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                   (ns_p55_cutsum h a (ns_p55_Sz h Us Ps)) /\
     (!z. drop(sndcart z) < &1 /\ ns_XX h z < Xa
          ==> ns_p55_ThB h a Fs Us z = vec 0 /\ ns_p55_TzB h a Us Ps z = vec 0)
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_AB h a Us) /\
         smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_BB h a Fs) /\
         smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_pB h a Ps) /\
         smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_ThB h a Fs Us) /\
         smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_TzB h a Us Ps) /\
         smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                       (ns_p55_EB h a Fs Us Ps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_AB h a Us) /\
    smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_BB h a Fs) /\
    smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_pB h a Ps) /\
    smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_ThB h a Fs Us) /\
    smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_TzB h a Us Ps)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55_REALIZED_EQS] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[NS_QSCALE_OPEN_TIME; ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NS_P55_REALIZED_EQS] THEN
  MATCH_MP_TAC NS_P55_FSLOW_SMOOTH THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `Xa:real`] THEN ASM_REWRITE_TAC[]);;

let NS_P55_FIN_BB = prove
 (`!h (a:num->real) (Fs:num->real^2->real^1) d0 (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     &0 < d0 /\ smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} (Fs 0) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_B h Fs 0) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                   (ns_p55_cutsum h a (ns_p55_B h Fs)) /\
     (!z. drop(sndcart z) < &1 ==> ns_div (ns_p55_cutsum h a (ns_p55_B h Fs)) z = &0) /\
     drop(sndcart z) < &1
     ==> ns_p55_BB h a Fs z$3 = &0 /\
         fstcart z$1 * ns_p55_BB h a Fs z$1 + fstcart z$2 * ns_p55_BB h a Fs z$2 = &0 /\
         ns_div (ns_p55_BB h a Fs) z = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_QQ_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `a:num->real`; `Fs:num->real^2->real^1`; `z:real^(3,1)finite_sum`]
         NS_P55_CUTSUM_B_AZI) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Fs:num->real^2->real^1`; `0`; `z:real^(3,1)finite_sum`]
         NS_P55_B_AZI) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_p55_BB; VECTOR_ADD_COMPONENT] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_p55_BB; VECTOR_ADD_COMPONENT] THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o filter (fun th -> not(is_forall(concl th)))) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NS_P55_REALIZED_EQS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NS_P55_DIV_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[NS_QSCALE_OPEN_TIME; IN_ELIM_THM; ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[REAL_ADD_RID] THEN
  MATCH_MP_TAC NS_P55_B_DIV THEN
  EXISTS_TAC `{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
  ASM_REWRITE_TAC[NS_P55_OPEN_STRIP2] THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_X_BOUNDS) THEN
  ASM_REWRITE_TAC[ns_sim_map; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC);;

let NS_P55_FIN_STRESS_SUPP = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) Xm Xp (a:num->real) (Fs:num->real^2->real^1)
    (Us:num->real^2->real^1) (Ps:num->real^2->real^1) (z:real^(3,1)finite_sum).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\ Xa < Xm /\
     (!n. 1 <= n ==> ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n) /\
     (!X eta. &0 < X /\ abs eta < &1
              ==> ns_p55_Tth h Fs Us 0 X eta = ns_profT0th h Fp U X eta /\
                  ns_p55_Tz h Us Ps 0 X eta = ns_profT0z h Fp U Pi X eta) /\
     drop(sndcart z) < &1 /\ (ns_XX h z <= Xa \/ Xb <= ns_XX h z)
     ==> ns_p55_ThB h a Fs Us z = vec 0 /\ ns_p55_TzB h a Us Ps z = vec 0 /\
         (!j. 1 <= j ==> ns_p55_Sth h Fs Us j z = vec 0 /\ ns_p55_Sz h Us Ps j z = vec 0) /\
         ns_p55_Sth h Fs Us 0 z = vec 0 /\ ns_p55_Sz h Us Ps 0 z = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC) THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`; `cinf:real`;
                `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `Fs:num->real^2->real^1`;
                `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`; `z:real^(3,1)finite_sum`]
         NS_P55_STRESS0_SUPP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. 1 <= j ==> ns_p55_Sth h Fs Us j z = vec 0 /\ ns_p55_Sz h Us Ps j z = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_XX h z <= Xm \/ Xb <= ns_XX h z \/ (2 <= j /\ Xp <= ns_XX h z)`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `ns_XX h z <= Xa` THENL
       [DISJ1_TAC THEN ASM_REAL_ARITH_TAC; DISJ2_TAC THEN DISJ1_TAC THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`h:real`; `Xa:real`; `Xb:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                  `Pi:real^2->real^1`; `Xm:real`; `Xp:real`; `Fs:num->real^2->real^1`;
                  `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`; `j:num`;
                  `z:real^(3,1)finite_sum`] NS_P55_FSTRESS_SUPP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_p55_ThB; ns_p55_TzB; VECTOR_ADD_LID] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_P55_CUTSUM_ZERO THEN ASM_SIMP_TAC[]);;

let NS_P55_FIN_EB_ZERO = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1)
    (Pin:num->real^2->real^1) (a:num->real) (Fs:num->real^2->real^1)
    (Us:num->real^2->real^1) (Ps:num->real^2->real^1) (z:real^(3,1)finite_sum).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\ Xp < Xb /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
                     ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_EB h a Fs Us Ps) /\
     (!z. drop(sndcart z) < &1 /\ Xb <= ns_XX h z
          ==> ns_p55_Fslow (ns_p55_A h Us 0) (ns_p55_B h Fs 0) (ns_p55_p h Ps 0)
                           (ns_p55_Sth h Fs Us 0) (ns_p55_Sz h Us Ps 0) z = vec 0) /\
     drop(sndcart z) < &1 /\ Xb <= ns_XX h z
     ==> ns_p55_EB h a Fs Us Ps z = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC) THEN
  SUBGOAL_THEN `h < &1 / &2 /\ &0 < Xb` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55_EB_ZERO_BEYOND THEN EXISTS_TAC `Xb:real` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `y:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Xp <= ns_XX h y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `p2:real`; `Xm:real`; `Xp:real`; `Fi:num->real^2->real^1`;
                `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`; `Fs:num->real^2->real^1`;
                `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`; `j:num`;
                `y:real^(3,1)finite_sum`] NS_P55_FINAL_XP) THEN
  MP_TAC(SPECL [`h:real`; `Xa:real`; `Xb:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                `Pi:real^2->real^1`; `Xm:real`; `Xp:real`; `Fs:num->real^2->real^1`;
                `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`; `j:num`;
                `y:real^(3,1)finite_sum`] NS_P55_FSTRESS_SUPP) THEN
  ASM_SIMP_TAC[]);;

let NS_P55_FIN_ROT = prove
 (`!h (a:num->real) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1) c s (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_AB h a Us) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_BB h a Fs) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_pB h a Ps) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_ThB h a Fs Us) /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_TzB h a Us Ps) /\
     c pow 2 + s pow 2 = &1 /\ drop(sndcart z) < &1
     ==> ns_p55_AB h a Us (ns_rot c s z) = ns_rot3 c s (ns_p55_AB h a Us z) /\
         ns_p55_BB h a Fs (ns_rot c s z) = ns_rot3 c s (ns_p55_BB h a Fs z) /\
         ns_p55_EB h a Fs Us Ps (ns_rot c s z) = ns_rot3 c s (ns_p55_EB h a Fs Us Ps z) /\
         ns_p55_pB h a Ps (ns_rot c s z) = ns_p55_pB h a Ps z /\
         ns_p55_ThB h a Fs Us (ns_rot c s z) = ns_p55_ThB h a Fs Us z /\
         ns_p55_TzB h a Us Ps (ns_rot c s z) = ns_p55_TzB h a Us Ps z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `a:num->real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `Ps:num->real^2->real^1`; `c:real`; `s:real`; `z:real^(3,1)finite_sum`]
         NS_P55_REALIZED_ROT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_p55_EB h a Fs Us Ps =
                ns_p55_Fslow (ns_p55_AB h a Us) (ns_p55_BB h a Fs) (ns_p55_pB h a Ps)
                             (ns_p55_ThB h a Fs Us) (ns_p55_TzB h a Us Ps)` SUBST1_TAC THENL
   [REWRITE_TAC[NS_P55_REALIZED_EQS]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55_FSLOW_ROT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `a:num->real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `Ps:num->real^2->real^1`; `c:real`; `s:real`; `y:real^(3,1)finite_sum`]
         NS_P55_REALIZED_ROT) THEN
  ASM_SIMP_TAC[]);;

(* The orders g_j = 2 j h and the losses l_m = 1 + 2h + m of Lemma 5.4.      *)
let NS_P55_LAM_PROPS = prove
 (`!h. &0 < h
       ==> (!j. 1 <= j ==> &0 < ns_p55_lam h j /\ ns_p55_lam h j <= ns_p55_lam h (SUC j)) /\
           (!M. ?j. M <= ns_p55_lam h j) /\
           (!m. &0 <= &1 + &2 * h + &m /\ &1 + &2 * h + &m <= &1 + &2 * h + &(SUC m))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_p55_lam; GSYM REAL_OF_NUM_SUC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&1 <= &j` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    X_GEN_TAC `M:real` THEN
    MP_TAC(SPEC `M / (&2 * h)` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
    MP_TAC(SPECL [`M:real`; `&n`; `&2 * h`] REAL_LE_LDIV_EQ) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    X_GEN_TAC `m:num` THEN MP_TAC(SPEC `m:num` REAL_POS) THEN ASM_REAL_ARITH_TAC]);;

(* The increments B_j are azimuthal and divergence free on the local domain. *)
let NS_P55_B_LOCAL = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) j
    (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps j /\
     drop(sndcart z) < &1
     ==> ns_p55_B h Fs j z$3 = &0 /\ ns_div (ns_p55_B h Fs j) z = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55_final] THEN STRIP_TAC THEN
  REWRITE_TAC[NS_P55_B_AZI] THEN MATCH_MP_TAC NS_P55_B_DIV THEN
  EXISTS_TAC `{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
  ASM_REWRITE_TAC[NS_P55_OPEN_STRIP2] THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_X_BOUNDS) THEN
  ASM_REWRITE_TAC[ns_sim_map; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC);;

(* The loss l_m = 1 + 2h + m of the increment bounds (5.30) for Lemma 5.4.   *)
let ns_p55_ell = new_definition
 `ns_p55_ell h m = &1 + &2 * h + &m`;;

(* The hypotheses of Lemma 5.4 for the coefficient fields of Proposition 5.3 *)
(* on the local domain q < 1.                                                 *)
let NS_P55_L54_HYPS = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     &0 < h /\ h < &1 / &2 /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n) /\
     (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n) /\
          smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_B h Fs n) /\
          smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_p h Ps n) /\
          smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_Sth h Fs Us n) /\
          smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_Sz h Us Ps n)) /\
     (!n l. 1 <= n /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C. !z:real^(3,1)finite_sum.
                      drop(sndcart z) < &1 /\ ns_qq h z < &1
                      ==> norm(iterated_partial l (ns_p55_A h Us n) z) <=
                          C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l))) /\
                          norm(iterated_partial l (ns_p55_B h Fs n) z) <=
                          C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l))) /\
                          norm(iterated_partial l (ns_p55_p h Ps n) z) <=
                          C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l))) /\
                          norm(iterated_partial l (ns_p55_Sth h Fs Us n) z) <=
                          C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l))) /\
                          norm(iterated_partial l (ns_p55_Sz h Us Ps n) z) <=
                          C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l))))
     ==> &0 < h /\ h < &1 / &2 /\ &0 < &1 /\ &1 <= &1 /\
         (!j. 1 <= j ==> &0 < ns_p55_lam h j /\ ns_p55_lam h j <= ns_p55_lam h (SUC j)) /\
         (!M. ?j. M <= ns_p55_lam h j) /\
         (!m. &0 <= ns_p55_ell h m /\ ns_p55_ell h m <= ns_p55_ell h (SUC m)) /\
         (!j. 1 <= j
              ==> smooth_map_on (ns_local_domain h (&1)) (ns_p55_A h Us j) /\
                  smooth_map_on (ns_local_domain h (&1)) (ns_p55_B h Fs j) /\
                  smooth_map_on (ns_local_domain h (&1)) (ns_p55_p h Ps j) /\
                  smooth_map_on (ns_local_domain h (&1)) (ns_p55_Sth h Fs Us j) /\
                  smooth_map_on (ns_local_domain h (&1)) (ns_p55_Sz h Us Ps j)) /\
         (!j z. 1 <= j /\ z IN ns_local_domain h (&1)
                ==> ns_p55_B h Fs j z$3 = &0 /\ ns_div (ns_p55_B h Fs j) z = &0) /\
         (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
                ==> ?C P. !z. z IN ns_local_domain h (&1)
                              ==> norm(iterated_partial l (ns_p55_A h Us j) z) <=
                                  C * ns_qq h z rpow (ns_p55_lam h j - ns_p55_ell h (LENGTH l)) *
                                  (&1 + abs(log(ns_qq h z))) pow P /\
                                  norm(iterated_partial l (ns_p55_B h Fs j) z) <=
                                  C * ns_qq h z rpow (ns_p55_lam h j - ns_p55_ell h (LENGTH l)) *
                                  (&1 + abs(log(ns_qq h z))) pow P /\
                                  norm(iterated_partial l (ns_p55_p h Ps j) z) <=
                                  C * ns_qq h z rpow (ns_p55_lam h j - ns_p55_ell h (LENGTH l)) *
                                  (&1 + abs(log(ns_qq h z))) pow P /\
                                  norm(iterated_partial l (ns_p55_Sth h Fs Us j) z) <=
                                  C * ns_qq h z rpow (ns_p55_lam h j - ns_p55_ell h (LENGTH l)) *
                                  (&1 + abs(log(ns_qq h z))) pow P /\
                                  norm(iterated_partial l (ns_p55_Sz h Us Ps j) z) <=
                                  C * ns_qq h z rpow (ns_p55_lam h j - ns_p55_ell h (LENGTH l)) *
                                  (&1 + abs(log(ns_qq h z))) pow P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_P55_LAM_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_LT_01; REAL_LE_REFL; ns_p55_ell] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[ns_local_domain; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `z:real^(3,1)finite_sum`] THEN
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_P55_B_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`p2:real`; `Xm:real`; `Xp:real`; `Fi:num->real^2->real^1`;
                          `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                          `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`] THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `l:num list`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `l:num list`] o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_p55_lam`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `0`] THEN
    ASM_REWRITE_TAC[ns_local_domain; IN_ELIM_THM; real_pow; REAL_MUL_RID]]);;

let NS_P55_RHO_EXCEEDS = prove
 (`!h. &0 < h ==> !M. ?J. !J'. J <= J' ==> M <= &2 * h * (&J' + &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `M / (&2 * h)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
  X_GEN_TAC `J:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`M:real`; `&n`; `&2 * h`] REAL_LE_LDIV_EQ) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&n <= &J + &1` ASSUME_TAC THENL
   [UNDISCH_TAC `n:num <= J` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&n * (&2 * h) <= (&J + &1) * (&2 * h)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let NS_P55_SUM4_BOUND = prove
 (`!x1 x2 x3 x4 C1 C2 C3 C4 t s.
     &0 <= t /\ &0 <= s /\
     x1 <= C1 * t /\ x2 <= C2 * t /\ x3 <= C3 * t /\ x4 <= C4 * s
     ==> x1 <= (abs C1 + abs C2 + abs C3 + abs C4) * t /\
         x2 <= (abs C1 + abs C2 + abs C3 + abs C4) * t /\
         x3 <= (abs C1 + abs C2 + abs C3 + abs C4) * t /\
         x4 <= (abs C1 + abs C2 + abs C3 + abs C4) * s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c u. &0 <= u /\ c <= abs C1 + abs C2 + abs C3 + abs C4
                      ==> c * u <= (abs C1 + abs C2 + abs C3 + abs C4) * u`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `C1 * t`; TRANS_TAC REAL_LE_TRANS `C2 * t`;
    TRANS_TAC REAL_LE_TRANS `C3 * t`; TRANS_TAC REAL_LE_TRANS `C4 * s`] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f19 (assembly): Proposition 5.5.  The realized base field of    *)
(* the Prop 5.3 sequence, cut off with a schedule from Lemma 5.4 chosen      *)
(* above the lower bounds of the normalized estimates (5.42), (5.43), with  *)
(* Xplus = (Xp + Xb) / 2 and j0 = U(0, 0), satisfies ns_base_field and the  *)
(* exterior gauge A_B = 0 for X >= Xb.  The Theorem 4.6 interface is         *)
(* supplemented by the three facts G1 (U(0,0) <> 0), G2 (terminal collar)   *)
(* and G3 (uniform analytic collar) of ns_p55_base.ml; the corollary         *)
(* derives NS_PROPOSITION_5_5_STATEMENT from these three facts.              *)
(* ========================================================================= *)

let NS_P55_BASE_FIELD = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     ~(ns_pv U (&0) (&0) = &0) /\
     ns_p55_terminal h Xa Xb cinf Fp U Pi /\
     ns_p55_uniform_collar h Xan Fp U Pi
     ==> ?Xplus j0 (AB:real^(3,1)finite_sum->real^3) (BB:real^(3,1)finite_sum->real^3)
          (pB:real^(3,1)finite_sum->real^1) (Tth:real^(3,1)finite_sum->real^1)
          (Tz:real^(3,1)finite_sum->real^1) (EB:real^(3,1)finite_sum->real^3).
           ns_base_field h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
                         Xplus j0 AB BB pB Tth Tz EB /\
           ?Xe. Xb <= Xe /\
                !z. drop(sndcart z) < &1 /\ Xe <= ns_XX h z ==> AB z = vec 0`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_BASIC)) THEN
  (SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  (MP_TAC(SPEC_ALL NS_PROP_5_3) THEN ASM_REWRITE_TAC[]) THEN
  (DISCH_THEN(X_CHOOSE_THEN `Xm:real` MP_TAC) THEN DISCH_THEN(X_CHOOSE_THEN `Xp:real` MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `ar:real` MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `Fi:num->real^2->real^1` MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `Ui:num->real^2->real^1` MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `Pin:num->real^2->real^1` MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `Fs:num->real^2->real^1` MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `Us:num->real^2->real^1` MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `Ps:num->real^2->real^1` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN `(!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n) /\
                (!n. 1 <= n ==> ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n) /\
                (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                                   (ns_p55_A h Us n))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC]) THEN
  (MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`; `cinf:real`;
                `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `Xm:real`; `Xp:real`;
                `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`]
       NS_P55_BOUND_TH) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "b1")) THEN
  (MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`; `cinf:real`;
                `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `Xm:real`; `Xp:real`;
                `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`]
       NS_P55_BOUND_Z) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "b2")) THEN
  (MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`; `cinf:real`;
                `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `Xm:real`; `Xp:real`;
                `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`]
       NS_P55_BOUND_R) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "b3")) THEN
  (MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`; `cinf:real`;
                `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `Xm:real`; `Xp:real`;
                `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`]
       NS_P55_BOUND_R4) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "b4")) THEN
  (MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`; `cinf:real`;
                `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`; `Fp:real^2->real^1`;
                `U:real^2->real^1`; `Pi:real^2->real^1`; `Xm:real`; `Xp:real`;
                `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`]
       NS_P55_BOUND_STRESS) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "b5")) THEN
  (USE_THEN "b1" (fun t1 -> USE_THEN "b2" (fun t2 ->
    MP_TAC(BETA_RULE(MATCH_MP NS_P55_SCHEDULE_AND (CONJ t1 t2))))) THEN DISCH_THEN(LABEL_TAC "c2")) THEN
  (USE_THEN "c2" (fun t1 -> USE_THEN "b3" (fun t2 ->
    MP_TAC(BETA_RULE(MATCH_MP NS_P55_SCHEDULE_AND (CONJ t1 t2))))) THEN DISCH_THEN(LABEL_TAC "c3")) THEN
  (USE_THEN "c3" (fun t1 -> USE_THEN "b4" (fun t2 ->
    MP_TAC(BETA_RULE(MATCH_MP NS_P55_SCHEDULE_AND (CONJ t1 t2))))) THEN DISCH_THEN(LABEL_TAC "c4")) THEN
  (USE_THEN "c4" (fun t1 -> USE_THEN "b5" (fun t2 ->
    MP_TAC(BETA_RULE(MATCH_MP NS_P55_SCHEDULE_AND (CONJ t1 t2))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `bb:num->real` STRIP_ASSUME_TAC)) THEN
  (MP_TAC(ISPECL [`h:real`; `&1`; `ns_p55_lam h`; `ns_p55_ell h`; `ns_p55_A h Us`;
                 `ns_p55_B h Fs`; `ns_p55_p h Ps`; `ns_p55_Sth h Fs Us`; `ns_p55_Sz h Us Ps`]
       NS_LEMMA_5_4)) THEN
  (ANTS_TAC THENL
   [MATCH_MP_TAC NS_P55_L54_HYPS THEN
    MAP_EVERY EXISTS_TAC [`p2:real`; `Xm:real`; `Xp:real`; `Fi:num->real^2->real^1`;
                          `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (DISCH_THEN(MP_TAC o SPEC `bb:num->real`) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->real` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  (FIRST_X_ASSUM(MP_TAC o SPEC `a:num->real` o
    check (fun th -> is_forall(concl th) && can (find_term ((=) `bb:num->real`)) (concl th) &&
                     can (find_term ((=) `ns_p55_ThB`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (CONJUNCTS_THEN2
    (LABEL_TAC "q1") (LABEL_TAC "q2")) (LABEL_TAC "q3")) (LABEL_TAC "q4")) (LABEL_TAC "q5"))) THEN
  (MAP_EVERY EXISTS_TAC [`(Xp + Xb) / &2`; `ns_pv U (&0) (&0)`; `ns_p55_AB h a Us`;
                        `ns_p55_BB h a Fs`; `ns_p55_pB h a Ps`; `ns_p55_ThB h a Fs Us`;
                        `ns_p55_TzB h a Us Ps`; `ns_p55_EB h a Fs Us Ps`]) THEN
  (REWRITE_TAC[ns_base_field] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM]) THEN
  (SUBGOAL_THEN `!z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ (ns_XX h z <= Xa \/ Xb <= ns_XX h z)
                ==> ns_p55_ThB h a Fs Us z = vec 0 /\ ns_p55_TzB h a Us Ps z = vec 0 /\
                    (!j. 1 <= j ==> ns_p55_Sth h Fs Us j z = vec 0 /\ ns_p55_Sz h Us Ps j z = vec 0) /\
                    ns_p55_Sth h Fs Us 0 z = vec 0 /\ ns_p55_Sz h Us Ps 0 z = vec 0`
  (LABEL_TAC "ss") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55_FIN_STRESS_SUPP THEN
    MAP_EVERY EXISTS_TAC [`lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`; `cinf:real`;
      `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`; `Fp:real^2->real^1`;
      `U:real^2->real^1`; `Pi:real^2->real^1`; `Xm:real`; `Xp:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(SPECL [`h:real`; `a:num->real`; `Xa:real`; `Fs:num->real^2->real^1`;
                `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`] NS_P55_FIN_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    REMOVE_THEN "ss" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    STRIP_TAC]) THEN
  (FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55_LP_STRIP)) THEN
  (SUBGOAL_THEN `!z:real^(3,1)finite_sum. drop(sndcart z) < &1
                ==> ns_p55_BB h a Fs z$3 = &0 /\
                    fstcart z$1 * ns_p55_BB h a Fs z$1 + fstcart z$2 * ns_p55_BB h a Fs z$2 = &0 /\
                    ns_div (ns_p55_BB h a Fs) z = &0`
  (LABEL_TAC "bb") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_P55_FIN_BB THEN EXISTS_TAC `d0:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!c s (z:real^(3,1)finite_sum). c pow 2 + s pow 2 = &1 /\ drop(sndcart z) < &1
       ==> ns_p55_AB h a Us (ns_rot c s z) = ns_rot3 c s (ns_p55_AB h a Us z) /\
           ns_p55_BB h a Fs (ns_rot c s z) = ns_rot3 c s (ns_p55_BB h a Fs z) /\
           ns_p55_EB h a Fs Us Ps (ns_rot c s z) = ns_rot3 c s (ns_p55_EB h a Fs Us Ps z) /\
           ns_p55_pB h a Ps (ns_rot c s z) = ns_p55_pB h a Ps z /\
           ns_p55_ThB h a Fs Us (ns_rot c s z) = ns_p55_ThB h a Fs Us z /\
           ns_p55_TzB h a Us Ps (ns_rot c s z) = ns_p55_TzB h a Us Ps z`
  (LABEL_TAC "rot") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55_FIN_ROT THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ Xb <= ns_XX h z
                ==> ns_p55_EB h a Fs Us Ps z = vec 0` (LABEL_TAC "ebz") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55_FIN_EB_ZERO THEN
    MAP_EVERY EXISTS_TAC [`lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
      `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
      `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`; `Xm:real`; `Xp:real`;
      `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!l Xmax M. ALL (\i. 1 <= i /\ i <= 4) l
       ==> ?C q1. &0 < q1 /\
                  !z:real^(3,1)finite_sum.
                    drop(sndcart z) < &1 /\ ns_XX h z <= Xmax /\ ns_qq h z <= q1
                    ==> norm(iterated_partial l (ns_p55_EB h a Fs Us Ps) z) <= C * ns_qq h z pow M`
  (LABEL_TAC "flat") THENL
   [MAP_EVERY X_GEN_TAC [`l:num list`; `Xmax:real`; `M:num`] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `Xmax + &1` o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_p55_Fslow`)) (concl th) &&
                       can (find_term ((=) `LENGTH:(num)list->num`)) (concl th) &&
                       not (can (find_term ((=) `rho:num->real`)) (concl th)))) THEN
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `KF:num->real`) THEN
    FIRST_ASSUM(MP_TAC o ISPECL
      [`ns_p55_A h Us 0`; `ns_p55_B h Fs 0`; `ns_p55_p h Ps 0`; `ns_p55_Sth h Fs Us 0`;
       `ns_p55_Sz h Us Ps 0`;
       `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z < &1} INTER
        {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_XX h z < Xmax + &1}`;
       `Xa:real`; `\J:num. &2 * h * (&J + &1)`; `KF:num->real`;
       `\(J:num) (l:num list) (z:real^(3,1)finite_sum). &0`] o
      check (fun th -> can (find_term ((=) `rho:num->real`)) (concl th))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[NS_P55_OPEN_QQ_LT; NS_P55_OPEN_XX_LT];
    REWRITE_TAC[ns_local_domain; SUBSET; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[ns_local_domain; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[ns_local_domain; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[ns_local_domain; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[ns_local_domain; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[ns_local_domain; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN X_GEN_TAC `y:real^(3,1)finite_sum` THEN
    STRIP_TAC THEN USE_THEN "ss" (MP_TAC o SPEC `y:real^(3,1)finite_sum`) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    X_GEN_TAC `l':num list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`Xmax + &1`; `l':num list`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `ns_p55_A h Us 0`)) (concl th) &&
                       not (can (find_term ((=) `ns_p55_Fslow`)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C':real` (X_CHOOSE_TAC `K':real`)) THEN
    MAP_EVERY EXISTS_TAC [`C':real`; `K':real`; `0`] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; real_pow; REAL_MUL_RID] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55_RHO_EXCEEDS THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`J:num`; `l':num list`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`LENGTH(l':num list)`; `J:num`; `l':num list`] o
      check (fun th -> can (find_term ((=) `KF:num->real`)) (concl th))) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN(X_CHOOSE_TAC `C':real`) THEN
    MAP_EVERY EXISTS_TAC [`C':real`; `0`] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; real_pow; REAL_MUL_RID; REAL_ADD_RID] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    GEN_TAC THEN EXISTS_TAC `&0` THEN REWRITE_TAC[REAL_ABS_0; REAL_MUL_LZERO; REAL_LE_REFL]];
      DISCH_THEN(MP_TAC o SPECL [`l:num list`; `M:num`]) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:real` (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `min d (&1) / &2`] THEN
      CONJ_TAC THENL [UNDISCH_TAC `&0 < d` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
      REWRITE_TAC[NS_P55_REALIZED_EQS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
      UNDISCH_TAC `&0 < d` THEN UNDISCH_TAC `ns_XX h z <= Xmax` THEN
      UNDISCH_TAC `ns_qq h z <= min d (&1) / &2` THEN REAL_ARITH_TAC];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!K0 c c' l. compact K0 /\ &0 < c /\ c <= c' /\ ALL (\i. 1 <= i /\ i <= 4) l
       ==> ?M. !z:real^(3,1)finite_sum.
                 drop(sndcart z) < &1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'
                 ==> norm(iterated_partial l (ns_p55_AB h a Us) z) <= M /\
                     norm(iterated_partial l (ns_p55_BB h a Fs) z) <= M /\
                     norm(iterated_partial l (ns_p55_pB h a Ps) z) <= M /\
                     norm(iterated_partial l (ns_p55_ThB h a Fs Us) z) <= M /\
                     norm(iterated_partial l (ns_p55_TzB h a Us Ps) z) <= M /\
                     norm(iterated_partial l (ns_p55_EB h a Fs Us Ps) z) <= M`
  (LABEL_TAC "loc") THENL
   [MAP_EVERY X_GEN_TAC [`K0:real^3->bool`; `c:real`; `c':real`; `l:num list`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o ISPECL
      [`ns_p55_A h Us 0`; `ns_p55_B h Fs 0`; `ns_p55_p h Ps 0`; `ns_p55_Sth h Fs Us 0`;
       `ns_p55_Sz h Us Ps 0`; `K0:real^3->bool`; `c:real`; `c':real`; `Xa:real`] o
      check (fun th -> can (find_term ((=) `K0:real^3->bool`)) (concl th) &&
                       can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_p55_cutsum")) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
        USE_THEN "ss" (MP_TAC o SPEC `y:real^(3,1)finite_sum`) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN
        X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
        USE_THEN "ss" (MP_TAC o SPEC `y:real^(3,1)finite_sum`) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        X_GEN_TAC `l':num list` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `K0:real^3->bool`; `c:real`; `c':real`; `l':num list`] o
          check (fun th -> is_forall(concl th) && can (find_term ((=) `compact:(real^3->bool)->bool`)) (concl th) &&
                           not (can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_p55_cutsum")) (concl th)))) THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`j:num`; `l':num list`] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `K0:real^3->bool`; `c:real`; `c':real`; `l':num list`] o
          check (fun th -> is_forall(concl th) && can (find_term ((=) `compact:(real^3->bool)->bool`)) (concl th) &&
                           not (can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_p55_cutsum")) (concl th)))) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[NS_P55_REALIZED_EQS] THEN MESON_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!n eta. 1 <= n /\ abs eta < &1 ==> ns_pv ((Us:num->real^2->real^1) n) (&0) eta = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_p55_final")) (concl th) &&
                       not (can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_p55_fstress")) (concl th)))) THEN
    ASM_REWRITE_TAC[ns_p55_final] THEN ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `Xb:real` THEN REWRITE_TAC[REAL_LE_REFL] THEN
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_P55_GAUGE THEN
    MAP_EVERY EXISTS_TAC [`lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`; `cinf:real`;
      `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`; `Fp:real^2->real^1`;
      `U:real^2->real^1`; `Pi:real^2->real^1`; `Xm:real`; `Xp:real`;
      `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
      `Fs:num->real^2->real^1`; `Ps:num->real^2->real^1`] THEN
    ASM_REWRITE_TAC[]]) THEN
  REPEAT CONJ_TAC THENL
   [(UNDISCH_TAC `Xv <= Xp` THEN UNDISCH_TAC `Xp < Xb` THEN REAL_ARITH_TAC);
    (UNDISCH_TAC `Xp < Xb` THEN REAL_ARITH_TAC);
    (ASM_REWRITE_TAC[]);
    (ASM_REWRITE_TAC[]);
    (ASM_REWRITE_TAC[]);
    (ASM_REWRITE_TAC[]);
    (ASM_REWRITE_TAC[]);
    (ASM_REWRITE_TAC[]);
    (ASM_REWRITE_TAC[]);
    (USE_THEN "bb" ACCEPT_TAC);
    (USE_THEN "rot" ACCEPT_TAC);
    (X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  USE_THEN "ss" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);
    (X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN REWRITE_TAC[ns_p55_EB] THEN
  MATCH_ACCEPT_TAC(CONJUNCT1(SPEC_ALL NS_P55_FSLOW_IDENTITY)));
    (X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN REWRITE_TAC[ns_p55_EB] THEN
  MATCH_MP_TAC(CONJUNCT2(SPEC_ALL NS_P55_FSLOW_IDENTITY)) THEN ASM_REWRITE_TAC[]);
    (USE_THEN "flat" ACCEPT_TAC);
    (USE_THEN "ebz" ACCEPT_TAC);
    (X_GEN_TAC `t:real` THEN DISCH_TAC THEN MATCH_MP_TAC NS_P55_AXIS_VELOCITY THEN ASM_REWRITE_TAC[]);
    (USE_THEN "loc" ACCEPT_TAC);
    (X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55_EXTERIOR THEN
  MAP_EVERY EXISTS_TAC [`p2:real`; `Xm:real`; `Xp:real`; `Fi:num->real^2->real^1`;
                        `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(Xp + Xb) / &2 <= ns_XX h z` THEN UNDISCH_TAC `Xp < Xb` THEN REAL_ARITH_TAC);
    (X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55_MEAN_PATCH THEN
  MAP_EVERY EXISTS_TAC [`p2:real`; `Xm:real`; `Xp:real`; `Fi:num->real^2->real^1`;
                        `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                        `Ps:num->real^2->real^1`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `m1 <= ns_XX h z` THEN UNDISCH_TAC `p2 < m1` THEN REAL_ARITH_TAC);
    (MAP_EVERY X_GEN_TAC [`Xlo:real`; `Xhi:real`; `l:num list`] THEN STRIP_TAC THEN
  REMOVE_THEN "q1" (MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (LABEL_TAC "r1")) THEN
  REMOVE_THEN "q2" (MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (LABEL_TAC "r2")) THEN
  REMOVE_THEN "q3" (MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` (LABEL_TAC "r3")) THEN
  REMOVE_THEN "q4" (MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C4:real` (LABEL_TAC "r4")) THEN
  MAP_EVERY EXISTS_TAC [`abs C1 + abs C2 + abs C3 + abs C4`; `&1`] THEN REWRITE_TAC[REAL_LT_01] THEN
  X_GEN_TAC `w:real^3` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_P55_SUM4_BOUND THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN UNDISCH_TAC `&0 < (w:real^3)$1` THEN REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LE THEN UNDISCH_TAC `&0 < (w:real^3)$1` THEN REAL_ARITH_TAC;
    REMOVE_THEN "r1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "r2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "r3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "r4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);
    (USE_THEN "q5" ACCEPT_TAC)]);;

(* Proposition 5.5 as stated in ns_base_iface.ml, from the three gap facts.  *)
let NS_P55_PROPOSITION_FROM_GAPS = prove
 (`(!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
     (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
      ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
      ==> ~(ns_pv U (&0) (&0) = &0) /\ ns_p55_terminal h Xa Xb cinf Fp U Pi /\
          ns_p55_uniform_collar h Xan Fp U Pi)
   ==> NS_PROPOSITION_5_5_STATEMENT`,
  DISCH_TAC THEN REWRITE_TAC[NS_PROPOSITION_5_5_STATEMENT] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL NS_P55_BASE_FIELD) THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN SIMP_TAC[]);;

