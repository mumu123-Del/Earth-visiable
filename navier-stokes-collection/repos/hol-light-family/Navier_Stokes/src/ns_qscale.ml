needs "src/ns_local_iface.ml";;
needs "src/ns_smooth_elem.ml";;

type_invention_error := true;;

(* ========================================================================= *)
(* The concentration scale q of the local construction (paper, Section 3.1, *)
(* eq. (3.2)).  For tau > 0 and 0 < h < 1/2 the number ns_q h z tau is the   *)
(* unique positive root q of g(q) = q - z^2 q^(2h) = tau.  With             *)
(* P(q) = q^(1-2h) and r(q) = z^2 / P(q) one has g(q) = q (1 - r(q)), where *)
(* r is decreasing in q; this gives uniqueness and monotonicity in tau      *)
(* without derivatives.  Existence is by the intermediate value theorem.    *)
(* Part 0: rpow identities, the root, uniqueness, bounds, monotonicity.     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Elementary rpow identities.                                               *)
(* ------------------------------------------------------------------------- *)

let NS_QSCALE_RPOW_INV_EXP = prove
 (`!x p. &0 <= x /\ ~(p = &0) ==> (x rpow p) rpow (inv p) = x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RPOW_RPOW; REAL_MUL_RINV; RPOW_POW; REAL_POW_1]);;

let NS_QSCALE_RPOW_EXP_INV = prove
 (`!x p. &0 <= x /\ ~(p = &0) ==> (x rpow (inv p)) rpow p = x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RPOW_RPOW; REAL_MUL_LINV; RPOW_POW; REAL_POW_1]);;

let NS_QSCALE_RPOW_TWO_DIV = prove
 (`!x p. &0 <= x ==> x rpow (&2 / p) = (x pow 2) rpow (inv p)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; real_div]);;

let NS_QSCALE_RPOW_COMPL = prove
 (`!h q. q rpow (&2 * h - &1) = inv(q rpow (&1 - &2 * h))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM RPOW_NEG] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_QSCALE_RPOW_2H = prove
 (`!h q. &0 < q ==> q rpow (&2 * h) = q / q rpow (&1 - &2 * h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:real`; `&1`; `&1 - &2 * h`] RPOW_SUB) THEN
  ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_ARITH `&1 - (&1 - x) = x`]);;

let NS_QSCALE_G_FACTOR = prove
 (`!h z q. &0 < q
           ==> q - z pow 2 * q rpow (&2 * h) =
               q * (&1 - z pow 2 / q rpow (&1 - &2 * h))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_QSCALE_RPOW_2H] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_QSCALE_RATIO_EQ = prove
 (`!h z q. z pow 2 * q rpow (&2 * h - &1) = z pow 2 / q rpow (&1 - &2 * h)`,
  REWRITE_TAC[NS_QSCALE_RPOW_COMPL; real_div]);;

let NS_QSCALE_SQRT2_POS = prove
 (`!z. &0 <= sqrt(&2) * abs z`,
  GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
  SIMP_TAC[SQRT_POS_LE; REAL_POS; REAL_ABS_POS]);;

let NS_QSCALE_SQRT2_POW2 = prove
 (`!z. (sqrt(&2) * abs z) pow 2 = &2 * z pow 2`,
  REWRITE_TAC[REAL_POW_MUL; REAL_POW2_ABS] THEN
  SIMP_TAC[SQRT_POW_2; REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* Two pieces of nonlinear arithmetic.                                       *)
(* ------------------------------------------------------------------------- *)

let NS_QSCALE_ARITH_LT = prove
 (`!a b ra rb. &0 < a /\ a < b /\ rb <= ra /\ ra < &1
               ==> a * (&1 - ra) < b * (&1 - rb)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (b - a) * (&1 - ra)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= b * (ra - rb)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_QSCALE_ARITH_HALF = prove
 (`!q r tau. &2 * tau <= q /\ &0 <= q /\ r <= &1 / &2
             ==> tau <= q * (&1 - r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= q * (&1 / &2 - r)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_QSCALE_ARITH_HALF2 = prove
 (`!q r tau. &0 < q /\ tau = q * (&1 - r) /\ &2 * tau < q
             ==> &1 / &2 < r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= q * (&1 / &2 - r)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* g is strictly increasing to the right of any point where r < 1.           *)
(* ------------------------------------------------------------------------- *)

let NS_QSCALE_G_LT = prove
 (`!h z a b. &0 < h /\ h < &1 / &2 /\ &0 < a /\ a < b /\
             z pow 2 / a rpow (&1 - &2 * h) < &1
             ==> a - z pow 2 * a rpow (&2 * h) < b - z pow 2 * b rpow (&2 * h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_QSCALE_G_FACTOR] THEN
  MATCH_MP_TAC NS_QSCALE_ARITH_LT THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]);;

(* At a root with tau > 0 the ratio r is below 1.                            *)
let NS_QSCALE_ROOT_RATIO = prove
 (`!h z q tau. &0 < q /\ &0 < tau /\ q - z pow 2 * q rpow (&2 * h) = tau
               ==> z pow 2 / q rpow (&1 - &2 * h) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < q * (&1 - z pow 2 / q rpow (&1 - &2 * h))` MP_TAC THENL
   [MP_TAC(SPECL [`h:real`; `z:real`; `q:real`] NS_QSCALE_G_FACTOR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_MUL_EQ] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Comparison of q^(1-2h) with 2 z^2 and the threshold (sqrt 2 |z|)^(2/(1-2h)). *)
(* ------------------------------------------------------------------------- *)

let NS_QSCALE_BIG = prove
 (`!h z Q. &0 < h /\ h < &1 / &2 /\
           (sqrt(&2) * abs z) rpow (&2 / (&1 - &2 * h)) <= Q
           ==> &2 * z pow 2 <= Q rpow (&1 - &2 * h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&1 - &2 * h = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `((sqrt(&2) * abs z) rpow (&2 / (&1 - &2 * h))) rpow (&1 - &2 * h) =
    &2 * z pow 2`
  (SUBST1_TAC o SYM) THENL
   [SIMP_TAC[NS_QSCALE_RPOW_TWO_DIV; NS_QSCALE_SQRT2_POS] THEN
    REWRITE_TAC[NS_QSCALE_SQRT2_POW2] THEN
    MATCH_MP_TAC NS_QSCALE_RPOW_EXP_INV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS; REAL_LE_POW_2];
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[NS_QSCALE_SQRT2_POS];
      ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Existence of the root by the intermediate value theorem on [tau, Q] with  *)
(* Q = 2 tau + (sqrt 2 |z|)^(2/(1-2h)), where g(tau) <= tau <= g(Q).         *)
(* ------------------------------------------------------------------------- *)

let NS_Q_EXISTS = prove
 (`!h z tau. &0 < h /\ h < &1 / &2 /\ &0 < tau
             ==> ?q. &0 < q /\ q - z pow 2 * q rpow (&2 * h) = tau`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = (sqrt(&2) * abs z) rpow (&2 / (&1 - &2 * h))` THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN MATCH_MP_TAC RPOW_POS_LE THEN
    REWRITE_TAC[NS_QSCALE_SQRT2_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * tau + M` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * z pow 2 <= (&2 * tau + M) rpow (&1 - &2 * h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_QSCALE_BIG THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\q:real. q - z pow 2 * q rpow (&2 * h)`; `tau:real`;
                 `&2 * tau + M`; `tau:real`] REAL_IVT_INCREASING) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
      DISCH_THEN(K ALL_TAC) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> tau - x <= tau`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[NS_QSCALE_G_FACTOR] THEN
      MATCH_MP_TAC NS_QSCALE_ARITH_HALF THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < (&2 * tau + M) rpow (&1 - &2 * h)` ASSUME_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `q:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q:real` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `q IN real_interval[tau,&2 * tau + M]` THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The targets: the root, uniqueness, z = 0, the bounds, monotonicity.       *)
(* ------------------------------------------------------------------------- *)

let NS_Q_ROOT = prove
 (`!h z tau. &0 < h /\ h < &1 / &2 /\ &0 < tau
             ==> &0 < ns_q h z tau /\
                 ns_q h z tau - z pow 2 * ns_q h z tau rpow (&2 * h) = tau`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_q] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC NS_Q_EXISTS THEN
  ASM_REWRITE_TAC[]);;

let NS_Q_UNIQUE = prove
 (`!h z tau q. &0 < h /\ h < &1 / &2 /\ &0 < tau /\ &0 < q /\
               q - z pow 2 * q rpow (&2 * h) = tau
               ==> ns_q h z tau = q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real`; `tau:real`] NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_q h z tau`,`p:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `~(p < q) /\ ~(q < p) ==> p = q`) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `z pow 2 / p rpow (&1 - &2 * h) < &1` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_QSCALE_ROOT_RATIO THEN EXISTS_TAC `tau:real` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`h:real`; `z:real`; `p:real`; `q:real`] NS_QSCALE_G_LT);
    SUBGOAL_THEN `z pow 2 / q rpow (&1 - &2 * h) < &1` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_QSCALE_ROOT_RATIO THEN EXISTS_TAC `tau:real` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`h:real`; `z:real`; `q:real`; `p:real`] NS_QSCALE_G_LT)] THEN
  ASM_REWRITE_TAC[REAL_LT_REFL]);;

let NS_Q_ZERO = prove
 (`!h tau. &0 < h /\ h < &1 / &2 /\ &0 < tau ==> ns_q h (&0) tau = tau`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_Q_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_POW_2; REAL_MUL_LZERO; REAL_SUB_RZERO]);;

let NS_Q_LOWER = prove
 (`!h z tau. &0 < h /\ h < &1 / &2 /\ &0 < tau
             ==> tau <= ns_q h z tau /\
                 abs z rpow (&2 / (&1 - &2 * h)) <= ns_q h z tau /\
                 z pow 2 * ns_q h z tau rpow (&2 * h - &1) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real`; `tau:real`] NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_q h z tau`,`q:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `z pow 2 / q rpow (&1 - &2 * h) < &1` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_QSCALE_ROOT_RATIO THEN EXISTS_TAC `tau:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[NS_QSCALE_RATIO_EQ] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&0 <= z pow 2 * q rpow (&2 * h)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `z pow 2 < q rpow (&1 - &2 * h)` ASSUME_TAC THENL
   [UNDISCH_TAC `z pow 2 / q rpow (&1 - &2 * h) < &1` THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; RPOW_POS_LT; REAL_MUL_LID];
    ALL_TAC] THEN
  SIMP_TAC[NS_QSCALE_RPOW_TWO_DIV; REAL_ABS_POS; REAL_POW2_ABS] THEN
  SUBGOAL_THEN `q = (q rpow (&1 - &2 * h)) rpow (inv(&1 - &2 * h))`
  (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_QSCALE_RPOW_INV_EXP THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC RPOW_LE2 THEN
  ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE; REAL_LE_INV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

let NS_Q_UPPER = prove
 (`!h z tau. &0 < h /\ h < &1 / &2 /\ &0 < tau
             ==> ns_q h z tau <=
                 &2 * tau + (sqrt(&2) * abs z) rpow (&2 / (&1 - &2 * h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real`; `tau:real`] NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_q h z tau`,`q:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (sqrt(&2) * abs z) rpow (&2 / (&1 - &2 * h))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[NS_QSCALE_SQRT2_POS];
    ALL_TAC] THEN
  ASM_CASES_TAC `q <= &2 * tau` THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= tau /\ q < m ==> q <= &2 * tau + m`) THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < q rpow (&1 - &2 * h)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `q rpow (&1 - &2 * h) < &2 * z pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 / &2 < z pow 2 / q rpow (&1 - &2 * h)` MP_TAC THENL
     [MATCH_MP_TAC NS_QSCALE_ARITH_HALF2 THEN
      EXISTS_TAC `q:real` THEN EXISTS_TAC `tau:real` THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MP_TAC(SPECL [`h:real`; `z:real`; `q:real`] NS_QSCALE_G_FACTOR) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SIMP_TAC[NS_QSCALE_RPOW_TWO_DIV; NS_QSCALE_SQRT2_POS] THEN
  REWRITE_TAC[NS_QSCALE_SQRT2_POW2] THEN
  SUBGOAL_THEN `q = (q rpow (&1 - &2 * h)) rpow (inv(&1 - &2 * h))`
  (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_QSCALE_RPOW_INV_EXP THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC RPOW_LT2 THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC);;

let NS_Q_MONO_TAU = prove
 (`!h z tau1 tau2. &0 < h /\ h < &1 / &2 /\ &0 < tau1 /\ tau1 <= tau2
                   ==> ns_q h z tau1 <= ns_q h z tau2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < tau2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `z:real`; `tau1:real`] NS_Q_ROOT) THEN
  MP_TAC(SPECL [`h:real`; `z:real`; `tau2:real`] NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_q h z tau2`,`q2:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`ns_q h z tau1`,`q1:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `z pow 2 / q2 rpow (&1 - &2 * h) < &1` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_QSCALE_ROOT_RATIO THEN EXISTS_TAC `tau2:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `z:real`; `q2:real`; `q1:real`] NS_QSCALE_G_LT) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Part 1: smoothness of (z, tau) |-> q in the half plane tau > 0, by the   *)
(* inverse function theorem applied to the map                              *)
(*   Phi(w) = (w1, w2 - w1^2 w2^(2h))  on  w2 > 0,                          *)
(* whose Jacobian determinant 1 - 2h w1^2 w2^(2h-1) is positive at the      *)
(* points (z, q(z, tau)).  Here Phi(w) is written w - c(w) basis 2.         *)
(* ========================================================================= *)

let ns_qscale_phi = new_definition
 `ns_qscale_phi h (w:real^2) = w - (w$1 pow 2 * w$2 rpow (&2 * h)) % basis 2`;;

let NS_QSCALE_PHI_COMPONENTS = prove
 (`!h w:real^2. ns_qscale_phi h w$1 = w$1 /\
                ns_qscale_phi h w$2 = w$2 - w$1 pow 2 * w$2 rpow (&2 * h)`,
  REWRITE_TAC[ns_qscale_phi; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC);;

let NS_QSCALE_OPEN_S = prove
 (`open {w:real^2 | &0 < w$2}`,
  REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]);;

(* Openness of the time half-space t < 1 (same proof as in other units).     *)
let NS_QSCALE_OPEN_TIME = prove
 (`open {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`,
  MP_TAC(ISPECL [`sndcart:real^(3,1)finite_sum->real^1`; `{y:real^1 | y$1 < &1}`]
         CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; IN_ELIM_THM; drop] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[LINEAR_SNDCART]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of Phi on the half plane.                                      *)
(* ------------------------------------------------------------------------- *)

let NS_QSCALE_C_SMOOTH = prove
 (`!h. smooth_map_on {w:real^2 | &0 < w$2}
                     (\w. lift(w$1 pow 2 * w$2 rpow (&2 * h)))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`{w:real^2 | &0 < w$2}`; `\w:real^2. lift(w$1 pow 2)`;
                 `\w:real^2. lift(w$2 rpow (&2 * h))`] SMOOTH_MAP_ON_LIFT_MUL) THEN
  REWRITE_TAC[LIFT_DROP; NS_QSCALE_OPEN_S] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`{w:real^2 | &0 < w$2}`; `\w:real^2. lift(w$1)`; `2`]
           SMOOTH_MAP_ON_LIFT_POW) THEN
    REWRITE_TAC[LIFT_DROP; NS_QSCALE_OPEN_S] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; NS_QSCALE_OPEN_S];
    MP_TAC(ISPECL [`{w:real^2 | &0 < w$2}`; `\w:real^2. lift(w$2)`; `&2 * h`]
           SMOOTH_MAP_ON_LIFT_RPOW) THEN
    REWRITE_TAC[LIFT_DROP; NS_QSCALE_OPEN_S; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; NS_QSCALE_OPEN_S]]);;

let NS_QSCALE_PHI_SMOOTH = prove
 (`!h. smooth_map_on {w:real^2 | &0 < w$2} (ns_qscale_phi h)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `ns_qscale_phi h =
    (\w:real^2. w - drop(lift(w$1 pow 2 * w$2 rpow (&2 * h))) % basis 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_qscale_phi; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
  REWRITE_TAC[NS_QSCALE_OPEN_S; SMOOTH_MAP_ON_ID] THEN
  MP_TAC(ISPECL [`{w:real^2 | &0 < w$2}`;
                 `\w:real^2. lift(w$1 pow 2 * w$2 rpow (&2 * h))`;
                 `\w:real^2. basis 2:real^2`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  REWRITE_TAC[NS_QSCALE_OPEN_S; NS_QSCALE_C_SMOOTH; SMOOTH_MAP_ON_CONST]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of Phi and its Jacobian determinant.                       *)
(* ------------------------------------------------------------------------- *)

(* A real function of one coordinate, differentiated by the chain rule.      *)
let NS_QSCALE_HAS_DERIVATIVE_COORD_FN = prove
 (`!(g:real->real) g' (a:real^N) k.
     (g has_real_derivative g') (atreal (a$k))
     ==> ((\w. lift(g(w$k))) has_derivative (\v. lift(g' * v$k))) (at a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\w:real^N. lift((g:real->real)(w$k))) = (lift o g o drop) o (\w. lift(w$k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\v:real^N. lift(g' * v$k)) = (\y:real^1. g' % y) o (\v. lift(v$k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN REWRITE_TAC[HAS_DERIVATIVE_LIFT_COMPONENT] THEN
  REWRITE_TAC[GSYM HAS_REAL_FRECHET_DERIVATIVE_AT] THEN ASM_REWRITE_TAC[]);;

let NS_QSCALE_HAS_REAL_DERIVATIVE_SQUARE = prove
 (`!x. ((\x. x pow 2) has_real_derivative &2 * x) (atreal x)`,
  GEN_TAC THEN
  MP_TAC(REAL_DIFF_CONV `((\x. x pow 2) has_real_derivative f') (atreal x)`) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC);;

let NS_QSCALE_C_DERIV = prove
 (`!h a:real^2.
     &0 < a$2
     ==> ((\w:real^2. lift(w$1 pow 2 * w$2 rpow (&2 * h))) has_derivative
          (\k. lift((&2 * a$1 * a$2 rpow (&2 * h)) * k$1 +
                    (a$1 pow 2 * (&2 * h) * a$2 rpow (&2 * h - &1)) * k$2)))
         (at a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:real^2. w$1 pow 2`; `\k:real^2. (&2 * (a:real^2)$1) * k$1`;
                 `\w:real^2. lift(w$2 rpow (&2 * h))`;
                 `\k:real^2. lift(((&2 * h) * (a:real^2)$2 rpow (&2 * h - &1)) * k$2)`;
                 `a:real^2`] HAS_DERIVATIVE_MUL_AT) THEN
  REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`\x:real. x pow 2`; `&2 * (a:real^2)$1`; `a:real^2`; `1`]
             NS_QSCALE_HAS_DERIVATIVE_COORD_FN) THEN
      REWRITE_TAC[NS_QSCALE_HAS_REAL_DERIVATIVE_SQUARE];
      MP_TAC(ISPECL [`\x:real. x rpow (&2 * h)`;
                     `(&2 * h) * (a:real^2)$2 rpow (&2 * h - &1)`; `a:real^2`; `2`]
             NS_QSCALE_HAS_DERIVATIVE_COORD_FN) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_RPOW THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL; GSYM LIFT_ADD; LIFT_EQ] THEN
    REAL_ARITH_TAC]);;

let NS_QSCALE_PHI_DERIV = prove
 (`!h a:real^2.
     &0 < a$2
     ==> (ns_qscale_phi h has_derivative
          (\k. k - ((&2 * a$1 * a$2 rpow (&2 * h)) * k$1 +
                    (a$1 pow 2 * (&2 * h) * a$2 rpow (&2 * h - &1)) * k$2) %
                   basis 2))
         (at a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_qscale_phi h =
    (\w:real^2. w - drop(lift(w$1 pow 2 * w$2 rpow (&2 * h))) % basis 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_qscale_phi; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\k:real^2. k - ((&2 * (a:real^2)$1 * a$2 rpow (&2 * h)) * k$1 +
                     (a$1 pow 2 * (&2 * h) * a$2 rpow (&2 * h - &1)) * k$2) %
                    basis 2) =
    (\k. k - drop(lift((&2 * a$1 * a$2 rpow (&2 * h)) * k$1 +
                       (a$1 pow 2 * (&2 * h) * a$2 rpow (&2 * h - &1)) * k$2)) %
             basis 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN REWRITE_TAC[HAS_DERIVATIVE_ID] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_VMUL_DROP THEN
  MATCH_MP_TAC NS_QSCALE_C_DERIV THEN ASM_REWRITE_TAC[]);;

let NS_QSCALE_DET = prove
 (`!A B. det(matrix(\k:real^2. k - (A * k$1 + B * k$2) % basis 2)) = &1 - B`,
  REWRITE_TAC[DET_2; matrix] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_SUB_COMPONENT;
           VECTOR_MUL_COMPONENT; BASIS_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_QSCALE_PHI_DET = prove
 (`!h a:real^2.
     &0 < a$2
     ==> det(matrix(frechet_derivative (ns_qscale_phi h) (at a))) =
         &1 - a$1 pow 2 * (&2 * h) * a$2 rpow (&2 * h - &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `a:real^2`] NS_QSCALE_PHI_DERIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
  REWRITE_TAC[NS_QSCALE_DET]);;

let NS_QSCALE_ARITH_DET = prove
 (`!h x y. &0 < h /\ h < &1 / &2 /\ &0 <= x * y /\ x * y < &1
           ==> ~(&1 - x * (&2 * h) * y = &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `h * (x * y) <= h * &1` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Smoothness is a local property on open sets.                              *)
(* ------------------------------------------------------------------------- *)

let NS_QSCALE_SMOOTH_LOCAL = prove
 (`!s (f:real^M->real^N).
     open s /\
     (!x. x IN s ==> ?t. open t /\ x IN t /\ t SUBSET s /\ smooth_map_on t f)
     ==> smooth_map_on s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`n:num`; `s:real^M->bool`; `f:real^M->real^N`]
         CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN
  ASM_REWRITE_TAC[smooth_map_on] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Near each point v with v$2 > 0 the map w |-> q(w$1, w$2) is the second    *)
(* component of a local inverse of Phi, by uniqueness of the root.           *)
(* ------------------------------------------------------------------------- *)

let NS_QSCALE_LOCAL_SMOOTH = prove
 (`!h v:real^2.
     &0 < h /\ h < &1 / &2 /\ &0 < v$2
     ==> ?t. open t /\ v IN t /\ t SUBSET {w:real^2 | &0 < w$2} /\
             smooth_map_on t (\w:real^2. lift(ns_q h (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `(v:real^2)$1`; `(v:real^2)$2`] NS_Q_ROOT) THEN
  MP_TAC(SPECL [`h:real`; `(v:real^2)$1`; `(v:real^2)$2`] NS_Q_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_q h ((v:real^2)$1) ((v:real^2)$2)`,`q0:real`) THEN
  GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_qscale_phi h (vector[(v:real^2)$1; q0]) = v` ASSUME_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_QSCALE_PHI_COMPONENTS;
                VECTOR_2] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_qscale_phi h`; `{w:real^2 | &0 < w$2}`;
                 `vector[(v:real^2)$1; q0]:real^2`]
         SMOOTH_INVERSE_FUNCTION_THEOREM) THEN
  ASM_REWRITE_TAC[NS_QSCALE_OPEN_S; NS_QSCALE_PHI_SMOOTH; IN_ELIM_THM;
                  VECTOR_2] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_QSCALE_PHI_DET; VECTOR_2] THEN
    MATCH_MP_TAC NS_QSCALE_ARITH_DET THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real^2->bool` (X_CHOOSE_THEN `u:real^2->bool`
    (X_CHOOSE_THEN `g:real^2->real^2` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [diffeomorphism_on]) THEN
  EXISTS_TAC `u INTER {w:real^2 | &0 < w$2}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[NS_QSCALE_OPEN_S];
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM];
    REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\y:real^2. lift((g:real^2->real^2) y$2)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[NS_QSCALE_OPEN_S];
    ALL_TAC;
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `u:real^2->bool` THEN
    REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `y:real^2` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ((g:real^2->real^2) y)$2` ASSUME_TAC THENL
   [SUBGOAL_THEN `(g:real^2->real^2) y IN {w:real^2 | &0 < w$2}` MP_TAC THENL
     [UNDISCH_TAC `t SUBSET {w:real^2 | &0 < w$2}` THEN
      UNDISCH_TAC `IMAGE (g:real^2->real^2) u = t` THEN
      UNDISCH_TAC `(y:real^2) IN u` THEN SET_TAC[];
      REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_Q_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(MATCH_MP
   (ASSUME `!y:real^2. y IN u ==> ns_qscale_phi h ((g:real^2->real^2) y) = y`)
   (ASSUME `(y:real^2) IN u`)) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_QSCALE_PHI_COMPONENTS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[CONJUNCT1 th] (CONJUNCT2 th)]));;

(* ------------------------------------------------------------------------- *)
(* The smoothness targets.                                                   *)
(* ------------------------------------------------------------------------- *)

let NS_Q_SMOOTH_2D = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on {w:real^2 | &0 < w$2} (\w. lift(ns_q h (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN
  REWRITE_TAC[NS_QSCALE_OPEN_S] THEN X_GEN_TAC `v:real^2` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_QSCALE_LOCAL_SMOOTH THEN ASM_REWRITE_TAC[]);;

(* The affine map z |-> (x3, 1 - t) from space-time to the (z, tau) plane.  *)
let NS_QSCALE_AFFINE_SMOOTH = prove
 (`smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
     (\z. vector[fstcart z$3; &1 - drop(sndcart z)]:real^2)`,
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                 `\z:real^(3,1)finite_sum.
                    vector[fstcart z$3; &1 - drop(sndcart z)]:real^2`]
         SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[NS_QSCALE_OPEN_TIME; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
    REWRITE_TAC[NS_QSCALE_OPEN_TIME] THEN
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    REWRITE_TAC[NS_QSCALE_OPEN_TIME; LINEAR_FSTCART];
    MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                   `\z:real^(3,1)finite_sum. lift(&1)`;
                   `sndcart:real^(3,1)finite_sum->real^1`]
           SMOOTH_MAP_ON_LIFT_SUB) THEN
    REWRITE_TAC[LIFT_DROP; NS_QSCALE_OPEN_TIME; SMOOTH_MAP_ON_CONST] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    REWRITE_TAC[NS_QSCALE_OPEN_TIME; LINEAR_SNDCART]]);;

let NS_QQ_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                         (\z. lift(ns_qq h z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:real^(3,1)finite_sum. lift(ns_qq h z)) =
    (\w:real^2. lift(ns_q h (w$1) (w$2))) o
    (\z:real^(3,1)finite_sum. vector[fstcart z$3; &1 - drop(sndcart z)]:real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_qq; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
  ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S; NS_QSCALE_OPEN_TIME;
               NS_QSCALE_AFFINE_SMOOTH] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2] THEN
  REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

