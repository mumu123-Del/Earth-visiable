(* ========================================================================= *)
(* Unit ns_pf_radial_l82: Lemma 8.2 (NS_LEMMA_8_2), Proposition 8.3          *)
(* (NS_PROP_8_3) and the generic class lemmas (NS_PF_RADIAL_SCLS_RMOM,       *)
(* _MCLS_YMEAN, _MCLS_SUB/_NEG/_LOCAL, _RHOP_MCLS, _RHO_INT, _MOM_PD,        *)
(* _MOM_ITER, _AE_FLAT, ...).  ns_pf_radial.ml (Prop 8.4, Cor 8.5) starts    *)
(* with a needs of this file.                                                *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Units ns_pf_radial_l82 and ns_pf_radial: the radial phase-following       *)
(* inverse of Section 8 of the paper: Lemma 8.2 (the radial primitive T_e,   *)
(* the exact radial identity, supports and the flat cutoff alias A_e),       *)
(* Propositions 8.3 and 8.4 and Corollary 8.5.                               *)
(*                                                                           *)
(* Fragment f0: elementary facts on the radial shift (8.5)                   *)
(*   ns_rshift h n p s = (s, Z, T; H + M (s^d - R^d) v_r)                    *)
(* (composition, self point, torus shifts, the (Z,T) projection) and the     *)
(* graph derivative: along the radial phase path the derivative of a lifted *)
(* field is the chart operator D_r = ns_cop_r applied to it.                 *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_torus.ml";;
needs "src/ns_pf_meanfix.ml";;
needs "src/ns_pf_classes.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Basic identities of the radial shift.                                     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_VEC3_ETA = prove
 (`!x:real^3. vector[x$1; x$2; x$3]:real^3 = x`,
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3]);;

let NS_PF_RADIAL_RSHIFT_FST = prove
 (`!h n (p:real^(3,2)finite_sum) s.
     fstcart(ns_rshift h n p s) = vector[s; (fstcart p)$2; (fstcart p)$3]:real^3 /\
     (fstcart(ns_rshift h n p s))$1 = s /\
     (fstcart(ns_rshift h n p s))$2 = (fstcart p)$2 /\
     (fstcart(ns_rshift h n p s))$3 = (fstcart p)$3`,
  REWRITE_TAC[ns_rshift; FSTCART_PASTECART; VECTOR_3]);;

let NS_PF_RADIAL_RSHIFT_SND = prove
 (`!h n (p:real^(3,2)finite_sum) s.
     sndcart(ns_rshift h n p s) =
     sndcart p + (ns_Mfac h n * (s rpow ns_dr h - (fstcart p)$1 rpow ns_dr h)) % ns_vr`,
  REWRITE_TAC[ns_rshift; SNDCART_PASTECART]);;

let NS_PF_RADIAL_RSHIFT_SELF = prove
 (`!h n (p:real^(3,2)finite_sum). ns_rshift h n p ((fstcart p)$1) = p`,
  REWRITE_TAC[ns_rshift; REAL_SUB_REFL; REAL_MUL_RZERO; VECTOR_MUL_LZERO;
              VECTOR_ADD_RID; NS_PF_RADIAL_VEC3_ETA; PASTECART_FST_SND]);;

let NS_PF_RADIAL_RSHIFT_RSHIFT = prove
 (`!h n (p:real^(3,2)finite_sum) s t.
     ns_rshift h n (ns_rshift h n p t) s = ns_rshift h n p s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_rshift; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3] THEN
  AP_TERM_TAC THEN VECTOR_ARITH_TAC);;

let NS_PF_RADIAL_RSHIFT_TSHIFT = prove
 (`!h n a (p:real^(3,2)finite_sum) s.
     ns_rshift h n (ns_tshift a p) s = ns_tshift a (ns_rshift h n p s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_rshift; ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  AP_TERM_TAC THEN VECTOR_ARITH_TAC);;

let NS_PF_RADIAL_RSHIFT_ZT = prove
 (`!h n (p:real^(3,2)finite_sum) s. ns_zt(ns_rshift h n p s) = ns_zt p`,
  REWRITE_TAC[ns_zt; NS_PF_RADIAL_RSHIFT_FST]);;

(* The (Z,T) point of a chart point, and the radial line through it.        *)
let NS_PF_RADIAL_RSHIFT_PASTECART = prove
 (`!h n (x:real^3) (y:real^2) s.
     ns_rshift h n (pastecart x y) s =
     pastecart (vector[s; x$2; x$3]:real^3)
               (y + (ns_Mfac h n * (s rpow ns_dr h - x$1 rpow ns_dr h)) % ns_vr)`,
  REWRITE_TAC[ns_rshift; FSTCART_PASTECART; SNDCART_PASTECART]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of the radial phase path, and the graph derivative.       *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_BASIS_SLOTS = prove
 (`basis 1:real^(3,2)finite_sum = pastecart (basis 1) (vec 0) /\
   basis 4:real^(3,2)finite_sum = pastecart (vec 0) (basis 1) /\
   basis 5:real^(3,2)finite_sum = pastecart (vec 0) (basis 2)`,
  MP_TAC NS_TI_BASIS_SLOTS THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `1`) (fun th ->
    MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th))) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let NS_PF_RADIAL_PATH_DERIV = prove
 (`!h n (p:real^(3,2)finite_sum) s.
     &0 < s
     ==> ((\x:real^1. ns_rshift h n p (drop x)) has_derivative
          (\dx. drop dx % (basis 1 +
                (ns_Mfac h n * ns_dr h * s rpow (ns_dr h - &1)) %
                (ns_vr$1 % basis 4 + ns_vr$2 % basis 5)))) (at (lift s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rshift; NS_PF_RADIAL_BASIS_SLOTS] THEN
  SUBGOAL_THEN
   `!dx:real^1. drop dx %
       (pastecart (basis 1:real^3) (vec 0:real^2) +
        (ns_Mfac h n * ns_dr h * s rpow (ns_dr h - &1)) %
        (ns_vr$1 % pastecart (vec 0:real^3) (basis 1:real^2) +
         ns_vr$2 % pastecart (vec 0:real^3) (basis 2:real^2))) =
       pastecart (drop dx % basis 1:real^3)
                 ((drop dx * ns_Mfac h n * ns_dr h * s rpow (ns_dr h - &1)) % ns_vr)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    REWRITE_TAC[GSYM PASTECART_CMUL; PASTECART_ADD; VECTOR_MUL_RZERO; VECTOR_ADD_LID;
                VECTOR_ADD_RID; PASTECART_INJ] THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `at (lift s)` HAS_DERIVATIVE_PASTECART) THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x:real^1. vector[drop x; (fstcart(p:real^(3,2)finite_sum))$2; fstcart p$3]:real^3) =
      (\x. drop x % basis 1 + vector[&0; fstcart p$2; fstcart p$3])`
    SUBST1_TAC THENL
     [SIMP_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
               VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o ABS_CONV) [GSYM VECTOR_ADD_RID] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o ABS_CONV) [GSYM VECTOR_ADD_LID] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN
  MP_TAC(SPECL [`s:real`; `ns_dr h`] HAS_REAL_DERIVATIVE_RPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\t. ns_Mfac h n * (t rpow ns_dr h - (fstcart(p:real^(3,2)finite_sum))$1 rpow ns_dr h))
     has_real_derivative (ns_Mfac h n * ns_dr h * s rpow (ns_dr h - &1))) (atreal s)`
  MP_TAC THENL
   [SUBGOAL_THEN `ns_Mfac h n * ns_dr h * s rpow (ns_dr h - &1) =
                  ns_Mfac h n * (ns_dr h * s rpow (ns_dr h - &1) - &0)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`lift o (\t. ns_Mfac h n * (t rpow ns_dr h -
                                (fstcart(p:real^(3,2)finite_sum))$1 rpow ns_dr h)) o drop`;
                 `\v:real^1. drop v % (ns_vr:real^2)`;
                 `\x:real^1. (ns_Mfac h n * ns_dr h * s rpow (ns_dr h - &1)) % x`;
                 `\v:real^1. drop v % (ns_vr:real^2)`;
                 `lift s`] DIFF_CHAIN_AT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF; LIFT_DROP; DROP_CMUL] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

(* Graph derivative: d/ds u(rshift p s) = (D_r u)(rshift p s).               *)
let NS_PF_RADIAL_GRAPH_DERIV = prove
 (`!h n (u:real^(3,2)finite_sum->real^1) (p:real^(3,2)finite_sum) s.
     &0 < s /\ u differentiable (at (ns_rshift h n p s))
     ==> ((\t. drop(u(ns_rshift h n p t))) has_real_derivative
          drop(ns_cop_r h n u (ns_rshift h n p s))) (atreal s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; has_vector_derivative] THEN
  SUBGOAL_THEN
   `lift o (\t. drop((u:real^(3,2)finite_sum->real^1)(ns_rshift h n p t))) o drop =
    u o (\x:real^1. ns_rshift h n p (drop x))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `p:real^(3,2)finite_sum`; `s:real`] NS_PF_RADIAL_PATH_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\x:real^1. ns_rshift h n p (drop x)`; `u:real^(3,2)finite_sum->real^1`;
                 `\dx:real^1. drop dx % (basis 1 +
                    (ns_Mfac h n * ns_dr h * s rpow (ns_dr h - &1)) %
                    (ns_vr$1 % basis 4 + ns_vr$2 % basis 5):real^(3,2)finite_sum)`;
                 `frechet_derivative (u:real^(3,2)finite_sum->real^1) (at (ns_rshift h n p s))`;
                 `lift s`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `dx:real^1` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
  ASM_SIMP_TAC[LINEAR_CMUL; LINEAR_ADD] THEN
  REWRITE_TAC[LIFT_DROP; ns_cop_r; ns_tdir; partial_derivative; NS_PF_RADIAL_RSHIFT_FST]);;

print_string "NS_PF_RADIAL_F0A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: the chart domain (openness, from ns_pf_classes, copied      *)
(* with renamed prefix), radial lines inside it and the vanishing of         *)
(* shell-supported fields near both ends of a radial line; a stretch         *)
(* formula for real integrals, and smoothness of a primitive with a smooth   *)
(* variable upper limit (generic).                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Openness of the chart domain (adapted from NS_PF_CLASSES_OPEN_CDOM, LDOM). *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_OPEN_T = prove
 (`open {x:real^3 | &0 < x$3}`,
  MP_TAC(ISPECL [`&0`; `3`] (INST_TYPE [`:3`,`:N`] OPEN_HALFSPACE_COMPONENT_GT)) THEN
  REWRITE_TAC[real_gt]);;

let NS_PF_RADIAL_LINEAR_ZT = prove
 (`linear (\x:real^3. vector[x$2; x$3]:real^2)`,
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT]);;

let NS_PF_RADIAL_QS_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on {x:real^3 | &0 < x$3} (\x. lift(ns_qs h x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^3. lift(ns_qs h x)) =
    (\w:real^2. lift(ns_q h (w$1) (w$2))) o (\x:real^3. vector[x$2; x$3]:real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_qs; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
  ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S; NS_PF_RADIAL_OPEN_T] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2];
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    REWRITE_TAC[NS_PF_RADIAL_OPEN_T; NS_PF_RADIAL_LINEAR_ZT]]);;

let NS_PF_RADIAL_OPEN_CDOM = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> open(ns_cdom h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_cdom h =
    {x:real^3 | x$1 > &0} INTER
    {x:real^3 | x IN {x:real^3 | &0 < x$3} /\
                lift(ns_qs h x) IN ({y:real^1 | y$1 > inv(&4)} INTER {y:real^1 | y$1 < &4})}`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_cdom; EXTENSION; IN_INTER; IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  REWRITE_TAC[NS_PF_RADIAL_OPEN_T] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN MATCH_MP_TAC NS_PF_RADIAL_QS_SMOOTH THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]]);;

let NS_PF_RADIAL_OPEN_LDOM = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> open(ns_ldom h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ldom] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM; LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

(* ------------------------------------------------------------------------- *)
(* Radial lines in the chart domain, and the two zero ends of a radial line  *)
(* for a field vanishing on the chart domain outside the shell.              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_RSHIFT_LDOM = prove
 (`!h n (p:real^(3,2)finite_sum) s.
     p IN ns_ldom h /\ &0 < s ==> ns_rshift h n p s IN ns_ldom h`,
  REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM; ns_qs; NS_PF_RADIAL_RSHIFT_FST] THEN
  MESON_TAC[]);;

let NS_PF_RADIAL_RSHIFT_SHELL = prove
 (`!h n Xa Xb (p:real^(3,2)finite_sum) s.
     p IN ns_ldom h /\ &0 < s
     ==> (ns_rshift h n p s IN ns_shell h Xa Xb <=>
          Xa < s pow 2 / (&2 * ns_qs h (fstcart p)) /\ s pow 2 / (&2 * ns_qs h (fstcart p)) < Xb)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `p:real^(3,2)finite_sum`; `s:real`] NS_PF_RADIAL_RSHIFT_LDOM) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_shell; ns_ldom; IN_ELIM_THM; ns_Xc] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_qs; NS_PF_RADIAL_RSHIFT_FST]);;

let NS_PF_RADIAL_LDOM_QS = prove
 (`!h (p:real^(3,2)finite_sum).
     p IN ns_ldom h
     ==> &0 < (fstcart p)$1 /\ &0 < (fstcart p)$3 /\
         inv(&4) < ns_qs h (fstcart p) /\ ns_qs h (fstcart p) < &4`,
  REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM]);;

let NS_PF_RADIAL_LINE_ZERO = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^N) (p:real^(3,2)finite_sum) s.
     &0 < Xa /\ Xa < Xb /\ p IN ns_ldom h /\
     (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> g q = vec 0) /\
     &0 < s /\ (s <= min (&1) (Xa / &2) \/ &8 * Xb + &1 <= s)
     ==> g(ns_rshift h n p s) = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_RSHIFT_LDOM; NS_PF_RADIAL_RSHIFT_SHELL] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_LDOM_QS) THEN
  ABBREV_TAC `q = ns_qs h (fstcart(p:real^(3,2)finite_sum))` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &2 * q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[DE_MORGAN_THM; REAL_NOT_LT; REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `s pow 2 <= Xa / &2` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `min (&1) (Xa / &2) pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_POW_2] THEN
        TRANS_TAC REAL_LE_TRANS `&1 * min (&1) (Xa / &2)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= Xa * (&2 * q - inv(&2))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `s pow 2 <= Xa / &2` THEN REAL_ARITH_TAC;
    DISJ2_TAC THEN
    SUBGOAL_THEN `&8 * Xb + &1 <= s pow 2` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `s:real` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_POW_2] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `&0 <= Xb` THENL
     [SUBGOAL_THEN `Xb * (&2 * q) <= Xb * &8` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&8 * Xb + &1 <= s pow 2` THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `Xb * (&2 * q) <= &0` MP_TAC THENL
       [REWRITE_TAC[REAL_ARITH `x * y <= &0 <=> &0 <= --x * y`] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Stretching [0,r] to [0,1].                                                *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_INTEGRAL_STRETCH = prove
 (`!f r. &0 < r /\ f real_integrable_on real_interval[&0,r]
         ==> real_integral (real_interval[&0,r]) f =
             r * real_integral (real_interval[&0,&1]) (\x. f(r * x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REAL_INTEGRABLE_INTEGRAL) THEN
  DISCH_THEN(MP_TAC o SPEC `r:real` o MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_INTEGRAL_STRETCH)) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; IMAGE_STRETCH_REAL_INTERVAL; REAL_LE_INV_EQ; REAL_LT_IMP_LE;
               REAL_INTERVAL_EQ_EMPTY; REAL_ARITH `&0 < r ==> ~(r < &0)`; REAL_MUL_RZERO;
               REAL_MUL_LINV] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < r ==> abs r = r`; REAL_MUL_ASSOC; REAL_MUL_RINV;
               REAL_LT_IMP_NZ; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* A primitive int_0^r(p) G(p, s) ds with a smooth positive upper limit is   *)
(* smooth, and a partial derivative in a direction along which r is          *)
(* stationary passes under the integral sign.                                *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_OPEN_FSTPRE = prove
 (`!U:real^N->bool. open U ==> open {w:real^(N,1)finite_sum | fstcart w IN U}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

let NS_PF_RADIAL_LINE_CONT = prove
 (`!(U:real^N->bool) (G:real^(N,1)finite_sum->real^1) p a b.
     open U /\ smooth_map_on {w | fstcart w IN U} G /\ p IN U
     ==> (\s. drop(G(pastecart p (lift s)))) real_continuous_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
  SUBGOAL_THEN `lift o (\s. drop((G:real^(N,1)finite_sum->real^1)(pastecart p (lift s)))) o drop =
                G o (\x:real^1. pastecart p x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{w:real^(N,1)finite_sum | fstcart w IN U}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART] THEN
      ASM_REWRITE_TAC[]]]);;

let NS_PF_RADIAL_DIFF_PASTECART = prove
 (`!(f:real^M->real^N) (g:real^M->real^P) x.
     f differentiable (at x) /\ g differentiable (at x)
     ==> (\w. pastecart (f w) (g w)) differentiable (at x)`,
  REWRITE_TAC[differentiable] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\h. pastecart ((f':real^M->real^N) h) ((f'':real^M->real^P) h)` THEN
  MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_PD_PASTECART = prove
 (`!(f:real^M->real^N) (g:real^M->real^P) i x.
     f differentiable (at x) /\ g differentiable (at x)
     ==> partial_derivative i (\w. pastecart (f w) (g w)) x =
         pastecart (partial_derivative i f x) (partial_derivative i g x)`,
  REWRITE_TAC[FRECHET_DERIVATIVE_WORKS; partial_derivative] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`at (x:real^M)`; `f:real^M->real^N`; `g:real^M->real^P`;
                 `frechet_derivative (f:real^M->real^N) (at x)`;
                 `frechet_derivative (g:real^M->real^P) (at x)`] HAS_DERIVATIVE_PASTECART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT th]));;

(* A partial derivative in the first slot of G(w, c(w)) when c is stationary. *)
let NS_PF_RADIAL_PD_SLOT1 = prove
 (`!(G:real^(M,P)finite_sum->real^N) (c:real^M->real^P) i p.
     G differentiable (at (pastecart p (c p))) /\ c differentiable (at p) /\
     partial_derivative i c p = vec 0
     ==> partial_derivative i (\w. G(pastecart w (c w))) p =
         frechet_derivative G (at (pastecart p (c p))) (pastecart (basis i) (vec 0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. (G:real^(M,P)finite_sum->real^N)(pastecart w (c w))) =
                G o (\w. pastecart w ((c:real^M->real^P) w))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(\w. pastecart w ((c:real^M->real^P) w)) differentiable (at p)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_DIFF_PASTECART THEN ASM_REWRITE_TAC[DIFFERENTIABLE_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `\w. pastecart w ((c:real^M->real^P) w)`;
                 `G:real^(M,P)finite_sum->real^N`; `p:real^M`] PARTIAL_DERIVATIVE_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`\w:real^M. w`; `c:real^M->real^P`; `i:num`; `p:real^M`]
    NS_PF_RADIAL_PD_PASTECART) THEN
  ASM_REWRITE_TAC[DIFFERENTIABLE_ID; PARTIAL_DERIVATIVE_ID] THEN SIMP_TAC[ETA_AX]);;

let NS_PF_RADIAL_PRIM = prove
 (`!(U:real^N->bool) (G:real^(N,1)finite_sum->real^1) (r:real^N->real).
     open U /\ smooth_map_on {w | fstcart w IN U} G /\
     smooth_map_on U (\p. lift(r p)) /\ (!p. p IN U ==> &0 < r p)
     ==> smooth_map_on U (\p. lift(real_integral (real_interval[&0,r p])
                                     (\s. drop(G(pastecart p (lift s)))))) /\
         !p i. p IN U /\ partial_derivative i (\p. lift(r p)) p = vec 0
               ==> partial_derivative i
                     (\p. lift(real_integral (real_interval[&0,r p])
                                (\s. drop(G(pastecart p (lift s)))))) p =
                   lift(real_integral (real_interval[&0,r p])
                          (\s. drop(partial_derivative i (\w. G(pastecart w (lift s))) p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `W = {w:real^(N,1)finite_sum | fstcart w IN U}` THEN
  SUBGOAL_THEN `open (W:real^(N,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC NS_PF_RADIAL_OPEN_FSTPRE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `kap = \w:real^(N,1)finite_sum.
                 pastecart (fstcart w) (lift(r(fstcart w) * drop(sndcart w)))` THEN
  SUBGOAL_THEN `smooth_map_on W (kap:real^(N,1)finite_sum->real^(N,1)finite_sum) /\
                IMAGE kap W SUBSET W`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "kap" THEN MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`W:real^(N,1)finite_sum->bool`; `\w:real^(N,1)finite_sum. w`]
          SMOOTH_MAP_ON_FSTCART_OPEN) THEN
        ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; o_DEF; ETA_AX];
        MP_TAC(ISPECL [`W:real^(N,1)finite_sum->bool`; `\w:real^(N,1)finite_sum. lift(r(fstcart w))`;
                       `sndcart:real^(N,1)finite_sum->real^1`] SMOOTH_MAP_ON_LIFT_MUL) THEN
        REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [SUBGOAL_THEN `(\w:real^(N,1)finite_sum. lift(r(fstcart w))) =
                        (\p. lift(r p)) o fstcart` SUBST1_TAC THENL
           [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
          MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `U:real^N->bool` THEN
          ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [EXPAND_TAC "W" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
            REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
            MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
            ASM_REWRITE_TAC[LINEAR_FSTCART]];
          MP_TAC(ISPECL [`W:real^(N,1)finite_sum->bool`; `\w:real^(N,1)finite_sum. w`]
            SMOOTH_MAP_ON_SNDCART_OPEN) THEN
          ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; o_DEF; ETA_AX]]];
      EXPAND_TAC "kap" THEN EXPAND_TAC "W" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on W ((G:real^(N,1)finite_sum->real^1) o
                  (kap:real^(N,1)finite_sum->real^(N,1)finite_sum))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `W:real^(N,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`U:real^N->bool`; `W:real^(N,1)finite_sum->bool`; `&0`; `&1`;
                 `(G:real^(N,1)finite_sum->real^1) o
                  (kap:real^(N,1)finite_sum->real^(N,1)finite_sum)`] NS_PARAM_REAL_INTEGRAL_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "W" THEN
    REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "kap" THEN
  REWRITE_TAC[o_THM; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  STRIP_TAC THEN
  (* the integrals over [0, r p] as stretched integrals *)
  SUBGOAL_THEN
   `!p. p IN U
        ==> real_integral (real_interval[&0,r p])
              (\s. drop((G:real^(N,1)finite_sum->real^1)(pastecart p (lift s)))) =
            r p * real_integral (real_interval[&0,&1])
                    (\s. drop(G(pastecart p (lift(r p * s)))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\s. drop((G:real^(N,1)finite_sum->real^1)(pastecart p (lift s)))`;
                   `(r:real^N->real) p`] NS_PF_RADIAL_INTEGRAL_STRETCH) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC NS_PF_RADIAL_LINE_CONT THEN EXISTS_TAC `U:real^N->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "W" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Phi = \w:real^N. lift(real_integral (real_interval[&0,&1])
                                    (\s. drop((G:real^(N,1)finite_sum->real^1)
                                               (pastecart w (lift(r w * s))))))` THEN
  SUBGOAL_THEN
   `!p. p IN U
        ==> lift(real_integral (real_interval[&0,r p])
                   (\s. drop((G:real^(N,1)finite_sum->real^1)(pastecart p (lift s))))) =
            lift(drop(lift(r p)) * drop((Phi:real^N->real^1) p))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Phi" THEN ASM_SIMP_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on U (\p:real^N. lift(drop(lift(r p)) * drop((Phi:real^N->real^1) p)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_MUL THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "Phi" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\p:real^N. lift(drop(lift(r p)) * drop((Phi:real^N->real^1) p))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:real^N`; `i:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`i:num`;
     `\p. lift(real_integral (real_interval[&0,r p])
               (\s. drop((G:real^(N,1)finite_sum->real^1)(pastecart p (lift s)))))`;
     `\p:real^N. lift(drop(lift(r p)) * drop((Phi:real^N->real^1) p))`;
     `U:real^N->bool`; `p:real^N`] PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(\p:real^N. lift(drop(lift(r p)) * drop((Phi:real^N->real^1) p))) =
                (\p. drop(lift(r p)) % Phi p)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_CMUL; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `(\p:real^N. lift(r p)) differentiable (at p) /\
                (Phi:real^N->real^1) differentiable (at p)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `U:real^N->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_MUL; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID; LIFT_DROP] THEN
  (* the integrand: derivative of G(w, r w s) = derivative of G(w, r p s) *)
  SUBGOAL_THEN
   `!t. (G:real^(N,1)finite_sum->real^1) differentiable (at (pastecart p (lift t)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `W:real^(N,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "W" THEN ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. partial_derivative i (\w. (G:real^(N,1)finite_sum->real^1)(pastecart w (lift(r w * s)))) p =
        frechet_derivative G (at (pastecart p (lift(r p * s)))) (pastecart (basis i) (vec 0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`G:real^(N,1)finite_sum->real^1`; `\w:real^N. lift(r w * s)`;
                   `i:num`; `p:real^N`] NS_PF_RADIAL_PD_SLOT1) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\w:real^N. lift(r w * s)) = (\w. s % lift(r w))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL; REAL_MUL_AC]; ALL_TAC] THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_CMUL; PARTIAL_DERIVATIVE_CMUL; VECTOR_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. partial_derivative i (\w. (G:real^(N,1)finite_sum->real^1)(pastecart w (lift t))) p =
        frechet_derivative G (at (pastecart p (lift t))) (pastecart (basis i) (vec 0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`G:real^(N,1)finite_sum->real^1`; `\w:real^N. lift t`;
                   `i:num`; `p:real^N`] NS_PF_RADIAL_PD_SLOT1) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[DIFFERENTIABLE_CONST; PARTIAL_DERIVATIVE_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM LIFT_CMUL] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`\t. drop(frechet_derivative (G:real^(N,1)finite_sum->real^1)
                          (at (pastecart p (lift t))) (pastecart (basis i) (vec 0)))`;
                 `(r:real^N->real) p`] NS_PF_RADIAL_INTEGRAL_STRETCH) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  MP_TAC(ISPECL [`U:real^N->bool`;
                 `\z. frechet_derivative (G:real^(N,1)finite_sum->real^1) (at z)
                        (pastecart (basis i) (vec 0))`;
                 `p:real^N`; `&0`; `(r:real^N->real) p`] NS_PF_RADIAL_LINE_CONT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_FRECHET_DERIVATIVE THEN
  EXPAND_TAC "W" THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `open (W:real^(N,1)finite_sum->bool)` THEN EXPAND_TAC "W" THEN SIMP_TAC[]);;

print_string "NS_PF_RADIAL_F1A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: generic lifted-domain facts copied (with the prefix renamed) *)
(* from the unit ns_pf_classes: smoothness of X on the chart domain,         *)
(* periodicity of partial derivatives, vanishing of partial derivatives of   *)
(* shell-supported fields outside the shell.                                 *)
(* ========================================================================= *)

let NS_PF_RADIAL_CDOM_T = prove
 (`!h. ns_cdom h SUBSET {x:real^3 | &0 < x$3}`,
  REWRITE_TAC[ns_cdom; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let NS_PF_RADIAL_XC_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> smooth_map_on (ns_cdom h) (\x. lift(ns_Xc h x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_cdom h) (\x. lift(ns_qs h x))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_CDOM_T; NS_PF_RADIAL_QS_SMOOTH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_cdom h`; `\x:real^3. lift(drop(lift(x$1)) pow 2)`;
                 `\x:real^3. lift(&2 * drop(lift(ns_qs h x)))`] SMOOTH_MAP_ON_LIFT_DIV) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM; LIFT_DROP; ns_Xc] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ns_cdom h`; `\x:real^3. lift(x$1)`; `2`] SMOOTH_MAP_ON_LIFT_POW) THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM; SMOOTH_MAP_ON_LIFT_COORDINATE; LIFT_DROP];
    MP_TAC(ISPECL [`ns_cdom h`; `&2`; `\x:real^3. lift(ns_qs h x)`] SMOOTH_MAP_ON_LIFT_CMUL) THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM; LIFT_DROP];
    REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC]);;

let NS_PF_RADIAL_XC_CONTINUOUS = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> (\p:real^(3,2)finite_sum. lift(ns_Xc h (fstcart p))) continuous_on ns_ldom h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
  SUBGOAL_THEN
   `(\p:real^(3,2)finite_sum. lift(ns_Xc h (fstcart p))) =
    (\x. lift(ns_Xc h x)) o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_cdom h` THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_OPEN_CDOM; NS_PF_RADIAL_XC_SMOOTH] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_ldom; IN_ELIM_THM];
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; LINEAR_FSTCART]]);;

let NS_PF_RADIAL_ZPER_FST = prove
 (`!(f:real^(3,2)finite_sum->real^N).
     (!p q. fstcart p = fstcart q ==> f p = f q) ==> ns_zper f`,
  REWRITE_TAC[ns_zper; ns_tshift] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[FSTCART_PASTECART]);;

let NS_PF_RADIAL_TSHIFT_ADD = prove
 (`!a (p:real^(3,2)finite_sum). ns_tshift a p = p + pastecart (vec 0) a`,
  REWRITE_TAC[ns_tshift; PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART;
              FSTCART_ADD; SNDCART_ADD; VECTOR_ADD_RID]);;

let NS_PF_RADIAL_ZVEC_NEG = prove
 (`!a. ns_zvec a ==> ns_zvec (--a)`,
  SIMP_TAC[ns_zvec; VECTOR_NEG_COMPONENT; INTEGER_NEG]);;

let NS_PF_RADIAL_TSHIFT_NEG = prove
 (`!a (p:real^(3,2)finite_sum). ns_tshift (--a) (ns_tshift a p) = p`,
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART;
              VECTOR_ARITH `(x + a) + --a = x:real^N`; PASTECART_FST_SND]);;

let NS_PF_RADIAL_ZPER_HAS_DERIVATIVE = prove
 (`!(f:real^(3,2)finite_sum->real^N) D p a.
     ns_zper f /\ ns_zvec a /\ (f has_derivative D) (at (ns_tshift a p))
     ==> (f has_derivative D) (at p)`,
  REWRITE_TAC[ns_zper] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `((f:real^(3,2)finite_sum->real^N) has_derivative D) (at (ns_tshift a p))` THEN
  REWRITE_TAC[NS_PF_RADIAL_TSHIFT_ADD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:real^(3,2)finite_sum->real^N) = (\z. f(z + pastecart (vec 0) a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:real^(3,2)finite_sum` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`z:real^(3,2)finite_sum`; `a:real^2`]) THEN
    ASM_REWRITE_TAC[NS_PF_RADIAL_TSHIFT_ADD] THEN MESON_TAC[];
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSLATION THEN ASM_REWRITE_TAC[]]);;

let NS_PF_RADIAL_ZPER_PARTIAL = prove
 (`!(f:real^(3,2)finite_sum->real^N) i. ns_zper f ==> ns_zper (partial_derivative i f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_zper; partial_derivative] THEN
  MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN DISCH_TAC THEN
  AP_THM_TAC THEN REWRITE_TAC[frechet_derivative] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `D:real^(3,2)finite_sum->real^N` THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_ZPER_HAS_DERIVATIVE THEN EXISTS_TAC `a:real^2` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RADIAL_ZPER_HAS_DERIVATIVE THEN EXISTS_TAC `--a:real^2` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_ZVEC_NEG; NS_PF_RADIAL_TSHIFT_NEG]]);;

let NS_PF_RADIAL_CONTINUOUS_ZERO = prove
 (`!(g:real^M->real^N) p.
     g continuous (at p) /\ (!d. &0 < d ==> ?q. dist(q,p) < d /\ g q = vec 0) ==> g p = vec 0`,
  REWRITE_TAC[continuous_at] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "z")) THEN
  ASM_CASES_TAC `(g:real^M->real^N) p = vec 0` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "c" (MP_TAC o SPEC `norm((g:real^M->real^N) p)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[NORM_POS_LT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d"))) THEN
  USE_THEN "z" (MP_TAC o SPEC `d:real`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:real^M` STRIP_ASSUME_TAC) THEN
  USE_THEN "d" (MP_TAC o SPEC `q:real^M`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[dist; VECTOR_SUB_LZERO; NORM_NEG; REAL_LT_REFL]);;

let NS_PF_RADIAL_RLINE = prove
 (`!h (p:real^(3,2)finite_sum) s.
     fstcart (p + s % pastecart (basis 1:real^3) (vec 0:real^2))$1 = fstcart p$1 + s /\
     fstcart (p + s % pastecart (basis 1:real^3) (vec 0:real^2))$2 = fstcart p$2 /\
     fstcart (p + s % pastecart (basis 1:real^3) (vec 0:real^2))$3 = fstcart p$3 /\
     sndcart (p + s % pastecart (basis 1:real^3) (vec 0:real^2)) = sndcart p /\
     ns_qs h (fstcart (p + s % pastecart (basis 1:real^3) (vec 0:real^2))) = ns_qs h (fstcart p) /\
     dist(p + s % pastecart (basis 1:real^3) (vec 0:real^2), p) = abs s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; FSTCART_PASTECART;
              SNDCART_PASTECART; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_MUL_RZERO;
              VECTOR_ADD_RID; ns_qs] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_MUL_RID] THEN
  REWRITE_TAC[NORM_ARITH `dist(p + x:real^N, p) = norm x`; NORM_MUL; NORM_PASTECART_0] THEN
  SIMP_TAC[NORM_BASIS; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_PARTIAL_VANISH = prove
 (`!h Xa Xb (f:real^(3,2)finite_sum->real^N) i.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) f /\
     (!p. p IN ns_ldom h /\ ~(p IN ns_shell h Xa Xb) ==> f p = vec 0)
     ==> !p. p IN ns_ldom h /\ ~(p IN ns_shell h Xa Xb) ==> partial_derivative i f p = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "van")))) THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_CONTINUOUS_ZERO THEN CONJ_TAC THENL
   [SUBGOAL_THEN `partial_derivative i (f:real^(3,2)finite_sum->real^N) continuous_on ns_ldom h`
    MP_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
      ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT]];
    ALL_TAC] THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  (* local zero: f vanishes on an open set containing q *)
  SUBGOAL_THEN
   `!q O. open O /\ q IN O /\ O SUBSET ns_ldom h /\ (!q'. q' IN O ==> ~(q' IN ns_shell h Xa Xb))
          ==> partial_derivative i (f:real^(3,2)finite_sum->real^N) q = vec 0`
  (LABEL_TAC "loc") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `partial_derivative i (\x:real^(3,2)finite_sum. vec 0:real^N) q` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]] THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `O:real^(3,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `q':real^(3,2)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "van" MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < fstcart(p:real^(3,2)finite_sum)$1 /\ &0 < fstcart p$3 /\
                inv(&4) < ns_qs h (fstcart p) /\ ns_qs h (fstcart p) < &4`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p IN ns_ldom h` THEN REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Xc h (fstcart(p:real^(3,2)finite_sum)) <= Xa \/ Xb <= ns_Xc h (fstcart p)`
  MP_TAC THENL
   [UNDISCH_TAC `~(p IN ns_shell h Xa Xb)` THEN UNDISCH_TAC `p IN ns_ldom h` THEN
    REWRITE_TAC[ns_ldom; ns_shell; IN_ELIM_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `s0 = min (d / &2) (fstcart(p:real^(3,2)finite_sum)$1 / &2)` THEN
  SUBGOAL_THEN `&0 < s0 /\ s0 < d /\ s0 < fstcart(p:real^(3,2)finite_sum)$1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * ns_qs h (fstcart(p:real^(3,2)finite_sum))` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `p + --s0 % pastecart (basis 1:real^3) (vec 0:real^2)` THEN
    REWRITE_TAC[NS_PF_RADIAL_RLINE] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "loc" MATCH_MP_TAC THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | q IN ns_ldom h /\
                                          lift(ns_Xc h (fstcart q)) IN {y:real^1 | y$1 < Xa}}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
      ASM_SIMP_TAC[NS_PF_RADIAL_XC_CONTINUOUS; OPEN_HALFSPACE_COMPONENT_LT];
      REWRITE_TAC[IN_ELIM_THM; ns_ldom; ns_cdom; GSYM drop; LIFT_DROP; NS_PF_RADIAL_RLINE] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `ns_Xc h (fstcart(p:real^(3,2)finite_sum))` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_Xc; NS_PF_RADIAL_RLINE] THEN
      ASM_SIMP_TAC[REAL_LT_DIV2_EQ] THEN
      MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[SUBSET; IN_ELIM_THM];
      REWRITE_TAC[IN_ELIM_THM; ns_shell; GSYM drop; LIFT_DROP] THEN REAL_ARITH_TAC];
    EXISTS_TAC `p + s0 % pastecart (basis 1:real^3) (vec 0:real^2)` THEN
    REWRITE_TAC[NS_PF_RADIAL_RLINE] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "loc" MATCH_MP_TAC THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | q IN ns_ldom h /\
                                          lift(ns_Xc h (fstcart q)) IN {y:real^1 | y$1 > Xb}}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
      ASM_SIMP_TAC[NS_PF_RADIAL_XC_CONTINUOUS; OPEN_HALFSPACE_COMPONENT_GT];
      REWRITE_TAC[IN_ELIM_THM; ns_ldom; ns_cdom; GSYM drop; LIFT_DROP; NS_PF_RADIAL_RLINE;
                  real_gt] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `ns_Xc h (fstcart(p:real^(3,2)finite_sum))` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_Xc; NS_PF_RADIAL_RLINE] THEN
      ASM_SIMP_TAC[REAL_LT_DIV2_EQ] THEN
      MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[SUBSET; IN_ELIM_THM];
      REWRITE_TAC[IN_ELIM_THM; ns_shell; GSYM drop; LIFT_DROP; real_gt] THEN REAL_ARITH_TAC]]);;

let NS_PF_RADIAL_SMOOTH_EMPTY = prove
 (`!f:real^M->real^N. smooth_map_on {} f`,
  REWRITE_TAC[smooth_map_on] THEN
  SUBGOAL_THEN `!n (f:real^M->real^N). continuously_differentiable n {} f`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_0; CONTINUOUS_ON_EMPTY;
                                  CONTINUOUSLY_DIFFERENTIABLE_SUC; NOT_IN_EMPTY] THEN
  GEN_TAC THEN EXISTS_TAC `\(x:real^M) (h:real^M). vec 0:real^N` THEN REWRITE_TAC[]);;

let NS_PF_RADIAL_ZPER_ADD = prove
 (`!(f:real^(3,2)finite_sum->real^N) g. ns_zper f /\ ns_zper g ==> ns_zper (\p. f p + g p)`,
  REWRITE_TAC[ns_zper] THEN MESON_TAC[]);;

let NS_PF_RADIAL_ZPER_CMUL = prove
 (`!(f:real^(3,2)finite_sum->real^N) c. ns_zper f ==> ns_zper (\p. c % f p)`,
  REWRITE_TAC[ns_zper] THEN MESON_TAC[]);;

let NS_PF_RADIAL_ZPER_BILINEAR = prove
 (`!(h:real^P->real^Q->real^R) (f:real^(3,2)finite_sum->real^P) (g:real^(3,2)finite_sum->real^Q).
     ns_zper f /\ ns_zper g ==> ns_zper (\p. h (f p) (g p))`,
  REWRITE_TAC[ns_zper] THEN MESON_TAC[]);;


print_string "NS_PF_RADIAL_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: smoothness of the radial primitives I g (ns_rI) and J g      *)
(* (ns_rJ) of (8.5) on the lifted chart domain, for a smooth field g that   *)
(* vanishes on the chart domain outside the shell, and their slow and torus  *)
(* partial derivatives (directions 2..5) under the integral sign.            *)
(* ========================================================================= *)

(* Zero extension across the axis R = 0 (only used on radial lines).         *)
let ns_pfrad_ze = new_definition
 `ns_pfrad_ze (g:real^(3,2)finite_sum->real^N) (q:real^(3,2)finite_sum) =
    if &0 < (fstcart q)$1 then g q else vec 0`;;

(* ------------------------------------------------------------------------- *)
(* The radial shift as a map of (p, s).                                      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_OPEN_PS = prove
 (`open {w:real^((3,2)finite_sum,1)finite_sum |
           &0 < (fstcart(fstcart w))$1 /\ &0 < drop(sndcart w)}`,
  SUBGOAL_THEN
   `{w:real^((3,2)finite_sum,1)finite_sum | &0 < (fstcart(fstcart w))$1 /\ &0 < drop(sndcart w)} =
    {w | lift((fstcart(fstcart w))$1) IN {y:real^1 | y$1 > &0}} INTER
    {w | sndcart w IN {y:real^1 | y$1 > &0}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN GEN_TAC THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
  REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL]);;

let NS_PF_RADIAL_LINEAR_SMOOTH = prove
 (`!(s:real^M->bool) (f:real^M->real^N). open s /\ linear f ==> smooth_map_on s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_RSHIFT_MAP_SMOOTH = prove
 (`!h n. smooth_map_on {w:real^((3,2)finite_sum,1)finite_sum |
                          &0 < (fstcart(fstcart w))$1 /\ &0 < drop(sndcart w)}
           (\w. ns_rshift h n (fstcart w) (drop(sndcart w)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_rshift] THEN
  ABBREV_TAC `S = {w:real^((3,2)finite_sum,1)finite_sum |
                     &0 < (fstcart(fstcart w))$1 /\ &0 < drop(sndcart w)}` THEN
  SUBGOAL_THEN `open (S:real^((3,2)finite_sum,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[NS_PF_RADIAL_OPEN_PS]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_LINEAR_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL;
                DROP_ADD; DROP_CMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_LINEAR_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:real^((3,2)finite_sum,1)finite_sum->bool`;
     `\w:real^((3,2)finite_sum,1)finite_sum.
         lift(ns_Mfac h n * (drop(sndcart w) rpow ns_dr h -
                             fstcart(fstcart w)$1 rpow ns_dr h))`;
     `\w:real^((3,2)finite_sum,1)finite_sum. ns_vr`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  ASM_REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[LIFT_CMUL; LIFT_SUB] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`S:real^((3,2)finite_sum,1)finite_sum->bool`;
                   `\w:real^((3,2)finite_sum,1)finite_sum. sndcart w`; `ns_dr h`]
      SMOOTH_MAP_ON_LIFT_RPOW) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_LINEAR_SMOOTH THEN ASM_REWRITE_TAC[LINEAR_SNDCART; ETA_AX];
      EXPAND_TAC "S" THEN SIMP_TAC[IN_ELIM_THM]];
    MP_TAC(ISPECL [`S:real^((3,2)finite_sum,1)finite_sum->bool`;
                   `\w:real^((3,2)finite_sum,1)finite_sum. lift(fstcart(fstcart w)$1)`; `ns_dr h`]
      SMOOTH_MAP_ON_LIFT_RPOW) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_LINEAR_SMOOTH THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
      EXPAND_TAC "S" THEN SIMP_TAC[IN_ELIM_THM]]]);;

(* ------------------------------------------------------------------------- *)
(* The zero-extended field on radial lines is jointly smooth in (p, s).     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_OPEN_LDOM_S = prove
 (`!h a. &0 < h /\ h < &1 / &2
         ==> open {w:real^((3,2)finite_sum,1)finite_sum | fstcart w IN ns_ldom h /\ &0 < drop(sndcart w)} /\
             open {w:real^((3,2)finite_sum,1)finite_sum | fstcart w IN ns_ldom h /\ drop(sndcart w) < a}`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN
     `{w:real^((3,2)finite_sum,1)finite_sum | fstcart w IN ns_ldom h /\ &0 < drop(sndcart w)} =
      {w | fstcart w IN ns_ldom h} INTER {w | sndcart w IN {y:real^1 | y$1 > &0}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; GSYM drop; real_gt]; ALL_TAC];
    SUBGOAL_THEN
     `{w:real^((3,2)finite_sum,1)finite_sum | fstcart w IN ns_ldom h /\ drop(sndcart w) < a} =
      {w | fstcart w IN ns_ldom h} INTER {w | sndcart w IN {y:real^1 | y$1 < a}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; GSYM drop]; ALL_TAC]] THEN
  MATCH_MP_TAC OPEN_INTER THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_FSTPRE; NS_PF_RADIAL_OPEN_LDOM] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT] THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_SNDCART]);;

let NS_PF_RADIAL_GLINE_SMOOTH = prove
 (`!h n (g:real^(3,2)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) g
     ==> smooth_map_on {w:real^((3,2)finite_sum,1)finite_sum |
                          fstcart w IN ns_ldom h /\ &0 < drop(sndcart w)}
           (\w. g(ns_rshift h n (fstcart w) (drop(sndcart w))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\w. (g:real^(3,2)finite_sum->real^N)(ns_rshift h n (fstcart w) (drop(sndcart w)))) =
    g o (\w. ns_rshift h n (fstcart w) (drop(sndcart w)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_ldom h` THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM_S; NS_PF_RADIAL_OPEN_LDOM] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_RADIAL_RSHIFT_LDOM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^((3,2)finite_sum,1)finite_sum |
                   &0 < (fstcart(fstcart w))$1 /\ &0 < drop(sndcart w)}` THEN
    REWRITE_TAC[NS_PF_RADIAL_RSHIFT_MAP_SMOOTH] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[NS_PF_RADIAL_LDOM_QS]]);;

let NS_PF_RADIAL_ZE_SMOOTH = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     smooth_map_on (ns_ldom h) g /\
     (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> g q = vec 0)
     ==> smooth_map_on {w:real^((3,2)finite_sum,1)finite_sum | fstcart w IN ns_ldom h}
           (\w. ns_pfrad_ze g (ns_rshift h n (fstcart w) (drop(sndcart w))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_FSTPRE; NS_PF_RADIAL_OPEN_LDOM] THEN
  X_GEN_TAC `w:real^((3,2)finite_sum,1)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN ASM_CASES_TAC `&0 < drop(sndcart(w:real^((3,2)finite_sum,1)finite_sum))` THENL
   [EXISTS_TAC `{w:real^((3,2)finite_sum,1)finite_sum |
                   fstcart w IN ns_ldom h /\ &0 < drop(sndcart w)}` THEN
    EXISTS_TAC `\w. (g:real^(3,2)finite_sum->real^N)
                      (ns_rshift h n (fstcart w) (drop(sndcart w)))` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM_S; NS_PF_RADIAL_GLINE_SMOOTH; IN_ELIM_THM] THEN
    CONJ_TAC THENL [SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
    SIMP_TAC[IN_ELIM_THM; ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST];
    EXISTS_TAC `{w:real^((3,2)finite_sum,1)finite_sum |
                   fstcart w IN ns_ldom h /\ drop(sndcart w) < min (&1) (Xa / &2)}` THEN
    EXISTS_TAC `\w:real^((3,2)finite_sum,1)finite_sum. vec 0:real^N` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM_S; SMOOTH_MAP_ON_CONST; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      SIMP_TAC[SUBSET; IN_ELIM_THM];
      X_GEN_TAC `v:real^((3,2)finite_sum,1)finite_sum` THEN STRIP_TAC THEN
      REWRITE_TAC[ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST] THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^N`;
                     `fstcart(v:real^((3,2)finite_sum,1)finite_sum)`;
                     `drop(sndcart(v:real^((3,2)finite_sum,1)finite_sum))`] NS_PF_RADIAL_LINE_ZERO) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Directional derivatives along lines on which a map is affine, and the    *)
(* slow and torus partial derivatives of the radial shift.                  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_FD_LINE = prove
 (`!(Fm:real^M->real^N) p v u.
     Fm differentiable (at p) /\ (!t. Fm(p + t % v) = Fm p + t % u)
     ==> frechet_derivative Fm (at p) v = u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((Fm:real^M->real^N) has_derivative frechet_derivative Fm (at p)) (at p)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\t:real^1. p + drop t % (v:real^M)`; `Fm:real^M->real^N`;
                 `\d:real^1. drop d % (v:real^M)`;
                 `frechet_derivative (Fm:real^M->real^N) (at p)`; `vec 0:real^1`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[HAS_DERIVATIVE_LINE_PARAM; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID; o_DEF] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`(Fm:real^M->real^N) p`; `u:real^N`; `vec 0:real^1`] HAS_DERIVATIVE_LINE_PARAM) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. (Fm:real^M->real^N) p + drop t % u`;
                 `\x:real^1. frechet_derivative (Fm:real^M->real^N) (at p) (drop x % v)`;
                 `\d:real^1. drop d % (u:real^N)`; `vec 0:real^1`] FRECHET_DERIVATIVE_UNIQUE_AT) THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(MP_TAC o SPEC `lift(&1)`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
  ASM_SIMP_TAC[LINEAR_CMUL; LIFT_DROP; VECTOR_MUL_LID]);;

let NS_PF_RADIAL_RSHIFT_DIFF = prove
 (`!h n (p:real^(3,2)finite_sum) s.
     &0 < (fstcart p)$1 /\ &0 < s ==> (\w. ns_rshift h n w s) differentiable (at p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. ns_rshift h n w s) =
                (\w. ns_rshift h n (fstcart w) (drop(sndcart w))) o
                (\w:real^(3,2)finite_sum. pastecart w (lift s))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_DIFF_PASTECART THEN
    REWRITE_TAC[DIFFERENTIABLE_ID; DIFFERENTIABLE_CONST];
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{w:real^((3,2)finite_sum,1)finite_sum |
                   &0 < (fstcart(fstcart w))$1 /\ &0 < drop(sndcart w)}` THEN
    REWRITE_TAC[NS_PF_RADIAL_OPEN_PS; NS_PF_RADIAL_RSHIFT_MAP_SMOOTH] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]);;

let NS_PF_RADIAL_RSHIFT_PD = prove
 (`!h n (p:real^(3,2)finite_sum) s i.
     &0 < (fstcart p)$1 /\ &0 < s /\ 2 <= i /\ i <= 5
     ==> partial_derivative i (\w. ns_rshift h n w s) p = basis i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative] THEN
  MATCH_MP_TAC NS_PF_RADIAL_FD_LINE THEN ASM_SIMP_TAC[NS_PF_RADIAL_RSHIFT_DIFF] THEN
  X_GEN_TAC `t:real` THEN
  SUBGOAL_THEN `(fstcart(p + t % basis i:real^(3,2)finite_sum))$1 = (fstcart p)$1`
  ASSUME_TAC THENL
   [REWRITE_TAC[FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    SUBGOAL_THEN `(fstcart(basis i:real^(3,2)finite_sum))$1 = &0`
     (fun th -> REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
    SIMP_TAC[fstcart; LAMBDA_BETA; DIMINDEX_3; ARITH; BASIS_COMPONENT; DIMINDEX_FINITE_SUM;
             DIMINDEX_2] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_rshift] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART; FSTCART_ADD; SNDCART_ADD;
              FSTCART_CMUL; SNDCART_CMUL] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; DIMINDEX_2; FORALL_3; FORALL_2; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[fstcart; sndcart; LAMBDA_BETA; DIMINDEX_3; DIMINDEX_2; ARITH; BASIS_COMPONENT;
           DIMINDEX_FINITE_SUM] THEN
  REWRITE_TAC[REAL_ARITH `x + t * &0 = x`] THEN
  REPEAT CONJ_TAC THEN TRY REAL_ARITH_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN TRY REAL_ARITH_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The primitives I and J: representations, smoothness, partial derivatives  *)
(* in the directions 2..5 (Z, T and the torus).                              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_SPIKE0 = prove
 (`!f g a b. (!s. a <= s /\ s <= b /\ ~(s = &0) ==> f s = g s)
     ==> real_integral (real_interval[a,b]) f = real_integral (real_interval[a,b]) g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN
  EXISTS_TAC `{&0}` THEN REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN
  ASM_MESON_TAC[]);;

let NS_PF_RADIAL_BASIS_FST1 = prove
 (`!i. 2 <= i /\ i <= 5 ==> (fstcart(basis i:real^(3,2)finite_sum))$1 = &0`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[fstcart; LAMBDA_BETA; DIMINDEX_3; ARITH; BASIS_COMPONENT; DIMINDEX_FINITE_SUM;
           DIMINDEX_2] THEN
  ASM_ARITH_TAC);;

let NS_PF_RADIAL_PD_R = prove
 (`!i (p:real^(3,2)finite_sum).
     2 <= i /\ i <= 5 ==> partial_derivative i (\p. lift((fstcart p)$1)) p = vec 0`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_LINEAR o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                LIFT_ADD; LIFT_CMUL];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[NS_PF_RADIAL_BASIS_FST1; LIFT_NUM]]);;

(* For s > 0 the slow and torus partials of g(rshift w s) are those of g.    *)
let NS_PF_RADIAL_PD_LINE = prove
 (`!h n (g:real^(3,2)finite_sum->real^N) (p:real^(3,2)finite_sum) s i.
     &0 < (fstcart p)$1 /\ &0 < s /\ 2 <= i /\ i <= 5 /\
     g differentiable (at (ns_rshift h n p s))
     ==> partial_derivative i (\w. g(ns_rshift h n w s)) p =
         partial_derivative i g (ns_rshift h n p s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. (g:real^(3,2)finite_sum->real^N)(ns_rshift h n w s)) =
                g o (\w. ns_rshift h n w s)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `\w. ns_rshift h n w s`; `g:real^(3,2)finite_sum->real^N`;
                 `p:real^(3,2)finite_sum`] PARTIAL_DERIVATIVE_CHAIN) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_RSHIFT_DIFF; NS_PF_RADIAL_RSHIFT_PD] THEN
  REWRITE_TAC[partial_derivative]);;

let NS_PF_RADIAL_RI_ZE = prove
 (`!h n (g:real^(3,2)finite_sum->real^1) p.
     ns_rI h n g p =
     real_integral (real_interval[&0,(fstcart p)$1])
       (\s. drop(ns_pfrad_ze g (ns_rshift h n p s)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_rI] THEN
  MATCH_MP_TAC NS_PF_RADIAL_SPIKE0 THEN
  SIMP_TAC[ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST; REAL_ARITH `&0 <= s /\ ~(s = &0) ==> &0 < s`]);;

let NS_PF_RADIAL_RI_SMOOTH = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     smooth_map_on (ns_ldom h) g /\
     (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> g q = vec 0)
     ==> smooth_map_on (ns_ldom h) (\p. lift(ns_rI h n g p)) /\
         !p i. p IN ns_ldom h /\ 2 <= i /\ i <= 5
               ==> partial_derivative i (\p. lift(ns_rI h n g p)) p =
                   lift(ns_rI h n (partial_derivative i g) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_ldom h`;
                 `\w. ns_pfrad_ze (g:real^(3,2)finite_sum->real^1)
                        (ns_rshift h n (fstcart w) (drop(sndcart w)))`;
                 `\p:real^(3,2)finite_sum. (fstcart p)$1`] NS_PF_RADIAL_PRIM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_ZE_SMOOTH THEN EXISTS_TAC `Xa:real` THEN
      EXISTS_TAC `Xb:real` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_LINEAR_SMOOTH THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
      REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                  LIFT_ADD; LIFT_CMUL];
      MESON_TAC[NS_PF_RADIAL_LDOM_QS]];
    ALL_TAC] THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP; GSYM NS_PF_RADIAL_RI_ZE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `i:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:real^(3,2)finite_sum`; `i:num`]) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_PD_R] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[ns_rI] THEN
  MATCH_MP_TAC NS_PF_RADIAL_SPIKE0 THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN BETA_TAC THEN
  SUBGOAL_THEN `(\w. ns_pfrad_ze (g:real^(3,2)finite_sum->real^1) (ns_rshift h n w s)) =
                (\w. g(ns_rshift h n w s))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST]; ALL_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_PD_LINE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[NS_PF_RADIAL_LDOM_QS]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_RSHIFT_LDOM]);;

let NS_PF_RADIAL_RJ_AB = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1) (p:real^(3,2)finite_sum).
     &0 < Xa /\ Xa < Xb /\ p IN ns_ldom h /\
     (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> g q = vec 0)
     ==> ns_rJ h n g p =
         real_integral (real_interval[min (&1) (Xa / &2),&8 * Xb + &1])
           (\s. drop(g(ns_rshift h n p s)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rJ] THEN
  TRANS_TAC EQ_TRANS
   `real_integral {s | &0 <= s}
      (\s. if s IN real_interval[min (&1) (Xa / &2),&8 * Xb + &1]
           then drop((g:real^(3,2)finite_sum->real^1)(ns_rshift h n p s)) else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`;
                   `p:real^(3,2)finite_sum`; `s:real`] NS_PF_RADIAL_LINE_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[DROP_VEC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_INTEGRAL_RESTRICT_INTER] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_RJ_SMOOTH = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     smooth_map_on (ns_ldom h) g /\
     (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> g q = vec 0)
     ==> smooth_map_on (ns_ldom h) (\p. lift(ns_rJ h n g p)) /\
         !p i. p IN ns_ldom h /\ 2 <= i /\ i <= 5
               ==> partial_derivative i (\p. lift(ns_rJ h n g p)) p =
                   lift(ns_rJ h n (partial_derivative i g) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `a = min (&1) (Xa / &2)` THEN ABBREV_TAC `b = &8 * Xb + &1` THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL [EXPAND_TAC "a" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_ldom h`;
                 `{w:real^((3,2)finite_sum,1)finite_sum |
                     fstcart w IN ns_ldom h /\ &0 < drop(sndcart w)}`; `a:real`; `b:real`;
                 `\w. (g:real^(3,2)finite_sum->real^1)
                        (ns_rshift h n (fstcart w) (drop(sndcart w)))`]
                NS_PARAM_REAL_INTEGRAL_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_OPEN_LDOM_S; NS_PF_RADIAL_GLINE_SMOOTH] THEN
    REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP; IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(f:real^(3,2)finite_sum->real^1) p.
      p IN ns_ldom h /\
      (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> f q = vec 0)
      ==> lift(ns_rJ h n f p) =
          lift(real_integral (real_interval[a,b]) (\s. drop(f(ns_rshift h n p s))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    MATCH_MP_TAC NS_PF_RADIAL_RJ_AB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\p. lift(real_integral (real_interval[a,b])
                         (\s. drop((g:real^(3,2)finite_sum->real^1)(ns_rshift h n p s))))` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `i:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`i:num`; `\p. lift(ns_rJ h n (g:real^(3,2)finite_sum->real^1) p)`;
                 `\p. lift(real_integral (real_interval[a,b])
                         (\s. drop((g:real^(3,2)finite_sum->real^1)(ns_rshift h n p s))))`;
                 `ns_ldom h`; `p:real^(3,2)finite_sum`] PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`partial_derivative i (g:real^(3,2)finite_sum->real^1)`;
                                `p:real^(3,2)finite_sum`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_PARTIAL_VANISH THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
  X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_PD_LINE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL [ASM_MESON_TAC[NS_PF_RADIAL_LDOM_QS]; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN MATCH_MP_TAC NS_PF_RADIAL_RSHIFT_LDOM THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_RADIAL_F3A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: the graph identities D_r I g = g and D_r J g = 0 (Step 2 of  *)
(* the proof of Lemma 8.2), smoothness of T_e f and A_e f on the chart       *)
(* domain, and the exact radial identity (8.7): D_e T_e f = f - A_e f.       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The fundamental theorem of calculus along a radial line.                  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_ZE_LINE_CONT = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1) p a b.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     smooth_map_on (ns_ldom h) g /\
     (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> g q = vec 0) /\
     p IN ns_ldom h
     ==> (\s. drop(ns_pfrad_ze g (ns_rshift h n p s))) real_continuous_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_ldom h`;
                 `\w. ns_pfrad_ze (g:real^(3,2)finite_sum->real^1)
                        (ns_rshift h n (fstcart w) (drop(sndcart w)))`;
                 `p:real^(3,2)finite_sum`; `a:real`; `b:real`] NS_PF_RADIAL_LINE_CONT) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
  MATCH_MP_TAC NS_PF_RADIAL_ZE_SMOOTH THEN
  MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_LINE_FTC = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1) p.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     smooth_map_on (ns_ldom h) g /\
     (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> g q = vec 0) /\
     p IN ns_ldom h
     ==> ((\t. real_integral (real_interval[&0,t]) (\s. drop(g(ns_rshift h n p s))))
          has_real_derivative drop(g p)) (atreal ((fstcart p)$1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (fstcart(p:real^(3,2)finite_sum))$1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_RADIAL_LDOM_QS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. real_integral (real_interval[&0,t])
           (\s. drop((g:real^(3,2)finite_sum->real^1)(ns_rshift h n p s)))) =
    (\t. real_integral (real_interval[&0,t]) (\s. drop(ns_pfrad_ze g (ns_rshift h n p s))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_SPIKE0 THEN
    SIMP_TAC[ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST; REAL_ARITH `&0 <= s /\ ~(s = &0) ==> &0 < s`];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop((g:real^(3,2)finite_sum->real^1) p) =
                (\s. drop(ns_pfrad_ze g (ns_rshift h n p s))) ((fstcart p)$1)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_SELF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. drop(ns_pfrad_ze (g:real^(3,2)finite_sum->real^1) (ns_rshift h n p s))`;
                 `&0`; `(fstcart(p:real^(3,2)finite_sum))$1 + &1`] REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_ZE_LINE_CONT THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(fstcart(p:real^(3,2)finite_sum))$1`) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\u. real_integral (real_interval[&0,u])
                        (\s. drop(ns_pfrad_ze (g:real^(3,2)finite_sum->real^1) (ns_rshift h n p s)))`;
                 `(\s. drop(ns_pfrad_ze (g:real^(3,2)finite_sum->real^1) (ns_rshift h n p s)))
                    ((fstcart(p:real^(3,2)finite_sum))$1)`;
                 `(fstcart(p:real^(3,2)finite_sum))$1`;
                 `real_interval(&0,(fstcart(p:real^(3,2)finite_sum))$1 + &1)`]
                HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
  REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
  EXISTS_TAC `real_interval[&0,(fstcart(p:real^(3,2)finite_sum))$1 + &1]` THEN
  ASM_REWRITE_TAC[REAL_INTERVAL_OPEN_SUBSET_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* D_r I g = g and D_r J g = 0 on the chart domain.                         *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_RI_RSHIFT = prove
 (`!h n (g:real^(3,2)finite_sum->real^1) p t.
     ns_rI h n g (ns_rshift h n p t) =
     real_integral (real_interval[&0,t]) (\s. drop(g(ns_rshift h n p s)))`,
  REWRITE_TAC[ns_rI; NS_PF_RADIAL_RSHIFT_RSHIFT; NS_PF_RADIAL_RSHIFT_FST]);;

let NS_PF_RADIAL_RJ_RSHIFT = prove
 (`!h n (g:real^(3,2)finite_sum->real^1) p t.
     ns_rJ h n g (ns_rshift h n p t) = ns_rJ h n g p`,
  REWRITE_TAC[ns_rJ; NS_PF_RADIAL_RSHIFT_RSHIFT]);;

let NS_PF_RADIAL_RI_DR = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1) p.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     smooth_map_on (ns_ldom h) g /\
     (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> g q = vec 0) /\
     p IN ns_ldom h
     ==> ns_cop_r h n (\p. lift(ns_rI h n g p)) p = g p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (fstcart(p:real^(3,2)finite_sum))$1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_RADIAL_LDOM_QS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `\p. lift(ns_rI h n (g:real^(3,2)finite_sum->real^1) p)`;
                 `p:real^(3,2)finite_sum`; `(fstcart(p:real^(3,2)finite_sum))$1`]
                NS_PF_RADIAL_GRAPH_DERIV) THEN
  ASM_REWRITE_TAC[NS_PF_RADIAL_RSHIFT_SELF; LIFT_DROP; NS_PF_RADIAL_RI_RSHIFT] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`]
      NS_PF_RADIAL_RI_SMOOTH) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_LINE_FTC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM DROP_EQ] THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  EXISTS_TAC `\t. real_integral (real_interval[&0,t])
                    (\s. drop((g:real^(3,2)finite_sum->real^1)(ns_rshift h n p s)))` THEN
  EXISTS_TAC `(fstcart(p:real^(3,2)finite_sum))$1` THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_RJ_DR = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1) p.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     smooth_map_on (ns_ldom h) g /\
     (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> g q = vec 0) /\
     p IN ns_ldom h
     ==> ns_cop_r h n (\p. lift(ns_rJ h n g p)) p = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (fstcart(p:real^(3,2)finite_sum))$1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_RADIAL_LDOM_QS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `\p. lift(ns_rJ h n (g:real^(3,2)finite_sum->real^1) p)`;
                 `p:real^(3,2)finite_sum`; `(fstcart(p:real^(3,2)finite_sum))$1`]
                NS_PF_RADIAL_GRAPH_DERIV) THEN
  ASM_REWRITE_TAC[NS_PF_RADIAL_RSHIFT_SELF; LIFT_DROP; NS_PF_RADIAL_RJ_RSHIFT] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`]
      NS_PF_RADIAL_RJ_SMOOTH) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM DROP_EQ; DROP_VEC] THEN
  MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  EXISTS_TAC `\t:real. ns_rJ h n (g:real^(3,2)finite_sum->real^1) p` THEN
  EXISTS_TAC `(fstcart(p:real^(3,2)finite_sum))$1` THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of a chart function along the R direction.                 *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_LINE1_DERIV = prove
 (`!(phi:real^3->real) (x:real^3).
     (lift o phi) differentiable (at x)
     ==> ((\t. phi(vector[t; x$2; x$3])) has_real_derivative ns_d1 1 phi x) (atreal (x$1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT; ns_d1] THEN
  SUBGOAL_THEN `lift o (\t. (phi:real^3->real)(vector[t; (x:real^3)$2; x$3])) o drop =
                (lift o phi) o (\y:real^1. vector[drop y; x$2; x$3]:real^3)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `((\y:real^1. vector[drop y; (x:real^3)$2; x$3]:real^3) has_derivative
                 (\dy. drop dy % basis 1)) (at (lift(x$1)))` ASSUME_TAC THENL
   [SUBGOAL_THEN `(\y:real^1. vector[drop y; (x:real^3)$2; x$3]:real^3) =
                  (\y. drop y % basis 1 + vector[&0; x$2; x$3])` SUBST1_TAC THENL
     [SIMP_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
               VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o ABS_CONV) [GSYM VECTOR_ADD_RID] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real^1. vector[drop y; (x:real^3)$2; x$3]:real^3`; `lift o (phi:real^3->real)`;
                 `\dy:real^1. drop dy % basis 1:real^3`;
                 `frechet_derivative (lift o (phi:real^3->real)) (at x)`;
                 `lift((x:real^3)$1)`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[LIFT_DROP; NS_PF_RADIAL_VEC3_ETA] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `dy:real^1` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
  ASM_SIMP_TAC[LINEAR_CMUL] THEN REWRITE_TAC[partial_derivative] THEN
  REWRITE_TAC[GSYM LIFT_EQ; LIFT_CMUL; LIFT_DROP] THEN
  REWRITE_TAC[DROP_CMUL; GSYM DROP_EQ] THEN REAL_ARITH_TAC);;

print_string "NS_PF_RADIAL_F4B_LOADED\n";;

print_string "NS_PF_RADIAL_F4A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: smoothness of T_e f and A_e f on the lifted chart domain and *)
(* the exact radial identity (8.7)                                           *)
(*     D_r T_e f + (e / R) T_e f = f - A_e f,                                *)
(* by differentiating along the radial phase path (graph derivative), the   *)
(* fundamental theorem of calculus, and the constancy of J along the path.  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Smooth coefficient functions on the lifted chart domain.                  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_R_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on (ns_ldom h) (\p:real^(3,2)finite_sum. lift((fstcart p)$1))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_LINEAR_SMOOTH THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
  REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              LIFT_ADD; LIFT_CMUL]);;

let NS_PF_RADIAL_RPOW_SMOOTH = prove
 (`!h e. &0 < h /\ h < &1 / &2
         ==> smooth_map_on (ns_ldom h) (\p:real^(3,2)finite_sum. lift((fstcart p)$1 pow e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_ldom h`; `\p:real^(3,2)finite_sum. lift((fstcart p)$1)`; `e:num`]
    SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_R_SMOOTH; LIFT_DROP]);;

let NS_PF_RADIAL_RINV_SMOOTH = prove
 (`!h e. &0 < h /\ h < &1 / &2
         ==> smooth_map_on (ns_ldom h) (\p:real^(3,2)finite_sum. lift(inv((fstcart p)$1 pow e)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_ldom h`; `\p:real^(3,2)finite_sum. lift((fstcart p)$1 pow e)`]
    SMOOTH_MAP_ON_LIFT_INV) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_RPOW_SMOOTH; LIFT_DROP] THEN
  DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_POW_NZ THEN ASM_MESON_TAC[NS_PF_RADIAL_LDOM_QS; REAL_LT_IMP_NZ]);;

let NS_PF_RADIAL_GE_ADM = prove
 (`!h Xa Xb e (f:real^(3,2)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) f /\
     (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> f q = vec 0)
     ==> smooth_map_on (ns_ldom h) (\q. ((fstcart q)$1 pow e) % f q) /\
         (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> ((fstcart q)$1 pow e) % f q = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[VECTOR_MUL_RZERO] THEN
  MP_TAC(ISPECL [`ns_ldom h`; `\p:real^(3,2)finite_sum. lift((fstcart p)$1 pow e)`;
                 `f:real^(3,2)finite_sum->real^N`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_RPOW_SMOOTH; LIFT_DROP; ETA_AX]);;

let NS_PF_RADIAL_FST_SMOOTH = prove
 (`!h (u:real^3->real^N).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_cdom h) u
     ==> smooth_map_on (ns_ldom h) (\p. u(fstcart p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. (u:real^3->real^N)(fstcart p)) = u o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_cdom h` THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_OPEN_CDOM] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_ldom; IN_ELIM_THM];
    MATCH_MP_TAC NS_PF_RADIAL_LINEAR_SMOOTH THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; LINEAR_FSTCART]]);;

let NS_PF_RADIAL_CHIMX_SMOOTH = prove
 (`!h (chim:real->real).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (:real^1) (lift o chim o drop)
     ==> smooth_map_on (ns_cdom h) (\x. lift(chim(ns_Xc h x))) /\
         smooth_map_on (ns_cdom h) (\x. lift(ns_d1 1 (\x. chim(ns_Xc h x)) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_cdom h) (\x. lift(chim(ns_Xc h x)))` ASSUME_TAC THENL
   [SUBGOAL_THEN `(\x. lift((chim:real->real)(ns_Xc h x))) =
                  (lift o chim o drop) o (\x. lift(ns_Xc h x))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM; OPEN_UNIV; SUBSET_UNIV; NS_PF_RADIAL_XC_SMOOTH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_d1; LIFT_DROP] THEN
  SUBGOAL_THEN `lift o (\x. (chim:real->real)(ns_Xc h x)) = (\x. lift(chim(ns_Xc h x)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. partial_derivative 1 (\x. lift((chim:real->real)(ns_Xc h x))) x) =
    partial_derivative 1 (\x. lift(chim(ns_Xc h x)))`
  SUBST1_TAC THENL [REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM]);;

(* ------------------------------------------------------------------------- *)
(* T_e f and A_e f as explicit combinations, and their smoothness.           *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_TE_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1).
     ns_Te c g n e f =
     (\p. drop(lift(inv((fstcart p)$1 pow e))) %
          (lift(ns_rI (ns69_h c) n (\q. ((fstcart q)$1 pow e) % f q) p) -
           drop(lift(ns69g_chim g (ns_Xc (ns69_h c) (fstcart p)))) %
           lift(ns_rJ (ns69_h c) n (\q. ((fstcart q)$1 pow e) % f q) p)))`,
  REWRITE_TAC[FUN_EQ_THM; ns_Te; ns_rIc; LIFT_DROP; LIFT_SUB; LIFT_CMUL]);;

let NS_PF_RADIAL_AE_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1).
     ns_Ae c g n e f =
     (\p. drop(lift(inv((fstcart p)$1 pow e))) %
          (drop(lift(ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) (fstcart p))) %
           lift(ns_rJ (ns69_h c) n (\q. ((fstcart q)$1 pow e) % f q) p)))`,
  REWRITE_TAC[FUN_EQ_THM; ns_Ae; LIFT_DROP; LIFT_CMUL; REAL_MUL_ASSOC]);;

let NS_PF_RADIAL_TE_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1).
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c /\
     smooth_map_on (:real^1) (lift o ns69g_chim g o drop) /\
     smooth_map_on (ns_ldom (ns69_h c)) f /\
     (!q. q IN ns_ldom (ns69_h c) /\ ~(q IN ns_cshell c) ==> f q = vec 0)
     ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_Te c g n e f) /\
         smooth_map_on (ns_ldom (ns69_h c)) (ns_Ae c g n e f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cshell] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `e:num`; `f:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_GE_ADM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                 `\q:real^(3,2)finite_sum. ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q`]
    NS_PF_RADIAL_RI_SMOOTH) THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                 `\q:real^(3,2)finite_sum. ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q`]
    NS_PF_RADIAL_RJ_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69g_chim g`] NS_PF_RADIAL_CHIMX_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_RADIAL_TE_EQ; NS_PF_RADIAL_AE_EQ] THEN
  SUBGOAL_THEN `open(ns_ldom(ns69_h c))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c))
                  (\p:real^(3,2)finite_sum. lift(ns69g_chim g (ns_Xc (ns69_h c) (fstcart p)))) /\
                smooth_map_on (ns_ldom (ns69_h c))
                  (\p:real^(3,2)finite_sum.
                     lift(ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) (fstcart p)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_FST_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN ORELSE
         MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN ORELSE CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_RINV_SMOOTH]);;

(* ------------------------------------------------------------------------- *)
(* The exact radial identity (8.7).                                          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_TE_ARITH = prove
 (`!R e f0 c0 J0 I0 chi.
     &0 < R
     ==> inv(R pow e) * (R pow e * f0 - c0 * J0) +
         --(&e * R pow (e - 1) * &1) / R pow e pow 2 * (I0 - chi * J0) +
         &e / R * (inv(R pow e) * (I0 - chi * J0)) =
         f0 - inv(R pow e) * c0 * J0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  STRUCT_CASES_TAC(SPEC `e:num` num_CASES) THENL
   [REWRITE_TAC[real_pow; REAL_MUL_LZERO; REAL_NEG_0; real_div; REAL_MUL_LZERO;
                REAL_INV_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC n - 1 = n`; real_pow] THEN
  SUBGOAL_THEN `&0 < R pow n` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  UNDISCH_TAC `&0 < R pow n` THEN UNDISCH_TAC `&0 < R` THEN
  SPEC_TAC(`R pow n`,`P:real`) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(R = &0) /\ ~(P = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

let NS_PF_RADIAL_DERIV_COMBO = prove
 (`!A A' B B' C C' J0 R.
     (A has_real_derivative A') (atreal R) /\
     (B has_real_derivative B') (atreal R) /\
     (C has_real_derivative C') (atreal R)
     ==> ((\t. A t * (B t - C t * J0)) has_real_derivative
          A R * (B' - C' * J0) + A' * (B R - C R * J0)) (atreal R)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`A:real->real`; `A':real`; `\t:real. B t - C t * J0`;
                 `B' - C' * J0`; `R:real`] HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_ATREAL THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_INVPOW_DERIV = prove
 (`!e R. &0 < R
         ==> ((\t. inv(t pow e)) has_real_derivative
              --(&e * R pow (e - 1) * &1) / R pow e pow 2) (atreal R)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t:real. t pow e`; `&e * R pow (e - 1) * &1`; `R:real`]
    HAS_REAL_DERIVATIVE_INV_ATREAL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ] THEN
  MP_TAC(ISPECL [`\t:real. t`; `&1`; `R:real`; `e:num`] HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ID]);;

let NS_PF_RADIAL_TE_IDENTITY = prove
 (`!(c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1) p.
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c /\
     smooth_map_on (:real^1) (lift o ns69g_chim g o drop) /\
     smooth_map_on (ns_ldom (ns69_h c)) f /\
     (!q. q IN ns_ldom (ns69_h c) /\ ~(q IN ns_cshell c) ==> f q = vec 0) /\
     p IN ns_ldom (ns69_h c)
     ==> ns_cop_r (ns69_h c) n (ns_Te c g n e f) p + (&e / (fstcart p)$1) % ns_Te c g n e f p =
         f p - ns_Ae c g n e f p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_LDOM_QS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `e:num`; `f:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_TE_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `J0 = ns_rJ (ns69_h c) n
                     (\q:real^(3,2)finite_sum. ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q) p` THEN
  ABBREV_TAC `R = (fstcart(p:real^(3,2)finite_sum))$1` THEN
  ABBREV_TAC `Bf = \t. real_integral (real_interval[&0,t])
                          (\s. s pow e * drop((f:real^(3,2)finite_sum->real^1)
                                                (ns_rshift (ns69_h c) n p s)))` THEN
  ABBREV_TAC `Cf = \t. ns69g_chim g (ns_Xc (ns69_h c)
                          (vector[t; (fstcart(p:real^(3,2)finite_sum))$2; (fstcart p)$3]))` THEN
  ABBREV_TAC `Dchi = ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) (fstcart(p:real^(3,2)finite_sum))` THEN
  (* the radial phase path *)
  SUBGOAL_THEN
   `(\t. drop(ns_Te c g n e (f:real^(3,2)finite_sum->real^1) (ns_rshift (ns69_h c) n p t))) =
    (\t. inv(t pow e) * ((Bf:real->real) t - (Cf:real->real) t * J0))`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Bf"; "Cf"; "J0"] THEN
    REWRITE_TAC[FUN_EQ_THM; ns_Te; ns_rIc; NS_PF_RADIAL_RI_RSHIFT; NS_PF_RADIAL_RJ_RSHIFT;
                NS_PF_RADIAL_RSHIFT_FST; DROP_CMUL; LIFT_DROP];
    ALL_TAC] THEN
  (* derivative of the path function, computed in two ways *)
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns_Te c g n e (f:real^(3,2)finite_sum->real^1)`;
                 `p:real^(3,2)finite_sum`; `R:real`] NS_PF_RADIAL_GRAPH_DERIV) THEN
  EXPAND_TAC "R" THEN ASM_REWRITE_TAC[NS_PF_RADIAL_RSHIFT_SELF] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom(ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `((Bf:real->real) has_real_derivative R pow e * drop((f:real^(3,2)finite_sum->real^1) p))
    (atreal R)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                   `\q:real^(3,2)finite_sum. ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q`;
                   `p:real^(3,2)finite_sum`] NS_PF_RADIAL_LINE_FTC) THEN
    MAP_EVERY EXPAND_TAC ["Bf"; "R"] THEN
    REWRITE_TAC[NS_PF_RADIAL_RSHIFT_FST; DROP_CMUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_GE_ADM THEN
    ASM_REWRITE_TAC[GSYM ns_cshell];
    ALL_TAC] THEN
  SUBGOAL_THEN `((Cf:real->real) has_real_derivative Dchi) (atreal R)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Cf"; "Dchi"; "R"] THEN
    MATCH_MP_TAC NS_PF_RADIAL_LINE1_DERIV THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_cdom(ns69_h c)` THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns69g_chim g`] NS_PF_RADIAL_CHIMX_SMOOTH) THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM; o_DEF] THEN DISCH_TAC THEN
    UNDISCH_TAC `p IN ns_ldom (ns69_h c)` THEN SIMP_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t:real. inv(t pow e)`;
                 `--(&e * R pow (e - 1) * &1) / R pow e pow 2`;
                 `Bf:real->real`; `R pow e * drop((f:real^(3,2)finite_sum->real^1) p)`;
                 `Cf:real->real`; `Dchi:real`; `J0:real`; `R:real`] NS_PF_RADIAL_DERIV_COMBO) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_INVPOW_DERIV] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `drop(ns_cop_r (ns69_h c) n (ns_Te c g n e (f:real^(3,2)finite_sum->real^1)) p) =
    inv(R pow e) * (R pow e * drop(f p) - Dchi * J0) +
    --(&e * R pow (e - 1) * &1) / R pow e pow 2 * ((Bf:real->real) R - (Cf:real->real) R * J0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    EXISTS_TAC `\t. inv(t pow e) * ((Bf:real->real) t - (Cf:real->real) t * J0)` THEN
    EXISTS_TAC `R:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `drop(ns_Te c g n e (f:real^(3,2)finite_sum->real^1) p) =
    inv(R pow e) * ((Bf:real->real) R - (Cf:real->real) R * J0) /\
    drop(ns_Ae c g n e f p) = inv(R pow e) * Dchi * J0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Bf"; "Cf"; "J0"; "Dchi"; "R"] THEN
    REWRITE_TAC[ns_Te; ns_Ae; ns_rIc; ns_rI; DROP_CMUL; LIFT_DROP; NS_PF_RADIAL_VEC3_ETA;
                NS_PF_RADIAL_RSHIFT_FST; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_SUB; DROP_CMUL] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`R:real`; `e:num`; `drop((f:real^(3,2)finite_sum->real^1) p)`; `Dchi:real`;
                `J0:real`; `(Bf:real->real) R`; `(Cf:real->real) R`] NS_PF_RADIAL_TE_ARITH) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

print_string "NS_PF_RADIAL_F5A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: the two elementary clauses of Lemma 8.2: the primitive keeps *)
(* the (Z,T) projection of the support of its source, and the cutoff alias   *)
(* of a torus-independent source with zero weighted moment vanishes.         *)
(* ========================================================================= *)

let NS_PF_RADIAL_TE_SUPPORT = prove
 (`!(c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1) p.
     (!q. ns_zt q = ns_zt p ==> f q = vec 0) ==> ns_Te c g n e f p = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. (\q:real^(3,2)finite_sum. ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q)
          (ns_rshift (ns69_h c) n p s) = vec 0`
  ASSUME_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ns_rshift (ns69_h c) n p s`) THEN
    REWRITE_TAC[NS_PF_RADIAL_RSHIFT_ZT] THEN SIMP_TAC[VECTOR_MUL_RZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_Te; ns_rIc; ns_rI; ns_rJ; DROP_VEC; REAL_INTEGRAL_0; REAL_MUL_RZERO;
                  REAL_SUB_REFL; LIFT_NUM; VECTOR_MUL_RZERO]);;

(* A torus-independent field equals its torus mean.                          *)
let NS_PF_RADIAL_YMEAN_CONST = prove
 (`!(f:real^(3,2)finite_sum->real^N) x y.
     (!a. f(pastecart x (y + a)) = f(pastecart x y))
     ==> ns_ymean f x = f(pastecart x y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN
  TRANS_TAC EQ_TRANS
   `integral (interval[vec 0:real^2,vec 1]) (\z:real^2. (f:real^(3,2)finite_sum->real^N)(pastecart x y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z - y:real^2`) THEN
    REWRITE_TAC[VECTOR_ARITH `y + z - y:real^2 = z`];
    REWRITE_TAC[INTEGRAL_CONST; CONTENT_UNIT; VECTOR_MUL_LID]]);;

let NS_PF_RADIAL_LINE_YMEAN = prove
 (`!h n (f:real^(3,2)finite_sum->real^N) p s.
     p IN ns_ldom h /\ &0 < s /\
     (!q a. q IN ns_ldom h ==> f(ns_tshift a q) = f q)
     ==> f(ns_rshift h n p s) =
         ns_ymean f (vector[s; (fstcart p)$2; (fstcart p)$3])`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `y' = sndcart(ns_rshift h n (p:real^(3,2)finite_sum) s)` THEN
  SUBGOAL_THEN `ns_rshift h n (p:real^(3,2)finite_sum) s =
                pastecart (vector[s; (fstcart p)$2; (fstcart p)$3]) y'`
  SUBST1_TAC THENL
   [EXPAND_TAC "y'" THEN REWRITE_TAC[GSYM NS_PF_RADIAL_RSHIFT_FST; PASTECART_FST_SND];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_RADIAL_YMEAN_CONST THEN
  X_GEN_TAC `a:real^2` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`pastecart (vector[s; (fstcart(p:real^(3,2)finite_sum))$2; (fstcart p)$3]:real^3) (y':real^2)`;
    `a:real^2`]) THEN
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `pastecart (vector[s; (fstcart(p:real^(3,2)finite_sum))$2; (fstcart p)$3]:real^3) y' =
                ns_rshift h n p s` SUBST1_TAC THENL
   [EXPAND_TAC "y'" THEN REWRITE_TAC[GSYM NS_PF_RADIAL_RSHIFT_FST; PASTECART_FST_SND];
    MATCH_MP_TAC NS_PF_RADIAL_RSHIFT_LDOM THEN ASM_REWRITE_TAC[]]);;

let NS_PF_RADIAL_AE_YINDEP = prove
 (`!(c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1) p.
     p IN ns_ldom (ns69_h c) /\
     (!q a. q IN ns_ldom (ns69_h c) ==> f(ns_tshift a q) = f q) /\
     ns_rmom e f (ns_zt p) = &0
     ==> ns_Ae c g n e f p = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_rJ (ns69_h c) n (\q:real^(3,2)finite_sum. ((fstcart q)$1 pow e) % f q) p =
    ns_rmom e (f:real^(3,2)finite_sum->real^1) (ns_zt p)`
  (fun th -> ASM_REWRITE_TAC[th; ns_Ae; REAL_MUL_RZERO; LIFT_NUM]) THEN
  REWRITE_TAC[ns_rJ; ns_rmom; ns_zt; VECTOR_2] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN REWRITE_TAC[DROP_CMUL; NS_PF_RADIAL_RSHIFT_FST] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC NS_PF_RADIAL_LINE_YMEAN THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_RADIAL_F6A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: the class calculus of M_alpha (sums, products, partial       *)
(* derivatives, multipliers, exponents), band factors (rho_g, d_r, Mfac),    *)
(* shell R range and R-power jets, copied with the prefix renamed from the   *)
(* unit ns_pf_classes.                                                       *)
(* ========================================================================= *)

let NS_PF_RADIAL_PARTIAL_BILINEAR = prove
 (`!(h:real^P->real^Q->real^R) (f:real^M->real^P) (g:real^M->real^Q) i x.
    bilinear h /\ f differentiable (at x) /\ g differentiable (at x)
    ==> partial_derivative i (\y. h (f y) (g y)) x =
        h (f x) (partial_derivative i g x) + h (partial_derivative i f x) (g x)`,
  REWRITE_TAC[FRECHET_DERIVATIVE_WORKS; partial_derivative] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real^P->real^Q->real^R`; `f:real^M->real^P`; `g:real^M->real^Q`;
                 `frechet_derivative (f:real^M->real^P) (at x)`;
                 `frechet_derivative (g:real^M->real^Q) (at x)`; `x:real^M`]
         HAS_DERIVATIVE_BILINEAR_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT th]));;

let NS_PF_RADIAL_PARTIAL_BILINEAR_OPEN = prove
 (`!(h:real^P->real^Q->real^R) (U:real^M->bool) (f:real^M->real^P) (g:real^M->real^Q) i.
    bilinear h /\ open U /\ smooth_map_on U f /\ smooth_map_on U g
    ==> !y. y IN U
            ==> partial_derivative i (\y. h (f y) (g y)) y =
                h (f y) (partial_derivative i g y) + h (partial_derivative i f y) (g y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_PARTIAL_BILINEAR THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `U:real^M->bool` THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_LEIBNIZ_ARITH = prove
 (`!m K A B a b. &0 <= K /\ &0 <= a /\ a <= A /\ &0 <= b /\ b <= B
                 ==> K * a * b <= &2 pow m * K * A * B`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `K * A * B:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE; ARITH_RULE `1 <= 2`] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_RADIAL_LEIBNIZ_AT = prove
 (`!m (h:real^P->real^Q->real^R) K (U:real^M->bool) x.
    open U /\ x IN U /\ bilinear h /\ &0 <= K /\
    (!u v. norm(h u v) <= K * norm u * norm v)
    ==> !(f:real^M->real^P) (g:real^M->real^Q) A B.
          smooth_map_on U f /\ smooth_map_on U g /\
          (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m
               ==> norm(iterated_partial l f x) <= A) /\
          (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m
               ==> norm(iterated_partial l g x) <= B)
          ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m
                  ==> norm(iterated_partial l (\y. h (f y) (g y)) x) <= &2 pow m * K * A * B`,
  INDUCT_TAC THENL
   [MAP_EVERY X_GEN_TAC [`h:real^P->real^Q->real^R`; `K:real`; `U:real^M->bool`; `x:real^M`] THEN
    STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`f:real^M->real^P`; `g:real^M->real^Q`; `A:real`; `B:real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "bf") (LABEL_TAC "bg")))) THEN
    SUBGOAL_THEN `norm((f:real^M->real^P) x) <= A /\ norm((g:real^M->real^Q) x) <= B`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "bf" (MP_TAC o SPEC `[]:num list`);
        USE_THEN "bg" (MP_TAC o SPEC `[]:num list`)] THEN
      REWRITE_TAC[ALL; LENGTH; LE_0; iterated_partial];
      ALL_TAC] THEN
    REWRITE_TAC[LE; LENGTH_EQ_NIL] THEN X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[iterated_partial] THEN
    TRANS_TAC REAL_LE_TRANS `K * norm((f:real^M->real^P) x) * norm((g:real^M->real^Q) x)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_LEIBNIZ_ARITH THEN
    ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:real^P->real^Q->real^R`; `K:real`; `U:real^M->bool`; `x:real^M`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:real^M->real^P`; `g:real^M->real^Q`; `A:real`; `B:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "bf") (LABEL_TAC "bg")))) THEN
  SUBGOAL_THEN `norm((f:real^M->real^P) x) <= A /\ norm((g:real^M->real^Q) x) <= B`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "bf" (MP_TAC o SPEC `[]:num list`);
      USE_THEN "bg" (MP_TAC o SPEC `[]:num list`)] THEN
    REWRITE_TAC[ALL; LENGTH; LE_0; iterated_partial];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN
  DISJ_CASES_THEN MP_TAC (SPEC `l:num list` NS_JET_LIST_CASES_SNOC) THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[iterated_partial] THEN DISCH_THEN(K ALL_TAC) THEN
    TRANS_TAC REAL_LE_TRANS `K * norm((f:real^M->real^P) x) * norm((g:real^M->real^Q) x)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_LEIBNIZ_ARITH THEN
    ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l':num list`; `i:num`] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH; NS_JET_ITERATED_PARTIAL_SNOC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l' (partial_derivative i (\y. (h:real^P->real^Q->real^R) ((f:real^M->real^P) y) ((g:real^M->real^Q) y))) x =
    iterated_partial l' (\y. h (f y) (partial_derivative i g y)) x +
    iterated_partial l' (\y. h (partial_derivative i f y) (g y)) x`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `iterated_partial l'
        (\y. (h:real^P->real^Q->real^R) ((f:real^M->real^P) y) (partial_derivative i (g:real^M->real^Q) y) +
             h (partial_derivative i f y) (g y)) x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `U:real^M->bool` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_PARTIAL_BILINEAR_OPEN THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l':num list`; `U:real^M->bool`;
                     `\y. (h:real^P->real^Q->real^R) ((f:real^M->real^P) y) (partial_derivative i (g:real^M->real^Q) y)`;
                     `\y. (h:real^P->real^Q->real^R) (partial_derivative i (f:real^M->real^P) y) ((g:real^M->real^Q) y)`]
             NS_JET_ITERATED_PARTIAL_ADD) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_BILINEAR_OPEN THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
        DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow SUC m * K * A * B = &2 pow m * K * A * B + &2 pow m * K * A * B`
  SUBST1_TAC THENL [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:real^R) <= A /\ norm(b:real^R) <= B ==> norm(a + b) <= A + B`) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`h:real^P->real^Q->real^R`; `K:real`; `U:real^M->bool`; `x:real^M`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`f:real^M->real^P`; `partial_derivative i (g:real^M->real^Q)`;
                               `A:real`; `B:real`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
        X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN USE_THEN "bf" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN
        REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN USE_THEN "bg" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    FIRST_X_ASSUM(MP_TAC o SPECL [`h:real^P->real^Q->real^R`; `K:real`; `U:real^M->bool`; `x:real^M`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`partial_derivative i (f:real^M->real^P)`; `g:real^M->real^Q`;
                               `A:real`; `B:real`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
        ASM_REWRITE_TAC[];
        X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN
        REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN USE_THEN "bf" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC;
        X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN USE_THEN "bg" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let NS_PF_RADIAL_MULTI_FINITE = prove
 (`!d m. FINITE {l:num list | ALL (\i. 1 <= i /\ i <= d) l /\ LENGTH l <= m}`,
  GEN_TAC THEN INDUCT_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{[]:num list}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING; LE; LENGTH_EQ_NIL] THEN MESON_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `([]:num list) INSERT
                IMAGE (\p:num#(num list). CONS (FST p) (SND p))
                  ((1..d) CROSS {l:num list | ALL (\i. 1 <= i /\ i <= d) l /\ LENGTH l <= m})` THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_NUMSEG] THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; LENGTH; NOT_CONS_NIL; CONS_11; LE_SUC] THEN
    MESON_TAC[]]);;

let NS_PF_RADIAL_FINITE_MERGE = prove
 (`!(P:B->real->num->bool) k.
    FINITE k /\
    (!j C C' b b'. P j C b /\ C <= C' /\ b <= b' ==> P j C' b') /\
    (!j. j IN k ==> ?C b. P j C b)
    ==> ?C b. &0 <= C /\ !j. j IN k ==> P j C b`,
  GEN_TAC THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mono") MP_TAC)) THEN
  UNDISCH_TAC `FINITE(k:B->bool)` THEN SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
    REWRITE_TAC[NOT_IN_EMPTY; REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `k:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(LABEL_TAC "ex") THEN
  REMOVE_THEN "IH" MP_TAC THEN ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "ex" (MP_TAC o SPEC `a:B`) THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_TAC `b2:num`)) THEN
  MAP_EVERY EXISTS_TAC [`max C1 C2`; `MAX b1 b2`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `j:B` THEN STRIP_TAC THENL
   [USE_THEN "mono" MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`C2:real`; `b2:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ARITH_TAC];
    USE_THEN "mono" MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`C1:real`; `b1:num`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ARITH_TAC]]);;

let NS_PF_RADIAL_WB_MONO_ARITH = prove
 (`!C C' e t w b b'.
     &0 <= C /\ C <= C' /\ &0 <= e /\ &1 <= t /\ &0 <= w /\ b <= b'
     ==> C * e * t pow b * w <= C' * e * t pow b' * w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= t pow b /\ t pow b <= t pow b'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
                    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]);;

let NS_PF_RADIAL_WB_UNIFORM = prove
 (`!(s:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N).
    ns_wbound s E S lg w alpha f /\
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j)
    ==> !m. ?C b. &0 <= C /\
          !l j x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m /\ x IN s j
                  ==> norm(iterated_partial l (f j) x) <=
                      C * E j rpow alpha * (S j * lg j x) pow b * w j x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dom") (LABEL_TAC "E"))) THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL
   [`\l C b. &0 <= C /\
             !j x. (x:real^M) IN s j
                   ==> norm(iterated_partial l ((f:A->real^M->real^N) j) x) <=
                       C * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b *
                       (w:A->real^M->real) j x`;
    `{l:num list | ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m}`]
   NS_PF_RADIAL_FINITE_MERGE) THEN
  REWRITE_TAC[NS_PF_RADIAL_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:num list`; `C:real`; `C':real`; `b:num`; `b':num`] THEN
      STRIP_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `C * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b *
        (w:A->real^M->real) j x` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_WB_MONO_ARITH THEN
      ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE];
      X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
      MAP_EVERY EXISTS_TAC [`abs C`; `b:num`] THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `C * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b *
        (w:A->real^M->real) j x` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_ABS_LE] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_POW_LE THEN
      USE_THEN "dom" (MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]];
    MESON_TAC[]]);;

let NS_PF_RADIAL_WB_OF_UNIFORM = prove
 (`!(s:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N).
    (!m. ?C b. !l j x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m /\ x IN s j
                       ==> norm(iterated_partial l (f j) x) <=
                           C * E j rpow alpha * (S j * lg j x) pow b * w j x)
    ==> ns_wbound s E S lg w alpha f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_wbound] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `LENGTH(l:num list)`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  ASM_SIMP_TAC[LE_REFL]);;

let NS_PF_RADIAL_WB_ADD = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N) g.
    (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j) /\ smooth_map_on (U j) (g j)) /\
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
    ns_wbound s E S lg w alpha f /\ ns_wbound s E S lg w alpha g
    ==> ns_wbound s E S lg w alpha (\j x. f j x + g j x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "U") (CONJUNCTS_THEN2 (LABEL_TAC "dom")
   (CONJUNCTS_THEN2 (LABEL_TAC "E") (CONJUNCTS_THEN2 (LABEL_TAC "wf") (LABEL_TAC "wg"))))) THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w:A->real^M->real`; `alpha:real`; `f:A->real^M->real^N`] NS_PF_RADIAL_WB_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "uf") THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w:A->real^M->real`; `alpha:real`; `g:A->real^M->real^N`] NS_PF_RADIAL_WB_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ug") THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "uf" (X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  USE_THEN "ug" (X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `b2:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  MAP_EVERY EXISTS_TAC [`C1 + C2:real`; `MAX b1 b2`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  USE_THEN "U" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN
  SUBGOAL_THEN `(x:real^M) IN U(j:A)` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial l (\x. (f:A->real^M->real^N) j x + g j x) x =
    iterated_partial l (f j) x + iterated_partial l (g j) x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `(U:A->real^M->bool) j`; `(f:A->real^M->real^N) j`;
                   `(g:A->real^M->real^N) j`] NS_JET_ITERATED_PARTIAL_ADD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "dom" (MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < (E:A->real) j rpow alpha` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm(iterated_partial l ((f:A->real^M->real^N) j) x) +
    norm(iterated_partial l ((g:A->real^M->real^N) j) x)` THEN
  REWRITE_TAC[NORM_TRIANGLE] THEN
  TRANS_TAC REAL_LE_TRANS
   `C1 * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b1 *
    (w:A->real^M->real) j x +
    C2 * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b2 *
    (w:A->real^M->real) j x` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_WB_MONO_ARITH THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH_RULE `b1 <= MAX b1 b2 /\ b2 <= MAX b1 b2`] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_WB_BILINEAR = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w1 w2 alpha beta
    (h:real^P->real^Q->real^R) (f:A->real^M->real^P) (g:A->real^M->real^Q).
    bilinear h /\
    (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j) /\ smooth_map_on (U j) (g j)) /\
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w1 j x /\ &0 <= w2 j x) /\ (!j. &0 < E j) /\
    ns_wbound s E S lg w1 alpha f /\ ns_wbound s E S lg w2 beta g
    ==> ns_wbound s E S lg (\j x. w1 j x * w2 j x) (alpha + beta) (\j x. h (f j x) (g j x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "U") (CONJUNCTS_THEN2 (LABEL_TAC "dom")
   (CONJUNCTS_THEN2 (LABEL_TAC "E") (CONJUNCTS_THEN2 (LABEL_TAC "wf") (LABEL_TAC "wg")))))) THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w1:A->real^M->real`; `alpha:real`; `f:A->real^M->real^P`] NS_PF_RADIAL_WB_UNIFORM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "uf") THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w2:A->real^M->real`; `beta:real`; `g:A->real^M->real^Q`] NS_PF_RADIAL_WB_UNIFORM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "ug") THEN
  FIRST_ASSUM(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC o MATCH_MP BILINEAR_BOUNDED_POS) THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "uf" (X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  USE_THEN "ug" (X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `b2:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  MAP_EVERY EXISTS_TAC [`&2 pow (LENGTH(l:num list)) * K * C1 * C2`; `b1 + b2:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  USE_THEN "U" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN
  SUBGOAL_THEN `(x:real^M) IN U(j:A)` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`LENGTH(l:num list)`; `h:real^P->real^Q->real^R`; `K:real`;
                 `(U:A->real^M->bool) j`; `x:real^M`] NS_PF_RADIAL_LEIBNIZ_AT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(f:A->real^M->real^P) j`; `(g:A->real^M->real^Q) j`;
    `C1 * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b1 *
     (w1:A->real^M->real) j x`;
    `C2 * (E:A->real) j rpow beta * ((S:A->real) j * (lg:A->real^M->real) j x) pow b2 *
     (w2:A->real^M->real) j x`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
  ASM_SIMP_TAC[RPOW_ADD; REAL_POW_ADD] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_WB_WEIGHT = prove
 (`!(s:A->real^M->bool) E S lg w w' alpha (f:A->real^M->real^N).
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x /\ w j x <= w' j x) /\ (!j. &0 < E j) /\
    ns_wbound s E S lg w alpha f
    ==> ns_wbound s E S lg w' alpha f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dom") (CONJUNCTS_THEN2 (LABEL_TAC "E") (LABEL_TAC "wf"))) THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w:A->real^M->real`; `alpha:real`; `f:A->real^M->real^N`] NS_PF_RADIAL_WB_UNIFORM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "uf") THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "uf" (X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  MAP_EVERY EXISTS_TAC [`C1:real`; `b1:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  USE_THEN "dom" (MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `C1 * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b1 *
    (w:A->real^M->real) j x` THEN
  ASM_SIMP_TAC[LE_REFL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_WB_ALPHA = prove
 (`!(s:A->real^M->bool) E S lg w alpha beta (f:A->real^M->real^N).
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j /\ E j <= &1) /\
    beta <= alpha /\ ns_wbound s E S lg w alpha f
    ==> ns_wbound s E S lg w beta f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dom") (CONJUNCTS_THEN2 (LABEL_TAC "E")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wf")))) THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w:A->real^M->real`; `alpha:real`; `f:A->real^M->real^N`] NS_PF_RADIAL_WB_UNIFORM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "uf") THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "uf" (X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  MAP_EVERY EXISTS_TAC [`C1:real`; `b1:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  USE_THEN "dom" (MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "E" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN
  TRANS_TAC REAL_LE_TRANS
   `C1 * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b1 *
    (w:A->real^M->real) j x` THEN
  ASM_SIMP_TAC[LE_REFL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_MONO_INV] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_ITERATED_PARTIAL_CMUL = prove
 (`!l (U:real^M->bool) c (f:real^M->real^N).
    open U /\ smooth_map_on U f
    ==> !x. x IN U ==> iterated_partial l (\x. c % f x) x = c % iterated_partial l f x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  MAP_EVERY X_GEN_TAC [`U:real^M->bool`; `c:real`; `f:real^M->real^N`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `partial_derivative h (\y. c % iterated_partial t (f:real^M->real^N) y) (x:real^M)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `U:real^M->bool` THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `U:real^M->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

let NS_PF_RADIAL_WB_CMUL = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w alpha gamma (c:A->real) K (f:A->real^M->real^N).
    (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j)) /\
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
    (!j. ~(s j = {}) ==> abs(c j) <= K * E j rpow gamma) /\
    ns_wbound s E S lg w alpha f
    ==> ns_wbound s E S lg w (alpha + gamma) (\j x. c j % f j x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "U") (CONJUNCTS_THEN2 (LABEL_TAC "dom")
   (CONJUNCTS_THEN2 (LABEL_TAC "E") (CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "wf"))))) THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w:A->real^M->real`; `alpha:real`; `f:A->real^M->real^N`] NS_PF_RADIAL_WB_UNIFORM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "uf") THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "uf" (X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  MAP_EVERY EXISTS_TAC [`abs K * C1`; `b1:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  USE_THEN "U" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN
  SUBGOAL_THEN `(x:real^M) IN U(j:A)` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial l (\x. (c:A->real) j % (f:A->real^M->real^N) j x) x =
    c j % iterated_partial l (f j) x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `(U:A->real^M->bool) j`; `(c:A->real) j`;
                   `(f:A->real^M->real^N) j`] NS_PF_RADIAL_ITERATED_PARTIAL_CMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "dom" (MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < (E:A->real) j rpow alpha /\ &0 < (E:A->real) j rpow gamma` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `abs((c:A->real) j) <= abs K * (E:A->real) j rpow gamma` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `K * (E:A->real) j rpow gamma` THEN CONJ_TAC THENL
     [USE_THEN "c" MATCH_MP_TAC THEN ASM SET_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NORM_MUL] THEN
  TRANS_TAC REAL_LE_TRANS
   `(abs K * (E:A->real) j rpow gamma) *
    (C1 * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b1 *
     (w:A->real^M->real) j x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE; LE_REFL];
    ASM_SIMP_TAC[RPOW_ADD] THEN REAL_ARITH_TAC]);;

let NS_PF_RADIAL_WB_PARTIAL = prove
 (`!(s:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N) i.
    1 <= i /\ i <= dimindex(:M) /\ ns_wbound s E S lg w alpha f
    ==> ns_wbound s E S lg w alpha (\j. partial_derivative i (f j))`,
  REWRITE_TAC[ns_wbound] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `APPEND l [i:num]`) THEN
  ASM_REWRITE_TAC[ALL_APPEND; ALL; NS_JET_ITERATED_PARTIAL_SNOC]);;

let NS_PF_RADIAL_WB_REINDEX = prove
 (`!(s:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N) (s':B->real^M->bool) (sg:B->A).
    ns_wbound s E S lg w alpha f /\ (!j x. x IN s' j ==> x IN s (sg j))
    ==> ns_wbound s' (\j. E(sg j)) (\j. S(sg j)) (\j. lg(sg j)) (\j. w(sg j)) alpha (\j. f(sg j))`,
  REWRITE_TAC[ns_wbound] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN ASM_MESON_TAC[]);;

let NS_PF_RADIAL_WB_LOCAL = prove
 (`!(s:A->real^M->bool) (V:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N) f'.
    (!j. open (V j) /\ s j SUBSET V j /\ (!x. x IN V j ==> f j x = f' j x)) /\
    ns_wbound s E S lg w alpha f
    ==> ns_wbound s E S lg w alpha f'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "V") (LABEL_TAC "wf")) THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  REMOVE_THEN "wf" (MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `j:A` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:real^M` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= c ==> b <= c`) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
  EXISTS_TAC `(V:A->real^M->bool) j` THEN
  USE_THEN "V" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let NS_PF_RADIAL_FIXED_FACTS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> &0 < ns69_h c /\ ns69_h c < &1 / &100 /\ &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c /\
         &0 < ns69_aa c /\ &0 < ns69_ab c`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_leading_profiles] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_EXPW_LE1 = prove
 (`!c y. &0 <= c ==> exp(--(c / y pow 2)) <= &1`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[REAL_LE_POW_2]);;

let NS_PF_RADIAL_LOG_RATIO = prove
 (`!x y. &0 < x /\ &0 < y ==> (&0 < log(x / y) <=> y < x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[REAL_NOT_LT] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM LOG_1] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_MUL_LID];
    DISCH_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]]);;

let NS_PF_RADIAL_FLATW_EQ = prove
 (`!aa ab Xa Xb X.
     Xa < X /\ X < Xb
     ==> ns_flatw aa ab Xa Xb X =
         exp(--(aa / log(X / Xa) pow 2)) * exp(--(ab / log(Xb / X) pow 2))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_flatw; GSYM REAL_EXP_ADD] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_FLATW_BOUNDS = prove
 (`!aa ab Xa Xb X.
     &0 <= aa /\ &0 <= ab /\ Xa < X /\ X < Xb
     ==> &0 < ns_flatw aa ab Xa Xb X /\
         ns_flatw aa ab Xa Xb X <= exp(--(aa / log(X / Xa) pow 2)) /\
         ns_flatw aa ab Xa Xb X <= exp(--(ab / log(Xb / X) pow 2)) /\
         ns_flatw aa ab Xa Xb X <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_RADIAL_FLATW_EQ] THEN
  MP_TAC(SPECL [`aa:real`; `log(X / Xa)`] NS_PF_RADIAL_EXPW_LE1) THEN
  MP_TAC(SPECL [`ab:real`; `log(Xb / X)`] NS_PF_RADIAL_EXPW_LE1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `--(aa / log(X / Xa) pow 2)` REAL_EXP_POS_LT) THEN
  MP_TAC(SPEC `--(ab / log(Xb / X) pow 2)` REAL_EXP_POS_LT) THEN
  REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let NS_PF_RADIAL_DELTA_BOUNDS = prove
 (`!Xa Xb X. &0 < Xa /\ Xa < X /\ X < Xb
             ==> &0 < ns_delta Xa Xb X /\ ns_delta Xa Xb X <= &1 /\
                 ns_delta Xa Xb X <= log(X / Xa) /\ ns_delta Xa Xb X <= log(Xb / X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:real`; `Xa:real`] NS_PF_RADIAL_LOG_RATIO) THEN
  MP_TAC(SPECL [`Xb:real`; `X:real`] NS_PF_RADIAL_LOG_RATIO) THEN
  SUBGOAL_THEN `&0 < X /\ &0 < Xb` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_delta] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_SHELL = prove
 (`!(c:ns69ctx) p. ns69_fixed c /\ p IN ns_cshell c
     ==> p IN ns_ldom (ns69_h c) /\
         ns69_Xa c < ns_Xc (ns69_h c) (fstcart p) /\ ns_Xc (ns69_h c) (fstcart p) < ns69_Xb c /\
         &0 < ns_shellw c p /\ ns_shellw c p <= &1 /\ &1 <= ns_shelld c p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  UNDISCH_TAC `p IN ns_cshell c` THEN
  REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_shellw; ns_shelld] THEN
  MP_TAC(SPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`;
                `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))`] NS_PF_RADIAL_FLATW_BOUNDS) THEN
  MP_TAC(SPECL [`ns69_Xa c`; `ns69_Xb c`;
                `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))`] NS_PF_RADIAL_DELTA_BOUNDS) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_GROWTH = prove
 (`!(c:ns69ctx) n p. ns69_fixed c /\ 1 <= n /\ p IN ns_cshell c ==> &1 <= ns_bS n * ns_shelld c p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= ns_bS n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_BEPS = prove
 (`!h n. &0 < h ==> &0 < ns_beps h n /\ ns_beps h n <= &1`,
  REWRITE_TAC[ns_beps; ns_bQ] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN
    SIMP_TAC[REAL_LT_INV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH];
    MATCH_MP_TAC RPOW_1_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC]);;

let NS_PF_RADIAL_MDOM = prove
 (`!(c:ns69ctx) n0. ns69_fixed c /\ 1 <= n0
    ==> open(ns_ldom (ns69_h c)) /\
        (!n. (if n0 <= n then ns_cshell c else {}) SUBSET ns_ldom (ns69_h c)) /\
        (!n p. p IN (if n0 <= n then ns_cshell c else {})
               ==> &1 <= ns_bS n * ns_shelld c p /\ &0 <= ns_shellw c p /\
                   &0 < ns_shellw c p /\ ns_shellw c p <= &1) /\
        (!n. &0 < ns_beps (ns69_h c) n /\ ns_beps (ns69_h c) n <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_OPEN_LDOM THEN ASM_REAL_ARITH_TAC;
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[EMPTY_SUBSET] THEN
    REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[NS_PF_RADIAL_SHELL];
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_SHELL) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_GROWTH) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[NS_PF_RADIAL_BEPS]]);;

let NS_PF_RADIAL_CSHELL_LDOM = prove
 (`!c:ns69ctx. ns_cshell c SUBSET ns_ldom (ns69_h c)`,
  REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let NS_PF_RADIAL_DIM5 = prove
 (`dimindex(:(3,2)finite_sum) = 5`,
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2] THEN ARITH_TAC);;

let NS_PF_RADIAL_MU = prove
 (`!(c:ns69ctx) n0 (f:num->real^(3,2)finite_sum->real^N).
    ns69_fixed c /\ (!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (f n))
    ==> !j. open (if n0 <= j then ns_ldom (ns69_h c) else {}) /\
            (if n0 <= j then ns_cshell c else {}) SUBSET (if n0 <= j then ns_ldom (ns69_h c) else {}) /\
            smooth_map_on (if n0 <= j then ns_ldom (ns69_h c) else {}) (f j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[OPEN_EMPTY; EMPTY_SUBSET; NS_PF_RADIAL_SMOOTH_EMPTY; NS_PF_RADIAL_CSHELL_LDOM] THEN
  MATCH_MP_TAC NS_PF_RADIAL_OPEN_LDOM THEN ASM_REAL_ARITH_TAC);;

(* The class calculus MCLS_ADD .. MCLS_MULT is in ns_pf_classes.ml.         *)

let NS_PF_RADIAL_SQRT2_BOUNDS = prove
 (`&1 <= sqrt(&2) /\ sqrt(&2) <= &3 / &2`,
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RSQRT THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LSQRT THEN REAL_ARITH_TAC]);;

let NS_PF_RADIAL_LOG2 = prove
 (`&1 / &2 <= log(&2)`,
  MP_TAC(SPEC `&1 / &2` REAL_EXP_BOUND_LEMMA) THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `log(exp(&1 / &2)) <= log(&2)` MP_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[LOG_EXP]]);;

let NS_PF_RADIAL_RHOG = prove
 (`&1 / &10 <= ns_rhog /\ &0 < log ns_Tg /\ &2 <= ns_Lg /\ &5 <= ns_Tg /\
   ns_Lg = ns_Tg rpow ns_rhog`,
  MP_TAC NS_PF_RADIAL_SQRT2_BOUNDS THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= ns_Lg /\ ns_Lg <= &3 /\ &5 <= ns_Tg /\ ns_Tg <= &6` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_Lg; ns_Tg] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log ns_Tg /\ log ns_Tg <= &5 /\ &1 / &2 <= log ns_Lg` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `ns_Tg - &1` LOG_LE) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `&1 + (x - &1) = x`] THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[NS_PF_RADIAL_LOG2] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_rhog] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < ns_Tg /\ &0 < ns_Lg` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[rpow] THEN
    SUBGOAL_THEN `log ns_Lg / log ns_Tg * log ns_Tg = log ns_Lg` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < log ns_Tg` THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[EXP_LOG]]]);;

let NS_PF_RADIAL_DR = prove
 (`!h. &0 < h /\ h < &1 / &100
       ==> &0 <= ns_dr h / &2 /\ ns_dr h / &2 = (&1 + h) * ns_rhog - h * ns_kap`,
  GEN_TAC THEN STRIP_TAC THEN MP_TAC NS_PF_RADIAL_RHOG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= h * ns_rhog` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_dr; ns_kap] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_ILEV_CASES = prove
 (`!h n. ns_Tg pow (ns_ilev h n) <= ns_bQ n rpow (--(&1 + h)) / ns_bS n \/
         ns_ilev h n = (@i:num. F)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `?i. ns_Tg pow i <= ns_bQ n rpow (--(&1 + h)) / ns_bS n /\
                     ns_bQ n rpow (--(&1 + h)) / ns_bS n < ns_Tg pow (SUC i)` THENL
   [DISJ1_TAC THEN FIRST_X_ASSUM(X_CHOOSE_TAC `i:num`) THEN
    MP_TAC(ISPECL [`\i. ns_Tg pow i <= ns_bQ n rpow (--(&1 + h)) / ns_bS n /\
                        ns_bQ n rpow (--(&1 + h)) / ns_bS n < ns_Tg pow (SUC i)`; `i:num`] SELECT_AX) THEN
    ASM_REWRITE_TAC[ns_ilev] THEN SIMP_TAC[];
    DISJ2_TAC THEN REWRITE_TAC[ns_ilev] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    ASM_MESON_TAC[]]);;

let NS_PF_RADIAL_BQ = prove
 (`(!n. &0 < ns_bQ n /\ ns_bQ n <= &1) /\
   (!n. 2 <= n ==> ns_bQ (n - 2) = &4 * ns_bQ n)`,
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_bQ] THEN CONJ_TAC THENL
     [SIMP_TAC[REAL_LT_INV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH];
      MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bQ] THEN
    FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
    REWRITE_TAC[ARITH_RULE `(2 + d) - 2 = d`; REAL_POW_ADD] THEN
    SUBGOAL_THEN `&0 < &2 pow d` MP_TAC THENL
     [SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH]; CONV_TAC REAL_FIELD]]);;

let NS_PF_RADIAL_EPS_KAP = prove
 (`!h n. &0 < h
         ==> ns_beps h n rpow (--ns_kap) = ns_bQ n rpow (--(h * ns_kap)) /\
             &1 <= ns_beps h n rpow (--ns_kap)`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ns_beps] THEN
    SIMP_TAC[RPOW_RPOW; NS_PF_RADIAL_BQ; REAL_LT_IMP_LE] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_RADIAL_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_1_LE THEN
    ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_1_LE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC]);;

let NS_PF_RADIAL_TG_LEVEL = prove
 (`!h n. &0 < h /\ 4 <= n /\
         ns_Tg pow (ns_ilev h (n - 2)) <= ns_bQ (n - 2) rpow (--(&1 + h)) / ns_bS (n - 2)
         ==> ns_Tg pow (ns_ilev h (n - 2)) <= ns_bQ n rpow (--(&1 + h))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `x <= a ==> a <= b ==> x <= b`)) THEN
  SUBGOAL_THEN `&1 <= ns_bS (n - 2)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_bQ (n - 2) rpow (--(&1 + h))` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN SIMP_TAC[NS_PF_RADIAL_BQ; REAL_LT_IMP_LE]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `ns_bQ (n - 2) rpow (--(&1 + h))` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_BQ; RPOW_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  SIMP_TAC[RPOW_POS_LE; NS_PF_RADIAL_BQ; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
  MATCH_MP_TAC RPOW_LE_1 THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_MFAC = prove
 (`!h n. &0 < h /\ h < &1 / &100 /\ 4 <= n
         ==> &0 <= ns_Mfac h n /\
             ns_Mfac h n <= (&1 + ns_Lg pow (@i:num. F)) * ns_beps h n rpow (--ns_kap)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC NS_PF_RADIAL_RHOG THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  SUBGOAL_THEN `&0 <= ns_dr h / &2` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_RADIAL_DR]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_beps h n rpow (--ns_kap)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_RADIAL_EPS_KAP]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bQ n /\ ns_bQ n <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_RADIAL_BQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_bQ n rpow (ns_dr h / &2) /\ ns_bQ n rpow (ns_dr h / &2) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN MATCH_MP_TAC RPOW_1_LE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[ns_Mfac; ns_clev] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_Lg pow (@i:num. F)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISJ_CASES_TAC (SPECL [`h:real`; `n - 2`] NS_PF_RADIAL_ILEV_CASES) THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `ns_Lg pow (@i:num. F) * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]] THEN
  SUBGOAL_THEN `ns_Lg pow (ns_ilev h (n - 2)) <= ns_bQ n rpow (--((&1 + h) * ns_rhog))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_Lg pow (ns_ilev h (n - 2)) = (ns_Tg pow (ns_ilev h (n - 2))) rpow ns_rhog`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
       [CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 NS_PF_RADIAL_RHOG)))] THEN
      REWRITE_TAC[GSYM RPOW_POW] THEN
      SUBGOAL_THEN `&0 <= ns_Tg` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RPOW_RPOW] THEN REWRITE_TAC[REAL_MUL_SYM];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(ns_bQ n rpow (--(&1 + h))) rpow ns_rhog` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_PF_RADIAL_TG_LEVEL THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC];
      ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN REWRITE_TAC[REAL_MUL_LNEG; REAL_LE_REFL]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `ns_bQ n rpow (--((&1 + h) * ns_rhog)) * ns_bQ n rpow (ns_dr h / &2)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
  SUBGOAL_THEN `ns_dr h / &2 = (&1 + h) * ns_rhog - h * ns_kap` SUBST1_TAC THENL
   [ASM_MESON_TAC[NS_PF_RADIAL_DR]; ALL_TAC] THEN
  SUBGOAL_THEN `--((&1 + h) * ns_rhog) + ((&1 + h) * ns_rhog - h * ns_kap) = --(h * ns_kap)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bQ n rpow (--(h * ns_kap)) = ns_beps h n rpow (--ns_kap)` SUBST1_TAC THENL
   [ASM_MESON_TAC[NS_PF_RADIAL_EPS_KAP]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_SHELL_R = prove
 (`!(c:ns69ctx) p. ns69_fixed c /\ p IN ns_cshell c
     ==> min (&1) (ns69_Xa c / &2) < fstcart p$1 /\ fstcart p$1 < &8 * ns69_Xb c + &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  UNDISCH_TAC `p IN ns_cshell c` THEN
  REWRITE_TAC[ns_cshell; ns_shell; ns_cdom; IN_ELIM_THM; ns_Xc] THEN
  ABBREV_TAC `R = fstcart(p:real^(3,2)finite_sum)$1` THEN
  ABBREV_TAC `q = ns_qs (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` THEN
  STRIP_TAC THEN
  ABBREV_TAC `X = R pow 2 / (&2 * q)` THEN
  SUBGOAL_THEN `R pow 2 = &2 * q * X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN UNDISCH_TAC `inv(&4) < q` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (q - inv(&4)) * X /\ &0 < (&4 - q) * X` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns69_Xa c / &2 < R pow 2 /\ R pow 2 < &8 * ns69_Xb c` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `R pow 2 <= min (&1) (ns69_Xa c / &2) * min (&1) (ns69_Xa c / &2)` MP_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `min (&1) (ns69_Xa c / &2) * min (&1) (ns69_Xa c / &2) <= min (&1) (ns69_Xa c / &2)`
    MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&8 * ns69_Xb c + &1) * (&8 * ns69_Xb c + &1) <= R pow 2` MP_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&8 * ns69_Xb c + &1 <= (&8 * ns69_Xb c + &1) * (&8 * ns69_Xb c + &1)`
    MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

let NS_PF_RADIAL_RPOW_SEQ = prove
 (`!e k x. &0 < x
     ==> ((\x. product(1..k) (\j. e - &j + &1) * x rpow (e - &k)) has_real_derivative
          product(1..SUC k) (\j. e - &j + &1) * x rpow (e - &(SUC k))) (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `e - &k`] HAS_REAL_DERIVATIVE_RPOW) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o SPEC `product(1..k) (\j. e - &j + &1)` o
             MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC k`; GSYM REAL_OF_NUM_SUC] THEN
  REWRITE_TAC[REAL_ARITH `e - &k - &1 = e - (&k + &1)`] THEN CONV_TAC REAL_RING);;

let NS_PF_RADIAL_ITERATED_PARTIAL_CONST = prove
 (`!l (c:real^N). iterated_partial l (\x:real^M. c) = (\x. if l = [] then c else vec 0)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[iterated_partial; NOT_CONS_NIL; ETA_AX] THEN
  REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]);;

let NS_PF_RADIAL_ITERATED_PARTIAL_LINEAR = prove
 (`!l (g:real^M->real^N) i x.
     linear g ==> iterated_partial (APPEND l [i]) g x = if l = [] then g(basis i) else vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_JET_ITERATED_PARTIAL_SNOC] THEN
  SUBGOAL_THEN `partial_derivative i (g:real^M->real^N) = (\x. g(basis i))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR];
    REWRITE_TAC[NS_PF_RADIAL_ITERATED_PARTIAL_CONST]]);;

let NS_PF_RADIAL_LINEAR_R = prove
 (`linear (\p:real^(3,2)finite_sum. lift(fstcart p$1))`,
  MP_TAC(ISPECL [`fstcart:real^(3,2)finite_sum->real^3`; `\x:real^3. lift(x$1)`] LINEAR_COMPOSE) THEN
  REWRITE_TAC[LINEAR_FSTCART; LINEAR_LIFT_COMPONENT; o_DEF]);;

let NS_PF_RADIAL_R_JETS = prove
 (`!l p. ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ ~(l = [])
         ==> norm(iterated_partial l (\p:real^(3,2)finite_sum. lift(fstcart p$1)) p) <= &1`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN MP_TAC (SPEC `l:num list` NS_JET_LIST_CASES_SNOC) THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l':num list`; `i:num`] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ALL_APPEND; ALL] THEN STRIP_TAC THEN
  SIMP_TAC[NS_PF_RADIAL_ITERATED_PARTIAL_LINEAR; NS_PF_RADIAL_LINEAR_R] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NORM_0; REAL_POS; NORM_LIFT] THEN
  TRANS_TAC REAL_LE_TRANS `norm(fstcart(basis i:real^(3,2)finite_sum))` THEN
  SIMP_TAC[COMPONENT_LE_NORM; DIMINDEX_3; ARITH] THEN
  TRANS_TAC REAL_LE_TRANS `norm(basis i:real^(3,2)finite_sum)` THEN
  REWRITE_TAC[NORM_FSTCART] THEN ASM_SIMP_TAC[NORM_BASIS; REAL_LE_REFL]);;

let NS_PF_RADIAL_RPOW_BOUND = prove
 (`!a R1 R2 x. &0 < R1 /\ R1 < x /\ x < R2 ==> x rpow a <= R1 rpow a + R2 rpow a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= R1 rpow a /\ &0 <= R2 rpow a` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= a` THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= b /\ &0 <= a ==> x <= a + b`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `x <= a /\ &0 <= b ==> x <= a + b`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x rpow a = inv(x rpow (--a)) /\ R1 rpow a = inv(R1 rpow (--a))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[GSYM RPOW_NEG; REAL_NEG_NEG]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_RADIAL_SEQ_BOUND = prove
 (`!e m R1 R2 k x.
     &0 < R1 /\ k <= m /\ x IN real_interval(R1,R2)
     ==> abs(product(1..k) (\j. e - &j + &1) * x rpow (e - &k)) <=
         sum(0..m) (\k. abs(product(1..k) (\j. e - &j + &1)) *
                        (R1 rpow (e - &k) + R2 rpow (e - &k)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. &0 <= abs(product(1..k) (\j. e - &j + &1)) * (R1 rpow (e - &k) + R2 rpow (e - &k))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs(product(1..k) (\j. e - &j + &1)) * (R1 rpow (e - &k) + R2 rpow (e - &k))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_POS_LT; REAL_ARITH `&0 < y ==> abs y = y`] THEN
    MATCH_MP_TAC NS_PF_RADIAL_RPOW_BOUND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\k. abs(product(1..k) (\j. e - &j + &1)) * (R1 rpow (e - &k) + R2 rpow (e - &k))`;
                 `0..m`; `k:num`] SUM_DELETE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= s ==> s = t - a ==> a <= t`) THEN
  MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG]);;

let NS_PF_RADIAL_RPOW_JETS = prove
 (`!e R1 R2 m. &0 < R1 /\ R1 < R2
     ==> ?J. !l p. ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ LENGTH l <= m /\
                   R1 < fstcart p$1 /\ fstcart p$1 < R2
                   ==> norm(iterated_partial l
                              (\p:real^(3,2)finite_sum. lift(fstcart p$1 rpow e)) p) <= J`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `{p:real^(3,2)finite_sum | R1 < fstcart p$1 /\ fstcart p$1 < R2}`;
    `real_interval(R1,R2)`; `\p:real^(3,2)finite_sum. lift(fstcart p$1)`;
    `\k x. product(1..k) (\j. e - &j + &1) * x rpow (e - &k)`; `&1`;
    `sum(0..m) (\k. abs(product(1..k) (\j. e - &j + &1)) * (R1 rpow (e - &k) + R2 rpow (e - &k)))`]
   NS_JET_BOUND_COMPOSE_REAL_EXPLICIT) THEN
  REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; LIFT_DROP; REAL_POS] THEN
  SUBGOAL_THEN `open {p:real^(3,2)finite_sum | R1 < fstcart p$1 /\ fstcart p$1 < R2}` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{p:real^(3,2)finite_sum | R1 < fstcart p$1 /\ fstcart p$1 < R2} =
      {p | lift(fstcart p$1) IN ({y:real^1 | y$1 > R1} INTER {y:real^1 | y$1 < R2})}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; GSYM drop; LIFT_DROP; real_gt]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; NS_PF_RADIAL_LINEAR_R; OPEN_INTER;
             OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
      MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
      ASM_REWRITE_TAC[NS_PF_RADIAL_LINEAR_R];
      SIMP_TAC[IN_ELIM_THM; IN_REAL_INTERVAL];
      REPEAT GEN_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_PF_RADIAL_RPOW_SEQ THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_SEQ_BOUND THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_R_JETS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; PRODUCT_CLAUSES_NUMSEG; ARITH_EQ; REAL_SUB_RZERO; REAL_MUL_LID] THEN
  DISCH_TAC THEN EXISTS_TAC
   `&2 pow (m * m) *
    sum(0..m) (\k. abs(product(1..k) (\j. e - &j + &1)) * (R1 rpow (e - &k) + R2 rpow (e - &k))) *
    (&1 + &1) pow m` THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

let NS_PF_RADIAL_OPEN_RBAND = prove
 (`!R1 R2. open {p:real^(3,2)finite_sum | R1 < fstcart p$1 /\ fstcart p$1 < R2}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{p:real^(3,2)finite_sum | R1 < fstcart p$1 /\ fstcart p$1 < R2} =
    {p | lift(fstcart p$1) IN ({y:real^1 | y$1 > R1} INTER {y:real^1 | y$1 < R2})}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; GSYM drop; LIFT_DROP; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; NS_PF_RADIAL_LINEAR_R; OPEN_INTER;
           OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_PF_RADIAL_SMOOTH_RPOW_R = prove
 (`!s e. open s /\ (!p:real^(3,2)finite_sum. p IN s ==> &0 < fstcart p$1)
         ==> smooth_map_on s (\p. lift(fstcart p$1 rpow e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,2)finite_sum->bool`; `\p:real^(3,2)finite_sum. lift(fstcart p$1)`;
                 `e:real`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
  ASM_SIMP_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
  ASM_REWRITE_TAC[NS_PF_RADIAL_LINEAR_R]);;


print_string "NS_PF_RADIAL_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: admissible fields (smooth on the chart domain and zero there *)
(* outside the shell), linearity of the radial primitives, and the radial    *)
(* derivative formulas without the large factor M:                           *)
(*     d_R (I g) = d R^(d-1) I(K g),   d_R (J g) = d R^(d-1) J(K g),         *)
(* with K g = d_R(g / (d R^(d-1))) (the U = R^d substitution of Step 1 of    *)
(* the paper's proof, in integrated-by-parts form).                          *)
(* ========================================================================= *)

let ns_pfrad_adm = new_definition
 `ns_pfrad_adm h Xa Xb (g:real^(3,2)finite_sum->real^N) <=>
    smooth_map_on (ns_ldom h) g /\
    (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> g q = vec 0)`;;

(* The coefficient 1 / (d R^(d-1)).                                          *)
let ns_pfrad_psi = new_definition
 `ns_pfrad_psi h (q:real^(3,2)finite_sum) =
    lift(inv(ns_dr h * (fstcart q)$1 rpow (ns_dr h - &1)))`;;

(* K g = d_R (g / (d R^(d-1))).                                              *)
let ns_pfrad_K = new_definition
 `ns_pfrad_K h (g:real^(3,2)finite_sum->real^N) =
    partial_derivative 1 (\q. drop(ns_pfrad_psi h q) % g q)`;;

(* ------------------------------------------------------------------------- *)
(* Closure of admissibility.                                                 *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_ADM_LINEAR = prove
 (`!h Xa Xb a b (g1:real^(3,2)finite_sum->real^N) g2.
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb g1 /\ ns_pfrad_adm h Xa Xb g2
     ==> ns_pfrad_adm h Xa Xb (\q. a % g1 q + b % g2 q)`,
  REWRITE_TAC[ns_pfrad_adm] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; ETA_AX]);;

let NS_PF_RADIAL_ADM_PARTIAL = prove
 (`!h Xa Xb i (g:real^(3,2)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb g
     ==> ns_pfrad_adm h Xa Xb (partial_derivative i g)`,
  REWRITE_TAC[ns_pfrad_adm] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NS_PF_RADIAL_OPEN_LDOM];
    MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^N`; `i:num`]
      NS_PF_RADIAL_PARTIAL_VANISH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_PF_RADIAL_ADM_MUL = prove
 (`!h Xa Xb (m:real^(3,2)finite_sum->real^1) (g:real^(3,2)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) m /\ ns_pfrad_adm h Xa Xb g
     ==> ns_pfrad_adm h Xa Xb (\q. drop(m q) % g q)`,
  REWRITE_TAC[ns_pfrad_adm] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[VECTOR_MUL_RZERO] THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]);;

let NS_PF_RADIAL_ADM_TDIR = prove
 (`!h Xa Xb v (g:real^(3,2)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb g
     ==> ns_pfrad_adm h Xa Xb (ns_tdir v g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_tdir v (g:real^(3,2)finite_sum->real^N) =
                (\q. v$1 % partial_derivative 4 g q + v$2 % partial_derivative 5 g q)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_tdir]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_ADM_LINEAR THEN ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient psi = 1 / (d R^(d-1)).                                    *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_DR_POS = prove
 (`!h. &0 < h /\ h < &1 / &100 ==> &0 < ns_dr h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_PF_RADIAL_DR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC NS_PF_RADIAL_RHOG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (&1 + h) * ns_rhog - h * ns_kap` MP_TAC THENL
   [REWRITE_TAC[ns_kap] THEN
    SUBGOAL_THEN `(&1 + h) * (&1 / &10) <= (&1 + h) * ns_rhog` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_PF_RADIAL_PSI_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &100 ==> smooth_map_on (ns_ldom h) (ns_pfrad_psi h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &2` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfrad_psi h =
                (\q. lift(inv(drop((\q:real^(3,2)finite_sum.
                                   lift(ns_dr h * (fstcart q)$1 rpow (ns_dr h - &1))) q))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pfrad_psi; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_INV THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; LIFT_DROP] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
    MATCH_MP_TAC NS_PF_RADIAL_SMOOTH_RPOW_R THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN MESON_TAC[NS_PF_RADIAL_LDOM_QS];
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[NS_PF_RADIAL_DR_POS] THEN
    MATCH_MP_TAC RPOW_POS_LT THEN ASM_MESON_TAC[NS_PF_RADIAL_LDOM_QS]]);;

let NS_PF_RADIAL_PSI_PD45 = prove
 (`!h i (q:real^(3,2)finite_sum).
     (i = 4 \/ i = 5) /\ ns_pfrad_psi h differentiable (at q)
     ==> partial_derivative i (ns_pfrad_psi h) q = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[partial_derivative] THEN MATCH_MP_TAC NS_PF_RADIAL_FD_LINE THEN
  ASM_REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID] THEN X_GEN_TAC `t:real` THEN
  REWRITE_TAC[ns_pfrad_psi] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(fstcart(q + t % basis i:real^(3,2)finite_sum))$1 = (fstcart q)$1`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  SUBGOAL_THEN `(fstcart(basis i:real^(3,2)finite_sum))$1 = &0`
   (fun th -> REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
  MATCH_MP_TAC NS_PF_RADIAL_BASIS_FST1 THEN ASM_ARITH_TAC);;

let NS_PF_RADIAL_PSI_COEFF = prove
 (`!h (q:real^(3,2)finite_sum).
     &0 < h /\ h < &1 / &100 /\ q IN ns_ldom h
     ==> (ns_dr h * (fstcart q)$1 rpow (ns_dr h - &1)) * drop(ns_pfrad_psi h q) = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfrad_psi; LIFT_DROP] THEN
  MATCH_MP_TAC REAL_MUL_RINV THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[NS_PF_RADIAL_DR_POS] THEN
  MATCH_MP_TAC RPOW_POS_LT THEN ASM_MESON_TAC[NS_PF_RADIAL_LDOM_QS]);;

(* D_r (psi g) = K g + M L g.                                                *)
let NS_PF_RADIAL_COP_R_PSI = prove
 (`!h n (g:real^(3,2)finite_sum->real^N) q.
     &0 < h /\ h < &1 / &100 /\ q IN ns_ldom h /\ g differentiable (at q)
     ==> ns_cop_r h n (\q. drop(ns_pfrad_psi h q) % g q) q =
         ns_pfrad_K h g q + ns_Mfac h n % ns_tdir ns_vr g q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pfrad_psi h differentiable (at (q:real^(3,2)finite_sum))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_PSI_SMOOTH; NS_PF_RADIAL_OPEN_LDOM; REAL_ARITH
      `h < &1 / &100 ==> h < &1 / &2`];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cop_r; ns_tdir; ns_pfrad_K] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_MUL; NS_PF_RADIAL_PSI_PD45; DROP_VEC; VECTOR_MUL_LZERO;
               VECTOR_ADD_RID; ETA_AX] THEN
  REWRITE_TAC[VECTOR_ADD_LDISTRIB; VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `!c. ((ns_Mfac h n * ns_dr h * (fstcart(q:real^(3,2)finite_sum))$1 rpow (ns_dr h - &1)) *
         c) * drop(ns_pfrad_psi h q) = ns_Mfac h n * c`
  (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MP_TAC(SPECL [`h:real`; `q:real^(3,2)finite_sum`] NS_PF_RADIAL_PSI_COEFF) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* Linearity of the radial primitives in admissible integrands.             *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_LINE_INTEGRABLE = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1) p a b.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb g /\ p IN ns_ldom h
     ==> (\s. drop(ns_pfrad_ze g (ns_rshift h n p s))) real_integrable_on real_interval[a,b]`,
  REWRITE_TAC[ns_pfrad_adm] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC NS_PF_RADIAL_ZE_LINE_CONT THEN
  MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_ZE_LINEAR = prove
 (`!a b (g1:real^(3,2)finite_sum->real^1) g2 q.
     drop(ns_pfrad_ze (\q. a % g1 q + b % g2 q) q) =
     a * drop(ns_pfrad_ze g1 q) + b * drop(ns_pfrad_ze g2 q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfrad_ze] THEN COND_CASES_TAC THEN
  REWRITE_TAC[DROP_ADD; DROP_CMUL; DROP_VEC] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_RI_LINEAR = prove
 (`!h n Xa Xb a b (g1:real^(3,2)finite_sum->real^1) g2 p.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb g1 /\ ns_pfrad_adm h Xa Xb g2 /\ p IN ns_ldom h
     ==> ns_rI h n (\q. a % g1 q + b % g2 q) p = a * ns_rI h n g1 p + b * ns_rI h n g2 p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_RADIAL_RI_ZE; NS_PF_RADIAL_ZE_LINEAR] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g1:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`; `&0`; `(fstcart(p:real^(3,2)finite_sum))$1`]
    NS_PF_RADIAL_LINE_INTEGRABLE) THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g2:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`; `&0`; `(fstcart(p:real^(3,2)finite_sum))$1`]
    NS_PF_RADIAL_LINE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRABLE_LMUL; REAL_INTEGRAL_LMUL]);;

let NS_PF_RADIAL_RJ_LINEAR = prove
 (`!h n Xa Xb a b (g1:real^(3,2)finite_sum->real^1) g2 p.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb g1 /\ ns_pfrad_adm h Xa Xb g2 /\ p IN ns_ldom h
     ==> ns_rJ h n (\q. a % g1 q + b % g2 q) p = a * ns_rJ h n g1 p + b * ns_rJ h n g2 p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pfrad_adm h Xa Xb (\q:real^(3,2)finite_sum. a % g1 q + b % (g2:real^(3,2)finite_sum->real^1) q)`
  ASSUME_TAC THENL [MATCH_MP_TAC NS_PF_RADIAL_ADM_LINEAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:real^(3,2)finite_sum->real^1).
      ns_pfrad_adm h Xa Xb f
      ==> ns_rJ h n f p =
          real_integral (real_interval[min (&1) (Xa / &2),&8 * Xb + &1])
            (\s. drop(ns_pfrad_ze f (ns_rshift h n p s)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `f:real^(3,2)finite_sum->real^1`;
                   `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RJ_AB) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns_pfrad_adm]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
    REWRITE_TAC[IN_REAL_INTERVAL; ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < s` (fun th -> REWRITE_TAC[th]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_ZE_LINEAR] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g1:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`; `min (&1) (Xa / &2)`; `&8 * Xb + &1`]
    NS_PF_RADIAL_LINE_INTEGRABLE) THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g2:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`; `min (&1) (Xa / &2)`; `&8 * Xb + &1`]
    NS_PF_RADIAL_LINE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRABLE_LMUL; REAL_INTEGRAL_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* Integrals of graph derivatives along radial lines.                        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_COPR_ADM = prove
 (`!h n Xa Xb (u:real^(3,2)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb u
     ==> ns_pfrad_adm h Xa Xb (ns_cop_r h n u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_cop_r h n (u:real^(3,2)finite_sum->real^N) =
    (\q. &1 % partial_derivative 1 u q +
         &1 % (drop(lift(ns_Mfac h n * ns_dr h * (fstcart q)$1 rpow (ns_dr h - &1))) %
               ns_tdir ns_vr u q))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_cop_r; LIFT_DROP; VECTOR_MUL_LID]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_ADM_LINEAR THEN ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL; ETA_AX] THEN
  MATCH_MP_TAC NS_PF_RADIAL_ADM_MUL THEN ASM_SIMP_TAC[NS_PF_RADIAL_ADM_TDIR; ETA_AX] THEN
  SUBGOAL_THEN `(\q:real^(3,2)finite_sum. lift(ns_Mfac h n * ns_dr h * (fstcart q)$1 rpow (ns_dr h - &1))) =
                (\q. (ns_Mfac h n * ns_dr h) % lift((fstcart q)$1 rpow (ns_dr h - &1)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL; REAL_MUL_ASSOC]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN MATCH_MP_TAC NS_PF_RADIAL_SMOOTH_RPOW_R THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN MESON_TAC[NS_PF_RADIAL_LDOM_QS]);;

let NS_PF_RADIAL_LINE_DERIV_INT = prove
 (`!h n Xa Xb (u:real^(3,2)finite_sum->real^1) p a t.
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb u /\ p IN ns_ldom h /\ &0 < a /\ a <= t
     ==> real_integral (real_interval[a,t]) (\s. drop(ns_cop_r h n u (ns_rshift h n p s))) =
         drop(u(ns_rshift h n p t)) - drop(u(ns_rshift h n p a))`,
  REWRITE_TAC[ns_pfrad_adm] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL [`\s. drop((u:real^(3,2)finite_sum->real^1)(ns_rshift h n p s))`;
                 `\s. drop(ns_cop_r h n (u:real^(3,2)finite_sum->real^1) (ns_rshift h n p s))`;
                 `a:real`; `t:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  MATCH_MP_TAC NS_PF_RADIAL_GRAPH_DERIV THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN MATCH_MP_TAC NS_PF_RADIAL_RSHIFT_LDOM THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* Admissible fields vanish near the axis end of every radial line.         *)
let NS_PF_RADIAL_ADM_LINE0 = prove
 (`!h n Xa Xb (f:real^(3,2)finite_sum->real^N) p s.
     &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb f /\ p IN ns_ldom h /\
     &0 < s /\ s <= min (&1) (Xa / &2)
     ==> f(ns_rshift h n p s) = vec 0`,
  REWRITE_TAC[ns_pfrad_adm] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_LINE_ZERO THEN
  MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_RI_COPR = prove
 (`!h n Xa Xb (u:real^(3,2)finite_sum->real^1) p.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb u /\ p IN ns_ldom h
     ==> ns_rI h n (ns_cop_r h n u) p = drop(u p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_LDOM_QS) THEN
  SUBGOAL_THEN `ns_pfrad_adm h Xa Xb (ns_cop_r h n (u:real^(3,2)finite_sum->real^1))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_COPR_ADM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < min (&1) (Xa / &2)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `(fstcart(p:real^(3,2)finite_sum))$1 <= min (&1) (Xa / &2)` THENL
   [SUBGOAL_THEN `(u:real^(3,2)finite_sum->real^1) p = vec 0` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `u:real^(3,2)finite_sum->real^1`;
                     `p:real^(3,2)finite_sum`; `(fstcart(p:real^(3,2)finite_sum))$1`]
        NS_PF_RADIAL_ADM_LINE0) THEN
      ASM_REWRITE_TAC[NS_PF_RADIAL_RSHIFT_SELF];
      ALL_TAC] THEN
    REWRITE_TAC[DROP_VEC; ns_rI] THEN
    TRANS_TAC EQ_TRANS `real_integral (real_interval[&0,(fstcart(p:real^(3,2)finite_sum))$1]) (\s. &0)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
    MATCH_MP_TAC NS_PF_RADIAL_SPIKE0 THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`;
                   `ns_cop_r h n (u:real^(3,2)finite_sum->real^1)`;
                   `p:real^(3,2)finite_sum`; `s:real`] NS_PF_RADIAL_ADM_LINE0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[DROP_VEC]];
    ALL_TAC] THEN
  ABBREV_TAC `a = min (&1) (Xa / &2)` THEN
  REWRITE_TAC[ns_rI] THEN
  MP_TAC(ISPECL [`\s. drop(ns_pfrad_ze (ns_cop_r h n (u:real^(3,2)finite_sum->real^1))
                                 (ns_rshift h n p s))`;
                 `&0`; `(fstcart(p:real^(3,2)finite_sum))$1`; `a:real`] REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_RADIAL_LINE_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,(fstcart(p:real^(3,2)finite_sum))$1])
      (\s. drop(ns_cop_r h n (u:real^(3,2)finite_sum->real^1) (ns_rshift h n p s))) =
    real_integral (real_interval[&0,(fstcart p)$1])
      (\s. drop(ns_pfrad_ze (ns_cop_r h n u) (ns_rshift h n p s)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_SPIKE0 THEN
    SIMP_TAC[ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST; REAL_ARITH `&0 <= s /\ ~(s = &0) ==> &0 < s`];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,a])
      (\s. drop(ns_pfrad_ze (ns_cop_r h n (u:real^(3,2)finite_sum->real^1)) (ns_rshift h n p s))) = &0`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `real_integral (real_interval[&0,a]) (\s. &0)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
    REWRITE_TAC[IN_REAL_INTERVAL; ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[DROP_VEC] THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`;
                   `ns_cop_r h n (u:real^(3,2)finite_sum->real^1)`;
                   `p:real^(3,2)finite_sum`; `s:real`] NS_PF_RADIAL_ADM_LINE0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[DROP_VEC]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LID] THEN
  TRANS_TAC EQ_TRANS
   `real_integral (real_interval[a,(fstcart(p:real^(3,2)finite_sum))$1])
      (\s. drop(ns_cop_r h n (u:real^(3,2)finite_sum->real^1) (ns_rshift h n p s)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
    REWRITE_TAC[IN_REAL_INTERVAL; ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < s` (fun th -> REWRITE_TAC[th]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `u:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`; `a:real`; `(fstcart(p:real^(3,2)finite_sum))$1`]
    NS_PF_RADIAL_LINE_DERIV_INT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NS_PF_RADIAL_RSHIFT_SELF] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `u:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`; `a:real`] NS_PF_RADIAL_ADM_LINE0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[DROP_VEC; REAL_SUB_RZERO]);;

let NS_PF_RADIAL_RJ_COPR = prove
 (`!h n Xa Xb (u:real^(3,2)finite_sum->real^1) p.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb u /\ p IN ns_ldom h
     ==> ns_rJ h n (ns_cop_r h n u) p = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pfrad_adm h Xa Xb (ns_cop_r h n (u:real^(3,2)finite_sum->real^1))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_COPR_ADM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`;
                 `ns_cop_r h n (u:real^(3,2)finite_sum->real^1)`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RJ_AB) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_pfrad_adm]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `u:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`; `min (&1) (Xa / &2)`; `&8 * Xb + &1`]
    NS_PF_RADIAL_LINE_DERIV_INT) THEN
  ASM_REWRITE_TAC[ns_pfrad_adm] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `u:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`; `min (&1) (Xa / &2)`] NS_PF_RADIAL_LINE_ZERO) THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `u:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`; `&8 * Xb + &1`] NS_PF_RADIAL_LINE_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DROP_VEC; REAL_SUB_REFL]);;

(* Integrals along a radial line only see the field on the line (s > 0).    *)
let NS_PF_RADIAL_RI_EQ = prove
 (`!h n (g1:real^(3,2)finite_sum->real^1) g2 p.
     (!s. &0 < s /\ s <= (fstcart p)$1 ==> g1(ns_rshift h n p s) = g2(ns_rshift h n p s))
     ==> ns_rI h n g1 p = ns_rI h n g2 p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rI] THEN MATCH_MP_TAC NS_PF_RADIAL_SPIKE0 THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_RJ_EQ = prove
 (`!h n (g1:real^(3,2)finite_sum->real^1) g2 p.
     (!s. &0 < s ==> g1(ns_rshift h n p s) = g2(ns_rshift h n p s))
     ==> ns_rJ h n g1 p = ns_rJ h n g2 p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rJ] THEN MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN
  EXISTS_TAC `{&0}` THEN REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integrated-by-parts identities and the radial derivative formulas.    *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_K_ADM = prove
 (`!h Xa Xb (g:real^(3,2)finite_sum->real^N).
     &0 < h /\ h < &1 / &100 /\ ns_pfrad_adm h Xa Xb g
     ==> ns_pfrad_adm h Xa Xb (\q. drop(ns_pfrad_psi h q) % g q) /\
         ns_pfrad_adm h Xa Xb (ns_pfrad_K h g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &2` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfrad_adm h Xa Xb (\q. drop(ns_pfrad_psi h q) % (g:real^(3,2)finite_sum->real^N) q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_ADM_MUL THEN ASM_SIMP_TAC[NS_PF_RADIAL_PSI_SMOOTH; ETA_AX];
    ASM_REWRITE_TAC[ns_pfrad_K] THEN MATCH_MP_TAC NS_PF_RADIAL_ADM_PARTIAL THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_RADIAL_IBP_I = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1) p.
     &0 < h /\ h < &1 / &100 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb g /\ p IN ns_ldom h
     ==> ns_rI h n (ns_pfrad_K h g) p + ns_Mfac h n * ns_rI h n (ns_tdir ns_vr g) p =
         drop(ns_pfrad_psi h p) * drop(g p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &2` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_K_ADM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`;
                 `\q. drop(ns_pfrad_psi h q) % (g:real^(3,2)finite_sum->real^1) q`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RI_COPR) THEN
  ASM_REWRITE_TAC[DROP_CMUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `ns_rI h n (\q. &1 % ns_pfrad_K h (g:real^(3,2)finite_sum->real^1) q +
                   ns_Mfac h n % ns_tdir ns_vr g q) p` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN REWRITE_TAC[REAL_MUL_LID] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC NS_PF_RADIAL_RI_LINEAR THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_ADM_TDIR];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_RI_EQ THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  REWRITE_TAC[VECTOR_MUL_LID] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC NS_PF_RADIAL_COP_R_PSI THEN ASM_SIMP_TAC[NS_PF_RADIAL_RSHIFT_LDOM] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_pfrad_adm]) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_RSHIFT_LDOM]);;

let NS_PF_RADIAL_IBP_J = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1) p.
     &0 < h /\ h < &1 / &100 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb g /\ p IN ns_ldom h
     ==> ns_rJ h n (ns_pfrad_K h g) p + ns_Mfac h n * ns_rJ h n (ns_tdir ns_vr g) p = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &2` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_K_ADM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`;
                 `\q. drop(ns_pfrad_psi h q) % (g:real^(3,2)finite_sum->real^1) q`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RJ_COPR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `ns_rJ h n (\q. &1 % ns_pfrad_K h (g:real^(3,2)finite_sum->real^1) q +
                   ns_Mfac h n % ns_tdir ns_vr g q) p` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC NS_PF_RADIAL_RJ_LINEAR THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_ADM_TDIR];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_RJ_EQ THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  REWRITE_TAC[VECTOR_MUL_LID] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC NS_PF_RADIAL_COP_R_PSI THEN ASM_SIMP_TAC[NS_PF_RADIAL_RSHIFT_LDOM] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_pfrad_adm]) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_RSHIFT_LDOM]);;

let NS_PF_RADIAL_RI_PD1 = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1) p.
     &0 < h /\ h < &1 / &100 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb g /\ p IN ns_ldom h
     ==> partial_derivative 1 (\p. lift(ns_rI h n g p)) p =
         (ns_dr h * (fstcart p)$1 rpow (ns_dr h - &1)) % lift(ns_rI h n (ns_pfrad_K h g) p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &2` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ASSUME `ns_pfrad_adm h Xa Xb (g:real^(3,2)finite_sum->real^1)`) THEN
  REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RI_DR) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_RI_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`p:real^(3,2)finite_sum`; `4`] th) THEN
                       MP_TAC(SPECL [`p:real^(3,2)finite_sum`; `5`] th)) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_IBP_I) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_rI h n (ns_tdir ns_vr (g:real^(3,2)finite_sum->real^1)) p =
    ns_vr$1 * ns_rI h n (partial_derivative 4 g) p + ns_vr$2 * ns_rI h n (partial_derivative 5 g) p`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ns_tdir ns_vr (g:real^(3,2)finite_sum->real^1) =
                  (\q. ns_vr$1 % partial_derivative 4 g q + ns_vr$2 % partial_derivative 5 g q)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_tdir]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_RADIAL_RI_LINEAR THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL];
    ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `ns_cop_r h n (\p. lift (ns_rI h n (g:real^(3,2)finite_sum->real^1) p)) p = g p` THEN
  ASM_REWRITE_TAC[ns_cop_r; ns_tdir] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP] THEN
  MP_TAC(SPECL [`h:real`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_PSI_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_rI h n (ns_pfrad_K h (g:real^(3,2)finite_sum->real^1)) p +
               ns_Mfac h n *
               (ns_vr$1 * ns_rI h n (partial_derivative 4 g) p +
                ns_vr$2 * ns_rI h n (partial_derivative 5 g) p) =
               drop (ns_pfrad_psi h p) * drop (g p)` THEN
  CONV_TAC REAL_RING);;

let NS_PF_RADIAL_RJ_PD1 = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1) p.
     &0 < h /\ h < &1 / &100 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb g /\ p IN ns_ldom h
     ==> partial_derivative 1 (\p. lift(ns_rJ h n g p)) p =
         (ns_dr h * (fstcart p)$1 rpow (ns_dr h - &1)) % lift(ns_rJ h n (ns_pfrad_K h g) p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &2` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ASSUME `ns_pfrad_adm h Xa Xb (g:real^(3,2)finite_sum->real^1)`) THEN
  REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RJ_DR) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_RJ_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`p:real^(3,2)finite_sum`; `4`] th) THEN
                       MP_TAC(SPECL [`p:real^(3,2)finite_sum`; `5`] th)) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_IBP_J) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_rJ h n (ns_tdir ns_vr (g:real^(3,2)finite_sum->real^1)) p =
    ns_vr$1 * ns_rJ h n (partial_derivative 4 g) p + ns_vr$2 * ns_rJ h n (partial_derivative 5 g) p`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ns_tdir ns_vr (g:real^(3,2)finite_sum->real^1) =
                  (\q. ns_vr$1 % partial_derivative 4 g q + ns_vr$2 % partial_derivative 5 g q)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_tdir]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_RADIAL_RJ_LINEAR THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL];
    ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `ns_cop_r h n (\p. lift (ns_rJ h n (g:real^(3,2)finite_sum->real^1) p)) p = vec 0` THEN
  ASM_REWRITE_TAC[ns_cop_r; ns_tdir] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP; DROP_VEC] THEN
  UNDISCH_TAC `ns_rJ h n (ns_pfrad_K h (g:real^(3,2)finite_sum->real^1)) p +
               ns_Mfac h n *
               (ns_vr$1 * ns_rJ h n (partial_derivative 4 g) p +
                ns_vr$2 * ns_rJ h n (partial_derivative 5 g) p) = &0` THEN
  CONV_TAC REAL_RING);;

print_string "NS_PF_RADIAL_F8C_LOADED\n";;

print_string "NS_PF_RADIAL_F8B_LOADED\n";;

print_string "NS_PF_RADIAL_F8A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: derivative bounds for chart functions of (R, Z, qstar), where   *)
(* qstar = ns_qs h x is the similarity scale (3.2) in chart variables, up to   *)
(* T -> 0 (t -> 1).  Implicit differentiation of q - Z^2 q^(2h) = T gives    *)
(* d_T q = 1 / Phi_q and d_Z q = 2 Z q^(2h) / Phi_q with                     *)
(* Phi_q = 1 - 2h Z^2 q^(2h-1) >= 1 - 2h > 0 on T > 0; so the map            *)
(* gamma: p |-> (R, Z, qstar) satisfies an autonomous system d_i gamma =        *)
(* Gamma_i(gamma), and every derivative of P(gamma) is P'(gamma) with P'     *)
(* smooth.  On the shell gamma takes values in a fixed compact box, which    *)
(* gives uniform bounds of every order (used for chi_m(X), its R-derivative  *)
(* and the bump rho_c = q^(-1/2) rhob(R / sqrt q)).                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two partial-derivative rules on real^N.                                   *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_RPOW_PD = prove
 (`!(u:real^N->real^1) a i w.
     u differentiable (at w) /\ &0 < drop(u w)
     ==> partial_derivative i (\w. lift(drop(u w) rpow a)) w =
         (a * drop(u w) rpow (a - &1)) % partial_derivative i u w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. lift(drop((u:real^N->real^1) w) rpow a)) =
                (lift o (\x. x rpow a) o drop) o u` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MP_TAC(SPECL [`drop((u:real^N->real^1) w)`; `a:real`] HAS_REAL_DERIVATIVE_RPOW) THEN
  ASM_REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT; LIFT_DROP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`i:num`; `u:real^N->real^1`; `lift o (\x. x rpow a) o drop`; `w:real^N`]
    PARTIAL_DERIVATIVE_CHAIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[differentiable] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN REWRITE_TAC[]);;

let NS_PF_RADIAL_COORD_PD = prove
 (`!k i (w:real^N). partial_derivative i (\w. lift(w$k)) w = lift((basis i:real^N)$k)`,
  REPEAT GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_LINEAR o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    SIMP_TAC[]]);;

let NS_PF_RADIAL_COORD_DIFF = prove
 (`!k (w:real^N). (\w. lift(w$k)) differentiable (at w)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN
  REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* Implicit derivatives of q = ns_q h Z T on T > 0.                          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_SQ_PD = prove
 (`!i (w:real^N). partial_derivative i (\w. lift(w$1 pow 2)) w =
                  lift(&2 * w$1 * (basis i:real^N)$1) /\
                  (\w:real^N. lift(w$1 pow 2)) differentiable (at w)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\w:real^N. lift(w$1 pow 2)) = (\w. drop(lift(w$1)) % lift(w$1))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; GSYM LIFT_CMUL; REAL_POW_2]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`i:num`; `\w:real^N. lift(w$1)`; `\w:real^N. lift(w$1)`; `w:real^N`]
      PARTIAL_DERIVATIVE_MUL) THEN
    REWRITE_TAC[NS_PF_RADIAL_COORD_DIFF; NS_PF_RADIAL_COORD_PD] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL; GSYM LIFT_ADD; LIFT_EQ] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC DIFFERENTIABLE_MUL_AT THEN
    REWRITE_TAC[o_DEF; LIFT_DROP; NS_PF_RADIAL_COORD_DIFF; ETA_AX]]);;

let NS_PF_RADIAL_MUL_DIV = prove
 (`!a b c. a * b / c = (a * b) / c`,
  REWRITE_TAC[real_div; REAL_MUL_ASSOC]);;

let NS_PF_RADIAL_Q_PD = prove
 (`!h (w:real^2) i.
     &0 < h /\ h < &1 / &2 /\ &0 < w$2
     ==> partial_derivative i (\w. lift(ns_q h (w$1) (w$2))) w =
         lift(((basis i:real^2)$2 +
               &2 * w$1 * ns_q h (w$1) (w$2) rpow (&2 * h) * (basis i:real^2)$1) /
              (&1 - &2 * h * w$1 pow 2 * ns_q h (w$1) (w$2) rpow (&2 * h - &1)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `u = \w:real^2. lift(ns_q h (w$1) (w$2))` THEN
  ABBREV_TAC `q = ns_q h ((w:real^2)$1) (w$2)` THEN
  MP_TAC(SPECL [`h:real`; `(w:real^2)$1`; `(w:real^2)$2`] NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:real^2->real^1) differentiable (at w)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
    EXPAND_TAC "u" THEN ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop((u:real^2->real^1) w) = q` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN EXPAND_TAC "q" THEN REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  ABBREV_TAC `a2 = \w:real^2. lift(w$1 pow 2)` THEN
  ABBREV_TAC `b2 = \w:real^2. lift(drop((u:real^2->real^1) w) rpow (&2 * h))` THEN
  SUBGOAL_THEN `(a2:real^2->real^1) differentiable (at w) /\
                partial_derivative i a2 w = lift(&2 * (w:real^2)$1 * (basis i:real^2)$1)`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "a2" THEN REWRITE_TAC[NS_PF_RADIAL_SQ_PD]; ALL_TAC] THEN
  SUBGOAL_THEN `(b2:real^2->real^1) differentiable (at w) /\
                partial_derivative i b2 w =
                (&2 * h * q rpow (&2 * h - &1)) % partial_derivative i (u:real^2->real^1) w`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b2" THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\w:real^2. lift(drop((u:real^2->real^1) w) rpow (&2 * h))) =
                    (lift o (\x. x rpow (&2 * h)) o drop) o u` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(u:real^2->real^1) w = lift q` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP]; ALL_TAC] THEN
      MP_TAC(SPECL [`q:real`; `&2 * h`] HAS_REAL_DERIVATIVE_RPOW) THEN
      ASM_REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT; differentiable] THEN MESON_TAC[];
      ASM_SIMP_TAC[NS_PF_RADIAL_RPOW_PD; REAL_MUL_ASSOC]];
    ALL_TAC] THEN
  (* the defining identity, differentiated *)
  SUBGOAL_THEN
   `partial_derivative i (\w:real^2. (u:real^2->real^1) w - drop(a2 w) % b2 w) w =
    partial_derivative i (\w:real^2. lift(w$2)) w`
  MP_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
    ASM_REWRITE_TAC[NS_QSCALE_OPEN_S; IN_ELIM_THM] THEN
    X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["a2"; "b2"; "u"] THEN
    REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL; GSYM LIFT_SUB; LIFT_EQ] THEN
    MP_TAC(SPECL [`h:real`; `(v:real^2)$1`; `(v:real^2)$2`] NS_Q_ROOT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^2. drop((a2:real^2->real^1) w) % (b2:real^2->real^1) w)
                differentiable (at w)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_MUL_AT THEN ASM_REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_SUB; PARTIAL_DERIVATIVE_MUL; NS_PF_RADIAL_COORD_PD; ETA_AX] THEN
  SUBGOAL_THEN `drop((a2:real^2->real^1) w) = (w:real^2)$1 pow 2 /\
                drop((b2:real^2->real^1) w) = q rpow (&2 * h)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a2"; "b2"] THEN ASM_REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_SUB; DROP_ADD; DROP_CMUL; LIFT_DROP] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `D = drop(partial_derivative i (u:real^2->real^1) w)` THEN
  SUBGOAL_THEN `&0 < &1 - &2 * h * (w:real^2)$1 pow 2 * q rpow (&2 * h - &1)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(w:real^2)$1 pow 2 * q rpow (&2 * h - &1) < &1` MP_TAC THENL
     [SUBGOAL_THEN `q rpow (&2 * h - &1) = q rpow (&2 * h) / q` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
      ONCE_REWRITE_TAC[NS_PF_RADIAL_MUL_DIV] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= (w:real^2)$1 pow 2 * q rpow (&2 * h - &1)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC [`(w:real^2)$1 pow 2 * q rpow (&2 * h - &1) < &1`;
                             `h < &1 / &2`; `&0 < h`] THEN
      SPEC_TAC(`(w:real^2)$1 pow 2 * q rpow (&2 * h - &1)`,`y:real`) THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(&2 * h) * y <= (&2 * h) * &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_EQ_RDIV_EQ] THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The map gamma(p) = (R, Z, qstar) and the autonomous system it satisfies.     *)
(* ------------------------------------------------------------------------- *)

let ns_pfrad_gam = new_definition
 `ns_pfrad_gam h (p:real^(3,2)finite_sum) =
    vector[(fstcart p)$1; (fstcart p)$2; ns_qs h (fstcart p)]:real^3`;;

let ns_pfrad_den = new_definition
 `ns_pfrad_den h (y:real^3) = &1 - &2 * h * y$2 pow 2 * y$3 rpow (&2 * h - &1)`;;

let ns_pfrad_W = new_definition
 `ns_pfrad_W h = {y:real^3 | &0 < y$3 /\ &0 < ns_pfrad_den h y}`;;

let ns_pfrad_Gam = new_definition
 `ns_pfrad_Gam h i (y:real^3) =
    if i = 1 then basis 1
    else if i = 2 then basis 2 + (&2 * y$2 * y$3 rpow (&2 * h) / ns_pfrad_den h y) % basis 3
    else if i = 3 then inv(ns_pfrad_den h y) % basis 3
    else vec 0:real^3`;;

(* ------------------------------------------------------------------------- *)
(* Smoothness of lifted real expressions, rule by rule (f, g : real^M->real). *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_SL_CONST = prove
 (`!(s:real^M->bool) c. smooth_map_on s (\x. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_PF_RADIAL_SL_COORD = prove
 (`!(s:real^M->bool) k. open s ==> smooth_map_on s (\x. lift(x$k))`,
  SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;

let NS_PF_RADIAL_SL_ADD = prove
 (`!(s:real^M->bool) f g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
    SMOOTH_MAP_ON_LIFT_ADD) THEN ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_RADIAL_SL_SUB = prove
 (`!(s:real^M->bool) f g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
    SMOOTH_MAP_ON_LIFT_SUB) THEN ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_RADIAL_SL_MUL = prove
 (`!(s:real^M->bool) f g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
    SMOOTH_MAP_ON_LIFT_MUL) THEN ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_RADIAL_SL_NEG = prove
 (`!(s:real^M->bool) f.
     open s /\ smooth_map_on s (\x. lift(f x)) ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_RADIAL_SL_POW = prove
 (`!(s:real^M->bool) f n.
     open s /\ smooth_map_on s (\x. lift(f x)) ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `n:num`] SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_RADIAL_SL_INV = prove
 (`!(s:real^M->bool) f.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> ~(f x = &0))
     ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_RADIAL_SL_DIV = prove
 (`!(s:real^M->bool) f g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
     (!x. x IN s ==> ~(g x = &0))
     ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN
  MATCH_MP_TAC NS_PF_RADIAL_SL_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_RADIAL_SL_INV THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_SL_RPOW = prove
 (`!(s:real^M->bool) f a.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(f x rpow a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `a:real`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_RADIAL_SL_COMP1 = prove
 (`!(s:real^M->bool) (phi:real->real) f.
     open s /\ smooth_map_on (:real^1) (lift o phi o drop) /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(phi(f x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. lift((phi:real->real)(f x))) =
                (lift o phi o drop) o (\x. lift(f x))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV]);;

(* A decomposition tactic for goals smooth_map_on s (\x. lift(e)).          *)
let NS_PF_RADIAL_SL_TAC =
  REPEAT((MATCH_MP_TAC NS_PF_RADIAL_SL_ADD ORELSE MATCH_MP_TAC NS_PF_RADIAL_SL_SUB ORELSE
          MATCH_MP_TAC NS_PF_RADIAL_SL_MUL ORELSE MATCH_MP_TAC NS_PF_RADIAL_SL_NEG ORELSE
          MATCH_MP_TAC NS_PF_RADIAL_SL_POW ORELSE MATCH_MP_TAC NS_PF_RADIAL_SL_DIV ORELSE
          MATCH_MP_TAC NS_PF_RADIAL_SL_INV ORELSE MATCH_MP_TAC NS_PF_RADIAL_SL_RPOW ORELSE
          MATCH_ACCEPT_TAC NS_PF_RADIAL_SL_CONST ORELSE MATCH_MP_TAC NS_PF_RADIAL_SL_COORD ORELSE
          CONJ_TAC) THEN TRY(FIRST_ASSUM ACCEPT_TAC));;

let NS_PF_RADIAL_OPEN_Y3 = prove
 (`open {y:real^3 | &0 < y$3}`,
  MP_TAC(ISPECL [`&0`; `3`] (INST_TYPE [`:3`,`:N`] OPEN_HALFSPACE_COMPONENT_GT)) THEN
  REWRITE_TAC[real_gt]);;

let NS_PF_RADIAL_DEN_SMOOTH = prove
 (`!h. smooth_map_on {y:real^3 | &0 < y$3} (\y. lift(ns_pfrad_den h y))`,
  GEN_TAC THEN REWRITE_TAC[ns_pfrad_den] THEN
  MP_TAC NS_PF_RADIAL_OPEN_Y3 THEN DISCH_TAC THEN NS_PF_RADIAL_SL_TAC THEN
  SIMP_TAC[IN_ELIM_THM]);;

let NS_PF_RADIAL_OPEN_W = prove
 (`!h. open(ns_pfrad_W h)`,
  GEN_TAC THEN REWRITE_TAC[ns_pfrad_W] THEN
  SUBGOAL_THEN `{y:real^3 | &0 < y$3 /\ &0 < ns_pfrad_den h y} =
                {y | y IN {y:real^3 | &0 < y$3} /\ lift(ns_pfrad_den h y) IN {z:real^1 | z$1 > &0}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  REWRITE_TAC[NS_PF_RADIAL_OPEN_Y3; OPEN_HALFSPACE_COMPONENT_GT] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN REWRITE_TAC[NS_PF_RADIAL_DEN_SMOOTH]);;

let NS_PF_RADIAL_W_SUBSET = prove
 (`!h. ns_pfrad_W h SUBSET {y:real^3 | &0 < y$3}`,
  REWRITE_TAC[ns_pfrad_W; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let NS_PF_RADIAL_GAM_SMOOTH_W = prove
 (`!h i. smooth_map_on (ns_pfrad_W h) (ns_pfrad_Gam h i)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!y. y IN ns_pfrad_W h ==> &0 < y$3 /\ ~(ns_pfrad_den h y = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pfrad_W; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `h:real` NS_PF_RADIAL_OPEN_W) THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfrad_W h) (\y. lift(ns_pfrad_den h y))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{y:real^3 | &0 < y$3}` THEN
    REWRITE_TAC[NS_PF_RADIAL_DEN_SMOOTH; NS_PF_RADIAL_W_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfrad_Gam h i = (\y. ns_pfrad_Gam h i y)` SUBST1_TAC THENL
   [REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfrad_Gam] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
    MP_TAC(ISPECL [`ns_pfrad_W h`;
                   `\y:real^3. lift(&2 * y$2 * y$3 rpow (&2 * h) / ns_pfrad_den h y)`;
                   `\y:real^3. basis 3:real^3`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    NS_PF_RADIAL_SL_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 3` THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  (MP_TAC(ISPECL [`ns_pfrad_W h`; `\y:real^3. lift(inv(ns_pfrad_den h y))`;
                   `\y:real^3. basis 3:real^3`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    NS_PF_RADIAL_SL_TAC THEN ASM_SIMP_TAC[]));;

let NS_PF_RADIAL_FST_BASIS = prove
 (`!i k. 1 <= i /\ i <= 5 /\ 1 <= k /\ k <= 3
         ==> (fstcart(basis i:real^(3,2)finite_sum))$k = if i = k then &1 else &0`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[fstcart; LAMBDA_BETA; DIMINDEX_3; DIMINDEX_2; DIMINDEX_FINITE_SUM; ASSUME `1 <= k`;
           ASSUME `k <= 3`] THEN
  MP_TAC(ISPECL [`i:num`; `k:num`] (INST_TYPE [`:(3,2)finite_sum`,`:N`] BASIS_COMPONENT)) THEN
  SIMP_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `i:num = k` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let NS_PF_RADIAL_DEN_POS = prove
 (`!h z t. &0 < h /\ h < &1 / &2 /\ &0 < t
           ==> &0 < &1 - &2 * h * z pow 2 * ns_q h z t rpow (&2 * h - &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real`; `t:real`] NS_Q_ROOT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = ns_q h z t` THEN STRIP_TAC THEN
  SUBGOAL_THEN `z pow 2 * q rpow (&2 * h - &1) < &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `q rpow (&2 * h - &1) = q rpow (&2 * h) / q` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[NS_PF_RADIAL_MUL_DIV] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= z pow 2 * q rpow (&2 * h - &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * h) * (z pow 2 * q rpow (&2 * h - &1)) <= (&2 * h) * &1` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NS_PF_RADIAL_GAM_LDOM = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on (ns_ldom h) (ns_pfrad_gam h) /\
           IMAGE (ns_pfrad_gam h) (ns_ldom h) SUBSET ns_pfrad_W h`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN
     `ns_pfrad_gam h =
      (\p. drop(lift((fstcart p)$1)) % basis 1 + drop(lift((fstcart p)$2)) % basis 2 +
           drop(lift(ns_qs h (fstcart p))) % basis 3)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_pfrad_gam; LIFT_DROP] THEN GEN_TAC THEN
      SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
               VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THENL
     [MATCH_MP_TAC NS_PF_RADIAL_R_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_LINEAR_SMOOTH THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                  LIFT_ADD; LIFT_CMUL];
      MATCH_MP_TAC NS_PF_RADIAL_FST_SMOOTH THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
      ASM_SIMP_TAC[NS_PF_RADIAL_QS_SMOOTH; NS_PF_RADIAL_CDOM_T]];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_pfrad_W; ns_pfrad_gam; IN_ELIM_THM; VECTOR_3;
                ns_pfrad_den] THEN
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_LDOM_QS) THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_qs] THEN MATCH_MP_TAC NS_PF_RADIAL_DEN_POS THEN ASM_REWRITE_TAC[]]);;

let NS_PF_RADIAL_QS_PD5 = prove
 (`!h (p:real^(3,2)finite_sum) i.
     &0 < h /\ h < &1 / &2 /\ &0 < (fstcart p)$3
     ==> partial_derivative i (\p. lift(ns_qs h (fstcart p))) p =
         lift(((fstcart(basis i:real^(3,2)finite_sum))$3 +
               &2 * (fstcart p)$2 * ns_qs h (fstcart p) rpow (&2 * h) *
               (fstcart(basis i:real^(3,2)finite_sum))$2) /
              (&1 - &2 * h * (fstcart p)$2 pow 2 * ns_qs h (fstcart p) rpow (&2 * h - &1)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `u = \w:real^2. lift(ns_q h (w$1) (w$2))` THEN
  ABBREV_TAC `L = \p:real^(3,2)finite_sum. vector[(fstcart p)$2; (fstcart p)$3]:real^2` THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(ns_qs h (fstcart p))) = (u:real^2->real^1) o L`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "L"] THEN REWRITE_TAC[FUN_EQ_THM; o_THM; ns_qs; VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `linear (L:real^(3,2)finite_sum->real^2)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; FSTCART_ADD; FSTCART_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (L:real^(3,2)finite_sum->real^2) p$2` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN ASM_REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:real^2->real^1) differentiable (at (L(p:real^(3,2)finite_sum)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
    EXPAND_TAC "u" THEN ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `L:real^(3,2)finite_sum->real^2`; `u:real^2->real^1`;
                 `p:real^(3,2)finite_sum`] PARTIAL_DERIVATIVE_CHAIN) THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; PARTIAL_DERIVATIVE_LINEAR] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(L:real^(3,2)finite_sum->real^2) (basis i) =
                (fstcart(basis i:real^(3,2)finite_sum))$2 % basis 1 +
                (fstcart(basis i:real^(3,2)finite_sum))$3 % basis 2`
  SUBST1_TAC THENL
   [EXPAND_TAC "L" THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
  ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL] THEN REWRITE_TAC[GSYM partial_derivative] THEN
  EXPAND_TAC "u" THEN
  MP_TAC(SPECL [`h:real`; `(L:real^(3,2)finite_sum->real^2) p`; `1`] NS_PF_RADIAL_Q_PD) THEN
  MP_TAC(SPECL [`h:real`; `(L:real^(3,2)finite_sum->real^2) p`; `2`] NS_PF_RADIAL_Q_PD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  EXPAND_TAC "L" THEN
  SIMP_TAC[VECTOR_2; BASIS_COMPONENT; DIMINDEX_2; ARITH; ns_qs] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD; LIFT_EQ] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_GAM_PD = prove
 (`!h (p:real^(3,2)finite_sum) i.
     &0 < h /\ h < &1 / &2 /\ p IN ns_ldom h /\ 1 <= i /\ i <= 5
     ==> partial_derivative i (ns_pfrad_gam h) p = ns_pfrad_Gam h i (ns_pfrad_gam h p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_LDOM_QS) THEN
  SUBGOAL_THEN `ns_pfrad_gam h differentiable (at (p:real^(3,2)finite_sum))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_GAM_LDOM];
    ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3] THEN
  SUBGOAL_THEN
   `!k. (partial_derivative i (ns_pfrad_gam h) (p:real^(3,2)finite_sum))$k =
        drop(partial_derivative i (\p. lift(ns_pfrad_gam h p$k)) p)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT; LIFT_DROP; ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfrad_gam; VECTOR_3] THEN
  REWRITE_TAC[NS_PF_RADIAL_COORD_PD] THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift((fstcart p)$1)) = (\p. lift(p$1)) /\
                (\p:real^(3,2)finite_sum. lift((fstcart p)$2)) = (\p. lift(p$2))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN
    SIMP_TAC[fstcart; LAMBDA_BETA; DIMINDEX_3; ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_COORD_PD; NS_PF_RADIAL_QS_PD5; LIFT_DROP] THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                    ==> (basis i:real^(3,2)finite_sum)$k = (fstcart(basis i:real^(3,2)finite_sum))$k`
  (fun th -> SIMP_TAC[th; ARITH]) THENL
   [SIMP_TAC[fstcart; LAMBDA_BETA; DIMINDEX_3]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_FST_BASIS; ARITH] THEN
  REWRITE_TAC[ns_pfrad_Gam; ns_pfrad_den; VECTOR_3] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
  SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH;
           VEC_COMPONENT] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Derivatives of P o gamma are P' o gamma with P' smooth on W.              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_FRECHET_APPLY_SMOOTH = prove
 (`!(W:real^3->bool) (P:real^3->real^N) (v:real^3->real^3).
     open W /\ smooth_map_on W P /\ smooth_map_on W v
     ==> smooth_map_on W (\y. frechet_derivative P (at y) (v y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\y. vsum(1..3) (\j. drop(lift((v:real^3->real^3) y$j)) %
                                  partial_derivative j (P:real^3->real^N) y)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    SUBGOAL_THEN `(P:real^3->real^N) differentiable (at y)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `W:real^3->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
    ASM_SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG; DIMINDEX_3; o_DEF; LINEAR_CMUL] THEN
    REWRITE_TAC[partial_derivative];
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`W:real^3->bool`; `\y. lift((v:real^3->real^3) y$j)`;
                   `partial_derivative j (P:real^3->real^N)`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; SMOOTH_MAP_ON_LIFT_COMPONENT; ETA_AX]]);;

let NS_PF_RADIAL_GAM_ITER = prove
 (`!h l. &0 < h /\ h < &1 / &2 /\ ALL (\i. 1 <= i /\ i <= 5) l
         ==> !(P:real^3->real^N).
               smooth_map_on (ns_pfrad_W h) P
               ==> ?P'. smooth_map_on (ns_pfrad_W h) P' /\
                        !p. p IN ns_ldom h
                            ==> iterated_partial l (P o ns_pfrad_gam h) p = P'(ns_pfrad_gam h p)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; iterated_partial] THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `P:real^3->real^N` THEN ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  STRIP_TAC THEN X_GEN_TAC `P:real^3->real^N` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:real^3->real^N` o
                REWRITE_RULE[ASSUME `&0 < h`; ASSUME `h < &1 / &2`;
                             ASSUME `ALL (\i. 1 <= i /\ i <= 5) t`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P2:real^3->real^N` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\y. frechet_derivative (P2:real^3->real^N) (at y) (ns_pfrad_Gam h h' y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_FRECHET_APPLY_SMOOTH THEN
    ASM_REWRITE_TAC[NS_PF_RADIAL_OPEN_W; NS_PF_RADIAL_GAM_SMOOTH_W; ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h':num`; `iterated_partial t ((P:real^3->real^N) o ns_pfrad_gam h)`;
                 `(P2:real^3->real^N) o ns_pfrad_gam h`; `ns_ldom h`; `p:real^(3,2)finite_sum`]
    PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; o_THM] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `h:real` NS_PF_RADIAL_GAM_LDOM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h':num`; `ns_pfrad_gam h`; `P2:real^3->real^N`; `p:real^(3,2)finite_sum`]
    PARTIAL_DERIVATIVE_CHAIN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THENL
     [EXISTS_TAC `ns_ldom h` THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM];
      EXISTS_TAC `ns_pfrad_W h` THEN ASM_REWRITE_TAC[NS_PF_RADIAL_OPEN_W] THEN
      ASM SET_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_GAM_PD]);;

(* ------------------------------------------------------------------------- *)
(* Uniform bounds on the shell: gamma maps the shell into a compact box      *)
(* inside W (here h < 1/32).                                                 *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_QPOW_HALF = prove
 (`!h q. &0 < h /\ h <= &1 / &4 /\ inv(&4) <= q ==> &1 / &2 <= q rpow (&2 * h)`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `inv(&4) rpow (&2 * h)` THEN
  CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `inv(&4) = (&1 / &2) rpow &2` SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_POW] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[RPOW_RPOW; REAL_ARITH `&0 <= &1 / &2`] THEN
  MP_TAC(SPECL [`&1`; `&2 * &2 * h`; `&1 / &2`] RPOW_MONO_INV) THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_YPOW_LE4 = prove
 (`!h y. &0 < h /\ h < &1 / &2 /\ inv(&4) <= y ==> y rpow (&2 * h - &1) <= &4`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 * h - &1 = --(&1 - &2 * h)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG] THEN
  SUBGOAL_THEN `inv(&4) <= y rpow (&1 - &2 * h)` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `inv(&4) rpow (&1 - &2 * h)` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`&1`; `&1 - &2 * h`; `inv(&4)`] RPOW_MONO_INV) THEN
      REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC];
    DISCH_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_RADIAL_SHELL_RANGE = prove
 (`!h Xa Xb (p:real^(3,2)finite_sum).
     &0 < h /\ h < &1 / &4 /\ &0 < Xa /\ Xa < Xb /\ p IN ns_shell h Xa Xb
     ==> min (&1) (Xa / &2) < (fstcart p)$1 /\ (fstcart p)$1 < &8 * Xb + &1 /\
         abs((fstcart p)$2) < &3 /\
         inv(&4) < ns_qs h (fstcart p) /\ ns_qs h (fstcart p) < &4`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_shell; ns_cdom; IN_ELIM_THM; ns_Xc] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `R = (fstcart(p:real^(3,2)finite_sum))$1` THEN
  ABBREV_TAC `q = ns_qs h (fstcart(p:real^(3,2)finite_sum))` THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `R pow 2 <= Xa / &2` MP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `min (&1) (Xa / &2) pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_POW_2] THEN
        TRANS_TAC REAL_LE_TRANS `&1 * min (&1) (Xa / &2)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    UNDISCH_TAC `Xa < R pow 2 / (&2 * q)` THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH
      `&0 < q ==> &0 < &2 * q`] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= Xa * (&2 * q - inv(&2))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&8 * Xb + &1 <= R pow 2` MP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `R:real` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_POW_2] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `R pow 2 / (&2 * q) < Xb` THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH
      `&0 < q ==> &0 < &2 * q`] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `Xb * (&2 * q) <= Xb * &8` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `(fstcart(p:real^(3,2)finite_sum))$2`; `(fstcart(p:real^(3,2)finite_sum))$3`]
    NS_Q_ROOT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM ns_qs] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(fstcart(p:real^(3,2)finite_sum))$2 pow 2 * q rpow (&2 * h) < q` MP_TAC THENL
   [UNDISCH_TAC `q - (fstcart(p:real^(3,2)finite_sum))$2 pow 2 * q rpow (&2 * h) =
                 (fstcart p)$3` THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `q:real`] NS_PF_RADIAL_QPOW_HALF) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(fstcart(p:real^(3,2)finite_sum))$2 pow 2 * (&1 / &2) < &4` MP_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `(fstcart(p:real^(3,2)finite_sum))$2 pow 2 * q rpow (&2 * h)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
  MP_TAC(SPEC `(fstcart(p:real^(3,2)finite_sum))$2` REAL_ABS_POS) THEN
  SPEC_TAC(`abs((fstcart(p:real^(3,2)finite_sum))$2)`,`z:real`) THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `&3 <= z` THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `&3 pow 2 <= z pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `z pow 2 * (&1 / &2) < &4` THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_BOX_IN_W = prove
 (`!h r1 r2. &0 < h /\ h < &1 / &72
             ==> interval[vector[r1; --(&3); inv(&4)], vector[r2; &3; &4]] SUBSET ns_pfrad_W h`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3; ns_pfrad_W; IN_ELIM_THM;
              ns_pfrad_den] THEN
  X_GEN_TAC `y:real^3` THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `(y:real^3)$3`] NS_PF_RADIAL_YPOW_LE4) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `&0 <= (y:real^3)$3 rpow (&2 * h - &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(y:real^3)$2 pow 2 <= &9` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs((y:real^3)$2) <= &3` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MP_TAC(SPEC `(y:real^3)$2` REAL_ABS_POS) THEN
    SPEC_TAC(`abs((y:real^3)$2)`,`z:real`) THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `z pow 2 <= &3 pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:real^3)$2 pow 2 * y$3 rpow (&2 * h - &1) <= &9 * &4` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(&2 * h) * ((y:real^3)$2 pow 2 * y$3 rpow (&2 * h - &1)) <= (&2 * h) * (&9 * &4)`
  MP_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NS_PF_RADIAL_GAM_IN_BOX = prove
 (`!h Xa Xb (p:real^(3,2)finite_sum).
     &0 < h /\ h < &1 / &4 /\ &0 < Xa /\ Xa < Xb /\ p IN ns_shell h Xa Xb
     ==> ns_pfrad_gam h p IN
         interval[vector[min (&1) (Xa / &2); --(&3); inv(&4)], vector[&8 * Xb + &1; &3; &4]]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_SHELL_RANGE) THEN
  REWRITE_TAC[ns_pfrad_gam; IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REAL_ARITH_TAC);;

let NS_PF_RADIAL_SHELL_LDOM = prove
 (`!h Xa Xb. ns_shell h Xa Xb SUBSET ns_ldom h`,
  REWRITE_TAC[ns_shell; ns_ldom; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

(* Uniform bounds of all derivatives of P(R, Z, qstar) on the shell.          *)
let NS_PF_RADIAL_COEFF_BOUND = prove
 (`!h Xa Xb (P:real^3->real^N) l.
     &0 < h /\ h < &1 / &72 /\ &0 < Xa /\ Xa < Xb /\ smooth_map_on (ns_pfrad_W h) P /\
     ALL (\i. 1 <= i /\ i <= 5) l
     ==> ?B. !p. p IN ns_shell h Xa Xb
                 ==> norm(iterated_partial l (P o ns_pfrad_gam h) p) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `l:num list`] NS_PF_RADIAL_GAM_ITER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:real^3->real^N`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P':real^3->real^N` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `K = interval[vector[min (&1) (Xa / &2); --(&3); inv(&4)],
                           vector[&8 * Xb + &1; &3; &4]]:real^3->bool` THEN
  SUBGOAL_THEN `compact (IMAGE (P':real^3->real^N) K)` MP_TAC THENL
   [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN EXPAND_TAC "K" THEN
    REWRITE_TAC[COMPACT_INTERVAL] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `ns_pfrad_W h` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; NS_PF_RADIAL_OPEN_W] THEN
    EXPAND_TAC "K" THEN MATCH_MP_TAC NS_PF_RADIAL_BOX_IN_W THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:real` THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `p IN ns_ldom h` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_RADIAL_SHELL_LDOM; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "K" THEN
  MATCH_MP_TAC NS_PF_RADIAL_GAM_IN_BOX THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_RADIAL_F9F_LOADED\n";;

print_string "NS_PF_RADIAL_F9E_LOADED\n";;

print_string "NS_PF_RADIAL_F9D_LOADED\n";;

print_string "NS_PF_RADIAL_F9C_LOADED\n";;

print_string "NS_PF_RADIAL_F9B_LOADED\n";;

print_string "NS_PF_RADIAL_F9A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f10: quasi-monotonicity of the flat weight near the shell edges  *)
(* (the monotonicity observation of Step 1 of the paper's proof of Lemma    *)
(* 8.2): with u = log(X / Xa), the function u^(-b) exp(-aa / u^2) is         *)
(* increasing for small u, hence delta^(-b) zeta at a point closer to an     *)
(* edge is bounded by a constant times its value at a point further inside. *)
(* ========================================================================= *)

let NS_PF_RADIAL_INVPOW_EXP = prove
 (`!u b. &0 < u ==> inv(u) pow b = exp(--(&b * log u))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM REAL_POW_INV; GSYM LOG_INV; GSYM LOG_POW; REAL_LT_INV_EQ;
               REAL_POW_LT; EXP_LOG] THEN
  REWRITE_TAC[REAL_POW_INV] THEN
  SUBGOAL_THEN `&0 < inv(u pow b)` (fun th -> SIMP_TAC[th; EXP_LOG]) THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_POW_LT]);;

let NS_PF_RADIAL_PHI_ARITH = prove
 (`!aa b u1 u2 t A.
     &0 < u1 /\ &1 <= t /\ u2 = t * u1 /\ A * u2 pow 2 = aa /\ b / &2 <= A /\
     log t <= t - &1 /\ &0 <= b
     ==> b * log t <= aa / u1 pow 2 - aa / u2 pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `aa / u1 pow 2 - aa / u2 pow 2 = A * (t pow 2 - &1)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < u1` THEN UNDISCH_TAC `&1 <= t` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `b * (t - &1) <= A * (t pow 2 - &1)` MP_TAC THENL
   [SUBGOAL_THEN `&0 <= b / &2 * (t - &1) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `b / &2 * (t pow 2 - &1) <= A * (t pow 2 - &1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&1 pow 2 <= t pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `b * log t <= b * (t - &1)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

let NS_PF_RADIAL_PHI_MONO = prove
 (`!aa b u1 u2.
     &0 < aa /\ &0 < u1 /\ u1 <= u2 /\ u2 <= &2 * aa / (&b + &2 * aa)
     ==> inv(u1) pow b * exp(--(aa / u1 pow 2)) <= inv(u2) pow b * exp(--(aa / u2 pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < u2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_INVPOW_EXP; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `&0 < &b + &2 * aa` ASSUME_TAC THENL
   [MP_TAC(SPEC `b:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `u2 <= &1` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&2 * aa / (&b + &2 * aa)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NS_PF_RADIAL_MUL_DIV] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
    MP_TAC(SPEC `b:num` REAL_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`aa:real`; `&b`; `u1:real`; `u2:real`; `u2 / u1`; `aa / u2 pow 2`]
    NS_PF_RADIAL_PHI_ARITH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID];
      UNDISCH_TAC `&0 < u1` THEN CONV_TAC REAL_FIELD;
      UNDISCH_TAC `&0 < u2` THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT] THEN
      SUBGOAL_THEN `u2 pow 2 <= u2` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_POW_2] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `u2 * (&b + &2 * aa) <= &2 * aa` MP_TAC THENL
       [UNDISCH_TAC `u2 <= &2 * aa / (&b + &2 * aa)` THEN
        ONCE_REWRITE_TAC[NS_PF_RADIAL_MUL_DIV] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ];
        ALL_TAC] THEN
      SUBGOAL_THEN `u2 pow 2 * (&b + &2 * aa) <= u2 * (&b + &2 * aa)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= u2 pow 2 * aa` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REAL_ARITH_TAC;
      MP_TAC(SPEC `u2 / u1 - &1` LOG_LE) THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_SUB_LE; REAL_LE_RDIV_EQ; REAL_MUL_LID];
        REWRITE_TAC[REAL_ARITH `&1 + (t - &1) = t`]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_DIV] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_PHI_QUASI = prove
 (`!aa b. &0 < aa
          ==> ?C. &0 < C /\
                  !u1 u2. &0 < u1 /\ u1 <= u2
                          ==> inv(min (&1) u1) pow b * exp(--(aa / u1 pow 2)) <=
                              C * inv(min (&1) u2) pow b * exp(--(aa / u2 pow 2))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `us = &2 * aa / (&b + &2 * aa)` THEN
  SUBGOAL_THEN `&0 < us /\ us <= &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "us" THEN ONCE_REWRITE_TAC[NS_PF_RADIAL_MUL_DIV] THEN
    SUBGOAL_THEN `&0 < &b + &2 * aa` ASSUME_TAC THENL
     [MP_TAC(SPEC `b:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_MUL_LZERO; REAL_MUL_LID] THEN
    MP_TAC(SPEC `b:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `inv(us) pow b * exp(aa / us pow 2)` THEN
  SUBGOAL_THEN `&1 <= inv(us) pow b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= exp(aa / us pow 2)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < u2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!u. &0 < u ==> &0 <= inv(min (&1) u) pow b * exp(--(aa / u pow 2))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the value at the turning point bounds everything below it *)
  SUBGOAL_THEN `!u. &0 < u
                    ==> inv(min (&1) u) pow b * exp(--(aa / u pow 2)) <= inv(us) pow b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `u <= us` THENL
     [TRANS_TAC REAL_LE_TRANS `inv(us) pow b * exp(--(aa / us pow 2))` THEN CONJ_TAC THENL
       [SUBGOAL_THEN `min (&1) u = u /\ min (&1) us = us` STRIP_ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`aa:real`; `b:num`; `u:real`; `us:real`] NS_PF_RADIAL_PHI_MONO) THEN
        ASM_REWRITE_TAC[REAL_LE_REFL];
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
        REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
        REWRITE_TAC[REAL_EXP_POS_LE];
        REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_CASES_TAC `u2 <= us` THENL
   [SUBGOAL_THEN `min (&1) u1 = u1 /\ min (&1) u2 = u2` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `inv(u2) pow b * exp(--(aa / u2 pow 2))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_PHI_MONO THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "us" THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `inv(us) pow b` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&1 <= exp(aa / us pow 2) * exp(--(aa / u2 pow 2))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD; GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN
    REWRITE_TAC[REAL_ARITH `&0 <= x + --y <=> y <= x`; real_div] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= inv(min (&1) u2) pow b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(inv(us) pow b * exp(aa / us pow 2)) * inv(min (&1) u2) pow b * exp(--(aa / u2 pow 2)) =
    inv(us) pow b * ((exp(aa / us pow 2) * exp(--(aa / u2 pow 2))) * inv(min (&1) u2) pow b)`
  SUBST1_TAC THENL [REWRITE_TAC[REAL_MUL_AC]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_MIN3_LOWER = prove
 (`!u d c. &0 < u /\ &0 < c /\ c <= d
           ==> min (&1) c * min (&1) u <= min (&1) (min u d) /\ &0 < min (&1) (min u d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  ASM_CASES_TAC `u <= d` THENL
   [SUBGOAL_THEN `min (&1) (min u d) = min (&1) u` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `min (&1) c * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let NS_PF_RADIAL_GEN_WEIGHT = prove
 (`!aa ab b c. &0 < aa /\ &0 < ab /\ &0 < c
     ==> ?C. &0 < C /\
             !u1 u2 d1 d2. &0 < u1 /\ u1 <= u2 /\ c <= d1 /\ c <= d2
                ==> inv(min (&1) (min u1 d1)) pow b * exp(--(aa / u1 pow 2) - ab / d1 pow 2) <=
                    C * inv(min (&1) (min u2 d2)) pow b * exp(--(aa / u2 pow 2) - ab / d2 pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`aa:real`; `b:num`] NS_PF_RADIAL_PHI_QUASI) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `c1 = min (&1) c` THEN
  SUBGOAL_THEN `&0 < c1 /\ c1 <= &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c1" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `inv(c1) pow b * C0 * exp(ab / c pow 2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_INV_EQ] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < u2 /\ &0 < d1 /\ &0 < d2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`u1:real`; `d1:real`; `c:real`] NS_PF_RADIAL_MIN3_LOWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `m1 = min (&1) u1` THEN ABBREV_TAC `m2 = min (&1) u2` THEN
  ABBREV_TAC `M1 = min (&1) (min u1 d1)` THEN ABBREV_TAC `M2 = min (&1) (min u2 d2)` THEN
  SUBGOAL_THEN `&0 < m1 /\ &0 < m2 /\ &0 < M2 /\ M2 <= m2` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m1"; "m2"; "M2"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* left side *)
  SUBGOAL_THEN `inv(M1) pow b <= inv(c1) pow b * inv(m1) pow b` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL; GSYM REAL_INV_MUL] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(aa / u1 pow 2) - ab / d1 pow 2) <= exp(--(aa / u1 pow 2))` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE; REAL_ARITH `--x - y <= --x <=> &0 <= y`] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* right side *)
  SUBGOAL_THEN `inv(m2) pow b <= inv(M2) pow b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(aa / u2 pow 2)) * exp(--(ab / c pow 2)) <=
                exp(--(aa / u2 pow 2) - ab / d2 pow 2)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    REWRITE_TAC[REAL_ARITH `--x + --y <= --x - z <=> z <= y`; real_div] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u1:real`; `u2:real`]) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* combine *)
  SUBGOAL_THEN `!x. &0 <= inv(x) pow b <=> &0 <= inv x pow b` (K ALL_TAC) THENL
   [REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(inv(c1) pow b * inv(m1) pow b) * exp(--(aa / u1 pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `inv(c1) pow b * (C0 * inv(m2) pow b * exp(--(aa / u2 pow 2)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(inv(c1) pow b * C0 * exp(ab / c pow 2)) * inv(M2) pow b * exp(--(aa / u2 pow 2) - ab / d2 pow 2) =
    inv(c1) pow b * (C0 * (exp(ab / c pow 2) * inv(M2) pow b * exp(--(aa / u2 pow 2) - ab / d2 pow 2)))`
  SUBST1_TAC THENL [REWRITE_TAC[REAL_MUL_AC]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_INV_EQ; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv(m2) pow b * exp(--(aa / u2 pow 2)) =
                exp(ab / c pow 2) * inv(m2) pow b * (exp(--(aa / u2 pow 2)) * exp(--(ab / c pow 2)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `exp(ab / c pow 2) * exp(--(ab / c pow 2)) = &1` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_ARITH `x + --x = &0`; REAL_EXP_0]; ALL_TAC] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE]]);;

let NS_PF_RADIAL_LOG_MONO = prove
 (`!x y. &0 < x /\ x <= y ==> log x <= log y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_WEIGHT_INNER = prove
 (`!aa ab Xa Xb Xr b.
     &0 < aa /\ &0 < ab /\ &0 < Xa /\ Xa < Xr /\ Xr < Xb
     ==> ?C. &0 < C /\
             !X1 X2. Xa < X1 /\ X1 <= X2 /\ X2 <= Xr
                     ==> inv(ns_delta Xa Xb X1) pow b * ns_flatw aa ab Xa Xb X1 <=
                         C * inv(ns_delta Xa Xb X2) pow b * ns_flatw aa ab Xa Xb X2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Xr /\ &0 < Xb` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`aa:real`; `ab:real`; `b:num`; `log(Xb / Xr)`] NS_PF_RADIAL_GEN_WEIGHT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LOG_POS_LT THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X1 /\ &0 < X2 /\ X2 < Xb /\ Xa < X2 /\ X1 < Xb` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_delta; ns_flatw] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
    MATCH_MP_TAC NS_PF_RADIAL_LOG_MONO THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_DIV2_EQ];
    MATCH_MP_TAC NS_PF_RADIAL_LOG_MONO THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_PF_RADIAL_LOG_MONO THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]]);;

let NS_PF_RADIAL_WEIGHT_OUTER = prove
 (`!aa ab Xa Xb Xl b.
     &0 < aa /\ &0 < ab /\ &0 < Xa /\ Xa < Xl /\ Xl < Xb
     ==> ?C. &0 < C /\
             !X1 X2. Xl <= X2 /\ X2 <= X1 /\ X1 < Xb
                     ==> inv(ns_delta Xa Xb X1) pow b * ns_flatw aa ab Xa Xb X1 <=
                         C * inv(ns_delta Xa Xb X2) pow b * ns_flatw aa ab Xa Xb X2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Xl /\ &0 < Xb` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`ab:real`; `aa:real`; `b:num`; `log(Xl / Xa)`] NS_PF_RADIAL_GEN_WEIGHT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LOG_POS_LT THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X1 /\ &0 < X2 /\ X2 < Xb /\ Xa < X2 /\ Xa < X1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_delta; ns_flatw] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `min (&1) (min x y) = min (&1) (min y x)`] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `--x - y = --y - x`] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
    MATCH_MP_TAC NS_PF_RADIAL_LOG_MONO THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_PF_RADIAL_LOG_MONO THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_DIV2_EQ] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_RADIAL_LOG_MONO THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_DIV2_EQ]]);;

(* The weight factor delta^(-b) zeta is bounded on the shell, and bounded   *)
(* below on any compact sub-interval of (Xa, Xb).                           *)
let NS_PF_RADIAL_PHI_BOUNDED = prove
 (`!aa b. &0 < aa
          ==> ?B. !u. &0 < u ==> inv(min (&1) u) pow b * exp(--(aa / u pow 2)) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`aa:real`; `b:num`] NS_PF_RADIAL_PHI_QUASI) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `u:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:real`; `max u (&1)`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `min (&1) (max u (&1)) = &1` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_INV_1; REAL_POW_ONE; REAL_MUL_LID] THEN
  SUBGOAL_THEN `exp(--(aa / max u (&1) pow 2)) <= &1` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `C * exp(--(aa / max u (&1) pow 2))` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_WEIGHT_BOUNDED = prove
 (`!aa ab Xa Xb b.
     &0 < aa /\ &0 < ab /\ &0 < Xa /\ Xa < Xb
     ==> ?C. !X. Xa < X /\ X < Xb ==> inv(ns_delta Xa Xb X) pow b * ns_flatw aa ab Xa Xb X <= C`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`aa:real`; `b:num`] NS_PF_RADIAL_PHI_BOUNDED) THEN
  MP_TAC(SPECL [`ab:real`; `b:num`] NS_PF_RADIAL_PHI_BOUNDED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real` (LABEL_TAC "b2")) THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` (LABEL_TAC "b1")) THEN
  EXISTS_TAC `max B1 B2` THEN X_GEN_TAC `X:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_delta; ns_flatw] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(X / Xa) /\ &0 < log(Xb / X)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  ABBREV_TAC `u = log(X / Xa)` THEN ABBREV_TAC `d = log(Xb / X)` THEN
  REWRITE_TAC[REAL_ARITH `--x - y = --x + --y`; REAL_EXP_ADD] THEN
  SUBGOAL_THEN `exp(--(aa / u pow 2)) <= &1 /\ exp(--(ab / d pow 2)) <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `u <= d` THENL
   [SUBGOAL_THEN `min (&1) (min u d) = min (&1) u` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "b1" (MP_TAC o SPEC `u:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `inv(min (&1) u) pow b * exp(--(aa / u pow 2))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `min (&1) (min u d) = min (&1) d` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "b2" (MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `inv(min (&1) d) pow b * exp(--(ab / d pow 2))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    REWRITE_TAC[REAL_ARITH `a * b * c = (a * c) * b:real`] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_RADIAL_WEIGHT_BELOW = prove
 (`!aa ab Xa Xb Xl Xr b.
     &0 < aa /\ &0 < ab /\ &0 < Xa /\ Xa < Xl /\ Xl <= Xr /\ Xr < Xb
     ==> ?c. &0 < c /\
             !X. Xl <= X /\ X <= Xr ==> c <= inv(ns_delta Xa Xb X) pow b * ns_flatw aa ab Xa Xb X`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Xl /\ &0 < Xr /\ &0 < Xb` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(Xl / Xa) /\ &0 < log(Xb / Xr)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  EXISTS_TAC `exp(--(aa / log(Xl / Xa) pow 2) - ab / log(Xb / Xr) pow 2)` THEN
  REWRITE_TAC[REAL_EXP_POS_LT] THEN X_GEN_TAC `X:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `Xa < X /\ X < Xb /\ &0 < X` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_delta; ns_flatw] THEN
  SUBGOAL_THEN `log(Xl / Xa) <= log(X / Xa) /\ log(Xb / Xr) <= log(Xb / X)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_LOG_MONO THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_DIV2_EQ] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `u = log(X / Xa)` THEN ABBREV_TAC `d = log(Xb / X)` THEN
  ABBREV_TAC `l1 = log(Xl / Xa)` THEN ABBREV_TAC `l2 = log(Xb / Xr)` THEN
  SUBGOAL_THEN `&1 <= inv(min (&1) (min u d)) pow b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `exp(--(aa / u pow 2) - ab / d pow 2)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE; REAL_ARITH `--a - b <= --c - d <=> c + d <= a + b`] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN REWRITE_TAC[real_div] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE]]);;

print_string "NS_PF_RADIAL_F10B_LOADED\n";;

print_string "NS_PF_RADIAL_F10A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f11: coefficient jets of functions of R, the weighted bounds of  *)
(* K g = d_R(psi g), and the generic induction over the derivative order    *)
(* that turns the radial derivative formulas (directions 2..5 commute with   *)
(* the operator, direction 1 gives d R^(d-1) times the operator applied to   *)
(* K g) and an order-zero estimate into weighted bounds of every order.      *)
(* ========================================================================= *)

let NS_PF_RADIAL_RCOEFF_JETS = prove
 (`!e K R1 R2 m. &0 < R1 /\ R1 < R2
     ==> ?J. &0 <= J /\
             !l p. ALL (\i. 1 <= i /\ i <= 5) l /\ LENGTH l <= m /\
                   R1 < fstcart p$1 /\ fstcart p$1 < R2
                   ==> norm(iterated_partial l
                              (\p:real^(3,2)finite_sum. lift(K * fstcart p$1 rpow e)) p) <= J`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`e:real`; `R1:real`; `R2:real`; `m:num`] NS_PF_RADIAL_RPOW_JETS) THEN
  ASM_REWRITE_TAC[NS_PF_RADIAL_DIM5] THEN DISCH_THEN(X_CHOOSE_TAC `J:real`) THEN
  EXISTS_TAC `abs K * max J (&0)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open {p:real^(3,2)finite_sum | R1 < fstcart p$1 /\ fstcart p$1 < R2}` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_RADIAL_OPEN_RBAND]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `{p:real^(3,2)finite_sum | R1 < fstcart p$1 /\ fstcart p$1 < R2}`;
                 `K:real`; `\p:real^(3,2)finite_sum. lift(fstcart p$1 rpow e)`]
    NS_PF_RADIAL_ITERATED_PARTIAL_CMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_SMOOTH_RPOW_R THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM LIFT_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NORM_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= J ==> x <= max J (&0)`) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* psi as a power of R.                                                      *)
let NS_PF_RADIAL_PSI_RPOW = prove
 (`!h (q:real^(3,2)finite_sum).
     &0 < (fstcart q)$1
     ==> ns_pfrad_psi h q = lift(inv(ns_dr h) * (fstcart q)$1 rpow (&1 - ns_dr h))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfrad_psi; LIFT_EQ; REAL_INV_MUL] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM RPOW_NEG] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* Weighted bound of n-independent coefficients of R with bounded jets.     *)
let NS_PF_RADIAL_RCOEFF_WB = prove
 (`!(c:ns69ctx) n0 e K.
     ns69_fixed c /\ 1 <= n0
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n p. &1) (&0)
                   (\n p:real^(3,2)finite_sum. lift(K * fstcart p$1 rpow e))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_WB_OF_UNIFORM THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(SPECL [`e:real`; `K:real`; `min (&1) (ns69_Xa c / &2)`; `&8 * ns69_Xb c + &1`; `m:num`]
    NS_PF_RADIAL_RCOEFF_JETS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`J:real`; `0`] THEN
  REWRITE_TAC[NS_PF_RADIAL_DIM5; real_pow; RPOW_0; REAL_MUL_RID] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `n:num`; `p:real^(3,2)finite_sum`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_RADIAL_SHELL_R THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_PSI_WB = prove
 (`!(c:ns69ctx) n0.
     ns69_fixed c /\ 1 <= n0
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n p. &1) (&0) (\n. ns_pfrad_psi (ns69_h c))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_WB_LOCAL THEN
  EXISTS_TAC `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}` THEN
  EXISTS_TAC `\(n:num) (p:real^(3,2)finite_sum). lift(inv(ns_dr(ns69_h c)) * fstcart p$1 rpow (&1 - ns_dr(ns69_h c)))` THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_RCOEFF_WB] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN
  REWRITE_TAC[OPEN_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY; NS_PF_RADIAL_CSHELL_LDOM] THEN
  CONJ_TAC THENL [MATCH_MP_TAC NS_PF_RADIAL_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_RADIAL_PSI_RPOW THEN
  ASM_MESON_TAC[NS_PF_RADIAL_LDOM_QS]);;

let NS_PF_RADIAL_BILINEAR_SMUL = prove
 (`bilinear (\(a:real^1) (v:real^N). drop a % v)`,
  REWRITE_TAC[bilinear; linear; DROP_ADD; DROP_CMUL] THEN
  REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC);;

(* Multiplying a weighted family by an n-independent bounded coefficient.   *)
let NS_PF_RADIAL_WB_MULCOEF = prove
 (`!(c:ns69ctx) n0 alpha (m:real^(3,2)finite_sum->real^1) (g:num->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= n0 /\ smooth_map_on (ns_ldom (ns69_h c)) m /\
     (!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (g n)) /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n p. &1) (&0) (\n. m) /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n. ns_shellw c) alpha g
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) alpha (\n q. drop(m q) % g n q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_RADIAL_MDOM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`;
                 `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}`;
                 `ns_beps (ns69_h c)`; `ns_bS`; `\n:num. ns_shelld c`;
                 `\(n:num) (p:real^(3,2)finite_sum). &1`; `\n:num. ns_shellw c`;
                 `&0`; `alpha:real`; `\(a:real^1) (v:real^N). drop a % v`;
                 `\n:num. (m:real^(3,2)finite_sum->real^1)`;
                 `g:num->real^(3,2)finite_sum->real^N`] NS_PF_RADIAL_WB_BILINEAR) THEN
  REWRITE_TAC[NS_PF_RADIAL_BILINEAR_SMUL; REAL_ADD_LID; REAL_MUL_LID; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; EMPTY_SUBSET; NS_PF_RADIAL_SMOOTH_EMPTY; NS_PF_RADIAL_CSHELL_LDOM] THEN
    MATCH_MP_TAC NS_PF_RADIAL_OPEN_LDOM THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `x:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_K_WB = prove
 (`!(c:ns69ctx) n0 alpha (g:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\
     (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (g n)) /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n. ns_shellw c) alpha g
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) alpha (\n. ns_pfrad_K (ns69_h c) (g n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  REWRITE_TAC[ns_pfrad_K] THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`; `ns_beps (ns69_h c)`; `ns_bS`;
                 `\n:num. ns_shelld c`; `\n:num. ns_shellw c`; `alpha:real`;
                 `\n q. drop(ns_pfrad_psi (ns69_h c) q) % (g:num->real^(3,2)finite_sum->real^1) n q`;
                 `1`] NS_PF_RADIAL_WB_PARTIAL) THEN
  REWRITE_TAC[NS_PF_RADIAL_DIM5; ARITH] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_WB_MULCOEF THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_PSI_WB] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_pfrad_adm]) THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC NS_PF_RADIAL_PSI_SMOOTH THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_NORM_SMUL = prove
 (`!(a:real^1) (v:real^N). norm(drop a % v) <= &1 * norm a * norm v`,
  REWRITE_TAC[NORM_MUL; REAL_MUL_LID; NORM_1; REAL_LE_REFL]);;

let NS_PF_RADIAL_WB_ARITH = prove
 (`!x C C' e t w b b'.
     x <= C * e * t pow b * w /\ C <= C' /\ &0 <= C' /\ &0 <= e /\ &1 <= t /\ &0 <= w /\ b <= b'
     ==> x <= C' * e * t pow b' * w`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `C * e * t pow b * w` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&0 <= C` THENL
   [MATCH_MP_TAC NS_PF_RADIAL_WB_MONO_ARITH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&0` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `c * x <= &0 <=> &0 <= --c * x`] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_RADIAL_WB_ARITH2 = prove
 (`!C b x C' e t w b'.
     x <= C * e * t pow b * w /\ C <= C' /\ &0 <= C' /\ &0 <= e /\ &1 <= t /\ &0 <= w /\ b <= b'
     ==> x <= C' * e * t pow b' * w`,
  MESON_TAC[NS_PF_RADIAL_WB_ARITH]);;

let NS_PF_RADIAL_REG = prove
 (`!(c:ns69ctx) n0 (Sreg:num->real^(3,2)finite_sum->bool) n p.
     ns69_fixed c /\ 1 <= n0 /\ (!n. Sreg n SUBSET (if n0 <= n then ns_cshell c else {})) /\
     p IN Sreg n
     ==> n0 <= n /\ p IN ns_cshell c /\ p IN ns_ldom (ns69_h c) /\
         &1 <= ns_bS n * ns_shelld c p /\ &0 <= ns_shellw c p /\
         min (&1) (ns69_Xa c / &2) < fstcart p$1 /\ fstcart p$1 < &8 * ns69_Xb c + &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(n0:num) <= n /\ (p:real^(3,2)finite_sum) IN ns_cshell c` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_SHELL) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_SHELL_R) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_GROWTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_OP_WB = prove
 (`!(c:ns69ctx) n0 alpha (Sreg:num->real^(3,2)finite_sum->bool)
    (Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\
     (!n. Sreg n SUBSET (if n0 <= n then ns_cshell c else {})) /\
     (!g n. ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) g
            ==> smooth_map_on (ns_ldom (ns69_h c)) (Op g n)) /\
     (!g n p i. ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) g /\ p IN ns_ldom (ns69_h c) /\
                2 <= i /\ i <= 5
                ==> partial_derivative i (Op g n) p = Op (partial_derivative i g) n p) /\
     (!g n p. ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) g /\ p IN ns_ldom (ns69_h c)
              ==> partial_derivative 1 (Op g n) p =
                  (ns_dr (ns69_h c) * (fstcart p)$1 rpow (ns_dr (ns69_h c) - &1)) %
                  Op (ns_pfrad_K (ns69_h c) g) n p) /\
     (!g. (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (g n)) /\
          ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                    (\n. ns_shelld c) (\n. ns_shellw c) alpha g
          ==> ?C b. !n p. p IN Sreg n
                          ==> norm(Op (g n) n p) <=
                              C * ns_beps (ns69_h c) n rpow alpha * (ns_bS n * ns_shelld c p) pow b *
                              ns_shellw c p)
     ==> !g. (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (g n)) /\
             ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                       (\n. ns_shelld c) (\n. ns_shellw c) alpha g
             ==> ns_wbound Sreg (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n. ns_shellw c) alpha
                           (\n. Op (g n) n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (LABEL_TAC "sm") (CONJUNCTS_THEN2 (LABEL_TAC "pdi")
   (CONJUNCTS_THEN2 (LABEL_TAC "pd1") (LABEL_TAC "base"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_RADIAL_MDOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dom") (LABEL_TAC "eps")))) THEN
  SUBGOAL_THEN `!n (p:real^(3,2)finite_sum). p IN (Sreg:num->real^(3,2)finite_sum->bool) n
                      ==> n0 <= n /\ p IN ns_cshell c /\ p IN ns_ldom (ns69_h c) /\
                          &1 <= ns_bS n * ns_shelld c p /\ &0 <= ns_shellw c p /\
                          min (&1) (ns69_Xa c / &2) < fstcart p$1 /\
                          fstcart p$1 < &8 * ns69_Xb c + &1`
  (LABEL_TAC "reg") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_REG THEN
    EXISTS_TAC `Sreg:num->real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m (g:num->real^(3,2)finite_sum->real^1).
          (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (g n)) /\
          ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                    (\n. ns_shelld c) (\n. ns_shellw c) alpha g
          ==> ?C b. &0 <= C /\
                    !l n p. ALL (\i. 1 <= i /\ i <= 5) l /\ LENGTH l <= m /\
                            p IN (Sreg:num->real^(3,2)finite_sum->bool) n
                            ==> norm(iterated_partial l
                                  ((Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1)
                                   (g n) n) p) <=
                                C * ns_beps (ns69_h c) n rpow alpha *
                                (ns_bS n * ns_shelld c p) pow b * ns_shellw c p`
  ASSUME_TAC THENL
   [ALL_TAC;
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_WB_OF_UNIFORM THEN
    REWRITE_TAC[NS_PF_RADIAL_DIM5] THEN X_GEN_TAC `m:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `g:num->real^(3,2)finite_sum->real^1`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `g:num->real^(3,2)finite_sum->real^1` THEN STRIP_TAC THEN
    USE_THEN "base" (MP_TAC o SPEC `g:num->real^(3,2)finite_sum->real^1`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
    MAP_EVERY EXISTS_TAC [`max C (&0)`; `b:num`] THEN
    REWRITE_TAC[REAL_ARITH `&0 <= max C (&0)`; LE; LENGTH_EQ_NIL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[iterated_partial] THEN
    MATCH_MP_TAC NS_PF_RADIAL_WB_ARITH THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN
    USE_THEN "reg" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
    ASM_SIMP_TAC[LE_REFL; REAL_ARITH `C <= max C (&0) /\ &0 <= max C (&0)`] THEN
    USE_THEN "eps" (MP_TAC o SPEC `n:num`) THEN MESON_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "IH") THEN
  X_GEN_TAC `g:num->real^(3,2)finite_sum->real^1` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "adm") (LABEL_TAC "wbg")) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* the order-m bounds for g, its slow and torus partials, and K g *)
  USE_THEN "IH" (MP_TAC o SPEC `g:num->real^(3,2)finite_sum->real^1`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `b0:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!i. 2 <= i /\ i <= 5
        ==> ?C b. &0 <= C /\
                  !l n p. ALL (\i. 1 <= i /\ i <= 5) l /\ LENGTH l <= m /\
                          p IN (Sreg:num->real^(3,2)finite_sum->bool) n
                          ==> norm(iterated_partial l
                                ((Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1)
                                 (partial_derivative i ((g:num->real^(3,2)finite_sum->real^1) n)) n) p) <=
                              C * ns_beps (ns69_h c) n rpow alpha *
                              (ns_bS n * ns_shelld c p) pow b * ns_shellw c p`
  (LABEL_TAC "IHi") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "IH" (MP_TAC o SPEC `\n. partial_derivative i ((g:num->real^(3,2)finite_sum->real^1) n)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_ADM_PARTIAL THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`; `ns_beps (ns69_h c)`; `ns_bS`;
                     `\n:num. ns_shelld c`; `\n:num. ns_shellw c`; `alpha:real`;
                     `g:num->real^(3,2)finite_sum->real^1`; `i:num`] NS_PF_RADIAL_WB_PARTIAL) THEN
      ASM_REWRITE_TAC[NS_PF_RADIAL_DIM5] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "IH" (MP_TAC o SPEC `\n. ns_pfrad_K (ns69_h c) ((g:num->real^(3,2)finite_sum->real^1) n)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `(g:num->real^(3,2)finite_sum->real^1) n`]
        NS_PF_RADIAL_K_ADM) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_K_WB THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `CK:real` (X_CHOOSE_THEN `bK:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "IHi" (MP_TAC o SPEC `2`) THEN REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `b2:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "IHi" (MP_TAC o SPEC `3`) THEN REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` (X_CHOOSE_THEN `b3:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "IHi" (MP_TAC o SPEC `4`) THEN REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `C4:real` (X_CHOOSE_THEN `b4:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "IHi" (MP_TAC o SPEC `5`) THEN REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `C5:real` (X_CHOOSE_THEN `b5:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`ns_dr(ns69_h c) - &1`; `ns_dr(ns69_h c)`; `min (&1) (ns69_Xa c / &2)`;
                `&8 * ns69_Xb c + &1`; `m:num`] NS_PF_RADIAL_RCOEFF_JETS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`C0 + C2 + C3 + C4 + C5 + &2 pow m * &1 * J * CK`;
                        `(b0:num) + b2 + b3 + b4 + b5 + bK`] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  USE_THEN "reg" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) n rpow alpha` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN USE_THEN "eps" (MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 pow m * &1 * J * CK` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(l:num list) <= m` THENL
   [MATCH_MP_TAC (SPECL [`C0:real`; `b0:num`] NS_PF_RADIAL_WB_ARITH2) THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:num list` NS_JET_LIST_CASES_SNOC) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `l':num list` (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC))) THENL
   [UNDISCH_TAC `~(LENGTH([]:num list) <= m)` THEN REWRITE_TAC[LENGTH; LE_0]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH]) THEN
  SUBGOAL_THEN `ALL (\i. 1 <= i /\ i <= 5) l' /\ 1 <= i /\ i <= 5 /\ LENGTH(l':num list) = m`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC ORELSE ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_JET_ITERATED_PARTIAL_SNOC] THEN
  ASM_CASES_TAC `i = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `iterated_partial l' (partial_derivative 1
        ((Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1)
         ((g:num->real^(3,2)finite_sum->real^1) n) n)) p =
      iterated_partial l'
        (\q. drop(lift(ns_dr (ns69_h c) * fstcart q$1 rpow (ns_dr (ns69_h c) - &1))) %
             Op (ns_pfrad_K (ns69_h c) (g n)) n q) p`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN REPEAT STRIP_TAC THEN
      USE_THEN "pd1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "adm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:num`; `\(a:real^1) (v:real^1). drop a % v`; `&1`; `ns_ldom (ns69_h c)`;
                   `p:real^(3,2)finite_sum`] NS_PF_RADIAL_LEIBNIZ_AT) THEN
    ASM_REWRITE_TAC[NS_PF_RADIAL_BILINEAR_SMUL; NS_PF_RADIAL_NORM_SMUL; REAL_POS] THEN
    DISCH_THEN(MP_TAC o ISPECL
     [`\q:real^(3,2)finite_sum. lift(ns_dr (ns69_h c) * fstcart q$1 rpow (ns_dr (ns69_h c) - &1))`;
      `(Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1)
       (ns_pfrad_K (ns69_h c) ((g:num->real^(3,2)finite_sum->real^1) n)) n`;
      `J:real`;
      `CK * ns_beps (ns69_h c) n rpow alpha * (ns_bS n * ns_shelld c p) pow bK * ns_shellw c p`]) THEN
    REWRITE_TAC[NS_PF_RADIAL_DIM5] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_SMOOTH_RPOW_R THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[NS_PF_RADIAL_LDOM_QS];
        USE_THEN "sm" MATCH_MP_TAC THEN
        MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `(g:num->real^(3,2)finite_sum->real^1) n`]
          NS_PF_RADIAL_K_ADM) THEN ASM_SIMP_TAC[] THEN
        DISCH_THEN MATCH_MP_TAC THEN USE_THEN "adm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `l':num list`) THEN ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    MATCH_MP_TAC (SPECL [`&2 pow m * &1 * J * CK`; `bK:num`] NS_PF_RADIAL_WB_ARITH2) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH `x <= y ==> y = z ==> x <= z`)) THEN
      REWRITE_TAC[REAL_MUL_AC];
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial l' (partial_derivative i
        ((Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1)
         ((g:num->real^(3,2)finite_sum->real^1) n) n)) p =
    iterated_partial l' (Op (partial_derivative i (g n)) n) p`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "pdi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "adm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Ci bi. Ci <= C0 + C2 + C3 + C4 + C5 + &2 pow m * &1 * J * CK /\
            bi <= b0 + b2 + b3 + b4 + b5 + bK /\
            !l n p. ALL (\i. 1 <= i /\ i <= 5) l /\ LENGTH l <= m /\
                    p IN (Sreg:num->real^(3,2)finite_sum->bool) n
                    ==> norm(iterated_partial l
                          ((Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1)
                           (partial_derivative i ((g:num->real^(3,2)finite_sum->real^1) n)) n) p) <=
                        Ci * ns_beps (ns69_h c) n rpow alpha *
                        (ns_bS n * ns_shelld c p) pow bi * ns_shellw c p`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `i = 2 \/ i = 3 \/ i = 4 \/ i = 5` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
     [MAP_EVERY EXISTS_TAC [`C2:real`; `b2:num`];
      MAP_EVERY EXISTS_TAC [`C3:real`; `b3:num`];
      MAP_EVERY EXISTS_TAC [`C4:real`; `b4:num`];
      MAP_EVERY EXISTS_TAC [`C5:real`; `b5:num`]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC (SPECL [`Ci:real`; `bi:num`] NS_PF_RADIAL_WB_ARITH2) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL];
    ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

print_string "NS_PF_RADIAL_F11C_LOADED\n";;

print_string "NS_PF_RADIAL_F11B_LOADED\n";;

print_string "NS_PF_RADIAL_F11A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f12: weighted bounds of every order for the radial primitives:   *)
(* I g on the part X <= Xr of the shell and A_+ g = J g - I g on the part    *)
(* X >= Xl (Step 1 of the paper's proof of Lemma 8.2: near each edge only    *)
(* the integral towards that edge occurs; the input weight is bounded by     *)
(* the weight at the end point).                                             *)
(* ========================================================================= *)

let NS_PF_RADIAL_XC_RSHIFT = prove
 (`!h n (p:real^(3,2)finite_sum) s.
     ns_Xc h (fstcart(ns_rshift h n p s)) = s pow 2 / (&2 * ns_qs h (fstcart p))`,
  REWRITE_TAC[ns_Xc; ns_qs; NS_PF_RADIAL_RSHIFT_FST]);;

let NS_PF_RADIAL_LINE_BOUND = prove
 (`!(f:real->real) a b B. a <= b /\ &0 <= B /\ f real_continuous_on real_interval[a,b] /\
                         (!s. a <= s /\ s <= b ==> abs(f s) <= B)
                         ==> abs(real_integral (real_interval[a,b]) f) <= B * (b - a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN
  EXISTS_TAC `f:real->real` THEN ASM_SIMP_TAC[GSYM IN_REAL_INTERVAL] THEN
  REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_W_ARITH = prove
 (`!x C0 E S L1 W1 Cw L2 W2 b.
     x <= C0 * E * (S * L1) pow b * W1 /\ &0 <= E /\ &0 <= S /\ &0 <= L1 /\ &0 <= W1 /\
     L1 pow b * W1 <= Cw * L2 pow b * W2
     ==> x <= max C0 (&0) * E * S pow b * (Cw * L2 pow b * W2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= L1 pow b * W1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= E * S pow b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `C0 * (E * S pow b) * (L1 pow b * W1)` THEN CONJ_TAC THENL
   [UNDISCH_TAC `x <= C0 * E * (S * L1) pow b * W1` THEN
    MATCH_MP_TAC(REAL_ARITH `y = z ==> x <= y ==> x <= z`) THEN
    REWRITE_TAC[REAL_POW_MUL; REAL_MUL_AC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `max C0 (&0) * (E * S pow b) * (L1 pow b * W1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `max C0 (&0) * (E * S pow b) * (Cw * L2 pow b * W2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[REAL_MUL_AC]]);;

let NS_PF_RADIAL_I_BASE_ARITH = prove
 (`!C0 E S L W Cw R M b.
     &0 <= E /\ &0 <= S /\ &0 <= L /\ &0 <= W /\ &0 <= Cw /\ &0 <= R /\ R <= M
     ==> (max C0 (&0) * E * S pow b * Cw * L pow b * W) * (R - &0) <=
         (M * max C0 (&0) * Cw) * E * (S * L) pow b * W`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_SUB_RZERO; REAL_POW_MUL] THEN
  SUBGOAL_THEN `&0 <= max C0 (&0) * Cw * E * S pow b * L pow b * W` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(max C0 (&0) * Cw * E * S pow b * L pow b * W) * M` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(max C0 (&0) * Cw * E * S pow b * L pow b * W) * R` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[REAL_MUL_AC];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[REAL_MUL_AC]]);;

(* The order-zero estimate for I g near the inner edge.                     *)
let NS_PF_RADIAL_I_BASE = prove
 (`!(c:ns69ctx) n0 alpha Xr (g:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns69_Xa c < Xr /\ Xr < ns69_Xb c /\
     (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (g n)) /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n. ns_shellw c) alpha g
     ==> ?C b. !n p. p IN (if n0 <= n
                           then {p | p IN ns_cshell c /\ ns_Xc (ns69_h c) (fstcart p) <= Xr}
                           else {})
                     ==> norm(lift(ns_rI (ns69_h c) n (g n) p)) <=
                         C * ns_beps (ns69_h c) n rpow alpha *
                         (ns_bS n * ns_shelld c p) pow b * ns_shellw c p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[ns_wbound]) THEN
  REWRITE_TAC[ALL; iterated_partial] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_TAC `b0:num`)) THEN
  MP_TAC(SPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`; `Xr:real`; `b0:num`]
    NS_PF_RADIAL_WEIGHT_INNER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cw:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`(&8 * ns69_Xb c + &1) * max C0 (&0) * Cw`; `b0:num`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_RADIAL_CSHELL_LDOM; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_LDOM_QS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_SHELL_R) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_SHELL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) n rpow alpha` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN
    MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_RADIAL_BEPS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `B = max C0 (&0) * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b0 *
                  (Cw * ns_shelld c p pow b0 * ns_shellw c p)` THEN
  SUBGOAL_THEN `&0 <= ns_shelld c p /\ &0 <= ns_bS n` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[ns_bS] THEN SIMP_TAC[REAL_POW_LE; REAL_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= max C (&0)`; REAL_LT_IMP_LE; REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) ((g:num->real^(3,2)finite_sum->real^1) n)`
    MP_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC] THEN
  REWRITE_TAC[NORM_LIFT; NS_PF_RADIAL_RI_ZE] THEN
  TRANS_TAC REAL_LE_TRANS `B * ((fstcart(p:real^(3,2)finite_sum))$1 - &0)` THEN CONJ_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "B" THEN MATCH_MP_TAC NS_PF_RADIAL_I_BASE_ARITH THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE]] THEN
  MATCH_MP_TAC NS_PF_RADIAL_LINE_BOUND THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_ZE_LINE_CONT THEN
    MAP_EVERY EXISTS_TAC [`ns69_Xa c`; `ns69_Xb c`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[DROP_VEC; REAL_ABS_0] THEN
  ABBREV_TAC `q = ns_rshift (ns69_h c) n p s` THEN
  SUBGOAL_THEN `q IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC NS_PF_RADIAL_RSHIFT_LDOM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(q:real^(3,2)finite_sum) IN ns_cshell c` THENL
   [ALL_TAC;
    SUBGOAL_THEN `(g:num->real^(3,2)finite_sum->real^1) n q = vec 0`
      (fun th -> REWRITE_TAC[th; DROP_VEC; REAL_ABS_0] THEN ASM_REWRITE_TAC[]) THEN
    UNDISCH_TAC `~((q:real^(3,2)finite_sum) IN ns_cshell c)` THEN
    REWRITE_TAC[ns_cshell] THEN DISCH_TAC THEN ASM_SIMP_TAC[]] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `q:real^(3,2)finite_sum`] NS_PF_RADIAL_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_Xc (ns69_h c) (fstcart(q:real^(3,2)finite_sum)) <= ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))`
    ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[NS_PF_RADIAL_XC_RSHIFT] THEN REWRITE_TAC[ns_Xc] THEN
    SUBGOAL_THEN `&0 < &2 * ns_qs (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_DIV2_EQ]] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM NORM_1] THEN EXPAND_TAC "B" THEN
  MATCH_MP_TAC NS_PF_RADIAL_W_ARITH THEN
  EXISTS_TAC `ns_shelld c q` THEN EXISTS_TAC `ns_shellw c q` THEN
  SUBGOAL_THEN `norm((g:num->real^(3,2)finite_sum->real^1) n q) <=
                C0 * ns_beps (ns69_h c) n rpow alpha * (ns_bS n * ns_shelld c q) pow b0 *
                ns_shellw c q` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `q:real^(3,2)finite_sum`] o
      check (fun th -> is_forall(concl th) && free_in `C0:real` (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
  REWRITE_TAC[ns_shelld; ns_shellw] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> free_in `Cw:real` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* A_+ g = J g - I g is the integral of g along the radial line beyond R.  *)
let NS_PF_RADIAL_RJ_SUB_RI = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1) p.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ smooth_map_on (ns_ldom h) g /\
     (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> g q = vec 0) /\
     p IN ns_ldom h /\ min (&1) (Xa / &2) <= (fstcart p)$1 /\ (fstcart p)$1 <= &8 * Xb + &1
     ==> ns_rJ h n g p - ns_rI h n g p =
         real_integral (real_interval[(fstcart p)$1,&8 * Xb + &1])
           (\s. drop(ns_pfrad_ze g (ns_rshift h n p s)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `F0 = \s. drop(ns_pfrad_ze (g:real^(3,2)finite_sum->real^1) (ns_rshift h n p s))` THEN
  SUBGOAL_THEN `!a b. F0 real_integrable_on real_interval[a,b]` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN EXPAND_TAC "F0" THEN
    MATCH_MP_TAC NS_PF_RADIAL_ZE_LINE_CONT THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_rJ h n g p = real_integral (real_interval[min (&1) (Xa / &2),&8 * Xb + &1]) F0`
    SUBST1_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`;
                   `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RJ_AB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN EXPAND_TAC "F0" THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST] THEN
    SUBGOAL_THEN `&0 < s` (fun th -> REWRITE_TAC[th]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_rI h n g p = real_integral (real_interval[min (&1) (Xa / &2),(fstcart p)$1]) F0`
    SUBST1_TAC THENL
   [REWRITE_TAC[NS_PF_RADIAL_RI_ZE] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`F0:real->real`; `&0`; `(fstcart(p:real^(3,2)finite_sum))$1`;
                   `min (&1) (Xa / &2)`] REAL_INTEGRAL_COMBINE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(REAL_ARITH `x = &0 ==> x + y = y`) THEN
    TRANS_TAC EQ_TRANS `real_integral (real_interval[&0,min (&1) (Xa / &2)]) (\s. &0)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN EXPAND_TAC "F0" THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST] THEN COND_CASES_TAC THEN
    REWRITE_TAC[DROP_VEC] THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`;
                   `p:real^(3,2)finite_sum`; `s:real`] NS_PF_RADIAL_LINE_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[DROP_VEC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`F0:real->real`; `min (&1) (Xa / &2)`; `&8 * Xb + &1`;
                 `(fstcart(p:real^(3,2)finite_sum))$1`] REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_PF_RADIAL_SEG_ARITH = prove
 (`!C0 E S L W Cw R1 R2 M b.
     &0 <= E /\ &0 <= S /\ &0 <= L /\ &0 <= W /\ &0 <= Cw /\ R1 <= R2 /\ R2 - R1 <= M
     ==> (max C0 (&0) * E * S pow b * Cw * L pow b * W) * (R2 - R1) <=
         (M * max C0 (&0) * Cw) * E * (S * L) pow b * W`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POW_MUL] THEN
  SUBGOAL_THEN `&0 <= max C0 (&0) * Cw * E * S pow b * L pow b * W` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(max C0 (&0) * Cw * E * S pow b * L pow b * W) * M` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(max C0 (&0) * Cw * E * S pow b * L pow b * W) * (R2 - R1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[REAL_MUL_AC];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[REAL_MUL_AC]]);;

(* The order-zero estimate for A_+ g = J g - I g near the outer edge.       *)
let NS_PF_RADIAL_A_BASE = prove
 (`!(c:ns69ctx) n0 alpha Xl (g:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns69_Xa c < Xl /\ Xl < ns69_Xb c /\
     (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (g n)) /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n. ns_shellw c) alpha g
     ==> ?C b. !n p. p IN (if n0 <= n
                           then {p | p IN ns_cshell c /\ Xl <= ns_Xc (ns69_h c) (fstcart p)}
                           else {})
                     ==> norm(lift(ns_rJ (ns69_h c) n (g n) p - ns_rI (ns69_h c) n (g n) p)) <=
                         C * ns_beps (ns69_h c) n rpow alpha *
                         (ns_bS n * ns_shelld c p) pow b * ns_shellw c p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[ns_wbound]) THEN
  REWRITE_TAC[ALL; iterated_partial] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_TAC `b0:num`)) THEN
  MP_TAC(SPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`; `Xl:real`; `b0:num`]
    NS_PF_RADIAL_WEIGHT_OUTER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cw:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`(&8 * ns69_Xb c + &1) * max C0 (&0) * Cw`; `b0:num`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_RADIAL_CSHELL_LDOM; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_LDOM_QS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_SHELL_R) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_SHELL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) n rpow alpha` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN
    MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_RADIAL_BEPS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `B = max C0 (&0) * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b0 *
                  (Cw * ns_shelld c p pow b0 * ns_shellw c p)` THEN
  SUBGOAL_THEN `&0 <= ns_shelld c p /\ &0 <= ns_bS n` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[ns_bS] THEN SIMP_TAC[REAL_POW_LE; REAL_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= max C (&0)`; REAL_LT_IMP_LE; REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) ((g:num->real^(3,2)finite_sum->real^1) n)`
    MP_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                 `(g:num->real^(3,2)finite_sum->real^1) n`; `p:real^(3,2)finite_sum`]
         NS_PF_RADIAL_RJ_SUB_RI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NORM_LIFT] THEN
  TRANS_TAC REAL_LE_TRANS `B * ((&8 * ns69_Xb c + &1) - (fstcart(p:real^(3,2)finite_sum))$1)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "B" THEN MATCH_MP_TAC NS_PF_RADIAL_SEG_ARITH THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_LINE_BOUND THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_ZE_LINE_CONT THEN
    MAP_EVERY EXISTS_TAC [`ns69_Xa c`; `ns69_Xb c`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST] THEN
  ABBREV_TAC `q = ns_rshift (ns69_h c) n p s` THEN
  SUBGOAL_THEN `q IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC NS_PF_RADIAL_RSHIFT_LDOM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(q:real^(3,2)finite_sum) IN ns_cshell c` THENL
   [ALL_TAC;
    SUBGOAL_THEN `(g:num->real^(3,2)finite_sum->real^1) n q = vec 0`
      (fun th -> REWRITE_TAC[th; DROP_VEC; REAL_ABS_0] THEN ASM_REWRITE_TAC[]) THEN
    UNDISCH_TAC `~((q:real^(3,2)finite_sum) IN ns_cshell c)` THEN
    REWRITE_TAC[ns_cshell] THEN DISCH_TAC THEN ASM_SIMP_TAC[]] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `q:real^(3,2)finite_sum`] NS_PF_RADIAL_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum)) <= ns_Xc (ns69_h c) (fstcart(q:real^(3,2)finite_sum))`
    ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[NS_PF_RADIAL_XC_RSHIFT] THEN REWRITE_TAC[ns_Xc] THEN
    SUBGOAL_THEN `&0 < &2 * ns_qs (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_DIV2_EQ]] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM NORM_1] THEN EXPAND_TAC "B" THEN
  MATCH_MP_TAC NS_PF_RADIAL_W_ARITH THEN
  EXISTS_TAC `ns_shelld c q` THEN EXISTS_TAC `ns_shellw c q` THEN
  SUBGOAL_THEN `norm((g:num->real^(3,2)finite_sum->real^1) n q) <=
                C0 * ns_beps (ns69_h c) n rpow alpha * (ns_bS n * ns_shelld c q) pow b0 *
                ns_shellw c q` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `q:real^(3,2)finite_sum`] o
      check (fun th -> is_forall(concl th) && free_in `C0:real` (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
  REWRITE_TAC[ns_shelld; ns_shellw] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> free_in `Cw:real` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* Weighted bounds of every order for I g on X <= Xr.                       *)
let NS_PF_RADIAL_I_WB = prove
 (`!(c:ns69ctx) n0 alpha Xr (g:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns69_Xa c < Xr /\ Xr < ns69_Xb c /\
     (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (g n)) /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n. ns_shellw c) alpha g
     ==> ns_wbound (\n. if n0 <= n
                        then {p | p IN ns_cshell c /\ ns_Xc (ns69_h c) (fstcart p) <= Xr}
                        else {})
                   (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n. ns_shellw c) alpha
                   (\n p. lift(ns_rI (ns69_h c) n (g n) p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`;
                 `\n:num. if n0 <= n
                      then {p | p IN ns_cshell c /\ ns_Xc (ns69_h c) (fstcart p) <= Xr}
                      else {}`;
                 `\(g:real^(3,2)finite_sum->real^1) (n:num) (p:real^(3,2)finite_sum).
                     lift(ns_rI (ns69_h c) n g p)`] NS_PF_RADIAL_OP_WB) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[SUBSET_REFL] THEN
      SIMP_TAC[SUBSET; IN_ELIM_THM];
      REWRITE_TAC[ns_pfrad_adm] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                     `g':real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_RI_SMOOTH) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      REWRITE_TAC[ns_pfrad_adm] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                     `g':real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_RI_SMOOTH) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_RI_PD1 THEN
      MAP_EVERY EXISTS_TAC [`ns69_Xa c`; `ns69_Xb c`] THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_I_BASE THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `g:num->real^(3,2)finite_sum->real^1`) THEN ASM_REWRITE_TAC[]]);;

(* Weighted bounds of every order for A_+ g = J g - I g on X >= Xl.        *)
let NS_PF_RADIAL_A_WB = prove
 (`!(c:ns69ctx) n0 alpha Xl (g:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns69_Xa c < Xl /\ Xl < ns69_Xb c /\
     (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (g n)) /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n. ns_shellw c) alpha g
     ==> ns_wbound (\n. if n0 <= n
                        then {p | p IN ns_cshell c /\ Xl <= ns_Xc (ns69_h c) (fstcart p)}
                        else {})
                   (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n. ns_shellw c) alpha
                   (\n p. lift(ns_rJ (ns69_h c) n (g n) p - ns_rI (ns69_h c) n (g n) p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom(ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:real^(3,2)finite_sum->real^1) n.
      ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) g
      ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(ns_rI (ns69_h c) n g p)) /\
          smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(ns_rJ (ns69_h c) n g p)) /\
          (!p i. p IN ns_ldom (ns69_h c) /\ 2 <= i /\ i <= 5
                 ==> partial_derivative i (\p. lift(ns_rI (ns69_h c) n g p)) p =
                     lift(ns_rI (ns69_h c) n (partial_derivative i g) p) /\
                     partial_derivative i (\p. lift(ns_rJ (ns69_h c) n g p)) p =
                     lift(ns_rJ (ns69_h c) n (partial_derivative i g) p))`
  (LABEL_TAC "ij") THENL
   [REWRITE_TAC[ns_pfrad_adm] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                   `g':real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_RI_SMOOTH) THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                   `g':real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_RJ_SMOOTH) THEN
    SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`;
                 `\n:num. if n0 <= n
                      then {p | p IN ns_cshell c /\ Xl <= ns_Xc (ns69_h c) (fstcart p)}
                      else {}`;
                 `\(g:real^(3,2)finite_sum->real^1) (n:num) (p:real^(3,2)finite_sum).
                     lift(ns_rJ (ns69_h c) n g p - ns_rI (ns69_h c) n g p)`] NS_PF_RADIAL_OP_WB) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[SUBSET_REFL] THEN
      SIMP_TAC[SUBSET; IN_ELIM_THM];
      REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
      USE_THEN "ij" (MP_TAC o SPECL [`g':real^(3,2)finite_sum->real^1`; `n:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_SUB o lhand o snd) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
        EXISTS_TAC `ns_ldom(ns69_h c)` THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
      REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
      USE_THEN "ij" (MP_TAC o SPECL [`g':real^(3,2)finite_sum->real^1`; `n:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_SUB o lhand o snd) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
        EXISTS_TAC `ns_ldom(ns69_h c)` THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                     `g':real^(3,2)finite_sum->real^1`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RI_PD1) THEN
      MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                     `g':real^(3,2)finite_sum->real^1`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RJ_PD1) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      REWRITE_TAC[VECTOR_SUB_LDISTRIB];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_A_BASE THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `g:num->real^(3,2)finite_sum->real^1`) THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_RADIAL_F12A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f13: clause 1 of Lemma 8.2 (T_e preserves the class M_alpha):    *)
(* torus periodicity of T_e f and A_e f, vanishing of T_e f off the shell,   *)
(* cutoff coefficients, and the weighted bounds of T_e f, assembled from the *)
(* decomposition T_e f = R^(-e) ((1 - chi) I(R^e f) - chi A_+(R^e f)).       *)
(* ========================================================================= *)

let NS_PF_RADIAL_FST_TSHIFT = prove
 (`!a (p:real^(3,2)finite_sum). fstcart(ns_tshift a p) = fstcart p`,
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART]);;

let NS_PF_RADIAL_TE_ZPER = prove
 (`!(c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1).
     ns_zper f ==> ns_zper (ns_Te c g n e f) /\ ns_zper (ns_Ae c g n e f)`,
  REWRITE_TAC[ns_zper] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_Te; ns_Ae; ns_rIc; ns_rI; ns_rJ; NS_PF_RADIAL_RSHIFT_TSHIFT;
              NS_PF_RADIAL_FST_TSHIFT] THEN
  ASM_SIMP_TAC[]);;

(* Periodicity on the lifted domain (the form of the class).                 *)
let NS_PF_RADIAL_TE_LZPER = prove
 (`!(c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1).
     (!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a ==> f(ns_tshift a p) = f p)
     ==> !p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a
               ==> ns_Te c g n e f (ns_tshift a p) = ns_Te c g n e f p /\
                   ns_Ae c g n e f (ns_tshift a p) = ns_Ae c g n e f p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s. ~(s = &0) /\ &0 <= s
                    ==> (f:real^(3,2)finite_sum->real^1)(ns_tshift a (ns_rshift (ns69_h c) n p s)) =
                        f(ns_rshift (ns69_h c) n p s)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_RADIAL_RSHIFT_LDOM THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_Te; ns_Ae; ns_rIc; ns_rI; ns_rJ; NS_PF_RADIAL_RSHIFT_TSHIFT; NS_PF_RADIAL_FST_TSHIFT] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,(fstcart(p:real^(3,2)finite_sum))$1])
      (\s. drop(((fstcart(ns_rshift (ns69_h c) n p s))$1 pow e) %
                (f:real^(3,2)finite_sum->real^1)(ns_tshift a (ns_rshift (ns69_h c) n p s)))) =
    real_integral (real_interval[&0,(fstcart p)$1])
      (\s. drop(((fstcart(ns_rshift (ns69_h c) n p s))$1 pow e) % f(ns_rshift (ns69_h c) n p s))) /\
    real_integral {s | &0 <= s}
      (\s. drop(((fstcart(ns_rshift (ns69_h c) n p s))$1 pow e) %
                f(ns_tshift a (ns_rshift (ns69_h c) n p s)))) =
    real_integral {s | &0 <= s}
      (\s. drop(((fstcart(ns_rshift (ns69_h c) n p s))$1 pow e) % f(ns_rshift (ns69_h c) n p s)))`
    (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* Vanishing of the radial primitives when the integrand vanishes.          *)
let NS_PF_RADIAL_RI_ZERO_LINE = prove
 (`!h n (g:real^(3,2)finite_sum->real^1) p.
     (!s. &0 < s /\ s <= (fstcart p)$1 ==> g(ns_rshift h n p s) = vec 0)
     ==> ns_rI h n g p = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_RADIAL_RI_ZE] THEN
  TRANS_TAC EQ_TRANS `real_integral (real_interval[&0,(fstcart(p:real^(3,2)finite_sum))$1]) (\s. &0)` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[ns_pfrad_ze; NS_PF_RADIAL_RSHIFT_FST] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[DROP_VEC]);;

let NS_PF_RADIAL_RJ_EQ_RI = prove
 (`!h n (g:real^(3,2)finite_sum->real^1) p.
     &0 <= (fstcart p)$1 /\
     (!s. (fstcart p)$1 < s ==> g(ns_rshift h n p s) = vec 0)
     ==> ns_rJ h n g p = ns_rI h n g p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rJ; ns_rI] THEN
  TRANS_TAC EQ_TRANS
   `real_integral {s | &0 <= s}
      (\s. if s IN real_interval[&0,(fstcart(p:real^(3,2)finite_sum))$1]
           then drop((g:real^(3,2)finite_sum->real^1)(ns_rshift h n p s)) else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(fstcart(p:real^(3,2)finite_sum))$1 < s` (fun th -> ASM_SIMP_TAC[th; DROP_VEC]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_INTEGRAL_RESTRICT_INTER] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC);;

(* The cutoff chi of a mean geometry.                                       *)
let NS_PF_RADIAL_GEO_CHIM = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns_geo_mean c g
     ==> smooth_map_on (:real^1) (lift o ns69g_chim g o drop) /\
         ?Xl Xr. ns69_Xa c < Xl /\ Xl < Xr /\ Xr < ns69_Xb c /\
                 (!X. X <= Xl ==> ns69g_chim g X = &0) /\ (!X. Xr <= X ==> ns69g_chim g X = &1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_geo_mean] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`Xl:real`; `Xr:real`] THEN ASM_REWRITE_TAC[]);;

(* Off the shell, T_e f vanishes.                                           *)
let NS_PF_RADIAL_TE_VANISH = prove
 (`!(c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1) p.
     ns69_fixed c /\ ns_geo_mean c g /\
     (!q. q IN ns_ldom (ns69_h c) /\ ~(q IN ns_cshell c) ==> f q = vec 0) /\
     p IN ns_ldom (ns69_h c) /\ ~(p IN ns_cshell c)
     ==> ns_Te c g n e f p = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_CHIM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `Xl:real` (X_CHOOSE_THEN `Xr:real` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_LDOM_QS) THEN
  SUBGOAL_THEN `&0 < &2 * ns_qs (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. &0 < s
        ==> ns_rshift (ns69_h c) n p s IN ns_ldom (ns69_h c) /\
            ns_Xc (ns69_h c) (fstcart(ns_rshift (ns69_h c) n p s)) =
            s pow 2 / (&2 * ns_qs (ns69_h c) (fstcart(p:real^(3,2)finite_sum)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_RADIAL_RSHIFT_LDOM; NS_PF_RADIAL_XC_RSHIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN ns_ldom (ns69_h c) /\
        (ns_Xc (ns69_h c) (fstcart q) <= ns69_Xa c \/ ns69_Xb c <= ns_Xc (ns69_h c) (fstcart q))
        ==> ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q = vec 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(f:real^(3,2)finite_sum->real^1) q = vec 0` (fun th -> REWRITE_TAC[th; VECTOR_MUL_RZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum)) <= ns69_Xa c \/
                ns69_Xb c <= ns_Xc (ns69_h c) (fstcart p)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~((p:real^(3,2)finite_sum) IN ns_cshell c)` THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    (* inner side: I vanishes and chi = 0 *)
    SUBGOAL_THEN `ns69g_chim g (ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))) = &0` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_rI (ns69_h c) n (\q:real^(3,2)finite_sum. ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q) p = &0` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_RI_ZERO_LINE THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
      BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN DISJ1_TAC THEN
      TRANS_TAC REAL_LE_TRANS `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_Xc] THEN ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ns_Te; ns_rIc; REAL_MUL_LZERO; REAL_SUB_REFL; LIFT_NUM; VECTOR_MUL_RZERO];
    (* outer side: I = J and chi = 1 *)
    SUBGOAL_THEN `ns69g_chim g (ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))) = &1` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_rJ (ns69_h c) n (\q:real^(3,2)finite_sum. ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q) p =
                  ns_rI (ns69_h c) n (\q:real^(3,2)finite_sum. ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q) p`
      ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_RJ_EQ_RI THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      X_GEN_TAC `s:real` THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN DISJ2_TAC THEN
      TRANS_TAC REAL_LE_TRANS `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_Xc] THEN ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ns_Te; ns_rIc; REAL_MUL_LID; REAL_SUB_REFL; LIFT_NUM; VECTOR_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Region calculus for weighted bounds: monotonicity, zero, union.          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_WB_SUBSET = prove
 (`!(s:A->real^M->bool) s' E S lg w alpha (f:A->real^M->real^N).
     (!j. s' j SUBSET s j) /\ ns_wbound s E S lg w alpha f
     ==> ns_wbound s' E S lg w alpha f`,
  REWRITE_TAC[ns_wbound; SUBSET] THEN MESON_TAC[]);;

let NS_PF_RADIAL_WB_ZERO = prove
 (`!(s:A->real^M->bool) E S lg w alpha.
     ns_wbound s E S lg w alpha (\j x. vec 0:real^N)`,
  REWRITE_TAC[ns_wbound; NS_PF_RADIAL_ITERATED_PARTIAL_CONST] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[NORM_0; REAL_MUL_LZERO; REAL_LE_REFL]);;

let NS_PF_RADIAL_WB_UNION_ARITH = prove
 (`!x C1 C' e t w b b'.
     x <= C1 * e * t pow b * w /\ &0 <= e /\ &1 <= t /\ &0 <= w /\ b <= b' /\
     C1 <= C' /\ &0 <= C'
     ==> x <= C' * e * t pow b' * w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= e * t pow b * w` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `max C1 (&0) * e * t pow b * w` THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `C1 * e * t pow b * w` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_RADIAL_WB_MONO_ARITH THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_RADIAL_WB_UNION = prove
 (`!(s1:A->real^M->bool) s2 E S lg w alpha (f:A->real^M->real^N).
     ns_wbound s1 E S lg w alpha f /\ ns_wbound s2 E S lg w alpha f /\
     (!j x. x IN s1 j \/ x IN s2 j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j)
     ==> ns_wbound (\j. s1 j UNION s2 j) E S lg w alpha f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN STRIP_TAC THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_TAC `b2:num`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_TAC `b1:num`)) THEN
  MAP_EVERY EXISTS_TAC [`max (max C1 C2) (&0)`; `b1 + b2:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN REWRITE_TAC[IN_UNION] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= (S:A->real) j * (lg:A->real^M->real) j (x:real^M) /\ &0 <= (w:A->real^M->real) j x`
    STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (E:A->real) j rpow alpha` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC) THENL
   [MATCH_MP_TAC NS_PF_RADIAL_WB_UNION_ARITH THEN
    MAP_EVERY EXISTS_TAC [`C1:real`; `b1:num`] THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [ARITH_TAC; REAL_ARITH_TAC];
    MATCH_MP_TAC NS_PF_RADIAL_WB_UNION_ARITH THEN
    MAP_EVERY EXISTS_TAC [`C2:real`; `b2:num`] THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [ARITH_TAC; REAL_ARITH_TAC]]);;

(* A coefficient times a field, on a subregion of the shell.                *)
let NS_PF_RADIAL_WB_MULCOEF_ON = prove
 (`!(c:ns69ctx) n0 alpha (S1:num->real^(3,2)finite_sum->bool)
    (m:real^(3,2)finite_sum->real^1) (g:num->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= n0 /\ (!n. S1 n SUBSET (if n0 <= n then ns_cshell c else {})) /\
     smooth_map_on (ns_ldom (ns69_h c)) m /\
     (!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (g n)) /\
     ns_wbound S1 (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n p. &1) (&0) (\n. m) /\
     ns_wbound S1 (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n. ns_shellw c) alpha g
     ==> ns_wbound S1 (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) alpha (\n q. drop(m q) % g n q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sub") STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_RADIAL_MDOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "dom") ASSUME_TAC))) THEN
  SUBGOAL_THEN `!n:num (p:real^(3,2)finite_sum).
                  p IN (S1:num->real^(3,2)finite_sum->bool) n ==> n0 <= n /\ p IN ns_cshell c`
    (LABEL_TAC "S1c") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "sub" (MP_TAC o SPEC `n:num`) THEN COND_CASES_TAC THEN
    REWRITE_TAC[SUBSET; NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S1:num->real^(3,2)finite_sum->bool`;
                 `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}`;
                 `ns_beps (ns69_h c)`; `ns_bS`; `\n:num. ns_shelld c`;
                 `\(n:num) (p:real^(3,2)finite_sum). &1`; `\n:num. ns_shellw c`;
                 `&0`; `alpha:real`; `\(a:real^1) (v:real^N). drop a % v`;
                 `\n:num. (m:real^(3,2)finite_sum->real^1)`;
                 `g:num->real^(3,2)finite_sum->real^N`] NS_PF_RADIAL_WB_BILINEAR) THEN
  REWRITE_TAC[NS_PF_RADIAL_BILINEAR_SMUL; REAL_ADD_LID; REAL_MUL_LID; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_RADIAL_SMOOTH_EMPTY; SUBSET; NOT_IN_EMPTY] THEN
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "S1c" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(p:real^(3,2)finite_sum) IN (S1:num->real^(3,2)finite_sum->bool) n`)) THENL
     [MP_TAC(SPEC `c:ns69ctx` NS_PF_RADIAL_CSHELL_LDOM) THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  USE_THEN "S1c" (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(x:real^(3,2)finite_sum) IN (S1:num->real^(3,2)finite_sum->bool) j`)) THEN
  USE_THEN "dom" (MP_TAC o SPECL [`j:num`; `x:real^(3,2)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Bands of the shell coordinate X, and coefficients that are functions of X. *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_OPEN_XBAND = prove
 (`!h a. &0 < h /\ h < &1 / &2
         ==> open {p:real^(3,2)finite_sum | p IN ns_ldom h /\ a < ns_Xc h (fstcart p)} /\
             open {p:real^(3,2)finite_sum | p IN ns_ldom h /\ ns_Xc h (fstcart p) < a}`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN
     `{p:real^(3,2)finite_sum | p IN ns_ldom h /\ a < ns_Xc h (fstcart p)} =
      {p | p IN ns_ldom h /\ (\p. lift(ns_Xc h (fstcart p))) p IN {y:real^1 | y$1 > a}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt]; ALL_TAC];
    SUBGOAL_THEN
     `{p:real^(3,2)finite_sum | p IN ns_ldom h /\ ns_Xc h (fstcart p) < a} =
      {p | p IN ns_ldom h /\ (\p. lift(ns_Xc h (fstcart p))) p IN {y:real^1 | y$1 < a}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM drop; LIFT_DROP]; ALL_TAC]] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT;
               NS_PF_RADIAL_XC_CONTINUOUS]);;

let NS_PF_RADIAL_SMOOTH1_SUB = prove
 (`!(P:real->real) a.
     smooth_map_on (:real^1) (lift o P o drop)
     ==> smooth_map_on (:real^1) (lift o (\x. a - P x) o drop)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lift o (\x. a - (P:real->real) x) o drop = (\y. lift a - (lift o P o drop) y)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_SUB]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST; ETA_AX]);;

(* Every function of X (smooth on the line) is a coefficient with bounded    *)
(* derivatives on the shell.                                                 *)
let NS_PF_RADIAL_XFUN_WB = prove
 (`!(c:ns69ctx) n0 (P:real->real).
     ns69_fixed c /\ 1 <= n0 /\ smooth_map_on (:real^1) (lift o P o drop)
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(P(ns_Xc (ns69_h c) (fstcart p)))) /\
         ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n p. &1) (&0)
                   (\n p:real^(3,2)finite_sum. lift(P(ns_Xc (ns69_h c) (fstcart p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2 /\ ns69_h c < &1 / &72` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ns69_h c`; `\x:real^3. lift((P:real->real)(ns_Xc (ns69_h c) x))`]
      NS_PF_RADIAL_FST_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC NS_PF_RADIAL_SL_COMP1 THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM; NS_PF_RADIAL_XC_SMOOTH];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wbound; NS_PF_RADIAL_DIM5] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`;
                 `\y:real^3. lift((P:real->real)(y$1 pow 2 / (&2 * y$3)))`; `l:num list`]
         NS_PF_RADIAL_COEFF_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `ns69_h c` NS_PF_RADIAL_OPEN_W) THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_RADIAL_SL_COMP1 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_RADIAL_SL_DIV THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_SL_POW THEN ASM_SIMP_TAC[NS_PF_RADIAL_SL_COORD];
      MATCH_MP_TAC NS_PF_RADIAL_SL_MUL THEN
      ASM_SIMP_TAC[NS_PF_RADIAL_SL_COORD; NS_PF_RADIAL_SL_CONST];
      REWRITE_TAC[ns_pfrad_W; IN_ELIM_THM] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `0`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; ns_cshell] THEN DISCH_TAC THEN
  REWRITE_TAC[RPOW_0; real_pow; REAL_MUL_RID] THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift((P:real->real)(ns_Xc (ns69_h c) (fstcart p)))) =
                (\y:real^3. lift(P(y$1 pow 2 / (&2 * y$3)))) o ns_pfrad_gam (ns69_h c)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pfrad_gam; VECTOR_3; ns_Xc]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* A coefficient that vanishes on an open set covering the shell outside S1. *)
let NS_PF_RADIAL_WB_CUTPROD = prove
 (`!(c:ns69ctx) n0 alpha (S1:num->real^(3,2)finite_sum->bool) (V:real^(3,2)finite_sum->bool)
    (m:real^(3,2)finite_sum->real^1) (Fm:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ open V /\
     (!n. S1 n SUBSET (if n0 <= n then ns_cshell c else {})) /\
     (!n p. n0 <= n /\ p IN ns_cshell c /\ ~(p IN S1 n) ==> p IN V) /\
     (!p. p IN V ==> m p = vec 0) /\
     smooth_map_on (ns_ldom (ns69_h c)) m /\
     (!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (Fm n)) /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n p. &1) (&0) (\n. m) /\
     ns_wbound S1 (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n. ns_shellw c) alpha Fm
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) alpha (\n p. drop(m p) % Fm n p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (LABEL_TAC "cov") (CONJUNCTS_THEN2 (LABEL_TAC "mV")
    STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_RADIAL_MDOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "dom") (LABEL_TAC "eps")))) THEN
  SUBGOAL_THEN `!n:num (p:real^(3,2)finite_sum).
                  p IN (S1:num->real^(3,2)finite_sum->bool) n ==> p IN (if n0 <= n then ns_cshell c else {})`
    (LABEL_TAC "S1c") THENL
   [REPEAT GEN_TAC THEN USE_THEN "sub" (MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(ACCEPT_TAC o SPEC `p:real^(3,2)finite_sum`);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound S1 (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n. ns_shellw c) alpha
      (\n p. drop((m:real^(3,2)finite_sum->real^1) p) % (Fm:num->real^(3,2)finite_sum->real^1) n p)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_WB_MULCOEF_ON THEN EXISTS_TAC `n0:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_RADIAL_WB_SUBSET THEN
    EXISTS_TAC `\n:num. if n0 <= n then ns_cshell c else {}` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (\n:num. (if n0 <= n then ns_cshell c else {}) DIFF (S1:num->real^(3,2)finite_sum->bool) n)
      (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n. ns_shellw c) alpha
      (\n p. drop((m:real^(3,2)finite_sum->real^1) p) % (Fm:num->real^(3,2)finite_sum->real^1) n p)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_WB_LOCAL THEN
    EXISTS_TAC `\n:num. (V:real^(3,2)finite_sum->bool)` THEN
    EXISTS_TAC `\(n:num) (p:real^(3,2)finite_sum). vec 0:real^1` THEN
    REWRITE_TAC[NS_PF_RADIAL_WB_ZERO] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_DIFF] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN
      COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN
      USE_THEN "cov" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "mV" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(p:real^(3,2)finite_sum) IN V`)]) THEN
      REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_WB_SUBSET THEN
  EXISTS_TAC `\n:num. (S1:num->real^(3,2)finite_sum->bool) n UNION
                      ((if n0 <= n then ns_cshell c else {}) DIFF S1 n)` THEN
  CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_WB_UNION THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `x:real^(3,2)finite_sum`] THEN REWRITE_TAC[IN_DIFF] THEN
  STRIP_TAC THENL
   [USE_THEN "dom" (MP_TAC o SPECL [`j:num`; `x:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL
     [USE_THEN "S1c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    USE_THEN "dom" (MP_TAC o SPECL [`j:num`; `x:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The weighted bounds of T_e f.                                             *)
(* ------------------------------------------------------------------------- *)

(* The weighted source R^e f is admissible and keeps the weighted bounds.    *)
let NS_PF_RADIAL_GE_WB = prove
 (`!(c:ns69ctx) n0 alpha e (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f
     ==> (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c)
                            (\q. ((fstcart q)$1 pow e) % f n q)) /\
         ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) alpha
                   (\n q. ((fstcart q)$1 pow e) % f n q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "reg") ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) ((f:num->real^(3,2)finite_sum->real^1) n)`
    ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "reg" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "reg" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    REWRITE_TAC[ns_cshell] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_pfrad_adm] THEN
    MATCH_MP_TAC NS_PF_RADIAL_GE_ADM THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\n q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q) =
                (\n q. drop((\p:real^(3,2)finite_sum. lift(&1 * (fstcart p)$1 rpow &e)) q) % f n q)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; REAL_MUL_LID; RPOW_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c))
                  (\p:real^(3,2)finite_sum. lift(&1 * (fstcart p)$1 rpow &e))` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC NS_PF_RADIAL_SMOOTH_RPOW_R THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN MESON_TAC[NS_PF_RADIAL_LDOM_QS];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_WB_MULCOEF THEN ASM_SIMP_TAC[NS_PF_RADIAL_RCOEFF_WB]);;

(* I_c = (1 - chi) I + (0 - chi) (J - I): weighted bounds of I_c g.          *)
let NS_PF_RADIAL_RIC_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) n0 alpha (G:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ ns_geo_mean c g /\ 1 <= n0 /\
     (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (G n)) /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n. ns_shellw c) alpha G
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) alpha (\n. ns_rIc c g n (G n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "adm") ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_CHIM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `Xl:real` (X_CHOOSE_THEN `Xr:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_RADIAL_MDOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "dom") (LABEL_TAC "eps")))) THEN
  SUBGOAL_THEN
   `!n. n0 <= n
        ==> smooth_map_on (ns_ldom (ns69_h c))
              (\p. lift(ns_rI (ns69_h c) n ((G:num->real^(3,2)finite_sum->real^1) n) p)) /\
            smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(ns_rJ (ns69_h c) n (G n) p))`
    (LABEL_TAC "smIJ") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "adm" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                   `(G:num->real^(3,2)finite_sum->real^1) n`] NS_PF_RADIAL_RI_SMOOTH) THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                   `(G:num->real^(3,2)finite_sum->real^1) n`] NS_PF_RADIAL_RJ_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `\x. &1 - ns69g_chim g x`] NS_PF_RADIAL_XFUN_WB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_SMOOTH1_SUB THEN ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `\x. &0 - ns69g_chim g x`] NS_PF_RADIAL_XFUN_WB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_SMOOTH1_SUB THEN ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[] THEN STRIP_TAC] THEN
  (* the term near the inner edge *)
  SUBGOAL_THEN
   `ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
      (\n. ns_shelld c) (\n. ns_shellw c) alpha
      (\n p. drop(lift(&1 - ns69g_chim g (ns_Xc (ns69_h c) (fstcart p)))) %
             lift(ns_rI (ns69_h c) n ((G:num->real^(3,2)finite_sum->real^1) n) p))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`;
      `\n:num. if n0 <= n then {p:real^(3,2)finite_sum | p IN ns_cshell c /\ ns_Xc (ns69_h c) (fstcart p) <= Xr}
                else {}`;
      `{p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ Xr < ns_Xc (ns69_h c) (fstcart p)}`;
      `\p:real^(3,2)finite_sum. lift(&1 - ns69g_chim g (ns_Xc (ns69_h c) (fstcart p)))`;
      `\n p. lift(ns_rI (ns69_h c) n ((G:num->real^(3,2)finite_sum->real^1) n) p)`]
      NS_PF_RADIAL_WB_CUTPROD) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_XBAND] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY];
      MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; REAL_NOT_LE] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `c:ns69ctx` NS_PF_RADIAL_CSHELL_LDOM) THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ns69g_chim g (ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))) = &1`
        (fun th -> REWRITE_TAC[th; REAL_SUB_REFL; LIFT_NUM]) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> free_in `Xr:real` (concl th) && is_forall (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_PF_RADIAL_I_WB THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the term near the outer edge *)
  SUBGOAL_THEN
   `ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
      (\n. ns_shelld c) (\n. ns_shellw c) alpha
      (\n p. drop(lift(&0 - ns69g_chim g (ns_Xc (ns69_h c) (fstcart p)))) %
             lift(ns_rJ (ns69_h c) n ((G:num->real^(3,2)finite_sum->real^1) n) p -
                  ns_rI (ns69_h c) n (G n) p))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`;
      `\n:num. if n0 <= n then {p:real^(3,2)finite_sum | p IN ns_cshell c /\ Xl <= ns_Xc (ns69_h c) (fstcart p)}
                else {}`;
      `{p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ ns_Xc (ns69_h c) (fstcart p) < Xl}`;
      `\p:real^(3,2)finite_sum. lift(&0 - ns69g_chim g (ns_Xc (ns69_h c) (fstcart p)))`;
      `\n p. lift(ns_rJ (ns69_h c) n ((G:num->real^(3,2)finite_sum->real^1) n) p -
                  ns_rI (ns69_h c) n (G n) p)`]
      NS_PF_RADIAL_WB_CUTPROD) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_XBAND] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY];
      MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; REAL_NOT_LE] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `c:ns69ctx` NS_PF_RADIAL_CSHELL_LDOM) THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ns69g_chim g (ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))) = &0`
        (fun th -> REWRITE_TAC[th; REAL_SUB_REFL; LIFT_NUM]) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> free_in `Xl:real` (concl th) && is_forall (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
      ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM];
      MATCH_MP_TAC NS_PF_RADIAL_A_WB THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the sum *)
  SUBGOAL_THEN
   `(\n. ns_rIc c g n ((G:num->real^(3,2)finite_sum->real^1) n)) =
    (\n p. (\n p. drop(lift(&1 - ns69g_chim g (ns_Xc (ns69_h c) (fstcart p)))) %
                  lift(ns_rI (ns69_h c) n (G n) p)) n p +
           (\n p. drop(lift(&0 - ns69g_chim g (ns_Xc (ns69_h c) (fstcart p)))) %
                  lift(ns_rJ (ns69_h c) n (G n) p - ns_rI (ns69_h c) n (G n) p)) n p)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_rIc; LIFT_DROP; GSYM LIFT_CMUL; GSYM LIFT_ADD] THEN
    REPEAT GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_WB_ADD THEN
  EXISTS_TAC `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_RADIAL_SMOOTH_EMPTY; EMPTY_SUBSET; NS_PF_RADIAL_CSHELL_LDOM;
                 NS_PF_RADIAL_OPEN_LDOM] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
    REWRITE_TAC[LIFT_SUB] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM];
    MAP_EVERY X_GEN_TAC [`j:num`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "dom" (MP_TAC o SPECL [`j:num`; `x:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]]);;

let NS_PF_RADIAL_TE_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) n0 alpha e (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ ns_geo_mean c g /\ 1 <= n0 /\ ns_mcls c n0 alpha f
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) alpha (\n. ns_Te c g n e (f n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `e:num`; `f:num->real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_GE_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gadm") ASSUME_TAC) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n0:num`; `alpha:real`;
                 `\n q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q`]
    NS_PF_RADIAL_RIC_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\n. ns_Te c g n e ((f:num->real^(3,2)finite_sum->real^1) n)) =
    (\n q. drop((\p:real^(3,2)finite_sum. lift(&1 * (fstcart p)$1 rpow (-- &e))) q) %
           (\n. ns_rIc c g n (\q. ((fstcart q)$1 pow e) % f n q)) n q)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_Te; LIFT_DROP; REAL_MUL_LID; RPOW_NEG; RPOW_POW]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_WB_MULCOEF THEN ASM_SIMP_TAC[NS_PF_RADIAL_RCOEFF_WB; ETA_AX] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC NS_PF_RADIAL_SMOOTH_RPOW_R THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN MESON_TAC[NS_PF_RADIAL_LDOM_QS];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "gadm" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                   `\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q`]
      NS_PF_RADIAL_RI_SMOOTH) THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                   `\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q`]
      NS_PF_RADIAL_RJ_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ns_rIc c g n (\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q) =
      (\p. lift(ns_rI (ns69_h c) n (\q. ((fstcart q)$1 pow e) % f n q) p) -
           drop(lift(ns69g_chim g (ns_Xc (ns69_h c) (fstcart p)))) %
           lift(ns_rJ (ns69_h c) n (\q. ((fstcart q)$1 pow e) % f n q) p))`
      SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_rIc; LIFT_SUB; LIFT_CMUL; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
    MP_TAC(ISPECL [`ns_ldom (ns69_h c)`;
                   `\p:real^(3,2)finite_sum. lift(ns69g_chim g (ns_Xc (ns69_h c) (fstcart p)))`;
                   `\p. lift(ns_rJ (ns69_h c) n
                          (\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q) p)`]
      SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `ns69g_chim g`] NS_PF_RADIAL_XFUN_WB) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_CHIM) THEN SIMP_TAC[] THEN
    DISCH_THEN(K ALL_TAC) THEN ASM_SIMP_TAC[]]);;

(* Clause 1 of Lemma 8.2: T_e preserves the class M_alpha.                   *)
let NS_PF_RADIAL_TE_MCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) n0 alpha e (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ ns_geo_mean c g /\ 1 <= n0 /\ ns_mcls c n0 alpha f
     ==> ns_mcls c n0 alpha (\n. ns_Te c g n e (f n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_mcls] THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC NS_PF_RADIAL_TE_WB THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_mcls c n0 alpha (f:num->real^(3,2)finite_sum->real^1)` THEN
  REWRITE_TAC[ns_mcls] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_CHIM) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `e:num`;
                  `(f:num->real^(3,2)finite_sum->real^1) n`] NS_PF_RADIAL_TE_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `e:num`;
                  `(f:num->real^(3,2)finite_sum->real^1) n`] NS_PF_RADIAL_TE_LZPER) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_TE_VANISH THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_RADIAL_F13B_LOADED\n";;

print_string "NS_PF_RADIAL_F13A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f14: the cutoff remainder A_e f = R^(-e) (d_R chi) J(R^e f) lies  *)
(* in M_alpha (the coefficient d_R chi is supported in the interior band      *)
(* Xl <= X <= Xr, where J = I + A_+ has weighted bounds from both edges).     *)
(* ========================================================================= *)

let NS_PF_RADIAL_FSTCART_BASIS = prove
 (`!i. 1 <= i /\ i <= 3 ==> fstcart(basis i:real^(3,2)finite_sum) = basis i:real^3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_3] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`i:num`; `k:num`] NS_PF_RADIAL_FST_BASIS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3] THEN MESON_TAC[]);;

(* Slow partials of a function of the slow point.                           *)
let NS_PF_RADIAL_PD_FSTCART = prove
 (`!(u:real^3->real^N) i (p:real^(3,2)finite_sum).
     1 <= i /\ i <= 3 /\ u differentiable (at (fstcart p))
     ==> partial_derivative i (\q. u(fstcart q)) p = partial_derivative i u (fstcart p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\q:real^(3,2)finite_sum. (u:real^3->real^N)(fstcart q)) = u o fstcart` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN REWRITE_TAC[LINEAR_FSTCART];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LINEAR_FSTCART] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_FSTCART_BASIS] THEN REWRITE_TAC[partial_derivative]);;

let NS_PF_RADIAL_OPEN_CXBAND = prove
 (`!h a. &0 < h /\ h < &1 / &2
         ==> open {x:real^3 | x IN ns_cdom h /\ a < ns_Xc h x} /\
             open {x:real^3 | x IN ns_cdom h /\ ns_Xc h x < a}`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN
     `{x:real^3 | x IN ns_cdom h /\ a < ns_Xc h x} =
      {x | x IN ns_cdom h /\ (\x. lift(ns_Xc h x)) x IN {y:real^1 | y$1 > a}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt]; ALL_TAC];
    SUBGOAL_THEN
     `{x:real^3 | x IN ns_cdom h /\ ns_Xc h x < a} =
      {x | x IN ns_cdom h /\ (\x. lift(ns_Xc h x)) x IN {y:real^1 | y$1 < a}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM drop; LIFT_DROP]; ALL_TAC]] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM; OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN ASM_SIMP_TAC[NS_PF_RADIAL_XC_SMOOTH]);;

(* d_R chi(X) vanishes where chi is locally constant.                       *)
let NS_PF_RADIAL_DCHI_ZERO = prove
 (`!h (chim:real->real) Xl Xr (x:real^3).
     &0 < h /\ h < &1 / &2 /\
     (!X. X <= Xl ==> chim X = &0) /\ (!X. Xr <= X ==> chim X = &1) /\
     x IN ns_cdom h /\ (ns_Xc h x < Xl \/ Xr < ns_Xc h x)
     ==> ns_d1 1 (\x. chim(ns_Xc h x)) x = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     DISJ_CASES_TAC))))) THEN
  REWRITE_TAC[ns_d1] THENL
   [MP_TAC(ISPECL [`1`; `lift o (\x. (chim:real->real)(ns_Xc h x))`; `\x:real^3. lift(&0)`;
                   `{x:real^3 | x IN ns_cdom h /\ ns_Xc h x < Xl}`; `x:real^3`]
      PARTIAL_DERIVATIVE_LOCAL_OPEN);
    MP_TAC(ISPECL [`1`; `lift o (\x. (chim:real->real)(ns_Xc h x))`; `\x:real^3. lift(&1)`;
                   `{x:real^3 | x IN ns_cdom h /\ Xr < ns_Xc h x}`; `x:real^3`]
      PARTIAL_DERIVATIVE_LOCAL_OPEN)] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CXBAND; IN_ELIM_THM; o_THM; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[PARTIAL_DERIVATIVE_CONST; DROP_VEC]);;

(* The coefficient d_R chi(X) as a function on the lifted space.            *)
let NS_PF_RADIAL_DCHI_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) n0.
     ns69_fixed c /\ ns_geo_mean c g /\ 1 <= n0
     ==> smooth_map_on (ns_ldom (ns69_h c))
           (\p:real^(3,2)finite_sum. lift(ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) (fstcart p))) /\
         ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n p. &1) (&0)
                   (\n p:real^(3,2)finite_sum.
                       lift(ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) (fstcart p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_CHIM) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69g_chim g`] NS_PF_RADIAL_CHIMX_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ns69_h c`;
                   `\x:real^3. lift(ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) x)`]
      NS_PF_RADIAL_FST_SMOOTH) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `ns69g_chim g`] NS_PF_RADIAL_XFUN_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`; `ns_beps (ns69_h c)`; `ns_bS`;
                 `\n:num. ns_shelld c`; `\(n:num) (p:real^(3,2)finite_sum). &1`; `&0`;
                 `\(n:num) (p:real^(3,2)finite_sum). lift(ns69g_chim g (ns_Xc (ns69_h c) (fstcart p)))`;
                 `1`] NS_PF_RADIAL_WB_PARTIAL) THEN
  ASM_REWRITE_TAC[NS_PF_RADIAL_DIM5; ARITH] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_WB_LOCAL THEN
  EXISTS_TAC `\n:num. ns_ldom (ns69_h c)` THEN
  EXISTS_TAC `\n:num. partial_derivative 1
                (\p:real^(3,2)finite_sum. lift(ns69g_chim g (ns_Xc (ns69_h c) (fstcart p))))` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[EMPTY_SUBSET; NS_PF_RADIAL_CSHELL_LDOM]; ALL_TAC] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[ns_d1; LIFT_DROP] THEN
  MP_TAC(ISPECL [`\x:real^3. lift(ns69g_chim g (ns_Xc (ns69_h c) x))`; `1`; `p:real^(3,2)finite_sum`]
    NS_PF_RADIAL_PD_FSTCART) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ARITH] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_cdom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* J g has weighted bounds on the interior band Xl <= X <= Xr.             *)
let NS_PF_RADIAL_J_MID_WB = prove
 (`!(c:ns69ctx) n0 alpha Xl Xr (G:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns69_Xa c < Xl /\ Xl <= Xr /\ Xr < ns69_Xb c /\
     (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (G n)) /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n. ns_shellw c) alpha G
     ==> ns_wbound (\n. if n0 <= n
                        then {p | p IN ns_cshell c /\ Xl <= ns_Xc (ns69_h c) (fstcart p) /\
                                  ns_Xc (ns69_h c) (fstcart p) <= Xr}
                        else {})
                   (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n. ns_shellw c) alpha
                   (\n p. lift(ns_rJ (ns69_h c) n (G n) p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "adm") ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_RADIAL_MDOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "dom") (LABEL_TAC "eps")))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `Xr:real`; `G:num->real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_I_WB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `Xl:real`; `G:num->real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_A_WB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(\n p. lift(ns_rJ (ns69_h c) n ((G:num->real^(3,2)finite_sum->real^1) n) p)) =
    (\n p. (\n p. lift(ns_rI (ns69_h c) n (G n) p)) n p +
           (\n p. lift(ns_rJ (ns69_h c) n (G n) p - ns_rI (ns69_h c) n (G n) p)) n p)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_ADD] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_WB_ADD THEN
  EXISTS_TAC `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN BETA_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_RADIAL_SMOOTH_EMPTY; EMPTY_SUBSET] THEN
    USE_THEN "adm" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                   `(G:num->real^(3,2)finite_sum->real^1) n`] NS_PF_RADIAL_RI_SMOOTH) THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                   `(G:num->real^(3,2)finite_sum->real^1) n`] NS_PF_RADIAL_RJ_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(SPEC `c:ns69ctx` NS_PF_RADIAL_CSHELL_LDOM) THEN SET_TAC[];
      REWRITE_TAC[LIFT_SUB] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`j:num`; `x:real^(3,2)finite_sum`] THEN BETA_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "dom" (MP_TAC o SPECL [`j:num`; `x:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    USE_THEN "eps" (fun th -> REWRITE_TAC[th]);
    MATCH_MP_TAC NS_PF_RADIAL_WB_SUBSET THEN
    EXISTS_TAC `\n:num. if n0 <= n
                        then {p | p IN ns_cshell c /\ ns_Xc (ns69_h c) (fstcart p) <= Xr} else {}` THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY];
    MATCH_MP_TAC NS_PF_RADIAL_WB_SUBSET THEN
    EXISTS_TAC `\n:num. if n0 <= n
                        then {p | p IN ns_cshell c /\ Xl <= ns_Xc (ns69_h c) (fstcart p)} else {}` THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY]]);;

(* Weighted bounds of A_e f.                                                 *)
let NS_PF_RADIAL_AE_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) n0 alpha e (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ ns_geo_mean c g /\ 1 <= n0 /\ ns_mcls c n0 alpha f
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) alpha (\n. ns_Ae c g n e (f n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_CHIM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `Xl:real` (X_CHOOSE_THEN `Xr:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `e:num`; `f:num->real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_GE_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gadm") ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n0:num`] NS_PF_RADIAL_DCHI_WB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* J on the interior band, times d_R chi *)
  SUBGOAL_THEN
   `ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
      (\n. ns_shelld c) (\n. ns_shellw c) alpha
      (\n p. drop(lift(ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) (fstcart p))) %
             lift(ns_rJ (ns69_h c) n
                    (\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q) p))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`;
      `\n:num. if n0 <= n
               then {p:real^(3,2)finite_sum | p IN ns_cshell c /\ Xl <= ns_Xc (ns69_h c) (fstcart p) /\
                                              ns_Xc (ns69_h c) (fstcart p) <= Xr}
               else {}`;
      `{p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ ns_Xc (ns69_h c) (fstcart p) < Xl} UNION
       {p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ Xr < ns_Xc (ns69_h c) (fstcart p)}`;
      `\p:real^(3,2)finite_sum. lift(ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) (fstcart p))`;
      `\n p. lift(ns_rJ (ns69_h c) n
                    (\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q) p)`]
      NS_PF_RADIAL_WB_CUTPROD) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[OPEN_UNION; NS_PF_RADIAL_OPEN_XBAND] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY];
      MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
       [MP_TAC(SPEC `c:ns69ctx` NS_PF_RADIAL_CSHELL_LDOM) THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_UNION; DE_MORGAN_THM; REAL_NOT_LE] THEN REAL_ARITH_TAC;
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN
      STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
      MATCH_MP_TAC NS_PF_RADIAL_DCHI_ZERO THEN
      MAP_EVERY EXISTS_TAC [`Xl:real`; `Xr:real`] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
      REWRITE_TAC[ns_ldom; IN_ELIM_THM] THEN SIMP_TAC[];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      USE_THEN "gadm" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
      REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                     `\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q`]
        NS_PF_RADIAL_RJ_SMOOTH) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_J_MID_WB THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* times R^(-e) *)
  SUBGOAL_THEN
   `(\n. ns_Ae c g n e ((f:num->real^(3,2)finite_sum->real^1) n)) =
    (\n q. drop((\p:real^(3,2)finite_sum. lift(&1 * (fstcart p)$1 rpow (-- &e))) q) %
           (\n p. drop(lift(ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) (fstcart p))) %
                  lift(ns_rJ (ns69_h c) n (\q. ((fstcart q)$1 pow e) % f n q) p)) n q)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; REAL_MUL_LID; RPOW_NEG; RPOW_POW; LIFT_DROP] THEN
    REWRITE_TAC[ns_Ae; GSYM LIFT_CMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_WB_MULCOEF THEN ASM_SIMP_TAC[NS_PF_RADIAL_RCOEFF_WB; ETA_AX] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC NS_PF_RADIAL_SMOOTH_RPOW_R THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN MESON_TAC[NS_PF_RADIAL_LDOM_QS];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "gadm" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                   `\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q`]
      NS_PF_RADIAL_RJ_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]]);;

(* A_e f lies in M_alpha.                                                    *)
let NS_PF_RADIAL_AE_MCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) n0 alpha e (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ ns_geo_mean c g /\ 1 <= n0 /\ ns_mcls c n0 alpha f
     ==> ns_mcls c n0 alpha (\n. ns_Ae c g n e (f n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_mcls] THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC NS_PF_RADIAL_AE_WB THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_mcls c n0 alpha (f:num->real^(3,2)finite_sum->real^1)` THEN
  REWRITE_TAC[ns_mcls] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_CHIM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `Xl:real` (X_CHOOSE_THEN `Xr:real` STRIP_ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `e:num`;
                  `(f:num->real^(3,2)finite_sum->real^1) n`] NS_PF_RADIAL_TE_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `e:num`;
                  `(f:num->real^(3,2)finite_sum->real^1) n`] NS_PF_RADIAL_TE_LZPER) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
    REWRITE_TAC[ns_Ae] THEN
    SUBGOAL_THEN `ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) (fstcart(p:real^(3,2)finite_sum)) = &0`
      (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; REAL_MUL_RZERO; LIFT_NUM]) THEN
    MATCH_MP_TAC NS_PF_RADIAL_DCHI_ZERO THEN
    MAP_EVERY EXISTS_TAC [`Xl:real`; `Xr:real`] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((p:real^(3,2)finite_sum) IN ns_cshell c)` THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_RADIAL_F14A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f15: the auxiliary mean of the radial integral J g is the radial *)
(* integral of the auxiliary mean (translation invariance of Haar measure     *)
(* and Fubini); hence the mean clause of clause 4 of Lemma 8.2:              *)
(* <A_e f>_Y = 0 at every x IN ns_cdom when int R^e <f>_Y dR = 0.            *)
(* ========================================================================= *)

let NS_PF_RADIAL_TRANSLATE1 = prove
 (`!(g:real^1->real^N) c.
     g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x)
     ==> integral (interval[vec 0,vec 1]) (\x. g(x + c)) = integral (interval[vec 0,vec 1]) g`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[VECTOR_ADD_SYM] THEN
  REWRITE_TAC[INTEGRAL_TRANSLATION] THEN
  REWRITE_TAC[GSYM INTERVAL_TRANSLATION; VECTOR_ADD_RID] THEN
  MATCH_MP_TAC NS_PF_TORUS_OFFSET1 THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_VEC2_ADD = prove
 (`!a b (c:real^2). vector[a; b] + c = vector[a + c$1; b + c$2]:real^2`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT; VECTOR_2]);;

(* Translation invariance of the torus integral.                            *)
let NS_PF_RADIAL_TORUS_TRANSLATE = prove
 (`!(Fu:real^2->real^N) c.
     Fu continuous_on (:real^2) /\ (!y a. ns_zvec a ==> Fu(y + a) = Fu y)
     ==> integral (interval[vec 0,vec 1]) (\y. Fu(y + c)) = integral (interval[vec 0,vec 1]) Fu`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `Fu:real^2->real^N` NS_PF_TORUS_SLICE_PER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!d:real^2. (\y:real^2. (Fu:real^2->real^N)(y + d)) continuous_on (:real^2)` ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(\y:real^2. (Fu:real^2->real^N)(y + d)) = Fu o (\y. y + d)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST] THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d:real^2. (\y:real^2. (Fu:real^2->real^N)(y + d)) continuous_on interval[vec 0,vec 1] /\
                           Fu continuous_on interval[vec 0,vec 1]`
    ASSUME_TAC THENL [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `integral (interval[vec 0,vec 1]) (\y:real^2. (Fu:real^2->real^N)(y + vector[(c:real^2)$1; &0]))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `\y:real^2. (Fu:real^2->real^N)(y + c)` NS_TI_FUBINI) THEN
    MP_TAC(ISPEC `\y:real^2. (Fu:real^2->real^N)(y + vector[(c:real^2)$1; &0])` NS_TI_FUBINI) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `s:real^1` THEN REWRITE_TAC[NS_PF_RADIAL_VEC2_ADD; VECTOR_2; REAL_ADD_RID] THEN
    MP_TAC(ISPECL [`\u:real^1. (Fu:real^2->real^N)(vector[drop s + (c:real^2)$1; drop u])`; `lift((c:real^2)$2)`]
      NS_PF_RADIAL_TRANSLATE1) THEN
    ASM_SIMP_TAC[NS_PF_TORUS_SLICE_CONT; DROP_ADD; LIFT_DROP; DROP_VEC];
    MP_TAC(ISPEC `\y:real^2. (Fu:real^2->real^N)(y + vector[(c:real^2)$1; &0])` NS_TI_FUBINI_ALT) THEN
    MP_TAC(ISPEC `Fu:real^2->real^N` NS_TI_FUBINI_ALT) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `t:real^1` THEN REWRITE_TAC[NS_PF_RADIAL_VEC2_ADD; VECTOR_2; REAL_ADD_RID] THEN
    MP_TAC(ISPECL [`\u:real^1. (Fu:real^2->real^N)(vector[drop u; drop t])`; `lift((c:real^2)$1)`]
      NS_PF_RADIAL_TRANSLATE1) THEN
    ASM_SIMP_TAC[NS_PF_TORUS_SLICE_CONT; DROP_ADD; LIFT_DROP; DROP_VEC]]);;

(* Continuity of the integrand along radial lines, and on (torus x line).   *)
let NS_PF_RADIAL_GLINE_CONT2 = prove
 (`!h n (g:real^(3,2)finite_sum->real^N) (x:real^3) a b c d.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) g /\ x IN ns_cdom h /\ &0 < a
     ==> (\z:real^(2,1)finite_sum. g(ns_rshift h n (pastecart x (fstcart z)) (drop(sndcart z))))
         continuous_on interval[pastecart c (lift a),pastecart d (lift b)]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:real^(2,1)finite_sum. (g:real^(3,2)finite_sum->real^N)
        (ns_rshift h n (pastecart x (fstcart z)) (drop(sndcart z)))) =
    (\w:real^((3,2)finite_sum,1)finite_sum. g(ns_rshift h n (fstcart w) (drop(sndcart w)))) o
    (\z. pastecart (pastecart x (fstcart z)) (sndcart z))`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      SIMP_TAC[CONTINUOUS_ON_CONST; LINEAR_CONTINUOUS_ON; LINEAR_FSTCART];
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART]];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `{w:real^((3,2)finite_sum,1)finite_sum |
                 fstcart w IN ns_ldom h /\ &0 < drop(sndcart w)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN MATCH_MP_TAC NS_PF_RADIAL_GLINE_SMOOTH THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM PCROSS_INTERVAL; SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS;
                FSTCART_PASTECART; SNDCART_PASTECART; IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
    ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_RADIAL_GLINE_CONT1 = prove
 (`!h n (g:real^(3,2)finite_sum->real^N) p a b.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) g /\ p IN ns_ldom h /\ &0 < a
     ==> (\s:real^1. g(ns_rshift h n p (drop s))) continuous_on interval[lift a,lift b]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s:real^1. (g:real^(3,2)finite_sum->real^N)(ns_rshift h n p (drop s))) =
    (\w:real^((3,2)finite_sum,1)finite_sum. g(ns_rshift h n (fstcart w) (drop(sndcart w)))) o
    (\s. pastecart p s)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN SIMP_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `{w:real^((3,2)finite_sum,1)finite_sum |
                 fstcart w IN ns_ldom h /\ &0 < drop(sndcart w)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN MATCH_MP_TAC NS_PF_RADIAL_GLINE_SMOOTH THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FSTCART_PASTECART; SNDCART_PASTECART; IN_ELIM_THM;
                IN_INTERVAL_1; LIFT_DROP] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* The auxiliary mean of J g.                                                *)
let NS_PF_RADIAL_YMEAN_RJ = prove
 (`!h n Xa Xb (g:real^(3,2)finite_sum->real^1) x.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb g /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> g(ns_tshift a p) = g p) /\
     x IN ns_cdom h
     ==> ns_ymean (\p. lift(ns_rJ h n g p)) x =
         integral (interval[lift(min (&1) (Xa / &2)),lift(&8 * Xb + &1)])
                  (\s. ns_ymean g (vector[drop s; x$2; x$3]))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
  ABBREV_TAC `a = min (&1) (Xa / &2)` THEN ABBREV_TAC `Mb = &8 * Xb + &1` THEN
  SUBGOAL_THEN `&0 < a /\ a <= Mb` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "Mb"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!y:real^2. pastecart x y IN ns_ldom h` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:real^2. lift(ns_rJ h n g (pastecart x y)) =
              integral (interval[lift a,lift Mb]) (\s. g(ns_rshift h n (pastecart x y) (drop s)))`
    ASSUME_TAC THENL
   [X_GEN_TAC `y:real^2` THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `g:real^(3,2)finite_sum->real^1`;
                   `pastecart (x:real^3) (y:real^2)`] NS_PF_RADIAL_RJ_AB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `((\s. drop((g:real^(3,2)finite_sum->real^1)(ns_rshift h n (pastecart x y) s))) has_real_integral
       drop(integral (interval[lift a,lift Mb]) (\s. g(ns_rshift h n (pastecart x y) (drop s)))))
      (real_interval[a,Mb])`
      (fun th -> REWRITE_TAC[MATCH_MP REAL_INTEGRAL_UNIQUE th; LIFT_DROP]) THEN
    REWRITE_TAC[HAS_REAL_INTEGRAL] THEN
    SUBGOAL_THEN
     `lift o (\s. drop((g:real^(3,2)finite_sum->real^1)(ns_rshift h n (pastecart x y) s))) o drop =
      (\s. g(ns_rshift h n (pastecart x y) (drop s)))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    REWRITE_TAC[LIFT_DROP; GSYM HAS_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC NS_PF_RADIAL_GLINE_CONT1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_ymean] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\(y:real^2) (s:real^1). (g:real^(3,2)finite_sum->real^1)
                      (ns_rshift h n (pastecart x y) (drop s))`;
                 `vec 0:real^2`; `vec 1:real^2`; `lift a`; `lift Mb`] INTEGRAL_SWAP_CONTINUOUS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_GLINE_CONT2 THEN ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `s:real^1` THEN
  REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_RADIAL_RSHIFT_PASTECART] THEN
  MP_TAC(ISPECL [`\y:real^2. (g:real^(3,2)finite_sum->real^1) (pastecart (vector[drop s; (x:real^3)$2; x$3]) y)`;
                 `(ns_Mfac h n * (drop s rpow ns_dr h - (x:real^3)$1 rpow ns_dr h)) % ns_vr`]
    NS_PF_RADIAL_TORUS_TRANSLATE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\y:real^2. (g:real^(3,2)finite_sum->real^1) (pastecart (vector[drop s; (x:real^3)$2; x$3]) y)) =
      g o (\y. pastecart (vector[drop s; x$2; x$3]) y)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN SIMP_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_ldom h` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN
    UNDISCH_TAC `(x:real^3) IN ns_cdom h` THEN
    REWRITE_TAC[ns_cdom; ns_qs; IN_ELIM_THM; VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `y:real^2` THEN X_GEN_TAC `b:real^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart (vector[drop s; (x:real^3)$2; x$3]:real^3) (y:real^2)`;
                                  `b:real^2`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term (fun t -> t = `ns_tshift`)) (concl th))) THEN
    REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN
    UNDISCH_TAC `(x:real^3) IN ns_cdom h` THEN
    REWRITE_TAC[ns_cdom; ns_qs; IN_ELIM_THM; VECTOR_3] THEN ASM_REAL_ARITH_TAC]);;

(* The auxiliary mean vanishes on slow points outside the radial window.    *)
let NS_PF_RADIAL_YMEAN_ZERO_OFF = prove
 (`!h Xa Xb (f:real^(3,2)finite_sum->real^N) x.
     &0 < Xa /\ Xa < Xb /\
     (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> f q = vec 0) /\
     x IN ns_cdom h /\ (x$1 <= min (&1) (Xa / &2) \/ &8 * Xb + &1 <= x$1)
     ==> ns_ymean f x = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `integral (interval[vec 0:real^2,vec 1]) (\y:real^2. vec 0:real^N)` THEN
  (CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[INTEGRAL_0]]) THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL [`h:real`; `0`; `Xa:real`; `Xb:real`; `f:real^(3,2)finite_sum->real^N`;
                 `pastecart (x:real^3) (y:real^2)`; `(x:real^3)$1`] NS_PF_RADIAL_LINE_ZERO) THEN
  REWRITE_TAC[NS_PF_RADIAL_RSHIFT_PASTECART; REAL_SUB_REFL; REAL_MUL_RZERO; VECTOR_MUL_LZERO;
              VECTOR_ADD_RID; NS_PF_RADIAL_VEC3_ETA] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `(x:real^3) IN ns_cdom h` THEN
  ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(x:real^3) IN ns_cdom h` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[]);;

(* The weighted radial moment is an integral over the radial window.        *)
let NS_PF_RADIAL_RMOM_AB = prove
 (`!h Xa Xb e (f:real^(3,2)finite_sum->real^1) (y:real^2).
     &0 < Xa /\ Xa < Xb /\
     (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> f q = vec 0) /\ y IN ns_ztdom h
     ==> ns_rmom e f y =
         real_integral (real_interval[min (&1) (Xa / &2),&8 * Xb + &1])
           (\s. s pow e * drop(ns_ymean f (vector[s; y$1; y$2])))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rmom] THEN
  TRANS_TAC EQ_TRANS
   `real_integral {s | &0 <= s}
      (\s. if s IN real_interval[min (&1) (Xa / &2),&8 * Xb + &1]
           then s pow e * drop(ns_ymean (f:real^(3,2)finite_sum->real^1) (vector[s; (y:real^2)$1; y$2]))
           else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `f:real^(3,2)finite_sum->real^1`;
                   `vector[s; (y:real^2)$1; y$2]:real^3`] NS_PF_RADIAL_YMEAN_ZERO_OFF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[VECTOR_3] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(y:real^2) IN ns_ztdom h` THEN
        REWRITE_TAC[ns_ztdom; ns_cdom; ns_qs; IN_ELIM_THM; VECTOR_3] THEN
        ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      SIMP_TAC[DROP_VEC; REAL_MUL_RZERO]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_INTEGRAL_RESTRICT_INTER] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC);;

(* Continuity of the auxiliary mean along a radial line.                    *)
let NS_PF_RADIAL_YMEAN_LINE_CONT = prove
 (`!h (f:real^(3,2)finite_sum->real^N) (y:real^2) e a b.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) f /\ y IN ns_ztdom h /\ &0 < a
     ==> (\s:real^1. (drop s pow e) % ns_ymean f (vector[drop s; y$1; y$2]))
         continuous_on interval[lift a,lift b]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_cdom h`; `f:real^(3,2)finite_sum->real^N`] NS_PF_MEANFIX_YMEAN_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM] THEN
    SUBGOAL_THEN `{q:real^(3,2)finite_sum | fstcart q IN ns_cdom h} = ns_ldom h`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[ns_ldom];
    DISCH_THEN(ASSUME_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS o CONJUNCT1)] THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
   [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
    REWRITE_TAC[LIFT_DROP; CONTINUOUS_ON_ID; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\s:real^1. ns_ymean (f:real^(3,2)finite_sum->real^N) (vector[drop s; (y:real^2)$1; y$2])) =
                ns_ymean f o (\s. vector[drop s; y$1; y$2])` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\s:real^1. vector[drop s; (y:real^2)$1; y$2]:real^3) =
                  (\s. drop s % basis 1 + vector[&0; y$1; y$2])` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT] THEN
      SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_VMUL THEN
    REWRITE_TAC[o_DEF; LIFT_DROP; CONTINUOUS_ON_ID; ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_cdom h` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTERVAL_1; LIFT_DROP] THEN
  X_GEN_TAC `s:real^1` THEN STRIP_TAC THEN
  UNDISCH_TAC `(y:real^2) IN ns_ztdom h` THEN
  REWRITE_TAC[ns_ztdom; ns_cdom; ns_qs; IN_ELIM_THM; VECTOR_3] THEN ASM_REAL_ARITH_TAC);;

(* The mean clause of clause 4 of Lemma 8.2.                                *)
let NS_PF_RADIAL_AE_YMEAN = prove
 (`!(c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1) x.
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c /\
     smooth_map_on (ns_ldom (ns69_h c)) f /\
     (!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a ==> f(ns_tshift a p) = f p) /\
     (!q. q IN ns_ldom (ns69_h c) /\ ~(q IN ns_cshell c) ==> f q = vec 0) /\
     x IN ns_cdom (ns69_h c) /\ ns_rmom e f (vector[x$2; x$3]) = &0
     ==> ns_ymean (ns_Ae c g n e f) x = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cshell] THEN STRIP_TAC THEN
  ABBREV_TAC `h = ns69_h c` THEN ABBREV_TAC `Xa = ns69_Xa c` THEN ABBREV_TAC `Xb = ns69_Xb c` THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `f:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_GE_ADM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p a. p IN ns_ldom h /\ ns_zvec a
                      ==> (\q:real^(3,2)finite_sum. ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q)
                            (ns_tshift a p) =
                          (\q:real^(3,2)finite_sum. ((fstcart q)$1 pow e) % f q) p`
    ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_RADIAL_FST_TSHIFT] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:real^2. pastecart x y IN ns_ldom h` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  (* A_e f as a coefficient of the slow point times J *)
  SUBGOAL_THEN
   `ns_Ae c g n e (f:real^(3,2)finite_sum->real^1) =
    (\q. (\x:real^3. inv(x$1 pow e) * ns_d1 1 (\x. ns69g_chim g (ns_Xc h x)) x) (fstcart q) %
         (\p. lift(ns_rJ h n (\q. ((fstcart q)$1 pow e) % f q) p)) q)`
    SUBST1_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[FUN_EQ_THM; ns_Ae; LIFT_CMUL; REAL_MUL_ASSOC; VECTOR_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\p:real^(3,2)finite_sum. lift(ns_rJ h n (\q. ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q) p)`;
                 `\x:real^3. inv(x$1 pow e) * ns_d1 1 (\x. ns69g_chim g (ns_Xc h x)) x`;
                 `x:real^3`] NS_PF_MEANFIX_YMEAN_CMUL_FST) THEN
  ANTS_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    SUBGOAL_THEN
     `(\y:real^2. (\p:real^(3,2)finite_sum. lift(ns_rJ h n (\q. ((fstcart q)$1 pow e) %
                     (f:real^(3,2)finite_sum->real^1) q) p)) (pastecart x y)) =
      (\p. lift(ns_rJ h n (\q. ((fstcart q)$1 pow e) % f q) p)) o (\y. pastecart x y)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN SIMP_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_ldom h` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
      MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`;
                     `\q. ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q`]
        NS_PF_RADIAL_RJ_SMOOTH) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]];
    DISCH_THEN SUBST1_TAC] THEN
  (* the mean of J *)
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`;
                 `\q. ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q`; `x:real^3`]
    NS_PF_RADIAL_YMEAN_RJ) THEN
  ASM_REWRITE_TAC[ns_pfrad_adm] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `integral (interval[lift(min (&1) (Xa / &2)),lift(&8 * Xb + &1)])
      (\s. ns_ymean (\q. ((fstcart q)$1 pow e) % (f:real^(3,2)finite_sum->real^1) q)
                    (vector[drop s; (x:real^3)$2; x$3])) =
    integral (interval[lift(min (&1) (Xa / &2)),lift(&8 * Xb + &1)])
      (\s. (drop s pow e) % ns_ymean f (vector[drop s; (vector[x$2; x$3]:real^2)$1;
                                                    (vector[x$2; x$3]:real^2)$2]))`
    SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `s:real^1` THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; VECTOR_2] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:real^(3,2)finite_sum->real^1`; `\x:real^3. x$1 pow e`;
                   `vector[drop s; (x:real^3)$2; x$3]:real^3`] NS_PF_MEANFIX_YMEAN_CMUL_FST) THEN
    REWRITE_TAC[VECTOR_3] THEN DISCH_THEN MATCH_MP_TAC THEN DISJ1_TAC THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    SUBGOAL_THEN
     `(\y:real^2. (f:real^(3,2)finite_sum->real^1) (pastecart (vector[drop s; (x:real^3)$2; x$3]) y)) =
      f o (\y. pastecart (vector[drop s; x$2; x$3]) y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN SIMP_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_ldom h` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN
    UNDISCH_TAC `(x:real^3) IN ns_cdom h` THEN
    REWRITE_TAC[ns_cdom; ns_qs; IN_ELIM_THM; VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* compare with the moment *)
  SUBGOAL_THEN `vector[(x:real^3)$2; x$3]:real^2 IN ns_ztdom h` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^3) IN ns_cdom h` THEN
    REWRITE_TAC[ns_ztdom; ns_cdom; ns_qs; IN_ELIM_THM; VECTOR_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `f:real^(3,2)finite_sum->real^1`;
                 `vector[(x:real^3)$2; x$3]:real^2`] NS_PF_RADIAL_RMOM_AB) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < min (&1) (Xa / &2)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `yz = vector[(x:real^3)$2; x$3]:real^2` THEN
  ABBREV_TAC `a = min (&1) (Xa / &2)` THEN ABBREV_TAC `Mb = &8 * Xb + &1` THEN
  SUBGOAL_THEN
   `((\s. s pow e * drop(ns_ymean (f:real^(3,2)finite_sum->real^1) (vector[s; (yz:real^2)$1; yz$2])))
     has_real_integral
     drop(integral (interval[lift a,lift Mb])
            (\s. drop s pow e % ns_ymean f (vector[drop s; yz$1; yz$2])))) (real_interval[a,Mb])`
    ASSUME_TAC THENL
   [REWRITE_TAC[HAS_REAL_INTEGRAL] THEN
    SUBGOAL_THEN
     `lift o (\s. s pow e * drop(ns_ymean (f:real^(3,2)finite_sum->real^1) (vector[s; (yz:real^2)$1; yz$2]))) o drop =
      (\s. drop s pow e % ns_ymean f (vector[drop s; yz$1; yz$2]))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL; LIFT_DROP]; ALL_TAC] THEN
    REWRITE_TAC[LIFT_DROP; GSYM HAS_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC NS_PF_RADIAL_YMEAN_LINE_CONT THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `integral (interval[lift a,lift Mb])
      (\s. drop s pow e % ns_ymean (f:real^(3,2)finite_sum->real^1) (vector[drop s; (yz:real^2)$1; yz$2])) =
    vec 0`
    (fun th -> REWRITE_TAC[th; VECTOR_MUL_RZERO]) THEN
  ASM_REWRITE_TAC[GSYM DROP_EQ; DROP_VEC]);;

print_string "NS_PF_RADIAL_F15A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f16: Lemma 8.2 without the flatness of the cutoff remainder     *)
(* (clauses 1, 2, 3, 5 and the mean part of clause 4), assembled from the     *)
(* generic layers, in the form of the restated Lemma 8.2.                    *)
(* ========================================================================= *)

let NS_PF_RADIAL_SETUP_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us. ns69_setup c g us ==> ns69_fixed c /\ 1 <= ns69g_n0 g`,
  REWRITE_TAC[ns69_setup; ns_geo_base] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let NS_PF_RADIAL_CDOM_ZTDOM = prove
 (`!h (x:real^3). x IN ns_cdom h ==> vector[x$2; x$3]:real^2 IN ns_ztdom h`,
  REWRITE_TAC[ns_ztdom; ns_cdom; ns_qs; IN_ELIM_THM; VECTOR_2] THEN SIMP_TAC[]);;

let NS_PF_RADIAL_LDOM_ZTDOM = prove
 (`!h (p:real^(3,2)finite_sum). p IN ns_ldom h ==> ns_zt p IN ns_ztdom h`,
  REWRITE_TAC[ns_ldom; IN_ELIM_THM; ns_zt] THEN MESON_TAC[NS_PF_RADIAL_CDOM_ZTDOM]);;

let NS_PF_RADIAL_L82_NOFLAT = prove
 (`!(c:ns69ctx) (g:ns69geo) us e alpha (f:num->real^(3,2)finite_sum->real^1).
    ns69_setup c g us /\ ns_geo_mean c g /\ e <= 2 /\ ns_mcls c (ns69g_n0 g) alpha f
    ==> ns_mcls c (ns69g_n0 g) alpha (\n. ns_Te c g n e (f n)) /\
        (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
               ==> ns_cop_r (ns69_h c) n (ns_Te c g n e (f n)) p +
                   (&e / (fstcart p)$1) % ns_Te c g n e (f n) p =
                   f n p - ns_Ae c g n e (f n) p) /\
        (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c) /\
               (!q. ns_zt q = ns_zt p ==> f n q = vec 0)
               ==> ns_Te c g n e (f n) p = vec 0) /\
        ((!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c) ==> ns_rmom e (f n) y = &0)
         ==> (!n x. ns69g_n0 g <= n /\ x IN ns_cdom (ns69_h c)
                    ==> ns_ymean (ns_Ae c g n e (f n)) x = vec 0)) /\
        ((!n p a. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c) ==> f n (ns_tshift a p) = f n p) /\
         (!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c) ==> ns_rmom e (f n) y = &0)
         ==> !n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c) ==> ns_Ae c g n e (f n) p = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_CHIM) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!n. ns69g_n0 g <= n
        ==> smooth_map_on (ns_ldom (ns69_h c)) ((f:num->real^(3,2)finite_sum->real^1) n) /\
            (!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a ==> f n (ns_tshift a p) = f n p) /\
            (!p. p IN ns_ldom (ns69_h c) /\ ~(p IN ns_cshell c) ==> f n p = vec 0)`
    (LABEL_TAC "reg") THENL
   [UNDISCH_TAC `ns_mcls c (ns69g_n0 g) alpha (f:num->real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_mcls] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_TE_MCLS THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    USE_THEN "reg" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `ns69g_n0 g <= n`)) THEN
    MATCH_MP_TAC NS_PF_RADIAL_TE_IDENTITY THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_TE_SUPPORT THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`n:num`; `x:real^3`] THEN STRIP_TAC THEN
    USE_THEN "reg" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `ns69g_n0 g <= n`)) THEN
    MATCH_MP_TAC NS_PF_RADIAL_AE_YMEAN THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_RADIAL_CDOM_ZTDOM];
    STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_RADIAL_AE_YINDEP THEN ASM_SIMP_TAC[NS_PF_RADIAL_LDOM_ZTDOM]]);;

print_string "NS_PF_RADIAL_F16A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f17: the quarter turn rho(y1,y2) = (y2,-y1) of the torus slot,   *)
(* which carries v_t to v_r; partial derivatives and torus means under it.   *)
(* It reduces the inverse of L = v_r.d_H to the inverse ns_tinv of v_t.d_H.  *)
(* ========================================================================= *)

let ns_pfrad_rho = new_definition
 `ns_pfrad_rho (y:real^2) = vector[y$2; --(y$1)]:real^2`;;

let ns_pfrad_rhoi = new_definition
 `ns_pfrad_rhoi (y:real^2) = vector[--(y$2); y$1]:real^2`;;

let ns_pfrad_R = new_definition
 `ns_pfrad_R (p:real^(3,2)finite_sum) = pastecart (fstcart p) (ns_pfrad_rho (sndcart p))`;;

let ns_pfrad_Ri = new_definition
 `ns_pfrad_Ri (p:real^(3,2)finite_sum) = pastecart (fstcart p) (ns_pfrad_rhoi (sndcart p))`;;

let NS_PF_RADIAL_RHO_FACTS = prove
 (`(!y. ns_pfrad_rho(ns_pfrad_rhoi y) = y) /\ (!y. ns_pfrad_rhoi(ns_pfrad_rho y) = y) /\
   (!y a. ns_pfrad_rho(y + a) = ns_pfrad_rho y + ns_pfrad_rho a) /\
   (!y a. ns_pfrad_rhoi(y + a) = ns_pfrad_rhoi y + ns_pfrad_rhoi a) /\
   (!a. ns_zvec a ==> ns_zvec(ns_pfrad_rho a) /\ ns_zvec(ns_pfrad_rhoi a)) /\
   ns_pfrad_rho ns_vt = ns_vr /\ ns_pfrad_rhoi ns_vr = ns_vt /\
   linear ns_pfrad_rho /\ linear ns_pfrad_rhoi`,
  REWRITE_TAC[ns_pfrad_rho; ns_pfrad_rhoi; ns_zvec; ns_vt; ns_vr; linear] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[INTEGER_NEG] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_R_FACTS = prove
 (`(!p. ns_pfrad_R(ns_pfrad_Ri p) = p) /\ (!p. ns_pfrad_Ri(ns_pfrad_R p) = p) /\
   (!p. fstcart(ns_pfrad_R p) = fstcart p) /\ (!p. fstcart(ns_pfrad_Ri p) = fstcart p) /\
   (!a p. ns_pfrad_R(ns_tshift a p) = ns_tshift (ns_pfrad_rho a) (ns_pfrad_R p)) /\
   (!a p. ns_pfrad_Ri(ns_tshift a p) = ns_tshift (ns_pfrad_rhoi a) (ns_pfrad_Ri p)) /\
   linear ns_pfrad_R /\ linear ns_pfrad_Ri`,
  MP_TAC NS_PF_RADIAL_RHO_FACTS THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_pfrad_R; ns_pfrad_Ri; ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART;
                  PASTECART_FST_SND] THEN
  REWRITE_TAC[linear; ns_pfrad_R; ns_pfrad_Ri; FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
              PASTECART_ADD; GSYM PASTECART_CMUL] THEN
  ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL]);;

let NS_PF_RADIAL_R_LDOM = prove
 (`!h (c:ns69ctx) p.
         (ns_pfrad_R p IN ns_ldom h <=> p IN ns_ldom h) /\
         (ns_pfrad_Ri p IN ns_ldom h <=> p IN ns_ldom h) /\
         (ns_pfrad_R p IN ns_cshell c <=> p IN ns_cshell c) /\
         (ns_pfrad_Ri p IN ns_cshell c <=> p IN ns_cshell c)`,
  REWRITE_TAC[ns_ldom; ns_cshell; ns_shell; IN_ELIM_THM; NS_PF_RADIAL_R_FACTS]);;

(* Components of the basis of the lifted space.                             *)
let NS_PF_RADIAL_SND_BASIS = prove
 (`!i k. 1 <= i /\ i <= 5 /\ 1 <= k /\ k <= 2
         ==> (sndcart(basis i:real^(3,2)finite_sum))$k = if i = k + 3 then &1 else &0`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[sndcart; LAMBDA_BETA; DIMINDEX_3; DIMINDEX_2; DIMINDEX_FINITE_SUM; ASSUME `1 <= k`;
           ASSUME `k <= 2`] THEN
  MP_TAC(ISPECL [`i:num`; `k + 3`] (INST_TYPE [`:(3,2)finite_sum`,`:N`] BASIS_COMPONENT)) THEN
  SIMP_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `i = k + 3` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ADD_SYM]);;

let NS_PF_RADIAL_BASIS_PC = prove
 (`basis 1:real^(3,2)finite_sum = pastecart (basis 1) (vec 0) /\
   basis 2:real^(3,2)finite_sum = pastecart (basis 2) (vec 0) /\
   basis 3:real^(3,2)finite_sum = pastecart (basis 3) (vec 0) /\
   basis 4:real^(3,2)finite_sum = pastecart (vec 0) (basis 1) /\
   basis 5:real^(3,2)finite_sum = pastecart (vec 0) (basis 2)`,
  REPEAT CONJ_TAC THEN ONCE_REWRITE_TAC[PASTECART_EQ] THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; DIMINDEX_2; FORALL_3; FORALL_2; VEC_COMPONENT] THEN
  SIMP_TAC[NS_PF_RADIAL_FST_BASIS; NS_PF_RADIAL_SND_BASIS; BASIS_COMPONENT; DIMINDEX_3;
           DIMINDEX_2; ARITH]);;

let NS_PF_RADIAL_R_BASIS = prove
 (`ns_pfrad_R(basis 1) = basis 1 /\ ns_pfrad_R(basis 2) = basis 2 /\
   ns_pfrad_R(basis 3) = basis 3 /\
   ns_pfrad_Ri(basis 1) = basis 1 /\ ns_pfrad_Ri(basis 2) = basis 2 /\
   ns_pfrad_Ri(basis 3) = basis 3 /\
   ns_pfrad_R(basis 4) = --(basis 5) /\ ns_pfrad_R(basis 5) = basis 4 /\
   ns_pfrad_Ri(basis 4) = basis 5 /\ ns_pfrad_Ri(basis 5) = --(basis 4)`,
  REWRITE_TAC[NS_PF_RADIAL_BASIS_PC] THEN
  REWRITE_TAC[ns_pfrad_R; ns_pfrad_Ri; FSTCART_PASTECART; SNDCART_PASTECART; GSYM PASTECART_NEG;
              VECTOR_NEG_0; PASTECART_INJ] THEN
  REWRITE_TAC[ns_pfrad_rho; ns_pfrad_rhoi; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VEC_COMPONENT;
              VECTOR_NEG_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC);;

(* Partial derivatives of compositions with the quarter turns.             *)
let NS_PF_RADIAL_PD_RI = prove
 (`!(W:real^(3,2)finite_sum->real^N) i p.
     1 <= i /\ i <= 5 /\ W differentiable (at (ns_pfrad_Ri p))
     ==> partial_derivative i (W o ns_pfrad_Ri) p =
         (if i = 4 then partial_derivative 5 W (ns_pfrad_Ri p)
          else if i = 5 then --(partial_derivative 4 W (ns_pfrad_Ri p))
          else partial_derivative i W (ns_pfrad_Ri p))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN REWRITE_TAC[NS_PF_RADIAL_R_FACTS];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; NS_PF_RADIAL_R_FACTS] THEN
  SUBGOAL_THEN `linear(frechet_derivative (W:real^(3,2)finite_sum->real^N) (at (ns_pfrad_Ri p)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LINEAR_FRECHET_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[NS_PF_RADIAL_R_BASIS; ARITH; partial_derivative] THEN
  ASM_SIMP_TAC[LINEAR_NEG]);;

let NS_PF_RADIAL_PD_ROT = prove
 (`!(W:real^(3,2)finite_sum->real^N) i p.
     1 <= i /\ i <= 5 /\ W differentiable (at (ns_pfrad_R p))
     ==> partial_derivative i (W o ns_pfrad_R) p =
         (if i = 4 then --(partial_derivative 5 W (ns_pfrad_R p))
          else if i = 5 then partial_derivative 4 W (ns_pfrad_R p)
          else partial_derivative i W (ns_pfrad_R p))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN REWRITE_TAC[NS_PF_RADIAL_R_FACTS];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; NS_PF_RADIAL_R_FACTS] THEN
  SUBGOAL_THEN `linear(frechet_derivative (W:real^(3,2)finite_sum->real^N) (at (ns_pfrad_R p)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LINEAR_FRECHET_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[NS_PF_RADIAL_R_BASIS; ARITH; partial_derivative] THEN
  ASM_SIMP_TAC[LINEAR_NEG]);;

let ns_pfrad_sw = new_definition
 `ns_pfrad_sw i = if i = 4 then 5 else if i = 5 then 4 else i`;;

let NS_PF_RADIAL_SW_RANGE = prove
 (`!l. ALL (\i. 1 <= i /\ i <= 5) l ==> ALL (\i. 1 <= i /\ i <= 5) (MAP ns_pfrad_sw l) /\
                                         LENGTH(MAP ns_pfrad_sw l) = LENGTH l`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ALL; MAP; LENGTH; ns_pfrad_sw] THEN
  STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* Iterated partials under the quarter turns: a coordinate swap 4 <-> 5     *)
(* with a sign.                                                              *)
let NS_PF_RADIAL_ITER_RI = prove
 (`!l (W:real^(3,2)finite_sum->real^N) S.
     open S /\ (!p. p IN S ==> ns_pfrad_Ri p IN S) /\ smooth_map_on S W /\
     ALL (\i. 1 <= i /\ i <= 5) l
     ==> ?sg. (sg = &1 \/ sg = --(&1)) /\
              !p. p IN S ==> iterated_partial l (W o ns_pfrad_Ri) p =
                             sg % iterated_partial (MAP ns_pfrad_sw l) W (ns_pfrad_Ri p)`,
  LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `&1` THEN
    REWRITE_TAC[iterated_partial; MAP; VECTOR_MUL_LID; o_THM];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`W:real^(3,2)finite_sum->real^N`; `S:real^(3,2)finite_sum->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `sg:real` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `smooth_map_on S (iterated_partial (MAP ns_pfrad_sw t) (W:real^(3,2)finite_sum->real^N))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]; ALL_TAC] THEN
  EXISTS_TAC `if h = 5 then --sg else sg` THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  REWRITE_TAC[iterated_partial; MAP] THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h
      (\q. sg % ((iterated_partial (MAP ns_pfrad_sw t) (W:real^(3,2)finite_sum->real^N)) o ns_pfrad_Ri) q) p` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `S:real^(3,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(iterated_partial (MAP ns_pfrad_sw t) (W:real^(3,2)finite_sum->real^N))
                  differentiable (at (ns_pfrad_Ri p))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `S:real^(3,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((iterated_partial (MAP ns_pfrad_sw t) (W:real^(3,2)finite_sum->real^N)) o ns_pfrad_Ri)
                  differentiable (at p)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN REWRITE_TAC[NS_PF_RADIAL_R_FACTS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CMUL; ETA_AX] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_PD_RI] THEN REWRITE_TAC[ns_pfrad_sw] THEN
  ASM_CASES_TAC `h = 4` THEN ASM_REWRITE_TAC[ARITH] THEN
  ASM_CASES_TAC `h = 5` THEN ASM_REWRITE_TAC[ARITH] THEN
  REWRITE_TAC[VECTOR_MUL_RNEG; VECTOR_MUL_LNEG]);;

let NS_PF_RADIAL_ITER_R = prove
 (`!l (W:real^(3,2)finite_sum->real^N) S.
     open S /\ (!p. p IN S ==> ns_pfrad_R p IN S) /\ smooth_map_on S W /\
     ALL (\i. 1 <= i /\ i <= 5) l
     ==> ?sg. (sg = &1 \/ sg = --(&1)) /\
              !p. p IN S ==> iterated_partial l (W o ns_pfrad_R) p =
                             sg % iterated_partial (MAP ns_pfrad_sw l) W (ns_pfrad_R p)`,
  LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `&1` THEN
    REWRITE_TAC[iterated_partial; MAP; VECTOR_MUL_LID; o_THM];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`W:real^(3,2)finite_sum->real^N`; `S:real^(3,2)finite_sum->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `sg:real` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `smooth_map_on S (iterated_partial (MAP ns_pfrad_sw t) (W:real^(3,2)finite_sum->real^N))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]; ALL_TAC] THEN
  EXISTS_TAC `if h = 4 then --sg else sg` THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  REWRITE_TAC[iterated_partial; MAP] THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h
      (\q. sg % ((iterated_partial (MAP ns_pfrad_sw t) (W:real^(3,2)finite_sum->real^N)) o ns_pfrad_R) q) p` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `S:real^(3,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(iterated_partial (MAP ns_pfrad_sw t) (W:real^(3,2)finite_sum->real^N))
                  differentiable (at (ns_pfrad_R p))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `S:real^(3,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((iterated_partial (MAP ns_pfrad_sw t) (W:real^(3,2)finite_sum->real^N)) o ns_pfrad_R)
                  differentiable (at p)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN REWRITE_TAC[NS_PF_RADIAL_R_FACTS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CMUL; ETA_AX] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_PD_ROT] THEN REWRITE_TAC[ns_pfrad_sw] THEN
  ASM_CASES_TAC `h = 4` THEN ASM_REWRITE_TAC[ARITH] THEN
  ASM_CASES_TAC `h = 5` THEN ASM_REWRITE_TAC[ARITH] THEN
  REWRITE_TAC[VECTOR_MUL_RNEG; VECTOR_MUL_LNEG]);;

(* Torus means are invariant under the quarter turns (three shears).        *)
let NS_PF_RADIAL_TORUS_RHO = prove
 (`!(Fu:real^2->real^N).
     Fu continuous_on (:real^2) /\ (!y a. ns_zvec a ==> Fu(y + a) = Fu y)
     ==> (\y. Fu(ns_pfrad_rho y)) continuous_on (:real^2) /\
         (!y a. ns_zvec a ==> Fu(ns_pfrad_rho(y + a)) = Fu(ns_pfrad_rho y)) /\
         integral (interval[vec 0,vec 1]) (\y. Fu(ns_pfrad_rho y)) =
         integral (interval[vec 0,vec 1]) Fu`,
  GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `f1 = \y:real^2. (Fu:real^2->real^N)(vector[y$1; &1 * y$2 + --(&1) * y$1])` THEN
  MP_TAC(ISPECL [`Fu:real^2->real^N`; `f1:real^2->real^N`; `1`; `--(&1)`] NS_PF_TORUS_SHEAR2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGER_CLOSED; ARITH_EQ] THEN EXPAND_TAC "f1" THEN REWRITE_TAC[];
    STRIP_TAC] THEN
  ABBREV_TAC `f2 = \y:real^2. (f1:real^2->real^N)(vector[&1 * y$1 + &1 * y$2; y$2])` THEN
  MP_TAC(ISPECL [`f1:real^2->real^N`; `f2:real^2->real^N`; `1`; `&1`] NS_PF_TORUS_SHEAR1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGER_CLOSED; ARITH_EQ] THEN EXPAND_TAC "f2" THEN REWRITE_TAC[];
    STRIP_TAC] THEN
  ABBREV_TAC `f3 = \y:real^2. (f2:real^2->real^N)(vector[y$1; &1 * y$2 + --(&1) * y$1])` THEN
  MP_TAC(ISPECL [`f2:real^2->real^N`; `f3:real^2->real^N`; `1`; `--(&1)`] NS_PF_TORUS_SHEAR2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGER_CLOSED; ARITH_EQ] THEN EXPAND_TAC "f3" THEN REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `(\y:real^2. (Fu:real^2->real^N)(ns_pfrad_rho y)) = f3` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["f3"; "f2"; "f1"] THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[ns_pfrad_rho; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(GEN_REWRITE_RULE I [FUN_EQ_THM]
    (ASSUME `(\y:real^2. (Fu:real^2->real^N)(ns_pfrad_rho y)) = f3`))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[]);;

let NS_PF_RADIAL_TORUS_RHOI = prove
 (`!(Fu:real^2->real^N).
     Fu continuous_on (:real^2) /\ (!y a. ns_zvec a ==> Fu(y + a) = Fu y)
     ==> integral (interval[vec 0,vec 1]) (\y. Fu(ns_pfrad_rhoi y)) =
         integral (interval[vec 0,vec 1]) Fu`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!y. ns_pfrad_rhoi y = ns_pfrad_rho(ns_pfrad_rho(ns_pfrad_rho y))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pfrad_rho; ns_pfrad_rhoi; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `Fu:real^2->real^N` NS_PF_RADIAL_TORUS_RHO) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `\y:real^2. (Fu:real^2->real^N)(ns_pfrad_rho y)` NS_PF_RADIAL_TORUS_RHO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
  MP_TAC(ISPEC `\y:real^2. (Fu:real^2->real^N)(ns_pfrad_rho(ns_pfrad_rho y))` NS_PF_RADIAL_TORUS_RHO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN ASM_REWRITE_TAC[]);;

(* The inverse of L = v_r.d_H, through the quarter turn and ns_tinv.        *)
let ns_pfrad_rinv = new_definition
 `ns_pfrad_rinv (F0:real^(3,2)finite_sum->real^N) = ns_tinv (F0 o ns_pfrad_R) o ns_pfrad_Ri`;;

let NS_PF_RADIAL_OPEN_FSTSET = prove
 (`!U:real^3->bool. open U ==> open {q:real^(3,2)finite_sum | fstcart q IN U}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

let NS_PF_RADIAL_YMEAN_R = prove
 (`!(F0:real^(3,2)finite_sum->real^N) x.
     (\y. F0(pastecart x y)) continuous_on (:real^2) /\ ns_zper F0
     ==> ns_ymean (F0 o ns_pfrad_R) x = ns_ymean F0 x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_ymean; o_THM; ns_pfrad_R; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  MP_TAC(ISPEC `\y:real^2. (F0:real^(3,2)finite_sum->real^N)(pastecart x y)` NS_PF_RADIAL_TORUS_RHO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ns_zper (F0:real^(3,2)finite_sum->real^N)` THEN REWRITE_TAC[ns_zper; ns_tshift] THEN
    DISCH_THEN(MP_TAC o SPECL [`pastecart (x:real^3) (y:real^2)`; `a:real^2`]) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    SIMP_TAC[]]);;

let NS_PF_RADIAL_RINV_LOCAL = prove
 (`!(U:real^3->bool) (F0:real^(3,2)finite_sum->real^N).
     open U /\ smooth_map_on {q | fstcart q IN U} F0 /\ ns_zper F0 /\
     (!x. x IN U ==> ns_ymean F0 x = vec 0)
     ==> smooth_map_on {q | fstcart q IN U} (ns_pfrad_rinv F0) /\
         (!q a. fstcart q IN U /\ ns_zvec a
                ==> ns_pfrad_rinv F0 (ns_tshift a q) = ns_pfrad_rinv F0 q) /\
         (!q. fstcart q IN U ==> ns_tdir ns_vr (ns_pfrad_rinv F0) q = F0 q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = {q:real^(3,2)finite_sum | fstcart q IN U}` THEN
  SUBGOAL_THEN `open (S:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_FSTSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!q:real^(3,2)finite_sum. (ns_pfrad_R q IN S <=> q IN S) /\ (ns_pfrad_Ri q IN S <=> q IN S)`
    ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; NS_PF_RADIAL_R_FACTS]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S ((F0:real^(3,2)finite_sum->real^N) o ns_pfrad_R)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `S:real^(3,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_LINEAR_SMOOTH THEN ASM_REWRITE_TAC[NS_PF_RADIAL_R_FACTS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_zper((F0:real^(3,2)finite_sum->real^N) o ns_pfrad_R)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_zper (F0:real^(3,2)finite_sum->real^N)` THEN
    REWRITE_TAC[ns_zper; o_THM; NS_PF_RADIAL_R_FACTS] THEN
    MESON_TAC[NS_PF_RADIAL_RHO_FACTS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN U ==> ns_ymean ((F0:real^(3,2)finite_sum->real^N) o ns_pfrad_R) x = vec 0`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NS_PF_RADIAL_YMEAN_R o lhand o snd) THEN
    ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\y:real^2. (F0:real^(3,2)finite_sum->real^N)(pastecart x y)) =
                  F0 o (\y. pastecart x y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN SIMP_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `S:real^(3,2)finite_sum->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS] THEN EXPAND_TAC "S" THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`U:real^3->bool`; `(F0:real^(3,2)finite_sum->real^N) o ns_pfrad_R`]
    NS_PF_MEANFIX_TINV_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pfrad_rinv] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `S:real^(3,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_LINEAR_SMOOTH THEN ASM_REWRITE_TAC[NS_PF_RADIAL_R_FACTS]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM; NS_PF_RADIAL_R_FACTS] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `ns_tshift`)) (concl th))) THEN
    ASM_REWRITE_TAC[NS_PF_RADIAL_R_FACTS] THEN ASM_MESON_TAC[NS_PF_RADIAL_RHO_FACTS];
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ns_tinv ((F0:real^(3,2)finite_sum->real^N) o ns_pfrad_R)) differentiable
                    (at (ns_pfrad_Ri q))` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `S:real^(3,2)finite_sum->bool` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM; NS_PF_RADIAL_R_FACTS];
      ALL_TAC] THEN
    REWRITE_TAC[ns_tdir] THEN ASM_SIMP_TAC[NS_PF_RADIAL_PD_RI; ARITH] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ns_pfrad_Ri q` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `ns_tdir:real^2->(real^(3,2)finite_sum->real^N)->real^(3,2)finite_sum->real^N`)) (concl th))) THEN
    ASM_REWRITE_TAC[NS_PF_RADIAL_R_FACTS; ns_tdir; o_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ns_vt; ns_vr; VECTOR_2] THEN VECTOR_ARITH_TAC]);;

let NS_PF_RADIAL_RINV_BOUND = prove
 (`!l. ALL (\i. 1 <= i /\ i <= 5) l
      ==> ?C. &0 <= C /\
              !(U:real^3->bool) (F0:real^(3,2)finite_sum->real^N) B p.
                open U /\ smooth_map_on {q | fstcart q IN U} F0 /\ ns_zper F0 /\
                (!x. x IN U ==> ns_ymean F0 x = vec 0) /\ fstcart p IN U /\
                (!l' q. ALL (\i. 1 <= i /\ i <= 5) l' /\ LENGTH l' <= LENGTH l + 4 /\
                        fstcart q = fstcart p
                        ==> norm(iterated_partial l' F0 q) <= B)
                ==> norm(iterated_partial l (ns_pfrad_rinv F0) p) <= C * B`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `MAP ns_pfrad_sw l` NS_PF_MEANFIX_TINV_LOCAL_BOUND) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_SW_RANGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tb"))) THEN
  EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`U:real^3->bool`; `F0:real^(3,2)finite_sum->real^N`; `B:real`;
                       `p:real^(3,2)finite_sum`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd")))))) THEN
  ABBREV_TAC `S = {q:real^(3,2)finite_sum | fstcart q IN U}` THEN
  SUBGOAL_THEN `open (S:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_FSTSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!q:real^(3,2)finite_sum. (ns_pfrad_R q IN S <=> q IN S) /\ (ns_pfrad_Ri q IN S <=> q IN S)`
    ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; NS_PF_RADIAL_R_FACTS]; ALL_TAC] THEN
  SUBGOAL_THEN `!q:real^(3,2)finite_sum. q IN S <=> fstcart q IN U` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S ((F0:real^(3,2)finite_sum->real^N) o ns_pfrad_R)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `S:real^(3,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_LINEAR_SMOOTH THEN ASM_REWRITE_TAC[NS_PF_RADIAL_R_FACTS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_zper((F0:real^(3,2)finite_sum->real^N) o ns_pfrad_R)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_zper (F0:real^(3,2)finite_sum->real^N)` THEN
    REWRITE_TAC[ns_zper; o_THM; NS_PF_RADIAL_R_FACTS] THEN
    MESON_TAC[NS_PF_RADIAL_RHO_FACTS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN U ==> ns_ymean ((F0:real^(3,2)finite_sum->real^N) o ns_pfrad_R) x = vec 0`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NS_PF_RADIAL_YMEAN_R o lhand o snd) THEN
    ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\y:real^2. (F0:real^(3,2)finite_sum->real^N)(pastecart x y)) =
                  F0 o (\y. pastecart x y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN SIMP_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `S:real^(3,2)finite_sum->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS] THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FSTCART_PASTECART]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`U:real^3->bool`; `(F0:real^(3,2)finite_sum->real^N) o ns_pfrad_R`]
    NS_PF_MEANFIX_TINV_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on S (ns_tinv ((F0:real^(3,2)finite_sum->real^N) o ns_pfrad_R))` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `ns_tinv ((F0:real^(3,2)finite_sum->real^N) o ns_pfrad_R)`;
                 `S:real^(3,2)finite_sum->bool`] NS_PF_RADIAL_ITER_RI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:real` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[ns_pfrad_rinv] THEN ASM_SIMP_TAC[NORM_MUL] THEN
  SUBGOAL_THEN `abs sg = &1` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_MUL_LID]] THEN
  USE_THEN "tb" MATCH_MP_TAC THEN
  EXISTS_TAC `U:real^3->bool` THEN
  ASM_REWRITE_TAC[NS_PF_RADIAL_R_FACTS] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `q:real^(3,2)finite_sum`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`MAP ns_pfrad_sw l`; `j:num`] NS_PF_MEANFIX_ALL_REPLICATE4) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_SW_RANGE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`APPEND (REPLICATE 4 (j + 3)) (MAP ns_pfrad_sw l)`;
                 `F0:real^(3,2)finite_sum->real^N`; `S:real^(3,2)finite_sum->bool`]
    NS_PF_RADIAL_ITER_R) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg':real` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `fstcart(q:real^(3,2)finite_sum) IN U` ASSUME_TAC THENL
   [UNDISCH_TAC `fstcart(q:real^(3,2)finite_sum) = fstcart(p:real^(3,2)finite_sum)` THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `fstcart(q:real^(3,2)finite_sum) IN U`)]) o
    check (fun th -> is_forall(concl th) && is_imp(snd(strip_forall(concl th))) &&
                     can (find_term (fun t -> t = `ns_pfrad_R`)) (concl th) &&
                     can (find_term (fun t -> t = `F0:real^(3,2)finite_sum->real^N`)) (concl th))) THEN
  REWRITE_TAC[NORM_MUL] THEN
  SUBGOAL_THEN `abs sg' = &1` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_MUL_LID]] THEN
  USE_THEN "bd" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_SW_RANGE; NS_PF_RADIAL_R_FACTS] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[NS_PF_RADIAL_R_FACTS]; ALL_TAC] THEN
  MP_TAC(SPEC `APPEND (REPLICATE 4 (j + 3)) (MAP ns_pfrad_sw l)` NS_PF_RADIAL_SW_RANGE) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `l:num list` NS_PF_RADIAL_SW_RANGE) THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC);;

print_string "NS_PF_RADIAL_F17B_LOADED\n";;

print_string "NS_PF_RADIAL_F17A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f18: flatness of the cutoff remainder (clause 4 of Lemma 8.2).   *)
(* Iterated integration by parts along the radial phase path: for a source   *)
(* G with zero integrated torus mean, J G = -(1/M) J(K L^(-1) G0) with       *)
(* G0 = G - <G>_Y and L^(-1) the inverse of v_r.d_H; M^(-1) <= C eps^kappa S. *)
(* ========================================================================= *)

(* The generic induction OP_WB, relative to a class Q of source families    *)
(* closed under the slow and torus partials and under K.                     *)
let NS_PF_RADIAL_OP_WB_Q = prove
 (`!(c:ns69ctx) n0 alpha (Sreg:num->real^(3,2)finite_sum->bool)
    (Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1)
    (Q:(num->real^(3,2)finite_sum->real^1)->bool).
     ns69_fixed c /\ 1 <= n0 /\
     (!g. Q g ==> (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (g n))) /\
     (!g i. Q g /\ 2 <= i /\ i <= 5 ==> Q (\n. partial_derivative i (g n))) /\
     (!g. Q g ==> Q (\n. ns_pfrad_K (ns69_h c) (g n))) /\
     (!n. Sreg n SUBSET (if n0 <= n then ns_cshell c else {})) /\
     (!g n. ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) g
            ==> smooth_map_on (ns_ldom (ns69_h c)) (Op g n)) /\
     (!g n p i. ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) g /\ p IN ns_ldom (ns69_h c) /\
                2 <= i /\ i <= 5
                ==> partial_derivative i (Op g n) p = Op (partial_derivative i g) n p) /\
     (!g n p. ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) g /\ p IN ns_ldom (ns69_h c)
              ==> partial_derivative 1 (Op g n) p =
                  (ns_dr (ns69_h c) * (fstcart p)$1 rpow (ns_dr (ns69_h c) - &1)) %
                  Op (ns_pfrad_K (ns69_h c) g) n p) /\
     (!g. Q g
          ==> ?C b. !n p. p IN Sreg n
                          ==> norm(Op (g n) n p) <=
                              C * ns_beps (ns69_h c) n rpow alpha * (ns_bS n * ns_shelld c p) pow b *
                              ns_shellw c p)
     ==> !g. Q g
             ==> ns_wbound Sreg (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n. ns_shellw c) alpha
                           (\n. Op (g n) n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "qreg") (CONJUNCTS_THEN2 (LABEL_TAC "qpd") (CONJUNCTS_THEN2 (LABEL_TAC "qK")
   (CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (LABEL_TAC "sm") (CONJUNCTS_THEN2 (LABEL_TAC "pdi")
   (CONJUNCTS_THEN2 (LABEL_TAC "pd1") (LABEL_TAC "base")))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_RADIAL_MDOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dom") (LABEL_TAC "eps")))) THEN
  SUBGOAL_THEN `!n (p:real^(3,2)finite_sum). p IN (Sreg:num->real^(3,2)finite_sum->bool) n
                      ==> n0 <= n /\ p IN ns_cshell c /\ p IN ns_ldom (ns69_h c) /\
                          &1 <= ns_bS n * ns_shelld c p /\ &0 <= ns_shellw c p /\
                          min (&1) (ns69_Xa c / &2) < fstcart p$1 /\
                          fstcart p$1 < &8 * ns69_Xb c + &1`
  (LABEL_TAC "reg") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_REG THEN
    EXISTS_TAC `Sreg:num->real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m (g:num->real^(3,2)finite_sum->real^1).
          (Q:(num->real^(3,2)finite_sum->real^1)->bool) g
          ==> ?C b. &0 <= C /\
                    !l n p. ALL (\i. 1 <= i /\ i <= 5) l /\ LENGTH l <= m /\
                            p IN (Sreg:num->real^(3,2)finite_sum->bool) n
                            ==> norm(iterated_partial l
                                  ((Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1)
                                   (g n) n) p) <=
                                C * ns_beps (ns69_h c) n rpow alpha *
                                (ns_bS n * ns_shelld c p) pow b * ns_shellw c p`
  ASSUME_TAC THENL
   [ALL_TAC;
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_WB_OF_UNIFORM THEN
    REWRITE_TAC[NS_PF_RADIAL_DIM5] THEN X_GEN_TAC `m:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `g:num->real^(3,2)finite_sum->real^1`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `g:num->real^(3,2)finite_sum->real^1` THEN STRIP_TAC THEN
    USE_THEN "base" (MP_TAC o SPEC `g:num->real^(3,2)finite_sum->real^1`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
    MAP_EVERY EXISTS_TAC [`max C (&0)`; `b:num`] THEN
    REWRITE_TAC[REAL_ARITH `&0 <= max C (&0)`; LE; LENGTH_EQ_NIL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[iterated_partial] THEN
    MATCH_MP_TAC NS_PF_RADIAL_WB_ARITH THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN
    USE_THEN "reg" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
    ASM_SIMP_TAC[LE_REFL; REAL_ARITH `C <= max C (&0) /\ &0 <= max C (&0)`] THEN
    USE_THEN "eps" (MP_TAC o SPEC `n:num`) THEN MESON_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "IH") THEN
  X_GEN_TAC `g:num->real^(3,2)finite_sum->real^1` THEN DISCH_TAC THEN
  USE_THEN "qreg" (MP_TAC o C MATCH_MP
    (ASSUME `(Q:(num->real^(3,2)finite_sum->real^1)->bool) g`)) THEN
  DISCH_THEN(LABEL_TAC "adm") THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* the order-m bounds for g, its slow and torus partials, and K g *)
  USE_THEN "IH" (MP_TAC o SPEC `g:num->real^(3,2)finite_sum->real^1`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `b0:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!i. 2 <= i /\ i <= 5
        ==> ?C b. &0 <= C /\
                  !l n p. ALL (\i. 1 <= i /\ i <= 5) l /\ LENGTH l <= m /\
                          p IN (Sreg:num->real^(3,2)finite_sum->bool) n
                          ==> norm(iterated_partial l
                                ((Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1)
                                 (partial_derivative i ((g:num->real^(3,2)finite_sum->real^1) n)) n) p) <=
                              C * ns_beps (ns69_h c) n rpow alpha *
                              (ns_bS n * ns_shelld c p) pow b * ns_shellw c p`
  (LABEL_TAC "IHi") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "IH" (MP_TAC o SPEC `\n. partial_derivative i ((g:num->real^(3,2)finite_sum->real^1) n)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "qpd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "IH" (MP_TAC o SPEC `\n. ns_pfrad_K (ns69_h c) ((g:num->real^(3,2)finite_sum->real^1) n)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "qK" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `CK:real` (X_CHOOSE_THEN `bK:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "IHi" (MP_TAC o SPEC `2`) THEN REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `b2:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "IHi" (MP_TAC o SPEC `3`) THEN REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` (X_CHOOSE_THEN `b3:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "IHi" (MP_TAC o SPEC `4`) THEN REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `C4:real` (X_CHOOSE_THEN `b4:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "IHi" (MP_TAC o SPEC `5`) THEN REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `C5:real` (X_CHOOSE_THEN `b5:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`ns_dr(ns69_h c) - &1`; `ns_dr(ns69_h c)`; `min (&1) (ns69_Xa c / &2)`;
                `&8 * ns69_Xb c + &1`; `m:num`] NS_PF_RADIAL_RCOEFF_JETS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`C0 + C2 + C3 + C4 + C5 + &2 pow m * &1 * J * CK`;
                        `(b0:num) + b2 + b3 + b4 + b5 + bK`] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  USE_THEN "reg" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) n rpow alpha` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN USE_THEN "eps" (MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 pow m * &1 * J * CK` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(l:num list) <= m` THENL
   [MATCH_MP_TAC (SPECL [`C0:real`; `b0:num`] NS_PF_RADIAL_WB_ARITH2) THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:num list` NS_JET_LIST_CASES_SNOC) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `l':num list` (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC))) THENL
   [UNDISCH_TAC `~(LENGTH([]:num list) <= m)` THEN REWRITE_TAC[LENGTH; LE_0]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH]) THEN
  SUBGOAL_THEN `ALL (\i. 1 <= i /\ i <= 5) l' /\ 1 <= i /\ i <= 5 /\ LENGTH(l':num list) = m`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC ORELSE ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_JET_ITERATED_PARTIAL_SNOC] THEN
  ASM_CASES_TAC `i = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `iterated_partial l' (partial_derivative 1
        ((Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1)
         ((g:num->real^(3,2)finite_sum->real^1) n) n)) p =
      iterated_partial l'
        (\q. drop(lift(ns_dr (ns69_h c) * fstcart q$1 rpow (ns_dr (ns69_h c) - &1))) %
             Op (ns_pfrad_K (ns69_h c) (g n)) n q) p`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN REPEAT STRIP_TAC THEN
      USE_THEN "pd1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "adm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:num`; `\(a:real^1) (v:real^1). drop a % v`; `&1`; `ns_ldom (ns69_h c)`;
                   `p:real^(3,2)finite_sum`] NS_PF_RADIAL_LEIBNIZ_AT) THEN
    ASM_REWRITE_TAC[NS_PF_RADIAL_BILINEAR_SMUL; NS_PF_RADIAL_NORM_SMUL; REAL_POS] THEN
    DISCH_THEN(MP_TAC o ISPECL
     [`\q:real^(3,2)finite_sum. lift(ns_dr (ns69_h c) * fstcart q$1 rpow (ns_dr (ns69_h c) - &1))`;
      `(Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1)
       (ns_pfrad_K (ns69_h c) ((g:num->real^(3,2)finite_sum->real^1) n)) n`;
      `J:real`;
      `CK * ns_beps (ns69_h c) n rpow alpha * (ns_bS n * ns_shelld c p) pow bK * ns_shellw c p`]) THEN
    REWRITE_TAC[NS_PF_RADIAL_DIM5] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_SMOOTH_RPOW_R THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[NS_PF_RADIAL_LDOM_QS];
        USE_THEN "sm" MATCH_MP_TAC THEN
        MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `(g:num->real^(3,2)finite_sum->real^1) n`]
          NS_PF_RADIAL_K_ADM) THEN ASM_SIMP_TAC[] THEN
        DISCH_THEN MATCH_MP_TAC THEN USE_THEN "adm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `l':num list`) THEN ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    MATCH_MP_TAC (SPECL [`&2 pow m * &1 * J * CK`; `bK:num`] NS_PF_RADIAL_WB_ARITH2) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH `x <= y ==> y = z ==> x <= z`)) THEN
      REWRITE_TAC[REAL_MUL_AC];
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial l' (partial_derivative i
        ((Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1)
         ((g:num->real^(3,2)finite_sum->real^1) n) n)) p =
    iterated_partial l' (Op (partial_derivative i (g n)) n) p`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "pdi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "adm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Ci bi. Ci <= C0 + C2 + C3 + C4 + C5 + &2 pow m * &1 * J * CK /\
            bi <= b0 + b2 + b3 + b4 + b5 + bK /\
            !l n p. ALL (\i. 1 <= i /\ i <= 5) l /\ LENGTH l <= m /\
                    p IN (Sreg:num->real^(3,2)finite_sum->bool) n
                    ==> norm(iterated_partial l
                          ((Op:(real^(3,2)finite_sum->real^1)->num->real^(3,2)finite_sum->real^1)
                           (partial_derivative i ((g:num->real^(3,2)finite_sum->real^1) n)) n) p) <=
                        Ci * ns_beps (ns69_h c) n rpow alpha *
                        (ns_bS n * ns_shelld c p) pow bi * ns_shellw c p`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `i = 2 \/ i = 3 \/ i = 4 \/ i = 5` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
     [MAP_EVERY EXISTS_TAC [`C2:real`; `b2:num`];
      MAP_EVERY EXISTS_TAC [`C3:real`; `b3:num`];
      MAP_EVERY EXISTS_TAC [`C4:real`; `b4:num`];
      MAP_EVERY EXISTS_TAC [`C5:real`; `b5:num`]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC (SPECL [`Ci:real`; `bi:num`] NS_PF_RADIAL_WB_ARITH2) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL];
    ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Zero integrated torus means: J of a torus-independent field, and the      *)
(* closure of the zero-moment condition under the partials and K.            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_RJ_YINDEP = prove
 (`!h n (w:real^(3,2)finite_sum->real^1) p.
     p IN ns_ldom h /\ (!q a. q IN ns_ldom h ==> w(ns_tshift a q) = w q)
     ==> ns_rJ h n w p = ns_rmom 0 w (ns_zt p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rJ; ns_rmom; ns_zt; VECTOR_2; real_pow; REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC NS_PF_RADIAL_LINE_YMEAN THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_FIBRE_SMOOTH = prove
 (`!h (G:real^(3,2)finite_sum->real^N) x.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) G /\ x IN ns_cdom h
     ==> smooth_map_on (:real^2) (\y. G(pastecart x y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y:real^2. (G:real^(3,2)finite_sum->real^N)(pastecart x y)) = G o (\y. pastecart x y)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_ldom h` THEN
  ASM_SIMP_TAC[OPEN_UNIV; NS_PF_RADIAL_OPEN_LDOM] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART];
    MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
    REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_ID]]);;

(* The torus mean of a torus derivative vanishes.                           *)
let NS_PF_RADIAL_YMEAN_PD_TORUS = prove
 (`!h (G:real^(3,2)finite_sum->real^N) x j.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) G /\ ns_zper G /\ x IN ns_cdom h /\
     1 <= j /\ j <= 2
     ==> ns_ymean (partial_derivative (j + 3) G) x = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `G:real^(3,2)finite_sum->real^N`; `x:real^3`] NS_PF_RADIAL_FIBRE_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[ns_ymean] THEN
  TRANS_TAC EQ_TRANS
   `integral (interval[vec 0,vec 1])
      (partial_derivative j (\y:real^2. (G:real^(3,2)finite_sum->real^N)(pastecart x y)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:real^(3,2)finite_sum->real^N`; `x:real^3`; `y:real^2`] NS_TI_PD_SLOT) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN
      ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
      ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART];
      DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT1) THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC NS_TI_INTEGRAL_PARTIAL_PER THEN
    CONJ_TAC THENL [ASM_MESON_TAC[smooth_map_on]; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    REWRITE_TAC[ns_ti_per] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ns_zper (G:real^(3,2)finite_sum->real^N)` THEN REWRITE_TAC[ns_zper; ns_tshift] THEN
    DISCH_THEN(MP_TAC o SPECL [`pastecart (x:real^3) (y:real^2)`; `a:real^2`]) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART]]);;

(* The torus mean as a lifted field is admissible and torus independent.    *)
let NS_PF_RADIAL_YFST_ADM = prove
 (`!h Xa Xb (G:real^(3,2)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb G
     ==> ns_pfrad_adm h Xa Xb (\q. ns_ymean G (fstcart q)) /\
         (!q a. (\q. ns_ymean G (fstcart q)) (ns_tshift a q) = (\q. ns_ymean G (fstcart q)) q) /\
         (!x. ns_ymean (\q. ns_ymean G (fstcart q)) x = ns_ymean G x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_RADIAL_FST_TSHIFT] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_MEANFIX_YMEAN_FST_SMOOTH THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[ns_ymean] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `integral (interval[vec 0:real^2,vec 1]) (\y:real^2. vec 0:real^1)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[INTEGRAL_0]] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `~((q:real^(3,2)finite_sum) IN ns_shell h Xa Xb)` THEN
    UNDISCH_TAC `(q:real^(3,2)finite_sum) IN ns_ldom h` THEN
    REWRITE_TAC[ns_ldom; ns_shell; IN_ELIM_THM; FSTCART_PASTECART] THEN CONV_TAC TAUT;
    X_GEN_TAC `x:real^3` THEN
    MP_TAC(ISPECL [`\q:real^(3,2)finite_sum. ns_ymean (G:real^(3,2)finite_sum->real^1) (fstcart q)`;
                   `x:real^3`; `vec 0:real^2`] NS_PF_RADIAL_YMEAN_CONST) THEN
    REWRITE_TAC[FSTCART_PASTECART]]);;

(* rmom 0 G at (Z,T) is J of the torus mean.                                *)
let NS_PF_RADIAL_RMOM_J = prove
 (`!h n Xa Xb (G:real^(3,2)finite_sum->real^1) p.
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb G /\ p IN ns_ldom h
     ==> ns_rmom 0 G (ns_zt p) = ns_rJ h n (\q. ns_ymean G (fstcart q)) p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `G:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_YFST_ADM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `\q:real^(3,2)finite_sum. ns_ymean (G:real^(3,2)finite_sum->real^1) (fstcart q)`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RJ_YINDEP) THEN
  REWRITE_TAC[NS_PF_RADIAL_FST_TSHIFT] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_rmom] THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_ZTDOM_POINT = prove
 (`!h (y:real^2). y IN ns_ztdom h
     ==> pastecart (vector[&1; y$1; y$2]:real^3) (vec 0:real^2) IN ns_ldom h /\
         ns_zt (pastecart (vector[&1; y$1; y$2]:real^3) (vec 0:real^2)) = y`,
  REWRITE_TAC[ns_ztdom; ns_ldom; ns_cdom; ns_qs; ns_zt; IN_ELIM_THM; FSTCART_PASTECART; VECTOR_3] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [REAL_ARITH_TAC;
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]]);;

(* Slow partials of the torus mean.                                         *)
let NS_PF_RADIAL_PD_YFST = prove
 (`!h (G:real^(3,2)finite_sum->real^N) i p.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) G /\ 1 <= i /\ i <= 3 /\ p IN ns_ldom h
     ==> partial_derivative i (\q. ns_ymean G (fstcart q)) p =
         ns_ymean (partial_derivative i G) (fstcart p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_cdom h`; `G:real^(3,2)finite_sum->real^N`] NS_PF_MEANFIX_YMEAN_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM] THEN
    SUBGOAL_THEN `{q:real^(3,2)finite_sum | fstcart q IN ns_cdom h} = ns_ldom h`
      (fun th -> ASM_REWRITE_TAC[th]) THEN REWRITE_TAC[ns_ldom];
    STRIP_TAC] THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_cdom h` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom h` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_ymean (G:real^(3,2)finite_sum->real^N)`; `i:num`; `p:real^(3,2)finite_sum`]
    NS_PF_RADIAL_PD_FSTCART) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_cdom h` THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* Slow partials preserve the zero integrated mean.                          *)
let NS_PF_RADIAL_PD_MOM = prove
 (`!h Xa Xb (G:real^(3,2)finite_sum->real^1) i.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb G /\ (i = 2 \/ i = 3) /\
     (!y. y IN ns_ztdom h ==> ns_rmom 0 G y = &0)
     ==> !y. y IN ns_ztdom h ==> ns_rmom 0 (partial_derivative i G) y = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mom"))))))) THEN
  X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `2 <= i /\ i <= 5 /\ 1 <= i /\ i <= 3` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `y:real^2`] NS_PF_RADIAL_ZTDOM_POINT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p0 = pastecart (vector[&1; (y:real^2)$1; y$2]:real^3) (vec 0:real^2)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `G:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_YFST_ADM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q. q IN ns_ldom h
                    ==> lift(ns_rJ h 0 (\q. ns_ymean (G:real^(3,2)finite_sum->real^1) (fstcart q)) q) = vec 0`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
    MP_TAC(ISPECL [`h:real`; `0`; `Xa:real`; `Xb:real`; `G:real^(3,2)finite_sum->real^1`;
                   `q:real^(3,2)finite_sum`] NS_PF_RADIAL_RMOM_J) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "mom" MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_RADIAL_LDOM_ZTDOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative i (\q. lift(ns_rJ h 0 (\q. ns_ymean (G:real^(3,2)finite_sum->real^1) (fstcart q)) q)) p0 =
    vec 0` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `partial_derivative i (\q:real^(3,2)finite_sum. vec 0:real^1) p0` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `ns_ldom h` THEN
      ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM];
      REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `0`; `Xa:real`; `Xb:real`;
                 `\q:real^(3,2)finite_sum. ns_ymean (G:real^(3,2)finite_sum->real^1) (fstcart q)`]
    NS_PF_RADIAL_RJ_SMOOTH) THEN
  UNDISCH_TAC `ns_pfrad_adm h Xa Xb (\q:real^(3,2)finite_sum. ns_ymean (G:real^(3,2)finite_sum->real^1) (fstcart q))` THEN
  REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`p0:real^(3,2)finite_sum`; `i:num`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_rJ h 0 (partial_derivative i (\q. ns_ymean (G:real^(3,2)finite_sum->real^1) (fstcart q))) p0 =
    ns_rJ h 0 (\q. ns_ymean (partial_derivative i G) (fstcart q)) p0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_RJ_EQ THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC NS_PF_RADIAL_PD_YFST THEN EXISTS_TAC `h:real` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_RSHIFT_LDOM] THEN
    UNDISCH_TAC `ns_pfrad_adm h Xa Xb (G:real^(3,2)finite_sum->real^1)` THEN SIMP_TAC[ns_pfrad_adm];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `0`; `Xa:real`; `Xb:real`; `partial_derivative i (G:real^(3,2)finite_sum->real^1)`;
                 `p0:real^(3,2)finite_sum`] NS_PF_RADIAL_RMOM_J) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN MESON_TAC[]);;

(* Torus partials have zero torus mean, hence zero moments.                 *)
let NS_PF_RADIAL_PDT_MOM = prove
 (`!h Xa Xb (G:real^(3,2)finite_sum->real^1) i.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb G /\ ns_zper G /\
     (i = 4 \/ i = 5)
     ==> !y. y IN ns_ztdom h ==> ns_rmom 0 (partial_derivative i G) y = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `?j. 1 <= j /\ j <= 2 /\ i = j + 3`
    (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
   [EXISTS_TAC `i - 3` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `0`; `partial_derivative (j + 3) (G:real^(3,2)finite_sum->real^1)`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_AB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `j + 3`; `G:real^(3,2)finite_sum->real^1`]
      NS_PF_RADIAL_ADM_PARTIAL) THEN ASM_REWRITE_TAC[ns_pfrad_adm] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `real_integral (real_interval[min (&1) (Xa / &2),&8 * Xb + &1]) (\s. &0)` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `s:real` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `vector[s; (y:real^2)$1; y$2]:real^3 IN ns_cdom h` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:real^2) IN ns_ztdom h` THEN
    REWRITE_TAC[ns_ztdom; ns_cdom; ns_qs; IN_ELIM_THM; VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_ymean (partial_derivative (j + 3) (G:real^(3,2)finite_sum->real^1))
                         (vector[s; (y:real^2)$1; y$2]) = vec 0`
    (fun th -> REWRITE_TAC[th; DROP_VEC; REAL_MUL_RZERO]) THEN
  MATCH_MP_TAC NS_PF_RADIAL_YMEAN_PD_TORUS THEN EXISTS_TAC `h:real` THEN
  UNDISCH_TAC `ns_pfrad_adm h Xa Xb (G:real^(3,2)finite_sum->real^1)` THEN
  ASM_SIMP_TAC[ns_pfrad_adm]);;

let NS_PF_RADIAL_PSI_ZPER = prove
 (`!h (u:real^(3,2)finite_sum->real^N). ns_zper u ==> ns_zper (\q. drop(ns_pfrad_psi h q) % u q)`,
  REWRITE_TAC[ns_zper; ns_pfrad_psi; NS_PF_RADIAL_FST_TSHIFT] THEN SIMP_TAC[]);;

let NS_PF_RADIAL_K_ZPER = prove
 (`!h (u:real^(3,2)finite_sum->real^N). ns_zper u ==> ns_zper (ns_pfrad_K h u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfrad_K] THEN MATCH_MP_TAC NS_PF_RADIAL_ZPER_PARTIAL THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_PSI_ZPER]);;

(* K preserves (creates) the zero integrated mean.                           *)
let NS_PF_RADIAL_K_MOM = prove
 (`!h Xa Xb (u:real^(3,2)finite_sum->real^1).
     &0 < h /\ h < &1 / &100 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb u /\ ns_zper u
     ==> !y. y IN ns_ztdom h ==> ns_rmom 0 (ns_pfrad_K h u) y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `y:real^2`] NS_PF_RADIAL_ZTDOM_POINT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p0 = pastecart (vector[&1; (y:real^2)$1; y$2]:real^3) (vec 0:real^2)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `u:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_K_ADM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`;
                 `\q:real^(3,2)finite_sum. drop(ns_pfrad_psi h q) % (u:real^(3,2)finite_sum->real^1) q`]
    NS_PF_RADIAL_YFST_ADM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `v = \q:real^(3,2)finite_sum. ns_ymean (\q. drop(ns_pfrad_psi h q) % (u:real^(3,2)finite_sum->real^1) q)
                                            (fstcart q)` THEN
  SUBGOAL_THEN `ns_pfrad_adm h Xa Xb (v:real^(3,2)finite_sum->real^1) /\
                (!q a. v(ns_tshift a q) = v q)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[NS_PF_RADIAL_FST_TSHIFT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `0`; `Xa:real`; `Xb:real`; `ns_pfrad_K h (u:real^(3,2)finite_sum->real^1)`;
                 `p0:real^(3,2)finite_sum`] NS_PF_RADIAL_RMOM_J) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS `ns_rJ h 0 (ns_cop_r h 0 (v:real^(3,2)finite_sum->real^1)) p0` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC NS_PF_RADIAL_RJ_COPR THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC NS_PF_RADIAL_RJ_EQ THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  ABBREV_TAC `q = ns_rshift h 0 p0 s` THEN
  SUBGOAL_THEN `(q:real^(3,2)finite_sum) IN ns_ldom h` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC NS_PF_RADIAL_RSHIFT_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:real^(3,2)finite_sum->real^1) differentiable (at q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
    UNDISCH_TAC `ns_pfrad_adm h Xa Xb (v:real^(3,2)finite_sum->real^1)` THEN SIMP_TAC[ns_pfrad_adm];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cop_r; ns_tdir] THEN
  MP_TAC(ISPECL [`v:real^(3,2)finite_sum->real^1`; `q:real^(3,2)finite_sum`; `1`] NS_PF_MEANFIX_YINV_PD_ZERO) THEN
  MP_TAC(ISPECL [`v:real^(3,2)finite_sum->real^1`; `q:real^(3,2)finite_sum`; `2`] NS_PF_MEANFIX_YINV_PD_ZERO) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID] THEN
  EXPAND_TAC "v" THEN BETA_TAC THEN
  MP_TAC(ISPECL [`h:real`; `\q:real^(3,2)finite_sum. drop(ns_pfrad_psi h q) % (u:real^(3,2)finite_sum->real^1) q`;
                 `1`; `q:real^(3,2)finite_sum`] NS_PF_RADIAL_PD_YFST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH] THEN
    UNDISCH_TAC `ns_pfrad_adm h Xa Xb (\q:real^(3,2)finite_sum. drop(ns_pfrad_psi h q) % (u:real^(3,2)finite_sum->real^1) q)` THEN
    SIMP_TAC[ns_pfrad_adm];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ns_pfrad_K]);;

(* The class of admissible sources with zero integrated torus means.        *)
let ns_pfrad_fcls = new_definition
 `ns_pfrad_fcls (c:ns69ctx) n0 alpha (G:num->real^(3,2)finite_sum->real^1) <=>
    (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (G n) /\ ns_zper (G n) /\
                     (!y. y IN ns_ztdom (ns69_h c) ==> ns_rmom 0 (G n) y = &0)) /\
    ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
              (\n. ns_shelld c) (\n. ns_shellw c) alpha G`;;

let NS_PF_RADIAL_FCLS_PD = prove
 (`!(c:ns69ctx) n0 alpha (G:num->real^(3,2)finite_sum->real^1) i.
     ns69_fixed c /\ ns_pfrad_fcls c n0 alpha G /\ 2 <= i /\ i <= 5
     ==> ns_pfrad_fcls c n0 alpha (\n. partial_derivative i (G n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfrad_fcls] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`; `ns_beps (ns69_h c)`; `ns_bS`;
                   `\n:num. ns_shelld c`; `\n:num. ns_shellw c`; `alpha:real`;
                   `G:num->real^(3,2)finite_sum->real^1`; `i:num`] NS_PF_RADIAL_WB_PARTIAL) THEN
    ASM_REWRITE_TAC[NS_PF_RADIAL_DIM5] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`) o
    check (fun th -> is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_ADM_PARTIAL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RADIAL_ZPER_PARTIAL THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(i = 2 \/ i = 3) \/ (i = 4 \/ i = 5)` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
     [MATCH_MP_TAC NS_PF_RADIAL_PD_MOM THEN
      MAP_EVERY EXISTS_TAC [`ns69_Xa c`; `ns69_Xb c`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_PDT_MOM THEN
      MAP_EVERY EXISTS_TAC [`ns69_Xa c`; `ns69_Xb c`] THEN ASM_REWRITE_TAC[]]]);;

let NS_PF_RADIAL_FCLS_K = prove
 (`!(c:ns69ctx) n0 alpha (G:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns_pfrad_fcls c n0 alpha G
     ==> ns_pfrad_fcls c n0 alpha (\n. ns_pfrad_K (ns69_h c) (G n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfrad_fcls] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC NS_PF_RADIAL_K_WB THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`) o
    check (fun th -> is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `(G:num->real^(3,2)finite_sum->real^1) n`]
      NS_PF_RADIAL_K_ADM) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_RADIAL_K_ZPER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RADIAL_K_MOM THEN
    MAP_EVERY EXISTS_TAC [`ns69_Xa c`; `ns69_Xb c`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The mean-zero part G - <G>_Y and the inverse U of L on it.                *)
(* ------------------------------------------------------------------------- *)

let ns_pfrad_mz = new_definition
 `ns_pfrad_mz (G:real^(3,2)finite_sum->real^N) = \p. G p - ns_ymean G (fstcart p)`;;

let ns_pfrad_U = new_definition
 `ns_pfrad_U h (G:real^(3,2)finite_sum->real^N) =
    \p. if p IN ns_ldom h then ns_pfrad_rinv (ns_pfrad_mz G) p else vec 0`;;

let NS_PF_RADIAL_YMEAN_SUB = prove
 (`!(f:real^(3,2)finite_sum->real^N) g x.
     (\y. f(pastecart x y)) integrable_on interval[vec 0,vec 1] /\
     (\y. g(pastecart x y)) integrable_on interval[vec 0,vec 1]
     ==> ns_ymean (\p. f p - g p) x = ns_ymean f x - ns_ymean g x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN
  MATCH_MP_TAC INTEGRAL_SUB THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_FIBRE_INTEGRABLE = prove
 (`!h (Fq:real^(3,2)finite_sum->real^N) x.
     smooth_map_on (ns_ldom h) Fq /\ x IN ns_cdom h
     ==> (\y. Fq(pastecart x y)) integrable_on interval[vec 0,vec 1]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC NS_PF_MEANFIX_FIBRE_CONT THEN
  EXISTS_TAC `ns_cdom h` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{q:real^(3,2)finite_sum | fstcart q IN ns_cdom h} = ns_ldom h`
    (fun th -> ASM_REWRITE_TAC[th]) THEN REWRITE_TAC[ns_ldom]);;

let NS_PF_RADIAL_MZ = prove
 (`!h Xa Xb (G:real^(3,2)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb G /\ ns_zper G
     ==> ns_pfrad_adm h Xa Xb (ns_pfrad_mz G) /\ ns_zper (ns_pfrad_mz G) /\
         (!x. x IN ns_cdom h ==> ns_ymean (ns_pfrad_mz G) x = vec 0) /\
         (!p. G p = ns_pfrad_mz G p + ns_ymean G (fstcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `G:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_YFST_ADM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "mm"))) THEN
  SUBGOAL_THEN `ns_pfrad_mz (G:real^(3,2)finite_sum->real^1) =
                (\q. &1 % G q + --(&1) % (\q. ns_ymean G (fstcart q)) q)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pfrad_mz; FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_ADM_LINEAR THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ns_zper (G:real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_zper; ns_pfrad_mz; NS_PF_RADIAL_FST_TSHIFT] THEN SIMP_TAC[];
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN REWRITE_TAC[ns_pfrad_mz] THEN
    MP_TAC(ISPECL [`G:real^(3,2)finite_sum->real^1`;
                   `\q:real^(3,2)finite_sum. ns_ymean (G:real^(3,2)finite_sum->real^1) (fstcart q)`;
                   `x:real^3`] NS_PF_RADIAL_YMEAN_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `h:real` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ns_pfrad_adm];
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "mm" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[VECTOR_SUB_REFL];
    REWRITE_TAC[ns_pfrad_mz] THEN VECTOR_ARITH_TAC]);;

let NS_PF_RADIAL_LDOM_FSTSET = prove
 (`!h. {q:real^(3,2)finite_sum | fstcart q IN ns_cdom h} = ns_ldom h`,
  REWRITE_TAC[ns_ldom]);;

let NS_PF_RADIAL_U = prove
 (`!h Xa Xb (G:real^(3,2)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb G /\ ns_zper G
     ==> ns_pfrad_adm h Xa Xb (ns_pfrad_U h G) /\ ns_zper (ns_pfrad_U h G) /\
         (!p. p IN ns_ldom h ==> ns_tdir ns_vr (ns_pfrad_U h G) p = ns_pfrad_mz G p) /\
         (!l p. p IN ns_ldom h
                ==> iterated_partial l (ns_pfrad_U h G) p =
                    iterated_partial l (ns_pfrad_rinv (ns_pfrad_mz G)) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `G:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_MZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_cdom h`; `ns_pfrad_mz (G:real^(3,2)finite_sum->real^1)`] NS_PF_RADIAL_RINV_LOCAL) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM; NS_PF_RADIAL_LDOM_FSTSET] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ns_pfrad_adm]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "per") (LABEL_TAC "td"))) THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. q IN ns_ldom h
                    ==> ns_pfrad_rinv (ns_pfrad_mz (G:real^(3,2)finite_sum->real^1)) q = ns_pfrad_U h G q`
    (LABEL_TAC "eq") THENL [SIMP_TAC[ns_pfrad_U]; ALL_TAC] THEN
  SUBGOAL_THEN `!l p. p IN ns_ldom h
                ==> iterated_partial l (ns_pfrad_U h (G:real^(3,2)finite_sum->real^1)) p =
                    iterated_partial l (ns_pfrad_rinv (ns_pfrad_mz G)) p`
    (LABEL_TAC "it") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `ns_ldom h` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_pfrad_adm] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `ns_pfrad_rinv (ns_pfrad_mz (G:real^(3,2)finite_sum->real^1))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ns_pfrad_U; ns_pfrad_rinv; o_THM] THEN
    SUBGOAL_THEN `ns_pfrad_Ri q = pastecart (fstcart q) (ns_pfrad_rhoi(sndcart q))` SUBST1_TAC THENL
     [REWRITE_TAC[ns_pfrad_Ri]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ns_pfrad_mz (G:real^(3,2)finite_sum->real^1) o ns_pfrad_R`;
                   `fstcart(q:real^(3,2)finite_sum)`] NS_PF_MEANFIX_TINV_ZERO) THEN
    MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a ==> b) ==> c`) THEN CONJ_TAC THENL
     [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `y:real^2` THEN
    REWRITE_TAC[o_THM; ns_pfrad_R; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    UNDISCH_TAC `ns_pfrad_adm h Xa Xb (ns_pfrad_mz (G:real^(3,2)finite_sum->real^1))` THEN
    REWRITE_TAC[ns_pfrad_adm] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `~((q:real^(3,2)finite_sum) IN ns_shell h Xa Xb)` THEN
    UNDISCH_TAC `(q:real^(3,2)finite_sum) IN ns_ldom h` THEN
    REWRITE_TAC[ns_ldom; ns_shell; IN_ELIM_THM; FSTCART_PASTECART] THEN CONV_TAC TAUT;
    REWRITE_TAC[ns_zper] THEN MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN
    DISCH_TAC THEN REWRITE_TAC[ns_pfrad_U] THEN
    SUBGOAL_THEN `ns_tshift a (p:real^(3,2)finite_sum) IN ns_ldom h <=> p IN ns_ldom h` SUBST1_TAC THENL
     [REWRITE_TAC[ns_ldom; IN_ELIM_THM; NS_PF_RADIAL_FST_TSHIFT]; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "per" MATCH_MP_TAC THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom h` THEN
    ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `ns_tdir ns_vr (ns_pfrad_rinv (ns_pfrad_mz (G:real^(3,2)finite_sum->real^1))) p` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ns_tdir] THEN BINOP_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `ns_ldom h` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      USE_THEN "td" MATCH_MP_TAC THEN
      UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom h` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM]]]);;

(* One integration by parts along the radial phase path.                    *)
let NS_PF_RADIAL_J_STEP = prove
 (`!h n Xa Xb (G:real^(3,2)finite_sum->real^1) p.
     &0 < h /\ h < &1 / &100 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb G /\ ns_zper G /\
     (!y. y IN ns_ztdom h ==> ns_rmom 0 G y = &0) /\ p IN ns_ldom h /\ ~(ns_Mfac h n = &0)
     ==> ns_rJ h n G p = --(inv(ns_Mfac h n)) * ns_rJ h n (ns_pfrad_K h (ns_pfrad_U h G)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `G:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_MZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `G:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_U) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `G:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_YFST_ADM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_rJ h n (G:real^(3,2)finite_sum->real^1) p =
                &1 * ns_rJ h n (ns_pfrad_mz G) p +
                &1 * ns_rJ h n (\q. ns_ymean G (fstcart q)) p` SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ns_rJ h n (\q. &1 % ns_pfrad_mz (G:real^(3,2)finite_sum->real^1) q +
                              &1 % (\q. ns_ymean G (fstcart q)) q) p` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; VECTOR_MUL_LID] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_RJ_LINEAR THEN
      MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `G:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RMOM_J) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ns_rmom 0 (G:real^(3,2)finite_sum->real^1) (ns_zt p) = &0` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_RADIAL_LDOM_ZTDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_rJ h n (ns_pfrad_mz (G:real^(3,2)finite_sum->real^1)) p =
                ns_rJ h n (ns_tdir ns_vr (ns_pfrad_U h G)) p` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_RJ_EQ THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC NS_PF_RADIAL_RSHIFT_LDOM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `ns_pfrad_U h (G:real^(3,2)finite_sum->real^1)`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_IBP_J) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(ns_Mfac h n = &0)` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Weighted bounds of the torus mean <G>_Y, of G - <G>_Y and of U.            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_PD_FST_TORUS = prove
 (`!(u:real^3->real^N) (p:real^(3,2)finite_sum) i.
     (i = 4 \/ i = 5) /\ u differentiable (at (fstcart p))
     ==> partial_derivative i (\q. u(fstcart q)) p = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `(\q:real^(3,2)finite_sum. (u:real^3->real^N)(fstcart q)) = u o fstcart` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN REWRITE_TAC[LINEAR_FSTCART];
     DISCH_THEN SUBST1_TAC]) THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LINEAR_FSTCART] THEN
  SUBGOAL_THEN `fstcart(basis i:real^(3,2)finite_sum) = vec 0` SUBST1_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    REWRITE_TAC[NS_PF_RADIAL_BASIS_PC; FSTCART_PASTECART];
    MP_TAC(ISPECL [`u:real^3->real^N`; `at(fstcart(p:real^(3,2)finite_sum))`] LINEAR_FRECHET_DERIVATIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP LINEAR_0) THEN SIMP_TAC[]]);;

let NS_PF_RADIAL_ITER_YFST = prove
 (`!l hh (G:real^(3,2)finite_sum->real^N).
     &0 < hh /\ hh < &1 / &2 /\ smooth_map_on (ns_ldom hh) G /\ ALL (\i. 1 <= i /\ i <= 5) l
     ==> !p. p IN ns_ldom hh
             ==> iterated_partial l (\q. ns_ymean G (fstcart q)) p =
                 (if ALL (\i. i <= 3) l then ns_ymean (iterated_partial l G) (fstcart p) else vec 0)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[iterated_partial; ALL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`hh:real`; `G:real^(3,2)finite_sum->real^N`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `open(ns_ldom hh)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  REWRITE_TAC[iterated_partial] THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h
      (\q:real^(3,2)finite_sum. if ALL (\i. i <= 3) t
                                 then ns_ymean (iterated_partial t (G:real^(3,2)finite_sum->real^N)) (fstcart q)
                                 else vec 0) (p:real^(3,2)finite_sum)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `ns_ldom hh` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ALL (\i. i <= 3) (t:num list)` THEN ASM_REWRITE_TAC[PARTIAL_DERIVATIVE_CONST] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom hh) (iterated_partial t (G:real^(3,2)finite_sum->real^N))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]; ALL_TAC] THEN
  ASM_CASES_TAC `h <= 3` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC NS_PF_RADIAL_PD_YFST THEN EXISTS_TAC `hh:real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RADIAL_PD_FST_TORUS THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`ns_cdom hh`; `iterated_partial t (G:real^(3,2)finite_sum->real^N)`]
      NS_PF_MEANFIX_YMEAN_LOCAL) THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM; NS_PF_RADIAL_LDOM_FSTSET] THEN STRIP_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_cdom hh` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM] THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom hh` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[ETA_AX]]);;

let NS_PF_RADIAL_YMEAN_NORM_BOUND = prove
 (`!(Fq:real^(3,2)finite_sum->real^N) x B.
     (\y. Fq(pastecart x y)) integrable_on interval[vec 0,vec 1] /\
     (!y. norm(Fq(pastecart x y)) <= B)
     ==> norm(ns_ymean Fq x) <= B`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN
  MP_TAC(ISPECL [`\y:real^2. (Fq:real^(3,2)finite_sum->real^N)(pastecart x y)`; `vec 0:real^2`; `vec 1:real^2`;
                 `integral (interval[vec 0:real^2,vec 1]) (\y. (Fq:real^(3,2)finite_sum->real^N)(pastecart x y))`;
                 `B:real`] HAS_INTEGRAL_BOUND) THEN
  REWRITE_TAC[CONTENT_UNIT; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm((Fq:real^(3,2)finite_sum->real^N)(pastecart x (vec 0)))` THEN
  ASM_REWRITE_TAC[NORM_POS_LE]);;

let NS_PF_RADIAL_SHELL_FIBRE = prove
 (`!(c:ns69ctx) (p:real^(3,2)finite_sum) y.
     (pastecart (fstcart p) y IN ns_cshell c <=> p IN ns_cshell c) /\
     ns_shelld c (pastecart (fstcart p) y) = ns_shelld c p /\
     ns_shellw c (pastecart (fstcart p) y) = ns_shellw c p`,
  REWRITE_TAC[ns_cshell; ns_shell; ns_shelld; ns_shellw; IN_ELIM_THM; FSTCART_PASTECART]);;

let NS_PF_RADIAL_YFST_WB = prove
 (`!(c:ns69ctx) n0 alpha (G:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\
     (!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (G n)) /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n. ns_shellw c) alpha G
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) alpha (\n p. ns_ymean (G n) (fstcart p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "wb")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_RADIAL_MDOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "dom") (LABEL_TAC "eps")))) THEN
  REWRITE_TAC[ns_wbound; NS_PF_RADIAL_DIM5] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "wb" (MP_TAC o SPEC `l:num list` o REWRITE_RULE[ns_wbound; NS_PF_RADIAL_DIM5]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "bd"))) THEN
  MAP_EVERY EXISTS_TAC [`max C (&0)`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(n0:num) <= n /\ (p:real^(3,2)finite_sum) IN ns_cshell c` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN (if (n0:num) <= n then ns_cshell c else {})` THEN
    COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
   [MP_TAC(SPEC `c:ns69ctx` NS_PF_RADIAL_CSHELL_LDOM) THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "dom" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) n rpow alpha * (ns_bS n * ns_shelld c p) pow b * ns_shellw c p`
    ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN USE_THEN "eps" (MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "sm" (ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
  MP_TAC(ISPECL [`l:num list`; `ns69_h c`; `(G:num->real^(3,2)finite_sum->real^1) n`] NS_PF_RADIAL_ITER_YFST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[NORM_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `C * ns_beps (ns69_h c) n rpow alpha * (ns_bS n * ns_shelld c p) pow b * ns_shellw c p` THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_YMEAN_NORM_BOUND THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `ns69_h c` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL; NS_PF_RADIAL_OPEN_LDOM] THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  X_GEN_TAC `y:real^2` THEN
  USE_THEN "bd" (MP_TAC o SPECL [`n:num`; `pastecart (fstcart(p:real^(3,2)finite_sum)) (y:real^2)`]) THEN
  REWRITE_TAC[NS_PF_RADIAL_SHELL_FIBRE] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[NS_PF_RADIAL_SHELL_FIBRE]; SIMP_TAC[]]);;

let NS_PF_RADIAL_MZ_WB = prove
 (`!(c:ns69ctx) n0 alpha (G:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\
     (!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (G n)) /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n. ns_shellw c) alpha G
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) alpha (\n. ns_pfrad_mz (G n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_RADIAL_MDOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "dom") (LABEL_TAC "eps")))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `G:num->real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_YFST_WB) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. open (if n0 <= j then ns_ldom (ns69_h c) else {}) /\
        (if n0 <= j then ns_cshell c else {}) SUBSET (if n0 <= j then ns_ldom (ns69_h c) else {}) /\
        smooth_map_on (if n0 <= j then ns_ldom (ns69_h c) else {}) ((G:num->real^(3,2)finite_sum->real^1) j) /\
        smooth_map_on (if n0 <= j then ns_ldom (ns69_h c) else {}) (\p. ns_ymean (G j) (fstcart p))`
    (LABEL_TAC "U") THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_RADIAL_SMOOTH_EMPTY; EMPTY_SUBSET; NS_PF_RADIAL_CSHELL_LDOM] THEN
    MATCH_MP_TAC NS_PF_MEANFIX_YMEAN_FST_SMOOTH THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`;
                 `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}`;
                 `ns_beps (ns69_h c)`; `ns_bS`; `\n:num. ns_shelld c`; `\n:num. ns_shellw c`;
                 `alpha:real`; `&0`; `\n:num. --(&1)`; `&1`;
                 `\n p:real^(3,2)finite_sum. ns_ymean ((G:num->real^(3,2)finite_sum->real^1) n) (fstcart p)`]
    NS_PF_RADIAL_WB_CMUL) THEN
  REWRITE_TAC[REAL_ADD_RID; RPOW_0; REAL_MUL_LID; REAL_ABS_NEG; REAL_ABS_NUM; REAL_LE_REFL] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ETA_AX] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "dom" (MP_TAC o SPECL [`j:num`; `x:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`;
                 `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}`;
                 `ns_beps (ns69_h c)`; `ns_bS`; `\n:num. ns_shelld c`; `\n:num. ns_shellw c`;
                 `alpha:real`; `G:num->real^(3,2)finite_sum->real^1`;
                 `\n p:real^(3,2)finite_sum. --(&1) % ns_ymean ((G:num->real^(3,2)finite_sum->real^1) n) (fstcart p)`]
    NS_PF_RADIAL_WB_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN USE_THEN "U" (MP_TAC o SPEC `j:num`) THEN
      STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`j:num`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "dom" (MP_TAC o SPECL [`j:num`; `x:real^(3,2)finite_sum`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; ns_pfrad_mz] THEN VECTOR_ARITH_TAC]);;

let NS_PF_RADIAL_SAME_FIBRE = prove
 (`!(c:ns69ctx) (p:real^(3,2)finite_sum) q.
     fstcart q = fstcart p
     ==> (q IN ns_cshell c <=> p IN ns_cshell c) /\ ns_shelld c q = ns_shelld c p /\
         ns_shellw c q = ns_shellw c p`,
  SIMP_TAC[ns_cshell; ns_shell; ns_shelld; ns_shellw; IN_ELIM_THM]);;

let NS_PF_RADIAL_U_WB = prove
 (`!(c:ns69ctx) n0 alpha (G:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\
     (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (G n) /\ ns_zper (G n)) /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n. ns_shellw c) alpha G
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) alpha (\n. ns_pfrad_U (ns69_h c) (G n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "reg") ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_RADIAL_MDOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "dom") (LABEL_TAC "eps")))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `G:num->real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_MZ_WB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "reg" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN SIMP_TAC[ns_pfrad_adm];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`; `ns_beps (ns69_h c)`; `ns_bS`;
                 `\n:num. ns_shelld c`; `\n:num. ns_shellw c`; `alpha:real`;
                 `\n. ns_pfrad_mz ((G:num->real^(3,2)finite_sum->real^1) n)`] NS_PF_RADIAL_WB_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "dom" (MP_TAC o SPECL [`j:num`; `x:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    DISCH_THEN(LABEL_TAC "unif")] THEN
  REWRITE_TAC[ns_wbound; NS_PF_RADIAL_DIM5] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(SPEC `l:num list` (INST_TYPE [`:1`,`:N`] NS_PF_RADIAL_RINV_BOUND)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rb"))) THEN
  USE_THEN "unif" (MP_TAC o SPEC `LENGTH(l:num list) + 4`) THEN
  REWRITE_TAC[NS_PF_RADIAL_DIM5] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ub")))) THEN
  MAP_EVERY EXISTS_TAC [`C * C1`; `b1:num`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(n0:num) <= n /\ (p:real^(3,2)finite_sum) IN ns_cshell c` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN (if (n0:num) <= n then ns_cshell c else {})` THEN
    COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
   [MP_TAC(SPEC `c:ns69ctx` NS_PF_RADIAL_CSHELL_LDOM) THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "reg" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `(G:num->real^(3,2)finite_sum->real^1) n`] NS_PF_RADIAL_MZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `(G:num->real^(3,2)finite_sum->real^1) n`] NS_PF_RADIAL_U) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  USE_THEN "rb" MATCH_MP_TAC THEN EXISTS_TAC `ns_cdom (ns69_h c)` THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM; NS_PF_RADIAL_LDOM_FSTSET] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ns_pfrad_adm];
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    MAP_EVERY X_GEN_TAC [`l':num list`; `q:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`; `q:real^(3,2)finite_sum`] NS_PF_RADIAL_SAME_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "ub" (MP_TAC o SPECL [`l':num list`; `n:num`; `q:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]]);;

(* The operator T G = K(L^(-1)(G - <G>)) preserves the class.               *)
let NS_PF_RADIAL_FCLS_T = prove
 (`!(c:ns69ctx) n0 alpha (G:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns_pfrad_fcls c n0 alpha G
     ==> ns_pfrad_fcls c n0 alpha (\n. ns_pfrad_K (ns69_h c) (ns_pfrad_U (ns69_h c) (G n)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfrad_fcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "reg") ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n0 <= n
        ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c)
              (ns_pfrad_U (ns69_h c) ((G:num->real^(3,2)finite_sum->real^1) n)) /\
            ns_zper (ns_pfrad_U (ns69_h c) (G n))`
    (LABEL_TAC "ureg") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "reg" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `(G:num->real^(3,2)finite_sum->real^1) n`]
      NS_PF_RADIAL_U) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "ureg" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`;
                     `ns_pfrad_U (ns69_h c) ((G:num->real^(3,2)finite_sum->real^1) n)`] NS_PF_RADIAL_K_ADM) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_K_ZPER THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_K_MOM THEN
      MAP_EVERY EXISTS_TAC [`ns69_Xa c`; `ns69_Xb c`] THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NS_PF_RADIAL_K_WB THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_RADIAL_U_WB THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "reg" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The radial phase frequency M is large: M^(-1) <= C eps^kappa S.           *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_POW2_SQ = prove
 (`!m. 4 <= m ==> &m pow 2 <= &2 pow m`,
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
  ASM_CASES_TAC `m = 3` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_pow; GSYM REAL_OF_NUM_SUC] THEN
  SUBGOAL_THEN `&4 <= &m` MP_TAC THENL [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`&m`,`x:real`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&2 * x pow 2` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    SUBGOAL_THEN `&0 <= (x - &3) * x + (x - &1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_RADIAL_VLEV_GE1 = prove
 (`!h m. &0 < h /\ (m = 2 \/ 4 <= m)
         ==> &1 <= ns_bQ m rpow (--(&1 + h)) / ns_bS m`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < ns_bS m` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
  SUBGOAL_THEN `ns_bQ m rpow (--(&1 + h)) = (&2 pow m) rpow (&1 + h)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_bQ; RPOW_INV; RPOW_NEG; REAL_INV_INV]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&2 pow m) rpow &1` THEN CONJ_TAC THENL
   [REWRITE_TAC[RPOW_POW; REAL_POW_1; ns_bS] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC o check (is_disj o concl)) THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC NS_PF_RADIAL_POW2_SQ THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RPOW_MONO_LE THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let NS_PF_RADIAL_ILEV_SPEC = prove
 (`!h m. &1 <= ns_bQ m rpow (--(&1 + h)) / ns_bS m
         ==> ns_Tg pow (ns_ilev h m) <= ns_bQ m rpow (--(&1 + h)) / ns_bS m /\
             ns_bQ m rpow (--(&1 + h)) / ns_bS m < ns_Tg pow (SUC (ns_ilev h m))`,
  REPEAT GEN_TAC THEN ABBREV_TAC `v = ns_bQ m rpow (--(&1 + h)) / ns_bS m` THEN DISCH_TAC THEN
  MP_TAC NS_PF_RADIAL_RHOG THEN STRIP_TAC THEN
  SUBGOAL_THEN `?k. v < ns_Tg pow k` MP_TAC THENL
   [MATCH_MP_TAC REAL_ARCH_POW THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `v < ns_Tg pow 0` THEN
    REWRITE_TAC[real_pow] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?i. ns_Tg pow i <= v /\ v < ns_Tg pow (SUC i)` MP_TAC THENL
   [EXISTS_TAC `k - 1` THEN
    SUBGOAL_THEN `SUC(k - 1) = k` SUBST1_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN EXPAND_TAC "v" THEN REWRITE_TAC[GSYM ns_ilev]);;

let NS_PF_RADIAL_RHOG_LT1 = prove
 (`ns_rhog < &1`,
  MP_TAC NS_PF_RADIAL_RHOG THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_Tg rpow &1 <= ns_Tg rpow ns_rhog` MP_TAC THENL
   [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `ns_Lg = ns_Tg rpow ns_rhog` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1; ns_Lg; ns_Tg] THEN
  MP_TAC NS_PF_RADIAL_SQRT2_BOUNDS THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_RPOW_EXP = prove
 (`!x y. &0 < x ==> x rpow y = exp(y * log x)`,
  SIMP_TAC[rpow]);;

let NS_PF_RADIAL_MFAC_CORE = prove
 (`!v Tg Q Sm r h k dr2.
     &0 < Tg /\ &0 < Q /\ &0 < Sm /\ v = (&4 * Q) rpow (--(&1 + h)) / Sm /\
     dr2 = (&1 + h) * r - h * k
     ==> (v / Tg) rpow r * Q rpow dr2 * Tg rpow r * Sm rpow r * &4 rpow ((&1 + h) * r) *
         Q rpow (h * k) = &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &4 * Q /\ &0 < (&4 * Q) rpow (--(&1 + h))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < v /\ &0 < v / Tg` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(v / Tg) = --(&1 + h) * (log(&4) + log Q) - log Sm - log Tg` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_DIV] THEN
    SUBGOAL_THEN `log v = --(&1 + h) * (log(&4) + log Q) - log Sm` (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LOG_DIV] THEN
    ASM_SIMP_TAC[LOG_RPOW; LOG_MUL; REAL_ARITH `&0 < &4`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_RPOW_EXP; REAL_ARITH `&0 < &4`] THEN
  REWRITE_TAC[GSYM REAL_EXP_ADD] THEN
  MATCH_MP_TAC(MESON[REAL_EXP_0] `x = &0 ==> exp x = &1`) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_MFAC_GEN = prove
 (`!h n. &0 < h /\ h < &1 / &100 /\ (n = 4 \/ 6 <= n)
         ==> inv(ns_Mfac h n) <= &16 * ns_Tg * ns_beps h n rpow ns_kap * ns_bS n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC NS_PF_RADIAL_RHOG THEN STRIP_TAC THEN
  MP_TAC NS_PF_RADIAL_RHOG_LT1 THEN DISCH_TAC THEN
  MP_TAC(SPEC `h:real` NS_PF_RADIAL_DR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 <= n /\ (n - 2 = 2 \/ 4 <= n - 2)` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bQ n /\ ns_bQ n <= &1 /\ ns_bQ (n - 2) = &4 * ns_bQ n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_BQ]; ALL_TAC] THEN
  ABBREV_TAC `Q = ns_bQ n` THEN
  ABBREV_TAC `i = ns_ilev h (n - 2)` THEN
  ABBREV_TAC `Sm = ns_bS (n - 2)` THEN
  SUBGOAL_THEN `&1 <= Sm /\ Sm <= ns_bS n` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Sm" THEN REWRITE_TAC[ns_bS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `v = (&4 * Q) rpow (--(&1 + h)) / Sm` THEN
  SUBGOAL_THEN `&1 <= v /\ v < ns_Tg pow (SUC i)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `n - 2`] NS_PF_RADIAL_VLEV_GE1) THEN
    MP_TAC(SPECL [`h:real`; `n - 2`] NS_PF_RADIAL_ILEV_SPEC) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Lg pow i = (ns_Tg pow i) rpow ns_rhog` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM RPOW_POW] THEN
    SUBGOAL_THEN `&0 <= ns_Tg` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_RPOW] THEN REWRITE_TAC[REAL_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v / ns_Tg) rpow ns_rhog <= ns_Lg pow i` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_LE2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `v < ns_Tg pow (SUC i)` THEN REWRITE_TAC[real_pow] THEN
      SUBGOAL_THEN `&0 < ns_Tg` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the four factors *)
  ABBREV_TAC `A = ns_Tg rpow ns_rhog` THEN
  ABBREV_TAC `B = Sm rpow ns_rhog` THEN
  ABBREV_TAC `D = &4 rpow ((&1 + h) * ns_rhog)` THEN
  ABBREV_TAC `E = Q rpow (h * ns_kap)` THEN
  SUBGOAL_THEN `&0 < A /\ &0 < B /\ &0 < D /\ &0 < E` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"; "D"; "E"] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `A <= ns_Tg /\ B <= ns_bS n /\ D <= &16 /\ E = ns_beps h n rpow ns_kap`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"; "D"; "E"] THEN REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN REWRITE_TAC[GSYM RPOW_POW] THEN
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `Sm:real` THEN CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN REWRITE_TAC[GSYM RPOW_POW] THEN
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&16 = &4 rpow &2` SUBST1_TAC THENL
       [REWRITE_TAC[RPOW_POW] THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC RPOW_MONO_LE THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= &2 * &1 ==> x <= &2`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "Q" THEN REWRITE_TAC[ns_beps] THEN
      SIMP_TAC[RPOW_RPOW; NS_PF_RADIAL_BQ; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  (* M * (A B D E) >= 1 *)
  SUBGOAL_THEN `&1 <= ns_Mfac h n * (A * B * D * E)` MP_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `&0 < ns_Mfac h n` ASSUME_TAC THENL
     [REWRITE_TAC[ns_Mfac] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC `E = ns_beps h n rpow ns_kap` THEN DISCH_THEN SUBST_ALL_TAC THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `A * B * D * ns_beps h n rpow ns_kap` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `inv(ns_Mfac h n) = &1 / ns_Mfac h n` SUBST1_TAC THENL
       [REWRITE_TAC[real_div; REAL_MUL_LID]; ASM_SIMP_TAC[REAL_LE_LDIV_EQ]] THEN
      UNDISCH_TAC `&1 <= ns_Mfac h n * (A * B * D * ns_beps h n rpow ns_kap)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `ns_Tg * ns_bS n * &16 * ns_beps h n rpow ns_kap` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_MUL] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_MUL] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_REFL];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[REAL_MUL_AC]]] THEN
  SUBGOAL_THEN `(v / ns_Tg) rpow ns_rhog * Q rpow (ns_dr h / &2) * A * B * D * E = &1` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"; "D"; "E"] THEN MATCH_MP_TAC NS_PF_RADIAL_MFAC_CORE THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Mfac h n = ns_Lg pow i * Q rpow (ns_dr h / &2)` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["i"; "Q"] THEN REWRITE_TAC[ns_Mfac; ns_clev]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(v / ns_Tg) rpow ns_rhog * Q rpow (ns_dr h / &2) * A * B * D * E` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; RPOW_POS_LE] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_MFAC_LOW = prove
 (`!h. &0 < h /\ h < &1 / &100
       ==> ?C. &0 < C /\
               !n. 4 <= n ==> &0 < ns_Mfac h n /\
                              inv(ns_Mfac h n) <= C * ns_beps h n rpow ns_kap * ns_bS n`,
  REPEAT STRIP_TAC THEN
  MP_TAC NS_PF_RADIAL_RHOG THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. &0 < ns_Mfac h n` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_Mfac] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_RADIAL_BQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. 1 <= n ==> &0 < ns_beps h n rpow ns_kap * ns_bS n` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_SIMP_TAC[NS_PF_RADIAL_BEPS];
      REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_beps h 5 rpow ns_kap * ns_bS 5` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `max (&16 * ns_Tg) (inv(ns_Mfac h 5) / (ns_beps h 5 rpow ns_kap * ns_bS 5))` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < ns_beps h n rpow ns_kap * ns_bS n` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n = 5` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `(inv(ns_Mfac h 5) / (ns_beps h 5 rpow ns_kap * ns_bS 5)) * (ns_beps h 5 rpow ns_kap * ns_bS 5)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC];
    MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_RADIAL_MFAC_GEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[ns_bS] THEN SIMP_TAC[REAL_POW_LE; REAL_POS]] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC RPOW_POS_LE THEN
      MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_RADIAL_BEPS) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Iteration: J G is O(eps^(alpha + k kappa)) on the interior band.          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RADIAL_FLAT_ARITH = prove
 (`!iM jn CM C E1 E2 S L W b.
     &0 <= iM /\ iM <= CM * E1 * S /\ &0 <= jn /\ jn <= C * E2 * (S * L) pow b * W /\
     &0 <= CM /\ &0 <= E1 /\ &0 <= E2 /\ &0 <= S /\ &1 <= L /\ &0 <= W
     ==> iM * jn <= (CM * max C (&0)) * (E1 * E2) * (S * L) pow (b + 1) * W`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (S * L) pow b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `jn <= max C (&0) * E2 * (S * L) pow b * W` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `C * E2 * (S * L) pow b * W` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(CM * E1 * S) * (max C (&0) * E2 * (S * L) pow b * W)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
  SUBGOAL_THEN `S <= S * L` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= CM * max C (&0) * E1 * E2 * (S * L) pow b * W` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(CM * max C (&0) * E1 * E2 * (S * L) pow b * W) * S` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[REAL_MUL_AC];
    TRANS_TAC REAL_LE_TRANS `(CM * max C (&0) * E1 * E2 * (S * L) pow b * W) * (S * L)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[REAL_MUL_AC]]]);;

let NS_PF_RADIAL_J_FLAT0 = prove
 (`!k (c:ns69ctx) n0 alpha Xl Xr.
     ns69_fixed c /\ 4 <= n0 /\ ns69_Xa c < Xl /\ Xl <= Xr /\ Xr < ns69_Xb c
     ==> !G. ns_pfrad_fcls c n0 alpha G
             ==> ?C b. !n p. p IN (if n0 <= n
                                   then {p | p IN ns_cshell c /\ Xl <= ns_Xc (ns69_h c) (fstcart p) /\
                                             ns_Xc (ns69_h c) (fstcart p) <= Xr}
                                   else {})
                             ==> norm(lift(ns_rJ (ns69_h c) n (G n) p)) <=
                                 C * ns_beps (ns69_h c) n rpow (alpha + &k * ns_kap) *
                                 (ns_bS n * ns_shelld c p) pow b * ns_shellw c p`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `G:num->real^(3,2)finite_sum->real^1` THEN
    REWRITE_TAC[ns_pfrad_fcls] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `Xl:real`; `Xr:real`;
                  `G:num->real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_J_MID_WB) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]]; ALL_TAC] THEN
    REWRITE_TAC[ns_wbound] THEN DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
    REWRITE_TAC[ALL; iterated_partial; REAL_MUL_LZERO; REAL_ADD_RID];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `G:num->real^(3,2)finite_sum->real^1` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `Xl:real`; `Xr:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `\n. ns_pfrad_K (ns69_h c) (ns_pfrad_U (ns69_h c) ((G:num->real^(3,2)finite_sum->real^1) n))`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_FCLS_T THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "ih"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  MP_TAC(SPEC `ns69_h c` NS_PF_RADIAL_MFAC_LOW) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `CM:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mf"))) THEN
  EXISTS_TAC `CM * max C (&0)` THEN EXISTS_TAC `b + 1` THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(n0:num) <= n /\ (p:real^(3,2)finite_sum) IN ns_cshell c` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN
      (if (n0:num) <= n then {p | p IN ns_cshell c /\ Xl <= ns_Xc (ns69_h c) (fstcart p) /\
                                  ns_Xc (ns69_h c) (fstcart p) <= Xr} else {})` THEN
    COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
   [MP_TAC(SPEC `c:ns69ctx` NS_PF_RADIAL_CSHELL_LDOM) THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "mf" (MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  UNDISCH_TAC `ns_pfrad_fcls c n0 alpha (G:num->real^(3,2)finite_sum->real^1)` THEN
  REWRITE_TAC[ns_pfrad_fcls] THEN
  DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`) o CONJUNCT1) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`; `(G:num->real^(3,2)finite_sum->real^1) n`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_J_STEP) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LIFT_CMUL; NORM_MUL; REAL_ABS_NEG] THEN
  ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < x ==> abs x = x`] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_RADIAL_MDOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "dom") (LABEL_TAC "eps")))) THEN
  USE_THEN "dom" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "eps" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  SUBGOAL_THEN
   `ns_beps (ns69_h c) n rpow (alpha + &(SUC k) * ns_kap) =
    ns_beps (ns69_h c) n rpow ns_kap * ns_beps (ns69_h c) n rpow (alpha + &k * ns_kap)`
    SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_FLAT_ARITH THEN
  SUBGOAL_THEN `norm(lift(ns_rJ (ns69_h c) n
                  (ns_pfrad_K (ns69_h c) (ns_pfrad_U (ns69_h c) ((G:num->real^(3,2)finite_sum->real^1) n))) p)) <=
                C * ns_beps (ns69_h c) n rpow (alpha + &k * ns_kap) *
                (ns_bS n * ns_shelld c p) pow b * ns_shellw c p` ASSUME_TAC THENL
   [USE_THEN "ih" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; NORM_POS_LE; RPOW_POS_LE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_bS] THEN SIMP_TAC[REAL_POW_LE; REAL_POS];
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_SHELL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

print_string "NS_PF_RADIAL_F18E_LOADED\n";;

print_string "NS_PF_RADIAL_F18D_LOADED\n";;

print_string "NS_PF_RADIAL_F18C_LOADED\n";;

print_string "NS_PF_RADIAL_F18B_LOADED\n";;

print_string "NS_PF_RADIAL_F18A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f19: flatness of the cutoff remainder A_e f (clause 4 of Lemma  *)
(* 8.2): J G is O(eps^beta) with all derivatives on the interior band for    *)
(* every beta when G is in the flat class; the cutoff of R^e f to ldom is in *)
(* the flat class under the moment hypothesis; A_e f is in every class.      *)
(* ========================================================================= *)

(* Every exponent for J G on the interior band, G in the flat class.        *)
let NS_PF_RADIAL_J_FLAT_WB = prove
 (`!(c:ns69ctx) n0 alpha beta Xl Xr (G:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 4 <= n0 /\ ns69_Xa c < Xl /\ Xl <= Xr /\ Xr < ns69_Xb c /\
     ns_pfrad_fcls c n0 alpha G
     ==> ns_wbound (\n. if n0 <= n
                        then {p | p IN ns_cshell c /\ Xl <= ns_Xc (ns69_h c) (fstcart p) /\
                                  ns_Xc (ns69_h c) (fstcart p) <= Xr}
                        else {})
                   (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n. ns_shellw c) beta
                   (\n p. lift(ns_rJ (ns69_h c) n (G n) p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_RADIAL_MDOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "dom") (LABEL_TAC "eps")))) THEN
  MP_TAC(SPEC `(beta - alpha) * &100000` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  MATCH_MP_TAC NS_PF_RADIAL_WB_ALPHA THEN
  EXISTS_TAC `alpha + &k * ns_kap` THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `x:real^(3,2)finite_sum`] THEN BETA_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "dom" (MP_TAC o SPECL [`j:num`; `x:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    USE_THEN "eps" (fun th -> REWRITE_TAC[th]);
    REWRITE_TAC[ns_kap] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha + &k * ns_kap`;
                 `\n:num. if n0 <= n
                      then {p:real^(3,2)finite_sum | p IN ns_cshell c /\ Xl <= ns_Xc (ns69_h c) (fstcart p) /\
                                ns_Xc (ns69_h c) (fstcart p) <= Xr}
                      else {}`;
                 `\(g:real^(3,2)finite_sum->real^1) (n:num) (p:real^(3,2)finite_sum).
                     lift(ns_rJ (ns69_h c) n g p)`;
                 `ns_pfrad_fcls c n0 alpha`] NS_PF_RADIAL_OP_WB_Q) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[ns_pfrad_fcls];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_FCLS_PD THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_FCLS_K THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[SUBSET_REFL] THEN
      SIMP_TAC[SUBSET; IN_ELIM_THM];
      REWRITE_TAC[ns_pfrad_adm] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                     `g:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_RJ_SMOOTH) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      REWRITE_TAC[ns_pfrad_adm] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                     `g:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_RJ_SMOOTH) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_RJ_PD1 THEN
      MAP_EVERY EXISTS_TAC [`ns69_Xa c`; `ns69_Xb c`] THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`k:num`; `c:ns69ctx`; `n0:num`; `alpha:real`; `Xl:real`; `Xr:real`]
        NS_PF_RADIAL_J_FLAT0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `G:num->real^(3,2)finite_sum->real^1`) THEN ASM_REWRITE_TAC[]]);;

(* The cutoff of a field to the lifted chart domain.                         *)
let ns_pfrad_cut = new_definition
 `ns_pfrad_cut h (G:real^(3,2)finite_sum->real^1) =
    \p. if p IN ns_ldom h then G p else vec 0`;;

let NS_PF_RADIAL_CUT_LDOM = prove
 (`!h (G:real^(3,2)finite_sum->real^1) p. p IN ns_ldom h ==> ns_pfrad_cut h G p = G p`,
  SIMP_TAC[ns_pfrad_cut]);;

let NS_PF_RADIAL_CUT_ADM = prove
 (`!h Xa Xb (G:real^(3,2)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb G ==> ns_pfrad_adm h Xa Xb (ns_pfrad_cut h G)`,
  REWRITE_TAC[ns_pfrad_adm] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `G:real^(3,2)finite_sum->real^1` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_CUT_LDOM];
    ASM_SIMP_TAC[NS_PF_RADIAL_CUT_LDOM]]);;

let NS_PF_RADIAL_CUT_ZPER = prove
 (`!h (G:real^(3,2)finite_sum->real^1).
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> G(ns_tshift a p) = G p)
     ==> ns_zper (ns_pfrad_cut h G)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_zper; ns_pfrad_cut] THEN
  MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_tshift a (p:real^(3,2)finite_sum) IN ns_ldom h <=> p IN ns_ldom h`
    SUBST1_TAC THENL
   [REWRITE_TAC[ns_ldom; IN_ELIM_THM; NS_PF_RADIAL_FST_TSHIFT]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let NS_PF_RADIAL_CUT_RJ = prove
 (`!h n (G:real^(3,2)finite_sum->real^1) p.
     p IN ns_ldom h ==> ns_rJ h n (ns_pfrad_cut h G) p = ns_rJ h n G p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rJ] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `p:real^(3,2)finite_sum`; `s:real`] NS_PF_RADIAL_RSHIFT_LDOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[NS_PF_RADIAL_CUT_LDOM]);;

let NS_PF_RADIAL_CUT_YMEAN = prove
 (`!h (G:real^(3,2)finite_sum->real^1) x.
     x IN ns_cdom h ==> ns_ymean (ns_pfrad_cut h G) x = ns_ymean G x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN MATCH_MP_TAC INTEGRAL_EQ THEN
  X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_CUT_LDOM THEN
  ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]);;

let NS_PF_RADIAL_ZTDOM_CDOM = prove
 (`!h (y:real^2) s. y IN ns_ztdom h /\ &0 < s ==> vector[s; y$1; y$2]:real^3 IN ns_cdom h`,
  REWRITE_TAC[ns_ztdom; ns_cdom; ns_qs; IN_ELIM_THM; VECTOR_3] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_CUT_RMOM = prove
 (`!h e (G:real^(3,2)finite_sum->real^1) y.
     y IN ns_ztdom h ==> ns_rmom e (ns_pfrad_cut h G) y = ns_rmom e G y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rmom] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `y:real^2`; `s:real`] NS_PF_RADIAL_ZTDOM_CDOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[NS_PF_RADIAL_CUT_YMEAN]);;

let NS_PF_RADIAL_RMOM_RPOW = prove
 (`!h e (f:real^(3,2)finite_sum->real^1) y.
     smooth_map_on (ns_ldom h) f /\ y IN ns_ztdom h
     ==> ns_rmom 0 (\q. ((fstcart q)$1 pow e) % f q) y = ns_rmom e f y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rmom; CONJUNCT1 real_pow; REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `y:real^2`; `s:real`] NS_PF_RADIAL_ZTDOM_CDOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:real^(3,2)finite_sum->real^1`; `\x:real^3. x$1 pow e`;
                 `vector[s; (y:real^2)$1; y$2]:real^3`] NS_PF_MEANFIX_YMEAN_CMUL_FST) THEN
  ANTS_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN
    EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_3] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DROP_CMUL]);;

let NS_PF_RADIAL_AE_WB_GEN = prove
 (`!(c:ns69ctx) (g:ns69geo) n0 beta e (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ ns_geo_mean c g /\ 1 <= n0 /\
     (!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c)
                        (\q. ((fstcart q)$1 pow e) % f n q)) /\
     (!Xl Xr. ns69_Xa c < Xl /\ Xl <= Xr /\ Xr < ns69_Xb c
              ==> ns_wbound (\n. if n0 <= n
                                 then {p | p IN ns_cshell c /\ Xl <= ns_Xc (ns69_h c) (fstcart p) /\
                                           ns_Xc (ns69_h c) (fstcart p) <= Xr}
                                 else {})
                            (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n. ns_shellw c) beta
                            (\n p. lift(ns_rJ (ns69_h c) n (\q. ((fstcart q)$1 pow e) % f n q) p)))
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) beta (\n. ns_Ae c g n e (f n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "gadm") (LABEL_TAC "band"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_CHIM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `Xl:real` (X_CHOOSE_THEN `Xr:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n0:num`] NS_PF_RADIAL_DCHI_WB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* J on the interior band, times d_R chi *)
  SUBGOAL_THEN
   `ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
      (\n. ns_shelld c) (\n. ns_shellw c) beta
      (\n p. drop(lift(ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) (fstcart p))) %
             lift(ns_rJ (ns69_h c) n
                    (\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q) p))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `beta:real`;
      `\n:num. if n0 <= n
               then {p:real^(3,2)finite_sum | p IN ns_cshell c /\ Xl <= ns_Xc (ns69_h c) (fstcart p) /\
                                              ns_Xc (ns69_h c) (fstcart p) <= Xr}
               else {}`;
      `{p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ ns_Xc (ns69_h c) (fstcart p) < Xl} UNION
       {p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ Xr < ns_Xc (ns69_h c) (fstcart p)}`;
      `\p:real^(3,2)finite_sum. lift(ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) (fstcart p))`;
      `\n p. lift(ns_rJ (ns69_h c) n
                    (\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q) p)`]
      NS_PF_RADIAL_WB_CUTPROD) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[OPEN_UNION; NS_PF_RADIAL_OPEN_XBAND] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY];
      MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
       [MP_TAC(SPEC `c:ns69ctx` NS_PF_RADIAL_CSHELL_LDOM) THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_UNION; DE_MORGAN_THM; REAL_NOT_LE] THEN REAL_ARITH_TAC;
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN
      STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
      MATCH_MP_TAC NS_PF_RADIAL_DCHI_ZERO THEN
      MAP_EVERY EXISTS_TAC [`Xl:real`; `Xr:real`] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
      REWRITE_TAC[ns_ldom; IN_ELIM_THM] THEN SIMP_TAC[];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      USE_THEN "gadm" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
      REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                     `\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q`]
        NS_PF_RADIAL_RJ_SMOOTH) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      USE_THEN "band" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* times R^(-e) *)
  SUBGOAL_THEN
   `(\n. ns_Ae c g n e ((f:num->real^(3,2)finite_sum->real^1) n)) =
    (\n q. drop((\p:real^(3,2)finite_sum. lift(&1 * (fstcart p)$1 rpow (-- &e))) q) %
           (\n p. drop(lift(ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) (fstcart p))) %
                  lift(ns_rJ (ns69_h c) n (\q. ((fstcart q)$1 pow e) % f n q) p)) n q)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; REAL_MUL_LID; RPOW_NEG; RPOW_POW; LIFT_DROP] THEN
    REWRITE_TAC[ns_Ae; GSYM LIFT_CMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_WB_MULCOEF THEN ASM_SIMP_TAC[NS_PF_RADIAL_RCOEFF_WB; ETA_AX] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC NS_PF_RADIAL_SMOOTH_RPOW_R THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN MESON_TAC[NS_PF_RADIAL_LDOM_QS];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "gadm" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                   `\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q`]
      NS_PF_RADIAL_RJ_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]]);;

let NS_PF_RADIAL_FCLS_CUT = prove
 (`!(c:ns69ctx) n0 alpha e (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f /\
     (!n y. n0 <= n /\ y IN ns_ztdom (ns69_h c) ==> ns_rmom e (f n) y = &0)
     ==> ns_pfrad_fcls c n0 alpha
           (\n. ns_pfrad_cut (ns69_h c) (\q. ((fstcart q)$1 pow e) % f n q))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `e:num`; `f:num->real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_GE_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gadm") ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n. n0 <= n
        ==> smooth_map_on (ns_ldom (ns69_h c)) ((f:num->real^(3,2)finite_sum->real^1) n) /\
            (!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a ==> f n (ns_tshift a p) = f n p)`
    (LABEL_TAC "reg") THENL
   [UNDISCH_TAC `ns_mcls c n0 alpha (f:num->real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_mcls] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfrad_fcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "reg" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    USE_THEN "gadm" (ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_CUT_ADM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_CUT_ZPER THEN
      REWRITE_TAC[NS_PF_RADIAL_FST_TSHIFT] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[NS_PF_RADIAL_CUT_RMOM] THEN
      MP_TAC(ISPECL [`ns69_h c`; `e:num`; `(f:num->real^(3,2)finite_sum->real^1) n`; `y:real^2`]
        NS_PF_RADIAL_RMOM_RPOW) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NS_PF_RADIAL_WB_LOCAL THEN
    EXISTS_TAC `\n:num. ns_ldom (ns69_h c)` THEN
    EXISTS_TAC `\n q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_CUT_LDOM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[EMPTY_SUBSET; NS_PF_RADIAL_CSHELL_LDOM]]);;

let NS_PF_RADIAL_AE_FLAT = prove
 (`!(c:ns69ctx) (g:ns69geo) n0 alpha beta e (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ ns_geo_mean c g /\ 4 <= n0 /\ ns_mcls c n0 alpha f /\
     (!n y. n0 <= n /\ y IN ns_ztdom (ns69_h c) ==> ns_rmom e (f n) y = &0)
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) beta (\n. ns_Ae c g n e (f n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `e:num`; `f:num->real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_GE_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `e:num`; `f:num->real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_FCLS_CUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_AE_WB_GEN THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`Xl:real`; `Xr:real`] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_WB_LOCAL THEN
  EXISTS_TAC `\n:num. ns_ldom (ns69_h c)` THEN
  EXISTS_TAC `\n p. lift(ns_rJ (ns69_h c) n
                (ns_pfrad_cut (ns69_h c) (\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q)) p)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN BETA_TAC THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_CUT_RJ] THEN
    COND_CASES_TAC THEN REWRITE_TAC[EMPTY_SUBSET] THEN
    MP_TAC(SPEC `c:ns69ctx` NS_PF_RADIAL_CSHELL_LDOM) THEN SET_TAC[];
    MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `beta:real`; `Xl:real`; `Xr:real`;
                  `\n. ns_pfrad_cut (ns69_h c) (\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q)`]
      NS_PF_RADIAL_J_FLAT_WB) THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_RADIAL_MCLS_WB = prove
 (`!(c:ns69ctx) n0 alpha beta (F0:num->real^(3,2)finite_sum->real^1).
     ns_mcls c n0 alpha F0 /\
     ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
               (\n. ns_shelld c) (\n. ns_shellw c) beta F0
     ==> ns_mcls c n0 beta F0`,
  REWRITE_TAC[ns_mcls] THEN SIMP_TAC[]);;

let NS_PF_RADIAL_SETUP_N0 = prove
 (`!(c:ns69ctx) (g:ns69geo) us. ns69_setup c g us ==> 4 <= ns69g_n0 g`,
  REWRITE_TAC[ns69_setup; ns_geo_base] THEN SIMP_TAC[]);;

(* Lemma 8.2 (restated form).                                                *)
let NS_LEMMA_8_2 = prove
 (`!(c:ns69ctx) (g:ns69geo) us e alpha (f:num->real^(3,2)finite_sum->real^1).
    ns69_setup c g us /\ ns_geo_mean c g /\ e <= 2 /\ ns_mcls c (ns69g_n0 g) alpha f
    ==> ns_mcls c (ns69g_n0 g) alpha (\n. ns_Te c g n e (f n)) /\
        (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
               ==> ns_cop_r (ns69_h c) n (ns_Te c g n e (f n)) p +
                   (&e / (fstcart p)$1) % ns_Te c g n e (f n) p =
                   f n p - ns_Ae c g n e (f n) p) /\
        (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c) /\
               (!q. ns_zt q = ns_zt p ==> f n q = vec 0)
               ==> ns_Te c g n e (f n) p = vec 0) /\
        ((!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c) ==> ns_rmom e (f n) y = &0)
         ==> (!n x. ns69g_n0 g <= n /\ x IN ns_cdom (ns69_h c)
                    ==> ns_ymean (ns_Ae c g n e (f n)) x = vec 0) /\
             ns_flatcls c (ns69g_n0 g) (\n. ns_Ae c g n e (f n))) /\
        ((!n p a. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c) ==> f n (ns_tshift a p) = f n p) /\
         (!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c) ==> ns_rmom e (f n) y = &0)
         ==> !n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c) ==> ns_Ae c g n e (f n) p = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_N0) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `e:num`; `alpha:real`;
                `f:num->real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_L82_NOFLAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ym") ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [USE_THEN "ym" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_flatcls] THEN X_GEN_TAC `beta:real` THEN
  MATCH_MP_TAC NS_PF_RADIAL_MCLS_WB THEN EXISTS_TAC `alpha:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_AE_MCLS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RADIAL_AE_FLAT THEN EXISTS_TAC `alpha:real` THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_RADIAL_F19_LOADED\n";;

(* ========================================================================= *)
(* Fragment f20: Proposition 8.3 (i), the moment and bump layers: the affine *)
(* embedding iota of the (Z,T) domain, the moment map y -> int <G>_Y dR     *)
(* (smooth, with (Z,T) partials the moments of the slow partials), its      *)
(* bound, the moment class P in S_alpha, and the chart bump rho.            *)
(* ========================================================================= *)

(* The affine embedding of the (Z,T) domain at R = 1, Y = 0.               *)
let ns_pfrad_iota = new_definition
 `ns_pfrad_iota (y:real^2) = pastecart (vector[&1; y$1; y$2]:real^3) (vec 0:real^2)`;;

let NS_PF_RADIAL_IOTA_AFFINE = prove
 (`!y:real^2. ns_pfrad_iota y =
              pastecart (basis 1:real^3) (vec 0:real^2) +
              pastecart (vector[&0; y$1; y$2]:real^3) (vec 0:real^2)`,
  GEN_TAC THEN REWRITE_TAC[ns_pfrad_iota; PASTECART_ADD; VECTOR_ADD_LID] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; BASIS_COMPONENT; ARITH] THEN
  REAL_ARITH_TAC);;

let NS_PF_RADIAL_IOTA_LINEAR = prove
 (`linear (\y:real^2. pastecart (vector[&0; y$1; y$2]:real^3) (vec 0:real^2))`,
  REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART; FSTCART_ADD; SNDCART_ADD;
              FSTCART_CMUL; SNDCART_CMUL; VECTOR_ADD_LID; VECTOR_MUL_RZERO] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_RADIAL_IOTA_EQ = prove
 (`ns_pfrad_iota = (\y:real^2. pastecart (basis 1:real^3) (vec 0:real^2) +
                               pastecart (vector[&0; y$1; y$2]:real^3) (vec 0:real^2))`,
  REWRITE_TAC[FUN_EQ_THM; NS_PF_RADIAL_IOTA_AFFINE]);;

let NS_PF_RADIAL_IOTA_SMOOTH = prove
 (`!s:real^2->bool. open s ==> smooth_map_on s ns_pfrad_iota`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_RADIAL_IOTA_EQ] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST; NS_PF_RADIAL_LINEAR_SMOOTH; NS_PF_RADIAL_IOTA_LINEAR]);;

let NS_PF_RADIAL_IOTA_PD = prove
 (`!i (y:real^2). 1 <= i /\ i <= 2 ==> partial_derivative i ns_pfrad_iota y = basis (i + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_RADIAL_IOTA_EQ] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DIFFERENTIABLE_CONST] THEN MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN
    REWRITE_TAC[NS_PF_RADIAL_IOTA_LINEAR];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[PARTIAL_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; NS_PF_RADIAL_IOTA_LINEAR] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[NS_PF_RADIAL_BASIS_PC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; BASIS_COMPONENT; DIMINDEX_2; ARITH]);;

let NS_PF_RADIAL_IOTA_ZTDOM = prove
 (`!h (y:real^2). y IN ns_ztdom h ==> ns_pfrad_iota y IN ns_ldom h /\ ns_zt (ns_pfrad_iota y) = y`,
  REWRITE_TAC[ns_pfrad_iota; NS_PF_RADIAL_ZTDOM_POINT]);;

let NS_PF_RADIAL_OPEN_ZTDOM = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> open(ns_ztdom h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_ztdom h = {y:real^2 | (fstcart o ns_pfrad_iota) y IN ns_cdom h}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM; ns_pfrad_iota; FSTCART_PASTECART; ns_ztdom; ns_cdom;
                ns_qs; VECTOR_3] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM] THEN
  REWRITE_TAC[ETA_AX] THEN GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART] THEN
  MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^2)` THEN
  SIMP_TAC[OPEN_UNIV; IN_UNIV; NS_PF_RADIAL_IOTA_SMOOTH]);;

let NS_PF_RADIAL_RJ_LDOM_EQ = prove
 (`!h n (f:real^(3,2)finite_sum->real^1) g p.
     p IN ns_ldom h /\ (!q. q IN ns_ldom h ==> f q = g q) ==> ns_rJ h n f p = ns_rJ h n g p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rJ] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `p:real^(3,2)finite_sum`; `s:real`] NS_PF_RADIAL_RSHIFT_LDOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let NS_PF_RADIAL_ADM_ITER = prove
 (`!l hh Xa Xb (g:real^(3,2)finite_sum->real^N).
     &0 < hh /\ hh < &1 / &2 /\ ns_pfrad_adm hh Xa Xb g
     ==> ns_pfrad_adm hh Xa Xb (iterated_partial l g)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THENL
   [SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_ADM_PARTIAL THEN ASM_SIMP_TAC[]]);;

(* The moment map y -> int <G>_Y dR is smooth on the (Z,T) domain and its   *)
(* (Z,T) partials are the moments of the slow partials 2, 3 of G.           *)
let NS_PF_RADIAL_MOM_PD = prove
 (`!h Xa Xb (G:real^(3,2)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb G
     ==> smooth_map_on (ns_ztdom h) (\y. lift(ns_rmom 0 G y)) /\
         (!y i. y IN ns_ztdom h /\ 1 <= i /\ i <= 2
                ==> partial_derivative i (\y. lift(ns_rmom 0 G y)) y =
                    lift(ns_rmom 0 (partial_derivative (i + 1) G) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h) (G:real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfrad_adm]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `G:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_YFST_ADM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `0`; `Xa:real`; `Xb:real`;
                 `\q:real^(3,2)finite_sum. ns_ymean (G:real^(3,2)finite_sum->real^1) (fstcart q)`]
    NS_PF_RADIAL_RJ_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pdj")) THEN
  SUBGOAL_THEN
   `!y. y IN ns_ztdom h
        ==> lift(ns_rmom 0 (G:real^(3,2)finite_sum->real^1) y) =
            ((\p. lift(ns_rJ h 0 (\q. ns_ymean G (fstcart q)) p)) o ns_pfrad_iota) y`
    (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`h:real`; `y:real^2`] NS_PF_RADIAL_IOTA_ZTDOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `0`; `Xa:real`; `Xb:real`; `G:real^(3,2)finite_sum->real^1`;
                   `ns_pfrad_iota y`] NS_PF_RADIAL_RMOM_J) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_ztdom h) /\ open(ns_ldom h)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_ZTDOM; NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `(\p. lift(ns_rJ h 0 (\q. ns_ymean (G:real^(3,2)finite_sum->real^1) (fstcart q)) p)) o
                ns_pfrad_iota` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "rep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_ldom h` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_IOTA_SMOOTH] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[NS_PF_RADIAL_IOTA_ZTDOM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:real^2`; `i:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 <= i + 1 /\ i + 1 <= 5 /\ 1 <= i + 1 /\ i + 1 <= 3` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `y:real^2`] NS_PF_RADIAL_IOTA_ZTDOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`i:num`; `\y. lift(ns_rmom 0 (G:real^(3,2)finite_sum->real^1) y)`;
                 `(\p. lift(ns_rJ h 0 (\q. ns_ymean (G:real^(3,2)finite_sum->real^1) (fstcart q)) p)) o
                  ns_pfrad_iota`;
                 `ns_ztdom h`; `y:real^2`] PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN BETA_TAC THEN
    USE_THEN "rep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THENL
     [EXISTS_TAC `ns_ztdom h` THEN ASM_SIMP_TAC[NS_PF_RADIAL_IOTA_SMOOTH];
      EXISTS_TAC `ns_ldom h` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_IOTA_PD] THEN REWRITE_TAC[GSYM partial_derivative] THEN
  USE_THEN "pdj" (fun th -> ASM_SIMP_TAC[th]) THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `ns_rJ h 0 (\q. ns_ymean (partial_derivative (i + 1) (G:real^(3,2)finite_sum->real^1)) (fstcart q))
      (ns_pfrad_iota y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_RJ_LDOM_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC NS_PF_RADIAL_PD_YFST THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`h:real`; `0`; `Xa:real`; `Xb:real`;
                   `partial_derivative (i + 1) (G:real^(3,2)finite_sum->real^1)`;
                   `ns_pfrad_iota y`] NS_PF_RADIAL_RMOM_J) THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL]]);;

let NS_PF_RADIAL_MOM_ITER = prove
 (`!l hh Xa Xb (G:real^(3,2)finite_sum->real^1).
     &0 < hh /\ hh < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm hh Xa Xb G /\
     ALL (\i. 1 <= i /\ i <= 2) l
     ==> !y. y IN ns_ztdom hh
             ==> iterated_partial l (\y. lift(ns_rmom 0 G y)) y =
                 lift(ns_rmom 0 (iterated_partial (MAP (\i. i + 1) l) G) y)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[iterated_partial; MAP]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; MAP; iterated_partial] THEN STRIP_TAC THEN
  X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`hh:real`; `Xa:real`; `Xb:real`; `G:real^(3,2)finite_sum->real^1`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:num`; `iterated_partial t (\y. lift(ns_rmom 0 (G:real^(3,2)finite_sum->real^1) y))`;
                 `\y. lift(ns_rmom 0 (iterated_partial (MAP (\i. i + 1) t) (G:real^(3,2)finite_sum->real^1)) y)`;
                 `ns_ztdom hh`; `y:real^2`] PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_ZTDOM] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`hh:real`; `Xa:real`; `Xb:real`;
                 `iterated_partial (MAP (\i. i + 1) t) (G:real^(3,2)finite_sum->real^1)`] NS_PF_RADIAL_MOM_PD) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_ADM_ITER]);;

let NS_PF_RADIAL_YMEAN_LINE_INT = prove
 (`!h (F0:real^(3,2)finite_sum->real^1) (y:real^2) a b.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) F0 /\ y IN ns_ztdom h /\ &0 < a
     ==> (\s. drop(ns_ymean F0 (vector[s; y$1; y$2]))) real_integrable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_REAL_INTERVAL] THEN
  MP_TAC(ISPECL [`h:real`; `F0:real^(3,2)finite_sum->real^1`; `y:real^2`; `0`; `a:real`; `b:real`]
    NS_PF_RADIAL_YMEAN_LINE_CONT) THEN
  ASM_REWRITE_TAC[real_pow; VECTOR_MUL_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]);;

let NS_PF_RADIAL_RMOM_BOUND = prove
 (`!h Xa Xb (F0:real^(3,2)finite_sum->real^1) (y:real^2) M.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb F0 /\ y IN ns_ztdom h /\
     &0 <= M /\ (!p. p IN ns_ldom h ==> norm(F0 p) <= M)
     ==> abs(ns_rmom 0 F0 y) <= M * ((&8 * Xb + &1) - min (&1) (Xa / &2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `0`; `F0:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_RMOM_AB) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN
  EXISTS_TAC `\s. drop(ns_ymean (F0:real^(3,2)finite_sum->real^1) (vector[s; (y:real^2)$1; y$2]))` THEN
  REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_RADIAL_YMEAN_LINE_INT THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `vector[s; (y:real^2)$1; y$2]:real^3 IN ns_cdom h` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_ZTDOM_CDOM THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM NORM_1] THEN MATCH_MP_TAC NS_PF_RADIAL_YMEAN_NORM_BOUND THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]]]);;

let NS_PF_RADIAL_MOM_ARITH = prove
 (`!C E S d w b B.
     &0 <= E /\ &0 <= S /\ &0 <= d pow b * w /\ d pow b * w <= B
     ==> C * E * (S * d) pow b * w <= max C (&0) * max B (&0) * E * S pow b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POW_MUL] THEN
  SUBGOAL_THEN `&0 <= S pow b` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= E * S pow b` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `C * E * (S pow b * d pow b) * w = C * ((E * S pow b) * (d pow b * w))` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `max C (&0) * max B (&0) * E * S pow b = max C (&0) * ((E * S pow b) * max B (&0))`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `max C (&0) * ((E * S pow b) * (d pow b * w))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* Proposition 8.3 (i), first claim: the moment P = int <g_r>_Y dR is in S_alpha. *)
let NS_PF_RADIAL_SCLS_MOM = prove
 (`!(c:ns69ctx) n0 alpha (gr:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha gr
     ==> ns_scls (ns69_h c) n0 alpha (\n y. lift(ns_rmom 0 (gr n) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c)
                                   ((gr:num->real^(3,2)finite_sum->real^1) n)`
    (LABEL_TAC "adm") THENL
   [UNDISCH_TAC `ns_mcls c n0 alpha (gr:num->real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_mcls; ns_pfrad_adm; ns_cshell] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_scls] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `(gr:num->real^(3,2)finite_sum->real^1) n`]
      NS_PF_RADIAL_MOM_PD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wbound; DIMINDEX_2] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) (MAP (\i. i + 1) l)` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_RADIAL_DIM5; ALL_MAP; o_DEF] THEN
    UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= 2) l` THEN MATCH_MP_TAC MONO_ALL THEN
    GEN_TAC THEN BETA_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ns_mcls c n0 alpha (gr:num->real^(3,2)finite_sum->real^1)` THEN
  REWRITE_TAC[ns_mcls; ns_wbound] THEN
  DISCH_THEN(MP_TAC o SPEC `MAP (\i. i + 1) (l:num list)` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "wb"))) THEN
  MP_TAC(SPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`; `b:num`] NS_PF_RADIAL_WEIGHT_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B:real` (LABEL_TAC "B")) THEN
  EXISTS_TAC `max C (&0) * max B (&0) * ((&8 * ns69_Xb c + &1) - min (&1) (ns69_Xa c / &2))` THEN
  EXISTS_TAC `b:num` THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_MUL_RID] THEN
  USE_THEN "adm" (ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
  MP_TAC(ISPECL [`l:num list`; `ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `(gr:num->real^(3,2)finite_sum->real^1) n`]
    NS_PF_RADIAL_MOM_ITER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(y:real^2) IN ns_ztdom (ns69_h c)`)]) THEN
  REWRITE_TAC[NORM_LIFT] THEN
  SUBGOAL_THEN `&0 < ns_beps (ns69_h c) n rpow alpha` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_SIMP_TAC[NS_PF_RADIAL_BEPS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= max C (&0) * max B (&0) * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b`
    ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`;
                 `iterated_partial (MAP (\i. i + 1) l) ((gr:num->real^(3,2)finite_sum->real^1) n)`;
                 `y:real^2`;
                 `max C (&0) * max B (&0) * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b`]
    NS_PF_RADIAL_RMOM_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_ADM_ITER] THEN
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_SHELL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `C * ns_beps (ns69_h c) n rpow alpha * (ns_bS n * ns_shelld c p) pow b * ns_shellw c p` THEN
      CONJ_TAC THENL
       [USE_THEN "wb" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= ns_bS n` ASSUME_TAC THENL [REWRITE_TAC[ns_bS; REAL_LE_POW_2]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= ns_shelld c p pow b * ns_shellw c p` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `ns_shelld c p pow b * ns_shellw c p <= B` ASSUME_TAC THENL
       [REWRITE_TAC[ns_shelld; ns_shellw] THEN USE_THEN "B" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC NS_PF_RADIAL_MOM_ARITH THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MP_TAC(ISPECL [`MAP (\i. i + 1) (l:num list)`; `ns69_h c`; `ns69_Xa c`; `ns69_Xb c`;
                     `(gr:num->real^(3,2)finite_sum->real^1) n`] NS_PF_RADIAL_ADM_ITER) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_pfrad_adm] THEN
      DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[GSYM ns_cshell] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[NORM_0]];
    REWRITE_TAC[REAL_MUL_AC]]);;

(* The chart bump rho = q^(-1/2) rhob(R / sqrt q) of the mean patch.         *)
let NS_PF_RADIAL_GEO_RHOB = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns_geo_mean c g
     ==> smooth_map_on (:real^1) (lift o ns69g_rhob g o drop) /\
         (!x. ~(ns69g_rhob g x = &0) ==> sqrt(&2 * ns69_m1 c) < x /\ x < sqrt(&2 * ns69_m2 c)) /\
         real_integral (real_interval[sqrt(&2 * ns69_m1 c),sqrt(&2 * ns69_m2 c)]) (ns69g_rhob g) = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_geo_mean] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ns69g_rhob g` o
    check (fun th -> is_forall(concl th) &&
                     can (find_term ((=) `ns69g_sgz g`)) (concl th))) THEN
  REWRITE_TAC[] THEN SIMP_TAC[]);;

let NS_PF_RADIAL_FIXED_M = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> &0 < ns69_m1 c /\ ns69_Xa c < ns69_m1 c /\ ns69_m1 c < ns69_m2 c /\ ns69_m2 c < ns69_Xb c`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_leading_profiles] THEN STRIP_TAC THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_RHO_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) (x:real^3).
     ns_geo_mean c g /\ x IN ns_cdom (ns69_h c) /\
     (ns_Xc (ns69_h c) x <= ns69_m1 c \/ ns69_m2 c <= ns_Xc (ns69_h c) x)
     ==> ns_rhoc c g x = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_RHOB) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "supp") (K ALL_TAC))) THEN
  UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN
  REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  ABBREV_TAC `q = ns_qs (ns69_h c) x` THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt q` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  ABBREV_TAC `u = (x:real^3)$1 / sqrt q` THEN
  SUBGOAL_THEN `&0 < u` ASSUME_TAC THENL [EXPAND_TAC "u" THEN ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_Xc (ns69_h c) x = u pow 2 / &2` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_REWRITE_TAC[ns_Xc; REAL_POW_DIV] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[ns_rhoc] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns69g_rhob g u = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  REMOVE_THEN "supp" (MP_TAC o SPEC `u:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [MP_TAC(SPECL [`u:real`; `&2 * ns69_m1 c`] REAL_LE_RSQRT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    MP_TAC(SPECL [`&2 * ns69_m2 c`; `u:real`] REAL_LE_LSQRT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let NS_PF_RADIAL_RHOP_SMOOTH = prove
 (`!h (rb:real->real).
     smooth_map_on (:real^1) (lift o rb o drop)
     ==> smooth_map_on (ns_pfrad_W h) (\y:real^3. lift(inv(sqrt(y$3)) * rb(y$1 / sqrt(y$3))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_PF_RADIAL_OPEN_W) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!y:real^3. y IN ns_pfrad_W h ==> &0 < y$3` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pfrad_W; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfrad_W h) (\y:real^3. lift(sqrt(y$3)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\y:real^3. lift(y$3 rpow (&1 / &2))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RPOW_SQRT THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC NS_PF_RADIAL_SL_RPOW THEN ASM_SIMP_TAC[NS_PF_RADIAL_SL_COORD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:real^3. y IN ns_pfrad_W h ==> ~(sqrt(y$3) = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_SL_INV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RADIAL_SL_COMP1 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_RADIAL_SL_DIV THEN ASM_SIMP_TAC[NS_PF_RADIAL_SL_COORD]]);;

let NS_PF_RADIAL_RHO_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) n0.
     ns69_fixed c /\ ns_geo_mean c g /\ 1 <= n0
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(ns_rhoc c g (fstcart p))) /\
         ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n p. &1) (&0)
                   (\n p:real^(3,2)finite_sum. lift(ns_rhoc c g (fstcart p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2 /\ ns69_h c < &1 / &72` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_RHOB) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69g_rhob g`] NS_PF_RADIAL_RHOP_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(ns_rhoc c g (fstcart p))) =
                (\y:real^3. lift(inv(sqrt(y$3)) * ns69g_rhob g (y$1 / sqrt(y$3)))) o ns_pfrad_gam (ns69_h c)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pfrad_gam; VECTOR_3; ns_rhoc]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_pfrad_W (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_OPEN_W; NS_PF_RADIAL_GAM_LDOM];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wbound; NS_PF_RADIAL_DIM5] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`;
                 `\y:real^3. lift(inv(sqrt(y$3)) * ns69g_rhob g (y$1 / sqrt(y$3)))`; `l:num list`]
         NS_PF_RADIAL_COEFF_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `0`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; ns_cshell] THEN DISCH_TAC THEN
  REWRITE_TAC[RPOW_0; real_pow; REAL_MUL_RID] THEN ASM_SIMP_TAC[]);;

(* The interior bump term rho P of Proposition 8.3 (i) is in M_alpha.        *)
let NS_PF_RADIAL_RHOP_MCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) n0 alpha (gr:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ ns_geo_mean c g /\ 1 <= n0 /\ ns_mcls c n0 alpha gr
     ==> ns_mcls c n0 alpha
           (\n q. (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % (vec 1:real^1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_M) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) ((gr:num->real^(3,2)finite_sum->real^1) n) /\
                    ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (gr n)`
    (LABEL_TAC "reg") THENL
   [UNDISCH_TAC `ns_mcls c n0 alpha (gr:num->real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_mcls; ns_pfrad_adm; ns_cshell] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n0 <= n ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c)
                      (\q:real^(3,2)finite_sum. ns_ymean ((gr:num->real^(3,2)finite_sum->real^1) n) (fstcart q))`
    (LABEL_TAC "badm") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "reg" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `(gr:num->real^(3,2)finite_sum->real^1) n`]
      NS_PF_RADIAL_YFST_ADM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
      (\n. ns_shelld c) (\n. ns_shellw c) alpha
      (\n p. ns_ymean ((gr:num->real^(3,2)finite_sum->real^1) n) (fstcart p))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_YFST_WB THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `ns_mcls c n0 alpha (gr:num->real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_mcls] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (\n. if n0 <= n
                   then {p | p IN ns_cshell c /\ ns69_m1 c <= ns_Xc (ns69_h c) (fstcart p) /\
                             ns_Xc (ns69_h c) (fstcart p) <= ns69_m2 c}
                   else {})
      (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n. ns_shellw c) alpha
      (\n p. lift(ns_rJ (ns69_h c) n
                    (\q:real^(3,2)finite_sum. ns_ymean ((gr:num->real^(3,2)finite_sum->real^1) n) (fstcart q)) p))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `ns69_m1 c`; `ns69_m2 c`;
                   `\n (q:real^(3,2)finite_sum). ns_ymean ((gr:num->real^(3,2)finite_sum->real^1) n) (fstcart q)`]
      NS_PF_RADIAL_J_MID_WB) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n0:num`] NS_PF_RADIAL_RHO_WB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`;
    `\n:num. if n0 <= n
             then {p:real^(3,2)finite_sum | p IN ns_cshell c /\ ns69_m1 c <= ns_Xc (ns69_h c) (fstcart p) /\
                                            ns_Xc (ns69_h c) (fstcart p) <= ns69_m2 c}
             else {}`;
    `{p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ ns_Xc (ns69_h c) (fstcart p) < ns69_m1 c} UNION
     {p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ ns69_m2 c < ns_Xc (ns69_h c) (fstcart p)}`;
    `\p:real^(3,2)finite_sum. lift(ns_rhoc c g (fstcart p))`;
    `\n p. lift(ns_rJ (ns69_h c) n
                  (\q:real^(3,2)finite_sum. ns_ymean ((gr:num->real^(3,2)finite_sum->real^1) n) (fstcart q)) p)`]
    NS_PF_RADIAL_WB_CUTPROD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC OPEN_UNION THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_XBAND];
      GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY];
      MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
       [MP_TAC(SPEC `c:ns69ctx` NS_PF_RADIAL_CSHELL_LDOM) THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_UNION; DE_MORGAN_THM; REAL_NOT_LE] THEN REAL_ARITH_TAC;
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN
      STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
      MATCH_MP_TAC NS_PF_RADIAL_RHO_ZERO THEN ASM_REWRITE_TAC[] THEN
      (CONJ_TAC THENL
        [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
         REWRITE_TAC[ns_ldom; IN_ELIM_THM];
         ASM_REAL_ARITH_TAC]);
      ASM_REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN BETA_TAC THEN
      USE_THEN "badm" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
      REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                     `\q:real^(3,2)finite_sum. ns_ymean ((gr:num->real^(3,2)finite_sum->real^1) n) (fstcart q)`]
        NS_PF_RADIAL_RJ_SMOOTH) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `!n p. n0 <= n /\ p IN ns_ldom (ns69_h c)
          ==> ns_rhoc c g (fstcart p) %
              lift(ns_rJ (ns69_h c) n
                     (\q:real^(3,2)finite_sum. ns_ymean ((gr:num->real^(3,2)finite_sum->real^1) n) (fstcart q)) p) =
              (ns_rhoc c g (fstcart p) * ns_rmom 0 (gr n) (ns_zt p)) % vec 1`
    (LABEL_TAC "id") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "reg" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`; `(gr:num->real^(3,2)finite_sum->real^1) n`;
                   `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RMOM_J) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM LIFT_NUM; GSYM LIFT_CMUL; REAL_MUL_RID];
    ALL_TAC] THEN
  REWRITE_TAC[ns_mcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "badm" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                   `\q:real^(3,2)finite_sum. ns_ymean ((gr:num->real^(3,2)finite_sum->real^1) n) (fstcart q)`]
      NS_PF_RADIAL_RJ_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `\p. drop(lift(ns_rhoc c g (fstcart p))) %
                      lift(ns_rJ (ns69_h c) n
                             (\q:real^(3,2)finite_sum. ns_ymean ((gr:num->real^(3,2)finite_sum->real^1) n) (fstcart q)) p)` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
        USE_THEN "id" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[ns_zt; NS_PF_RADIAL_FST_TSHIFT];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ns_rhoc c g (fstcart(p:real^(3,2)finite_sum)) = &0`
        (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; VECTOR_MUL_LZERO]) THEN
      MATCH_MP_TAC NS_PF_RADIAL_RHO_ZERO THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~((p:real^(3,2)finite_sum) IN ns_cshell c)` THEN
      UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
      REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM] THEN
      SIMP_TAC[] THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_PF_RADIAL_WB_LOCAL THEN
    EXISTS_TAC `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}` THEN
    EXISTS_TAC `\n p. ns_rhoc c g (fstcart p) %
                      lift(ns_rJ (ns69_h c) n
                             (\q:real^(3,2)finite_sum. ns_ymean ((gr:num->real^(3,2)finite_sum->real^1) n) (fstcart q)) p)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN
    REWRITE_TAC[OPEN_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY; NS_PF_RADIAL_CSHELL_LDOM] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "id" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_PF_RADIAL_RESTRICT_INT = prove
 (`!f a b c d.
     a <= c /\ d <= b /\
     (!s. s IN real_interval[a,b] /\ ~(s IN real_interval[c,d]) ==> f s = &0)
     ==> real_integral (real_interval[a,b]) f = real_integral (real_interval[c,d]) f`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `real_integral (real_interval[a,b]) (\s. if s IN real_interval[c,d] then f s else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[REAL_INTEGRAL_RESTRICT_INTER] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_RADIAL_STRETCH_INT = prove
 (`!f r a b.
     &0 < r /\ a <= b /\ (f has_real_integral &1) (real_interval[a,b])
     ==> real_integral (real_interval[r * a,r * b]) (\s. inv r * f(s / r)) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `&1`; `a:real`; `b:real`; `inv r`] HAS_REAL_INTEGRAL_STRETCH) THEN
  ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ; REAL_INV_INV; IMAGE_STRETCH_REAL_INTERVAL;
               REAL_INTERVAL_EQ_EMPTY; REAL_ARITH `a <= b ==> ~(b < a)`; REAL_LT_IMP_LE] THEN
  ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < r ==> abs r = r`; REAL_INV_INV; REAL_MUL_RID] THEN
  DISCH_THEN(MP_TAC o SPEC `inv r` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; real_div] THEN GEN_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* The radial integral of the bump at a (Z,T) point is 1.                    *)
let NS_PF_RADIAL_RHO_INT = prove
 (`!(c:ns69ctx) (g:ns69geo) (y:real^2).
     ns69_fixed c /\ ns_geo_mean c g /\ y IN ns_ztdom (ns69_h c)
     ==> real_integral (real_interval[min (&1) (ns69_Xa c / &2),&8 * ns69_Xb c + &1])
           (\s. ns_rhoc c g (vector[s; y$1; y$2])) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_M) THEN
  ABBREV_TAC `i1 = sqrt(&2 * ns69_m1 c)` THEN ABBREV_TAC `i2 = sqrt(&2 * ns69_m2 c)` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_RHOB) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "supp") ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0 < i1 /\ i1 < i2 /\ i1 pow 2 = &2 * ns69_m1 c /\ i2 pow 2 = &2 * ns69_m2 c`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["i1"; "i2"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_MONO_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `q = ns_q (ns69_h c) ((y:real^2)$1) (y$2)` THEN
  UNDISCH_TAC `(y:real^2) IN ns_ztdom (ns69_h c)` THEN REWRITE_TAC[ns_ztdom; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `r = sqrt q` THEN
  SUBGOAL_THEN `&0 < r /\ r pow 2 = q` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. ns_rhoc c g (vector[s; (y:real^2)$1; y$2]) = inv r * ns69g_rhob g (s / r)`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[ns_rhoc; ns_qs; VECTOR_3] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t /\ ns69_Xa c < t pow 2 / &2 /\ t pow 2 / &2 < ns69_Xb c
        ==> pastecart (vector[r * t; (y:real^2)$1; y$2]:real^3) (vec 0:real^2) IN
            ns_shell (ns69_h c) (ns69_Xa c) (ns69_Xb c)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[ns_shell; ns_cdom; ns_qs; ns_Xc; IN_ELIM_THM; FSTCART_PASTECART; VECTOR_3] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(r * t) pow 2 / (&2 * q) = t pow 2 / &2` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_MUL] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < q` MP_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `min (&1) (ns69_Xa c / &2) < r * i1 /\ r * i2 < &8 * ns69_Xb c + &1`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`;
                     `pastecart (vector[r * i1; (y:real^2)$1; y$2]:real^3) (vec 0:real^2)`]
        NS_PF_RADIAL_SHELL_RANGE);
      MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`;
                     `pastecart (vector[r * i2; (y:real^2)$1; y$2]:real^3) (vec 0:real^2)`]
        NS_PF_RADIAL_SHELL_RANGE)] THEN
    REWRITE_TAC[FSTCART_PASTECART; VECTOR_3] THEN
    (ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]]) THEN
    REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. inv r * ns69g_rhob g (s / r)`; `min (&1) (ns69_Xa c / &2)`; `&8 * ns69_Xb c + &1`;
                 `r * i1`; `r * i2`] NS_PF_RADIAL_RESTRICT_INT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ns69g_rhob g (s / r) = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    REMOVE_THEN "supp" (MP_TAC o SPEC `s / r`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_STRETCH_INT THEN REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC(MESON[REAL_INTEGRABLE_INTEGRAL]
    `!f s y. real_integral s f = y /\ f real_integrable_on s ==> (f has_real_integral y) s`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_VEC2_ETA = prove
 (`!y:real^2. vector[y$1; y$2]:real^2 = y`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

let NS_PF_RADIAL_MCLS_NEG = prove
 (`!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f
     ==> ns_mcls c n0 alpha (\n p. --(f n p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `&0`; `\n:num. --(&1)`; `&1`;
                 `f:num->real^(3,2)finite_sum->real^N`] NS_PF_CLASSES_MCLS_CMUL) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; RPOW_0; REAL_MUL_LID; REAL_ABS_NEG; REAL_ABS_NUM; REAL_LE_REFL] THEN
  REWRITE_TAC[VECTOR_MUL_LNEG; VECTOR_MUL_LID; ETA_AX]);;

let NS_PF_RADIAL_MCLS_SUB = prove
 (`!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N) f'.
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f /\ ns_mcls c n0 alpha f'
     ==> ns_mcls c n0 alpha (\n p. f n p - f' n p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VECTOR_SUB] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `f:num->real^(3,2)finite_sum->real^N`;
                 `\n p. --((f':num->real^(3,2)finite_sum->real^N) n p)`] NS_PF_CLASSES_MCLS_ADD) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_MCLS_NEG]);;

let NS_PF_RADIAL_MCLS_LOCAL = prove
 (`!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N) f'.
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f /\
     (!n p. n0 <= n /\ p IN ns_ldom (ns69_h c) ==> f' n p = f n p)
     ==> ns_mcls c n0 alpha f'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "reg") (LABEL_TAC "wb")) (LABEL_TAC "eq")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "reg" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `(f:num->real^(3,2)finite_sum->real^N) n` THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ns_tshift a (p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
       [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
        REWRITE_TAC[ns_ldom; IN_ELIM_THM; NS_PF_RADIAL_FST_TSHIFT];
        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC NS_PF_RADIAL_WB_LOCAL THEN
    EXISTS_TAC `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}` THEN
    EXISTS_TAC `f:num->real^(3,2)finite_sum->real^N` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY; NS_PF_RADIAL_CSHELL_LDOM]]);;

let NS_PF_RADIAL_RHO_LINE_INT = prove
 (`!(c:ns69ctx) (g:ns69geo) (y:real^2) a b.
     ns_geo_mean c g
     ==> (\s. ns_rhoc c g (vector[s; y$1; y$2])) real_integrable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_RHOB) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_rhoc; ns_qs; VECTOR_3] THEN
  ABBREV_TAC `r = sqrt(ns_q (ns69_h c) ((y:real^2)$1) (y$2))` THEN
  MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
  SUBGOAL_THEN `(\s. ns69g_rhob g (s / r)) = ns69g_rhob g o (\s. s / r)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
    REWRITE_TAC[SUBSET_UNIV; REAL_CONTINUOUS_ON; IMAGE_LIFT_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[]]);;

(* The source g_r - rho P has zero radial moment (Proposition 8.3 (i)).      *)
let NS_PF_RADIAL_MOM_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) (G:real^(3,2)finite_sum->real^1) y.
     ns69_fixed c /\ ns_geo_mean c g /\
     smooth_map_on (ns_ldom (ns69_h c)) G /\
     (!q. q IN ns_ldom (ns69_h c) /\ ~(q IN ns_cshell c) ==> G q = vec 0) /\
     y IN ns_ztdom (ns69_h c)
     ==> ns_rmom 0 (\q. G q - (ns_rhoc c g (fstcart q) * ns_rmom 0 G (ns_zt q)) % vec 1) y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_M) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!q:real^(3,2)finite_sum. q IN ns_ldom (ns69_h c) /\ ~(q IN ns_cshell c)
                                         ==> ns_rhoc c g (fstcart q) = &0`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_RHO_ZERO THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((q:real^(3,2)finite_sum) IN ns_cshell c)` THEN
    UNDISCH_TAC `(q:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM] THEN SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `0`;
                 `\q. (G:real^(3,2)finite_sum->real^1) q -
                      (ns_rhoc c g (fstcart q) * ns_rmom 0 G (ns_zt q)) % vec 1`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_AB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ns_cshell] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO; VECTOR_MUL_LZERO; VECTOR_SUB_RZERO];
    REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `0`; `G:real^(3,2)finite_sum->real^1`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_AB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ns_cshell]; REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_TAC] THEN
  ABBREV_TAC `a = min (&1) (ns69_Xa c / &2)` THEN ABBREV_TAC `b = &8 * ns69_Xb c + &1` THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL [EXPAND_TAC "a" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN real_interval[a,b]
        ==> drop(ns_ymean (\q. (G:real^(3,2)finite_sum->real^1) q -
                                (ns_rhoc c g (fstcart q) * ns_rmom 0 G (ns_zt q)) % vec 1)
                          (vector[s; (y:real^2)$1; y$2])) =
            drop(ns_ymean G (vector[s; y$1; y$2])) - ns_rhoc c g (vector[s; y$1; y$2]) * ns_rmom 0 G y`
    ASSUME_TAC THENL
   [X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `vector[s; (y:real^2)$1; y$2]:real^3 IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_ZTDOM_CDOM THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:real^(3,2)finite_sum->real^1`;
                   `\q:real^(3,2)finite_sum. (ns_rhoc c g (fstcart q) * ns_rmom 0 G (ns_zt q)) % (vec 1:real^1)`;
                   `vector[s; (y:real^2)$1; y$2]:real^3`] NS_PF_RADIAL_YMEAN_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[FSTCART_PASTECART; ns_zt; INTEGRABLE_CONST]];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`\q:real^(3,2)finite_sum. (ns_rhoc c g (fstcart q) * ns_rmom 0 G (ns_zt q)) % (vec 1:real^1)`;
                   `vector[s; (y:real^2)$1; y$2]:real^3`; `vec 0:real^2`] NS_PF_RADIAL_YMEAN_CONST) THEN
    ANTS_TAC THENL [REWRITE_TAC[FSTCART_PASTECART; ns_zt]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FSTCART_PASTECART; ns_zt; VECTOR_3; NS_PF_RADIAL_VEC2_ETA; DROP_SUB; DROP_CMUL;
                DROP_VEC; REAL_MUL_RID];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `real_integral (real_interval[a,b])
      (\s. drop(ns_ymean (G:real^(3,2)finite_sum->real^1) (vector[s; (y:real^2)$1; y$2])) -
           ns_rhoc c g (vector[s; y$1; y$2]) * ns_rmom 0 G y)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) REAL_INTEGRAL_SUB o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_YMEAN_LINE_INT THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_INTEGRABLE_RMUL THEN ASM_SIMP_TAC[NS_PF_RADIAL_RHO_LINE_INT]];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) REAL_INTEGRAL_RMUL o rand o lhand o snd) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_RHO_LINE_INT] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `y:real^2`] NS_PF_RADIAL_RHO_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
                                                    lhand(concl th) = `ns_rmom 0 (G:real^(3,2)finite_sum->real^1) y`)) THEN
  REAL_ARITH_TAC);;

let NS_PF_RADIAL_PMEAN_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) n (G:real^(3,2)finite_sum->real^1).
     ns_pmean c g n G =
     ns_Te c g n 0 (\q. G q - (ns_rhoc c g (fstcart q) * ns_rmom 0 G (ns_zt q)) % vec 1)`,
  REWRITE_TAC[ns_pmean; ns_zt]);;

(* Proposition 8.3 (i): pressure.                                            *)
let NS_PF_RADIAL_P83_I = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (gr:num->real^(3,2)finite_sum->real^1).
    ns69_setup c g us /\ ns_geo_mean c g /\ ns_mcls c (ns69g_n0 g) alpha gr
    ==> ns_mcls c (ns69g_n0 g) alpha (\n. ns_pmean c g n (gr n)) /\
        ns_scls (ns69_h c) (ns69g_n0 g) alpha (\n y. lift(ns_rmom 0 (gr n) y)) /\
        (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
               ==> ns_cop_r (ns69_h c) n (ns_pmean c g n (gr n)) p - gr n p =
                   --(ns_rhoc c g (fstcart p) * ns_rmom 0 (gr n) (ns_zt p)) % vec 1 -
                   ns_Ae c g n 0 (\q. gr n q - (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1) p) /\
        ns_flatcls c (ns69g_n0 g)
          (\n. ns_Ae c g n 0 (\q. gr n q - (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_N0) THEN
  SUBGOAL_THEN `ns_mcls c (ns69g_n0 g) alpha
                  (\n q. (gr:num->real^(3,2)finite_sum->real^1) n q -
                         (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_MCLS_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_PF_RADIAL_RHOP_MCLS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `0`; `alpha:real`;
                `\n q. (gr:num->real^(3,2)finite_sum->real^1) n q -
                       (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1`] NS_LEMMA_8_2) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 <= 2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "c4") (K ALL_TAC))))) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NS_PF_RADIAL_PMEAN_EQ] THEN USE_THEN "c1" ACCEPT_TAC;
    MATCH_MP_TAC NS_PF_RADIAL_SCLS_MOM THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    REWRITE_TAC[NS_PF_RADIAL_PMEAN_EQ] THEN
    USE_THEN "c2" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_MUL_LZERO; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
    DISCH_THEN SUBST1_TAC THEN VECTOR_ARITH_TAC;
    SUBGOAL_THEN `!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
                        ==> ns_rmom 0 (\q. (gr:num->real^(3,2)finite_sum->real^1) n q -
                                          (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1) y =
                            &0`
      ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_MOM_ZERO THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ns_mcls c (ns69g_n0 g) alpha (gr:num->real^(3,2)finite_sum->real^1)` THEN
      REWRITE_TAC[ns_mcls] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "c4" (MP_TAC o C MATCH_MP
      (ASSUME `!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
                     ==> ns_rmom 0 (\q. (gr:num->real^(3,2)finite_sum->real^1) n q -
                                       (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1) y =
                         &0`)) THEN
    SIMP_TAC[]]);;

print_string "NS_PF_RADIAL_F20_LOADED\n";;

(* ========================================================================= *)
(* Fragment f21: Proposition 8.3 (ii) (axial velocity: the stream potential, *)
(* the divergence identity, the classes of the increments and the mean      *)
(* identity) and the assembly of NS_PROP_8_3.                                *)
(* ========================================================================= *)

(* Coefficients K * R^a are smooth on ldom and have vanishing slow partials  *)
(* 2..5.                                                                    *)
let NS_PF_RADIAL_RCOEF_PD = prove
 (`!h K0 a i (p:real^(3,2)finite_sum).
     &0 < h /\ h < &1 / &2 /\ p IN ns_ldom h /\ 2 <= i /\ i <= 5
     ==> smooth_map_on (ns_ldom h) (\p. lift(K0 * (fstcart p)$1 rpow a)) /\
         partial_derivative i (\p. lift(K0 * (fstcart p)$1 rpow a)) p = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h) (\p:real^(3,2)finite_sum. lift((fstcart p)$1 rpow a))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_SMOOTH_RPOW_R THEN ASM_MESON_TAC[NS_PF_RADIAL_LDOM_QS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (fstcart(p:real^(3,2)finite_sum))$1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_RADIAL_LDOM_QS]; ALL_TAC] THEN
  REWRITE_TAC[LIFT_CMUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`\p:real^(3,2)finite_sum. lift((fstcart p)$1)`; `a:real`; `i:num`; `p:real^(3,2)finite_sum`]
    NS_PF_RADIAL_RPOW_PD) THEN
  REWRITE_TAC[LIFT_DROP] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN
    REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                LIFT_ADD; LIFT_CMUL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_PD_R; VECTOR_MUL_RZERO]);;

let NS_PF_RADIAL_RINV_PD = prove
 (`!h i (p:real^(3,2)finite_sum).
     &0 < h /\ h < &1 / &2 /\ p IN ns_ldom h /\ 2 <= i /\ i <= 5
     ==> smooth_map_on (ns_ldom h) (\p. lift(inv((fstcart p)$1))) /\
         partial_derivative i (\p. lift(inv((fstcart p)$1))) p = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `!q:real^(3,2)finite_sum. q IN ns_ldom h
                  ==> lift(inv((fstcart q)$1)) = lift(&1 * (fstcart q)$1 rpow (-- &1))`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `&0 < (fstcart(q:real^(3,2)finite_sum))$1` ASSUME_TAC THENL
     [ASM_MESON_TAC[NS_PF_RADIAL_LDOM_QS]; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_NEG; REAL_MUL_LID; RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `&1`; `-- &1`; `i:num`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RCOEF_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\p:real^(3,2)finite_sum. lift(&1 * (fstcart p)$1 rpow (-- &1))` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `partial_derivative i (\p:real^(3,2)finite_sum. lift(&1 * (fstcart p)$1 rpow (-- &1))) p` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `ns_ldom h` THEN ASM_SIMP_TAC[]]);;

(* Product of an R-coefficient with a field: smooth, and the slow partial    *)
(* passes through the coefficient.                                           *)
let NS_PF_RADIAL_COEF_PD2 = prove
 (`!h (k:real^(3,2)finite_sum->real) (W:real^(3,2)finite_sum->real^N) i p.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) (\p. lift(k p)) /\
     smooth_map_on (ns_ldom h) W /\ p IN ns_ldom h /\
     partial_derivative i (\p. lift(k p)) p = vec 0
     ==> smooth_map_on (ns_ldom h) (\p. k p % W p) /\
         partial_derivative i (\p. k p % W p) p = k p % partial_derivative i W p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_ldom h`; `\p:real^(3,2)finite_sum. lift(k p)`; `W:real^(3,2)finite_sum->real^N`]
    SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`i:num`; `\p:real^(3,2)finite_sum. lift(k p)`; `W:real^(3,2)finite_sum->real^N`;
                 `p:real^(3,2)finite_sum`] PARTIAL_DERIVATIVE_MUL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID]]);;

(* The divergence identity of Proposition 8.3 (ii):                         *)
(* (D_r + 1/R)(-eps d_Z Psi) + eps d_Z ((D_r + 1/R) Psi) = 0.                *)
let NS_PF_RADIAL_DIV_IDENT = prove
 (`!h n (P:real^(3,2)finite_sum->real^1) p.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) P /\ p IN ns_ldom h
     ==> ns_cop_r h n (\p. --(ns_cop_z h n P p)) p +
         inv((fstcart p)$1) % --(ns_cop_z h n P p) +
         ns_cop_z h n (\p. ns_cop_r h n P p + inv((fstcart p)$1) % P p) p = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. smooth_map_on (ns_ldom h) (partial_derivative i (P:real^(3,2)finite_sum->real^1))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN `!(F0:real^(3,2)finite_sum->real^1). smooth_map_on (ns_ldom h) F0 ==> F0 differentiable (at p)`
    (LABEL_TAC "diff") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom h` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. 1 <= i /\ i <= 5 /\ 1 <= j /\ j <= 5
                      ==> partial_derivative i (partial_derivative j (P:real^(3,2)finite_sum->real^1)) p =
                          partial_derivative j (partial_derivative i P) p`
    (LABEL_TAC "sym") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_SYM THEN EXISTS_TAC `ns_ldom h` THEN
    ASM_REWRITE_TAC[NS_PF_RADIAL_DIM5] THEN
    UNDISCH_TAC `smooth_map_on (ns_ldom h) (P:real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[smooth_map_on] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_ldom h)
      (\q:real^(3,2)finite_sum. lift(ns_Mfac h n * ns_dr h * (fstcart q)$1 rpow (ns_dr h - &1))) /\
    partial_derivative 2
      (\q:real^(3,2)finite_sum. lift(ns_Mfac h n * ns_dr h * (fstcart q)$1 rpow (ns_dr h - &1))) p = vec 0`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC NS_PF_RADIAL_RCOEF_PD THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `2`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RINV_PD) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_ldom h)
      (\q:real^(3,2)finite_sum. ns_vr$1 % partial_derivative 4 (P:real^(3,2)finite_sum->real^1) q +
                                ns_vr$2 % partial_derivative 5 P q)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative 2
      (\q:real^(3,2)finite_sum. ns_vr$1 % partial_derivative 4 (P:real^(3,2)finite_sum->real^1) q +
                                ns_vr$2 % partial_derivative 5 P q) p =
    ns_vr$1 % partial_derivative 2 (partial_derivative 4 P) p +
    ns_vr$2 % partial_derivative 2 (partial_derivative 5 P) p`
    ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_ADD o lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN USE_THEN "diff" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ETA_AX];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN USE_THEN "diff" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `\q:real^(3,2)finite_sum. ns_Mfac h n * ns_dr h * (fstcart q)$1 rpow (ns_dr h - &1)`;
                 `\q:real^(3,2)finite_sum. ns_vr$1 % partial_derivative 4 (P:real^(3,2)finite_sum->real^1) q +
                                           ns_vr$2 % partial_derivative 5 P q`;
                 `2`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_COEF_PD2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `\q:real^(3,2)finite_sum. inv((fstcart q)$1)`;
                 `P:real^(3,2)finite_sum->real^1`; `2`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_COEF_PD2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `partial_derivative 2
      (\q:real^(3,2)finite_sum.
          (partial_derivative 1 (P:real^(3,2)finite_sum->real^1) q +
           (ns_Mfac h n * ns_dr h * (fstcart q)$1 rpow (ns_dr h - &1)) %
           (ns_vr$1 % partial_derivative 4 P q + ns_vr$2 % partial_derivative 5 P q)) +
          inv((fstcart q)$1) % P q) p =
    (partial_derivative 2 (partial_derivative 1 P) p +
     (ns_Mfac h n * ns_dr h * (fstcart p)$1 rpow (ns_dr h - &1)) %
     (ns_vr$1 % partial_derivative 2 (partial_derivative 4 P) p +
      ns_vr$2 % partial_derivative 2 (partial_derivative 5 P) p)) +
    inv((fstcart p)$1) % partial_derivative 2 P p`
    ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_ADD o lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN USE_THEN "diff" MATCH_MP_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_ADD o lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN USE_THEN "diff" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cop_r; ns_cop_z; ns_tdir] THEN
  SUBGOAL_THEN
   `!i. partial_derivative i
          (\p. --(ns_beps h n % partial_derivative 2 (P:real^(3,2)finite_sum->real^1) p)) p =
        --(ns_beps h n % partial_derivative i (partial_derivative 2 P) p)`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_NEG o lhand o snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN USE_THEN "diff" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN
    USE_THEN "diff" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "sym" (MP_TAC o SPECL [`2`; `1`]) THEN
  USE_THEN "sym" (MP_TAC o SPECL [`2`; `4`]) THEN
  USE_THEN "sym" (MP_TAC o SPECL [`2`; `5`]) THEN
  REWRITE_TAC[ARITH] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN VECTOR_ARITH_TAC);;

(* Proposition 8.3 (ii): axial velocity.                                     *)
let NS_PF_RADIAL_P83_II = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (gd:num->real^(3,2)finite_sum->real^1).
    ns69_setup c g us /\ ns_geo_mean c g /\ ns_mcls c (ns69g_n0 g) alpha gd /\
    (!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c) ==> ns_rmom 1 (gd n) y = &0)
    ==> let h = ns69_h c in
        let Ps = \n. ns_streampot c g n (gd n) in
        let db = \n p. --(ns_cop_z h n (Ps n) p) in
        let dg = \n p. ns_cop_r h n (Ps n) p + inv((fstcart p)$1) % Ps n p in
        ns_mcls c (ns69g_n0 g) alpha Ps /\ ns_mcls c (ns69g_n0 g) alpha dg /\
        ns_mcls c (ns69g_n0 g) (alpha + &1) db /\
        (!n p. ns69g_n0 g <= n /\ p IN ns_ldom h
               ==> ns_cop_r h n (db n) p + inv((fstcart p)$1) % db n p + ns_cop_z h n (dg n) p = vec 0) /\
        (!n x. ns69g_n0 g <= n /\ x IN ns_cdom h ==> ns_ymean (dg n) x = ns_ymean (gd n) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[ns_streampot] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_N0) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `1`; `alpha:real`;
                `gd:num->real^(3,2)finite_sum->real^1`] NS_LEMMA_8_2) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= 2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (LABEL_TAC "ym") (K ALL_TAC)) (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `!n. ns69g_n0 g <= n
        ==> smooth_map_on (ns_ldom (ns69_h c)) ((gd:num->real^(3,2)finite_sum->real^1) n) /\
            smooth_map_on (ns_ldom (ns69_h c)) (ns_Te c g n 1 (gd n)) /\
            smooth_map_on (ns_ldom (ns69_h c)) (ns_Ae c g n 1 (gd n))`
    (LABEL_TAC "sm") THENL
   [REPEAT STRIP_TAC THENL
     [UNDISCH_TAC `ns_mcls c (ns69g_n0 g) alpha (gd:num->real^(3,2)finite_sum->real^1)`;
      USE_THEN "c1" MP_TAC;
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `ns69g_n0 g`; `alpha:real`; `1`;
                    `gd:num->real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_AE_MCLS) THEN
      ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[ns_mcls] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
          ==> ns_cop_r (ns69_h c) n (ns_Te c g n 1 ((gd:num->real^(3,2)finite_sum->real^1) n)) p +
              inv((fstcart p)$1) % ns_Te c g n 1 (gd n) p =
              gd n p - ns_Ae c g n 1 (gd n) p`
    (LABEL_TAC "id") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "c2" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[real_div; REAL_MUL_LID]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "c1" ACCEPT_TAC;
    MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
    EXISTS_TAC `\n p. (gd:num->real^(3,2)finite_sum->real^1) n p - ns_Ae c g n 1 (gd n) p` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_MCLS_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_PF_RADIAL_AE_MCLS THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN BETA_TAC THEN USE_THEN "id" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `alpha + &1`;
                   `\n. ns_cop_z (ns69_h c) n (ns_Te c g n 1 ((gd:num->real^(3,2)finite_sum->real^1) n))`]
      NS_PF_RADIAL_MCLS_NEG) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `alpha:real`;
                   `\n. ns_Te c g n 1 ((gd:num->real^(3,2)finite_sum->real^1) n)`] NS_PF_CLASSES_MCLS_OPS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_DIV_IDENT THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sm" (MP_TAC o C MATCH_MP (ASSUME `ns69g_n0 g <= n`)) THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`n:num`; `x:real^3`] THEN STRIP_TAC THEN
    USE_THEN "sm" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `ns69g_n0 g <= n`)) THEN
    SUBGOAL_THEN `!y:real^2. pastecart x y IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ns_ymean (\p. (gd:num->real^(3,2)finite_sum->real^1) n p - ns_Ae c g n 1 (gd n) p) x` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ns_ymean] THEN MATCH_MP_TAC INTEGRAL_EQ THEN
      X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN BETA_TAC THEN
      USE_THEN "id" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(gd:num->real^(3,2)finite_sum->real^1) n`; `ns_Ae c g n 1 ((gd:num->real^(3,2)finite_sum->real^1) n)`;
                   `x:real^3`] NS_PF_RADIAL_YMEAN_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `ns69_h c` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ym" (MP_TAC o SPECL [`n:num`; `x:real^3`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_SUB_RZERO]]);;

let NS_PROP_8_3 = prove
 (`(!(c:ns69ctx) (g:ns69geo) us alpha (gr:num->real^(3,2)finite_sum->real^1).
    ns69_setup c g us /\ ns_geo_mean c g /\ ns_mcls c (ns69g_n0 g) alpha gr
    ==> ns_mcls c (ns69g_n0 g) alpha (\n. ns_pmean c g n (gr n)) /\
        ns_scls (ns69_h c) (ns69g_n0 g) alpha (\n y. lift(ns_rmom 0 (gr n) y)) /\
        (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
               ==> ns_cop_r (ns69_h c) n (ns_pmean c g n (gr n)) p - gr n p =
                   --(ns_rhoc c g (fstcart p) * ns_rmom 0 (gr n) (ns_zt p)) % vec 1 -
                   ns_Ae c g n 0 (\q. gr n q - (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1) p) /\
        ns_flatcls c (ns69g_n0 g)
          (\n. ns_Ae c g n 0 (\q. gr n q - (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1))) /\
 (!(c:ns69ctx) (g:ns69geo) us alpha (gd:num->real^(3,2)finite_sum->real^1).
    ns69_setup c g us /\ ns_geo_mean c g /\ ns_mcls c (ns69g_n0 g) alpha gd /\
    (!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c) ==> ns_rmom 1 (gd n) y = &0)
    ==> let h = ns69_h c in
        let Ps = \n. ns_streampot c g n (gd n) in
        let db = \n p. --(ns_cop_z h n (Ps n) p) in
        let dg = \n p. ns_cop_r h n (Ps n) p + inv((fstcart p)$1) % Ps n p in
        ns_mcls c (ns69g_n0 g) alpha Ps /\ ns_mcls c (ns69g_n0 g) alpha dg /\
        ns_mcls c (ns69g_n0 g) (alpha + &1) db /\
        (!n p. ns69g_n0 g <= n /\ p IN ns_ldom h
               ==> ns_cop_r h n (db n) p + inv((fstcart p)$1) % db n p + ns_cop_z h n (dg n) p = vec 0) /\
        (!n x. ns69g_n0 g <= n /\ x IN ns_cdom h ==> ns_ymean (dg n) x = ns_ymean (gd n) x))`,
  REWRITE_TAC[NS_PF_RADIAL_P83_I; NS_PF_RADIAL_P83_II]);;

(* Generic class facts: R^e f and the torus mean of an M_alpha family are in *)
(* M_alpha; every radial moment of an M_alpha family is in S_alpha.          *)
let NS_PF_RADIAL_MCLS_RPOW = prove
 (`!(c:ns69ctx) n0 alpha e (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f
     ==> ns_mcls c n0 alpha (\n q. ((fstcart q)$1 pow e) % f n q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `e:num`; `f:num->real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_GE_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "adm") ASSUME_TAC) THEN
  REWRITE_TAC[ns_mcls] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "adm" (MP_TAC o C MATCH_MP (ASSUME `(n0:num) <= n`)) THEN
  REWRITE_TAC[ns_pfrad_adm; GSYM ns_cshell] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NS_PF_RADIAL_FST_TSHIFT] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `ns_mcls c n0 alpha (f:num->real^(3,2)finite_sum->real^1)` THEN
  REWRITE_TAC[ns_mcls] THEN ASM_SIMP_TAC[]);;

let NS_PF_RADIAL_MCLS_YMEAN = prove
 (`!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f
     ==> ns_mcls c n0 alpha (\n p. ns_ymean (f n) (fstcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_mcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `(f:num->real^(3,2)finite_sum->real^1) n`]
      NS_PF_RADIAL_YFST_ADM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ns_pfrad_adm; GSYM ns_cshell] THEN
      UNDISCH_TAC `ns_mcls c n0 alpha (f:num->real^(3,2)finite_sum->real^1)` THEN
      REWRITE_TAC[ns_mcls] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ns_pfrad_adm; GSYM ns_cshell; NS_PF_RADIAL_FST_TSHIFT] THEN SIMP_TAC[];
    MATCH_MP_TAC NS_PF_RADIAL_YFST_WB THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_mcls c n0 alpha (f:num->real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_mcls] THEN SIMP_TAC[]]);;

let NS_PF_RADIAL_SCLS_LOCAL = prove
 (`!h n0 alpha (G:num->real^2->real^N) G'.
     &0 < h /\ h < &1 / &2 /\ ns_scls h n0 alpha G /\
     (!n y. n0 <= n /\ y IN ns_ztdom h ==> G' n y = G n y)
     ==> ns_scls h n0 alpha G'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_scls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "wb")) (LABEL_TAC "eq")))) THEN
  SUBGOAL_THEN `open(ns_ztdom h)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_ZTDOM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `(G:num->real^2->real^N) n` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_RADIAL_WB_LOCAL THEN
    EXISTS_TAC `\n:num. if n0 <= n then ns_ztdom h else {}` THEN
    EXISTS_TAC `G:num->real^2->real^N` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY; SUBSET_REFL]]);;

let NS_PF_RADIAL_SCLS_RMOM = prove
 (`!(c:ns69ctx) n0 alpha e (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f
     ==> ns_scls (ns69_h c) n0 alpha (\n y. lift(ns_rmom e (f n) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_SCLS_LOCAL THEN
  EXISTS_TAC `\n y. lift(ns_rmom 0 (\q. ((fstcart q)$1 pow e) % (f:num->real^(3,2)finite_sum->real^1) n q) y)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_SCLS_MOM THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `e:num`; `f:num->real^(3,2)finite_sum->real^1`]
      NS_PF_RADIAL_MCLS_RPOW) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN STRIP_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_RADIAL_RMOM_RPOW THEN EXISTS_TAC `ns69_h c` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_mcls c n0 alpha (f:num->real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_mcls] THEN ASM_SIMP_TAC[]]);;

print_string "NS_PF_RADIAL_F21_LOADED\n";;

