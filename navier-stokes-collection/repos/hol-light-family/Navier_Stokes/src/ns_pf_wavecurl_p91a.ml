(* ========================================================================= *)
(* ns_pf_wavecurl_p91a.ml: the first part of unit ns_pf_wavecurl             *)
(* (Proposition 9.1), fragments g1-g13.  Contents:                           *)
(*  g1  polar transport rows (K_TRANS2, K_GRAD_R), the chart time slot;     *)
(*  g2  W-class glue for envelopes P >= 0 (sums, exponents, conjugation);   *)
(*  g3-g5  the pulse cutoff psi(v / L_s) as a multiplier; PSI_CUT;          *)
(*  g6-g7  the stored increments of P9.1 and their classes (NS_PF_WC_P1);   *)
(*  g8  decay of the pulse envelope off the middle fifth (LENV_DECAY);      *)
(*  g9-g10  polar calculus of one wave term (TERM_CD, PRTERM_PD, BASE_CD), *)
(*      the first-order linearized residual of one term (LT_U, LT_P);       *)
(*  g11 every wave field is a curl, any exponent (WAVE_CURL_GEN);           *)
(*  g12-g13  residual about a background (RES_LIN), Laplacian of a curl,    *)
(*      the first-order residual of wave fields (LOPU_WAVE, GRAD_WAVE_PR).  *)
(* ns_pf_wavecurl.ml (P9.1) starts with a needs of this file.                *)
(* ========================================================================= *)

needs "src/ns_pf_wavecurl_f0.ml";;
needs "src/ns_pf_phase.ml";;
needs "src/ns_pf_cov_l77.ml";;
needs "src/ns_pf_state_p81.ml";;

prioritize_real();;

type_invention_error := true;;

print_string "NS_PF_WC_P91A_H0_LOADED\n";;

(* ========================================================================= *)
(* Fragment g1: polar transport calculus.  The radial row of the gradient,  *)
(* the bilinear transport (v . grad) u in cylindrical components, the time  *)
(* slot of the chart reading along a graph (cop_t with Q^(-1-h)), and the   *)
(* time chart operator of a modulated amplitude and of the phase remainder. *)
(* ========================================================================= *)

let NS_PF_WC_K_GRAD_R = prove
 (`!(P:real^(3,1)finite_sum->real^1) w.
     P differentiable (at (ns_pfpol_pol w)) /\ ~(fstcart w$1 = &0)
     ==> ns_grad P (ns_pfpol_pol w) dot ns_pfpol_er (drop(sndcart w)) =
         drop(partial_derivative 1 (\w. P (ns_pfpol_pol w)) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`P:real^(3,1)finite_sum->real^1`; `w:real^(3,1)finite_sum`] NS_PF_POLAR_POL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SIMP_TAC[ns_grad; LAMBDA_BETA; DIMINDEX_3; ARITH; DOT_3; ns_pfpol_er; VECTOR_3] THEN
  ASM_REWRITE_TAC[DROP_ADD; DROP_SUB; DROP_CMUL] THEN
  MP_TAC(SPEC `drop(sndcart(w:real^(3,1)finite_sum))` SIN_CIRCLE) THEN
  UNDISCH_TAC `~(fstcart(w:real^(3,1)finite_sum)$1 = &0)` THEN CONV_TAC REAL_FIELD);;

(* Transport (v . grad) u of a differentiable field u by the value of v.     *)
let NS_PF_WC_K_TRANS2 = prove
 (`!(v:real^(3,1)finite_sum->real^3) (u:real^(3,1)finite_sum->real^3) w.
     u differentiable (at (ns_pfpol_pol w)) /\ ~(fstcart w$1 = &0)
     ==> vsum(1..3) (\j. v (ns_pfpol_pol w)$j % partial_derivative j u (ns_pfpol_pol w))
           dot ns_pfpol_er(drop(sndcart w)) =
           ns_pfpol_cyl v w$1 * ns_pfpol_cd u 1 1 w +
           ns_pfpol_cyl v w$2 / fstcart w$1 * (ns_pfpol_cd u 4 1 w - ns_pfpol_cyl u w$2) +
           ns_pfpol_cyl v w$3 * ns_pfpol_cd u 2 1 w /\
         vsum(1..3) (\j. v (ns_pfpol_pol w)$j % partial_derivative j u (ns_pfpol_pol w))
           dot ns_pfpol_eth(drop(sndcart w)) =
           ns_pfpol_cyl v w$1 * ns_pfpol_cd u 1 2 w +
           ns_pfpol_cyl v w$2 / fstcart w$1 * (ns_pfpol_cd u 4 2 w + ns_pfpol_cyl u w$1) +
           ns_pfpol_cyl v w$3 * ns_pfpol_cd u 2 2 w /\
         vsum(1..3) (\j. v (ns_pfpol_pol w)$j % partial_derivative j u (ns_pfpol_pol w))$3 =
           ns_pfpol_cyl v w$1 * ns_pfpol_cd u 1 3 w +
           ns_pfpol_cyl v w$2 / fstcart w$1 * ns_pfpol_cd u 4 3 w +
           ns_pfpol_cyl v w$3 * ns_pfpol_cd u 2 3 w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `w:real^(3,1)finite_sum`] NS_PF_POLAR_POL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_POLAR_CD; VSUM_3; ARITH] THEN NS_PF_POLAR_POLAR_TAC);;

(* ------------------------------------------------------------------------- *)
(* The time slot: chart T = (1 - t) / Q, so d_t = Q^(-1-h) cop_t along the   *)
(* graph.                                                                     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_CHART_FST_PD3 = prove
 (`!h n (w:real^(3,1)finite_sum).
     partial_derivative 3 (\w. ns_chart h n (fstcart w)) w = --inv(ns_bQ n) % basis 3`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\w:real^(3,1)finite_sum. ns_chart h n (fstcart w)) =
                (\w. vector[&0; &0; inv(ns_bQ n)] +
                     (\w. vector[inv(sqrt(ns_bQ n)) * fstcart w$1; inv(ns_bQ n rpow ns_dexp h) * fstcart w$2;
                                 --inv(ns_bQ n) * fstcart w$3]:real^3) w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_chart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `linear (\w:real^(3,1)finite_sum.
                  vector[inv(sqrt(ns_bQ n)) * fstcart w$1; inv(ns_bQ n rpow ns_dexp h) * fstcart w$2;
                         --inv(ns_bQ n) * fstcart w$3]:real^3)` ASSUME_TAC THENL
   [REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; FSTCART_ADD; FSTCART_CMUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_ADD; DIFFERENTIABLE_CONST; DIFFERENTIABLE_LINEAR; PARTIAL_DERIVATIVE_ADD;
               PARTIAL_DERIVATIVE_CONST; PARTIAL_DERIVATIVE_LINEAR; VECTOR_ADD_LID; ETA_AX] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH;
           VEC_COMPONENT; NS_PF_SB_FSTCART_BASIS; LE_REFL] THEN
  REAL_ARITH_TAC);;

let NS_PF_WC_GR_POLAR_PD3 = prove
 (`!h n (a:real^2) (f:real^(3,2)finite_sum->real^N) (w:real^(3,1)finite_sum).
     &0 < fstcart w$1 /\
     f differentiable (at (ns_pfpol_gr h n a (ns_chart h n (fstcart w))))
     ==> partial_derivative 3 (\w. f(ns_pfpol_gr h n a (ns_chart h n (fstcart w)))) w =
           inv(ns_bQ n * ns_beps h n) % ns_cop_t h n f (ns_pfpol_gr h n a (ns_chart h n (fstcart w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `x = ns_chart h n (fstcart(w:real^(3,1)finite_sum))` THEN
  MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (x:real^3)$1` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[ns_chart; VECTOR_3] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; SQRT_POS_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `x:real^3`] NS_PF_POLAR_GR_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `((f:real^(3,2)finite_sum->real^N) o ns_pfpol_gr h n a) differentiable (at x)`
  ASSUME_TAC THENL [MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `f:real^(3,2)finite_sum->real^N`; `x:real^3`]
                NS_PF_POLAR_GR_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\x. (f:real^(3,2)finite_sum->real^N) (ns_pfpol_gr h n a x)) = f o ns_pfpol_gr h n a`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `w:real^(3,1)finite_sum`] NS_PF_WC_CHART_FST_PD) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^(3,1)finite_sum. (f:real^(3,2)finite_sum->real^N) (ns_pfpol_gr h n a (ns_chart h n (fstcart w)))) =
                (f o ns_pfpol_gr h n a) o (\w:real^(3,1)finite_sum. ns_chart h n (fstcart w))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^(3,1)finite_sum. ns_chart h n (fstcart w)) differentiable (at w) /\
                ((f:real^(3,2)finite_sum->real^N) o ns_pfpol_gr h n a) differentiable
                  (at ((\w:real^(3,1)finite_sum. ns_chart h n (fstcart w)) w))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_CHAIN th]) THEN
  ASM_REWRITE_TAC[NS_PF_WC_CHART_FST_PD3] THEN
  MP_TAC(ISPECL [`(f:real^(3,2)finite_sum->real^N) o ns_pfpol_gr h n a`; `x:real^3`]
                NS_PF_POLAR_FD_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_CMUL th]) THEN
  REWRITE_TAC[GSYM partial_derivative; o_THM] THEN
  SUBGOAL_THEN `~(ns_beps h n = &0) /\ ~(ns_bQ n = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_beps] THEN ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative 3 ((f:real^(3,2)finite_sum->real^N) o ns_pfpol_gr h n a) x =
                --inv(ns_beps h n) % ns_cop_t h n f (ns_pfpol_gr h n a x)` SUBST1_TAC THENL
   [UNDISCH_TAC `--ns_beps h n % partial_derivative 3 ((f:real^(3,2)finite_sum->real^N) o ns_pfpol_gr h n a) x =
                 ns_cop_t h n f (ns_pfpol_gr h n a x)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG] THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; VECTOR_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC; REAL_INV_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

(* Polar time slot of Re(K(graph point) e^(i N theta)).                     *)
let NS_PF_WC_MOD_POLAR_PD3 = prove
 (`!h n (a:real^2) (Kf:real^(3,2)finite_sum->complex) N (w:real^(3,1)finite_sum).
     &0 < fstcart w$1 /\
     Kf differentiable (at (ns_pfpol_gr h n a (ns_chart h n (fstcart w))))
     ==> drop(partial_derivative 3
                (\w. lift(Re(Kf (ns_pfpol_gr h n a (ns_chart h n (fstcart w))) *
                             cexp(ii * Cx(N * drop(sndcart w)))))) w) =
         Re(Cx(inv(ns_bQ n * ns_beps h n)) *
            ns_cop_t h n Kf (ns_pfpol_gr h n a (ns_chart h n (fstcart w))) *
            cexp(ii * Cx(N * drop(sndcart w))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `Kf:real^(3,2)finite_sum->complex`;
                 `w:real^(3,1)finite_sum`] NS_PF_WC_GR_POLAR_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `Kf:real^(3,2)finite_sum->complex`;
                 `w:real^(3,1)finite_sum`] NS_PF_WC_GR_POLAR_PD3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `phi = \w:real^(3,1)finite_sum. N % sndcart w` THEN
  SUBGOAL_THEN `(phi:real^(3,1)finite_sum->real^1) differentiable (at w) /\
                partial_derivative 3 phi w = vec 0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "phi" THEN
    SIMP_TAC[DIFFERENTIABLE_CMUL; DIFFERENTIABLE_LINEAR; LINEAR_SNDCART; ETA_AX] THEN
    MP_TAC(ISPECL [`3`; `N:real`; `sndcart:real^(3,1)finite_sum->real^1`; `w:real^(3,1)finite_sum`]
                  PARTIAL_DERIVATIVE_CMUL) THEN
    SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_SNDCART; ETA_AX; NS_PF_GRAPH_SNDCART_PD; ARITH_EQ] THEN
    DISCH_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^(3,1)finite_sum. cexp(ii * Cx(N * drop(sndcart w))) =
                                         cexp(ii * Cx(drop((phi:real^(3,1)finite_sum->real^1) w)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "phi" THEN REWRITE_TAC[DROP_CMUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`phi:real^(3,1)finite_sum->real^1`; `w:real^(3,1)finite_sum`; `3`] NS_PF_WC_PD_CEXP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:real^(3,1)finite_sum. (Kf:real^(3,2)finite_sum->complex) (ns_pfpol_gr h n a (ns_chart h n (fstcart w)))`;
                 `\w:real^(3,1)finite_sum. cexp(ii * Cx(drop((phi:real^(3,1)finite_sum->real^1) w)))`;
                 `w:real^(3,1)finite_sum`; `3`] NS_PF_WC_PD_CMUL_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:real^(3,1)finite_sum. (Kf:real^(3,2)finite_sum->complex) (ns_pfpol_gr h n a (ns_chart h n (fstcart w))) *
                                         cexp(ii * Cx(drop((phi:real^(3,1)finite_sum->real^1) w)))`;
                 `w:real^(3,1)finite_sum`; `3`] NS_PF_WC_PD_RE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
  ASM_REWRITE_TAC[DROP_VEC; COMPLEX_CMUL] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* Time chart operator of a modulated amplitude, and of the phase remainder.*)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_COP_MOD_T = prove
 (`!h n (C:real^(3,2)finite_sum->complex) (phi:real^(3,2)finite_sum->real^1) p.
     C differentiable (at p) /\ phi differentiable (at p)
     ==> ns_cop_t h n (\p. C p * cexp(ii * Cx(drop(phi p)))) p =
         (ns_cop_t h n C p + C p * ii * Cx(drop(ns_cop_t h n phi p))) * cexp(ii * Cx(drop(phi p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(GEN `i:num` (ISPECL [`C:real^(3,2)finite_sum->complex`; `phi:real^(3,2)finite_sum->real^1`;
                              `p:real^(3,2)finite_sum`; `i:num`] NS_PF_WC_PD_MOD)) THEN
  ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_cop_t; ns_tdir] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_CMUL; DROP_ADD; DROP_CMUL; DROP_NEG; CX_ADD; CX_MUL; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

print_string "NS_PF_WC_G1_LOADED\n";;

(* ========================================================================= *)
(* Fragment g2: wave-class glue.  Domain facts of the W classes for any     *)
(* positive envelope (no bound P <= 1 needed); exponent monotonicity and    *)
(* sums (adapted from NS_PF_CORE_WCLS_ALPHA / _ADD / _CUT_ALPHA / _CUT_ADD   *)
(* of ns_pf_cycle_core.ml, with P > 0 in place of P in (0,1]); descent of    *)
(* sums and of zero; complex conjugation; iterated partials of a linear      *)
(* image (copied from NS_PF_SB_ITER_LINEAR_IMAGE of ns_pf_sb_basejets.ml).   *)
(* ========================================================================= *)

let NS_PF_WC_ITER_LINEAR_IMAGE = prove
 (`!l s (f:real^M->real^N) (L:real^N->real^P).
     open s /\ smooth_map_on s f /\ linear L
     ==> !y. y IN s ==> iterated_partial l (\x. L(f x)) y = L(iterated_partial l f y)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h (\x. (L:real^N->real^P)(iterated_partial t (f:real^M->real^N) x)) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. (L:real^N->real^P)(iterated_partial t (f:real^M->real^N) x)) =
                L o iterated_partial t f` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `iterated_partial t (f:real^M->real^N) differentiable at y` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; DIFFERENTIABLE_LINEAR] THEN
  SUBGOAL_THEN `frechet_derivative (L:real^N->real^P) (at (iterated_partial t (f:real^M->real^N) y)) = L`
    SUBST1_TAC THENL
   [MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR];
    REFL_TAC]);;

(* The domain facts of the W classes, for any nonnegative envelope.          *)
let NS_PF_WC_WDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) P lab p.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 <= P lab v) /\
     p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
               &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
     ==> lab IN ns_labels c g /\ ns69g_n0 g <= ns_lband lab /\ p IN ns_cshell c /\
         p IN ns_Ecl c g lab /\ &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\
         &0 <= sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `\(lab:num#(int#int#int)#bool) (v:real). &1`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_WDOM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[SQRT_POS_LE]);;

let NS_PF_WC_WDOM_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) P.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 <= P lab v)
     ==> (!lab p. p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                            &0 <= ns_vcoord c g lab (sndcart p) /\
                            ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
                  ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\
                      &0 <= sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))) /\
         (!lab. &0 < ns_beps (ns69_h c) (ns_lband lab) /\ ns_beps (ns69_h c) (ns_lband lab) <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_WC_WDOM) THEN
    ASM_SIMP_TAC[];
    GEN_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_BEPS THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN ASM_REWRITE_TAC[]]);;

let NS_PF_WC_WCLS_ALPHA = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 <= P lab v) /\
     beta <= alpha /\ ns_wcls c g P alpha a
     ==> ns_wcls c g P beta a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`]
    NS_PF_WC_WDOM_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ALPHA THEN EXISTS_TAC `alpha:real` THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let NS_PF_WC_WCLS_ADD = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ (!lab v. &0 <= P lab v) /\
     ns_wcls c g P alpha a /\ ns_wcls c g P alpha b
     ==> ns_wcls c g P alpha (\lab p. a lab p + b lab p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "wa"))
     (CONJUNCTS_THEN2 (LABEL_TAC "b") (LABEL_TAC "wb"))))))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "a" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    USE_THEN "b" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; ETA_AX];
      ASM_SIMP_TAC[VECTOR_ADD_LID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`]
    NS_PF_WC_WDOM_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN REPEAT CONJ_TAC THEN
      FIRST [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
             ASM_MESON_TAC[NS_PF_CLASSES_ECL_EDOM; SUBSET];
             ASM_MESON_TAC[]];
      REWRITE_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]];
    REPEAT GEN_TAC THEN BETA_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o
      check (fun th -> is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
                        is_imp(snd(strip_forall(concl th))))) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let NS_PF_WC_WCLS_CUT_ALPHA = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 <= P lab v) /\
     beta <= alpha /\ ns_wcls_cut c g P alpha a
     ==> ns_wcls_cut c g P beta a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls_cut] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `alpha:real` THEN ASM_REWRITE_TAC[]);;

let NS_PF_WC_CDESC_ADD = prove
 (`!(c:ns69ctx) lab (a:real^(3,2)finite_sum->real^N) b.
     ns_cdesc c lab a /\ ns_cdesc c lab b ==> ns_cdesc c lab (\p. a p + b p)`,
  REWRITE_TAC[ns_cdesc] THEN SIMP_TAC[]);;

let NS_PF_WC_CDESC_ZERO = prove
 (`!(c:ns69ctx) lab. ns_cdesc c lab (\p:real^(3,2)finite_sum. vec 0:real^N)`,
  REWRITE_TAC[ns_cdesc]);;

let NS_PF_WC_WCLS_CUT_ADD = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ (!lab v. &0 <= P lab v) /\
     ns_wcls_cut c g P alpha a /\ ns_wcls_cut c g P alpha b
     ==> ns_wcls_cut c g P alpha (\lab p. a lab p + b lab p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls_cut] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_WC_CDESC_ADD THEN ASM_SIMP_TAC[ETA_AX]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o
         SPEC `lab:num#(int#int#int)#bool` o check (fun th -> is_forall(concl th) &&
           is_imp(snd(dest_forall(concl th))) &&
           lhand(snd(dest_forall(concl th))) = `lab IN ns_labels c g`))) THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    MP_TAC(ISPECL [`(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab`;
                   `(b:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab`] NS_PF_CLASSES_ZPER_ADD) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[VECTOR_ADD_LID]]);;

(* ------------------------------------------------------------------------- *)
(* Complex conjugation.                                                      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_CNJ_VEC0 = prove
 (`cnj(vec 0) = vec 0`,
  REWRITE_TAC[COMPLEX_VEC_0; CNJ_CX]);;

let NS_PF_WC_WBOUND_CNJ = prove
 (`!(s:A->real^M->bool) U E S lg w alpha (f:A->real^M->complex).
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j)) /\
     ns_wbound s E S lg w alpha f
     ==> ns_wbound s E S lg w alpha (\j x. cnj(f j x))`,
  REWRITE_TAC[ns_wbound] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `b:num` THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `(U:A->real^M->bool) j`; `(f:A->real^M->complex) j`; `cnj`]
                NS_PF_WC_ITER_LINEAR_IMAGE) THEN
  ASM_REWRITE_TAC[LINEAR_CNJ] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[COMPLEX_NORM_CNJ]);;

let NS_PF_WC_ZPER_CNJ = prove
 (`!(f:real^(3,2)finite_sum->complex). ns_zper f ==> ns_zper (\p. cnj(f p))`,
  REWRITE_TAC[ns_zper] THEN SIMP_TAC[]);;

let NS_PF_WC_CDESC_CNJ = prove
 (`!(c:ns69ctx) lab (a:real^(3,2)finite_sum->complex).
     ns_cdesc c lab a ==> ns_cdesc c lab (\p. cnj(a p))`,
  REWRITE_TAC[ns_cdesc] THEN SIMP_TAC[]);;

let NS_PF_WC_SMOOTH_CNJ = prove
 (`!s (f:real^M->complex). open s /\ smooth_map_on s f ==> smooth_map_on s (\x. cnj(f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. cnj((f:real^M->complex) x)) = cnj o f` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[LINEAR_CNJ]);;

let NS_PF_WC_WCLS_CNJ = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ &0 < ns69g_r0 g /\ ns_wcls c g P alpha a
     ==> ns_wcls c g P alpha (\lab p. cnj(a lab p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls] THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o
      check (fun th -> is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_WC_SMOOTH_CNJ THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; ETA_AX];
      ASM_SIMP_TAC[NS_PF_WC_CNJ_VEC0]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_WC_WBOUND_CNJ THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN REPEAT CONJ_TAC THEN
    FIRST [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[NS_PF_CLASSES_ECL_EDOM; SUBSET];
           ASM_MESON_TAC[]];
    REWRITE_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]]);;

let NS_PF_WC_WCLS_CUT_CNJ = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ &0 < ns69g_r0 g /\ ns_wcls_cut c g P alpha a
     ==> ns_wcls_cut c g P alpha (\lab p. cnj(a lab p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls_cut] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_WCLS_CNJ THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o
      check (fun th -> is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
                       can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_zper")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_WC_SMOOTH_CNJ THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_PF_WC_ZPER_CNJ THEN ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[NS_PF_WC_CNJ_VEC0]];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_WC_CDESC_CNJ THEN ASM_SIMP_TAC[ETA_AX]]);;

print_string "NS_PF_WC_G2_LOADED\n";;

(* ========================================================================= *)
(* Fragment g3: the pulse cutoff psi(v / L_s) as a multiplier.  The         *)
(* derivative sequence of psi (bounded: compact support), deck invariance   *)
(* of the pulse coordinate, the jets of the chart pulse coordinate v / L_s  *)
(* (locally affine in H), and the uniform jet bound of psi(v / L_s) over    *)
(* the labels (via NS_JET_BOUND_COMPOSE_REAL).                               *)
(* ========================================================================= *)

let ns_pf_wc_psid = new_definition
 `ns_pf_wc_psid (g:ns69geo) k x =
    drop(iterated_partial (REPLICATE k 1) (lift o ns69g_psi g o drop) (lift x))`;;

let NS_PF_WC_PSID_0 = prove
 (`!(g:ns69geo) x. ns_pf_wc_psid g 0 x = ns69g_psi g x`,
  REWRITE_TAC[ns_pf_wc_psid; REPLICATE; iterated_partial; o_THM; LIFT_DROP]);;

let NS_PF_WC_PSID_DERIV = prove
 (`!(c:ns69ctx) (g:ns69geo) k x.
     ns_geo_base c g
     ==> (ns_pf_wc_psid g k has_real_derivative ns_pf_wc_psid g (SUC k) x) (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (lift o ns69g_psi g o drop)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ALL_TAC] THEN
  ABBREV_TAC `D = iterated_partial (REPLICATE k 1) (lift o ns69g_psi g o drop)` THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (D:real^1->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN
    ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:real^1->real^1) differentiable (at (lift x))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT] THEN
  SUBGOAL_THEN `lift o ns_pf_wc_psid g k o drop = (D:real^1->real^1)` SUBST1_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pf_wc_psid; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `(\h:real^1. ns_pf_wc_psid g (SUC k) x % h) = frechet_derivative D (at (lift x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_wc_psid; REPLICATE; iterated_partial] THEN
    ASM_REWRITE_TAC[partial_derivative] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_POLAR_FD_LINEAR) THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_LIFT] THEN X_GEN_TAC `y:real` THEN
    SUBGOAL_THEN `lift y = y % basis 1` SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; DIMINDEX_1; FORALL_1; LIFT_COMPONENT; VECTOR_MUL_COMPONENT;
               BASIS_COMPONENT; ARITH] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_CMUL th]) THEN
    REWRITE_TAC[VECTOR_MUL_ASSOC; GSYM DROP_EQ; DROP_CMUL] THEN
    SIMP_TAC[drop; BASIS_COMPONENT; DIMINDEX_1; ARITH; VECTOR_MUL_COMPONENT] THEN
    REAL_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]]);;

(* psi vanishes off |s - 1/2| < 1/3, so all its derivatives do; they are     *)
(* continuous, hence bounded.                                                 *)
let NS_PF_WC_PSID_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) k x.
     ns_geo_base c g /\ &1 / &3 < abs(x - &1 / &2) ==> ns_pf_wc_psid g k x = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_wc_psid] THEN
  SUBGOAL_THEN `!s. ~(ns69g_psi g s = &0) ==> abs(s - &1 / &2) < &1 / &3` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ALL_TAC] THEN
  ABBREV_TAC `e = abs(x - &1 / &2) - &1 / &3` THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`REPLICATE k 1`; `ball(lift x,e)`; `lift o ns69g_psi g o drop`;
                 `\y:real^1. vec 0:real^1`] NS_JET_ITERATED_PARTIAL_LOCAL_OPEN) THEN
  REWRITE_TAC[OPEN_BALL] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:real^1` THEN REWRITE_TAC[IN_BALL; o_THM; dist] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
    ASM_CASES_TAC `ns69g_psi g (drop y) = &0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `drop y` o check (is_forall o concl)) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `norm(lift x - y) < e` THEN EXPAND_TAC "e" THEN
    REWRITE_TAC[NORM_REAL; GSYM drop; DROP_SUB; LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `lift x`) THEN ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN COND_CASES_TAC THEN
  REWRITE_TAC[DROP_VEC]);;

let NS_PF_WC_PSID_BOUNDED = prove
 (`!(c:ns69ctx) (g:ns69geo) m.
     ns_geo_base c g
     ==> ?B. &0 <= B /\ !k x. k <= m ==> abs(ns_pf_wc_psid g k x) <= B`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. ?Bk. &0 <= Bk /\ !x. abs(ns_pf_wc_psid g k x) <= Bk` MP_TAC THENL
   [X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN `ns_pf_wc_psid g k real_continuous_on real_interval[-- &1,&2]` MP_TAC THENL
     [MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN
      REWRITE_TAC[real_differentiable_on] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      EXISTS_TAC `ns_pf_wc_psid g (SUC k) x` THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC NS_PF_WC_PSID_DERIV THEN EXISTS_TAC `c:ns69ctx` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`ns_pf_wc_psid g k`; `real_interval[-- &1,&2]`] REAL_COMPACT_CONTINUOUS_IMAGE) THEN
    ASM_REWRITE_TAC[REAL_COMPACT_INTERVAL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
    DISCH_THEN(X_CHOOSE_TAC `B0:real`) THEN EXISTS_TAC `abs B0` THEN
    REWRITE_TAC[REAL_ABS_POS] THEN X_GEN_TAC `x:real` THEN
    ASM_CASES_TAC `&1 / &3 < abs(x - &1 / &2)` THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `k:num`; `x:real`] NS_PF_WC_PSID_ZERO) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ANTS_TAC THENL
       [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `Bk:num->real`) THEN
  EXISTS_TAC `sum(0..m) Bk` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `x:real`] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(Bk:num->real) k` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`{k:num}`; `0..m`; `Bk:num->real`] SUM_SUBSET_SIMPLE) THEN
  REWRITE_TAC[FINITE_NUMSEG; SUM_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SUBSET; IN_SING; IN_NUMSEG; IN_DIFF] THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC);;

print_string "NS_PF_WC_G3A_LOADED\n";;

(* The rectangle pair, hence the pulse coordinate, is Z^2-periodic in H.     *)
let NS_PF_WC_RPAIR_ZPER = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) k.
     ns_zvec k ==> ns_rpair c g lab (H + k) = ns_rpair c g lab H`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rpair] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `pr:real#real` THEN
  REWRITE_TAC[NS_PF_SB_PH_JPOW_ADD] THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  SUBGOAL_THEN `ns_zvec (ns_Jpow d (k:real^2))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_JPOW]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `k':real^2` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `k' - ns_Jpow d (k:real^2)` THEN ASM_SIMP_TAC[NS_PF_SB_PH_ZVEC_SUB] THEN
    UNDISCH_TAC `ns_Jpow d H + ns_Jpow d k =
                 ns69g_cen g lab + FST pr % ns_vr + SND pr % ns_vt + (k':real^2)` THEN
    VECTOR_ARITH_TAC;
    EXISTS_TAC `k' + ns_Jpow d (k:real^2)` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ns_zvec (k':real^2)` THEN UNDISCH_TAC `ns_zvec (ns_Jpow d (k:real^2))` THEN
      SIMP_TAC[ns_zvec; VECTOR_ADD_COMPONENT; INTEGER_CLOSED];
      UNDISCH_TAC `ns_Jpow d (H:real^2) =
                   ns69g_cen g lab + FST pr % ns_vr + SND pr % ns_vt + (k':real^2)` THEN
      VECTOR_ARITH_TAC]]);;

let NS_PF_WC_VCOORD_ZPER = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) k.
     ns_zvec k ==> ns_vcoord c g lab (H + k) = ns_vcoord c g lab H`,
  SIMP_TAC[ns_vcoord; NS_PF_WC_RPAIR_ZPER]);;

(* Iterated partials of an affine map: the linear part for one derivative,  *)
(* zero for more.                                                            *)
let NS_PF_WC_AFFINE_ITER = prove
 (`!(L:real^M->real^N) c0 l.
     linear L /\ ~(l = [])
     ==> iterated_partial l (\x. c0 + L x) =
         (\x. if LENGTH l = 1 then L(basis(HD l)) else vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (\x:real^M. c0 + (L:real^M->real^N) x) = (\x. L(basis i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^M` THEN
    ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; DIFFERENTIABLE_CONST; DIFFERENTIABLE_LINEAR; ETA_AX;
                 PARTIAL_DERIVATIVE_CONST; PARTIAL_DERIVATIVE_LINEAR; VECTOR_ADD_LID];
    ALL_TAC] THEN
  UNDISCH_TAC `~(l:num list = [])` THEN SPEC_TAC(`l:num list`,`l:num list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  ASM_CASES_TAC `t:num list = []` THENL
   [ASM_REWRITE_TAC[iterated_partial; LENGTH; HD; ONE];
    ASM_SIMP_TAC[iterated_partial] THEN
    SUBGOAL_THEN `~(LENGTH (CONS (h:num) t) = 1)` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[LENGTH; ONE; SUC_INJ; LENGTH_EQ_NIL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^M` THEN
    ASM_CASES_TAC `LENGTH (t:num list) = 1` THEN ASM_REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]]);;

(* The jets of the chart pulse coordinate v / L_s: bounded by 6^d / r0.      *)
let NS_PF_WC_VLS_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (p:real^(3,2)finite_sum) l.
     ns_slot_system c g /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ALL (\i. 1 <= i /\ i <= 5) l /\ ~(l = [])
     ==> norm(iterated_partial l (\p. lift(ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) p) <=
         &6 pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) / ns69g_r0 g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `H0 = sndcart(p:real^(3,2)finite_sum)` THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H0:real^2`]
         NS_PF_SB_PH_ORECT_LOCAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_cband (ns69_h c) (ns_lband lab) * ns_Ls c g lab = &2 * ns69g_r0 g` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Ls] THEN UNDISCH_TAC `&0 < ns_cband (ns69_h c) (ns_lband lab)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `L = \q:real^(3,2)finite_sum.
                    lift(ns_pf_sb_cb (ns_Jpow d (sndcart q)) /
                         (ns_cband (ns69_h c) (ns_lband lab) * ns_Ls c g lab))` THEN
  SUBGOAL_THEN `linear (L:real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    REWRITE_TAC[linear; SNDCART_ADD; SNDCART_CMUL; NS_PF_SB_PH_JPOW_ADD; NS_PF_SB_PH_JPOW_CMUL;
                NS_PF_SB_PH_CACB_LINEAR; GSYM LIFT_ADD; GSYM LIFT_CMUL] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ABBREV_TAC `c0 = lift(ns_vcoord c g lab H0 / ns_Ls c g lab) - (L:real^(3,2)finite_sum->real^1) p` THEN
  MP_TAC(ISPECL [`l:num list`; `{q:real^(3,2)finite_sum | sndcart q IN ball(H0,e)}`;
                 `\q:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab)`;
                 `\q:real^(3,2)finite_sum. c0 + (L:real^(3,2)finite_sum->real^1) q`]
                NS_JET_ITERATED_PARTIAL_LOCAL_OPEN) THEN
  ANTS_TAC THENL
   [SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; OPEN_BALL] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM; IN_BALL] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)` o check (is_forall o concl)) THEN
    ANTS_TAC THENL [ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[GSYM dist]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MAP_EVERY EXPAND_TAC ["c0"; "L"] THEN
    REWRITE_TAC[GSYM LIFT_SUB; GSYM LIFT_ADD; LIFT_EQ] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VECTOR_SUB; NS_PF_SB_PH_JPOW_ADD; NS_PF_SB_PH_JPOW_CMUL; VECTOR_NEG_MINUS1;
                NS_PF_SB_PH_CACB_LINEAR] THEN
    UNDISCH_TAC `ns_cband (ns69_h c) (ns_lband lab) * ns_Ls c g lab = &2 * ns69g_r0 g` THEN
    UNDISCH_TAC `&0 < ns_cband (ns69_h c) (ns_lband lab)` THEN
    UNDISCH_TAC `&0 < ns69g_r0 g` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; CENTRE_IN_BALL] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NS_PF_WC_AFFINE_ITER] THEN COND_CASES_TAC THEN
  REWRITE_TAC[NORM_0] THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC] THEN
  EXPAND_TAC "L" THEN REWRITE_TAC[NORM_LIFT] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN
  SUBGOAL_THEN `abs(&2 * ns69g_r0 g) = &2 * ns69g_r0 g` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < r ==> &0 < &2 * r`] THEN
  SUBGOAL_THEN `&6 pow d / ns69g_r0 g * (&2 * ns69g_r0 g) = &2 * &6 pow d` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < ns69g_r0 g` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ABBREV_TAC `u = sndcart(basis (HD l):real^(3,2)finite_sum)` THEN
  SUBGOAL_THEN `abs((u:real^2)$1) <= &1 /\ abs(u$2) <= &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    MP_TAC(ISPEC `sndcart(basis (HD l):real^(3,2)finite_sum)` COMPONENT_LE_NORM) THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th)) THEN
    REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    MP_TAC(ISPEC `basis (HD l):real^(3,2)finite_sum` NORM_SNDCART) THEN
    SUBGOAL_THEN `norm(basis (HD l):real^(3,2)finite_sum) <= &1` MP_TAC THENL
     [ASM_CASES_TAC `1 <= HD l /\ HD l <= dimindex(:(3,2)finite_sum)` THENL
       [ASM_SIMP_TAC[NORM_BASIS; REAL_LE_REFL];
        SUBGOAL_THEN `basis (HD l):real^(3,2)finite_sum = vec 0` SUBST1_TAC THENL
         [REWRITE_TAC[BASIS_EQ_0; IN_NUMSEG] THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[NORM_0] THEN REAL_ARITH_TAC]];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`d:num`; `u:real^2`; `&1`] NS_PF_SB_PH_JPOW_BOUND) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `ns_Jpow d (u:real^2)` NS_PF_SB_PH_CACB_BOUND) THEN REAL_ARITH_TAC);;

print_string "NS_PF_WC_G3B_LOADED\n";;

(* Uniform jets of the pulse cutoff psi(v / L_s) on the enlarged rectangle.  *)
let NS_PF_WC_PSIV_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) m.
     ns_geo_base c g /\ ns_slot_system c g
     ==> ?C. &0 <= C /\
             !lab. ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab) <= 2
                   ==> ns_jet_bound m {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
                         (\p. lift(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab))) C`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:(3,2)finite_sum`,`:M`] (SPEC `m:num` NS_JET_BOUND_COMPOSE_REAL)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comp"))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `m:num`] NS_PF_WC_PSID_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C0 * B * (&1 + &36 / ns69g_r0 g) pow m` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN
    SUBGOAL_THEN `&0 <= &36 / ns69g_r0 g` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  ABBREV_TAC `s = {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
  SUBGOAL_THEN `open (s:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; NS_PF_SB_PH_ORECT_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab))) =
                (\p. lift(ns_pf_wc_psid g 0 (drop((\p. lift(ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) p))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NS_PF_WC_PSID_0; LIFT_DROP]; ALL_TAC] THEN
  USE_THEN "comp" (MP_TAC o ISPECL
    [`s:real^(3,2)finite_sum->bool`; `(:real)`;
     `\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)`;
     `ns_pf_wc_psid g`; `&36 / ns69g_r0 g`; `B:real`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[REAL_OPEN_UNIV; IN_UNIV] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) =
                  (\p. inv(ns_Ls c g lab) % lift(ns_vcoord c g lab (sndcart p)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL] THEN GEN_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "s" THEN ASM_SIMP_TAC[NS_PF_SB_PH_VCOORD_SMOOTH];
    REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_WC_PSID_DERIV THEN EXISTS_TAC `c:ns69ctx` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
      `&6 pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) / ns69g_r0 g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_WC_VLS_JETS THEN UNDISCH_TAC `(x:real^(3,2)finite_sum) IN s` THEN
      EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex (:(3,2)finite_sum)) l` THEN
      REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH];
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
      TRANS_TAC REAL_LE_TRANS `&6 pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC]];
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC]);;

print_string "NS_PF_WC_G3C_LOADED\n";;

(* ========================================================================= *)
(* Fragment g4: chart-local descent tools and the pulse cutoff of a wave    *)
(* amplitude.  The block NS_PF_WC_XN_MONO1 .. NS_PF_WC_CDESC_FST is copied,  *)
(* with renaming (NS_PF_COV_ to NS_PF_WC_), from ns_pf_cov_l77.ml:           *)
(* monotonicity of the levels i(n) from band 4, integrality of               *)
(* the neighbouring deck shifts at a label's level (bands >= 8), deck       *)
(* invariance of the rectangle pair and of the phase normal, descent of     *)
(* partials, tdir and of functions of the slow point.  Then: the pulse      *)
(* cutoff psi(v / L_s) multiplier (uniform jets for bands >= 6) and the     *)
(* key lemma NS_PF_WC_PSI_CUT: psi(v / L_s) a is a cut wave amplitude when   *)
(* a is a W-class amplitude with transverse support, vanishing off E+, Z^2   *)
(* periodic and chart-locally descending.                                    *)
(* ========================================================================= *)

let NS_PF_WC_XN_MONO1 = prove
 (`!h k. &0 <= h /\ h <= &1 /\ 4 <= k
         ==> ns_bQ k rpow (--(&1 + h)) / ns_bS k <=
             ns_bQ (k + 1) rpow (--(&1 + h)) / ns_bS (k + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_LABELS_BQ_RPOW; ns_bS; REAL_POW_ADD; GSYM REAL_OF_NUM_ADD; REAL_POW_1] THEN
  MP_TAC(SPEC `h:real` NS_PF_LABELS_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`&2 rpow (&1 + h)`, `ga:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&4 <= &k` MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SPEC_TAC(`&k`, `x:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ga pow k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_LABELS_DIV_LE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x + &1) pow 2 <= ga * x pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * x pow 2 <= ga * x pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN `&4 * x <= x * x` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ga pow k * (x + &1) pow 2 <= ga pow k * ga * x pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; REAL_ARITH_TAC]);;

let NS_PF_WC_XN_MONO = prove
 (`!h k d. &0 <= h /\ h <= &1 /\ 4 <= k
           ==> ns_bQ k rpow (--(&1 + h)) / ns_bS k <=
               ns_bQ (k + d) rpow (--(&1 + h)) / ns_bS (k + d)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; REAL_LE_REFL] THEN
  DISCH_TAC THEN TRANS_TAC REAL_LE_TRANS `ns_bQ (k + d) rpow (--(&1 + h)) / ns_bS (k + d)` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ADD1] THEN MATCH_MP_TAC NS_PF_WC_XN_MONO1 THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let NS_PF_WC_ILEV_MONO = prove
 (`!h m1 m2. &0 <= h /\ h <= &1 /\ 4 <= m1 /\ m1 <= m2 ==> ns_ilev h m1 <= ns_ilev h m2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `m1:num`] NS_PF_LABELS_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `m2:num`] NS_PF_LABELS_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `m1:num`; `m2 - m1:num`] NS_PF_WC_XN_MONO) THEN
  SUBGOAL_THEN `m1 + (m2 - m1) = m2 /\ 4 <= m2` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LT_SUC_LE] THEN
  SUBGOAL_THEN `ns_Tg pow (ns_ilev h m1) < ns_Tg pow (SUC(ns_ilev h m2))` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LT; REAL_NOT_LT] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN
  ASM_REWRITE_TAC[] THEN MP_TAC NS_PF_LABELS_TG THEN REAL_ARITH_TAC);;

let NS_PF_WC_JPOW_JIPOW_SUB = prove
 (`!e e' (k:real^2). e <= e' ==> ns_Jpow e' (ns_Jipow e k) = ns_Jpow (e' - e) k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_Jpow e' (ns_Jipow e (k:real^2)) = ns_Jpow ((e' - e) + e) (ns_Jipow e k)`
  SUBST1_TAC THENL [AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_LABELS_JPOW_COMPOSE] THEN REWRITE_TAC[NS_PF_CLASSES_JPOW_JIPOW]);;

let NS_PF_WC_DECK_ZVEC = prove
 (`!h l n (k:real^2).
     &0 <= h /\ h <= &1 /\ 8 <= l /\ l <= n + 2 /\ n <= l + 2 /\ ns_zvec k
     ==> ns_zvec (ns_Jpow (ns_ilev h l - ns_clev h l) (ns_Jipow (ns_clev h n - ns_clev h l) k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_clev h n - ns_clev h l <= ns_ilev h l - ns_clev h l` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_clev h n <= ns_ilev h l` MP_TAC THENL
     [REWRITE_TAC[ns_clev] THEN MATCH_MP_TAC NS_PF_WC_ILEV_MONO THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_WC_JPOW_JIPOW_SUB] THEN MATCH_MP_TAC NS_PF_LABELS_JPOW_ZVEC THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_WC_RPAIR_DECK = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) d.
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) d)
     ==> ns_rpair c g lab (H + d) = ns_rpair c g lab H`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rpair] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `pr:real#real` THEN
  REWRITE_TAC[NS_PF_SB_PH_JPOW_ADD] THEN
  ABBREV_TAC `b = ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) (d:real^2)` THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `k - b:real^2` THEN ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H + b =
                 ns69g_cen g lab + FST pr % ns_vr + SND pr % ns_vt + k` THEN VECTOR_ARITH_TAC;
    EXISTS_TAC `k + b:real^2` THEN ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + FST pr % ns_vr + SND pr % ns_vt + k` THEN VECTOR_ARITH_TAC]);;

(* The pulse coordinate and the phase normal are deck invariant.             *)
let NS_PF_WC_VCOORD_DECK = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) n k.
     ns69_fixed c /\ 8 <= ns_lband lab /\ ns_lband lab <= n + 2 /\ n <= ns_lband lab + 2 /\ ns_zvec k
     ==> ns_vcoord c g lab (H + ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k) =
         ns_vcoord c g lab H`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  REWRITE_TAC[ns_vcoord] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`;
                 `ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k`]
         NS_PF_WC_RPAIR_DECK) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_DECK_ZVEC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    SIMP_TAC[]]);;

let NS_PF_WC_LNORM_DECK = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) n k.
     ns69_fixed c /\ 8 <= ns_lband lab /\ ns_lband lab <= n + 2 /\ n <= ns_lband lab + 2 /\ ns_zvec k
     ==> ns_lnorm c g us lab
           (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k) p) =
         ns_lnorm c g us lab p`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_lnorm; ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ASM_SIMP_TAC[NS_PF_WC_VCOORD_DECK]);;

let NS_PF_WC_CHART_UNCHART = prove
 (`!h n l (x:real^3).
     ns_chart h n (ns_unchart h l x) =
     vector[(sqrt(ns_bQ l) / sqrt(ns_bQ n)) * x$1;
            (ns_bQ l rpow ns_dexp h / ns_bQ n rpow ns_dexp h) * x$2;
            (ns_bQ l / ns_bQ n) * x$3]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_chart; ns_unchart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; real_div] THEN
  REPEAT CONJ_TAC THEN CONV_TAC REAL_RING);;

let NS_PF_WC_CDESC_OPEN = prove
 (`!(c:ns69ctx) n l.
     ns69_fixed c
     ==> open {q:real^(3,2)finite_sum |
                 ns_chart (ns69_h c) n (ns_unchart (ns69_h c) l (fstcart q)) IN ns_cdom (ns69_h c)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_WC_CHART_UNCHART] THEN
  ABBREV_TAC `a1 = sqrt(ns_bQ l) / sqrt(ns_bQ n)` THEN
  ABBREV_TAC `a2 = ns_bQ l rpow ns_dexp (ns69_h c) / ns_bQ n rpow ns_dexp (ns69_h c)` THEN
  ABBREV_TAC `a3 = ns_bQ l / ns_bQ n` THEN
  MP_TAC(ISPECL [`\q:real^(3,2)finite_sum. vector[a1 * fstcart q$1; a2 * fstcart q$2;
                                                  a3 * fstcart q$3]:real^3`;
                 `ns_cdom (ns69_h c)`] CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
    REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; FSTCART_ADD; FSTCART_CMUL] THEN
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_CLASSES_OPEN_CDOM THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_WC_PARTIAL_SHIFT_INV = prove
 (`!(f:real^(3,2)finite_sum->real^N) d A p i.
     open A /\ p IN A /\ (!q. q IN A ==> f (ns_tshift d q) = f q)
     ==> partial_derivative i f (ns_tshift d p) = partial_derivative i f p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_CLASSES_TSHIFT_ADD; NS_PF_CLASSES_TRANSLATE_PARTIAL] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `A:real^(3,2)finite_sum->bool` THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[NS_PF_CLASSES_TSHIFT_ADD]) THEN
  ASM_SIMP_TAC[]);;

let NS_PF_WC_CDESC_PARTIAL = prove
 (`!(c:ns69ctx) lab (f:real^(3,2)finite_sum->real^N) i.
     ns69_fixed c /\ ns_cdesc c lab f ==> ns_cdesc c lab (partial_derivative i f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cdesc] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`; `k:real^2`] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_PARTIAL_SHIFT_INV THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum |
                 ns_chart (ns69_h c) n (ns_unchart (ns69_h c) (ns_lband lab) (fstcart q)) IN
                 ns_cdom (ns69_h c)}` THEN
  ASM_SIMP_TAC[IN_ELIM_THM; NS_PF_WC_CDESC_OPEN]);;

let NS_PF_WC_CDESC_TDIR = prove
 (`!(c:ns69ctx) lab (f:real^(3,2)finite_sum->real^N) v.
     ns69_fixed c /\ ns_cdesc c lab f ==> ns_cdesc c lab (ns_tdir v f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_cdesc c lab (partial_derivative 4 (f:real^(3,2)finite_sum->real^N)) /\
                ns_cdesc c lab (partial_derivative 5 f)` MP_TAC THENL
   [ASM_SIMP_TAC[NS_PF_WC_CDESC_PARTIAL]; ALL_TAC] THEN
  REWRITE_TAC[ns_cdesc; ns_tdir] THEN SIMP_TAC[]);;

let NS_PF_WC_CDESC_FST = prove
 (`!(c:ns69ctx) lab (f:real^(3,2)finite_sum->real^N).
     (!p q. fstcart p = fstcart q ==> f p = f q) ==> ns_cdesc c lab f`,
  REWRITE_TAC[ns_cdesc; ns_tshift] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[FSTCART_PASTECART]);;

print_string "NS_PF_WC_G4A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The pulse cutoff multiplier.                                              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_DLEV_LE2 = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 6 <= n ==> ns_ilev h n - ns_clev h n <= 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_clev] THEN
  MP_TAC(SPECL [`h:real`; `n - 2`; `n:num`] NS_PF_LABELS_ILEV_LIP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ARITH_TAC]);;

let NS_PF_WC_PSIV_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_geo_base c g /\ ns_slot_system c g
     ==> smooth_map_on {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
           (\p. lift(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab))) =
                (lift o ns69g_psi g o drop) o (\p. inv(ns_Ls c g lab) % lift(ns_vcoord c g lab (sndcart p)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_CMUL; LIFT_DROP] THEN GEN_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; NS_PF_SB_PH_ORECT_OPEN; OPEN_UNIV; SUBSET_UNIV] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; NS_PF_SB_PH_ORECT_OPEN] THEN
    ASM_SIMP_TAC[NS_PF_SB_PH_VCOORD_SMOOTH];
    UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]]);;

(* The multiplier family psi(v / L_s) is in the wave weights' class 0 with  *)
(* weight 1 (bands >= 6).                                                    *)
let NS_PF_WC_PSI_WBOUND = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us /\ 6 <= ns69g_n0 g
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c) (\lab p. &1) (&0)
                   (\lab p. Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `LENGTH(l:num list)`] NS_PF_WC_PSIV_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `0`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[RPOW_0; real_pow; REAL_MUL_RID] THEN
  SUBGOAL_THEN `sndcart(p:real^(3,2)finite_sum) IN ns_orect c g (&2 * ns69g_r0 g) lab` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[ns_Edom; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`;
                 `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}`;
                 `\p:real^(3,2)finite_sum. lift(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab))`;
                 `\v:real^1. Cx(drop v)`] NS_PF_WC_ITER_LINEAR_IMAGE) THEN
  ASM_SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; NS_PF_SB_PH_ORECT_OPEN; NS_PF_WC_PSIV_SMOOTH] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_NORM_CX; GSYM NORM_LIFT; LIFT_DROP] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ANTS_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_DLEV_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `lab IN ns_labels c g` THEN UNDISCH_TAC `6 <= ns69g_n0 g` THEN
    REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; LE_REFL]);;

print_string "NS_PF_WC_G4B_LOADED\n";;

(* ========================================================================= *)
(* Fragment g5: the pulse cutoff of a wave amplitude is a cut amplitude.    *)
(* Off the closed rectangle (inside E+) either the transverse coordinate     *)
(* leaves supp chig or the pulse coordinate leaves [0, L_s] where psi = 0.  *)
(* ========================================================================= *)

let NS_PF_WC_GEO_PSI = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns_geo_base c g
     ==> (!s. ~(ns69g_psi g s = &0) ==> abs(s - &1 / &2) < &1 / &3) /\
         (!s. abs(s - &1 / &2) <= &1 / &5 ==> ns69g_psi g s = &1) /\
         (!s. ~(ns69g_chig g s = &0) ==> abs s < ns69g_r0 g)`,
  SIMP_TAC[ns_geo_base]);;

let NS_PF_WC_ORECT_OFF_RECT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2).
     ns_slot_system c g /\ H IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ~(H IN ns_rect c g (ns69g_r0 g) lab)
     ==> ns69g_r0 g < abs(FST(ns_rpair c g lab H)) \/ ns69g_r0 g < abs(SND(ns_rpair c g lab H))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_orect; ns_rect; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real` (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC)))
    ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`;
                 `xi:real`; `et:real`; `k:real^2`] NS_PF_SB_PH_RPAIR_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST; SND] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_THEN(MP_TAC o SPECL [`xi:real`; `et:real`; `k:real^2`]) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_WC_CHIG_CLOSURE = prove
 (`!(c:ns69ctx) (g:ns69geo) s.
     ns_geo_base c g /\ ns69g_r0 g < abs s
     ==> ~(lift s IN closure (IMAGE lift {x:real | ~(ns69g_chig g x = &0)}))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `closure (IMAGE lift {x:real | ~(ns69g_chig g x = &0)}) SUBSET cball(vec 0:real^1,ns69g_r0 g)`
  MP_TAC THENL
   [MATCH_MP_TAC CLOSURE_MINIMAL THEN REWRITE_TAC[CLOSED_CBALL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_CBALL_0; NORM_LIFT] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_WC_GEO_PSI) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:real` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_CBALL_0; NORM_LIFT] THEN DISCH_THEN(MP_TAC o SPEC `lift s`) THEN
    ASM_REWRITE_TAC[NORM_LIFT] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_WC_PSI_ETA = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2).
     ns_geo_base c g /\ ns_slot_system c g /\ ns69g_r0 g < abs(SND(ns_rpair c g lab H))
     ==> ns69g_psi g (ns_vcoord c g lab H / ns_Ls c g lab) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_vcoord c g lab H / ns_Ls c g lab =
                (SND(ns_rpair c g lab H) + ns69g_r0 g) / (&2 * ns69g_r0 g)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_vcoord; ns_Ls] THEN
    UNDISCH_TAC `&0 < ns_cband (ns69_h c) (ns_lband lab)` THEN
    UNDISCH_TAC `&0 < ns69g_r0 g` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_WC_GEO_PSI) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(SND(ns_rpair c g lab H) + ns69g_r0 g) / (&2 * ns69g_r0 g)` o CONJUNCT1) THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `e = SND(ns_rpair c g lab H)` THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < r ==> &0 < &2 * r`; REAL_ARITH `x - &1 / &2 = (&2 * x - &1) / &2`] THEN
  REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NUM; REAL_NOT_LT] THEN
  SUBGOAL_THEN `&2 * (e + ns69g_r0 g) / (&2 * ns69g_r0 g) - &1 = e / ns69g_r0 g` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < ns69g_r0 g` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < r ==> abs r = r`] THEN
  SUBGOAL_THEN `&1 < abs e / ns69g_r0 g` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]; REAL_ARITH_TAC]);;

(* The cutoff of an amplitude with transverse support vanishes on E+ off    *)
(* the closed rectangle.                                                     *)
let NS_PF_WC_PSI_OFFRECT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (a:real^(3,2)finite_sum->complex) p.
     ns_geo_base c g /\ ns_slot_system c g /\ p IN ns_Edom c g lab /\
     ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab) /\
     (~(lift(FST(ns_rpair c g lab (sndcart p))) IN
        closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)})) ==> a p = Cx(&0))
     ==> Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * a p = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `sndcart(p:real^(3,2)finite_sum)`]
         NS_PF_WC_ORECT_OFF_RECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
    SIMP_TAC[ns_Edom; IN_ELIM_THM];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `(a:real^(3,2)finite_sum->complex) p = Cx(&0)` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC NS_PF_WC_CHIG_CLOSURE THEN
      EXISTS_TAC `c:ns69ctx` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[COMPLEX_MUL_RZERO]];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `sndcart(p:real^(3,2)finite_sum)`]
           NS_PF_WC_PSI_ETA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO]]);;

print_string "NS_PF_WC_G5A_LOADED\n";;

(* The complex cutoff multiplier is smooth on the enlarged rectangle.        *)
let NS_PF_WC_PSIV_CSMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_geo_base c g /\ ns_slot_system c g
     ==> smooth_map_on {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
           (\p. Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab))) =
                (\v:real^1. Cx(drop v)) o
                (\p. lift(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN
  ASM_SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; NS_PF_SB_PH_ORECT_OPEN; NS_PF_WC_PSIV_SMOOTH] THEN
  REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL]);;

(* The pulse cutoff of a W-class amplitude with transverse support,          *)
(* vanishing off E+, Z^2-periodic and descending, is a cut amplitude.       *)
let NS_PF_WC_PSI_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us P beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ (!lab v. &0 <= P lab v) /\
     ns_wcls c g P beta a /\
     (!lab. ns_zper (a lab)) /\
     (!lab p. lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
              ~(lift(FST(ns_rpair c g lab (sndcart p))) IN
                closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}))
              ==> a lab p = Cx(&0)) /\
     (!lab p. lab IN ns_labels c g /\ ~(p IN ns_Edom c g lab) ==> a lab p = Cx(&0)) /\
     (!lab. lab IN ns_labels c g ==> ns_cdesc c lab (a lab))
     ==> ns_wcls_cut c g P beta
           (\lab p. Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * a lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `ns_wcls c g P beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)` THEN
  REWRITE_TAC[ns_wcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wa") (LABEL_TAC "wb")) THEN
  (* smoothness of the product on E+ *)
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c g
          ==> smooth_map_on (ns_Edom c g lab)
                (\p. Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
                     (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_SB_CMUL_SMOOTH THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
      ASM_SIMP_TAC[NS_PF_WC_PSIV_CSMOOTH] THEN REWRITE_TAC[SUBSET; ns_Edom; IN_ELIM_THM] THEN
      SIMP_TAC[];
      USE_THEN "wa" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
      SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  (* vanishing off the closed rectangle inside the chart domain *)
  SUBGOAL_THEN
   `!lab p. lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c) /\
            ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab)
            ==> Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
                (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THENL
     [MATCH_MP_TAC NS_PF_WC_PSI_OFFRECT THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wcls_cut; ns_wcls] THEN REPEAT CONJ_TAC THENL
   [(* the W-class clauses *)
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
    USE_THEN "wa" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO];
    (* the bounds: product of the cutoff (class 0, weight 1) and a *)
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_WC_PSI_WBOUND) THEN
    ASM_REWRITE_TAC[ns69_setup] THEN ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`]
                  NS_PF_WC_WDOM_FACTS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`\lab:num#(int#int#int)#bool. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                     &0 <= ns_vcoord c g lab (sndcart p) /\
                                     ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}`;
      `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}`;
      `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
      `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
      `\lab:num#(int#int#int)#bool. ns_shelld c`;
      `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`;
      `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
          sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))`;
      `&0`; `beta:real`; `( * ):complex->complex->complex`;
      `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
          Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab))`;
      `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_CLASSES_WB_BILINEAR) THEN
    REWRITE_TAC[BILINEAR_COMPLEX_MUL; REAL_MUL_LID; REAL_ADD_LID; ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN COND_CASES_TAC THENL
       [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN REPEAT CONJ_TAC THEN
        FIRST
         [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[NS_PF_CLASSES_ECL_EDOM; SUBSET];
          MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
          EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
          ASM_SIMP_TAC[NS_PF_WC_PSIV_CSMOOTH] THEN REWRITE_TAC[SUBSET; ns_Edom; IN_ELIM_THM] THEN
          SIMP_TAC[];
          USE_THEN "wa" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
          SIMP_TAC[]];
        REWRITE_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]];
      REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[REAL_POS] THEN ASM_SIMP_TAC[]];
    (* the cut clauses *)
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(x:real^(3,2)finite_sum) IN ns_Edom c g lab` THENL
       [EXISTS_TAC `ns_Edom c g lab` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; NS_PF_CLASSES_EDOM_LDOM];
        ALL_TAC] THEN
      EXISTS_TAC `{q:real^(3,2)finite_sum | q IN ns_ldom (ns69_h c) /\
                                            sndcart q IN (:real^2) DIFF ns_rect c g (ns69g_r0 g) lab}` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_REWRITE_TAC[GSYM closed; NS_PF_CLASSES_CLOSED_RECT] THEN
        SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART];
        REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~((x:real^(3,2)finite_sum) IN ns_Edom c g lab)` THEN
        REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
        ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[];
        SET_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\q:real^(3,2)finite_sum. Cx(&0)` THEN
        REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
          ASM_REWRITE_TAC[GSYM closed; NS_PF_CLASSES_CLOSED_RECT] THEN
          SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART];
          REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN REPEAT STRIP_TAC THEN
          CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      REWRITE_TAC[ns_zper; ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_WC_VCOORD_ZPER] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o
        check (fun th -> can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_zper")) (concl th))) THEN
      REWRITE_TAC[ns_zper; ns_tshift] THEN DISCH_THEN(MP_TAC o SPECL [`p:real^(3,2)finite_sum`; `a':real^2`]) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
      ASM_CASES_TAC `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p = Cx(&0)` THENL
       [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]; ALL_TAC] THEN
      ASM_CASES_TAC `ns69g_psi g (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) / ns_Ls c g lab) = &0` THENL
       [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
       [ASM_MESON_TAC[NS_PF_CLASSES_EDOM_LDOM; SUBSET]; ALL_TAC] THEN
      ASM_CASES_TAC `sndcart(p:real^(3,2)finite_sum) IN ns_rect c g (ns69g_r0 g) lab` THENL
       [ALL_TAC; ASM_MESON_TAC[]] THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Ecl c g lab` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[ns_Ecl; IN_ELIM_THM]; ALL_TAC] THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Om c g lab` ASSUME_TAC THENL
       [USE_THEN "wa" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
        DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Omcut c g lab` MP_TAC THENL
       [REWRITE_TAC[ns_Omcut; IN_ELIM_THM] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
        REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
        EXISTS_TAC `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) / ns_Ls c g lab` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    (* descent *)
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_cdesc; ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`; `k:real^2`] THEN STRIP_TAC THEN
    BINOP_TAC THENL
     [AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC NS_PF_WC_VCOORD_DECK THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `lab IN ns_labels c g` THEN UNDISCH_TAC `8 <= ns69g_n0 g` THEN
      REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o
        check (fun th -> can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_cdesc")) (concl th))) THEN
      ASM_REWRITE_TAC[ns_cdesc; ns_tshift] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

print_string "NS_PF_WC_G5B_LOADED\n";;

(* ========================================================================= *)
(* Fragment g6: the stored increments of Proposition 9.1 and their classes. *)
(* The cut potential C_k = psi(v / L_s) i n x t / (k m |n|^2) (and its       *)
(* conjugate at -m), the cut pressure psi(v / L_s) pr, the source family,  *)
(* named as constants; curl-potential algebra; the classes of the cut       *)
(* potential (Lemma 7.7 applied to psi t), of the cut pressure, and of the  *)
(* velocity amplitude a = psi t + r(C) (n.t = 0 on the pulse window).        *)
(* ========================================================================= *)

let ns_pf_wc_cut = new_definition
 `ns_pf_wc_cut (c:ns69ctx) (g:ns69geo) us (m:int)
               (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
               (lab:num#(int#int#int)#bool) (k:int) i (p:real^(3,2)finite_sum) =
    if k = m
    then Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
         ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) (ns_lnorm c g us lab p)
                    (\k'. t lab k' p) i
    else cnj(Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
             ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) (ns_lnorm c g us lab p)
                        (\k'. t lab k' p) i)`;;

let ns_pf_wc_cpr = new_definition
 `ns_pf_wc_cpr (c:ns69ctx) (g:ns69geo) (m:int)
               (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
               (lab:num#(int#int#int)#bool) (k:int) (p:real^(3,2)finite_sum) =
    if k = m
    then Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * pr lab p
    else cnj(Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * pr lab p)`;;

let ns_pf_wc_fm = new_definition
 `ns_pf_wc_fm (m:int) (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
              (lab:num#(int#int#int)#bool) (k:int) i (p:real^(3,2)finite_sum) =
    if k = m then f lab i p else cnj(f lab i p)`;;

(* ------------------------------------------------------------------------- *)
(* Curl-potential algebra.                                                   *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_CURLPOT_CMUL = prove
 (`!kk (n:real^3) (t:num->complex) a i.
     ns_curlpot kk n (\k. a * t k) i = a * ns_curlpot kk n t i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_curlpot; ns_ccross] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

(* i k (n x C) = t - n (n.t) / |n|^2 for C = curlpot(t).                     *)
let NS_PF_WC_CCROSS_CURLPOT = prove
 (`!kk (n:real^3) (t:num->complex) i.
     ~(kk = &0) /\ ~(n dot n = &0) /\ 1 <= i /\ i <= 3
     ==> ii * Cx kk * ns_ccross n (\j. ns_curlpot kk n t j) i =
         t i - Cx(n$i / (n dot n)) * ns_cdot n t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_ccross; ns_curlpot; ns_cdot; VSUM_3; CX_MUL; CX_DIV] THEN
  SUBGOAL_THEN `~(Cx kk = Cx(&0)) /\ ~(Cx((n:real^3) dot n) = Cx(&0)) /\
                Cx((n:real^3) dot n) = Cx(n$1) * Cx(n$1) + Cx(n$2) * Cx(n$2) + Cx(n$3) * Cx(n$3)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; DOT_3; CX_ADD; CX_MUL]; ALL_TAC] THEN
  SPEC_TAC(`Cx((n:real^3) dot n)`,`d:complex`) THEN GEN_TAC THEN
  STRIP_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ARITH] THEN
  UNDISCH_TAC `d = Cx((n:real^3)$1) * Cx(n$1) + Cx(n$2) * Cx(n$2) + Cx(n$3) * Cx(n$3)` THEN
  UNDISCH_TAC `~(d = Cx(&0))` THEN UNDISCH_TAC `~(Cx kk = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let NS_PF_WC_CCROSS_CNJ = prove
 (`!(n:real^3) (t:num->complex) i. ns_ccross n (\j. cnj(t j)) i = cnj(ns_ccross n t i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ccross] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CNJ_SUB; CNJ_MUL; CNJ_CX]);;

let NS_PF_WC_CDOT_CNJ = prove
 (`!(n:real^3) (t:num->complex). ns_cdot n (\j. cnj(t j)) = cnj(ns_cdot n t)`,
  REWRITE_TAC[ns_cdot; VSUM_3; CNJ_ADD; CNJ_MUL; CNJ_CX]);;

let NS_PF_WC_CDOT_CMUL = prove
 (`!(n:real^3) (t:num->complex) a. ns_cdot n (\k. a * t k) = a * ns_cdot n t`,
  REWRITE_TAC[ns_cdot; VSUM_3] THEN CONV_TAC COMPLEX_RING);;

(* The curl potential at -k of the conjugate is the conjugate.               *)
let NS_PF_WC_CURLPOT_NEG_CNJ = prove
 (`!kk (n:real^3) (t:num->complex) i.
     ns_curlpot (--kk) n (\j. cnj(t j)) i = cnj(ns_curlpot kk n t i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_curlpot; NS_PF_WC_CCROSS_CNJ] THEN
  REWRITE_TAC[complex_div; CNJ_MUL; CNJ_INV; CNJ_CX; CNJ_II; REAL_MUL_LNEG; CX_NEG;
              COMPLEX_INV_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let NS_PF_WC_KK_NZ = prove
 (`!h n (m:int). ~(m = &0) ==> ~(ns_kfreq h n * real_of_int m = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_eq; int_of_num_th; REAL_ENTIRE; DE_MORGAN_THM] THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_SB_KFREQ_POS) THEN REAL_ARITH_TAC);;

let NS_PF_WC_RNZ_NZ = prove
 (`!y. ~(ns_rnz y = &0)`,
  GEN_TAC THEN REWRITE_TAC[ns_rnz] THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

(* The phase normal does not vanish on the lifted chart domain (n_2 = p/R).  *)
let NS_PF_WC_LNORM_NZ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum).
     p IN ns_ldom (ns69_h c) ==> ~(ns_lnorm c g us lab p dot ns_lnorm c g us lab p = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_lnorm; ns_pnormal; DOT_3; VECTOR_3] THEN
  SUBGOAL_THEN `~(ns_lp c g us lab / (fstcart(p:real^(3,2)finite_sum))$1 = &0)` MP_TAC THENL
   [REWRITE_TAC[ns_lp; REAL_DIV_EQ_0; NS_PF_WC_RNZ_NZ] THEN
    MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_KFREQ_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `b = ns_lp c g us lab / (fstcart(p:real^(3,2)finite_sum))$1` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 < y /\ &0 <= z ==> ~(x + y + z = &0)`) THEN
  ASM_REWRITE_TAC[REAL_LE_SQUARE; REAL_LT_SQUARE]);;

let ns_pf_wc_tk = new_definition
 `ns_pf_wc_tk (c:ns69ctx) (g:ns69geo) (m:int)
              (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
              (lab:num#(int#int#int)#bool) (k:int) j (p:real^(3,2)finite_sum) =
    if k = m then Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * t lab j p
    else cnj(Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * t lab j p)`;;

(* The stored potential at k in {m, -m} is the curl potential of the cut    *)
(* amplitude t_k (psi t, or its conjugate).                                  *)
let NS_PF_WC_CUT_TK = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) t lab k i (p:real^(3,2)finite_sum).
     ~(m = &0) /\ k IN {m, --m}
     ==> ns_pf_wc_cut c g us m t lab k i p =
         ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int k) (ns_lnorm c g us lab p)
                    (\j. ns_pf_wc_tk c g m t lab k j p) i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_pf_wc_cut; ns_pf_wc_tk] THENL
   [REWRITE_TAC[NS_PF_WC_CURLPOT_CMUL];
    SUBGOAL_THEN `~(--m:int = m)` (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `~(m:int = &0)` THEN INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[int_neg_th; REAL_MUL_RNEG; NS_PF_WC_CURLPOT_NEG_CNJ; NS_PF_WC_CURLPOT_CMUL]]);;

let NS_PF_WC_CUT_TK_FUN = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) t lab k.
     ~(m = &0) /\ k IN {m, --m}
     ==> ns_pf_wc_cut c g us m t lab k =
         (\i p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int k) (ns_lnorm c g us lab p)
                           (\j. ns_pf_wc_tk c g m t lab k j p) i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CUT_TK THEN ASM_REWRITE_TAC[]);;

(* psi(v / L_s) vanishes off 0 <= v <= L_s.                                   *)
let NS_PF_WC_PSI_OUT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2).
     ns_geo_base c g /\ &0 < ns69g_r0 g /\
     ~(&0 <= ns_vcoord c g lab H /\ ns_vcoord c g lab H <= ns_Ls c g lab)
     ==> ns69g_psi g (ns_vcoord c g lab H / ns_Ls c g lab) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Ls] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[NS_PF_CLASSES_CBAND_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_WC_GEO_PSI) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ns_vcoord c g lab H / ns_Ls c g lab` o CONJUNCT1) THEN
  MATCH_MP_TAC(TAUT `~q ==> (~p ==> q) ==> p`) THEN
  SUBGOAL_THEN `~(&0 <= ns_vcoord c g lab H / ns_Ls c g lab /\ ns_vcoord c g lab H / ns_Ls c g lab <= &1)`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_MUL_LZERO; REAL_MUL_LID];
    REAL_ARITH_TAC]);;

(* psi(v / L_s) n.t = 0 on E+ when n.t = 0 on the pulse window and t has     *)
(* transverse support.                                                       *)
let NS_PF_WC_PSI_CDOT = prove
 (`!(c:ns69ctx) (g:ns69geo) us (t:num->real^(3,2)finite_sum->complex) lab (p:real^(3,2)finite_sum).
     ns_geo_base c g /\ ns_slot_system c g /\ p IN ns_Edom c g lab /\
     (p IN ns_Ecl c g lab /\ &0 <= ns_vcoord c g lab (sndcart p) /\
      ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
      ==> ns_cdot (ns_lnorm c g us lab p) (\j. t j p) = Cx(&0)) /\
     (~(lift(FST(ns_rpair c g lab (sndcart p))) IN closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}))
      ==> !i. t i p = Cx(&0))
     ==> Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
         ns_cdot (ns_lnorm c g us lab p) (\j. t j p) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  ASM_CASES_TAC `sndcart(p:real^(3,2)finite_sum) IN ns_rect c g (ns69g_r0 g) lab` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `\q:real^(3,2)finite_sum. ns_cdot (ns_lnorm c g us lab q) (\j. t j q)`;
                   `p:real^(3,2)finite_sum`] NS_PF_WC_PSI_OFFRECT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!i. (t:num->real^(3,2)finite_sum->complex) i p = Cx(&0)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ns_cdot; VSUM_3; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]] THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Ecl c g lab` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
    REWRITE_TAC[ns_Edom; ns_Ecl; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) /\
                 ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab` THENL
   [SUBGOAL_THEN `ns_cdot (ns_lnorm c g us lab p) (\j. (t:num->real^(3,2)finite_sum->complex) j p) = Cx(&0)`
    SUBST1_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `sndcart(p:real^(3,2)finite_sum)`]
           NS_PF_WC_PSI_OUT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO]]);;

let NS_PF_WC_TK_CDOT = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) t lab k (p:real^(3,2)finite_sum).
     ns_geo_base c g /\ ns_slot_system c g /\ p IN ns_Edom c g lab /\
     (p IN ns_Ecl c g lab /\ &0 <= ns_vcoord c g lab (sndcart p) /\
      ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
      ==> ns_cdot (ns_lnorm c g us lab p) (\j. t lab j p) = Cx(&0)) /\
     (~(lift(FST(ns_rpair c g lab (sndcart p))) IN closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}))
      ==> !i. t lab i p = Cx(&0))
     ==> ns_cdot (ns_lnorm c g us lab p) (\j. ns_pf_wc_tk c g m t lab k j p) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_cdot (ns_lnorm c g us lab p)
      (\j. Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
           (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab j p) = Cx(&0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_WC_CDOT_CMUL] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                   `(t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_WC_PSI_CDOT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_wc_tk] THEN ASM_CASES_TAC `k:int = m` THEN
  ASM_REWRITE_TAC[NS_PF_WC_CDOT_CNJ; CNJ_CX]);;

(* The velocity amplitude of the stored potential at k: t_k + r(C_k) on the  *)
(* lifted chart domain, where n.t_k = 0.                                     *)
let NS_PF_WC_VAMP_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) t lab k i (p:real^(3,2)finite_sum).
     ~(m = &0) /\ k IN {m, --m} /\ 1 <= i /\ i <= 3 /\ p IN ns_ldom (ns69_h c) /\
     ns_cdot (ns_lnorm c g us lab p) (\j. ns_pf_wc_tk c g m t lab k j p) = Cx(&0)
     ==> ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k i p =
         ns_pf_wc_tk c g m t lab k i p +
         ns_curlrem (ns69_h c) (ns_lband lab)
           (\j q. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int k) (ns_lnorm c g us lab q)
                             (\j'. ns_pf_wc_tk c g m t lab k j' q) j) i p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_vamp; GSYM ns_lnorm] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP NS_PF_WC_CUT_TK_FUN (CONJ (ASSUME `~(m:int = &0)`) th)]) THEN
  MP_TAC(ISPECL [`ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int k`; `ns_lnorm c g us lab p`;
                 `\j. ns_pf_wc_tk c g m t lab k j p`; `i:num`] NS_PF_WC_CCROSS_CURLPOT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_WC_LNORM_NZ] THEN MATCH_MP_TAC NS_PF_WC_KK_NZ THEN
    UNDISCH_TAC `(k:int) IN {m, --m}` THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    UNDISCH_TAC `~(m:int = &0)` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO]);;

print_string "NS_PF_WC_G6A_LOADED\n";;

(* ========================================================================= *)
(* Fragment g7: the classes of the stored increments of Proposition 9.1     *)
(* (part P1): the cut potentials C_k (k in {m, -m}) are in W_(alpha+1/2)    *)
(* cut (Lemma 7.7 applied to t_k = psi(v / L_s) t and its conjugate), the   *)
(* cut pressures in W_(alpha+1/2) cut, and the velocity amplitudes          *)
(* a_k = t_k + r(C_k) (n.t = 0 on the pulse window) in W_alpha.             *)
(* ========================================================================= *)

let NS_PF_WC_LENV_POS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v. &0 < ns_lenv c g us lab v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT]);;

(* W classes only see the labels and the domains E+.                         *)
let NS_PF_WC_WCLS_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns69_fixed c /\ &0 < ns69g_r0 g /\ ns_wcls c g P alpha a /\
     (!lab p. lab IN ns_labels c g /\ p IN ns_Edom c g lab ==> b lab p = a lab p)
     ==> ns_wcls c g P alpha b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "s") (LABEL_TAC "w")) (LABEL_TAC "e")))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "s" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab` THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM];
        X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "e" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
       [ASM_MESON_TAC[NS_PF_CLASSES_ECL_EDOM; SUBSET]; ALL_TAC] THEN
      USE_THEN "e" (fun th -> ASM_SIMP_TAC[th])];
    MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
    MAP_EVERY EXISTS_TAC
     [`\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}`;
      `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN
    COND_CASES_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[NS_PF_CLASSES_ECL_EDOM; SUBSET];
        X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "e" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[OPEN_EMPTY; NOT_IN_EMPTY; SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]]]);;

(* The inner statement of Lemma 7.7 at one geometry.                          *)
let ns_pf_wc_l77 = new_definition
 `ns_pf_wc_l77 (c:ns69ctx) (g:ns69geo) us <=>
    !alpha (m:int) (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
       ~(m = &0) /\
       (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. t lab i))
       ==> (!i. 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
                      (\lab p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
                                          (ns_lnorm c g us lab p) (\k. t lab k p) i) /\
                    ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
                      (\lab. ns_curlrem (ns69_h c) (ns_lband lab)
                               (\k p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
                                                 (ns_lnorm c g us lab p) (\k'. t lab k' p) k) i))`;;

let NS_PF_WC_L77_EV = prove
 (`!(c:ns69ctx) (g:ns69geo) us. ns69_setup c g us ==> ns_eventually_g g (\g'. ns_pf_wc_l77 c g' us)`,
  REWRITE_TAC[ns_pf_wc_l77] THEN ACCEPT_TAC NS_LEMMA_7_7);;

let NS_PF_WC_PULSE_CDOT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) t pi0 f (p:real^(3,2)finite_sum).
     ns_pulse_eq c g us lab m t pi0 f p ==> ns_cdot (ns_lnorm c g us lab p) (\k. t k p) = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pulse_eq] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SIMP_TAC[]);;

(* The cut amplitudes t_k are in W_alpha cut.                                 *)
let NS_PF_WC_TK_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (m:int) t
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) k j.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ~(m = &0) /\ k IN {m, --m} /\ 1 <= j /\ j <= 3 /\
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls c g (ns_lenv c g us) alpha (\lab. t lab i)) /\
     (!lab. (!i. ns_zper (t lab i)) /\ ns_zper (pr lab)) /\
     (!lab p. lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
              ~(lift(FST(ns_rpair c g lab (sndcart p))) IN
                closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}))
              ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
     (!lab p. lab IN ns_labels c g /\ ~(p IN ns_Edom c g lab)
              ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
     (!lab. lab IN ns_labels c g ==> (!i. ns_cdesc c lab (t lab i)) /\ ns_cdesc c lab (pr lab))
     ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_pf_wc_tk c g m t lab k j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns69_setup] o
    check (fun th -> concl th = `ns69_setup c g us`)) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_lenv c g us`; `alpha:real`;
                 `\lab:num#(int#int#int)#bool. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab j`]
         NS_PF_WC_PSI_CUT)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_WC_LENV_POS; REAL_LT_IMP_LE] THEN ASM_MESON_TAC[];
    DISCH_TAC] THEN
  UNDISCH_TAC `(k:int) IN {m, --m}` THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THENL
   [SUBGOAL_THEN
     `(\lab. ns_pf_wc_tk c g m t lab k j) =
      (\lab p. Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
               (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab j p)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_tk]; ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `~(--m:int = m)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(m:int = &0)` THEN INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\lab. ns_pf_wc_tk c g m t lab k j) =
      (\lab p. cnj(Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
                   (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab j p))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_tk];
      MATCH_MP_TAC NS_PF_WC_WCLS_CUT_CNJ THEN ASM_REWRITE_TAC[]]]);;

(* Part P1: the classes of the stored increments.                            *)
let NS_PF_WC_P1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_wc_l77 c g us /\ ~(m = &0) /\
     (!lab p. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
              &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
              ==> ns_pulse_eq c g us lab m (t lab) (pr lab) (f lab) p) /\
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls c g (ns_lenv c g us) alpha (\lab. t lab i)) /\
     ns_wcls c g (ns_lenv c g us) (alpha + &1 / &2) pr /\
     (!lab. (!i. ns_zper (t lab i)) /\ ns_zper (pr lab)) /\
     (!lab p. lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
              ~(lift(FST(ns_rpair c g lab (sndcart p))) IN
                closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}))
              ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
     (!lab p. lab IN ns_labels c g /\ ~(p IN ns_Edom c g lab)
              ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
     (!lab. lab IN ns_labels c g ==> (!i. ns_cdesc c lab (t lab i)) /\ ns_cdesc c lab (pr lab))
     ==> (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
                      (\lab. ns_pf_wc_cut c g us m t lab k i)) /\
         (!k. k IN {m, --m}
              ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. ns_pf_wc_cpr c g m pr lab k)) /\
         (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                ==> ns_wcls c g (ns_lenv c g us) alpha
                      (\lab. ns_vamp c g us (ns_pf_wc_cut c g us m t) lab k i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns69_setup] o
    check (fun th -> concl th = `ns69_setup c g us`)) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  (* the cut amplitudes t_k *)
  SUBGOAL_THEN
   `!k j. k IN {m, --m} /\ 1 <= j /\ j <= 3
          ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_pf_wc_tk c g m t lab k j)`
  (LABEL_TAC "tk") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_TK_CLASS THEN
    EXISTS_TAC `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Lemma 7.7 at the harmonics k *)
  SUBGOAL_THEN
   `!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
          ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
                (\lab p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int k)
                                    (ns_lnorm c g us lab p) (\k'. ns_pf_wc_tk c g m t lab k k' p) i) /\
              ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
                (\lab. ns_curlrem (ns69_h c) (ns_lband lab)
                         (\j q. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int k)
                                           (ns_lnorm c g us lab q) (\j'. ns_pf_wc_tk c g m t lab k j' q) j) i)`
  (LABEL_TAC "l77k") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `ns_pf_wc_l77 c g us` THEN REWRITE_TAC[ns_pf_wc_l77] THEN
    DISCH_THEN(MP_TAC o BETA_RULE o SPECL [`alpha:real`; `k:int`;
      `\(lab:num#(int#int#int)#bool) (j:num). ns_pf_wc_tk c g m t lab k j`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(k:int) IN {m, --m}` THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
        UNDISCH_TAC `~(m:int = &0)` THEN INT_ARITH_TAC;
        REPEAT STRIP_TAC THEN USE_THEN "tk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  (* the cut pressure at m *)
  SUBGOAL_THEN
   `ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
      (\lab p. Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
               (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_PSI_CUT THEN EXISTS_TAC `us:real` THEN
    ASM_SIMP_TAC[NS_PF_WC_LENV_POS; REAL_LT_IMP_LE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* the cut potentials *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_WC_CUT_TK_FUN] THEN
    USE_THEN "l77k" (MP_TAC o SPECL [`k:int`; `i:num`]) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    (* the cut pressures *)
    X_GEN_TAC `k:int` THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THENL
     [SUBGOAL_THEN
       `(\lab. ns_pf_wc_cpr c g m pr lab k) =
        (\lab p. Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
                 (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_cpr]; ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `~(--m:int = m)` ASSUME_TAC THENL
       [UNDISCH_TAC `~(m:int = &0)` THEN INT_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(\lab. ns_pf_wc_cpr c g m pr lab k) =
        (\lab p. cnj(Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
                     (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p))`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[FUN_EQ_THM; ns_pf_wc_cpr];
        MATCH_MP_TAC NS_PF_WC_WCLS_CUT_CNJ THEN ASM_REWRITE_TAC[]]];
    (* the velocity amplitudes *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_WC_WCLS_EQ THEN
    EXISTS_TAC `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                  ns_pf_wc_tk c g m t lab k i p +
                  ns_curlrem (ns69_h c) (ns_lband lab)
                    (\j q. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int k)
                                      (ns_lnorm c g us lab q) (\j'. ns_pf_wc_tk c g m t lab k j' q) j) i p` THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(k:int) IN {m, --m} /\ 1 <= i /\ i <= 3` (LABEL_TAC "ki") THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "ki" (fun ki -> USE_THEN "tk" (MP_TAC o C MP ki o SPECL [`k:int`; `i:num`])) THEN
      USE_THEN "ki" (fun ki -> USE_THEN "l77k" (MP_TAC o C MP ki o SPECL [`k:int`; `i:num`])) THEN
      REWRITE_TAC[ns_wcls_cut] THEN REPEAT STRIP_TAC THEN
      MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
        `\lab:num#(int#int#int)#bool. ns_pf_wc_tk c g m t lab k i`;
        `\lab:num#(int#int#int)#bool. ns_curlrem (ns69_h c) (ns_lband lab)
            (\j q. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int k)
                              (ns_lnorm c g us lab q) (\j'. ns_pf_wc_tk c g m t lab k j' q) j) i`]
        NS_PF_WC_WCLS_ADD)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_WC_LENV_POS; REAL_LT_IMP_LE; ETA_AX] THEN
      MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `alpha + &1 / &2 - ns_kap` THEN
      ASM_SIMP_TAC[NS_PF_WC_LENV_POS; REAL_LT_IMP_LE; ETA_AX] THEN
      REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_PF_WC_VAMP_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[NS_PF_CLASSES_EDOM_LDOM; SUBSET];
        MATCH_MP_TAC NS_PF_WC_TK_CDOT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_PULSE_CDOT THEN
          MAP_EVERY EXISTS_TAC [`m:int`; `(pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`;
                                `(f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab`] THEN
          REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          DISCH_TAC THEN ASM_MESON_TAC[]]]]]);;

print_string "NS_PF_WC_G7A_LOADED\n";;

(* ========================================================================= *)
(* Fragment g8: decay of the pulse envelope off the middle fifth of the      *)
(* window.  The net rate is llam0 phi_us(1 + (us/2 + us v / L_s)^2) with     *)
(* phi_us(y) = y^(-1/2) - y / (1 + us^2)^(3/2), decreasing, zero at         *)
(* y = 1 + us^2; hence log lenv <= - llam0 delta_us L_s / 10 when            *)
(* |v / L_s - 1/2| >= 1/5 (v >= 0).  NS_PF_WC_LRATE_CONT is copied, renamed, *)
(* from NS_PF_PULSE_LRATE_CONT of ns_pf_pulse_l74.ml.                        *)
(* ========================================================================= *)

let NS_PF_WC_LRATE_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab s. ns_lrate c g us lab real_continuous_on s`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_lslope c g us lab real_continuous_on s` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ns_lslope c g us lab =
      (\w. ns_lsign lab * us * inv(&2) + (ns_lsign lab * us * inv(ns_Ls c g lab)) * w)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_lslope; real_div] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w. &1 + ns_lslope c g us lab w pow 2) real_continuous_on s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_lrate c g us lab =
    (\w. ns_llam0 c g lab / (sqrt o (\w. &1 + ns_lslope c g us lab w pow 2)) w -
         (ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
          ns_lBs c g us lab pow 2) * (\w. &1 + ns_lslope c g us lab w pow 2) w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_lrate; o_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_DIV THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
      ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_SQRT];
      X_GEN_TAC `w:real` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
      MP_TAC(SPEC `ns_lslope c g us lab w` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN ASM_REWRITE_TAC[ETA_AX]]);;

let ns_pf_wc_phi = new_definition
 `ns_pf_wc_phi us y = inv(sqrt y) - y / (&1 + us pow 2) rpow (&3 / &2)`;;

let NS_PF_WC_P3_POS = prove
 (`!us. &0 < (&1 + us pow 2) rpow (&3 / &2)`,
  GEN_TAC THEN MATCH_MP_TAC RPOW_POS_LT THEN MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

let NS_PF_WC_PHI_MONO = prove
 (`!us y1 y2. &0 < y1 /\ y1 <= y2 ==> ns_pf_wc_phi us y2 <= ns_pf_wc_phi us y1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_wc_phi] THEN
  MATCH_MP_TAC(REAL_ARITH `a2 <= a1 /\ b1 <= b2 ==> a2 - b2 <= a1 - b1`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; NS_PF_WC_P3_POS]]);;

let NS_PF_WC_PHI_STRICT = prove
 (`!us y1 y2. &0 < y1 /\ y1 < y2 ==> ns_pf_wc_phi us y2 < ns_pf_wc_phi us y1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_wc_phi] THEN
  MATCH_MP_TAC(REAL_ARITH `a2 < a1 /\ b1 <= b2 ==> a2 - b2 < a1 - b1`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SQRT_MONO_LT THEN ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; NS_PF_WC_P3_POS] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_WC_PHI_ZERO = prove
 (`!us. ns_pf_wc_phi us (&1 + us pow 2) = &0`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_wc_phi] THEN
  ABBREV_TAC `y = &1 + us pow 2` THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `y rpow (&3 / &2) = y * sqrt y` SUBST1_TAC THENL
   [SUBGOAL_THEN `&3 / &2 = &1 + &1 / &2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_ADD; RPOW_POW; REAL_POW_1; RPOW_SQRT; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt y` MP_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  UNDISCH_TAC `&0 < y` THEN CONV_TAC REAL_FIELD);;

(* The net rate in terms of phi.                                              *)
let NS_PF_WC_LRATE_PHI = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 <= ns_llam0 c g lab
     ==> ns_lrate c g us lab v =
         ns_llam0 c g lab * ns_pf_wc_phi us (&1 + (us / &2 + us * v / ns_Ls c g lab) pow 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_lrate; ns_lslope; ns_pf_wc_phi] THEN
  SUBGOAL_THEN `(ns_lsign lab * (us / &2 + us * v / ns_Ls c g lab)) pow 2 =
                (us / &2 + us * v / ns_Ls c g lab) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[ns_lsign; REAL_POW_MUL] THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_POW_ONE; REAL_POW_NEG; ARITH; REAL_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_KFREQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_beps (ns69_h c) (ns_lband lab)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_beps] THEN MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC `us:real` NS_PF_WC_P3_POS) THEN DISCH_TAC THEN
  ABBREV_TAC `e1 = ns_beps (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `kf = ns_kfreq (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `P3 = (&1 + us pow 2) rpow (&3 / &2)` THEN
  ABBREV_TAC `lam = ns_llam0 c g lab` THEN
  SUBGOAL_THEN `ns_lBs c g us lab pow 2 = lam / (e1 * kf pow 2 * P3)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_lBs] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SQRT_POW_2 THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  ABBREV_TAC `Y = &1 + (us / &2 + us * v / ns_Ls c g lab) pow 2` THEN
  REWRITE_TAC[real_div] THEN
  SUBGOAL_THEN `~(e1 = &0) /\ ~(kf = &0) /\ ~(P3 = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let ns_pf_wc_delta = new_definition
 `ns_pf_wc_delta us =
    min (--(ns_pf_wc_phi us (&1 + (&121 / &100) * us pow 2)))
        (ns_pf_wc_phi us (&1 + (&81 / &100) * us pow 2))`;;

let NS_PF_WC_DELTA = prove
 (`!us. &0 < us
        ==> &0 < ns_pf_wc_delta us /\
            ns_pf_wc_phi us (&1 + (&121 / &100) * us pow 2) <= --(ns_pf_wc_delta us) /\
            ns_pf_wc_delta us <= ns_pf_wc_phi us (&1 + (&81 / &100) * us pow 2)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < us pow 2` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`us:real`; `&1 + us pow 2`; `&1 + (&121 / &100) * us pow 2`] NS_PF_WC_PHI_STRICT) THEN
  MP_TAC(ISPECL [`us:real`; `&1 + (&81 / &100) * us pow 2`; `&1 + us pow 2`] NS_PF_WC_PHI_STRICT) THEN
  REWRITE_TAC[NS_PF_WC_PHI_ZERO] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[ns_pf_wc_delta] THEN ASM_REAL_ARITH_TAC);;

(* The envelope is exponentially small off the middle fifth.                 *)
let NS_PF_WC_LENV_DECAY = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < us /\ &0 < ns_Ls c g lab /\ &0 <= ns_llam0 c g lab /\ &0 <= v /\
     &1 / &5 <= abs(v / ns_Ls c g lab - &1 / &2)
     ==> ns_lenv c g us lab v <= exp(--(ns_llam0 c g lab * ns_pf_wc_delta us * ns_Ls c g lab / &10))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `us:real` NS_PF_WC_DELTA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. ns_lrate c g us lab x =
                    ns_llam0 c g lab * ns_pf_wc_phi us (&1 + (us / &2 + us * x / ns_Ls c g lab) pow 2)`
  (LABEL_TAC "rate") THENL [GEN_TAC THEN MATCH_MP_TAC NS_PF_WC_LRATE_PHI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!a b. ns_lrate c g us lab real_integrable_on real_interval[a,b]` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN REWRITE_TAC[NS_PF_WC_LRATE_CONT];
    ALL_TAC] THEN
  ABBREV_TAC `L = ns_Ls c g lab` THEN ABBREV_TAC `lam = ns_llam0 c g lab` THEN
  ABBREV_TAC `d = ns_pf_wc_delta us` THEN
  SUBGOAL_THEN `&0 < us pow 2` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  (* phi along the window *)
  SUBGOAL_THEN
   `!x. L / &2 <= x ==> ns_lrate c g us lab x <= &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= lam /\ lam * p <= lam * &0 ==> lam * p <= &0`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM(SPEC `us:real` NS_PF_WC_PHI_ZERO)] THEN
    MATCH_MP_TAC NS_PF_WC_PHI_MONO THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_LE_LADD] THEN
    SUBGOAL_THEN `us <= us / &2 + us * x / L` MP_TAC THENL
     [SUBGOAL_THEN `&1 / &2 <= x / L` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `us * &1 / &2 <= us * x / L` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &6 / &10 * L <= x ==> ns_lrate c g us lab x <= --(lam * d)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_MUL_RNEG] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `ns_pf_wc_phi us (&1 + (&121 / &100) * us pow 2)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_WC_PHI_MONO THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_LE_LADD] THEN
    SUBGOAL_THEN `(&11 / &10) * us <= us / &2 + us * x / L` MP_TAC THENL
     [SUBGOAL_THEN `&6 / &10 <= x / L` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `us * &6 / &10 <= us * x / L` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `((&11 / &10) * us) pow 2 <= (us / &2 + us * x / L) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 <= x /\ x <= L / &2 ==> &0 <= ns_lrate c g us lab x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM(SPEC `us:real` NS_PF_WC_PHI_ZERO)] THEN
    MATCH_MP_TAC NS_PF_WC_PHI_MONO THEN CONJ_TAC THENL
     [MP_TAC(SPEC `us / &2 + us * x / L` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_LE_LADD] THEN
    SUBGOAL_THEN `&0 <= x / L /\ x / L <= &1 / &2` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= us * x / L /\ us * x / L <= us * &1 / &2` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 <= x /\ x <= &4 / &10 * L ==> lam * d <= ns_lrate c g us lab x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `ns_pf_wc_phi us (&1 + (&81 / &100) * us pow 2)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_WC_PHI_MONO THEN CONJ_TAC THENL
     [MP_TAC(SPEC `us / &2 + us * x / L` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_LE_LADD] THEN
    SUBGOAL_THEN `&0 <= x / L /\ x / L <= &4 / &10` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= us * x / L /\ us * x / L <= us * &4 / &10` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(us / &2 + us * x / L) pow 2 <= ((&9 / &10) * us) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lam * d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  REMOVE_THEN "rate" (K ALL_TAC) THEN
  REWRITE_TAC[ns_lenv] THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_MONO_LE] THENL
   [(* right tail *)
    SUBGOAL_THEN `&7 / &10 * L <= v` ASSUME_TAC THENL
     [SUBGOAL_THEN `&1 / &2 <= v / L` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN SUBGOAL_THEN `&7 / &10 <= v / L` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ns_lrate c g us lab`; `L / &2`; `v:real`; `&6 / &10 * L`] REAL_INTEGRAL_COMBINE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `real_integral (real_interval[L / &2,&6 / &10 * L]) (ns_lrate c g us lab) <= &0`
    MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `real_interval[L / &2,&6 / &10 * L]` REAL_INTEGRAL_0)] THEN
      MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[REAL_INTEGRABLE_0; IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check
        (fun th -> can (term_match [] `!x. L / &2 <= x ==> P x`) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `real_integral (real_interval[&6 / &10 * L,v]) (ns_lrate c g us lab) <=
                  --(lam * d) * (v - &6 / &10 * L)` MP_TAC THENL
     [MP_TAC(ISPECL [`&6 / &10 * L`; `v:real`; `--(lam * d)`] REAL_INTEGRAL_CONST) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST; IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check
        (fun th -> can (term_match [] `!x. &6 / &10 * L <= x ==> P x`) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(lam * d) * (L / &10) <= (lam * d) * (v - &6 / &10 * L)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    (* left tail *)
    SUBGOAL_THEN `v <= &3 / &10 * L` ASSUME_TAC THENL
     [SUBGOAL_THEN `v / L < &1 / &2` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN SUBGOAL_THEN `v / L <= &3 / &10` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ns_lrate c g us lab`; `v:real`; `L / &2`; `&4 / &10 * L`] REAL_INTEGRAL_COMBINE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `&0 <= real_integral (real_interval[&4 / &10 * L,L / &2]) (ns_lrate c g us lab)`
    MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM(SPEC `real_interval[&4 / &10 * L,L / &2]` REAL_INTEGRAL_0)] THEN
      MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[REAL_INTEGRABLE_0; IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check
        (fun th -> can (term_match [] `!x. &0 <= x /\ x <= L / &2 ==> P x`) (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(lam * d) * (&4 / &10 * L - v) <=
                  real_integral (real_interval[v,&4 / &10 * L]) (ns_lrate c g us lab)` MP_TAC THENL
     [MP_TAC(ISPECL [`v:real`; `&4 / &10 * L`; `lam * d`] REAL_INTEGRAL_CONST) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST; IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check
        (fun th -> can (term_match [] `!x. &0 <= x /\ x <= &4 / &10 * L ==> P x`) (concl th))) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(lam * d) * (L / &10) <= (lam * d) * (&4 / &10 * L - v)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC]);;

print_string "NS_PF_WC_G8A_LOADED\n";;

(* ========================================================================= *)
(* Fragment g9: the polar calculus of one wave term.  For the (shifted)     *)
(* physical restriction of Re(C e^(i k m Phi)) in the cylindrical frame,    *)
(* all four cylindrical derivatives (R, Z, t, theta) of all three          *)
(* components at a polar point with label chart point G in E+, through the  *)
(* chart operators: Q^(-1/2) (cop_r C + i k m n_1 C), Q^(-1/2) (cop_z C +   *)
(* i k m n_3 C), Q^(-1-h) (cop_t C + i ct C), i N C, with ct = cop_t of the *)
(* phase remainder and N the integer angular frequency.                     *)
(* ========================================================================= *)

let ns_pf_wc_pterm = new_definition
 `ns_pf_wc_pterm (c:ns69ctx) (g:ns69geo) us lab (m:int) (C:num->real^(3,2)finite_sum->complex) (a:real^2) =
    ns_phys (ns69_h c)
      (\z y. ns_wave_term (ns_kmphase c g us lab m z (y + a))
               (\i. C i (ns_lpt2 (ns69_h c) (ns_lband lab) z (y + a))) (fstcart z))`;;

let ns_pf_wc_ct = new_definition
 `ns_pf_wc_ct (c:ns69ctx) (g:ns69geo) us lab (m:int) (p:real^(3,2)finite_sum) =
    drop(ns_cop_t (ns69_h c) (ns_lband lab) (\p. lift(ns_pf_sb_crem c g us lab m p)) p)`;;

let NS_PF_WC_OPEN_RPOS = prove
 (`open {w':real^(3,1)finite_sum | &0 < fstcart w'$1}`,
  SUBGOAL_THEN `{w':real^(3,1)finite_sum | &0 < fstcart w'$1} =
                {w' | fstcart w' IN {x:real^3 | x$1 > &0}}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SB_OPEN_FST_PRE THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT]);;

(* Cylindrical derivatives from local real-part representations.            *)
let NS_PF_WC_CD_GEN = prove
 (`!(u:real^(3,1)finite_sum->real^3) (Fr:num->real^(3,1)finite_sum->complex) w j i.
     &0 < fstcart w$1 /\
     (!w'. &0 < fstcart w'$1 ==> ns_pfpol_cyl u w'$i = Re(Fr i w'))
     ==> ns_pfpol_cd u j i w = drop(partial_derivative j (\w'. lift(Re(Fr i w'))) w) /\
         ns_pfpol_cyl u w$i = Re(Fr i w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_pfpol_cd] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
  EXISTS_TAC `{w':real^(3,1)finite_sum | &0 < fstcart w'$1}` THEN
  ASM_SIMP_TAC[IN_ELIM_THM; NS_PF_WC_OPEN_RPOS]);;

let NS_PF_WC_TERM_CYL_I = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (C:num->real^(3,2)finite_sum->complex) (a:real^2) i.
     1 <= i /\ i <= 3
     ==> !w'. &0 < fstcart w'$1
              ==> ns_pfpol_cyl (ns_pf_wc_pterm c g us lab m C a) w'$i =
                  Re((C i (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w'))) *
                      cexp(ii * Cx(ns_pf_sb_crem c g us lab m
                        (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w')))))) *
                     cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w'))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w':real^(3,1)finite_sum` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_pf_wc_pterm] THEN ASM_SIMP_TAC[NS_PF_WC_TERM_CYL] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_3]);;

(* The cylindrical derivatives of one wave term.                             *)
let NS_PF_WC_TERM_CD = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (C:num->real^(3,2)finite_sum->complex) (a:real^2)
    (w:real^(3,1)finite_sum) G i.
     ns69_fixed c /\ ns_slot_system c g /\ &0 < fstcart w$1 /\
     ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w)) = G /\
     G IN ns_Edom c g lab /\ 1 <= i /\ i <= 3 /\ C i differentiable (at G)
     ==> ns_pfpol_cyl (ns_pf_wc_pterm c g us lab m C a) w$i =
           Re(C i G * cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) +
                                   ns_pf_sb_crem c g us lab m G))) /\
         ns_pfpol_cd (ns_pf_wc_pterm c g us lab m C a) 1 i w =
           Re(Cx(inv(sqrt(ns_bQ (ns_lband lab)))) *
              (ns_cop_r (ns69_h c) (ns_lband lab) (C i) G +
               ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab G$1) * C i G) *
              cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) + ns_pf_sb_crem c g us lab m G))) /\
         ns_pfpol_cd (ns_pf_wc_pterm c g us lab m C a) 2 i w =
           Re(Cx(inv(sqrt(ns_bQ (ns_lband lab)))) *
              (ns_cop_z (ns69_h c) (ns_lband lab) (C i) G +
               ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab G$3) * C i G) *
              cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) + ns_pf_sb_crem c g us lab m G))) /\
         ns_pfpol_cd (ns_pf_wc_pterm c g us lab m C a) 3 i w =
           Re(Cx(inv(ns_bQ (ns_lband lab) * ns_beps (ns69_h c) (ns_lband lab))) *
              (ns_cop_t (ns69_h c) (ns_lband lab) (C i) G +
               ii * Cx(ns_pf_wc_ct c g us lab m G) * C i G) *
              cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) + ns_pf_sb_crem c g us lab m G))) /\
         ns_pfpol_cd (ns_pf_wc_pterm c g us lab m C a) 4 i w =
           Re(ii * Cx(ns_pf_sb_aint c g us lab m) * C i G *
              cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) + ns_pf_sb_crem c g us lab m G)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `C:num->real^(3,2)finite_sum->complex`; `a:real^2`; `i:num`] NS_PF_WC_TERM_CYL_I) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ns_pfpol_cyl (ns_pf_wc_pterm c g us lab m C a) w$i =
    Re((C:num->real^(3,2)finite_sum->complex) i G *
       cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) + ns_pf_sb_crem c g us lab m G)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o C MP (ASSUME `&0 < fstcart(w:real^(3,1)finite_sum)$1`) o
                 SPEC `w:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[NS_PF_SB_CEXP_SPLIT] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ABBREV_TAC `Kf = \p:real^(3,2)finite_sum. (C:num->real^(3,2)finite_sum->complex) i p *
                                            cexp(ii * Cx(ns_pf_sb_crem c g us lab m p))` THEN
  ABBREV_TAC `N = ns_pf_sb_aint c g us lab m` THEN
  SUBGOAL_THEN
   `!j. ns_pfpol_cd (ns_pf_wc_pterm c g us lab m C a) j i w =
        drop(partial_derivative j
          (\w'. lift(Re((Kf:real^(3,2)finite_sum->complex)
                          (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w'))) *
                        cexp(ii * Cx(N * drop(sndcart w')))))) w)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ns_pf_wc_pterm c g us lab m C a`;
                   `\(i:num) (w':real^(3,1)finite_sum).
                      (Kf:real^(3,2)finite_sum->complex)
                        (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w'))) *
                      cexp(ii * Cx(N * drop(sndcart w')))`;
                   `w:real^(3,1)finite_sum`; `j:num`; `i:num`] NS_PF_WC_CD_GEN) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Kf" THEN EXPAND_TAC "N" THEN ASM_SIMP_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* facts about G *)
  SUBGOAL_THEN `G IN ns_ldom (ns69_h c) /\ &0 < (fstcart G)$1 /\ &0 < (fstcart G)$3 /\
                sndcart G IN ns_orect c g (&2 * ns69g_r0 g) lab`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(G:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
    REWRITE_TAC[ns_Edom; ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `G:real^(3,2)finite_sum`] NS_PF_WC_CREM_COP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `(C:num->real^(3,2)finite_sum->complex) i`;
                 `\p:real^(3,2)finite_sum. lift(ns_pf_sb_crem c g us lab m p)`;
                 `G:real^(3,2)finite_sum`] NS_PF_WC_COP_MOD) THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `(C:num->real^(3,2)finite_sum->complex) i`;
                 `\p:real^(3,2)finite_sum. lift(ns_pf_sb_crem c g us lab m p)`;
                 `G:real^(3,2)finite_sum`] NS_PF_WC_COP_MOD_T) THEN
  ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Kf:real^(3,2)finite_sum->complex) differentiable (at G)` ASSUME_TAC THENL
   [EXPAND_TAC "Kf" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `a:real^2`; `Kf:real^(3,2)finite_sum->complex`;
                 `N:real`; `w:real^(3,1)finite_sum`] NS_PF_WC_MOD_POLAR_PD) THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `a:real^2`; `Kf:real^(3,2)finite_sum->complex`;
                 `N:real`; `w:real^(3,1)finite_sum`] NS_PF_WC_MOD_POLAR_PD3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_cop_r (ns69_h c) (ns_lband lab) Kf G =
      (ns_cop_r (ns69_h c) (ns_lband lab) ((C:num->real^(3,2)finite_sum->complex) i) G +
       C i G * ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab G$1)) *
      cexp(ii * Cx(ns_pf_sb_crem c g us lab m G)) /\
    ns_cop_z (ns69_h c) (ns_lband lab) Kf G =
      (ns_cop_z (ns69_h c) (ns_lband lab) (C i) G +
       C i G * ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab G$3)) *
      cexp(ii * Cx(ns_pf_sb_crem c g us lab m G)) /\
    ns_cop_t (ns69_h c) (ns_lband lab) Kf G =
      (ns_cop_t (ns69_h c) (ns_lband lab) (C i) G + C i G * ii * Cx(ns_pf_wc_ct c g us lab m G)) *
      cexp(ii * Cx(ns_pf_sb_crem c g us lab m G)) /\
    Kf G = C i G * cexp(ii * Cx(ns_pf_sb_crem c g us lab m G))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Kf" THEN ASM_REWRITE_TAC[ns_pf_wc_ct]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "N" THEN REWRITE_TAC[ns_pf_wc_ct; NS_PF_SB_CEXP_SPLIT] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* One scalar (pressure) wave term.                                          *)
(* ------------------------------------------------------------------------- *)

let ns_pf_wc_prterm = new_definition
 `ns_pf_wc_prterm (c:ns69ctx) (g:ns69geo) us lab (m:int) (Pi:real^(3,2)finite_sum->complex) (a:real^2) =
    ns_phys (ns69_h c)
      (\z y. lift(Re(Pi (ns_lpt2 (ns69_h c) (ns_lband lab) z (y + a)) *
                     cexp(ii * Cx(ns_kmphase c g us lab m z (y + a))))))`;;

let NS_PF_WC_PRTERM_POL = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (Pi:real^(3,2)finite_sum->complex) (a:real^2) w.
     &0 < fstcart w$1
     ==> ns_pf_wc_prterm c g us lab m Pi a (ns_pfpol_pol w) =
         lift(Re((Pi (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w))) *
                  cexp(ii * Cx(ns_pf_sb_crem c g us lab m
                    (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w)))))) *
                 cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_mer (ns_pfpol_pol w) = fstcart(w:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [GSYM PASTECART_FST_SND] THEN
    MATCH_MP_TAC NS_PF_POLAR_MER_POL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_wc_prterm; ns_phys; NS_PF_SB_KMPHASE_SPLIT; NS_PF_WC_LPT2_GR] THEN
  ASM_REWRITE_TAC[NS_PF_SB_CEXP_SPLIT] THEN
  MP_TAC(ISPECL [`ns_pf_sb_aint c g us lab m`; `w:real^(3,1)finite_sum`] NS_PF_WC_ANGLE_POL) THEN
  ASM_REWRITE_TAC[NS_PF_SB_AINT_INTEGER] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let NS_PF_WC_PRTERM_PD = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (Pi:real^(3,2)finite_sum->complex) (a:real^2)
    (w:real^(3,1)finite_sum) G.
     ns69_fixed c /\ ns_slot_system c g /\ &0 < fstcart w$1 /\
     ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w)) = G /\
     G IN ns_Edom c g lab /\ Pi differentiable (at G)
     ==> ns_pf_wc_prterm c g us lab m Pi a (ns_pfpol_pol w) =
           lift(Re(Pi G * cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) +
                                       ns_pf_sb_crem c g us lab m G)))) /\
         drop(partial_derivative 1 (\w. ns_pf_wc_prterm c g us lab m Pi a (ns_pfpol_pol w)) w) =
           Re(Cx(inv(sqrt(ns_bQ (ns_lband lab)))) *
              (ns_cop_r (ns69_h c) (ns_lband lab) Pi G +
               ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab G$1) * Pi G) *
              cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) + ns_pf_sb_crem c g us lab m G))) /\
         drop(partial_derivative 2 (\w. ns_pf_wc_prterm c g us lab m Pi a (ns_pfpol_pol w)) w) =
           Re(Cx(inv(sqrt(ns_bQ (ns_lband lab)))) *
              (ns_cop_z (ns69_h c) (ns_lband lab) Pi G +
               ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab G$3) * Pi G) *
              cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) + ns_pf_sb_crem c g us lab m G))) /\
         drop(partial_derivative 4 (\w. ns_pf_wc_prterm c g us lab m Pi a (ns_pfpol_pol w)) w) =
           Re(ii * Cx(ns_pf_sb_aint c g us lab m) * Pi G *
              cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) + ns_pf_sb_crem c g us lab m G)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Kf = \p:real^(3,2)finite_sum. (Pi:real^(3,2)finite_sum->complex) p *
                                            cexp(ii * Cx(ns_pf_sb_crem c g us lab m p))` THEN
  ABBREV_TAC `N = ns_pf_sb_aint c g us lab m` THEN
  SUBGOAL_THEN
   `!j. partial_derivative j (\w. ns_pf_wc_prterm c g us lab m Pi a (ns_pfpol_pol w)) w =
        partial_derivative j
          (\w'. lift(Re((Kf:real^(3,2)finite_sum->complex)
                          (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w'))) *
                        cexp(ii * Cx(N * drop(sndcart w')))))) w`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w':real^(3,1)finite_sum | &0 < fstcart w'$1}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; NS_PF_WC_OPEN_RPOS] THEN
    X_GEN_TAC `w':real^(3,1)finite_sum` THEN DISCH_TAC THEN
    EXPAND_TAC "Kf" THEN EXPAND_TAC "N" THEN ASM_SIMP_TAC[NS_PF_WC_PRTERM_POL];
    ALL_TAC] THEN
  SUBGOAL_THEN `G IN ns_ldom (ns69_h c) /\ &0 < (fstcart G)$1 /\ &0 < (fstcart G)$3 /\
                sndcart G IN ns_orect c g (&2 * ns69g_r0 g) lab`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(G:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
    REWRITE_TAC[ns_Edom; ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `G:real^(3,2)finite_sum`] NS_PF_WC_CREM_COP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `Pi:real^(3,2)finite_sum->complex`;
                 `\p:real^(3,2)finite_sum. lift(ns_pf_sb_crem c g us lab m p)`;
                 `G:real^(3,2)finite_sum`] NS_PF_WC_COP_MOD) THEN
  ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Kf:real^(3,2)finite_sum->complex) differentiable (at G)` ASSUME_TAC THENL
   [EXPAND_TAC "Kf" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `a:real^2`; `Kf:real^(3,2)finite_sum->complex`;
                 `N:real`; `w:real^(3,1)finite_sum`] NS_PF_WC_MOD_POLAR_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_cop_r (ns69_h c) (ns_lband lab) Kf G =
      (ns_cop_r (ns69_h c) (ns_lband lab) (Pi:real^(3,2)finite_sum->complex) G +
       Pi G * ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab G$1)) *
      cexp(ii * Cx(ns_pf_sb_crem c g us lab m G)) /\
    ns_cop_z (ns69_h c) (ns_lband lab) Kf G =
      (ns_cop_z (ns69_h c) (ns_lband lab) Pi G +
       Pi G * ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab G$3)) *
      cexp(ii * Cx(ns_pf_sb_crem c g us lab m G)) /\
    Kf G = Pi G * cexp(ii * Cx(ns_pf_sb_crem c g us lab m G))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Kf" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_pf_wc_prterm c g us lab m Pi a (ns_pfpol_pol w) =
    lift(Re((Pi:real^(3,2)finite_sum->complex) G *
            cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) + ns_pf_sb_crem c g us lab m G))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[NS_PF_WC_PRTERM_POL] THEN REWRITE_TAC[NS_PF_SB_CEXP_SPLIT] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  EXPAND_TAC "N" THEN REWRITE_TAC[NS_PF_SB_CEXP_SPLIT] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

print_string "NS_PF_WC_G9B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The base flow in polar coordinates, read in a band chart.                 *)
(* ------------------------------------------------------------------------- *)

let ns_pf_wc_db = new_definition
 `ns_pf_wc_db (c:ns69ctx) n j i (x:real^3) =
    drop(partial_derivative j (\x. lift(ns_bchart c n x$i)) x)`;;

let NS_PF_WC_OPEN_X3POS = prove
 (`open {x:real^3 | &0 < x$3}`,
  REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]);;

let NS_PF_WC_BCHART_SMOOTH = prove
 (`!(c:ns69ctx) n. ns69_fixed c ==> smooth_map_on {x:real^3 | &0 < x$3} (ns_bchart c n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_bchart c n = (\z. ns_bQ n rpow ns_aexp (ns69_h c) % ns69_uB c z) o ns_pf_sb_ppt (ns69_h c) n`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; NS_PF_SB_BCHART_EQ]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  SIMP_TAC[NS_PF_SB_OPEN_T1; NS_PF_SB_PPT_SMOOTH; NS_PF_WC_OPEN_X3POS] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; ns_pf_sb_ppt; SNDCART_PASTECART; LIFT_DROP;
                ns_unchart; VECTOR_3] THEN
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < ns_bQ n * (x:real^3)$3` MP_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; REAL_ARITH_TAC];
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN REWRITE_TAC[NS_PF_SB_OPEN_T1; ETA_AX] THEN
    MATCH_MP_TAC NS_PF_SB_UB_SMOOTH THEN ASM_REWRITE_TAC[]]);;

let NS_PF_WC_BCYL_CHART = prove
 (`!(c:ns69ctx) n (m:real^3).
     ns_bcyl c m = ns_bQ n rpow (--ns_aexp (ns69_h c)) % ns_bchart c n (ns_chart (ns69_h c) n m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_SB_BCHART_EQ; ns_pf_sb_ppt; NS_PF_WC_UNCHART_CHART; ns_bcyl] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN `ns_bQ n rpow (--ns_aexp (ns69_h c)) * ns_bQ n rpow ns_aexp (ns69_h c) = &1` SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_MUL_LINV THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_POLAR_BQ_POS];
    REWRITE_TAC[VECTOR_MUL_LID]]);;

let NS_PF_WC_OPEN_RT = prove
 (`open {w':real^(3,1)finite_sum | &0 < fstcart w'$1 /\ fstcart w'$3 < &1}`,
  SUBGOAL_THEN `{w':real^(3,1)finite_sum | &0 < fstcart w'$1 /\ fstcart w'$3 < &1} =
                {w' | fstcart w' IN ({x:real^3 | x$1 > &0} INTER {x:real^3 | x$3 < &1})}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SB_OPEN_FST_PRE THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]);;

(* The base flow in cylindrical components and its cylindrical derivatives  *)
(* (R, Z, theta) through a band chart.                                       *)
let NS_PF_WC_BASE_CD = prove
 (`!(c:ns69ctx) n (w:real^(3,1)finite_sum) i.
     ns69_fixed c /\ &0 < fstcart w$1 /\ fstcart w$3 < &1 /\ 1 <= i /\ i <= 3
     ==> ns_pfpol_cyl (ns69_uB c) w$i =
           ns_bQ n rpow (--ns_aexp (ns69_h c)) * ns_bchart c n (ns_chart (ns69_h c) n (fstcart w))$i /\
         ns_pfpol_cd (ns69_uB c) 1 i w =
           ns_bQ n rpow (--ns_aexp (ns69_h c)) * inv(sqrt(ns_bQ n)) *
           ns_pf_wc_db c n 1 i (ns_chart (ns69_h c) n (fstcart w)) /\
         ns_pfpol_cd (ns69_uB c) 2 i w =
           ns_bQ n rpow (--ns_aexp (ns69_h c)) * inv(ns_bQ n rpow ns_dexp (ns69_h c)) *
           ns_pf_wc_db c n 2 i (ns_chart (ns69_h c) n (fstcart w)) /\
         ns_pfpol_cd (ns69_uB c) 4 i w = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `qa = ns_bQ n rpow (--ns_aexp (ns69_h c))` THEN
  ABBREV_TAC `f = \x:real^3. lift(ns_bchart c n x$i)` THEN
  SUBGOAL_THEN
   `!w':real^(3,1)finite_sum. &0 < fstcart w'$1 /\ fstcart w'$3 < &1
        ==> lift(ns_pfpol_cyl (ns69_uB c) w'$i) = qa % (f:real^3->real^1) (ns_chart (ns69_h c) n (fstcart w'))`
  (LABEL_TAC "rep") THENL
   [X_GEN_TAC `w':real^(3,1)finite_sum` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `fstcart(w':real^(3,1)finite_sum)`; `sndcart(w':real^(3,1)finite_sum)`]
                  NS_PF_STATE_BASE_CYL) THEN
    ASM_REWRITE_TAC[PASTECART_FST_SND] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "f" THEN EXPAND_TAC "qa" THEN
    REWRITE_TAC[SPECL [`c:ns69ctx`; `n:num`] NS_PF_WC_BCYL_CHART; VECTOR_MUL_COMPONENT; LIFT_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pfpol_cyl (ns69_uB c) w$i = qa * ns_bchart c n (ns_chart (ns69_h c) n (fstcart w))$i`
  (fun th -> REWRITE_TAC[th]) THENL
   [USE_THEN "rep" (MP_TAC o C MP (CONJ (ASSUME `&0 < fstcart(w:real^(3,1)finite_sum)$1`)
                                         (ASSUME `fstcart(w:real^(3,1)finite_sum)$3 < &1`)) o
                    SPEC `w:real^(3,1)finite_sum`) THEN
    EXPAND_TAC "f" THEN REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ns_pfpol_cd (ns69_uB c) j i w =
        drop(partial_derivative j (\w':real^(3,1)finite_sum. qa % (f:real^3->real^1) (ns_chart (ns69_h c) n (fstcart w'))) (w:real^(3,1)finite_sum))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[ns_pfpol_cd] THEN AP_TERM_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w':real^(3,1)finite_sum | &0 < fstcart w'$1 /\ fstcart w'$3 < &1}` THEN
    REWRITE_TAC[IN_ELIM_THM; NS_PF_WC_OPEN_RT] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w':real^(3,1)finite_sum` THEN STRIP_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `w':real^(3,1)finite_sum`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `x = ns_chart (ns69_h c) n (fstcart(w:real^(3,1)finite_sum))` THEN
  MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:real^3->real^1) differentiable (at x)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
    REWRITE_TAC[NS_PF_WC_OPEN_X3POS; IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXPAND_TAC "f" THEN
      SUBGOAL_THEN `(\x:real^3. lift(ns_bchart c n x$i)) = (\v:real^3. lift(v$i)) o ns_bchart c n`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN
      ASM_SIMP_TAC[NS_PF_WC_BCHART_SMOOTH; NS_PF_WC_OPEN_X3POS] THEN
      REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
      EXPAND_TAC "x" THEN REWRITE_TAC[ns_chart; VECTOR_3] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`; `w:real^(3,1)finite_sum`] NS_PF_WC_CHART_FST_PD) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. partial_derivative j (\w':real^(3,1)finite_sum. qa % (f:real^3->real^1) (ns_chart (ns69_h c) n (fstcart w'))) (w:real^(3,1)finite_sum) =
        qa % frechet_derivative f (at x) (partial_derivative j (\w':real^(3,1)finite_sum. ns_chart (ns69_h c) n (fstcart w')) w)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `((f:real^3->real^1) o (\w':real^(3,1)finite_sum. ns_chart (ns69_h c) n (fstcart w')))
                    differentiable (at w)` ASSUME_TAC THENL
     [MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`j:num`; `qa:real`;
                   `(f:real^3->real^1) o (\w':real^(3,1)finite_sum. ns_chart (ns69_h c) n (fstcart w'))`;
                   `w:real^(3,1)finite_sum`] PARTIAL_DERIVATIVE_CMUL) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`j:num`; `\w':real^(3,1)finite_sum. ns_chart (ns69_h c) n (fstcart w')`;
                   `f:real^3->real^1`; `w:real^(3,1)finite_sum`] PARTIAL_DERIVATIVE_CHAIN) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:real^3->real^1`; `x:real^3`] NS_PF_POLAR_FD_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_CMUL th; MATCH_MP LINEAR_0 th]) THEN
  REWRITE_TAC[GSYM partial_derivative; DROP_CMUL; DROP_VEC; REAL_MUL_RZERO; VECTOR_MUL_RZERO] THEN
  EXPAND_TAC "f" THEN REWRITE_TAC[ns_pf_wc_db] THEN REAL_ARITH_TAC);;

print_string "NS_PF_WC_G9C_LOADED\n";;

(* ========================================================================= *)
(* Fragment g10: the first-order part of the linearized residual of one     *)
(* wave term.  For the physical term u of an amplitude C (label, harmonic,  *)
(* shift a) the cylindrical components of d_t u + (u_B . grad) u +          *)
(* (u . grad) u_B are Q^(-A-1/2) Re(lu_i e^(i Phi)) with the chart          *)
(* expression lu of (9.1)-(9.2) (time and pulse transport, base transport,  *)
(* phase gradient, frame connections, base gradient); for the physical     *)
(* term P of a pressure amplitude Pi, grad P has components                 *)
(* Q^(-1/2) Re(lp_i e^(i Phi)).                                              *)
(* ========================================================================= *)

let NS_PF_WC_QS_TIME = prove
 (`!h n. inv(ns_bQ n * ns_beps h n) = ns_bQ n rpow (--ns_aexp h) * inv(sqrt(ns_bQ n))`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
  REWRITE_TAC[ns_aexp; ns_beps; RPOW_NEG] THEN ASM_SIMP_TAC[RPOW_ADD] THEN
  ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE] THEN REWRITE_TAC[GSYM REAL_INV_MUL] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `sqrt(ns_bQ n) * sqrt(ns_bQ n) = ns_bQ n` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  CONV_TAC REAL_RING);;

let NS_PF_WC_QS_DEXP = prove
 (`!h n. inv(ns_bQ n rpow ns_dexp h) = inv(sqrt(ns_bQ n)) * ns_beps h n`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_WC_RPOW_DEXP_EPS) THEN
  MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_bQ n rpow ns_dexp h /\ &0 < sqrt(ns_bQ n)` MP_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; SQRT_POS_LT]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

(* Pushing real coefficients into real parts.                                *)
let NS_PF_WC_RE_PUSH = prove
 (`(!r z. r * Re z = Re(Cx r * z)) /\ (!r z. Re z * r = Re(Cx r * z)) /\
   (!r z. Re z / r = Re(Cx(inv r) * z)) /\
   (!z w. Re z + Re w = Re(z + w)) /\ (!z w. Re z - Re w = Re(z - w))`,
  REWRITE_TAC[RE_MUL_CX; RE_ADD; RE_SUB; real_div] THEN REAL_ARITH_TAC);;

(* The full chart derivatives of an amplitude along the phase.             *)
let ns_pf_wc_d1 = new_definition
 `ns_pf_wc_d1 (c:ns69ctx) (g:ns69geo) us lab (m:int) (C:real^(3,2)finite_sum->complex) (p:real^(3,2)finite_sum) =
    ns_cop_r (ns69_h c) (ns_lband lab) C p +
    ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab p$1) * C p`;;

let ns_pf_wc_d2 = new_definition
 `ns_pf_wc_d2 (c:ns69ctx) (g:ns69geo) us lab (m:int) (C:real^(3,2)finite_sum->complex) (p:real^(3,2)finite_sum) =
    ns_cop_z (ns69_h c) (ns_lband lab) C p +
    ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab p$3) * C p`;;

let ns_pf_wc_dt = new_definition
 `ns_pf_wc_dt (c:ns69ctx) (g:ns69geo) us lab (m:int) (C:real^(3,2)finite_sum->complex) (p:real^(3,2)finite_sum) =
    ns_cop_t (ns69_h c) (ns_lband lab) C p + ii * Cx(ns_pf_wc_ct c g us lab m p) * C p`;;

(* The normalized first-order velocity residual of one wave term.          *)
let ns_pf_wc_lu = new_definition
 `ns_pf_wc_lu (c:ns69ctx) (g:ns69geo) us lab (m:int) (C:num->real^(3,2)finite_sum->complex) i
              (p:real^(3,2)finite_sum) =
    ns_pf_wc_dt c g us lab m (C i) p +
    Cx(ns_bb c (ns_lband lab) (fstcart p)) * ns_pf_wc_d1 c g us lab m (C i) p +
    Cx(ns_bF c (ns_lband lab) (fstcart p)) * (ii * Cx(ns_pf_sb_aint c g us lab m) * C i p) +
    Cx(ns_bG c (ns_lband lab) (fstcart p)) * ns_pf_wc_d2 c g us lab m (C i) p +
    (if i = 1
     then --(Cx(&2 * ns_bF c (ns_lband lab) (fstcart p))) * C 2 p +
          Cx(ns_pf_wc_db c (ns_lband lab) 1 1 (fstcart p)) * C 1 p +
          Cx(ns_beps (ns69_h c) (ns_lband lab) * ns_pf_wc_db c (ns_lband lab) 2 1 (fstcart p)) * C 3 p
     else if i = 2
     then Cx(ns_bF c (ns_lband lab) (fstcart p)) * C 1 p +
          Cx(ns_pf_wc_db c (ns_lband lab) 1 2 (fstcart p)) * C 1 p +
          Cx(ns_bb c (ns_lband lab) (fstcart p) / (fstcart p)$1) * C 2 p +
          Cx(ns_beps (ns69_h c) (ns_lband lab) * ns_pf_wc_db c (ns_lband lab) 2 2 (fstcart p)) * C 3 p
     else Cx(ns_pf_wc_db c (ns_lband lab) 1 3 (fstcart p)) * C 1 p +
          Cx(ns_beps (ns69_h c) (ns_lband lab) * ns_pf_wc_db c (ns_lband lab) 2 3 (fstcart p)) * C 3 p)`;;

let ns_pf_wc_lp = new_definition
 `ns_pf_wc_lp (c:ns69ctx) (g:ns69geo) us lab (m:int) (Pi:real^(3,2)finite_sum->complex) i
              (p:real^(3,2)finite_sum) =
    if i = 1 then ns_pf_wc_d1 c g us lab m Pi p
    else if i = 2 then ii * Cx(ns_pf_sb_aint c g us lab m / (fstcart p)$1) * Pi p
    else ns_pf_wc_d2 c g us lab m Pi p`;;

let NS_PF_WC_CYL_ADD3 = prove
 (`!(A:real^(3,1)finite_sum->real^3) B D w.
     ns_pfpol_cyl (\z. A z + B z + D z) w$1 =
       A(ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w)) + B(ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w)) +
       D(ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w)) /\
     ns_pfpol_cyl (\z. A z + B z + D z) w$2 =
       A(ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w)) + B(ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w)) +
       D(ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w)) /\
     ns_pfpol_cyl (\z. A z + B z + D z) w$3 =
       A(ns_pfpol_pol w)$3 + B(ns_pfpol_pol w)$3 + D(ns_pfpol_pol w)$3`,
  REWRITE_TAC[ns_pfpol_cyl; VECTOR_3; DOT_LADD; VECTOR_ADD_COMPONENT]);;

(* The first-order velocity part of the linearized residual of one           *)
(* wave term, in cylindrical components at a polar point.                   *)
let NS_PF_WC_LT_U = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (C:num->real^(3,2)finite_sum->complex) (a:real^2)
    (w:real^(3,1)finite_sum) G.
     ns69_fixed c /\ ns_slot_system c g /\ &0 < fstcart w$1 /\ fstcart w$3 < &1 /\
     ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w)) = G /\
     G IN ns_Edom c g lab /\ (!i. 1 <= i /\ i <= 3 ==> C i differentiable (at G)) /\
     ns_pf_wc_pterm c g us lab m C a differentiable (at (ns_pfpol_pol w))
     ==> !i. 1 <= i /\ i <= 3
             ==> ns_pfpol_cyl
                   (\z. partial_derivative 4 (ns_pf_wc_pterm c g us lab m C a) z +
                        vsum(1..3) (\j. ns69_uB c z$j % partial_derivative j (ns_pf_wc_pterm c g us lab m C a) z) +
                        vsum(1..3) (\j. ns_pf_wc_pterm c g us lab m C a z$j % partial_derivative j (ns69_uB c) z)) w$i =
                 Re(Cx(ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) * inv(sqrt(ns_bQ (ns_lband lab)))) *
                    ns_pf_wc_lu c g us lab m C i G *
                    cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) + ns_pf_sb_crem c g us lab m G)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_uB c differentiable (at (ns_pfpol_pol w))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_SIMP_TAC[NS_PF_SB_UB_SMOOTH; NS_PF_SB_OPEN_T1; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[ns_pfpol_pol; SNDCART_PASTECART; LIFT_DROP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_wc_pterm c g us lab m C a`; `w:real^(3,1)finite_sum`] NS_PF_POLAR_K_T) THEN
  MP_TAC(ISPECL [`ns69_uB c`; `ns_pf_wc_pterm c g us lab m C a`; `w:real^(3,1)finite_sum`] NS_PF_WC_K_TRANS2) THEN
  MP_TAC(ISPECL [`ns_pf_wc_pterm c g us lab m C a`; `ns69_uB c`; `w:real^(3,1)finite_sum`] NS_PF_WC_K_TRANS2) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun k -> MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `C:num->real^(3,2)finite_sum->complex`; `a:real^2`; `w:real^(3,1)finite_sum`;
                 `G:real^(3,2)finite_sum`; k] NS_PF_WC_TERM_CD) THEN
                      ASM_SIMP_TAC[ARITH] THEN STRIP_TAC) [`1`; `2`; `3`] THEN
  MAP_EVERY (fun k -> MP_TAC(ISPECL [`c:ns69ctx`; `ns_lband lab`; `w:real^(3,1)finite_sum`; k] NS_PF_WC_BASE_CD) THEN
                      ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC) [`1`; `2`; `3`] THEN
  SUBGOAL_THEN `ns_chart (ns69_h c) (ns_lband lab) (fstcart(w:real^(3,1)finite_sum)) = fstcart(G:real^(3,2)finite_sum)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pfpol_gr (ns69_h c) (ns_lband lab) a
                   (ns_chart (ns69_h c) (ns_lband lab) (fstcart(w:real^(3,1)finite_sum))) = G` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[NS_PF_POLAR_GR];
    ALL_TAC] THEN
  SUBGOAL_THEN `fstcart(w:real^(3,1)finite_sum)$1 = sqrt(ns_bQ (ns_lband lab)) * (fstcart(G:real^(3,2)finite_sum))$1 /\
                ~(sqrt(ns_bQ (ns_lband lab)) = &0) /\ ~((fstcart(G:real^(3,2)finite_sum))$1 = &0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_lband lab` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < sqrt(ns_bQ (ns_lband lab))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    UNDISCH_TAC `ns_chart (ns69_h c) (ns_lband lab) (fstcart(w:real^(3,1)finite_sum)) = fstcart(G:real^(3,2)finite_sum)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ns_chart; VECTOR_3] THEN
    UNDISCH_TAC `&0 < fstcart(w:real^(3,1)finite_sum)$1` THEN
    UNDISCH_TAC `&0 < sqrt(ns_bQ (ns_lband lab))` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[NS_PF_WC_CYL_ADD3] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NS_PF_WC_RE_PUSH] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_pf_wc_lu; ns_pf_wc_d1; ns_pf_wc_d2; ns_pf_wc_dt; ns_bb; ns_bF; ns_bG; ARITH] THEN
  REWRITE_TAC[NS_PF_WC_QS_TIME; NS_PF_WC_QS_DEXP] THEN
  REWRITE_TAC[CX_MUL; CX_INV; CX_DIV; CX_ADD; CX_SUB; CX_NEG] THEN
  UNDISCH_TAC `~(sqrt(ns_bQ (ns_lband lab)) = &0)` THEN
  UNDISCH_TAC `~((fstcart(G:real^(3,2)finite_sum))$1 = &0)` THEN
  REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

(* The pressure gradient of one scalar wave term.                            *)
let NS_PF_WC_LT_P = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (Pi:real^(3,2)finite_sum->complex) (a:real^2)
    (w:real^(3,1)finite_sum) G.
     ns69_fixed c /\ ns_slot_system c g /\ &0 < fstcart w$1 /\
     ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w)) = G /\
     G IN ns_Edom c g lab /\ Pi differentiable (at G) /\
     ns_pf_wc_prterm c g us lab m Pi a differentiable (at (ns_pfpol_pol w))
     ==> !i. 1 <= i /\ i <= 3
             ==> ns_pfpol_cyl (\z. ns_grad (ns_pf_wc_prterm c g us lab m Pi a) z) w$i =
                 Re(Cx(inv(sqrt(ns_bQ (ns_lband lab)))) * ns_pf_wc_lp c g us lab m Pi i G *
                    cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) + ns_pf_sb_crem c g us lab m G)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_pf_wc_prterm c g us lab m Pi a`; `w:real^(3,1)finite_sum`] NS_PF_POLAR_K_GRAD) THEN
  MP_TAC(ISPECL [`ns_pf_wc_prterm c g us lab m Pi a`; `w:real^(3,1)finite_sum`] NS_PF_WC_K_GRAD_R) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `Pi:real^(3,2)finite_sum->complex`; `a:real^2`; `w:real^(3,1)finite_sum`;
                 `G:real^(3,2)finite_sum`] NS_PF_WC_PRTERM_PD) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `fstcart(w:real^(3,1)finite_sum)$1 = sqrt(ns_bQ (ns_lband lab)) * (fstcart(G:real^(3,2)finite_sum))$1 /\
                ~(sqrt(ns_bQ (ns_lband lab)) = &0) /\ ~((fstcart(G:real^(3,2)finite_sum))$1 = &0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_lband lab` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < sqrt(ns_bQ (ns_lband lab))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    UNDISCH_TAC `ns_pfpol_gr (ns69_h c) (ns_lband lab) a
                   (ns_chart (ns69_h c) (ns_lband lab) (fstcart(w:real^(3,1)finite_sum))) = G` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[NS_PF_POLAR_GR; ns_chart; VECTOR_3] THEN
    UNDISCH_TAC `&0 < fstcart(w:real^(3,1)finite_sum)$1` THEN
    UNDISCH_TAC `&0 < sqrt(ns_bQ (ns_lband lab))` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ns_pfpol_cyl; VECTOR_3] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NS_PF_WC_RE_PUSH] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_pf_wc_lp; ns_pf_wc_d1; ns_pf_wc_d2; ARITH] THEN
  REWRITE_TAC[CX_MUL; CX_INV; CX_DIV; CX_ADD; CX_SUB; CX_NEG] THEN
  UNDISCH_TAC `~(sqrt(ns_bQ (ns_lband lab)) = &0)` THEN
  UNDISCH_TAC `~((fstcart(G:real^(3,2)finite_sum))$1 = &0)` THEN
  REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

print_string "NS_PF_WC_G10A_LOADED\n";;

(* ========================================================================= *)
(* Fragment g11: every wave field is a curl, for a general normalization    *)
(* exponent e (the curl raises e by 1/2).  NS_PF_WC_LABEL_CURL_GEN and      *)
(* NS_PF_WC_WAVE_CURL_GEN are the proofs of NS_PF_WC_LABEL_CURL and          *)
(* NS_PF_WAVE_CURL of ns_pf_wavecurl_f0.ml with the exponent A - 1/2         *)
(* replaced by e (used for the viscous term -Delta w = curl curl w of        *)
(* Prop 9.1).                                                                *)
(* ========================================================================= *)

let NS_PF_WC_BQ_RPOW_HALF2 = prove
 (`!n e. ns_bQ n rpow (--e) * inv(sqrt(ns_bQ n)) = ns_bQ n rpow (--(e + &1 / &2))`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`n:num`; `e + &1 / &2`] NS_PF_WC_BQ_RPOW_HALF) THEN
  REWRITE_TAC[REAL_ARITH `(e + &1 / &2) - &1 / &2 = e`]);;

let NS_PF_WC_LABEL_CURL_GEN = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab
    (z:real^(3,1)finite_sum) (y:real^2) qb e.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE Hs /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> smooth_map_on (ns_ldom (ns69_h c)) (wpot lab m i) /\
                (!p. ~(wpot lab m i p = vec 0)
                     ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                         fstcart p IN ns_Kstar c g lab)) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) qb
     ==> ns_gcurl (ns69_h c)
           (\z y. ns_bQ (ns_lband lab) rpow (--e) %
                  vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z y)
                                 (\i. wpot lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z))) z y =
         if ns_lpt2 (ns69_h c) (ns_lband lab) z y IN ns_Edom c g lab
         then ns_bQ (ns_lband lab) rpow (--(e + &1 / &2)) %
              vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z y)
                             (\i. ns_vamp c g us wpot lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y))
                             (fstcart z))
         else vec 0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool) /\ pastecart z y IN S`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN Hs
        ==> smooth_map_on S
              (\w. ns_wave_term (ns_kmphase c g us lab m (fstcart w) (sndcart w))
                     (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                            (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)))
                     (fstcart(fstcart w)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_WAVE_VEC_SMOOTH THEN
    REWRITE_TAC[ETA_AX] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN Hs
        ==> (\w. ns_wave_term (ns_kmphase c g us lab m (fstcart w) (sndcart w))
                   (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                          (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)))
                   (fstcart(fstcart w))) differentiable (at (pastecart z y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`;
                 `\z:real^(3,1)finite_sum. \y:real^2.
                    vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z y)
                                   (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                                          (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z))`;
                 `ns_bQ (ns_lband lab) rpow (--e)`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_WC_GCURL_CMUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_VSUM THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`;
                 `\m:int. \z:real^(3,1)finite_sum. \y:real^2.
                    ns_wave_term (ns_kmphase c g us lab m z y)
                      (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                             (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z)`;
                 `Hs:int->bool`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_WC_GCURL_VSUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THENL
   [(* E+ contains the lifted point: the velocity amplitudes *)
    SUBGOAL_THEN
     `!m. m IN Hs
          ==> ns_gcurl (ns69_h c)
                (\z y. ns_wave_term (ns_kmphase c g us lab m z y)
                         (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                                (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z)) z y =
              inv(sqrt(ns_bQ (ns_lband lab))) %
              ns_wave_term (ns_kmphase c g us lab m z y)
                (\i. ns_vamp c g us wpot lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z)`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:int` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                     `(wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m`;
                     `z:real^(3,1)finite_sum`; `y:real^2`; `S:real^((3,1)finite_sum,2)finite_sum->bool`]
                    NS_PF_WC_TERM_CURL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
        EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
        ASM SET_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; ns_vamp; ns_lnorm; ETA_AX];
      ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_LMUL; VECTOR_MUL_ASSOC; NS_PF_WC_BQ_RPOW_HALF2] THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
    (* E+ misses the lifted point: every term vanishes near it *)
    REWRITE_TAC[VECTOR_MUL_EQ_0] THEN DISJ2_TAC THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `(wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m`;
                   `z:real^(3,1)finite_sum`; `y:real^2`; `qb:real`] NS_PF_WC_TERM_VANISH) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `O:real^((3,1)finite_sum,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC NS_PF_WC_GCURL_ZERO THEN EXISTS_TAC `O:real^((3,1)finite_sum,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_TERM_ZERO THEN ASM_SIMP_TAC[]]);;


let NS_PF_WC_WAVE_CURL_GEN = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> !(Hs:int->bool) e (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
         (z:real^(3,1)finite_sum) (y:real^2).
          FINITE Hs /\ ~(&0 IN Hs) /\
          (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                 ==> ?alpha. ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. wpot lab m i)) /\
          &0 < ns_rr2 z /\ drop(sndcart z) < &1
          ==> ns_gcurl (ns69_h c) (ns_wave_field c g us Hs e wpot) z y =
              ns_wave_field c g us Hs (e + &1 / &2)
                (\lab m i p. ns_vamp c g us wpot lab m i p) z y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  (* smoothness and supports of the potential amplitudes *)
  SUBGOAL_THEN
   `!lab m i. lab IN ns_labels c g /\ m IN (Hs:int->bool) /\ 1 <= i /\ i <= 3
              ==> smooth_map_on (ns_ldom (ns69_h c))
                    ((wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i) /\
                  (!p. ~(wpot lab m i p = vec 0)
                       ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                           fstcart p IN ns_Kstar c g lab)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`; `i:num`] o check (is_forall o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `alpha:real`) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                   `\lab. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                   `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `qb = ns_qq (ns69_h c) z + &1` THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN ns_local_domain (ns69_h c) qb` ASSUME_TAC THENL
   [REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN EXPAND_TAC "qb" THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* localization of the potential *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `e:real`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `z:real^(3,1)finite_sum`; `y:real^2`; `qb:real`] NS_PF_WC_WAVE_LOCAL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `O:real^((3,1)finite_sum,2)finite_sum->bool`
    (X_CHOOSE_THEN `L:(num#(int#int#int)#bool)->bool` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool) /\ pastecart z y IN S`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_gcurl (ns69_h c) (ns_wave_field c g us Hs e wpot) z y =
    ns_gcurl (ns69_h c)
      (\z y. vsum L (\lab. ns_bQ (ns_lband lab) rpow (--e) %
                           vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z y)
                                          (\i. wpot lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y))
                                          (fstcart z)))) z y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_GCURL_LOCAL THEN
    EXISTS_TAC `O:real^((3,1)finite_sum,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the label terms are jointly differentiable *)
  SUBGOAL_THEN
   `!lab. lab IN L
          ==> (\w. ns_bQ (ns_lband lab) rpow (--e) %
                   vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m (fstcart w) (sndcart w))
                                  (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                                         (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)))
                                  (fstcart(fstcart w)))) differentiable (at (pastecart z y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN EXPAND_TAC "S" THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_VEC_SMOOTH THEN REWRITE_TAC[ETA_AX] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`;
                 `\lab:num#(int#int#int)#bool. \z:real^(3,1)finite_sum. \y:real^2.
                    ns_bQ (ns_lband lab) rpow (--e) %
                    vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z y)
                                   (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                                          (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z))`;
                 `L:(num#(int#int#int)#bool)->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
                NS_PF_WC_GCURL_VSUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_wave_field] THEN
  SUBGOAL_THEN `ns_labs_at c g z y =
                {lab | lab IN L /\ ns_lpt2 (ns69_h c) (ns_lband lab) z y IN ns_Edom c g lab}`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (y:real^2)` o
      check (fun th -> can (find_term ((=) `ns_labs_at`)) (concl th))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    UNDISCH_TAC `(L:(num#(int#int#int)#bool)->bool) SUBSET ns_labels c g` THEN
    REWRITE_TAC[ns_labs_at] THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_RESTRICT_SET] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_WC_LABEL_CURL_GEN THEN EXISTS_TAC `qb:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:int` THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `ns_Kstar`)) (concl th) &&
                                                 is_forall (concl th))) THEN
  ASM SET_TAC[]);;


print_string "NS_PF_WC_G11_LOADED\n";;

(* ========================================================================= *)
(* Fragment g12: physical vector calculus for Proposition 9.1.  The         *)
(* difference of NS residuals about a background is the linearized         *)
(* operator plus the quadratic term; the Laplacian of a curl is minus its   *)
(* double curl.                                                              *)
(* ========================================================================= *)

let NS_PF_WC_PD_ADD_ON = prove
 (`!s (u:real^(3,1)finite_sum->real^N) w i z.
     open s /\ z IN s /\ smooth_map_on s u /\ smooth_map_on s w
     ==> partial_derivative i (\z. u z + w z) z = partial_derivative i u z + partial_derivative i w z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_WC_PD2_ADD_ON = prove
 (`!s (u:real^(3,1)finite_sum->real^N) w i j z.
     open s /\ z IN s /\ smooth_map_on s u /\ smooth_map_on s w
     ==> partial_derivative i (partial_derivative j (\z. u z + w z)) z =
         partial_derivative i (partial_derivative j u) z + partial_derivative i (partial_derivative j w) z`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative i (\z. partial_derivative j (u:real^(3,1)finite_sum->real^N) z +
                              partial_derivative j w z) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_PD_ADD_ON THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_WC_PD_ADD_ON THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]]);;

(* The residual about a background: linearized operator plus quadratic part. *)
let NS_PF_WC_RES_LIN = prove
 (`!s (u:real^(3,1)finite_sum->real^3) w (p:real^(3,1)finite_sum->real^1) q z.
     open s /\ z IN s /\ smooth_map_on s u /\ smooth_map_on s w /\ smooth_map_on s p /\ smooth_map_on s q
     ==> ns_residual (&1) (\z. u z + w z) (\z. p z + q z) z - ns_residual (&1) u p z -
         vsum(1..3) (\j. w z$j % partial_derivative j w z) =
         partial_derivative 4 w z +
         vsum(1..3) (\j. u z$j % partial_derivative j w z) +
         vsum(1..3) (\j. w z$j % partial_derivative j u z) -
         ns_laplacian w z + ns_grad q z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_residual; ns_laplacian; ns_grad] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `w:real^(3,1)finite_sum->real^3`] NS_PF_WC_PD_ADD_ON) THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `p:real^(3,1)finite_sum->real^1`;
                 `q:real^(3,1)finite_sum->real^1`] NS_PF_WC_PD_ADD_ON) THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `w:real^(3,1)finite_sum->real^3`] NS_PF_WC_PD2_ADD_ON) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[VSUM_3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH; DROP_ADD; VECTOR_MUL_COMPONENT; VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* The Laplacian of a field that is locally a curl is minus its double curl. *)
let NS_PF_WC_LAP_CURLCURL = prove
 (`!s (w:real^(3,1)finite_sum->real^3) v z.
     open s /\ z IN s /\ smooth_map_on s w /\ smooth_map_on s v /\ (!y. y IN s ==> w y = ns_curl v y)
     ==> ns_laplacian w z = --(ns_curl (ns_curl w) z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `w:real^(3,1)finite_sum->real^3`; `z:real^(3,1)finite_sum`]
                NS_PF_POLAR_LAPLACIAN_CURL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ns_grad (\z. lift(ns_div (w:real^(3,1)finite_sum->real^3) z)) z = vec 0` SUBST1_TAC THENL
   [SUBGOAL_THEN `!i. partial_derivative i (\z. lift(ns_div (w:real^(3,1)finite_sum->real^3) z)) z = vec 0`
    MP_TAC THENL
     [GEN_TAC THEN TRANS_TAC EQ_TRANS `partial_derivative i (\z:real^(3,1)finite_sum. vec 0:real^1) z` THEN
      CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]] THEN
      MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
      TRANS_TAC EQ_TRANS `ns_div (ns_curl (v:real^(3,1)finite_sum->real^3)) y` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_DIV_LOCAL THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_DIV_CURL THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[]];
      DISCH_TAC THEN ASM_SIMP_TAC[ns_grad; CART_EQ; LAMBDA_BETA; VEC_COMPONENT; DROP_VEC]];
    REWRITE_TAC[VECTOR_SUB_LZERO]]);;

(* The wave pressure is locally a finite label sum (cf. NS_PF_WC_WAVE_LOCAL). *)
let NS_PF_WC_WAVE_PR_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (f:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (z:real^(3,1)finite_sum) (y:real^2) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     (!lab m. lab IN ns_labels c g /\ m IN Hs
              ==> !p. ~(f lab m p = vec 0)
                      ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) qb
     ==> ?O L. open O /\ pastecart z y IN O /\
               O SUBSET {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb} /\
               FINITE L /\ L SUBSET ns_labels c g /\
               (!w. w IN O ==> ns_labs_at c g (fstcart w) (sndcart w) SUBSET L) /\
               (!w. w IN O
                    ==> ns_wave_pr c g us Hs f (fstcart w) (sndcart w) =
                        lift(sum L (\lab. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c))) *
                                      sum Hs (\m. Re(f lab m (ns_lpt2 (ns69_h c) (ns_lband lab)
                                                                 (fstcart w) (sndcart w)) *
                                                     cexp(ii * Cx(ns_kmphase c g us lab m
                                                                    (fstcart w) (sndcart w))))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system];
      UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_OPEN_LIFT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `q0 = ns_qq (ns69_h c) z` THEN
  SUBGOAL_THEN `&0 < q0` ASSUME_TAC THENL
   [EXPAND_TAC "q0" THEN MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(z:real^(3,1)finite_sum) IN ns_local_domain (ns69_h c) qb` THEN
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum |
                 w IN S /\ q0 / &2 < drop(lift(ns_qq (ns69_h c) (fstcart w)))}` THEN
  EXISTS_TAC `{lab | lab IN ns_labels c g /\ q0 / &8 < ns_bQ (ns_lband lab)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_LOC_OPEN_GT THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_LIFT_QQ_CONT THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP; FSTCART_PASTECART] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    EXPAND_TAC "S" THEN SET_TAC[];
    MATCH_MP_TAC NS_PF_SB_LABELS_NEAR_FINITE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    SET_TAC[];
    X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP; ns_local_domain] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_SB_LABS_AT_NEAR THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP; ns_local_domain] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_wave_pr; LIFT_EQ] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_LABS_AT_NEAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    REWRITE_TAC[IN_ELIM_THM; ns_labs_at] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ENTIRE] THEN DISJ2_TAC THEN
    MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m
                    (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart(w:real^((3,1)finite_sum,2)finite_sum)) (sndcart w)) =
                  Cx(&0)` (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; RE_CX]) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`] o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_rect`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart(w:real^((3,1)finite_sum,2)finite_sum))
                                       (sndcart w)`) THEN
    UNDISCH_TAC `~(ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart(w:real^((3,1)finite_sum,2)finite_sum)) (sndcart w)
                   IN ns_Edom c g lab)` THEN
    REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
    ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[]]);;

print_string "NS_PF_WC_G12A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The first-order linearized residual of one wave term at a physical point. *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_LTU_PHYS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (C:num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_slot_system c g /\ &0 < ns_rr2 z /\ drop(sndcart z) < &1 /\
     ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_Edom c g lab /\
     (!i. 1 <= i /\ i <= 3
          ==> C i differentiable (at (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))) /\
     ns_pf_wc_pterm c g us lab m C (vec 0) differentiable (at z)
     ==> partial_derivative 4 (ns_pf_wc_pterm c g us lab m C (vec 0)) z +
         vsum(1..3) (\j. ns69_uB c z$j % partial_derivative j (ns_pf_wc_pterm c g us lab m C (vec 0)) z) +
         vsum(1..3) (\j. ns_pf_wc_pterm c g us lab m C (vec 0) z$j % partial_derivative j (ns69_uB c) z) =
         (ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) * inv(sqrt(ns_bQ (ns_lband lab)))) %
         ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
           (\i. ns_pf_wc_lu c g us lab m C i (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
           (fstcart z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_WC_POL_MER_ANGLE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (ns_mer z)$1 /\ (ns_mer z)$3 < &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_mer; VECTOR_3] THEN ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `C:num->real^(3,2)finite_sum->complex`; `vec 0:real^2`;
                 `pastecart (ns_mer z) (lift(ns_angle z)):real^(3,1)finite_sum`;
                 `ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))`] NS_PF_WC_LT_U) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  ANTS_TAC THENL [REWRITE_TAC[GSYM NS_PF_WC_LPT2_GR; VECTOR_ADD_RID]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z))`;
                 `\i. ns_pf_wc_lu c g us lab m C i (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)))`;
                 `pastecart (ns_mer z) (lift(ns_angle z)):real^(3,1)finite_sum`] NS_PF_WC_WAVE_TERM_CYL) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CYL_EQ THEN EXISTS_TAC `ns_angle z` THEN
  REWRITE_TAC[DOT_LMUL; VECTOR_MUL_COMPONENT] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o
    check (fun th -> can (find_term ((=) `ns_pf_wc_lu`)) (concl th) && is_forall (concl th))) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  REWRITE_TAC[ARITH; ns_pfpol_cyl; VECTOR_3; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[NS_PF_SB_KMPHASE_SPLIT; RE_MUL_CX; GSYM COMPLEX_MUL_ASSOC]);;

let NS_PF_WC_LTP_PHYS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (Pi:real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_slot_system c g /\ &0 < ns_rr2 z /\
     ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_Edom c g lab /\
     Pi differentiable (at (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)))) /\
     ns_pf_wc_prterm c g us lab m Pi (vec 0) differentiable (at z)
     ==> ns_grad (ns_pf_wc_prterm c g us lab m Pi (vec 0)) z =
         inv(sqrt(ns_bQ (ns_lband lab))) %
         ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
           (\i. ns_pf_wc_lp c g us lab m Pi i (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
           (fstcart z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_WC_POL_MER_ANGLE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (ns_mer z)$1` ASSUME_TAC THENL
   [REWRITE_TAC[ns_mer; VECTOR_3] THEN ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `Pi:real^(3,2)finite_sum->complex`; `vec 0:real^2`;
                 `pastecart (ns_mer z) (lift(ns_angle z)):real^(3,1)finite_sum`;
                 `ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))`] NS_PF_WC_LT_P) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  ANTS_TAC THENL [REWRITE_TAC[GSYM NS_PF_WC_LPT2_GR; VECTOR_ADD_RID]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z))`;
                 `\i. ns_pf_wc_lp c g us lab m Pi i (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)))`;
                 `pastecart (ns_mer z) (lift(ns_angle z)):real^(3,1)finite_sum`] NS_PF_WC_WAVE_TERM_CYL) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CYL_EQ THEN EXISTS_TAC `ns_angle z` THEN
  REWRITE_TAC[DOT_LMUL; VECTOR_MUL_COMPONENT] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o
    check (fun th -> can (find_term ((=) `ns_pf_wc_lp`)) (concl th) && is_forall (concl th))) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  REWRITE_TAC[ARITH; ns_pfpol_cyl; VECTOR_3; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[NS_PF_SB_KMPHASE_SPLIT; RE_MUL_CX; GSYM COMPLEX_MUL_ASSOC]);;

print_string "NS_PF_WC_G12B_LOADED\n";;

(* ========================================================================= *)
(* Fragment g13: the first-order part of the linearized residual of a wave  *)
(* field.  The operator lopu(u) = d_t u + (u_B . grad) u + (u . grad) u_B   *)
(* is local and linear; the gradient likewise; the velocity and pressure    *)
(* wave fields are locally finite label sums; hence lopu(w) + grad pi is    *)
(* the wave field of lu + lp at exponent 2A + 1/2 (NS_PF_WC_LOPU_WAVE and    *)
(* NS_PF_WC_GRAD_WAVE_PR).                                                   *)
(* ========================================================================= *)

let ns_pf_wc_lopu = new_definition
 `ns_pf_wc_lopu (c:ns69ctx) (u:real^(3,1)finite_sum->real^3) z =
    partial_derivative 4 u z +
    vsum(1..3) (\j. ns69_uB c z$j % partial_derivative j u z) +
    vsum(1..3) (\j. u z$j % partial_derivative j (ns69_uB c) z)`;;

let NS_PF_WC_LOPU_LOCAL = prove
 (`!(c:ns69ctx) U (u:real^(3,1)finite_sum->real^3) v z.
     open U /\ z IN U /\ (!x. x IN U ==> u x = v x)
     ==> ns_pf_wc_lopu c u z = ns_pf_wc_lopu c v z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_wc_lopu] THEN
  SUBGOAL_THEN `!j. partial_derivative j (u:real^(3,1)finite_sum->real^3) z = partial_derivative j v z`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `U:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

let NS_PF_WC_GRAD_LOCAL = prove
 (`!U (p:real^(3,1)finite_sum->real^1) q z.
     open U /\ z IN U /\ (!x. x IN U ==> p x = q x) ==> ns_grad p z = ns_grad q z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_grad] THEN
  SUBGOAL_THEN `!j. partial_derivative j (p:real^(3,1)finite_sum->real^1) z = partial_derivative j q z`
  (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
  EXISTS_TAC `U:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[]);;

let NS_PF_WC_PD_VSUM_CMUL = prove
 (`!U (s:A->bool) (r:A->real) (u:A->real^(3,1)finite_sum->real^N) j z.
     open U /\ z IN U /\ FINITE s /\ (!k. k IN s ==> smooth_map_on U (u k))
     ==> partial_derivative j (\x. vsum s (\k. r k % u k x)) z =
         vsum s (\k. r k % partial_derivative j (u k) z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`[j:num]`; `U:real^(3,1)finite_sum->bool`;
                 `\k:A. \x:real^(3,1)finite_sum. (r:A->real) k % (u:A->real^(3,1)finite_sum->real^N) k x`;
                 `s:A->bool`] NS_PF_CLASSES_ITERATED_PARTIAL_VSUM) THEN
  REWRITE_TAC[iterated_partial] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`[j:num]`; `U:real^(3,1)finite_sum->bool`; `(r:A->real) k`;
                 `(u:A->real^(3,1)finite_sum->real^N) k`] NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ASM_SIMP_TAC[iterated_partial; ETA_AX]);;

let NS_PF_WC_LOPU_VSUM = prove
 (`!(c:ns69ctx) U (s:A->bool) (r:A->real) (u:A->real^(3,1)finite_sum->real^3) z.
     ns69_fixed c /\ open U /\ z IN U /\ FINITE s /\ (!k. k IN s ==> smooth_map_on U (u k))
     ==> ns_pf_wc_lopu c (\x. vsum s (\k. r k % u k x)) z = vsum s (\k. r k % ns_pf_wc_lopu c (u k) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_wc_lopu] THEN
  SUBGOAL_THEN `!j. partial_derivative j (\x. vsum s (\k. (r:A->real) k % (u:A->real^(3,1)finite_sum->real^3) k x)) z =
                    vsum s (\k. r k % partial_derivative j (u k) z)` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC(ISPECL [`U:real^(3,1)finite_sum->bool`; `s:A->bool`; `r:A->real`;
                       `u:A->real^(3,1)finite_sum->real^3`] NS_PF_WC_PD_VSUM_CMUL) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_3] THEN
  ASM_SIMP_TAC[VSUM_COMPONENT; DIMINDEX_3; ARITH; VECTOR_MUL_COMPONENT] THEN
  ASM_SIMP_TAC[GSYM VSUM_LMUL; GSYM VSUM_RMUL] THEN
  ASM_SIMP_TAC[GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[VECTOR_ADD_LDISTRIB; VECTOR_MUL_ASSOC] THEN
  REWRITE_TAC[REAL_MUL_SYM] THEN VECTOR_ARITH_TAC);;

let NS_PF_WC_GRAD_VSUM = prove
 (`!U (s:A->bool) (r:A->real) (p:A->real^(3,1)finite_sum->real^1) z.
     open U /\ z IN U /\ FINITE s /\ (!k. k IN s ==> smooth_map_on U (p k))
     ==> ns_grad (\x. vsum s (\k. r k % p k x)) z = vsum s (\k. r k % ns_grad (p k) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_grad] THEN
  SUBGOAL_THEN `!j. partial_derivative j (\x. vsum s (\k. (r:A->real) k % (p:A->real^(3,1)finite_sum->real^1) k x)) z =
                    vsum s (\k. r k % partial_derivative j (p k) z)` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC(ISPECL [`U:real^(3,1)finite_sum->bool`; `s:A->bool`; `r:A->real`;
                       `p:A->real^(3,1)finite_sum->real^1`] NS_PF_WC_PD_VSUM_CMUL) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT] THEN
  ASM_SIMP_TAC[VSUM_COMPONENT; LAMBDA_BETA; VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DROP_VSUM; DROP_CMUL; o_DEF] THEN
  MATCH_MP_TAC SUM_EQ THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA; VECTOR_MUL_COMPONENT]);;

let NS_PF_WC_LOPU_ZERO = prove
 (`!(c:ns69ctx) z. ns_pf_wc_lopu c (\x:real^(3,1)finite_sum. vec 0:real^3) z = vec 0`,
  REWRITE_TAC[ns_pf_wc_lopu; PARTIAL_DERIVATIVE_CONST; VECTOR_MUL_RZERO; VEC_COMPONENT;
              VECTOR_MUL_LZERO; VSUM_0; VECTOR_ADD_LID]);;

let NS_PF_WC_GRAD_ZERO = prove
 (`!z. ns_grad (\x:real^(3,1)finite_sum. vec 0:real^1) z = vec 0`,
  SIMP_TAC[ns_grad; PARTIAL_DERIVATIVE_CONST; CART_EQ; LAMBDA_BETA; DROP_VEC; VEC_COMPONENT]);;

let NS_PF_WC_OPEN_U0 = prove
 (`!h qb. &0 < h /\ h < &1 / &2
          ==> open {x:real^(3,1)finite_sum | &0 < ns_rr2 x /\
                      pastecart x (ns_yph h (ns_mer x)) IN
                      {w:real^((3,1)finite_sum,2)finite_sum |
                         &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain h qb}}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_GRAPH_OPEN_GRAPH_PRE THEN
  MATCH_MP_TAC NS_PF_SB_OPEN_LIFT THEN ASM_REWRITE_TAC[]);;

(* The first-order residual of one physical wave term: the wave term of lu  *)
(* where the label's E+ contains the lifted point, zero otherwise.          *)
let NS_PF_WC_LOPU_TERM = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (C:num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     (!i. 1 <= i /\ i <= 3
          ==> smooth_map_on (ns_ldom (ns69_h c)) (C i) /\
              (!p. ~(C i p = vec 0)
                   ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                       fstcart p IN ns_Kstar c g lab)) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) qb
     ==> smooth_map_on {x | &0 < ns_rr2 x /\
                            pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN
                            {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}}
                       (ns_pf_wc_pterm c g us lab m C (vec 0)) /\
         ns_pf_wc_lopu c (ns_pf_wc_pterm c g us lab m C (vec 0)) z =
         if ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_Edom c g lab
         then (ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) * inv(sqrt(ns_bQ (ns_lband lab)))) %
              ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                (\i. ns_pf_wc_lu c g us lab m C i (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                (fstcart z)
         else vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
  ABBREV_TAC `U0 = {x:real^(3,1)finite_sum | &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN S}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT]; ALL_TAC] THEN
  SUBGOAL_THEN `open (U0:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN MATCH_MP_TAC NS_PF_GRAPH_OPEN_GRAPH_PRE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN U0` ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (U0:real^(3,1)finite_sum->bool) (ns_pf_wc_pterm c g us lab m C (vec 0))`
  ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN REWRITE_TAC[ns_pf_wc_pterm; VECTOR_ADD_RID] THEN
    MATCH_MP_TAC NS_PF_GRAPH_PHYS_SMOOTH_ON THEN
    EXPAND_TAC "S" THEN BETA_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT];
      MATCH_MP_TAC NS_PF_SB_WAVE_VEC_SMOOTH THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[ns_pf_wc_lopu] THEN MATCH_MP_TAC NS_PF_WC_LTU_PHYS THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(z:real^(3,1)finite_sum) IN ns_local_domain (ns69_h c) qb` THEN
      SIMP_TAC[ns_local_domain; IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
      ASM SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `U0:real^(3,1)finite_sum->bool` THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `C:num->real^(3,2)finite_sum->complex`;
                   `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`; `qb:real`] NS_PF_WC_TERM_VANISH) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `O:real^((3,1)finite_sum,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS `ns_pf_wc_lopu c (\x:real^(3,1)finite_sum. vec 0:real^3) z` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[NS_PF_WC_LOPU_ZERO]] THEN
    MATCH_MP_TAC NS_PF_WC_LOPU_LOCAL THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN O}` THEN
    ASM_SIMP_TAC[NS_PF_GRAPH_OPEN_GRAPH_PRE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    REWRITE_TAC[ns_pf_wc_pterm; ns_phys; VECTOR_ADD_RID] THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_TERM_ZERO THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart x (ns_yph (ns69_h c) (ns_mer x)):real^((3,1)finite_sum,2)finite_sum`;
                                   `i:num`] o check (fun th -> is_forall(concl th) &&
                                     can (find_term ((=) `ns_lpt2`)) (concl th))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART]]);;

let NS_PF_WC_GRAD_PRTERM = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (Pi:real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     smooth_map_on (ns_ldom (ns69_h c)) Pi /\
     (!p. ~(Pi p = vec 0)
          ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
              fstcart p IN ns_Kstar c g lab) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) qb
     ==> smooth_map_on {x | &0 < ns_rr2 x /\
                            pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN
                            {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}}
                       (ns_pf_wc_prterm c g us lab m Pi (vec 0)) /\
         ns_grad (ns_pf_wc_prterm c g us lab m Pi (vec 0)) z =
         if ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_Edom c g lab
         then inv(sqrt(ns_bQ (ns_lband lab))) %
              ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                (\i. ns_pf_wc_lp c g us lab m Pi i (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                (fstcart z)
         else vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
  ABBREV_TAC `U0 = {x:real^(3,1)finite_sum | &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN S}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT]; ALL_TAC] THEN
  SUBGOAL_THEN `open (U0:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN MATCH_MP_TAC NS_PF_GRAPH_OPEN_GRAPH_PRE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN U0` ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (U0:real^(3,1)finite_sum->bool) (ns_pf_wc_prterm c g us lab m Pi (vec 0))`
  ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN REWRITE_TAC[ns_pf_wc_prterm; VECTOR_ADD_RID] THEN
    MATCH_MP_TAC NS_PF_GRAPH_PHYS_SMOOTH_ON THEN
    EXPAND_TAC "S" THEN BETA_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT];
      MATCH_MP_TAC NS_PF_SB_WTERM_SMOOTH THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_LTP_PHYS THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
      ASM SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `U0:real^(3,1)finite_sum->bool` THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `\i:num. (Pi:real^(3,2)finite_sum->complex)`;
                   `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`; `qb:real`] NS_PF_WC_TERM_VANISH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `O:real^((3,1)finite_sum,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS `ns_grad (\x:real^(3,1)finite_sum. vec 0:real^1) z` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[NS_PF_WC_GRAD_ZERO]] THEN
    MATCH_MP_TAC NS_PF_WC_GRAD_LOCAL THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN O}` THEN
    ASM_SIMP_TAC[NS_PF_GRAPH_OPEN_GRAPH_PRE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    REWRITE_TAC[ns_pf_wc_prterm; ns_phys; VECTOR_ADD_RID] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart x (ns_yph (ns69_h c) (ns_mer x)):real^((3,1)finite_sum,2)finite_sum`;
                                   `1`] o check (fun th -> is_forall(concl th) &&
                                     can (find_term ((=) `ns_lpt2`)) (concl th))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; ARITH] THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; RE_CX; LIFT_NUM]]);;

let NS_PF_WC_QS_2A = prove
 (`!n a. ns_bQ n rpow (--a) * (ns_bQ n rpow (--a) * inv(sqrt(ns_bQ n))) =
         ns_bQ n rpow (--(&2 * a + &1 / &2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_WC_BQ_RPOW_HALF2; REAL_MUL_ASSOC] THEN
  MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD; GSYM NS_PF_WC_BQ_RPOW_HALF2] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* The first-order velocity residual of a wave field at a physical point.  *)
let NS_PF_WC_LOPU_WAVE = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE Hs /\
     (!lab m i. lab IN ns_labels c g /\ m IN Hs /\ 1 <= i /\ i <= 3
                ==> smooth_map_on (ns_ldom (ns69_h c)) (a lab m i) /\
                    (!p. ~(a lab m i p = vec 0)
                         ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                             fstcart p IN ns_Kstar c g lab)) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) qb
     ==> ns_pf_wc_lopu c (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) a)) z =
         vsum (ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)))
           (\lab. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2)) %
                  vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                                 (\i. ns_pf_wc_lu c g us lab m (a lab m) i
                                        (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                                 (fstcart z)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `ns_aexp (ns69_h c)`;
                 `a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`; `qb:real`] NS_PF_WC_WAVE_LOCAL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `O:real^((3,1)finite_sum,2)finite_sum->bool`
    (X_CHOOSE_THEN `L:(num#(int#int#int)#bool)->bool` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `U = {x:real^(3,1)finite_sum | &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN O}` THEN
  SUBGOAL_THEN `open (U:real^(3,1)finite_sum->bool) /\ (z:real^(3,1)finite_sum) IN U` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN ASM_SIMP_TAC[NS_PF_GRAPH_OPEN_GRAPH_PRE; IN_ELIM_THM]; ALL_TAC] THEN
  (* the per-term facts *)
  SUBGOAL_THEN
   `!lab m. lab IN L /\ m IN Hs
            ==> smooth_map_on U (ns_pf_wc_pterm c g us lab m
                   ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m) (vec 0)) /\
                ns_pf_wc_lopu c (ns_pf_wc_pterm c g us lab m (a lab m) (vec 0)) z =
                if ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_Edom c g lab
                then (ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) * inv(sqrt(ns_bQ (ns_lband lab)))) %
                     ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                       (\i. ns_pf_wc_lu c g us lab m (a lab m) i
                              (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                       (fstcart z)
                else vec 0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                   `(a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m`;
                   `z:real^(3,1)finite_sum`; `qb:real`] NS_PF_WC_LOPU_TERM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `lab IN ns_labels c g` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x /\
                  pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN
                  {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}}` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "U" THEN
    UNDISCH_TAC `(O:real^((3,1)finite_sum,2)finite_sum->bool) SUBSET
                 {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
    SET_TAC[];
    ALL_TAC] THEN
  (* the physical field near z as a label sum *)
  SUBGOAL_THEN
   `ns_pf_wc_lopu c (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) a)) z =
    ns_pf_wc_lopu c (\x. vsum L (\lab. ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) %
                                       vsum Hs (\m. &1 % ns_pf_wc_pterm c g us lab m
                                          ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m)
                                          (vec 0) x))) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_LOPU_LOCAL THEN EXISTS_TAC `U:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_phys; VECTOR_MUL_LID; ns_pf_wc_pterm; VECTOR_ADD_RID] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart x (ns_yph (ns69_h c) (ns_mer x)):real^((3,1)finite_sum,2)finite_sum` o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_wave_field`)) (concl th))) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN ANTS_TAC THENL
     [UNDISCH_TAC `(x:real^(3,1)finite_sum) IN U` THEN EXPAND_TAC "U" THEN SIMP_TAC[IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `U:real^(3,1)finite_sum->bool`; `L:(num#(int#int#int)#bool)->bool`;
                 `\lab:num#(int#int#int)#bool. ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c))`;
                 `\(lab:num#(int#int#int)#bool) (x:real^(3,1)finite_sum).
                    vsum Hs (\m. &1 % ns_pf_wc_pterm c g us lab m
                      ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m) (vec 0) x)`;
                 `z:real^(3,1)finite_sum`] NS_PF_WC_LOPU_VSUM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    REWRITE_TAC[VECTOR_MUL_LID] THEN MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_SIMP_TAC[ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN L
          ==> ns_pf_wc_lopu c (\x. vsum Hs (\m. &1 % ns_pf_wc_pterm c g us lab m
                 ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m) (vec 0) x)) z =
              vsum Hs (\m. &1 % ns_pf_wc_lopu c (ns_pf_wc_pterm c g us lab m (a lab m) (vec 0)) z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `U:real^(3,1)finite_sum->bool`; `Hs:int->bool`; `\m:int. &1`;
                   `\(m:int) (x:real^(3,1)finite_sum). ns_pf_wc_pterm c g us lab m
                      ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m) (vec 0) x`;
                   `z:real^(3,1)finite_sum`] NS_PF_WC_LOPU_VSUM)) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VECTOR_MUL_LID] THEN
  SUBGOAL_THEN `ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)) SUBSET L` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart z (ns_yph (ns69_h c) (ns_mer z)):real^((3,1)finite_sum,2)finite_sum` o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_labs_at`)) (concl th))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `vsum L (\lab. if lab IN ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z))
                            then ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2)) %
                                 vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                                   (\i. ns_pf_wc_lu c g us lab m
                                          ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m) i
                                          (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                                   (fstcart z))
                            else vec 0)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_RESTRICT_SET] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[];
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `lab IN ns_labels c g` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_labs_at; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `!m. m IN Hs ==> ns_pf_wc_lopu c (ns_pf_wc_pterm c g us lab m
                      ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m) (vec 0)) z =
                      (ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) * inv(sqrt(ns_bQ (ns_lband lab)))) %
                      ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                        (\i. ns_pf_wc_lu c g us lab m (a lab m) i
                               (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                        (fstcart z)` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[VSUM_LMUL; VECTOR_MUL_ASSOC; NS_PF_WC_QS_2A];
      SUBGOAL_THEN `!m. m IN Hs ==> ns_pf_wc_lopu c (ns_pf_wc_pterm c g us lab m
                      ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m) (vec 0)) z = vec 0`
      ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[VSUM_0; VECTOR_MUL_RZERO] THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[VECTOR_MUL_EQ_0] THEN DISJ2_TAC THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN ASM_SIMP_TAC[]]]);;

(* The gradient of a pressure wave field at a physical point.               *)
let NS_PF_WC_GRAD_WAVE_PR = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE Hs /\
     (!lab m. lab IN ns_labels c g /\ m IN Hs
              ==> smooth_map_on (ns_ldom (ns69_h c)) (Pi lab m) /\
                  (!p. ~(Pi lab m p = vec 0)
                       ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                           fstcart p IN ns_Kstar c g lab)) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) qb
     ==> ns_grad (ns_phys (ns69_h c) (ns_wave_pr c g us Hs Pi)) z =
         vsum (ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)))
           (\lab. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2)) %
                  vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                                 (\i. ns_pf_wc_lp c g us lab m (Pi lab m) i
                                        (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                                 (fstcart z)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`; `qb:real`] NS_PF_WC_WAVE_PR_LOCAL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `O:real^((3,1)finite_sum,2)finite_sum->bool`
    (X_CHOOSE_THEN `L:(num#(int#int#int)#bool)->bool` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `U = {x:real^(3,1)finite_sum | &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN O}` THEN
  SUBGOAL_THEN `open (U:real^(3,1)finite_sum->bool) /\ (z:real^(3,1)finite_sum) IN U` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN ASM_SIMP_TAC[NS_PF_GRAPH_OPEN_GRAPH_PRE; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab m. lab IN L /\ m IN Hs
            ==> smooth_map_on U (ns_pf_wc_prterm c g us lab m
                   ((Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m) (vec 0)) /\
                ns_grad (ns_pf_wc_prterm c g us lab m (Pi lab m) (vec 0)) z =
                if ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_Edom c g lab
                then inv(sqrt(ns_bQ (ns_lband lab))) %
                     ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                       (\i. ns_pf_wc_lp c g us lab m (Pi lab m) i
                              (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                       (fstcart z)
                else vec 0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                   `(Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                   `z:real^(3,1)finite_sum`; `qb:real`] NS_PF_WC_GRAD_PRTERM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `lab IN ns_labels c g` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x /\
                  pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN
                  {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}}` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "U" THEN
    UNDISCH_TAC `(O:real^((3,1)finite_sum,2)finite_sum->bool) SUBSET
                 {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_grad (ns_phys (ns69_h c) (ns_wave_pr c g us Hs Pi)) z =
    ns_grad (\x. vsum L (\lab. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c))) %
                               vsum Hs (\m. &1 % ns_pf_wc_prterm c g us lab m
                                  ((Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m)
                                  (vec 0) x))) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_GRAD_LOCAL THEN EXISTS_TAC `U:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_phys; VECTOR_MUL_LID; ns_pf_wc_prterm; VECTOR_ADD_RID] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart x (ns_yph (ns69_h c) (ns_mer x)):real^((3,1)finite_sum,2)finite_sum` o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_wave_pr`)) (concl th))) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN ANTS_TAC THENL
     [UNDISCH_TAC `(x:real^(3,1)finite_sum) IN U` THEN EXPAND_TAC "U" THEN SIMP_TAC[IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_SUM; o_DEF; LIFT_CMUL]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`U:real^(3,1)finite_sum->bool`; `L:(num#(int#int#int)#bool)->bool`;
                 `\lab:num#(int#int#int)#bool. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c)))`;
                 `\(lab:num#(int#int#int)#bool) (x:real^(3,1)finite_sum).
                    vsum Hs (\m. &1 % ns_pf_wc_prterm c g us lab m
                      ((Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m) (vec 0) x)`;
                 `z:real^(3,1)finite_sum`] NS_PF_WC_GRAD_VSUM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    REWRITE_TAC[VECTOR_MUL_LID] THEN MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_SIMP_TAC[ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN L
          ==> ns_grad (\x. vsum Hs (\m. &1 % ns_pf_wc_prterm c g us lab m
                 ((Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m) (vec 0) x)) z =
              vsum Hs (\m. &1 % ns_grad (ns_pf_wc_prterm c g us lab m (Pi lab m) (vec 0)) z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`U:real^(3,1)finite_sum->bool`; `Hs:int->bool`; `\m:int. &1`;
                   `\(m:int) (x:real^(3,1)finite_sum). ns_pf_wc_prterm c g us lab m
                      ((Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m) (vec 0) x`;
                   `z:real^(3,1)finite_sum`] NS_PF_WC_GRAD_VSUM)) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VECTOR_MUL_LID] THEN
  SUBGOAL_THEN `ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)) SUBSET L` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart z (ns_yph (ns69_h c) (ns_mer z)):real^((3,1)finite_sum,2)finite_sum` o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_labs_at`)) (concl th))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `vsum L (\lab. if lab IN ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z))
                            then ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2)) %
                                 vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                                   (\i. ns_pf_wc_lp c g us lab m
                                          ((Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m) i
                                          (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                                   (fstcart z))
                            else vec 0)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_RESTRICT_SET] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[];
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `lab IN ns_labels c g` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_labs_at; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `!m. m IN Hs ==> ns_grad (ns_pf_wc_prterm c g us lab m
                      ((Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m) (vec 0)) z =
                      inv(sqrt(ns_bQ (ns_lband lab))) %
                      ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                        (\i. ns_pf_wc_lp c g us lab m (Pi lab m) i
                               (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                        (fstcart z)` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[VSUM_LMUL; VECTOR_MUL_ASSOC; NS_PF_WC_BQ_RPOW_HALF2];
      SUBGOAL_THEN `!m. m IN Hs ==> ns_grad (ns_pf_wc_prterm c g us lab m
                      ((Pi:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m) (vec 0)) z = vec 0`
      ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[VSUM_0; VECTOR_MUL_RZERO] THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[VECTOR_MUL_EQ_0] THEN DISJ2_TAC THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN ASM_SIMP_TAC[]]]);;

print_string "NS_PF_WC_G13A_LOADED\n";;

