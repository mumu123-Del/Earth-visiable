(* ========================================================================= *)
(* Unit ns_p55_l52: Lemma 5.2 of the paper (the inductive extension step of *)
(* Section 5, canceling the total radial residual integrals).               *)
(*                                                                           *)
(* Fragment f0: header, small helpers on real^2 points and the profile      *)
(* calculus along the X-line and the eta-line.                               *)
(* ========================================================================= *)

needs "src/ns_p55_base.ml";;
needs "src/ns_moment_matrix.ml";;
needs "src/ns_moment_form.ml";;
needs "src/ns_cutoff.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_P55L52_VEC2_ETA = prove
 (`!w:real^2. vector[w$1; w$2] = w`,
  GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

let NS_P55L52_PV_W = prove
 (`!(f:real^2->real^1) (w:real^2). ns_pv f (w$1) (w$2) = drop(f w)`,
  REWRITE_TAC[ns_pv; NS_P55L52_VEC2_ETA]);;

let NS_P55L52_PX_W = prove
 (`!(f:real^2->real^1) (w:real^2).
     ns_pX f (w$1) (w$2) = drop(partial_derivative 1 f w) /\
     ns_peta f (w$1) (w$2) = drop(partial_derivative 2 f w)`,
  REWRITE_TAC[ns_pX; ns_peta; NS_P55L52_VEC2_ETA]);;

(* L = 1 - 2 h eta^2 lies in [1 - 2h, 1] for |eta| <= 1.                     *)
let NS_P55L52_L_BOUNDS = prove
 (`!h eta. &0 < h /\ h < &1 / &2 /\ abs eta <= &1
           ==> &1 - &2 * h <= ns_Lh h eta /\ ns_Lh h eta <= &1 /\
               &0 < ns_Lh h eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_Lh] THEN
  SUBGOAL_THEN `&0 <= eta pow 2 /\ eta pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h * eta pow 2 /\ h * eta pow 2 <= h` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_P55L52_L_POS = prove
 (`!h eta. &0 < h /\ h < &1 / &2 /\ abs eta < &1 ==> &0 < ns_Lh h eta`,
  MESON_TAC[NS_P55L52_L_BOUNDS; REAL_LT_IMP_LE]);;

(* The X-partial and eta-partial as derivatives along coordinate lines,     *)
(* for maps differentiable at the point.                                     *)
let NS_P55L52_PV_HAS_DERIV_X = prove
 (`!(f:real^2->real^1) x eta.
     f differentiable (at (vector[x;eta]))
     ==> ((\t. ns_pv f t eta) has_real_derivative ns_pX f x eta) (atreal x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv; ns_pX] THEN
  MP_TAC(ISPECL [`f:real^2->real^1`; `\t:real. t`; `\t:real. (eta:real)`;
                 `&1`; `&0`; `x:real`] NS_SIM_PATH_CHAIN_2D) THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; HAS_REAL_DERIVATIVE_CONST] THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO; REAL_ADD_RID]);;

let NS_P55L52_PV_HAS_DERIV_ETA = prove
 (`!(f:real^2->real^1) x eta.
     f differentiable (at (vector[x;eta]))
     ==> ((\e. ns_pv f x e) has_real_derivative ns_peta f x eta) (atreal eta)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv; ns_peta] THEN
  MP_TAC(ISPECL [`f:real^2->real^1`; `\t:real. (x:real)`; `\t:real. t`;
                 `&0`; `&1`; `eta:real`] NS_SIM_PATH_CHAIN_2D) THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; HAS_REAL_DERIVATIVE_CONST] THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO; REAL_ADD_LID]);;

let NS_P55L52_PX_LINE = prove
 (`!(f:real^2->real^1) x eta d.
     f differentiable (at (vector[x;eta])) /\
     ((\t. ns_pv f t eta) has_real_derivative d) (atreal x)
     ==> ns_pX f x eta = d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  EXISTS_TAC `\t. ns_pv (f:real^2->real^1) t eta` THEN EXISTS_TAC `x:real` THEN
  ASM_SIMP_TAC[NS_P55L52_PV_HAS_DERIV_X]);;

let NS_P55L52_PETA_LINE = prove
 (`!(f:real^2->real^1) x eta d.
     f differentiable (at (vector[x;eta])) /\
     ((\e. ns_pv f x e) has_real_derivative d) (atreal eta)
     ==> ns_peta f x eta = d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  EXISTS_TAC `\e. ns_pv (f:real^2->real^1) x e` THEN EXISTS_TAC `eta:real` THEN
  ASM_SIMP_TAC[NS_P55L52_PV_HAS_DERIV_ETA]);;

(* Smooth maps on open sets: differentiability and continuity along lines.  *)
let NS_P55L52_SMOOTH_DIFF = prove
 (`!V (f:real^2->real^1) w.
     open V /\ smooth_map_on V f /\ w IN V ==> f differentiable (at w)`,
  MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]);;

let NS_P55L52_PV_CONT_ON = prove
 (`!V (f:real^2->real^1) eta s.
     open V /\ smooth_map_on V f /\ (!x. x IN s ==> vector[x;eta] IN V)
     ==> (\t. ns_pv f t eta) real_continuous_on s`,
  MESON_TAC[NSMF_PV_CONT]);;

(* The open strips {-d < X, |eta| < 1} and their star shape in X.           *)
let NS_P55L52_STRIP_OPEN = prove
 (`!d R. open {w:real^2 | --d < w$1 /\ w$1 < R /\ abs(w$2) < &1} /\
         open {w:real^2 | --d < w$1 /\ abs(w$2) < &1}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{w:real^2 | --d < w$1 /\ w$1 < R /\ abs(w$2) < &1} =
    {w | --d < w$1} INTER {w | w$1 < R} INTER {w | --(&1) < w$2} INTER
    {w | w$2 < &1} /\
    {w:real^2 | --d < w$1 /\ abs(w$2) < &1} =
    {w | --d < w$1} INTER {w | --(&1) < w$2} INTER {w | w$2 < &1}`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_P55L52_STAR_ARITH = prove
 (`!d R x s. &0 < d /\ &0 < R /\ --d < x /\ x < R /\ &0 <= s /\ s <= &1
             ==> --d < s * x /\ s * x < R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `&0 <= x` THENL
   [SUBGOAL_THEN `&0 <= s * x /\ &0 <= (&1 - s) * x` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `&0 <= s * --x /\ &0 <= (&1 - s) * --x` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

let NS_P55L52_STRIP_STAR = prove
 (`!d R. &0 < d /\ &0 < R
         ==> (!w s. w IN {w:real^2 | --d < w$1 /\ w$1 < R /\ abs(w$2) < &1} /\
                    s IN real_interval[&0,&1]
                    ==> vector[s * w$1; w$2]:real^2 IN
                        {w:real^2 | --d < w$1 /\ w$1 < R /\ abs(w$2) < &1}) /\
             (!w s. w IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1} /\
                    s IN real_interval[&0,&1]
                    ==> vector[s * w$1; w$2]:real^2 IN
                        {w:real^2 | --d < w$1 /\ abs(w$2) < &1})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL; VECTOR_2] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC NS_P55L52_STAR_ARITH THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`d:real`; `abs((w:real^2)$1) + &1`; `(w:real^2)$1`; `s:real`]
      NS_P55L52_STAR_ARITH) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]]);;

(* ========================================================================= *)
(* Fragment f1: weighted radial integrals of the profile operators T_b and   *)
(* Z_b of (4.2) on [0, Y] (the profile form of the conservative identities   *)
(* of Step 4), and the eta-derivative of weighted moments.                   *)
(*   int_0^Y x^k Z_b G = ((2 (b + k + 1) eta m + d m' - 2 eta Y^(k+1) G(Y)) / L *)
(*   int_0^Y x^k T_b G = ((-b - (k+1)) m + D eta m' + Y^(k+1) G(Y)) / L       *)
(* with m = int_0^Y x^k G and m' = int_0^Y x^k G_eta.                        *)
(* ========================================================================= *)

(* Continuity of the weighted line restrictions.                             *)
let NS_P55L52_LINE_CONT = prove
 (`!V (G:real^2->real^1) eta Y k.
     open V /\ smooth_map_on V G /\
     (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V)
     ==> (\x. x pow k * ns_pv G x eta) real_continuous_on real_interval[&0,Y] /\
         (\x. x pow k * ns_pX G x eta) real_continuous_on real_interval[&0,Y] /\
         (\x. x pow k * ns_peta G x eta) real_continuous_on real_interval[&0,Y]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
  SIMP_TAC[REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_ID] THENL
   [MATCH_MP_TAC NSMF_PV_CONT; MATCH_MP_TAC NSMF_PX_CONT;
    MATCH_MP_TAC NSMF_PETA_CONT] THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]);;

let NS_P55L52_LINE_INTEGRABLE = prove
 (`!V (G:real^2->real^1) eta Y k.
     open V /\ smooth_map_on V G /\
     (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V)
     ==> (\x. x pow k * ns_pv G x eta) real_integrable_on real_interval[&0,Y] /\
         (\x. x pow k * ns_pX G x eta) real_integrable_on real_interval[&0,Y] /\
         (\x. x pow k * ns_peta G x eta) real_integrable_on real_interval[&0,Y]`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_P55L52_LINE_CONT) THEN
  MESON_TAC[REAL_INTEGRABLE_CONTINUOUS]);;

(* Integration by parts of x^(k+1) G_X on [0, Y].                            *)
let NS_P55L52_XPOW_FTC = prove
 (`!V (G:real^2->real^1) eta Y k.
     open V /\ smooth_map_on V G /\ &0 <= Y /\
     (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V)
     ==> real_integral (real_interval[&0,Y]) (\x. x pow (k + 1) * ns_pX G x eta) =
         Y pow (k + 1) * ns_pv G Y eta -
         &(k + 1) * real_integral (real_interval[&0,Y]) (\x. x pow k * ns_pv G x eta)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55L52_LINE_INTEGRABLE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`V:real^2->bool`; `G:real^2->real^1`; `eta:real`; `Y:real`; `k + 1`]
    NS_P55L52_LINE_INTEGRABLE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((\x. &(k + 1) * x pow k * ns_pv (G:real^2->real^1) x eta +
          x pow (k + 1) * ns_pX G x eta) has_real_integral
     (Y pow (k + 1) * ns_pv G Y eta - &0 pow (k + 1) * ns_pv G (&0) eta))
    (real_interval[&0,Y])`
  MP_TAC THENL
   [MP_TAC(ISPECL [`\x. x pow (k + 1) * ns_pv (G:real^2->real^1) x eta`;
                   `\x. &(k + 1) * x pow k * ns_pv (G:real^2->real^1) x eta +
                        x pow (k + 1) * ns_pX G x eta`;
                   `&0`; `Y:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MP_TAC(ISPECL [`\x:real. x pow (k + 1)`; `&(k + 1) * x pow k`;
                   `\t. ns_pv (G:real^2->real^1) t eta`; `ns_pX (G:real^2->real^1) x eta`;
                   `x:real`] HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`\x:real. x`; `&1`; `x:real`; `k + 1`]
          HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
        REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; ADD_SUB; REAL_MUL_RID];
        MATCH_MP_TAC NS_P55L52_PV_HAS_DERIV_X THEN
        MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN
        EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[]];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ZERO; ADD_EQ_0; ARITH_EQ; REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,Y])
      (\x. &(k + 1) * x pow k * ns_pv (G:real^2->real^1) x eta +
           x pow (k + 1) * ns_pX G x eta) =
    &(k + 1) * real_integral (real_interval[&0,Y]) (\x. x pow k * ns_pv G x eta) +
    real_integral (real_interval[&0,Y]) (\x. x pow (k + 1) * ns_pX G x eta)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRABLE_LMUL; REAL_INTEGRAL_LMUL];
    REAL_ARITH_TAC]);;

(* Linearity of the integral for the three-term integrands below.          *)
let NS_P55L52_INT_LIN3 = prove
 (`!f g k s a b c d.
     f real_integrable_on s /\ g real_integrable_on s /\ k real_integrable_on s
     ==> real_integral s (\x. d * (a * f x + b * g x - c * k x)) =
         d * (a * real_integral s f + b * real_integral s g - c * real_integral s k) /\
         real_integral s (\x. d * (a * f x + b * g x + c * k x)) =
         d * (a * real_integral s f + b * real_integral s g + c * real_integral s k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[HAS_REAL_INTEGRAL_INTEGRAL]) THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
  REPEAT((MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB ORELSE
          MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD) THEN CONJ_TAC) THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC[]);;

(* int_0^Y x^k Z_b G. *)
let NS_P55L52_ZB_WINT = prove
 (`!h b V (G:real^2->real^1) Y eta k.
     open V /\ smooth_map_on V G /\ &0 <= Y /\
     (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V)
     ==> real_integral (real_interval[&0,Y])
           (\x. x pow k * ns_Zb h b G (vector[x;eta])) =
         (&2 * (b + &k + &1) * eta *
            real_integral (real_interval[&0,Y]) (\x. x pow k * ns_pv G x eta) +
          ns_dd eta *
            real_integral (real_interval[&0,Y]) (\x. x pow k * ns_peta G x eta) -
          &2 * eta * Y pow (k + 1) * ns_pv G Y eta) / ns_Lh h eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`V:real^2->bool`; `G:real^2->real^1`; `eta:real`; `Y:real`; `k:num`]
    NS_P55L52_XPOW_FTC) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL NS_P55L52_LINE_INTEGRABLE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`V:real^2->bool`; `G:real^2->real^1`; `eta:real`; `Y:real`; `k + 1`]
    NS_P55L52_LINE_INTEGRABLE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. x pow k * ns_Zb h b (G:real^2->real^1) (vector[x;eta])) =
    (\x. inv(ns_Lh h eta) *
         ((&2 * b * eta) * (x pow k * ns_pv G x eta) +
          ns_dd eta * (x pow k * ns_peta G x eta) -
          (&2 * eta) * (x pow (k + 1) * ns_pX G x eta)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_Zb; VECTOR_2; ns_Lh; ns_dd; ns_pv; ns_pX; ns_peta] THEN
    GEN_TAC THEN REWRITE_TAC[real_div; REAL_POW_ADD; REAL_POW_1] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\x. x pow k * ns_pv (G:real^2->real^1) x eta`;
    `\x. x pow k * ns_peta (G:real^2->real^1) x eta`;
    `\x. x pow (k + 1) * ns_pX (G:real^2->real^1) x eta`;
    `real_interval[&0,Y]`; `&2 * b * eta`; `ns_dd eta`; `&2 * eta`;
    `inv(ns_Lh h eta)`] NS_P55L52_INT_LIN3)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[real_div; GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC);;

(* int_0^Y x^k T_b G. *)
let NS_P55L52_TB_WINT = prove
 (`!h b V (G:real^2->real^1) Y eta k.
     open V /\ smooth_map_on V G /\ &0 <= Y /\
     (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V)
     ==> real_integral (real_interval[&0,Y])
           (\x. x pow k * ns_Tb h b G (vector[x;eta])) =
         ((--b - &(k + 1)) *
            real_integral (real_interval[&0,Y]) (\x. x pow k * ns_pv G x eta) +
          (&1 / &2 - h) * eta *
            real_integral (real_interval[&0,Y]) (\x. x pow k * ns_peta G x eta) +
          Y pow (k + 1) * ns_pv G Y eta) / ns_Lh h eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`V:real^2->bool`; `G:real^2->real^1`; `eta:real`; `Y:real`; `k:num`]
    NS_P55L52_XPOW_FTC) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL NS_P55L52_LINE_INTEGRABLE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`V:real^2->bool`; `G:real^2->real^1`; `eta:real`; `Y:real`; `k + 1`]
    NS_P55L52_LINE_INTEGRABLE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. x pow k * ns_Tb h b (G:real^2->real^1) (vector[x;eta])) =
    (\x. inv(ns_Lh h eta) *
         (--b * (x pow k * ns_pv G x eta) +
          ((&1 / &2 - h) * eta) * (x pow k * ns_peta G x eta) +
          &1 * (x pow (k + 1) * ns_pX G x eta)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_Tb; VECTOR_2; ns_Lh; ns_pv; ns_pX; ns_peta] THEN
    GEN_TAC THEN REWRITE_TAC[real_div; REAL_POW_ADD; REAL_POW_1] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\x. x pow k * ns_pv (G:real^2->real^1) x eta`;
    `\x. x pow k * ns_peta (G:real^2->real^1) x eta`;
    `\x. x pow (k + 1) * ns_pX (G:real^2->real^1) x eta`;
    `real_interval[&0,Y]`; `--b:real`; `(&1 / &2 - h) * eta`; `&1`;
    `inv(ns_Lh h eta)`] NS_P55L52_INT_LIN3)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[real_div; GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC);;

(* Distance along the eta-line.                                              *)
let NS_P55L52_DIST_VEC2_ETA = prove
 (`!Y e eta. dist(vector[Y;e]:real^2, vector[Y;eta]) = abs(e - eta)`,
  REWRITE_TAC[dist; vector_norm; DOT_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_ADD_LID] THEN
  REWRITE_TAC[GSYM REAL_POW_2; POW_2_SQRT_ABS]);;

(* The eta-derivative of a weighted moment int_0^Y x^k G(x, e) dx.           *)
let NS_P55L52_WMOM_DERIV = prove
 (`!V (G:real^2->real^1) k Y eta.
     open V /\ smooth_map_on V G /\
     (!w s. w IN V /\ s IN real_interval[&0,&1]
            ==> vector[s * w$1; w$2]:real^2 IN V) /\
     &0 <= Y /\ vector[Y;eta] IN V
     ==> ((\e. real_integral (real_interval[&0,Y]) (\x. x pow k * ns_pv G x e))
          has_real_derivative
          real_integral (real_interval[&0,Y]) (\x. x pow k * ns_peta G x eta))
         (atreal eta)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `A = \w:real^2. lift(real_integral (real_interval[&0,&1])
                     (\s. s pow k * ns_pv (G:real^2->real^1) (s * w$1) (w$2)))` THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `G:real^2->real^1`; `k:num`] NS_AVG_POW_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?r. &0 < r /\ !e. abs(e - eta) < r ==> vector[Y;e]:real^2 IN V`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
    DISCH_THEN(MP_TAC o SPEC `vector[Y;eta]:real^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[IN_BALL] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
    ASM_REWRITE_TAC[NS_P55L52_DIST_VEC2_ETA];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  EXISTS_TAC `\e. Y pow (k + 1) * ns_pv (A:real^2->real^1) Y e` THEN
  EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `G:real^2->real^1`; `k:num`;
                   `vector[Y;e]:real^2`] NS_AVG_POW_PRIMITIVE) THEN
    ASM_SIMP_TAC[VECTOR_2] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    EXPAND_TAC "A" THEN REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,Y]) (\x. x pow k * ns_peta (G:real^2->real^1) x eta) =
    Y pow (k + 1) * ns_peta (A:real^2->real^1) Y eta`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `partial_derivative 2 (G:real^2->real^1)`; `k:num`;
                   `vector[Y;eta]:real^2`] NS_AVG_POW_PRIMITIVE) THEN
    ASM_SIMP_TAC[VECTOR_2; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NSMF_PV_PARTIAL] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[Y;eta]:real^2`) THEN
    ASM_REWRITE_TAC[ns_peta; VECTOR_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
  MATCH_MP_TAC NS_P55L52_PV_HAS_DERIV_ETA THEN
  MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[]);;

(* A weighted moment vanishing near eta has vanishing eta-derivative.       *)
let NS_P55L52_WMOM_ETA_ZERO = prove
 (`!V (G:real^2->real^1) k Y eta r.
     open V /\ smooth_map_on V G /\
     (!w s. w IN V /\ s IN real_interval[&0,&1]
            ==> vector[s * w$1; w$2]:real^2 IN V) /\
     &0 <= Y /\ vector[Y;eta] IN V /\ &0 < r /\
     (!e. abs(e - eta) < r
          ==> real_integral (real_interval[&0,Y]) (\x. x pow k * ns_pv G x e) = &0)
     ==> real_integral (real_interval[&0,Y]) (\x. x pow k * ns_peta G x eta) = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  EXISTS_TAC `\e. real_integral (real_interval[&0,Y])
                    (\x. x pow k * ns_pv (G:real^2->real^1) x e)` THEN
  EXISTS_TAC `eta:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L52_WMOM_DERIV THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\e:real. &0` THEN EXISTS_TAC `r:real` THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* The Leibniz rule for Z_b: Z_b f . g + f . Z_c g = Z_(b+c) (f g).           *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_PROD_LIFT = prove
 (`!(f:real^2->real^1) (g:real^2->real^1).
     (\w. lift(drop(f w) * drop(g w))) = (\w. drop(f w) % g w)`,
  REWRITE_TAC[FUN_EQ_THM; LIFT_CMUL; LIFT_DROP]);;

let NS_P55L52_PD_PROD = prove
 (`!i (f:real^2->real^1) (g:real^2->real^1) w.
     f differentiable (at w) /\ g differentiable (at w)
     ==> drop(partial_derivative i (\w. lift(drop(f w) * drop(g w))) w) =
         drop(f w) * drop(partial_derivative i g w) +
         drop(partial_derivative i f w) * drop(g w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_P55L52_PROD_LIFT] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_MUL; DROP_ADD; DROP_CMUL]);;

let NS_P55L52_ZB_MUL = prove
 (`!h b c (f:real^2->real^1) (g:real^2->real^1) w.
     f differentiable (at w) /\ g differentiable (at w)
     ==> ns_Zb h b f w * drop(g w) + drop(f w) * ns_Zb h c g w =
         ns_Zb h (b + c) (\w. lift(drop(f w) * drop(g w))) w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Zb] THEN
  ASM_SIMP_TAC[NS_P55L52_PD_PROD] THEN REWRITE_TAC[LIFT_DROP; real_div] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of lifted real expressions (constants, coordinates, smooth     *)
(* maps in the assumptions, + - * / pow), and of A_X(U), V_n / X, V_n.       *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_SMOOTH_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC SMOOTH_MAP_ON_CONST;
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[];
    (ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN NO_TAC);
    MATCH_MP_TAC NS_SIM_SMOOTH_ADD THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_SUB THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_DIV THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
    REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_POW THEN ASM_REWRITE_TAC[]]);;

let NS_P55L52_STAR = new_definition
 `NS_P55L52_STAR (V:real^2->bool) <=>
    !w s. w IN V /\ s IN real_interval[&0,&1] ==> vector[s * w$1; w$2]:real^2 IN V`;;

let NS_P55L52_V0X_SMOOTH = prove
 (`!h n V (U:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V U /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1)
     ==> smooth_map_on V (ns_p55_avgm U) /\
         smooth_map_on V (ns_p55_V0Xm h n U) /\
         smooth_map_on V (ns_p55_Vm h n U)`,
  REWRITE_TAC[NS_P55L52_STAR] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`] NS_AVG_SMOOTH) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`] NS_AVG_ETA_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> ~(&1 - &2 * h * w$2 pow 2 = &0)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `(w:real^2)$2`] NS_P55L52_L_POS) THEN
    ASM_SIMP_TAC[ns_Lh] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55_avgm (U:real^2->real^1) = (\w. lift(ns_avg U (w$1) (w$2))) /\
    ns_p55_V0Xm h n U = (\w. lift(ns_p55_V0X h n U (w$1) (w$2))) /\
    ns_p55_Vm h n U = (\w. lift(w$1 * ns_p55_V0X h n U (w$1) (w$2)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55_avgm; ns_p55_V0Xm; ns_p55_Vm]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_p55_V0X; ns_Lh; ns_dd; NS_P55L52_PV_W] THEN
  CONJ_TAC THEN NS_P55L52_SMOOTH_TAC);;

(* ------------------------------------------------------------------------- *)
(* (5.2): d_X V_n = -Z_(-A + lambda_n) U_n, with V_n = X (V_n / X) built     *)
(* from the radial averages (A = 1/2 + h).                                   *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_MOM_LINE_DERIV = prove
 (`!V (g:real^2->real^1) x eta.
     open V /\ smooth_map_on V g /\ NS_P55L52_STAR V /\ vector[x;eta] IN V
     ==> ((\t. t * ns_avg g t eta) has_real_derivative ns_pv g x eta) (atreal x)`,
  REWRITE_TAC[NS_P55L52_STAR] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g:real^2->real^1`] NS_MOM_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:real^2. lift(w$1 * ns_avg (g:real^2->real^1) (w$1) (w$2))`;
                 `x:real`; `eta:real`] NS_P55L52_PV_HAS_DERIV_X) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pX (\w:real^2. lift(w$1 * ns_avg (g:real^2->real^1) (w$1) (w$2))) x eta =
    ns_pv g x eta /\
    (\t. ns_pv (\w:real^2. lift(w$1 * ns_avg (g:real^2->real^1) (w$1) (w$2))) t eta) =
    (\t. t * ns_avg g t eta)`
  (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pX] THEN
    UNDISCH_TAC
     `!w:real^2. w IN V
        ==> drop(partial_derivative 1
                  (\w. lift(w$1 * ns_avg (g:real^2->real^1) (w$1) (w$2))) w) =
            ns_pv g (w$1) (w$2) /\
            drop(partial_derivative 2
                  (\w. lift(w$1 * ns_avg g (w$1) (w$2))) w) =
            w$1 * ns_avg_eta g (w$1) (w$2)` THEN
    DISCH_THEN(MP_TAC o SPEC `vector[x;eta]:real^2`) THEN
    ASM_SIMP_TAC[VECTOR_2];
    REWRITE_TAC[FUN_EQ_THM; ns_pv; VECTOR_2; LIFT_DROP]]);;

let NS_P55L52_VM_PX = prove
 (`!h n V (U:real^2->real^1) w.
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V U /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\ w IN V
     ==> drop(partial_derivative 1 (ns_p55_Vm h n U) w) =
         --(ns_Zb h (--(&1 / &2 + h) + ns_p55_lam h n) U w)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `x = (w:real^2)$1` THEN ABBREV_TAC `eta = (w:real^2)$2` THEN
  SUBGOAL_THEN `w = vector[x;eta]:real^2` SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x"; "eta"] THEN REWRITE_TAC[NS_P55L52_VEC2_ETA];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Lh h eta` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_L_POS THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[x;eta]:real^2`) THEN
    ASM_REWRITE_TAC[VECTOR_2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `V:real^2->bool`; `U:real^2->real^1`]
    NS_P55L52_V0X_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(U:real^2->real^1) differentiable (at (vector[x;eta]))` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_P55L52_SMOOTH_DIFF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\t. t * ns_pv (U:real^2->real^1) t eta) has_real_derivative
     (ns_pv U x eta + x * ns_pX U x eta)) (atreal x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\t:real. t`; `&1`; `\t. ns_pv (U:real^2->real^1) t eta`;
                   `ns_pX (U:real^2->real^1) x eta`; `x:real`]
      HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ID; NS_P55L52_PV_HAS_DERIV_X] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\t. t * ns_avg (U:real^2->real^1) t eta) has_real_derivative ns_pv U x eta)
    (atreal x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_MOM_LINE_DERIV THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\t. t * ns_avg_eta (U:real^2->real^1) t eta) has_real_derivative
     ns_peta U x eta) (atreal x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[NS_AVG_ETA_EQ] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `partial_derivative 2 (U:real^2->real^1)`;
                   `x:real`; `eta:real`] NS_P55L52_MOM_LINE_DERIV) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NSMF_PV_PARTIAL];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(ISPECL [`ns_p55_Vm h n (U:real^2->real^1)`;
                                      `vector[x;eta]:real^2`] NS_P55L52_PX_W))] THEN
  REWRITE_TAC[VECTOR_2] THEN
  MATCH_MP_TAC NS_P55L52_PX_LINE THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. ns_pv (ns_p55_Vm h n (U:real^2->real^1)) t eta) =
    (\t. inv(ns_Lh h eta) *
         (&2 * eta * (t * ns_pv U t eta) -
          (&2 * eta * ((&1 / &2 - h) + ns_p55_lam h n)) * (t * ns_avg U t eta) -
          ns_dd eta * (t * ns_avg_eta U t eta)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pv; ns_p55_Vm; ns_p55_V0X; VECTOR_2; LIFT_DROP] THEN
    REWRITE_TAC[GSYM ns_pv] THEN GEN_TAC THEN REWRITE_TAC[real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!d'. (f has_real_derivative d') (atreal x) /\ d' = d
         ==> (f has_real_derivative d) (atreal x)`) THEN
  EXISTS_TAC
   `inv(ns_Lh h eta) *
    (&2 * eta * (ns_pv (U:real^2->real^1) x eta + x * ns_pX U x eta) -
     (&2 * eta * ((&1 / &2 - h) + ns_p55_lam h n)) * ns_pv U x eta -
     ns_dd eta * ns_peta U x eta)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    REPEAT(MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC) THEN
    REPEAT(MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_Zb; VECTOR_2; ns_pv; ns_pX; ns_peta; ns_Lh; ns_dd] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f2: the transport terms of the residuals (5.9) as an exact       *)
(* X-derivative plus a Z-term (the profile form of the conservative          *)
(* momentum flux), using (5.2) and the Leibniz rule for Z_b.                  *)
(* ========================================================================= *)

let NS_P55L52_L_NZ_ON = prove
 (`!h V. &0 < h /\ h < &1 / &2 /\ (!w:real^2. w IN V ==> abs(w$2) < &1)
         ==> !w:real^2. w IN V ==> ~(&1 - &2 * h * w$2 pow 2 = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `(w:real^2)$2`] NS_P55L52_L_POS) THEN
  ASM_SIMP_TAC[ns_Lh] THEN REAL_ARITH_TAC);;

(* Line restrictions of Z_b G and T_b G are continuous.                     *)
let NS_P55L52_ZB_LINE_CONT = prove
 (`!h b V (G:real^2->real^1) eta Y k.
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V G /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\
     (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V)
     ==> (\x. x pow k * ns_Zb h b G (vector[x;eta])) real_continuous_on
         real_interval[&0,Y] /\
         (\x. x pow k * ns_Tb h b G (vector[x;eta])) real_continuous_on
         real_interval[&0,Y]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `V:real^2->bool`] NS_P55L52_L_NZ_ON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\w:real^2. lift(ns_Zb h b (G:real^2->real^1) w)`;
                   `eta:real`; `Y:real`; `k:num`] NS_P55L52_LINE_CONT) THEN
    ASM_SIMP_TAC[NS_SIM_ZB_SMOOTH] THEN REWRITE_TAC[ns_pv; LIFT_DROP] THEN
    SIMP_TAC[];
    MP_TAC(ISPECL [`V:real^2->bool`; `\w:real^2. lift(ns_Tb h b (G:real^2->real^1) w)`;
                   `eta:real`; `Y:real`; `k:num`] NS_P55L52_LINE_CONT) THEN
    ASM_SIMP_TAC[NS_SIM_TB_SMOOTH] THEN REWRITE_TAC[ns_pv; LIFT_DROP] THEN
    SIMP_TAC[]]);;

let NS_P55L52_PROD_SMOOTH = prove
 (`!V (f:real^2->real^1) (g:real^2->real^1).
     open V /\ smooth_map_on V f /\ smooth_map_on V g
     ==> smooth_map_on V (\w. lift(drop(f w) * drop(g w)))`,
  SIMP_TAC[NS_P55L52_PROD_LIFT; SMOOTH_MAP_ON_MUL_DROP_OPEN]);;

let NS_P55L52_PV_PROD = prove
 (`!(f:real^2->real^1) (g:real^2->real^1) x eta.
     ns_pv (\w. lift(drop(f w) * drop(g w))) x eta = ns_pv f x eta * ns_pv g x eta`,
  REWRITE_TAC[ns_pv; LIFT_DROP]);;

(* The angular transport term: x (V0X_i (x F' + F) + U_i Z_b F)              *)
(*   = d/dx (x V_i F) + x Z_(b + c_i) (U_i F),  c_i = -A + lambda_i.         *)
let NS_P55L52_TRANSPORT_TH = prove
 (`!h b i V (U:real^2->real^1) (Gq:real^2->real^1) Y eta.
     &0 < h /\ h < &1 / &2 /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\
     smooth_map_on V U /\ smooth_map_on V Gq /\ &0 <= Y /\
     (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V)
     ==> real_integral (real_interval[&0,Y])
           (\x. x * (ns_p55_V0X h i U x eta * (x * ns_pX Gq x eta + ns_pv Gq x eta) +
                     ns_pv U x eta * ns_Zb h b Gq (vector[x;eta]))) =
         Y * (Y * ns_p55_V0X h i U Y eta) * ns_pv Gq Y eta +
         real_integral (real_interval[&0,Y])
           (\x. x * ns_Zb h (b + (--(&1 / &2 + h) + ns_p55_lam h i))
                         (\w. lift(drop(U w) * drop(Gq w))) (vector[x;eta]))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = --(&1 / &2 + h) + ns_p55_lam h i` THEN
  MP_TAC(SPECL [`h:real`; `i:num`; `V:real^2->bool`; `U:real^2->real^1`]
    NS_P55L52_V0X_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on V (\w. lift(drop((U:real^2->real^1) w) *
                                          drop((Gq:real^2->real^1) w)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NS_P55L52_PROD_SMOOTH]; ALL_TAC] THEN
  ABBREV_TAC
   `D = \x. ns_pv (ns_p55_Vm h i (U:real^2->real^1)) x eta * ns_pv Gq x eta +
            x * --(ns_Zb h c U (vector[x;eta])) * ns_pv (Gq:real^2->real^1) x eta +
            x * ns_pv (ns_p55_Vm h i U) x eta * ns_pX Gq x eta` THEN
  SUBGOAL_THEN
   `((D:real->real) has_real_integral
     (Y * ns_pv (ns_p55_Vm h i (U:real^2->real^1)) Y eta * ns_pv (Gq:real^2->real^1) Y eta -
      &0 * ns_pv (ns_p55_Vm h i U) (&0) eta * ns_pv Gq (&0) eta)) (real_interval[&0,Y])`
  MP_TAC THENL
   [MP_TAC(ISPECL [`\t. t * ns_pv (ns_p55_Vm h i (U:real^2->real^1)) t eta *
                        ns_pv (Gq:real^2->real^1) t eta`;
                   `D:real->real`; `&0`; `Y:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN `vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_pX (ns_p55_Vm h i (U:real^2->real^1)) x eta =
      --(ns_Zb h c U (vector[x;eta]))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ns_pX] THEN EXPAND_TAC "c" THEN
      MATCH_MP_TAC NS_P55L52_VM_PX THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "D" THEN
    MP_TAC(ISPECL [`\t:real. t`; `&1`;
                   `\t. ns_pv (ns_p55_Vm h i (U:real^2->real^1)) t eta *
                        ns_pv (Gq:real^2->real^1) t eta`;
                   `ns_pv (ns_p55_Vm h i (U:real^2->real^1)) x eta * ns_pX Gq x eta +
                    ns_pX (ns_p55_Vm h i U) x eta * ns_pv (Gq:real^2->real^1) x eta`;
                   `x:real`] HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN ANTS_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN CONJ_TAC THEN
      MATCH_MP_TAC NS_P55L52_PV_HAS_DERIV_X THEN
      MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x. x * ns_Zb h (b + c) (\w. lift(drop((U:real^2->real^1) w) *
                                         drop((Gq:real^2->real^1) w))) (vector[x;eta]))
    real_integrable_on real_interval[&0,Y]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MP_TAC(ISPECL [`h:real`; `b + c:real`; `V:real^2->bool`;
                   `\w. lift(drop((U:real^2->real^1) w) * drop((Gq:real^2->real^1) w))`;
                   `eta:real`; `Y:real`; `1`] NS_P55L52_ZB_LINE_CONT) THEN
    ASM_REWRITE_TAC[REAL_POW_1] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,Y])
      (\x. x * (ns_p55_V0X h i (U:real^2->real^1) x eta *
                (x * ns_pX (Gq:real^2->real^1) x eta + ns_pv Gq x eta) +
                ns_pv U x eta * ns_Zb h b Gq (vector[x;eta]))) =
    real_integral (real_interval[&0,Y])
      (\x. D x + x * ns_Zb h (b + c) (\w. lift(drop(U w) * drop(Gq w))) (vector[x;eta]))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN EXPAND_TAC "D" THEN
    SUBGOAL_THEN `vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `c:real`; `b:real`; `U:real^2->real^1`;
                   `Gq:real^2->real^1`; `vector[x;eta]:real^2`] NS_P55L52_ZB_MUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN
      EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `c + b = b + c:real`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ns_pv; ns_p55_Vm; VECTOR_2; LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:real->real) real_integrable_on real_interval[&0,Y]` ASSUME_TAC THENL
   [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`D:real->real`;
    `\x. x * ns_Zb h (b + c) (\w. lift(drop((U:real^2->real^1) w) *
                                         drop((Gq:real^2->real^1) w))) (vector[x;eta])`;
    `real_interval[&0,Y]`] REAL_INTEGRAL_ADD)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[ns_pv; ns_p55_Vm; VECTOR_2; LIFT_DROP] THEN REAL_ARITH_TAC);;

(* The axial transport term: V0X_i x W' + U_i Z_c' W                          *)
(*   = d/dx (V_i W) + Z_(c' + c_i) (U_i W).                                 *)
let NS_P55L52_TRANSPORT_Z = prove
 (`!h b i V (U:real^2->real^1) (W:real^2->real^1) Y eta.
     &0 < h /\ h < &1 / &2 /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\
     smooth_map_on V U /\ smooth_map_on V W /\ &0 <= Y /\
     (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V)
     ==> real_integral (real_interval[&0,Y])
           (\x. ns_p55_V0X h i U x eta * x * ns_pX W x eta +
                ns_pv U x eta * ns_Zb h b W (vector[x;eta])) =
         (Y * ns_p55_V0X h i U Y eta) * ns_pv W Y eta +
         real_integral (real_interval[&0,Y])
           (\x. ns_Zb h (b + (--(&1 / &2 + h) + ns_p55_lam h i))
                       (\w. lift(drop(U w) * drop(W w))) (vector[x;eta]))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = --(&1 / &2 + h) + ns_p55_lam h i` THEN
  MP_TAC(SPECL [`h:real`; `i:num`; `V:real^2->bool`; `U:real^2->real^1`]
    NS_P55L52_V0X_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on V (\w. lift(drop((U:real^2->real^1) w) *
                                          drop((W:real^2->real^1) w)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NS_P55L52_PROD_SMOOTH]; ALL_TAC] THEN
  ABBREV_TAC
   `D = \x. --(ns_Zb h c (U:real^2->real^1) (vector[x;eta])) *
            ns_pv (W:real^2->real^1) x eta +
            ns_pv (ns_p55_Vm h i U) x eta * ns_pX W x eta` THEN
  SUBGOAL_THEN
   `((D:real->real) has_real_integral
     (ns_pv (ns_p55_Vm h i (U:real^2->real^1)) Y eta * ns_pv (W:real^2->real^1) Y eta -
      ns_pv (ns_p55_Vm h i U) (&0) eta * ns_pv W (&0) eta)) (real_interval[&0,Y])`
  MP_TAC THENL
   [MP_TAC(ISPECL [`\t. ns_pv (ns_p55_Vm h i (U:real^2->real^1)) t eta *
                        ns_pv (W:real^2->real^1) t eta`;
                   `D:real->real`; `&0`; `Y:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN `vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_pX (ns_p55_Vm h i (U:real^2->real^1)) x eta =
      --(ns_Zb h c U (vector[x;eta]))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ns_pX] THEN EXPAND_TAC "c" THEN
      MATCH_MP_TAC NS_P55L52_VM_PX THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "D" THEN
    MP_TAC(ISPECL [`\t. ns_pv (ns_p55_Vm h i (U:real^2->real^1)) t eta`;
                   `ns_pX (ns_p55_Vm h i (U:real^2->real^1)) x eta`;
                   `\t. ns_pv (W:real^2->real^1) t eta`;
                   `ns_pX (W:real^2->real^1) x eta`;
                   `x:real`] HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_PV_HAS_DERIV_X THEN
      MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pv (ns_p55_Vm h i (U:real^2->real^1)) (&0) eta = &0` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pv; ns_p55_Vm; VECTOR_2; LIFT_DROP; REAL_MUL_LZERO]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x. ns_Zb h (b + c) (\w. lift(drop((U:real^2->real^1) w) *
                                    drop((W:real^2->real^1) w))) (vector[x;eta]))
    real_integrable_on real_interval[&0,Y]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MP_TAC(ISPECL [`h:real`; `b + c:real`; `V:real^2->bool`;
                   `\w. lift(drop((U:real^2->real^1) w) * drop((W:real^2->real^1) w))`;
                   `eta:real`; `Y:real`; `0`] NS_P55L52_ZB_LINE_CONT) THEN
    ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,Y])
      (\x. ns_p55_V0X h i (U:real^2->real^1) x eta * x * ns_pX (W:real^2->real^1) x eta +
           ns_pv U x eta * ns_Zb h b W (vector[x;eta])) =
    real_integral (real_interval[&0,Y])
      (\x. D x + ns_Zb h (b + c) (\w. lift(drop(U w) * drop(W w))) (vector[x;eta]))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN EXPAND_TAC "D" THEN
    SUBGOAL_THEN `vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `c:real`; `b:real`; `U:real^2->real^1`;
                   `W:real^2->real^1`; `vector[x;eta]:real^2`] NS_P55L52_ZB_MUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN
      EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `c + b = b + c:real`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ns_pv; ns_p55_Vm; VECTOR_2; LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:real->real) real_integrable_on real_interval[&0,Y]` ASSUME_TAC THENL
   [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`D:real->real`;
    `\x. ns_Zb h (b + c) (\w. lift(drop((U:real^2->real^1) w) *
                                    drop((W:real^2->real^1) w))) (vector[x;eta])`;
    `real_interval[&0,Y]`] REAL_INTEGRAL_ADD)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[ns_pv; ns_p55_Vm; VECTOR_2; LIFT_DROP] THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f3: the total weighted integrals of the order-n residuals        *)
(* (Step 4, (5.21) at the profile level): when the order-n boundary values   *)
(* at Y vanish and the moments int x F_n, sum int x U_i F_(n-i) (angular),   *)
(* int U_n, sum int U_i U_(n-i) - int x Pi_n' (axial) vanish together with  *)
(* their eta-derivatives, the totals reduce to the axial-viscosity term of   *)
(* order n - 1.                                                              *)
(* ========================================================================= *)

let NS_P55L52_LAM_SPLIT = prove
 (`!h n i. i <= n ==> ns_p55_lam h (n - i) + ns_p55_lam h i = ns_p55_lam h n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_lam] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_OF_NUM_SUB) THEN REAL_ARITH_TAC);;

(* One transport term with vanishing boundary products at Y.                 *)
let NS_P55L52_TRANSPORT_TH_ZERO = prove
 (`!h b i V (U:real^2->real^1) (G:real^2->real^1) Y eta.
     &0 < h /\ h < &1 / &2 /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\
     smooth_map_on V U /\ smooth_map_on V G /\ &0 <= Y /\
     (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V) /\
     ns_p55_V0X h i U Y eta * ns_pv G Y eta = &0 /\
     ns_pv U Y eta * ns_pv G Y eta = &0
     ==> real_integral (real_interval[&0,Y])
           (\x. x * (ns_p55_V0X h i U x eta * (x * ns_pX G x eta + ns_pv G x eta) +
                     ns_pv U x eta * ns_Zb h b G (vector[x;eta]))) =
         (&2 * ((b + (--(&1 / &2 + h) + ns_p55_lam h i)) + &2) * eta *
            real_integral (real_interval[&0,Y])
              (\x. x * (ns_pv U x eta * ns_pv G x eta)) +
          ns_dd eta *
            real_integral (real_interval[&0,Y])
              (\x. x * ns_peta (\w. lift(drop(U w) * drop(G w))) x eta)) /
         ns_Lh h eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `b:real`; `i:num`; `V:real^2->bool`; `U:real^2->real^1`;
                `G:real^2->real^1`; `Y:real`; `eta:real`] NS_P55L52_TRANSPORT_TH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `b + (--(&1 / &2 + h) + ns_p55_lam h i)`; `V:real^2->bool`;
                 `\w. lift(drop((U:real^2->real^1) w) * drop((G:real^2->real^1) w))`;
                 `Y:real`; `eta:real`; `1`] NS_P55L52_ZB_WINT) THEN
  ASM_SIMP_TAC[NS_P55L52_PROD_SMOOTH; REAL_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_P55L52_PV_PROD] THEN
  UNDISCH_TAC `ns_p55_V0X h i (U:real^2->real^1) Y eta * ns_pv (G:real^2->real^1) Y eta = &0` THEN
  UNDISCH_TAC `ns_pv (U:real^2->real^1) Y eta * ns_pv (G:real^2->real^1) Y eta = &0` THEN
  REWRITE_TAC[ARITH_RULE `1 + 1 = 2`; real_div] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* Continuity of line restrictions: atoms and a tactic.                      *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_ATOM_CONT = prove
 (`!V (f:real^2->real^1) eta s.
     open V /\ smooth_map_on V f /\ (!x. x IN s ==> vector[x;eta] IN V)
     ==> (\x. ns_pv f x eta) real_continuous_on s /\
         (\x. ns_pX f x eta) real_continuous_on s /\
         (\x. ns_peta f x eta) real_continuous_on s`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NSMF_PV_CONT; MATCH_MP_TAC NSMF_PX_CONT;
    MATCH_MP_TAC NSMF_PETA_CONT] THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]);;

let NS_P55L52_OP_CONT = prove
 (`!h b V (f:real^2->real^1) eta s.
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V f /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\ (!x. x IN s ==> vector[x;eta] IN V)
     ==> (\x. ns_Zb h b f (vector[x;eta])) real_continuous_on s /\
         (\x. ns_Tb h b f (vector[x;eta])) real_continuous_on s /\
         (\x. ns_p55_Z2 h b f (vector[x;eta])) real_continuous_on s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `V:real^2->bool`] NS_P55L52_L_NZ_ON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on V (\w:real^2. lift(ns_Zb h b (f:real^2->real^1) w)) /\
                smooth_map_on V (\w:real^2. lift(ns_Tb h b (f:real^2->real^1) w)) /\
                smooth_map_on V (\w:real^2. lift(ns_p55_Z2 h b (f:real^2->real^1) w))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_SIM_ZB_SMOOTH; NS_SIM_TB_SMOOTH] THEN
    REWRITE_TAC[ns_p55_Z2; ETA_AX] THEN MATCH_MP_TAC NS_SIM_ZB_SMOOTH THEN
    ASM_SIMP_TAC[NS_SIM_ZB_SMOOTH];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `\w:real^2. lift(ns_Zb h b (f:real^2->real^1) w)`;
                   `eta:real`; `s:real->bool`] NSMF_PV_CONT);
    MP_TAC(ISPECL [`V:real^2->bool`; `\w:real^2. lift(ns_Tb h b (f:real^2->real^1) w)`;
                   `eta:real`; `s:real->bool`] NSMF_PV_CONT);
    MP_TAC(ISPECL [`V:real^2->bool`; `\w:real^2. lift(ns_p55_Z2 h b (f:real^2->real^1) w)`;
                   `eta:real`; `s:real->bool`] NSMF_PV_CONT)] THEN
  ASM_REWRITE_TAC[ns_pv; LIFT_DROP] THEN SIMP_TAC[]);;

let NS_P55L52_V0X_CONT = prove
 (`!h i V (U:real^2->real^1) eta s.
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V U /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\ (!x. x IN s ==> vector[x;eta] IN V)
     ==> (\x. ns_p55_V0X h i U x eta) real_continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `i:num`; `V:real^2->bool`; `U:real^2->real^1`]
    NS_P55L52_V0X_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `ns_p55_V0Xm h i (U:real^2->real^1)`;
                 `eta:real`; `s:real->bool`] NSMF_PV_CONT) THEN
  ASM_REWRITE_TAC[ns_pv; ns_p55_V0Xm; VECTOR_2; LIFT_DROP] THEN SIMP_TAC[]);;

(* The individual atoms, split off the conjunctions.                        *)
let NS_P55L52_SPLIT3 th =
  let th' = UNDISCH(SPEC_ALL th) in
  let c1 = CONJUNCT1 th' and c2 = CONJUNCT1(CONJUNCT2 th')
  and c3 = CONJUNCT2(CONJUNCT2 th') in
  map (fun c -> GEN_ALL(DISCH_ALL c)) [c1; c2; c3];;

let NS_P55L52_CONT_PV = el 0 (NS_P55L52_SPLIT3 NS_P55L52_ATOM_CONT);;
let NS_P55L52_CONT_PX = el 1 (NS_P55L52_SPLIT3 NS_P55L52_ATOM_CONT);;
let NS_P55L52_CONT_PETA = el 2 (NS_P55L52_SPLIT3 NS_P55L52_ATOM_CONT);;
let NS_P55L52_CONT_ZB = el 0 (NS_P55L52_SPLIT3 NS_P55L52_OP_CONT);;
let NS_P55L52_CONT_TB = el 1 (NS_P55L52_SPLIT3 NS_P55L52_OP_CONT);;
let NS_P55L52_CONT_Z2 = el 2 (NS_P55L52_SPLIT3 NS_P55L52_OP_CONT);;

(* Prove continuity on s of a real expression in x built from the atoms.    *)
let NS_P55L52_CONT_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_CONST;
    MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_ID;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW;
    (MATCH_MP_TAC NS_P55L52_CONT_PV THEN
     EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[] THEN NO_TAC);
    (MATCH_MP_TAC NS_P55L52_CONT_PX THEN
     EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[] THEN NO_TAC);
    (MATCH_MP_TAC NS_P55L52_CONT_PETA THEN
     EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[] THEN NO_TAC);
    (MATCH_MP_TAC NS_P55L52_CONT_ZB THEN
     EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[] THEN NO_TAC);
    (MATCH_MP_TAC NS_P55L52_CONT_TB THEN
     EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[] THEN NO_TAC);
    (MATCH_MP_TAC NS_P55L52_CONT_Z2 THEN
     EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[] THEN NO_TAC);
    (MATCH_MP_TAC NS_P55L52_V0X_CONT THEN
     EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[] THEN NO_TAC)]);;

let NS_P55L52_TRANSPORT_Z_ZERO = prove
 (`!h b i V (U:real^2->real^1) (W:real^2->real^1) Y eta.
     &0 < h /\ h < &1 / &2 /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\
     smooth_map_on V U /\ smooth_map_on V W /\ &0 <= Y /\
     (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V) /\
     ns_p55_V0X h i U Y eta * ns_pv W Y eta = &0 /\
     ns_pv U Y eta * ns_pv W Y eta = &0
     ==> real_integral (real_interval[&0,Y])
           (\x. ns_p55_V0X h i U x eta * x * ns_pX W x eta +
                ns_pv U x eta * ns_Zb h b W (vector[x;eta])) =
         (&2 * ((b + (--(&1 / &2 + h) + ns_p55_lam h i)) + &1) * eta *
            real_integral (real_interval[&0,Y])
              (\x. ns_pv U x eta * ns_pv W x eta) +
          ns_dd eta *
            real_integral (real_interval[&0,Y])
              (\x. ns_peta (\w. lift(drop(U w) * drop(W w))) x eta)) /
         ns_Lh h eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `b:real`; `i:num`; `V:real^2->bool`; `U:real^2->real^1`;
                `W:real^2->real^1`; `Y:real`; `eta:real`] NS_P55L52_TRANSPORT_Z) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `b + (--(&1 / &2 + h) + ns_p55_lam h i)`; `V:real^2->bool`;
                 `\w. lift(drop((U:real^2->real^1) w) * drop((W:real^2->real^1) w))`;
                 `Y:real`; `eta:real`; `0`] NS_P55L52_ZB_WINT) THEN
  ASM_SIMP_TAC[NS_P55L52_PROD_SMOOTH; real_pow; REAL_MUL_LID; ADD_CLAUSES;
               REAL_POW_1; REAL_ADD_RID] THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_P55L52_PV_PROD] THEN
  UNDISCH_TAC `ns_p55_V0X h i (U:real^2->real^1) Y eta * ns_pv (W:real^2->real^1) Y eta = &0` THEN
  UNDISCH_TAC `ns_pv (U:real^2->real^1) Y eta * ns_pv (W:real^2->real^1) Y eta = &0` THEN
  REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The angular residual (5.9): pointwise split and total weighted integral.  *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_HAS_INT_OF = prove
 (`!f s y. f real_integrable_on s /\ real_integral s f = y
           ==> (f has_real_integral y) s`,
  MESON_TAC[HAS_REAL_INTEGRAL_INTEGRAL]);;

let NS_P55L52_HAS_INT_COMB4 = prove
 (`!f1 f2 f3 f4 a1 a2 a3 a4 s.
     (f1 has_real_integral a1) s /\ (f2 has_real_integral a2) s /\
     (f3 has_real_integral a3) s /\ (f4 has_real_integral a4) s
     ==> ((\x. f1 x + f2 x - f3 x - f4 x) has_real_integral (a1 + a2 - a3 - a4)) s`,
  REPEAT STRIP_TAC THEN
  REPEAT((MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB ORELSE
          MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD) THEN CONJ_TAC) THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let NS_P55L52_RTH_SPLIT = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n x eta.
     1 <= n
     ==> x * ns_p55_rth h Fs Us n x eta =
         x * ns_Tb h (--(&1 + h) + ns_p55_lam h n) (Fs n) (vector[x;eta]) +
         sum(0..n) (\i. x * (ns_p55_V0X h i (Us i) x eta *
                             (x * ns_pX (Fs (n - i)) x eta + ns_pv (Fs (n - i)) x eta) +
                             ns_pv (Us i) x eta *
                             ns_Zb h (--(&1 + h) + ns_p55_lam h (n - i)) (Fs (n - i))
                                   (vector[x;eta]))) -
         &2 * (x pow 2 * ns_pX (partial_derivative 1 (Fs n)) x eta +
               &2 * (x * ns_pX (Fs n) x eta)) -
         x * ns_p55_Z2 h (--(&1 + h) + ns_p55_lam h (n - 1)) (Fs (n - 1)) (vector[x;eta])`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ns_p55_rth; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  REWRITE_TAC[SUM_LMUL; ns_p55_pXX; ns_pX] THEN REAL_ARITH_TAC);;

let NS_P55L52_RTH_TOTAL = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n V Y eta.
     &0 < h /\ h < &1 / &2 /\ 1 <= n /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\
     (!k. k <= n ==> smooth_map_on V (Fs k) /\ smooth_map_on V (Us k)) /\
     &0 <= Y /\ (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V) /\
     ns_pv (Fs n) Y eta = &0 /\ ns_pX (Fs n) Y eta = &0 /\
     (!i. i <= n ==> ns_p55_V0X h i (Us i) Y eta * ns_pv (Fs (n - i)) Y eta = &0 /\
                     ns_pv (Us i) Y eta * ns_pv (Fs (n - i)) Y eta = &0) /\
     real_integral (real_interval[&0,Y]) (\x. x pow 1 * ns_pv (Fs n) x eta) = &0 /\
     real_integral (real_interval[&0,Y]) (\x. x pow 1 * ns_peta (Fs n) x eta) = &0 /\
     sum(0..n) (\i. real_integral (real_interval[&0,Y])
                      (\x. x * (ns_pv (Us i) x eta * ns_pv (Fs (n - i)) x eta))) = &0 /\
     sum(0..n) (\i. real_integral (real_interval[&0,Y])
                      (\x. x * ns_peta (\w. lift(drop(Us i w) * drop(Fs (n - i) w))) x eta)) =
     &0
     ==> real_integral (real_interval[&0,Y]) (\x. x * ns_p55_rth h Fs Us n x eta) =
         --(real_integral (real_interval[&0,Y])
              (\x. x * ns_p55_Z2 h (--(&1 + h) + ns_p55_lam h (n - 1)) (Fs (n - 1))
                                 (vector[x;eta])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP NS_P55L52_RTH_SPLIT th]) THEN
  SUBGOAL_THEN `smooth_map_on V ((Fs:num->real^2->real^1) n) /\
                smooth_map_on V ((Fs:num->real^2->real^1) (n - 1))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `n - 1 <= n`; LE_REFL]; ALL_TAC] THEN
  (* part 1: the time term *)
  SUBGOAL_THEN
   `((\x. x * ns_Tb h (--(&1 + h) + ns_p55_lam h n) ((Fs:num->real^2->real^1) n)
                    (vector[x;eta])) has_real_integral &0) (real_interval[&0,Y])`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `--(&1 + h) + ns_p55_lam h n`; `V:real^2->bool`;
                   `(Fs:num->real^2->real^1) n`; `Y:real`; `eta:real`; `1`]
      NS_P55L52_TB_WINT) THEN
    ASM_REWRITE_TAC[REAL_POW_1] THEN
    SUBGOAL_THEN `(Y:real) pow (1 + 1) * ns_pv ((Fs:num->real^2->real^1) n) Y eta = &0`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[REAL_MUL_RZERO]; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID; real_div; REAL_MUL_LZERO] THEN
    DISCH_TAC THEN MATCH_MP_TAC NS_P55L52_HAS_INT_OF THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC;
    ALL_TAC] THEN
  (* part 2: the transport sum *)
  SUBGOAL_THEN
   `((\x. sum(0..n) (\i. x * (ns_p55_V0X h i ((Us:num->real^2->real^1) i) x eta *
                             (x * ns_pX ((Fs:num->real^2->real^1) (n - i)) x eta +
                              ns_pv (Fs (n - i)) x eta) +
                             ns_pv (Us i) x eta *
                             ns_Zb h (--(&1 + h) + ns_p55_lam h (n - i)) (Fs (n - i))
                                   (vector[x;eta])))) has_real_integral &0)
    (real_interval[&0,Y])`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!i. i IN 0..n
          ==> ((\x. x * (ns_p55_V0X h i ((Us:num->real^2->real^1) i) x eta *
                         (x * ns_pX ((Fs:num->real^2->real^1) (n - i)) x eta +
                          ns_pv (Fs (n - i)) x eta) +
                         ns_pv (Us i) x eta *
                         ns_Zb h (--(&1 + h) + ns_p55_lam h (n - i)) (Fs (n - i))
                               (vector[x;eta]))) has_real_integral
               ((&2 * ((--(&3 / &2 + &2 * h) + ns_p55_lam h n) + &2) * eta *
                   real_integral (real_interval[&0,Y])
                     (\x. x * (ns_pv (Us i) x eta * ns_pv (Fs (n - i)) x eta)) +
                 ns_dd eta *
                   real_integral (real_interval[&0,Y])
                     (\x. x * ns_peta (\w. lift(drop(Us i w) * drop(Fs (n - i) w)))
                                      x eta)) / ns_Lh h eta))
              (real_interval[&0,Y])`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
      SUBGOAL_THEN `smooth_map_on V ((Us:num->real^2->real^1) i) /\
                    smooth_map_on V ((Fs:num->real^2->real^1) (n - i))`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[ARITH_RULE `(n:num) - i <= n`]; ALL_TAC] THEN
      MATCH_MP_TAC NS_P55L52_HAS_INT_OF THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL [`h:real`; `--(&1 + h) + ns_p55_lam h (n - i)`; `i:num`;
                    `V:real^2->bool`; `(Us:num->real^2->real^1) i`;
                    `(Fs:num->real^2->real^1) (n - i)`; `Y:real`; `eta:real`]
        NS_P55L52_TRANSPORT_TH_ZERO) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `(--(&1 + h) + ns_p55_lam h (n - i)) + (--(&1 / &2 + h) + ns_p55_lam h i) =
        --(&3 / &2 + &2 * h) + ns_p55_lam h n`
      SUBST1_TAC THENL
       [MP_TAC(SPECL [`h:real`; `n:num`; `i:num`] NS_P55L52_LAM_SPLIT) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        REFL_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_REAL_INTEGRAL_SUM o
                CONJ (SPECL [`0`; `n:num`] FINITE_NUMSEG)) THEN
    REWRITE_TAC[] THEN
    REWRITE_TAC[real_div; SUM_RMUL; SUM_ADD_NUMSEG; SUM_LMUL] THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID; REAL_MUL_LZERO];
    ALL_TAC] THEN
  (* part 3: the viscous term *)
  SUBGOAL_THEN `smooth_map_on V (partial_derivative 1 ((Fs:num->real^2->real^1) n))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. &2 * (x pow 2 * ns_pX (partial_derivative 1 ((Fs:num->real^2->real^1) n)) x eta +
                &2 * (x * ns_pX (Fs n) x eta))) has_real_integral &0)
    (real_interval[&0,Y])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_HAS_INT_OF THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `partial_derivative 1 ((Fs:num->real^2->real^1) n)`;
                   `eta:real`; `Y:real`; `1`] NS_P55L52_XPOW_FTC) THEN
    ASM_REWRITE_TAC[NSMF_PV_PARTIAL; ARITH_RULE `1 + 1 = 2`; REAL_POW_1] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(\x. x pow 2 * ns_pX (partial_derivative 1 ((Fs:num->real^2->real^1) n)) x eta)
      real_integrable_on real_interval[&0,Y] /\
      (\x. x * ns_pX ((Fs:num->real^2->real^1) n) x eta)
      real_integrable_on real_interval[&0,Y]`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INTEGRAL_LMUL; REAL_INTEGRAL_ADD; REAL_INTEGRABLE_LMUL;
                 REAL_INTEGRABLE_ADD] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* part 4 and the combination *)
  SUBGOAL_THEN
   `(\x. x * ns_p55_Z2 h (--(&1 + h) + ns_p55_lam h (n - 1)) ((Fs:num->real^2->real^1) (n - 1))
                       (vector[x;eta])) real_integrable_on real_interval[&0,Y]`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC; ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_INTEGRAL_INTEGRAL] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL
   [`\x. x * ns_Tb h (--(&1 + h) + ns_p55_lam h n) ((Fs:num->real^2->real^1) n)
                  (vector[x;eta])`;
    `\x. sum(0..n) (\i. x * (ns_p55_V0X h i ((Us:num->real^2->real^1) i) x eta *
                             (x * ns_pX ((Fs:num->real^2->real^1) (n - i)) x eta +
                              ns_pv (Fs (n - i)) x eta) +
                             ns_pv (Us i) x eta *
                             ns_Zb h (--(&1 + h) + ns_p55_lam h (n - i)) (Fs (n - i))
                                   (vector[x;eta])))`;
    `\x. &2 * (x pow 2 * ns_pX (partial_derivative 1 ((Fs:num->real^2->real^1) n)) x eta +
               &2 * (x * ns_pX (Fs n) x eta))`;
    `\x. x * ns_p55_Z2 h (--(&1 + h) + ns_p55_lam h (n - 1)) ((Fs:num->real^2->real^1) (n - 1))
                       (vector[x;eta])`;
    `&0`; `&0`; `&0`;
    `real_integral (real_interval[&0,Y])
       (\x. x * ns_p55_Z2 h (--(&1 + h) + ns_p55_lam h (n - 1))
                          ((Fs:num->real^2->real^1) (n - 1)) (vector[x;eta]))`;
    `real_interval[&0,Y]`] NS_P55L52_HAS_INT_COMB4) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `!f g a b s. f = g /\ a = b
                ==> (f has_real_integral a) s ==> (g has_real_integral b) s`) THEN
  CONJ_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The axial residual (5.9): pointwise split and total integral.             *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_HAS_INT_COMB5 = prove
 (`!f1 f2 f3 f4 f5 a1 a2 a3 a4 a5 s.
     (f1 has_real_integral a1) s /\ (f2 has_real_integral a2) s /\
     (f3 has_real_integral a3) s /\ (f4 has_real_integral a4) s /\
     (f5 has_real_integral a5) s
     ==> ((\x. f1 x + f2 x + f3 x - f4 x - f5 x) has_real_integral
          (a1 + a2 + a3 - a4 - a5)) s`,
  REPEAT STRIP_TAC THEN
  REPEAT((MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB ORELSE
          MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD) THEN CONJ_TAC) THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let NS_P55L52_RZ_SPLIT = prove
 (`!h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n x eta.
     1 <= n
     ==> ns_p55_rz h Us Ps n x eta =
         ns_Tb h (--(&1 / &2 + h) + ns_p55_lam h n) (Us n) (vector[x;eta]) +
         sum(0..n) (\i. ns_p55_V0X h i (Us i) x eta * x * ns_pX (Us (n - i)) x eta +
                        ns_pv (Us i) x eta *
                        ns_Zb h (--(&1 / &2 + h) + ns_p55_lam h (n - i)) (Us (n - i))
                              (vector[x;eta])) +
         ns_Zb h (--(&1 + &2 * h) + ns_p55_lam h n) (Ps n) (vector[x;eta]) -
         &2 * (x * ns_pX (partial_derivative 1 (Us n)) x eta + ns_pX (Us n) x eta) -
         ns_p55_Z2 h (--(&1 / &2 + h) + ns_p55_lam h (n - 1)) (Us (n - 1)) (vector[x;eta])`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ns_p55_rz; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  REWRITE_TAC[ns_p55_pXX; ns_pX] THEN REAL_ARITH_TAC);;

let NS_P55L52_TB_INT0 = prove
 (`!h b V (G:real^2->real^1) Y eta.
     open V /\ smooth_map_on V G /\ &0 <= Y /\
     (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V)
     ==> real_integral (real_interval[&0,Y]) (\x. ns_Tb h b G (vector[x;eta])) =
         ((--b - &1) * real_integral (real_interval[&0,Y]) (\x. ns_pv G x eta) +
          (&1 / &2 - h) * eta * real_integral (real_interval[&0,Y]) (\x. ns_peta G x eta) +
          Y * ns_pv G Y eta) / ns_Lh h eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `b:real`; `V:real^2->bool`; `G:real^2->real^1`; `Y:real`;
                `eta:real`; `0`] NS_P55L52_TB_WINT) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_LID; ADD_CLAUSES; REAL_POW_1; ETA_AX] THEN
  REWRITE_TAC[ARITH_RULE `SUC 0 = 1`; REAL_POW_1]);;

let NS_P55L52_ZB_INT0 = prove
 (`!h b V (G:real^2->real^1) Y eta.
     open V /\ smooth_map_on V G /\ &0 <= Y /\
     (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V)
     ==> real_integral (real_interval[&0,Y]) (\x. ns_Zb h b G (vector[x;eta])) =
         (&2 * (b + &1) * eta * real_integral (real_interval[&0,Y]) (\x. ns_pv G x eta) +
          ns_dd eta * real_integral (real_interval[&0,Y]) (\x. ns_peta G x eta) -
          &2 * eta * Y * ns_pv G Y eta) / ns_Lh h eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `b:real`; `V:real^2->bool`; `G:real^2->real^1`; `Y:real`;
                `eta:real`; `0`] NS_P55L52_ZB_WINT) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_LID; ADD_CLAUSES; REAL_POW_1; ETA_AX] THEN
  REWRITE_TAC[ARITH_RULE `SUC 0 = 1`; REAL_POW_1; REAL_ADD_RID; REAL_ADD_LID]);;

let NS_P55L52_RZ_TOTAL = prove
 (`!h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n V Y eta.
     &0 < h /\ h < &1 / &2 /\ 1 <= n /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\
     (!k. k <= n ==> smooth_map_on V (Us k)) /\ smooth_map_on V (Ps n) /\
     &0 <= Y /\ (!x. x IN real_interval[&0,Y] ==> vector[x;eta] IN V) /\
     ns_pv (Us n) Y eta = &0 /\ ns_pX (Us n) Y eta = &0 /\ ns_pv (Ps n) Y eta = &0 /\
     (!i. i <= n ==> ns_p55_V0X h i (Us i) Y eta * ns_pv (Us (n - i)) Y eta = &0 /\
                     ns_pv (Us i) Y eta * ns_pv (Us (n - i)) Y eta = &0) /\
     real_integral (real_interval[&0,Y]) (\x. ns_pv (Us n) x eta) = &0 /\
     real_integral (real_interval[&0,Y]) (\x. ns_peta (Us n) x eta) = &0 /\
     sum(0..n) (\i. real_integral (real_interval[&0,Y])
                      (\x. ns_pv (Us i) x eta * ns_pv (Us (n - i)) x eta)) =
     --(real_integral (real_interval[&0,Y]) (\x. ns_pv (Ps n) x eta)) /\
     sum(0..n) (\i. real_integral (real_interval[&0,Y])
                      (\x. ns_peta (\w. lift(drop(Us i w) * drop(Us (n - i) w))) x eta)) =
     --(real_integral (real_interval[&0,Y]) (\x. ns_peta (Ps n) x eta))
     ==> real_integral (real_interval[&0,Y]) (\x. ns_p55_rz h Us Ps n x eta) =
         --(real_integral (real_interval[&0,Y])
              (\x. ns_p55_Z2 h (--(&1 / &2 + h) + ns_p55_lam h (n - 1)) (Us (n - 1))
                             (vector[x;eta])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP NS_P55L52_RZ_SPLIT th]) THEN
  SUBGOAL_THEN `smooth_map_on V ((Us:num->real^2->real^1) n) /\
                smooth_map_on V ((Us:num->real^2->real^1) (n - 1))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `n - 1 <= n`; LE_REFL]; ALL_TAC] THEN
  (* part 1: the time term *)
  SUBGOAL_THEN
   `((\x. ns_Tb h (--(&1 / &2 + h) + ns_p55_lam h n) ((Us:num->real^2->real^1) n)
                (vector[x;eta])) has_real_integral &0) (real_interval[&0,Y])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_HAS_INT_OF THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `--(&1 / &2 + h) + ns_p55_lam h n`; `V:real^2->bool`;
                   `(Us:num->real^2->real^1) n`; `Y:real`; `eta:real`]
      NS_P55L52_TB_INT0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID; real_div; REAL_MUL_LZERO];
    ALL_TAC] THEN
  (* part 2: the transport sum *)
  ABBREV_TAC `g' = --(&1 + &2 * h) + ns_p55_lam h n` THEN
  SUBGOAL_THEN
   `((\x. sum(0..n) (\i. ns_p55_V0X h i ((Us:num->real^2->real^1) i) x eta * x *
                         ns_pX (Us (n - i)) x eta +
                         ns_pv (Us i) x eta *
                         ns_Zb h (--(&1 / &2 + h) + ns_p55_lam h (n - i)) (Us (n - i))
                               (vector[x;eta]))) has_real_integral
     ((&2 * (g' + &1) * eta *
         sum(0..n) (\i. real_integral (real_interval[&0,Y])
                          (\x. ns_pv (Us i) x eta * ns_pv (Us (n - i)) x eta)) +
       ns_dd eta *
         sum(0..n) (\i. real_integral (real_interval[&0,Y])
                          (\x. ns_peta (\w. lift(drop(Us i w) * drop(Us (n - i) w)))
                                       x eta))) / ns_Lh h eta))
    (real_interval[&0,Y])`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!i. i IN 0..n
          ==> ((\x. ns_p55_V0X h i ((Us:num->real^2->real^1) i) x eta * x *
                    ns_pX (Us (n - i)) x eta +
                    ns_pv (Us i) x eta *
                    ns_Zb h (--(&1 / &2 + h) + ns_p55_lam h (n - i)) (Us (n - i))
                          (vector[x;eta])) has_real_integral
               ((&2 * (g' + &1) * eta *
                   real_integral (real_interval[&0,Y])
                     (\x. ns_pv (Us i) x eta * ns_pv (Us (n - i)) x eta) +
                 ns_dd eta *
                   real_integral (real_interval[&0,Y])
                     (\x. ns_peta (\w. lift(drop(Us i w) * drop(Us (n - i) w)))
                                  x eta)) / ns_Lh h eta))
              (real_interval[&0,Y])`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
      SUBGOAL_THEN `smooth_map_on V ((Us:num->real^2->real^1) i) /\
                    smooth_map_on V ((Us:num->real^2->real^1) (n - i))`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[ARITH_RULE `(n:num) - i <= n`]; ALL_TAC] THEN
      MATCH_MP_TAC NS_P55L52_HAS_INT_OF THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL [`h:real`; `--(&1 / &2 + h) + ns_p55_lam h (n - i)`; `i:num`;
                    `V:real^2->bool`; `(Us:num->real^2->real^1) i`;
                    `(Us:num->real^2->real^1) (n - i)`; `Y:real`; `eta:real`]
        NS_P55L52_TRANSPORT_Z_ZERO) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `(--(&1 / &2 + h) + ns_p55_lam h (n - i)) + (--(&1 / &2 + h) + ns_p55_lam h i) =
        g'`
      SUBST1_TAC THENL
       [MP_TAC(SPECL [`h:real`; `n:num`; `i:num`] NS_P55L52_LAM_SPLIT) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        EXPAND_TAC "g'" THEN REAL_ARITH_TAC;
        REFL_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_REAL_INTEGRAL_SUM o
                CONJ (SPECL [`0`; `n:num`] FINITE_NUMSEG)) THEN
    REWRITE_TAC[] THEN
    REWRITE_TAC[real_div; SUM_RMUL; SUM_ADD_NUMSEG; SUM_LMUL];
    ALL_TAC] THEN
  (* part 3: the pressure term *)
  SUBGOAL_THEN
   `((\x. ns_Zb h g' ((Ps:num->real^2->real^1) n) (vector[x;eta])) has_real_integral
     ((&2 * (g' + &1) * eta * real_integral (real_interval[&0,Y]) (\x. ns_pv (Ps n) x eta) +
       ns_dd eta * real_integral (real_interval[&0,Y]) (\x. ns_peta (Ps n) x eta)) /
      ns_Lh h eta)) (real_interval[&0,Y])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_HAS_INT_OF THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `g':real`; `V:real^2->bool`;
                   `(Ps:num->real^2->real^1) n`; `Y:real`; `eta:real`]
      NS_P55L52_ZB_INT0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO];
    ALL_TAC] THEN
  (* part 4: the viscous term *)
  SUBGOAL_THEN `smooth_map_on V (partial_derivative 1 ((Us:num->real^2->real^1) n))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. &2 * (x * ns_pX (partial_derivative 1 ((Us:num->real^2->real^1) n)) x eta +
                ns_pX (Us n) x eta)) has_real_integral &0)
    (real_interval[&0,Y])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_HAS_INT_OF THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `partial_derivative 1 ((Us:num->real^2->real^1) n)`;
                   `eta:real`; `Y:real`; `0`] NS_P55L52_XPOW_FTC) THEN
    ASM_REWRITE_TAC[NSMF_PV_PARTIAL; ADD_CLAUSES; REAL_POW_1; real_pow; REAL_MUL_LID;
                    ETA_AX; ARITH_RULE `SUC 0 = 1`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(\x. x * ns_pX (partial_derivative 1 ((Us:num->real^2->real^1) n)) x eta)
      real_integrable_on real_interval[&0,Y] /\
      (\x. ns_pX ((Us:num->real^2->real^1) n) x eta)
      real_integrable_on real_interval[&0,Y]`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INTEGRAL_LMUL; REAL_INTEGRAL_ADD; REAL_INTEGRABLE_LMUL;
                 REAL_INTEGRABLE_ADD] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* part 5 and the combination *)
  SUBGOAL_THEN
   `(\x. ns_p55_Z2 h (--(&1 / &2 + h) + ns_p55_lam h (n - 1)) ((Us:num->real^2->real^1) (n - 1))
                   (vector[x;eta])) real_integrable_on real_interval[&0,Y]`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC; ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_INTEGRAL_INTEGRAL] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL
   [`\x. ns_Tb h (--(&1 / &2 + h) + ns_p55_lam h n) ((Us:num->real^2->real^1) n)
              (vector[x;eta])`;
    `\x. sum(0..n) (\i. ns_p55_V0X h i ((Us:num->real^2->real^1) i) x eta * x *
                        ns_pX (Us (n - i)) x eta +
                        ns_pv (Us i) x eta *
                        ns_Zb h (--(&1 / &2 + h) + ns_p55_lam h (n - i)) (Us (n - i))
                              (vector[x;eta]))`;
    `\x. ns_Zb h g' ((Ps:num->real^2->real^1) n) (vector[x;eta])`;
    `\x. &2 * (x * ns_pX (partial_derivative 1 ((Us:num->real^2->real^1) n)) x eta +
               ns_pX (Us n) x eta)`;
    `\x. ns_p55_Z2 h (--(&1 / &2 + h) + ns_p55_lam h (n - 1))
                   ((Us:num->real^2->real^1) (n - 1)) (vector[x;eta])`;
    `&0`;
    `(&2 * (g' + &1) * eta *
         sum(0..n) (\i. real_integral (real_interval[&0,Y])
                          (\x. ns_pv ((Us:num->real^2->real^1) i) x eta *
                               ns_pv (Us (n - i)) x eta)) +
       ns_dd eta *
         sum(0..n) (\i. real_integral (real_interval[&0,Y])
                          (\x. ns_peta (\w. lift(drop(Us i w) * drop(Us (n - i) w)))
                                       x eta))) / ns_Lh h eta`;
    `(&2 * (g' + &1) * eta *
        real_integral (real_interval[&0,Y]) (\x. ns_pv ((Ps:num->real^2->real^1) n) x eta) +
       ns_dd eta * real_integral (real_interval[&0,Y]) (\x. ns_peta (Ps n) x eta)) /
      ns_Lh h eta`;
    `&0`;
    `real_integral (real_interval[&0,Y])
       (\x. ns_p55_Z2 h (--(&1 / &2 + h) + ns_p55_lam h (n - 1))
                      ((Us:num->real^2->real^1) (n - 1)) (vector[x;eta]))`;
    `real_interval[&0,Y]`] NS_P55L52_HAS_INT_COMB5) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `!f g a b s. f = g /\ a = b
                ==> (f has_real_integral a) s ==> (g has_real_integral b) s`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN EXPAND_TAC "g'" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a2 + a3 = &0 ==> &0 + a2 + a3 - &0 - a5 = --a5`) THEN
  REWRITE_TAC[real_div; GSYM REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(REAL_RING `x = &0 ==> x * y = &0`) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The axial-viscosity terms: vanishing weighted integrals of Z_a G and      *)
(* Z^[2]_a G when the lower moment of G vanishes for all |eta| < 1.          *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_ZB_MOM_ZERO = prove
 (`!h a V (G:real^2->real^1) Y k eta.
     &0 < h /\ h < &1 / &2 /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\ smooth_map_on V G /\ &0 <= Y /\
     (!x e. x IN real_interval[&0,Y] /\ abs e < &1 ==> vector[x;e] IN V) /\
     (!e. abs e < &1
          ==> real_integral (real_interval[&0,Y]) (\x. x pow k * ns_pv G x e) = &0 /\
              ns_pv G Y e = &0) /\
     abs eta < &1
     ==> real_integral (real_interval[&0,Y])
           (\x. x pow k * ns_Zb h a G (vector[x;eta])) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `a:real`; `V:real^2->bool`; `G:real^2->real^1`; `Y:real`;
                `eta:real`; `k:num`] NS_P55L52_ZB_WINT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,Y]) (\x. x pow k * ns_peta (G:real^2->real^1) x eta) = &0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_P55L52_WMOM_ETA_ZERO THEN
    MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `&1 - abs eta`] THEN
    ASM_REWRITE_TAC[GSYM NS_P55L52_STAR] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL; REAL_LE_REFL];
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[REAL_MUL_RZERO; REAL_ADD_LID; REAL_SUB_REFL; real_div; REAL_MUL_LZERO;
           REAL_ADD_RID; REAL_SUB_RZERO]);;

let NS_P55L52_Z2_FROM_ZB = prove
 (`!h a V (G:real^2->real^1) Y k eta.
     &0 < h /\ h < &1 / &2 /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\ smooth_map_on V G /\ &0 <= Y /\
     (!x e. x IN real_interval[&0,Y] /\ abs e < &1 ==> vector[x;e] IN V) /\
     (!e. abs e < &1
          ==> real_integral (real_interval[&0,Y])
                (\x. x pow k * ns_Zb h a G (vector[x;e])) = &0 /\
              ns_Zb h a G (vector[Y;e]) = &0) /\
     abs eta < &1
     ==> real_integral (real_interval[&0,Y])
           (\x. x pow k * ns_p55_Z2 h a G (vector[x;eta])) = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_Z2] THEN
  MATCH_MP_TAC NS_P55L52_ZB_MOM_ZERO THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:real`; `V:real^2->bool`] NS_P55L52_L_NZ_ON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[NS_SIM_ZB_SMOOTH] THEN REWRITE_TAC[ns_pv; LIFT_DROP] THEN
  ASM_SIMP_TAC[]);;

let NS_P55L52_Z2_MOM_ZERO = prove
 (`!h a V (G:real^2->real^1) Y k eta.
     &0 < h /\ h < &1 / &2 /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\ smooth_map_on V G /\ &0 <= Y /\
     (!x e. x IN real_interval[&0,Y] /\ abs e < &1 ==> vector[x;e] IN V) /\
     (!e. abs e < &1
          ==> real_integral (real_interval[&0,Y]) (\x. x pow k * ns_pv G x e) = &0 /\
              ns_pv G Y e = &0 /\ ns_Zb h a G (vector[Y;e]) = &0) /\
     abs eta < &1
     ==> real_integral (real_interval[&0,Y])
           (\x. x pow k * ns_p55_Z2 h a G (vector[x;eta])) = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_Z2_FROM_ZB THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC NS_P55L52_ZB_MOM_ZERO THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Fragment f4: maps of real^2 with bounded jets on an open set S (all       *)
(* iterated partials bounded on S), the form in which (5.17) and (5.13) are  *)
(* stated, and their closure properties.                                      *)
(* ========================================================================= *)

let ns_p55l52_bj = new_definition
 `ns_p55l52_bj (S:real^2->bool) (f:real^2->real^1) <=>
    smooth_map_on S f /\ !m. ?A. ns_jet_bound m S f A`;;

(* Bounds list by list give bounds for all lists of length <= m.            *)
let NS_P55L52_JET_FROM_LISTS = prove
 (`!m S. !f:real^2->real^1.
     (!l. ALL (\i. 1 <= i /\ i <= 2) l ==> ?M. !w. w IN S ==> norm(iterated_partial l f w) <= M)
     ==> ?A. ns_jet_bound m S f A`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[NS_JET_BOUND_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN REWRITE_TAC[ALL; iterated_partial];
    ALL_TAC] THEN
  REWRITE_TAC[NS_JET_BOUND_SUC; DIMINDEX_2] THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 2
                    ==> ?A. ns_jet_bound m S (partial_derivative i (f:real^2->real^1)) A`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `l:num list` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `APPEND l [i:num]`) THEN
    ASM_REWRITE_TAC[ALL_APPEND; ALL; ITERATED_PARTIAL_APPEND; iterated_partial];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th)) THEN
  REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_TAC `A2:real`) THEN DISCH_THEN(X_CHOOSE_TAC `A1:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN REWRITE_TAC[ALL; iterated_partial] THEN
  DISCH_THEN(X_CHOOSE_TAC `A0:real`) THEN
  EXISTS_TAC `max A0 (max A1 A2)` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[REAL_ARITH `a <= A0 ==> a <= max A0 (max A1 A2)`];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_JET_BOUND_LE THENL
   [EXISTS_TAC `A1:real`; EXISTS_TAC `A2:real`] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_P55L52_BJ_LISTS = prove
 (`!S (f:real^2->real^1).
     ns_p55l52_bj S f <=>
     smooth_map_on S f /\
     (!l. ALL (\i. 1 <= i /\ i <= 2) l
          ==> ?M. !w. w IN S ==> norm(iterated_partial l f w) <= M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55l52_bj] THEN
  MATCH_MP_TAC(TAUT `(b <=> c) ==> (a /\ b <=> a /\ c)`) THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `A:real` (MP_TAC o REWRITE_RULE[ns_jet_bound]) o
                  SPEC `LENGTH(l:num list)`) THEN
    DISCH_TAC THEN EXISTS_TAC `A:real` THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[DIMINDEX_2; LE_REFL];
    MESON_TAC[NS_P55L52_JET_FROM_LISTS]]);;

(* Closure under sums, differences, scalar multiples and products.          *)
let NS_P55L52_BJ_ADD = prove
 (`!S (f:real^2->real^1) g.
     open S /\ ns_p55l52_bj S f /\ ns_p55l52_bj S g
     ==> ns_p55l52_bj S (\w. f w + g w)`,
  REWRITE_TAC[ns_p55l52_bj] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_ADD_OPEN]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `B:real` o SPEC `m:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `A:real` o SPEC `m:num`) THEN
  EXISTS_TAC `A + B:real` THEN MATCH_MP_TAC NS_JET_BOUND_ADD THEN
  ASM_REWRITE_TAC[]);;

let NS_P55L52_ITERATED_PARTIAL_CONST = prove
 (`!t h (c:real^N). iterated_partial (CONS h t) ((\x. c):real^M->real^N) = (\x. vec 0)`,
  LIST_INDUCT_TAC THEN ONCE_REWRITE_TAC[iterated_partial] THENL
   [REWRITE_TAC[iterated_partial; FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST];
    ASM_REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]]);;

let NS_P55L52_BJ_CONST = prove
 (`!S (c:real^1). ns_p55l52_bj S (\w:real^2. c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_P55L52_BJ_LISTS; SMOOTH_MAP_ON_CONST] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; NS_P55L52_ITERATED_PARTIAL_CONST] THENL
   [MESON_TAC[REAL_LE_REFL]; MESON_TAC[NORM_0; REAL_LE_REFL]]);;

let NS_P55L52_BJ_MUL = prove
 (`!S (f:real^2->real^1) g.
     open S /\ ns_p55l52_bj S f /\ ns_p55l52_bj S g
     ==> ns_p55l52_bj S (\w. lift(drop(f w) * drop(g w)))`,
  REWRITE_TAC[NS_P55L52_PROD_LIFT; ns_p55l52_bj] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_MUL_DROP_OPEN]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `B:real` o SPEC `m:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `A:real` o SPEC `m:num`) THEN
  EXISTS_TAC `&2 pow m * A * B` THEN MATCH_MP_TAC NS_JET_BOUND_MUL THEN
  ASM_REWRITE_TAC[]);;

let NS_P55L52_BJ_CMUL = prove
 (`!S c (f:real^2->real^1).
     open S /\ ns_p55l52_bj S f ==> ns_p55l52_bj S (\w. c % f w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^2->bool`; `(\w. lift c):real^2->real^1`; `f:real^2->real^1`]
    NS_P55L52_BJ_MUL) THEN
  ASM_REWRITE_TAC[NS_P55L52_BJ_CONST; NS_P55L52_PROD_LIFT; LIFT_DROP]);;

let NS_P55L52_BJ_SUB = prove
 (`!S (f:real^2->real^1) g.
     open S /\ ns_p55l52_bj S f /\ ns_p55l52_bj S g
     ==> ns_p55l52_bj S (\w. f w - g w)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VECTOR_ARITH `f - g:real^N = f + (-- &1) % g`] THEN
  MATCH_MP_TAC NS_P55L52_BJ_ADD THEN ASM_SIMP_TAC[NS_P55L52_BJ_CMUL] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[]);;

let NS_P55L52_BJ_PARTIAL = prove
 (`!S (f:real^2->real^1) i.
     open S /\ ns_p55l52_bj S f /\ 1 <= i /\ i <= 2
     ==> ns_p55l52_bj S (partial_derivative i f)`,
  REWRITE_TAC[NS_P55L52_BJ_LISTS] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `APPEND l [i:num]`) THEN
  ASM_REWRITE_TAC[ALL_APPEND; ALL; ITERATED_PARTIAL_APPEND; iterated_partial]);;

(* Maps smooth near the compact closure of a bounded S have bounded jets.  *)
let NS_P55L52_BJ_COMPACT = prove
 (`!S Tq (f:real^2->real^1).
     open S /\ open Tq /\ bounded S /\ closure S SUBSET Tq /\ smooth_map_on Tq f
     ==> ns_p55l52_bj S f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_P55L52_BJ_LISTS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Tq:real^2->bool` THEN
    ASM_MESON_TAC[CLOSURE_SUBSET; SUBSET_TRANS];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  SUBGOAL_THEN `compact(IMAGE (iterated_partial l (f:real^2->real^1)) (closure S))`
  MP_TAC THENL
   [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN ASM_REWRITE_TAC[COMPACT_CLOSURE] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `Tq:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN EXISTS_TAC `B:real` THEN
  ASM_MESON_TAC[CLOSURE_SUBSET; SUBSET]);;

let NS_P55L52_BJ_SUBSET = prove
 (`!S S' (f:real^2->real^1).
     ns_p55l52_bj S f /\ S' SUBSET S ==> ns_p55l52_bj S' f`,
  REWRITE_TAC[NS_P55L52_BJ_LISTS] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_SUBSET]; ASM_MESON_TAC[SUBSET]]);;

let NS_P55L52_BJ_EQ = prove
 (`!S (f:real^2->real^1) g.
     open S /\ ns_p55l52_bj S f /\ (!w. w IN S ==> f w = g w)
     ==> ns_p55l52_bj S g`,
  REWRITE_TAC[ns_p55l52_bj] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_EQ_OPEN]; ASM_MESON_TAC[NS_JET_BOUND_EQ_OPEN]]);;

let NS_P55L52_BJ_UNION = prove
 (`!S1 S2 (f:real^2->real^1).
     open S1 /\ open S2 /\ ns_p55l52_bj S1 f /\ ns_p55l52_bj S2 f
     ==> ns_p55l52_bj (S1 UNION S2) f`,
  REWRITE_TAC[NS_P55L52_BJ_LISTS] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN; OPEN_UNION] THEN
    X_GEN_TAC `w:real^2` THEN
    REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
     [EXISTS_TAC `S1:real^2->bool`; EXISTS_TAC `S2:real^2->bool`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[smooth_map_on]) THEN
    ASM_REWRITE_TAC[SUBSET_UNION];
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `M2:real`) THEN DISCH_THEN(X_CHOOSE_TAC `M1:real`) THEN
    EXISTS_TAC `max M1 M2` THEN REWRITE_TAC[IN_UNION] THEN
    ASM_MESON_TAC[REAL_ARITH `a <= M1 ==> a <= max M1 M2`;
                  REAL_ARITH `a <= M2 ==> a <= max M1 M2`]]);;

(* Bounds on {0 < X < R} extend to the axis X = 0 by continuity.             *)
let NS_P55L52_DIST_VEC2_X = prove
 (`!a b eta. dist(vector[a;eta]:real^2, vector[b;eta]) = abs(a - b)`,
  REWRITE_TAC[dist; vector_norm; DOT_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_ADD_RID] THEN
  REWRITE_TAC[GSYM REAL_POW_2; POW_2_SQRT_ABS]);;

let NS_P55L52_BOUND_AXIS = prove
 (`!V (f:real^2->real^N) M R eta.
     open V /\ f continuous_on V /\ vector[&0;eta] IN V /\ &0 < R /\ abs eta < &1 /\
     (!w:real^2. &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1 ==> norm(f w) <= M)
     ==> norm(f(vector[&0;eta])) <= M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_CBALL]) THEN
  DISCH_THEN(MP_TAC o SPEC `vector[&0;eta]:real^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_ON_CLOSURE_NORM_LE THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} INTER
              ball(vector[&0;eta],r)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `cball(vector[&0;eta]:real^2,r)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CLOSURE_MINIMAL THEN REWRITE_TAC[CLOSED_CBALL] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_BALL; IN_CBALL] THEN MESON_TAC[REAL_LT_IMP_LE];
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    REWRITE_TAC[CLOSURE_APPROACHABLE] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    EXISTS_TAC `vector[min (e / &2) (min (r / &2) (R / &2)); eta]:real^2` THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_BALL; VECTOR_2; NS_P55L52_DIST_VEC2_X] THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN REWRITE_TAC[NS_P55L52_DIST_VEC2_X] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Weighted radial averages int_0^1 s^k g(s X, eta) ds: partials and jets.  *)
(* ------------------------------------------------------------------------- *)

let ns_p55l52_avk = new_definition
 `ns_p55l52_avk k (g:real^2->real^1) (w:real^2) =
    lift(real_integral (real_interval[&0,&1]) (\s. s pow k * ns_pv g (s * w$1) (w$2)))`;;

let NS_P55L52_AVK_SMOOTH = prove
 (`!V (g:real^2->real^1) k.
     open V /\ smooth_map_on V g /\ NS_P55L52_STAR V
     ==> smooth_map_on V (ns_p55l52_avk k g) /\
         !w. w IN V
             ==> partial_derivative 1 (ns_p55l52_avk k g) w =
                 ns_p55l52_avk (k + 1) (partial_derivative 1 g) w /\
                 partial_derivative 2 (ns_p55l52_avk k g) w =
                 ns_p55l52_avk k (partial_derivative 2 g) w`,
  REWRITE_TAC[NS_P55L52_STAR] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g:real^2->real^1`; `k:num`] NS_AVG_POW_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_p55l52_avk k (g:real^2->real^1) =
                (\w. lift(real_integral (real_interval[&0,&1])
                       (\s. s pow k * ns_pv g (s * w$1) (w$2))))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55l52_avk]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM DROP_EQ] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ns_p55l52_avk; LIFT_DROP; NSMF_PV_PARTIAL]);;

let NS_P55L52_AVK_ITER = prove
 (`!V. open V /\ NS_P55L52_STAR V
       ==> !l. ALL (\i. 1 <= i /\ i <= 2) l
               ==> !k (g:real^2->real^1).
                     smooth_map_on V g
                     ==> !w. w IN V
                             ==> iterated_partial l (ns_p55l52_avk k g) w =
                                 ns_p55l52_avk (k + LENGTH(FILTER (\i. i = 1) l))
                                   (iterated_partial l g) w`,
  GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; iterated_partial; FILTER; LENGTH; ADD_CLAUSES] THEN
  DISCH_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `partial_derivative h (iterated_partial t (ns_p55l52_avk k (g:real^2->real^1))) w =
    partial_derivative h (ns_p55l52_avk (k + LENGTH(FILTER (\i. i = 1) t))
                            (iterated_partial t g)) w`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `iterated_partial t (g:real^2->real^1)`;
                 `k + LENGTH(FILTER (\i. i = 1) t)`] NS_P55L52_AVK_SMOOTH) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL] THEN
  DISCH_THEN(MP_TAC o SPEC `w:real^2` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `h = 1 \/ h = 2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;
    ASM_REWRITE_TAC[LENGTH] THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[ARITH]]);;

(* Continuity in s of s^k g(s X, eta) on [0,1].                              *)
let NS_P55L52_AVK_INTEGRAND_CONT = prove
 (`!V (g:real^2->real^1) k X eta.
     open V /\ smooth_map_on V g /\
     (!s. s IN real_interval[&0,&1] ==> vector[s * X;eta] IN V)
     ==> (\s. s pow k * ns_pv g (s * X) eta) real_continuous_on real_interval[&0,&1]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
  SIMP_TAC[REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_ID] THEN
  SUBGOAL_THEN `(\s. ns_pv (g:real^2->real^1) (s * X) eta) =
                (\t. ns_pv g t eta) o (\s. s * X)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
  SIMP_TAC[REAL_CONTINUOUS_ON_RMUL; REAL_CONTINUOUS_ON_ID] THEN
  MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]);;

let NS_P55L52_BJ_AVK = prove
 (`!V R (g:real^2->real^1) k.
     open V /\ NS_P55L52_STAR V /\ smooth_map_on V g /\ &0 < R /\
     {w:real^2 | &0 <= w$1 /\ w$1 < R /\ abs(w$2) < &1} SUBSET V /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} g
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (ns_p55l52_avk k g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `{w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} SUBSET V`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `{w:real^2 | &0 <= w$1 /\ w$1 < R /\ abs(w$2) < &1}` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[SUBSET; IN_ELIM_THM; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[NS_P55L52_BJ_LISTS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_MESON_TAC[NS_P55L52_AVK_SMOOTH];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} g` THEN
  REWRITE_TAC[NS_P55L52_BJ_LISTS] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list` o CONJUNCT2) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN EXISTS_TAC `M:real` THEN
  X_GEN_TAC `w:real^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:real^2) IN V` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPEC `V:real^2->bool` NS_P55L52_AVK_ITER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`k:num`; `g:real^2->real^1`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `w:real^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `G = iterated_partial l (g:real^2->real^1)` THEN
  ABBREV_TAC `j = k + LENGTH(FILTER (\i. i = 1) (l:num list))` THEN
  SUBGOAL_THEN `smooth_map_on V (G:real^2->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN real_interval[&0,&1]
                    ==> abs(s pow j * ns_pv (G:real^2->real^1) (s * (w:real^2)$1) ((w:real^2)$2)) <= M`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
    SUBGOAL_THEN `abs(ns_pv (G:real^2->real^1) (s * (w:real^2)$1) ((w:real^2)$2)) <= M` ASSUME_TAC THENL
     [REWRITE_TAC[ns_pv; GSYM NORM_LIFT; LIFT_DROP] THEN
      ASM_CASES_TAC `s = &0` THENL
       [ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
        MATCH_MP_TAC NS_P55L52_BOUND_AXIS THEN
        MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `R:real`] THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
        UNDISCH_TAC `{w:real^2 | &0 <= w$1 /\ w$1 < R /\ abs(w$2) < &1} SUBSET V` THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[VECTOR_2; REAL_LE_REFL];
        FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_2] THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(w:real^2)$1` THEN
          ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN SIMP_TAC[REAL_POW_LE; REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55l52_avk; NORM_LIFT] THEN
  MP_TAC(ISPECL [`\s. s pow j * ns_pv (G:real^2->real^1) (s * (w:real^2)$1) ((w:real^2)$2)`;
                 `&0`; `&1`;
                 `real_integral (real_interval[&0,&1])
                    (\s. s pow j * ns_pv (G:real^2->real^1) (s * (w:real^2)$1) ((w:real^2)$2))`;
                 `M:real`] HAS_REAL_INTEGRAL_BOUND) THEN
  REWRITE_TAC[REAL_SUB_RZERO; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[REAL_POS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(&0 pow j * ns_pv (G:real^2->real^1) (&0 * (w:real^2)$1) ((w:real^2)$2))` THEN
    REWRITE_TAC[REAL_ABS_POS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC NS_P55L52_AVK_INTEGRAND_CONT THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `NS_P55L52_STAR V` THEN REWRITE_TAC[NS_P55L52_STAR] THEN
  DISCH_THEN(MP_TAC o SPEC `w:real^2`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Slices w |-> f(Y, eta): maps of eta alone (moment data at X = Y).        *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_SLICE_SMOOTH = prove
 (`!Y. smooth_map_on (:real^2) (\w:real^2. vector[Y; w$2]:real^2)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`(:real^2)`; `\w:real^2. vector[Y; w$2]:real^2`]
    SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2] THEN
  SIMP_TAC[SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_LIFT_COORDINATE; OPEN_UNIV]);;

let NS_P55L52_SLICE_LINE = prove
 (`!Y (w:real^2) s.
     vector[Y; (w + s % basis 1)$2]:real^2 = vector[Y; w$2] /\
     vector[Y; (w + s % basis 2)$2]:real^2 = vector[Y; w$2] + s % basis 2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC);;

let NS_P55L52_SLICE_PD = prove
 (`!Y (f:real^2->real^1) (w:real^2).
     f differentiable (at (vector[Y; w$2]))
     ==> partial_derivative 1 (\w. f(vector[Y; w$2])) w = vec 0 /\
         partial_derivative 2 (\w. f(vector[Y; w$2])) w =
         partial_derivative 2 f (vector[Y; w$2])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\w:real^2. (f:real^2->real^1)(vector[Y; w$2])) differentiable (at w)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\w:real^2. (f:real^2->real^1)(vector[Y; w$2])) =
                  f o (\w:real^2. vector[Y; w$2]:real^2)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^2)` THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_P55L52_SLICE_SMOOTH];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM LIFT_NUM] THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN
    ASM_REWRITE_TAC[NS_P55L52_SLICE_LINE; HAS_REAL_DERIVATIVE_CONST];
    MP_TAC(ISPECL [`f:real^2->real^1`; `vector[Y; (w:real^2)$2]:real^2`; `basis 2:real^2`]
      NS_SIM_LINE_HAS_DERIVATIVE) THEN
    ASM_REWRITE_TAC[GSYM partial_derivative] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM LIFT_DROP] THEN
    MATCH_MP_TAC NS_SIM_PD_LINE THEN
    ASM_REWRITE_TAC[NS_P55L52_SLICE_LINE]]);;

let NS_P55L52_SLICE_ITER = prove
 (`!S Y. open S /\ (!w:real^2. w IN S ==> vector[Y; w$2]:real^2 IN S)
         ==> !l. ALL (\i. 1 <= i /\ i <= 2) l
                 ==> !f:real^2->real^1.
                       smooth_map_on S f
                       ==> !w. w IN S
                               ==> iterated_partial l (\w. f(vector[Y; w$2])) w =
                                   (if MEM 1 l then vec 0
                                    else iterated_partial l f (vector[Y; w$2]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; MEM; iterated_partial] THEN
  STRIP_TAC THEN X_GEN_TAC `f:real^2->real^1` THEN DISCH_TAC THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  ASM_CASES_TAC `MEM 1 t` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `partial_derivative h (iterated_partial t (\w:real^2. (f:real^2->real^1)(vector[Y; w$2]))) (w:real^2) =
      partial_derivative h ((\w. vec 0):real^2->real^1) w`
    SUBST1_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `S:real^2->bool` THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[PARTIAL_DERIVATIVE_CONST; COND_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative h (iterated_partial t (\w:real^2. (f:real^2->real^1)(vector[Y; w$2]))) (w:real^2) =
    partial_derivative h (\w:real^2. iterated_partial t f (vector[Y; w$2])) w`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `S:real^2->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Y:real`; `iterated_partial t (f:real^2->real^1)`; `w:real^2`]
    NS_P55L52_SLICE_PD) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `S:real^2->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
    ALL_TAC] THEN
  STRIP_TAC THEN SUBGOAL_THEN `h = 1 \/ h = 2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[ARITH]]);;

let NS_P55L52_BJ_SLICE = prove
 (`!S Y (f:real^2->real^1).
     open S /\ ns_p55l52_bj S f /\ (!w:real^2. w IN S ==> vector[Y; w$2]:real^2 IN S)
     ==> ns_p55l52_bj S (\w. f(vector[Y; w$2]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NS_P55L52_BJ_LISTS]) THEN
  REWRITE_TAC[NS_P55L52_BJ_LISTS] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\w:real^2. (f:real^2->real^1)(vector[Y; w$2])) =
                  f o (\w:real^2. vector[Y; w$2]:real^2)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `S:real^2->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
    REWRITE_TAC[SUBSET_UNIV; NS_P55L52_SLICE_SMOOTH];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN EXISTS_TAC `max M (&0)` THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`S:real^2->bool`; `Y:real`] NS_P55L52_SLICE_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `f:real^2->real^1`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:real^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[NORM_0] THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `x <= M ==> x <= max M (&0)`) THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Fragment f5: the radial cutoff kappa of Step 1 (1 on [0, Xkeep], 0 on    *)
(* [Xcut, oo)) and the bumps of (5.14), as functions of X.                  *)
(* ========================================================================= *)

let ns_p55l52_kap = new_definition
 `ns_p55l52_kap Xk Xc (X:real) = smooth_step((Xc - X) * inv(Xc - Xk))`;;

let ns_p55l52_bmp = new_definition
 `ns_p55l52_bmp lo hi (X:real) =
    smooth_bump ((hi - lo) / &4) ((hi - lo) / &2) (lift(X - (lo + hi) / &2))`;;

let NS_P55L52_KAP_1 = prove
 (`!Xk Xc X. Xk < Xc /\ X <= Xk ==> ns_p55l52_kap Xk Xc X = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l52_kap] THEN
  MATCH_MP_TAC SMOOTH_STEP_1 THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_SUB_LT] THEN ASM_REAL_ARITH_TAC);;

let NS_P55L52_KAP_0 = prove
 (`!Xk Xc X. Xk < Xc /\ Xc <= X ==> ns_p55l52_kap Xk Xc X = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l52_kap] THEN
  MATCH_MP_TAC SMOOTH_STEP_0 THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_SUB_LT] THEN ASM_REAL_ARITH_TAC);;

let NS_P55L52_KAP_BOUNDS = prove
 (`!Xk Xc X. &0 <= ns_p55l52_kap Xk Xc X /\ ns_p55l52_kap Xk Xc X <= &1`,
  REWRITE_TAC[ns_p55l52_kap; SMOOTH_STEP_BOUNDS]);;

let NS_P55L52_KAP_SMOOTH = prove
 (`!Xk Xc. smooth_map_on (:real^2) (\w:real^2. lift(ns_p55l52_kap Xk Xc (w$1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55l52_kap] THEN
  MP_TAC(ISPECL [`(:real^2)`; `\w:real^2. lift((Xc - w$1) * inv(Xc - Xk))`]
    SMOOTH_MAP_ON_SMOOTH_STEP_COMPOSE) THEN
  REWRITE_TAC[OPEN_UNIV; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `open(:real^2)` ASSUME_TAC THENL [REWRITE_TAC[OPEN_UNIV]; ALL_TAC] THEN
  NS_P55L52_SMOOTH_TAC);;

let NS_P55L52_BMP_PARAMS = prove
 (`!lo hi. lo < hi ==> &0 <= (hi - lo) / &4 /\ (hi - lo) / &4 < (hi - lo) / &2`,
  REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_P55L52_BMP_0 = prove
 (`!lo hi X. lo < hi /\ (X <= lo \/ hi <= X) ==> ns_p55l52_bmp lo hi X = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55l52_bmp] THEN
  MATCH_MP_TAC SMOOTH_BUMP_0 THEN ASM_SIMP_TAC[NS_P55L52_BMP_PARAMS; NORM_LIFT] THEN
  ASM_REAL_ARITH_TAC);;

let NS_P55L52_BMP_CENTER = prove
 (`!lo hi. lo < hi ==> ns_p55l52_bmp lo hi ((lo + hi) / &2) = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l52_bmp] THEN
  MATCH_MP_TAC SMOOTH_BUMP_1 THEN ASM_SIMP_TAC[NS_P55L52_BMP_PARAMS; NORM_LIFT] THEN
  ASM_REAL_ARITH_TAC);;

let NS_P55L52_BMP_BOUNDS = prove
 (`!lo hi X. &0 <= ns_p55l52_bmp lo hi X /\ ns_p55l52_bmp lo hi X <= &1`,
  REWRITE_TAC[ns_p55l52_bmp; SMOOTH_BUMP_BOUNDS]);;

let NS_P55L52_BMP_SMOOTH = prove
 (`!lo hi. lo < hi
           ==> smooth_map_on (:real^2) (\w:real^2. lift(ns_p55l52_bmp lo hi (w$1)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l52_bmp] THEN
  SUBGOAL_THEN
   `(\w:real^2. lift(smooth_bump ((hi - lo) / &4) ((hi - lo) / &2)
                       (lift(w$1 - (lo + hi) / &2)))) =
    (\x:real^1. lift(smooth_bump ((hi - lo) / &4) ((hi - lo) / &2) x)) o
    (\w:real^2. lift(w$1 - (lo + hi) / &2))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  ASM_SIMP_TAC[OPEN_UNIV; SUBSET_UNIV; SMOOTH_BUMP_SMOOTH; NS_P55L52_BMP_PARAMS] THEN
  SUBGOAL_THEN `open(:real^2)` ASSUME_TAC THENL [REWRITE_TAC[OPEN_UNIV]; ALL_TAC] THEN
  NS_P55L52_SMOOTH_TAC);;

(* As real functions: continuity (for the moment integrals).                 *)
let NS_P55L52_BMP_CONT = prove
 (`!lo hi s. lo < hi ==> (\x. ns_p55l52_bmp lo hi x) real_continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`lo:real`; `hi:real`] NS_P55L52_BMP_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(:real^2)`; `\w:real^2. lift(ns_p55l52_bmp lo hi (w$1))`;
                 `&0`; `s:real->bool`] NSMF_PV_CONT) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; ns_pv; LIFT_DROP; VECTOR_2] THEN
  REWRITE_TAC[ETA_AX]);;

let NS_P55L52_KAP_CONT = prove
 (`!Xk Xc s. (\x. ns_p55l52_kap Xk Xc x) real_continuous_on s`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`(:real^2)`; `\w:real^2. lift(ns_p55l52_kap Xk Xc (w$1))`;
                 `&0`; `s:real->bool`] NSMF_PV_CONT) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; ns_pv; LIFT_DROP; VECTOR_2; NS_P55L52_KAP_SMOOTH] THEN
  REWRITE_TAC[ETA_AX]);;

(* ========================================================================= *)
(* Fragment f6: tools for the five moment equations (Step 2): integrals over *)
(* the half-line of compactly supported integrands, the leading profile on  *)
(* the reserved patch [p1, p2], and the two finite linear solves (5.16)     *)
(* (Lemma A.1, NS_POWER_MOMENT_DET).                                         *)
(* ========================================================================= *)

let NS_P55L52_HALFLINE = prove
 (`!f Y. &0 <= Y /\ f real_continuous_on real_interval[&0,Y] /\
         (!x. Y <= x ==> f x = &0)
         ==> f real_integrable_on {x | &0 <= x} /\
             real_integral {x | &0 <= x} f = real_integral (real_interval[&0,Y]) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f has_real_integral real_integral (real_interval[&0,Y]) f)
                (real_interval[&0,Y])` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL; REAL_INTEGRABLE_CONTINUOUS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f has_real_integral real_integral (real_interval[&0,Y]) f) {x | &0 <= x}`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\x. if x IN real_interval[&0,Y] then f x else &0` THEN CONJ_TAC THENL
     [X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_ON_SUPERSET THEN
    EXISTS_TAC `real_interval[&0,Y]` THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `f:real->real` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MESON_TAC[REAL_INTEGRAL_UNIQUE; real_integrable_on]);;

(* The leading profile on the patch: 2 X Fp = sqrt2 c X^(-lam),             *)
(* 2 Fp = sqrt2 c X^(-1-lam), c = cpatch / (1 + eta^2).                      *)
let NS_P55L52_PATCH_FP = prove
 (`!(Fp:real^2->real^1) cpatch lam X eta.
     &0 < X /\
     ns_profE Fp X eta = cpatch * inv(&1 + eta pow 2) * X rpow (--(&1 / &2 + lam))
     ==> &2 * X * ns_pv Fp X eta =
         sqrt(&2) * (cpatch * inv(&1 + eta pow 2)) * X rpow (--lam) /\
         &2 * ns_pv Fp X eta =
         sqrt(&2) * (cpatch * inv(&1 + eta pow 2)) * X rpow (--(&1 + lam))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_profE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X rpow (&1 / &2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * X) = sqrt(&2) * X rpow (&1 / &2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_MUL; REAL_POS; REAL_LT_IMP_LE; RPOW_SQRT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2) /\ sqrt(&2) pow 2 = &2` STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_POS; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `X rpow (--(&1 / &2 + lam)) * X rpow (&1 / &2) = X rpow (--lam) /\
    X rpow (--(&1 + lam)) * X rpow (&1 / &2) = X rpow (--(&1 / &2 + lam)) /\
    X rpow (&1 / &2) * X rpow (&1 / &2) = X`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN REPEAT CONJ_TAC THEN
    TRY(AP_TERM_TAC THEN REAL_ARITH_TAC) THEN
    REWRITE_TAC[REAL_ARITH `&1 / &2 + &1 / &2 = &1`; RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sqrt(&2) * X rpow (&1 / &2) * ns_pv (Fp:real^2->real^1) X eta =
    (cpatch * inv(&1 + eta pow 2)) * X rpow (--(&1 / &2 + lam))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `sqrt(&2 * X) * ns_pv (Fp:real^2->real^1) X eta =
                 cpatch * inv(&1 + eta pow 2) * X rpow (--(&1 / &2 + lam))` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`sqrt(&2)`; `X rpow (&1 / &2)`; `ns_pv (Fp:real^2->real^1) X eta`;
                  `cpatch * inv(&1 + eta pow 2)`; `X rpow (--(&1 / &2 + lam))`;
                  `X rpow (--lam)`; `X:real`]
     (REAL_RING
     `!t r v c q12 q0 X.
        t * r * v = c * q12 /\ q12 * r = q0 /\ r * r = X /\ t pow 2 = &2
        ==> &2 * X * v = t * c * q0`)) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`sqrt(&2)`; `X rpow (&1 / &2)`; `ns_pv (Fp:real^2->real^1) X eta`;
                  `cpatch * inv(&1 + eta pow 2)`; `X rpow (--(&1 / &2 + lam))`;
                  `X rpow (--(&1 + lam))`]
     (REAL_FIELD
     `!t r v c q12 q1.
        &0 < r /\ t * r * v = c * q12 /\ q1 * r = q12 /\ t pow 2 = &2
        ==> &2 * v = t * c * q1`)) THEN
    ASM_REWRITE_TAC[]]);;

(* Convolution sums of sequences changed only at index n.                    *)
let NS_P55L52_SUM_ENDS = prove
 (`!n (f:num->real). 1 <= n
       ==> sum(0..n) f = f 0 + sum(1..n-1) f + f n`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
  ASM_SIMP_TAC[SUM_CLAUSES_RIGHT; ARITH_RULE `1 <= n ==> 0 < n`] THEN
  REAL_ARITH_TAC);;

let NS_P55L52_CONV_CHANGE = prove
 (`!n (A:num->real) A' (B:num->real) B'.
     1 <= n /\ (!k. ~(k = n) ==> A' k = A k /\ B' k = B k)
     ==> sum(0..n) (\i. A' i * B' (n - i)) =
         sum(0..n) (\i. A i * B (n - i)) + A 0 * (B' n - B n) + (A' n - A n) * B 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `\i. (A':num->real) i * B' (n - i)`] NS_P55L52_SUM_ENDS) THEN
  MP_TAC(ISPECL [`n:num`; `\i. (A:num->real) i * B (n - i)`] NS_P55L52_SUM_ENDS) THEN
  ASM_REWRITE_TAC[SUB_0; SUB_REFL] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN `sum(1..n-1) (\i. (A':num->real) i * B' (n - i)) =
                sum(1..n-1) (\i. A i * B (n - i))` SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN BINOP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ANTS_TAC THENL
       [ASM_ARITH_TAC; SIMP_TAC[]];
      FIRST_X_ASSUM(MP_TAC o SPEC `n - i:num`) THEN ANTS_TAC THENL
       [ASM_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(0 = n)`] THEN
  REAL_ARITH_TAC);;

(* Integrals of bump-weighted integrands live on the bump interval.          *)
let NS_P55L52_BMP_INT = prove
 (`!lo hi g. &0 < lo /\ lo < hi /\ g real_continuous_on real_interval[lo,hi]
             ==> (\x. ns_p55l52_bmp lo hi x * g x) real_integrable_on {x | &0 <= x} /\
                 real_integral {x | &0 <= x} (\x. ns_p55l52_bmp lo hi x * g x) =
                 real_integral (real_interval[lo,hi]) (\x. ns_p55l52_bmp lo hi x * g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((\x. ns_p55l52_bmp lo hi x * g x) has_real_integral
     real_integral (real_interval[lo,hi]) (\x. ns_p55l52_bmp lo hi x * g x))
    (real_interval[lo,hi])` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_SIMP_TAC[NS_P55L52_BMP_CONT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. ns_p55l52_bmp lo hi x * g x) has_real_integral
     real_integral (real_interval[lo,hi]) (\x. ns_p55l52_bmp lo hi x * g x))
    {x | &0 <= x}` MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_ON_SUPERSET THEN
    EXISTS_TAC `real_interval[lo,hi]` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
      SUBGOAL_THEN `ns_p55l52_bmp lo hi x = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC NS_P55L52_BMP_0 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC];
    MESON_TAC[REAL_INTEGRAL_UNIQUE; real_integrable_on]]);;

(* ------------------------------------------------------------------------- *)
(* The finite solves (5.16).                                                 *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_SOLVE2 = prove
 (`!M:real^2^2. ~(det M = &0)
     ==> !v1 v2.
           M$1$1 * (matrix_inv M$1$1 * v1 + matrix_inv M$1$2 * v2) +
           M$1$2 * (matrix_inv M$2$1 * v1 + matrix_inv M$2$2 * v2) = v1 /\
           M$2$1 * (matrix_inv M$1$1 * v1 + matrix_inv M$1$2 * v2) +
           M$2$2 * (matrix_inv M$2$1 * v1 + matrix_inv M$2$2 * v2) = v2`,
  GEN_TAC THEN REWRITE_TAC[GSYM INVERTIBLE_DET_NZ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP MATRIX_INV) THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(M:real^2^2) ** (matrix_inv M ** vector[v1;v2]) = vector[v1;v2]` MP_TAC THENL
   [ASM_REWRITE_TAC[MATRIX_VECTOR_MUL_ASSOC; MATRIX_VECTOR_MUL_LID]; ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2; VECTOR_2]);;

let NS_P55L52_SOLVE3 = prove
 (`!M:real^3^3. ~(det M = &0)
     ==> !v1 v2 v3.
           let x1 = matrix_inv M$1$1 * v1 + matrix_inv M$1$2 * v2 + matrix_inv M$1$3 * v3
           and x2 = matrix_inv M$2$1 * v1 + matrix_inv M$2$2 * v2 + matrix_inv M$2$3 * v3
           and x3 = matrix_inv M$3$1 * v1 + matrix_inv M$3$2 * v2 + matrix_inv M$3$3 * v3 in
           M$1$1 * x1 + M$1$2 * x2 + M$1$3 * x3 = v1 /\
           M$2$1 * x1 + M$2$2 * x2 + M$2$3 * x3 = v2 /\
           M$3$1 * x1 + M$3$2 * x2 + M$3$3 * x3 = v3`,
  GEN_TAC THEN REWRITE_TAC[GSYM INVERTIBLE_DET_NZ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP MATRIX_INV) THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `(M:real^3^3) ** (matrix_inv M ** vector[v1;v2;v3]) = vector[v1;v2;v3]`
  MP_TAC THENL
   [ASM_REWRITE_TAC[MATRIX_VECTOR_MUL_ASSOC; MATRIX_VECTOR_MUL_LID]; ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3] THEN
  SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_3; ARITH; SUM_3; VECTOR_3]);;

(* The bump moments and the two moment matrices of (5.16), in X.             *)
let ns_p55l52_bm = new_definition
 `ns_p55l52_bm p lo hi =
    real_integral (real_interval[lo,hi]) (\x. x rpow p * ns_p55l52_bmp lo hi x)`;;

let NS_P55L52_BMP_NONZERO = prove
 (`!lo hi. lo < hi
           ==> ?x. x IN real_interval[lo,hi] /\ ~(ns_p55l52_bmp lo hi x = &0)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `(lo + hi) / &2` THEN
  ASM_SIMP_TAC[NS_P55L52_BMP_CENTER; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC);;

let NS_P55L52_DET2 = prove
 (`!p1 p2 lo1 hi1 lo2 hi2.
     ~(p1 = p2) /\ &0 < lo1 /\ lo1 < hi1 /\ hi1 < lo2 /\ lo2 < hi2
     ==> ~(det((lambda i j. ns_p55l52_bm ((vector[p1;p2]:real^2)$i)
                                         ((vector[lo1;lo2]:real^2)$j)
                                         ((vector[hi1;hi2]:real^2)$j)):real^2^2) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55l52_bm] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`vector[p1;p2]:real^2`;
                 `\j x. ns_p55l52_bmp ((vector[lo1;lo2]:real^2)$j)
                                      ((vector[hi1;hi2]:real^2)$j) x`;
                 `vector[lo1;lo2]:real^2`; `vector[hi1;hi2]:real^2`]
    NS_POWER_MOMENT_DET)) THEN
  REWRITE_TAC[DIMINDEX_2] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `(vector[p1;p2]:real^2)$i = (vector[p1;p2]:real^2)$j` THEN
    ASM_REWRITE_TAC[VECTOR_2; ARITH];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  (GEN_TAC THEN DISCH_TAC THEN
   (SUBGOAL_THEN `j = 1 \/ j = 2` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC; ALL_TAC]) THEN
   ASM_REWRITE_TAC[VECTOR_2; ARITH] THEN
   TRY ASM_REAL_ARITH_TAC THEN TRY ASM_ARITH_TAC THEN
   ASM_SIMP_TAC[NS_P55L52_BMP_CONT; NS_P55L52_BMP_NONZERO; NS_P55L52_BMP_BOUNDS]));;

let NS_P55L52_DET3 = prove
 (`!p1 p2 p3 lo1 hi1 lo2 hi2 lo3 hi3.
     ~(p1 = p2) /\ ~(p1 = p3) /\ ~(p2 = p3) /\
     &0 < lo1 /\ lo1 < hi1 /\ hi1 < lo2 /\ lo2 < hi2 /\ hi2 < lo3 /\ lo3 < hi3
     ==> ~(det((lambda i j. ns_p55l52_bm ((vector[p1;p2;p3]:real^3)$i)
                                         ((vector[lo1;lo2;lo3]:real^3)$j)
                                         ((vector[hi1;hi2;hi3]:real^3)$j)):real^3^3) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55l52_bm] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`vector[p1;p2;p3]:real^3`;
                 `\j x. ns_p55l52_bmp ((vector[lo1;lo2;lo3]:real^3)$j)
                                      ((vector[hi1;hi2;hi3]:real^3)$j) x`;
                 `vector[lo1;lo2;lo3]:real^3`; `vector[hi1;hi2;hi3]:real^3`]
    NS_POWER_MOMENT_DET)) THEN
  REWRITE_TAC[DIMINDEX_3] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2 \/ i = 3) /\ (j = 1 \/ j = 2 \/ j = 3)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `(vector[p1;p2;p3]:real^3)$i = (vector[p1;p2;p3]:real^3)$j` THEN
    ASM_REWRITE_TAC[VECTOR_3; ARITH] THEN ASM_MESON_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  (GEN_TAC THEN DISCH_TAC THEN
   (SUBGOAL_THEN `j = 1 \/ j = 2 \/ j = 3` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC; ALL_TAC; ALL_TAC]) THEN
   ASM_REWRITE_TAC[VECTOR_3; ARITH] THEN
   TRY ASM_REAL_ARITH_TAC THEN TRY ASM_ARITH_TAC THEN
   ASM_SIMP_TAC[NS_P55L52_BMP_CONT; NS_P55L52_BMP_NONZERO; NS_P55L52_BMP_BOUNDS]));;

(* ------------------------------------------------------------------------- *)
(* Half-line integrals of an integrand plus bump corrections.               *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_INT_COR = prove
 (`!g (hh:num->real->real) (c:num->real) m (lo:num->real) (hi:num->real) Y.
     &0 <= Y /\ g real_continuous_on real_interval[&0,Y] /\ (!x. Y <= x ==> g x = &0) /\
     (!j. 1 <= j /\ j <= m
          ==> &0 < lo j /\ lo j < hi j /\
              hh j real_continuous_on real_interval[lo j,hi j])
     ==> (\x. g x + sum(1..m) (\j. c j * (ns_p55l52_bmp (lo j) (hi j) x * hh j x)))
         real_integrable_on {x | &0 <= x} /\
         real_integral {x | &0 <= x}
           (\x. g x + sum(1..m) (\j. c j * (ns_p55l52_bmp (lo j) (hi j) x * hh j x))) =
         real_integral (real_interval[&0,Y]) g +
         sum(1..m) (\j. c j * real_integral (real_interval[lo j,hi j])
                                (\x. ns_p55l52_bmp (lo j) (hi j) x * hh j x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `Y:real`] NS_P55L52_HALFLINE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j IN 1..m
        ==> (\x. (c:num->real) j * (ns_p55l52_bmp (lo j) (hi j) x * hh j x))
            real_integrable_on {x | &0 <= x} /\
            real_integral {x | &0 <= x}
              (\x. c j * (ns_p55l52_bmp (lo j) (hi j) x * hh j x)) =
            c j * real_integral (real_interval[lo j,hi j])
                    (\x. ns_p55l52_bmp (lo j) (hi j) x * (hh:num->real->real) j x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(lo:num->real) j`; `(hi:num->real) j`;
                   `(hh:num->real->real) j`] NS_P55L52_BMP_INT) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL; REAL_INTEGRAL_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. sum(1..m) (\j. (c:num->real) j * (ns_p55l52_bmp (lo j) (hi j) x * hh j x)))
    real_integrable_on {x | &0 <= x} /\
    real_integral {x | &0 <= x}
      (\x. sum(1..m) (\j. c j * (ns_p55l52_bmp (lo j) (hi j) x * hh j x))) =
    sum(1..m) (\j. c j * real_integral (real_interval[lo j,hi j])
                           (\x. ns_p55l52_bmp (lo j) (hi j) x * (hh:num->real->real) j x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_SUM THEN ASM_SIMP_TAC[FINITE_NUMSEG];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) REAL_INTEGRAL_SUM o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[IN_NUMSEG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_ADD; REAL_INTEGRAL_ADD; ETA_AX]);;

(* ========================================================================= *)
(* Fragment f7: the corrected order-n profiles (5.14) and their five         *)
(* moments (5.10)-(5.11) as affine functions of the bump coefficients.       *)
(* ========================================================================= *)

(* G + sum_j C_j(w) b_j(X): the profile G corrected by bumps with           *)
(* eta-dependent coefficient maps C j.                                       *)
let ns_p55l52_cor = new_definition
 `ns_p55l52_cor (G:real^2->real^1) (C:num->real^2->real^1) m (lo:num->real)
                (hi:num->real) (w:real^2) =
    lift(drop(G w) + sum(1..m) (\j. drop(C j w) * ns_p55l52_bmp (lo j) (hi j) (w$1)))`;;

let NS_P55L52_COR_PV = prove
 (`!G C m lo hi x eta.
     ns_pv (ns_p55l52_cor G C m lo hi) x eta =
     ns_pv G x eta +
     sum(1..m) (\j. drop((C:num->real^2->real^1) j (vector[x;eta])) *
                    ns_p55l52_bmp (lo j) (hi j) x)`,
  REWRITE_TAC[ns_pv; ns_p55l52_cor; LIFT_DROP; VECTOR_2]);;

(* Slice coefficients: constant along X.                                     *)
let NS_P55L52_COR_PV_SLICE = prove
 (`!G C m lo hi x eta (c:num->real).
     (!j x. 1 <= j /\ j <= m ==> drop((C:num->real^2->real^1) j (vector[x;eta])) = c j)
     ==> ns_pv (ns_p55l52_cor G C m lo hi) x eta =
         ns_pv G x eta + sum(1..m) (\j. c j * (ns_p55l52_bmp (lo j) (hi j) x * &1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_P55L52_COR_PV; REAL_MUL_RID] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[]);;

(* Vanishing of U against the bumps (U = 0 on the reserved patch).          *)
let NS_P55L52_U_BMP_ZERO = prove
 (`!(U:real^2->real^1) eta lo hi p1 p2.
     p1 <= lo /\ lo < hi /\ hi <= p2 /\
     (!X. p1 <= X /\ X <= p2 ==> ns_pv U X eta = &0)
     ==> !x. ns_pv U x eta * ns_p55l52_bmp lo hi x = &0`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `lo < x /\ x < hi` THENL
   [SUBGOAL_THEN `ns_pv (U:real^2->real^1) x eta = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_p55l52_bmp lo hi x = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_P55L52_BMP_0 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

(* The bump integrals against the leading profile on the patch.             *)
let NS_P55L52_PATCH_INT = prove
 (`!(Fp:real^2->real^1) cpatch lam p1 p2 lo hi eta.
     &0 < lo /\ p1 <= lo /\ lo < hi /\ hi <= p2 /\
     (!X. p1 <= X /\ X <= p2
          ==> ns_profE Fp X eta = cpatch * inv(&1 + eta pow 2) * X rpow (--(&1 / &2 + lam)))
     ==> real_integral (real_interval[lo,hi])
           (\x. ns_p55l52_bmp lo hi x * (&2 * x * ns_pv Fp x eta)) =
         (sqrt(&2) * (cpatch * inv(&1 + eta pow 2))) * ns_p55l52_bm (--lam) lo hi /\
         real_integral (real_interval[lo,hi])
           (\x. ns_p55l52_bmp lo hi x * (&2 * ns_pv Fp x eta)) =
         (sqrt(&2) * (cpatch * inv(&1 + eta pow 2))) * ns_p55l52_bm (--(&1 + lam)) lo hi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55l52_bm] THEN
  SUBGOAL_THEN `(\x. x rpow (--lam) * ns_p55l52_bmp lo hi x) real_integrable_on
                real_interval[lo,hi] /\
                (\x. x rpow (--(&1 + lam)) * ns_p55l52_bmp lo hi x) real_integrable_on
                real_interval[lo,hi]` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_SIMP_TAC[NS_P55L52_BMP_CONT] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_ID; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_INTEGRAL_LMUL] THEN CONJ_TAC THEN
  (MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN
   REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
   MP_TAC(SPECL [`Fp:real^2->real^1`; `cpatch:real`; `lam:real`; `x:real`; `eta:real`]
     NS_P55L52_PATCH_FP) THEN
   ANTS_TAC THENL
    [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
     STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]));;

(* ------------------------------------------------------------------------- *)
(* The five moments of the corrected profiles.                               *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_MOM1_COR = prove
 (`!(Us:num->real^2->real^1) n Ut A lo hi eta Y (a:num->real).
     Us n = ns_p55l52_cor Ut A 2 lo hi /\
     (!j x. 1 <= j /\ j <= 2 ==> drop(A j (vector[x;eta])) = a j) /\
     &0 <= Y /\ (\x. ns_pv Ut x eta) real_continuous_on real_interval[&0,Y] /\
     (!x. Y <= x ==> ns_pv Ut x eta = &0) /\
     (!j. 1 <= j /\ j <= 2 ==> &0 < lo j /\ lo j < hi j)
     ==> ns_p55_mom1 Us n eta =
         real_integral (real_interval[&0,Y]) (\x. ns_pv Ut x eta) +
         sum(1..2) (\j. a j * ns_p55l52_bm (&0) (lo j) (hi j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_p55_mom1] THEN
  SUBGOAL_THEN
   `!x. ns_pv (ns_p55l52_cor (Ut:real^2->real^1) A 2 lo hi) x eta =
        ns_pv Ut x eta + sum(1..2) (\j. (a:num->real) j * (ns_p55l52_bmp (lo j) (hi j) x * &1))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_P55L52_COR_PV_SLICE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. ns_pv (Ut:real^2->real^1) x eta`; `\j:num x:real. &1`;
                 `a:num->real`; `2`; `lo:num->real`; `hi:num->real`; `Y:real`]
    NS_P55L52_INT_COR) THEN
  ASM_SIMP_TAC[REAL_CONTINUOUS_ON_CONST; ETA_AX] THEN DISCH_THEN(K ALL_TAC) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN
  STRIP_TAC THEN REWRITE_TAC[ns_p55l52_bm; RPOW_0] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC);;

let NS_P55L52_MOM2_COR = prove
 (`!(Fs:num->real^2->real^1) n Ft B lo hi eta Y (b:num->real).
     Fs n = ns_p55l52_cor Ft B 3 lo hi /\
     (!j x. 1 <= j /\ j <= 3 ==> drop(B j (vector[x;eta])) = b j) /\
     &0 <= Y /\ (\x. &2 * x * ns_pv Ft x eta) real_continuous_on real_interval[&0,Y] /\
     (!x. Y <= x ==> ns_pv Ft x eta = &0) /\
     (!j. 1 <= j /\ j <= 3 ==> &0 < lo j /\ lo j < hi j)
     ==> ns_p55_mom2 Fs n eta =
         real_integral (real_interval[&0,Y]) (\x. &2 * x * ns_pv Ft x eta) +
         sum(1..3) (\j. b j * (&2 * ns_p55l52_bm (&1) (lo j) (hi j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_p55_mom2] THEN
  SUBGOAL_THEN
   `!x. &2 * x * ns_pv (ns_p55l52_cor (Ft:real^2->real^1) B 3 lo hi) x eta =
        &2 * x * ns_pv Ft x eta +
        sum(1..3) (\j. (b:num->real) j * (ns_p55l52_bmp (lo j) (hi j) x * (&2 * x)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`Ft:real^2->real^1`; `B:num->real^2->real^1`; `3`; `lo:num->real`;
                   `hi:num->real`; `x:real`; `eta:real`; `b:num->real`]
      NS_P55L52_COR_PV_SLICE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[REAL_ADD_LDISTRIB; GSYM SUM_LMUL] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. &2 * x * ns_pv (Ft:real^2->real^1) x eta`; `\j:num x:real. &2 * x`;
                 `b:num->real`; `3`; `lo:num->real`; `hi:num->real`; `Y:real`]
    NS_P55L52_INT_COR) THEN
  ASM_SIMP_TAC[REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_ID; REAL_MUL_RZERO] THEN
  DISCH_THEN(K ALL_TAC) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN
  STRIP_TAC THEN REWRITE_TAC[ns_p55l52_bm; RPOW_POW; REAL_POW_1] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. x * ns_p55l52_bmp ((lo:num->real) j) ((hi:num->real) j) x)
                real_integrable_on real_interval[lo j,hi j]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_ON_ID; NS_P55L52_BMP_CONT];
    ASM_SIMP_TAC[GSYM REAL_INTEGRAL_LMUL] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC]);;

(* The angular momentum flux moment m4 (sequences changed only at n).        *)
let NS_P55L52_MOM4_COR = prove
 (`!(Fs':num->real^2->real^1) (Us':num->real^2->real^1) (F0s:num->real^2->real^1)
    (U0s:num->real^2->real^1) n Ft Ut (Fp:real^2->real^1) (U:real^2->real^1)
    A B lo hi eta Y (a:num->real) (b:num->real).
     1 <= n /\ (!k. ~(k = n) ==> Fs' k = F0s k /\ Us' k = U0s k) /\
     F0s n = Ft /\ U0s n = Ut /\ F0s 0 = Fp /\ U0s 0 = U /\
     Fs' n = ns_p55l52_cor Ft B 3 lo hi /\ Us' n = ns_p55l52_cor Ut A 2 lo hi /\
     (!j x. 1 <= j /\ j <= 2 ==> drop(A j (vector[x;eta])) = a j) /\
     (!j x. 1 <= j /\ j <= 3 ==> drop(B j (vector[x;eta])) = b j) /\
     (!j x. 1 <= j /\ j <= 3 ==> ns_pv U x eta * ns_p55l52_bmp (lo j) (hi j) x = &0) /\
     &0 <= Y /\
     (\x. sum(0..n) (\i. ns_pv (U0s i) x eta * &2 * x * ns_pv (F0s (n - i)) x eta))
       real_continuous_on real_interval[&0,Y] /\
     (!x. Y <= x
          ==> sum(0..n) (\i. ns_pv (U0s i) x eta * &2 * x * ns_pv (F0s (n - i)) x eta) =
              &0) /\
     (!j. 1 <= j /\ j <= 2
          ==> &0 < lo j /\ lo j < hi j /\
              (\x. &2 * x * ns_pv Fp x eta) real_continuous_on real_interval[lo j,hi j])
     ==> ns_p55_mom4 Fs' Us' n eta =
         real_integral (real_interval[&0,Y])
           (\x. sum(0..n) (\i. ns_pv (U0s i) x eta * &2 * x * ns_pv (F0s (n - i)) x eta)) +
         sum(1..2) (\j. a j * real_integral (real_interval[lo j,hi j])
                                (\x. ns_p55l52_bmp (lo j) (hi j) x *
                                     (&2 * x * ns_pv Fp x eta)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55_mom4] THEN
  SUBGOAL_THEN
   `!x. sum(0..n) (\i. ns_pv ((Us':num->real^2->real^1) i) x eta * &2 * x *
                       ns_pv ((Fs':num->real^2->real^1) (n - i)) x eta) =
        sum(0..n) (\i. ns_pv ((U0s:num->real^2->real^1) i) x eta * &2 * x *
                       ns_pv ((F0s:num->real^2->real^1) (n - i)) x eta) +
        sum(1..2) (\j. (a:num->real) j *
                       (ns_p55l52_bmp (lo j) (hi j) x * (&2 * x * ns_pv (Fp:real^2->real^1) x eta)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `x:real` THEN
    MP_TAC(ISPECL [`n:num`; `\i. ns_pv ((U0s:num->real^2->real^1) i) x eta`;
                   `\i. ns_pv ((Us':num->real^2->real^1) i) x eta`;
                   `\k. &2 * x * ns_pv ((F0s:num->real^2->real^1) k) x eta`;
                   `\k. &2 * x * ns_pv ((Fs':num->real^2->real^1) k) x eta`]
      NS_P55L52_CONV_CHANGE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`Ft:real^2->real^1`; `B:num->real^2->real^1`; `3`; `lo:num->real`;
                   `hi:num->real`; `x:real`; `eta:real`; `b:num->real`]
      NS_P55L52_COR_PV_SLICE) THEN
    MP_TAC(ISPECL [`Ut:real^2->real^1`; `A:num->real^2->real^1`; `2`; `lo:num->real`;
                   `hi:num->real`; `x:real`; `eta:real`; `a:num->real`]
      NS_P55L52_COR_PV_SLICE) THEN
    ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC(REAL_RING
     `u * sb = &0 /\ sa * (&2 * x * p) = sa'
      ==> s + u * (&2 * x * (f + sb) - &2 * x * f) + ((g + sa) - g) * &2 * x * p =
          s + sa'`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `x:real`] o
        check (fun th -> can (find_term ((=) `ns_p55l52_bmp`)) (concl th) &&
                         can (find_term (fun t -> t = `U:real^2->real^1`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
      REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. sum(0..n) (\i. ns_pv ((U0s:num->real^2->real^1) i) x eta * &2 * x *
                                     ns_pv ((F0s:num->real^2->real^1) (n - i)) x eta)`;
                 `\j:num x. &2 * x * ns_pv (Fp:real^2->real^1) x eta`;
                 `a:num->real`; `2`; `lo:num->real`; `hi:num->real`; `Y:real`]
    NS_P55L52_INT_COR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[]);;

(* The pressure moment m3, from the corrected pressure gradient.             *)
let NS_P55L52_MOM3_COR = prove
 (`!(Ps:num->real^2->real^1) n (PR0:real->real) (Fp:real^2->real^1) lo hi eta Y
    (b:num->real).
     (!x. &0 <= x
          ==> ns_pX (Ps n) x eta =
              PR0 x + sum(1..3) (\j. b j * (ns_p55l52_bmp (lo j) (hi j) x *
                                             (&2 * ns_pv Fp x eta)))) /\
     &0 <= Y /\ PR0 real_continuous_on real_interval[&0,Y] /\
     (!x. Y <= x ==> PR0 x = &0) /\
     (!j. 1 <= j /\ j <= 3
          ==> &0 < lo j /\ lo j < hi j /\
              (\x. &2 * ns_pv Fp x eta) real_continuous_on real_interval[lo j,hi j])
     ==> ns_p55_mom3 Ps n eta =
         real_integral (real_interval[&0,Y]) PR0 +
         sum(1..3) (\j. b j * real_integral (real_interval[lo j,hi j])
                                (\x. ns_p55l52_bmp (lo j) (hi j) x *
                                     (&2 * ns_pv Fp x eta)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55_mom3] THEN
  MP_TAC(ISPECL [`PR0:real->real`; `\j:num x. &2 * ns_pv (Fp:real^2->real^1) x eta`;
                 `b:num->real`; `3`; `lo:num->real`; `hi:num->real`; `Y:real`]
    NS_P55L52_INT_COR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN SIMP_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);;

(* The axial momentum flux moment m5.                                        *)
let NS_P55L52_MOM5_COR = prove
 (`!(Us':num->real^2->real^1) (U0s:num->real^2->real^1) (Ps:num->real^2->real^1)
    n Ut (U:real^2->real^1) (Fp:real^2->real^1) A lo hi eta Y (PR0:real->real)
    (a:num->real) (b:num->real).
     1 <= n /\ (!k. ~(k = n) ==> Us' k = U0s k) /\ U0s n = Ut /\ U0s 0 = U /\
     Us' n = ns_p55l52_cor Ut A 2 lo hi /\
     (!j x. 1 <= j /\ j <= 2 ==> drop(A j (vector[x;eta])) = a j) /\
     (!j x. 1 <= j /\ j <= 3 ==> ns_pv U x eta * ns_p55l52_bmp (lo j) (hi j) x = &0) /\
     (!x. &0 <= x
          ==> ns_pX (Ps n) x eta =
              PR0 x + sum(1..3) (\j. b j * (ns_p55l52_bmp (lo j) (hi j) x *
                                             (&2 * ns_pv Fp x eta)))) /\
     &0 <= Y /\
     (\x. sum(0..n) (\i. ns_pv (U0s i) x eta * ns_pv (U0s (n - i)) x eta) - x * PR0 x)
       real_continuous_on real_interval[&0,Y] /\
     (!x. Y <= x
          ==> sum(0..n) (\i. ns_pv (U0s i) x eta * ns_pv (U0s (n - i)) x eta) - x * PR0 x =
              &0) /\
     (!j. 1 <= j /\ j <= 3
          ==> &0 < lo j /\ lo j < hi j /\
              (\x. &2 * x * ns_pv Fp x eta) real_continuous_on real_interval[lo j,hi j])
     ==> ns_p55_mom5 Us' Ps n eta =
         real_integral (real_interval[&0,Y])
           (\x. sum(0..n) (\i. ns_pv (U0s i) x eta * ns_pv (U0s (n - i)) x eta) - x * PR0 x) +
         sum(1..3) (\j. --(b j) * real_integral (real_interval[lo j,hi j])
                                    (\x. ns_p55l52_bmp (lo j) (hi j) x *
                                         (&2 * x * ns_pv Fp x eta)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55_mom5] THEN
  MP_TAC(ISPECL [`\x. sum(0..n) (\i. ns_pv ((U0s:num->real^2->real^1) i) x eta *
                                     ns_pv (U0s (n - i)) x eta) - x * PR0 x`;
                 `\j:num x. &2 * x * ns_pv (Fp:real^2->real^1) x eta`;
                 `\j. --((b:num->real) j)`; `3`; `lo:num->real`; `hi:num->real`; `Y:real`]
    NS_P55L52_INT_COR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`n:num`; `\i. ns_pv ((U0s:num->real^2->real^1) i) x eta`;
                 `\i. ns_pv ((Us':num->real^2->real^1) i) x eta`;
                 `\i. ns_pv ((U0s:num->real^2->real^1) i) x eta`;
                 `\i. ns_pv ((Us':num->real^2->real^1) i) x eta`]
    NS_P55L52_CONV_CHANGE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`Ut:real^2->real^1`; `A:num->real^2->real^1`; `2`; `lo:num->real`;
                 `hi:num->real`; `x:real`; `eta:real`; `a:num->real`]
    NS_P55L52_COR_PV_SLICE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(REAL_RING
   `u * sa = &0 /\ x * sb + sb' = &0
    ==> (s + u * ((g + sa) - g) + ((g + sa) - g) * u) - x * (p + sb) =
        (s - x * p) + sb'`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `x:real`] o
      check (fun th -> can (find_term ((=) `ns_p55l52_bmp`)) (concl th) &&
                       can (find_term (fun t -> t = `U:real^2->real^1`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; CONV_TAC REAL_RING];
    REWRITE_TAC[GSYM SUM_LMUL; GSYM SUM_ADD_NUMSEG] THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f8: the facts of the Theorem 4.6 interface (ns_leading_profiles)  *)
(* and of the finished lower orders (ns_p55_final) used by the construction. *)
(* ========================================================================= *)

let NS_P55L52_LP_NUM = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> &0 < h /\ h < &1 / &2 /\ &0 < lam /\ &0 < cinf /\ &0 < cpatch /\
         &0 < Xa /\ Xa < Xan /\ Xan < Xb /\ Xa < Xv /\ Xv < Xb /\
         Xa < p1 /\ p1 < p2 /\ p2 < m1 /\ m1 < m2 /\ m2 < Xv`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_P55L52_LP_SMOOTH = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> ?d0. &0 < d0 /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} Fp /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} U /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} Pi /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}
                (\w. lift(ns_profV0X h U (w$1) (w$2)))`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `d0:real` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[]);;

(* V_0 / X of ns_p55 is ns_profV0X (lambda_0 = 0).                          *)
let NS_P55L52_V0X_ZERO = prove
 (`!h (U:real^2->real^1).
     ns_p55_V0Xm h 0 U = (\w. lift(ns_profV0X h U (w$1) (w$2))) /\
     (!X eta. ns_p55_V0X h 0 U X eta = ns_profV0X h U X eta)`,
  REWRITE_TAC[FUN_EQ_THM; ns_p55_V0Xm; ns_p55_V0X; ns_profV0X; ns_p55_lam] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_RID; real_div] THEN
  REPEAT STRIP_TAC THEN TRY AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_P55L52_LP_BJ = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) R.
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} Fp /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} U /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} Pi /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
           (ns_p55_V0Xm h 0 U)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[NS_P55L52_V0X_ZERO] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_leading_profiles]) THEN
  SUBGOAL_THEN `{w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} SUBSET V /\
                {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} SUBSET ns_strip (&0) R`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] SUBSET_TRANS)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[REAL_ARITH
        `&0 < d0 /\ &0 < x ==> --d0 < x`];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_strip] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NS_P55L52_BJ_LISTS] THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`R:real`; `l:num list`] o
    check (fun th -> can (find_term ((=) `ns_strip`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  EXISTS_TAC `M:real` THEN ASM_MESON_TAC[SUBSET]);;

let NS_P55L52_LP_UEXT = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !X eta. Xv <= X /\ abs eta < &1
                 ==> ns_pv U X eta = &0 /\ ns_p55_V0X h 0 U X eta = &0 /\
                     ns_momM U X eta = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP NS_P55L52_LP_NUM th) THEN
                       STRIP_ASSUME_TAC(REWRITE_RULE[ns_leading_profiles] th)) THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o
    check (fun th -> can (find_term ((=) `ns_profV0`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[NS_P55L52_V0X_ZERO] THEN
  UNDISCH_TAC `ns_profV0 h (U:real^2->real^1) X eta = &0` THEN
  REWRITE_TAC[ns_profV0; ns_profV0X; REAL_ENTIRE] THEN
  SUBGOAL_THEN `&0 < ns_Lh h eta /\ &0 < X` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_P55L52_L_POS] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_DIV_EQ_0; REAL_LT_IMP_NZ] THEN
  REWRITE_TAC[real_div; REAL_ENTIRE] THEN MESON_TAC[]);;

let NS_P55L52_LP_PATCH = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !X eta. p1 <= X /\ X <= p2 /\ abs eta < &1
                 ==> ns_pv U X eta = &0 /\
                     ns_profE Fp X eta =
                     cpatch * inv(&1 + eta pow 2) * X rpow (--(&1 / &2 + lam))`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let NS_P55L52_LP_HEAT = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !X eta. Xb <= X /\ abs eta < &1
                 ==> ns_profE Fp X eta =
                     cinf * X rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / X)`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let NS_P55L52_LP_MOMENT = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !eta. abs eta < &1
               ==> (\X. ns_profH Fp X eta - sqrt(&2 * X) * cinf * X rpow (--(&1 / &2 + h)))
                   real_integrable_on {X | &0 <= X} /\
                   real_integral {X | &0 <= X}
                     (\X. ns_profH Fp X eta - sqrt(&2 * X) * cinf * X rpow (--(&1 / &2 + h))) =
                   &0`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

let NS_P55L52_LP_ZETA = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> ?zeta c. &0 < c /\ smooth_map_on (:real^1) (lift o zeta o drop) /\
                  (!X. Xa < X /\ X < Xb ==> &0 < zeta X) /\
                  (!X eta. Xa < X /\ X < Xb /\ abs eta < &1
                           ==> c * zeta X <= sqrt(ns_profT0th h Fp U X eta pow 2 +
                                                  ns_profT0z h Fp U Pi X eta pow 2))`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`zeta:real->real`; `c':real`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The finished lower orders.                                                *)
(* ------------------------------------------------------------------------- *)

(* Assumption selection by constant names (polymorphic constants in a       *)
(* quotation get fresh types, so compare names).                             *)
let ns_p55l52_has_const nm tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = nm)) tm;;

let NS_P55L52_STRIP_PROPS = prove
 (`!d. &0 < d
       ==> open {w:real^2 | --d < w$1 /\ abs(w$2) < &1} /\
           NS_P55L52_STAR {w:real^2 | --d < w$1 /\ abs(w$2) < &1} /\
           (!w:real^2. w IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1} ==> abs(w$2) < &1)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[NS_P55L52_STRIP_OPEN; NS_P55L52_STAR; IN_ELIM_THM] THEN SIMP_TAC[] THEN
  MP_TAC(SPECL [`d:real`; `&1`] NS_P55L52_STRIP_STAR) THEN
  ASM_REWRITE_TAC[REAL_LT_01; IN_ELIM_THM] THEN SIMP_TAC[]);;

let NS_P55L52_FIN_SMOOTH = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) Ui Pin (Fs:num->real^2->real^1) Us Ps j.
     ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps j
     ==> ?d. &0 < d /\
             smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Fs j) /\
             smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Us j) /\
             smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Ps j)`,
  REWRITE_TAC[ns_p55_final] THEN MESON_TAC[]);;

let NS_P55L52_FIN_P2 = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) Ui Pin (Fs:num->real^2->real^1) Us Ps j.
     ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps j
     ==> !X eta. p2 <= X /\ abs eta < &1
                 ==> ns_pv (Fs j) X eta = &0 /\ ns_pv (Us j) X eta = &0 /\
                     ns_avg (Us j) X eta = &0 /\ ns_p55_V0X h j (Us j) X eta = &0`,
  REWRITE_TAC[ns_p55_final] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let NS_P55L52_FIN_MOM = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) Ui Pin (Fs:num->real^2->real^1) Us Ps j.
     ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps j
     ==> !eta. abs eta < &1
               ==> ns_p55_mom1 Us j eta = &0 /\ ns_p55_mom2 Fs j eta = &0 /\
                   ns_p55_mom3 Ps j eta = &0 /\ ns_p55_mom4 Fs Us j eta = &0 /\
                   ns_p55_mom5 Us Ps j eta = &0`,
  REWRITE_TAC[ns_p55_final] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let NS_P55L52_FIN_AGREE = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) Ui Pin (Fs:num->real^2->real^1) Us Ps j.
     ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps j
     ==> !X eta. &0 <= X /\ X <= Xm /\ abs eta < &1
                 ==> Fs j (vector[X; eta]) = Fi j (vector[X; eta]) /\
                     Us j (vector[X; eta]) = Ui j (vector[X; eta]) /\
                     Ps j (vector[X; eta]) = Pin j (vector[X; eta])`,
  REWRITE_TAC[ns_p55_final] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let NS_P55L52_FIN_BJ = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) Ui Pin (Fs:num->real^2->real^1) Us Ps j R.
     &0 < h /\ h < &1 / &2 /\ ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps j
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Fs j) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Us j) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Ps j) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
           (ns_p55_V0Xm h j (Us j)) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
           (ns_p55_avgm (Us j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_FIN_SMOOTH) THEN
  MP_TAC(SPEC `d:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j:num`; `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`;
                `(Us:num->real^2->real^1) j`] NS_P55L52_V0X_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} SUBSET
                {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[REAL_ARITH
      `&0 < d /\ &0 < x ==> --d < x`];
    ALL_TAC] THEN
  UNDISCH_TAC `ns_p55_final h p2 Xm Xp (Fi:num->real^2->real^1) Ui Pin Fs Us Ps j` THEN
  REWRITE_TAC[ns_p55_final] THEN STRIP_TAC THEN
  REWRITE_TAC[NS_P55L52_BJ_LISTS] THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o
    check (fun th -> ns_p55l52_has_const "iterated_partial" (concl th) &&
                     ns_p55l52_has_const "ns_p55_avgm" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  EXISTS_TAC `M:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_MESON_TAC[REAL_LT_IMP_LE]);;

(* A common positive width for finitely many indices.                       *)
let NS_P55L52_COMMON_WIDTH = prove
 (`!P:num->real->bool.
     (!j d d'. P j d /\ &0 < d' /\ d' <= d ==> P j d')
     ==> !n. (!j. 1 <= j /\ j < n ==> ?d. &0 < d /\ P j d)
             ==> ?d. &0 < d /\ !j. 1 <= j /\ j < n ==> P j d`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `?d1. &0 < d1 /\ !j. 1 <= j /\ j < n ==> (P:num->real->bool) j d1`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [EXISTS_TAC `d1:real` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?d2. &0 < d2 /\ (P:num->real->bool) n d2` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `min d1 d2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < min d1 d2 /\ min d1 d2 <= d1 /\ min d1 d2 <= d2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `j = n:num` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `(P:num->real->bool) j d1` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The cut inner solution kappa G (G smooth for -d < X < c2 only).           *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_SMOOTH_UNION = prove
 (`!s t (f:real^2->real^1).
     open s /\ open t /\ smooth_map_on s f /\ smooth_map_on t f
     ==> smooth_map_on (s UNION t) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN; OPEN_UNION] THEN
  X_GEN_TAC `w:real^2` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
   [EXISTS_TAC `s:real^2->bool`; EXISTS_TAC `t:real^2->bool`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[smooth_map_on]) THEN
  ASM_REWRITE_TAC[SUBSET_UNION]);;

let NS_P55L52_CUT_SMOOTH = prove
 (`!(G:real^2->real^1) d c2 Xk Xc.
     &0 < d /\ Xk < Xc /\ Xc < c2 /\
     smooth_map_on {w:real^2 | --d < w$1 /\ w$1 < c2 /\ abs(w$2) < &1} G
     ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
           (\w. lift(ns_p55l52_kap Xk Xc (w$1) * drop(G w)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `{w:real^2 | --d < w$1 /\ w$1 < c2 /\ abs(w$2) < &1} UNION
              {w:real^2 | Xc < w$1 /\ abs(w$2) < &1}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `open {w:real^2 | Xc < w$1 /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [SUBGOAL_THEN `{w:real^2 | Xc < w$1 /\ abs(w$2) < &1} =
                  {w | --(--Xc) < w$1 /\ abs(w$2) < &1}` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_NEG_NEG]; REWRITE_TAC[NS_P55L52_STRIP_OPEN]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_SMOOTH_UNION THEN ASM_REWRITE_TAC[NS_P55L52_STRIP_OPEN] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN
    ASM_REWRITE_TAC[NS_P55L52_STRIP_OPEN; LIFT_DROP; ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `(:real^2)` THEN REWRITE_TAC[SUBSET_UNIV; NS_P55L52_KAP_SMOOTH];
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\w:real^2. vec 0:real^1` THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[NS_P55L52_KAP_0; REAL_LT_IMP_LE; REAL_MUL_LZERO; LIFT_NUM]]);;

let NS_P55L52_BOUNDED_STRIP = prove
 (`!a b. bounded {w:real^2 | a < w$1 /\ w$1 < b /\ abs(w$2) < &1}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BOUNDED_POS; IN_ELIM_THM] THEN
  EXISTS_TAC `abs a + abs b + &1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  MP_TAC(ISPEC `w:real^2` NORM_LE_L1) THEN REWRITE_TAC[DIMINDEX_2; SUM_2] THEN
  ASM_REAL_ARITH_TAC);;

let NS_P55L52_OPEN_SB = prove
 (`!a b. open {w:real^2 | a < w$1 /\ w$1 < b /\ abs(w$2) < &1}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{w:real^2 | a < w$1 /\ w$1 < b /\ abs(w$2) < &1} =
                {w | --(--a) < w$1 /\ w$1 < b /\ abs(w$2) < &1}` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_NEG_NEG]; REWRITE_TAC[NS_P55L52_STRIP_OPEN]]);;

let NS_P55L52_CUT_BJ = prove
 (`!(G:real^2->real^1) d c2 Xk Xc R.
     &0 < d /\ Xk < Xc /\ Xc < c2 /\
     smooth_map_on {w:real^2 | --d < w$1 /\ w$1 < c2 /\ abs(w$2) < &1} G /\
     (!l. ALL (\i. 1 <= i /\ i <= 2) l
          ==> ?M. !w. &0 <= w$1 /\ w$1 < c2 /\ abs(w$2) < &1
                      ==> norm(iterated_partial l G w) <= M)
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
           (\w. lift(ns_p55l52_kap Xk Xc (w$1) * drop(G w)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_SUBSET THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1 /\ w$1 < c2 /\ abs(w$2) < &1} UNION
              {w:real^2 | Xc < w$1 /\ w$1 < R + &1 /\ abs(w$2) < &1}` THEN
  CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NS_P55L52_BJ_UNION THEN REWRITE_TAC[NS_P55L52_OPEN_SB] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`{w:real^2 | &0 < w$1 /\ w$1 < c2 /\ abs(w$2) < &1}`;
                   `\w:real^2. lift(ns_p55l52_kap Xk Xc (w$1))`; `G:real^2->real^1`]
      NS_P55L52_BJ_MUL) THEN
    REWRITE_TAC[NS_P55L52_OPEN_SB; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L52_BJ_COMPACT THEN EXISTS_TAC `(:real^2)` THEN
      REWRITE_TAC[NS_P55L52_OPEN_SB; OPEN_UNIV; NS_P55L52_BOUNDED_STRIP; SUBSET_UNIV;
                  NS_P55L52_KAP_SMOOTH];
      REWRITE_TAC[NS_P55L52_BJ_LISTS] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
        EXISTS_TAC `{w:real^2 | --d < w$1 /\ w$1 < c2 /\ abs(w$2) < &1}` THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
        X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        MESON_TAC[REAL_LT_IMP_LE]]];
    MATCH_MP_TAC NS_P55L52_BJ_EQ THEN EXISTS_TAC `\w:real^2. vec 0:real^1` THEN
    REWRITE_TAC[NS_P55L52_OPEN_SB; NS_P55L52_BJ_CONST; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[NS_P55L52_KAP_0; REAL_LT_IMP_LE; REAL_MUL_LZERO; LIFT_NUM]]);;

(* ========================================================================= *)
(* Fragment f9: the order-n construction of Steps 1-2 (cutoff of the inner   *)
(* solution, bump corrections with coefficients solving (5.16), pressure by *)
(* radial integration (5.15)).                                               *)
(* ========================================================================= *)

(* Bump intervals [lo j, hi j], j = 1,2,3, inside the patch (p1, p2).        *)
let ns_p55l52_lo = new_definition
 `ns_p55l52_lo p1 p2 (j:num) = p1 + (&2 * &j - &1) * (p2 - p1) / &8`;;

let ns_p55l52_hi = new_definition
 `ns_p55l52_hi p1 p2 (j:num) = p1 + &2 * &j * (p2 - p1) / &8`;;

(* The moment matrices of (5.16), in X: exponents (0, -lam) for U and      *)
(* (1, -1-lam, -lam) for the azimuthal profile.                             *)
let ns_p55l52_MU = new_definition
 `ns_p55l52_MU lam p1 p2 =
    (lambda i j. ns_p55l52_bm ((vector[&0; --lam]:real^2)$i)
                    ((vector[ns_p55l52_lo p1 p2 1; ns_p55l52_lo p1 p2 2]:real^2)$j)
                    ((vector[ns_p55l52_hi p1 p2 1; ns_p55l52_hi p1 p2 2]:real^2)$j)):real^2^2`;;

let ns_p55l52_ME = new_definition
 `ns_p55l52_ME lam p1 p2 =
    (lambda i j. ns_p55l52_bm ((vector[&1; --(&1 + lam); --lam]:real^3)$i)
                    ((vector[ns_p55l52_lo p1 p2 1; ns_p55l52_lo p1 p2 2;
                             ns_p55l52_lo p1 p2 3]:real^3)$j)
                    ((vector[ns_p55l52_hi p1 p2 1; ns_p55l52_hi p1 p2 2;
                             ns_p55l52_hi p1 p2 3]:real^3)$j)):real^3^3`;;

(* Cut-off, change at index n, the prhs map, the pressure, the moment data. *)
let ns_p55l52_cut = new_definition
 `ns_p55l52_cut Xk Xc (G:real^2->real^1) (w:real^2) =
    lift(ns_p55l52_kap Xk Xc (w$1) * drop(G w))`;;

let ns_p55l52_chg = new_definition
 `ns_p55l52_chg n (G:real^2->real^1) (Gs:num->real^2->real^1) =
    \k. if k = n then G else Gs k`;;

let ns_p55l52_prm = new_definition
 `ns_p55l52_prm h n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (w:real^2) =
    lift(ns_p55_prhs h Fs Us n (w$1) (w$2))`;;

let ns_p55l52_pres = new_definition
 `ns_p55l52_pres h n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (w:real^2) =
    lift(w$1 * ns_avg (ns_p55l52_prm h n Fs Us) (w$1) (w$2))`;;

let ns_p55l52_g2 = new_definition
 `ns_p55l52_g2 (G:real^2->real^1) (w:real^2) = lift(&2 * w$1 * drop(G w))`;;

let ns_p55l52_g4 = new_definition
 `ns_p55l52_g4 n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (w:real^2) =
    lift(sum(0..n) (\i. drop(Us i w) * &2 * w$1 * drop(Fs (n - i) w)))`;;

let ns_p55l52_g5 = new_definition
 `ns_p55l52_g5 n (Us:num->real^2->real^1) (PR:real^2->real^1) (w:real^2) =
    lift(sum(0..n) (\i. drop(Us i w) * drop(Us (n - i) w)) - w$1 * drop(PR w))`;;

let ns_p55l52_dat = new_definition
 `ns_p55l52_dat Y (g:real^2->real^1) (w:real^2) = lift(Y * ns_avg g Y (w$2))`;;

let ns_p55l52_sig = new_definition
 `ns_p55l52_sig cpatch (e:real) = sqrt(&2) * (cpatch * inv(&1 + e pow 2))`;;

(* The coefficient maps of (5.16).                                            *)
let ns_p55l52_cU = new_definition
 `ns_p55l52_cU lam cpatch p1 p2 Y (g1:real^2->real^1) (g4:real^2->real^1) j (w:real^2) =
    lift(matrix_inv (ns_p55l52_MU lam p1 p2)$j$1 * --(drop(ns_p55l52_dat Y g1 w)) +
         matrix_inv (ns_p55l52_MU lam p1 p2)$j$2 *
           --(drop(ns_p55l52_dat Y g4 w) / ns_p55l52_sig cpatch (w$2)))`;;

let ns_p55l52_cE = new_definition
 `ns_p55l52_cE lam cpatch p1 p2 Y (g2:real^2->real^1) (g3:real^2->real^1)
               (g5:real^2->real^1) j (w:real^2) =
    lift(matrix_inv (ns_p55l52_ME lam p1 p2)$j$1 * --(drop(ns_p55l52_dat Y g2 w) / &2) +
         matrix_inv (ns_p55l52_ME lam p1 p2)$j$2 *
           --(drop(ns_p55l52_dat Y g3 w) / ns_p55l52_sig cpatch (w$2)) +
         matrix_inv (ns_p55l52_ME lam p1 p2)$j$3 *
           (drop(ns_p55l52_dat Y g5 w) / ns_p55l52_sig cpatch (w$2)))`;;

(* The constructed order-n profiles.                                          *)
let ns_p55l52_UN = new_definition
 `ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n (Fs:num->real^2->real^1)
               (Us:num->real^2->real^1) (Fin:real^2->real^1) (Uin:real^2->real^1) =
    ns_p55l52_cor (ns_p55l52_cut Xk Xc Uin)
      (ns_p55l52_cU lam cpatch p1 p2 Y (ns_p55l52_cut Xk Xc Uin)
         (ns_p55l52_g4 n (ns_p55l52_chg n (ns_p55l52_cut Xk Xc Fin) Fs)
                         (ns_p55l52_chg n (ns_p55l52_cut Xk Xc Uin) Us)))
      2 (ns_p55l52_lo p1 p2) (ns_p55l52_hi p1 p2)`;;

let ns_p55l52_FN = new_definition
 `ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n (Fs:num->real^2->real^1)
               (Us:num->real^2->real^1) (Fin:real^2->real^1) (Uin:real^2->real^1) =
    ns_p55l52_cor (ns_p55l52_cut Xk Xc Fin)
      (ns_p55l52_cE lam cpatch p1 p2 Y (ns_p55l52_g2 (ns_p55l52_cut Xk Xc Fin))
         (ns_p55l52_prm h n (ns_p55l52_chg n (ns_p55l52_cut Xk Xc Fin) Fs) Us)
         (ns_p55l52_g5 n (ns_p55l52_chg n (ns_p55l52_cut Xk Xc Uin) Us)
            (ns_p55l52_prm h n (ns_p55l52_chg n (ns_p55l52_cut Xk Xc Fin) Fs) Us)))
      3 (ns_p55l52_lo p1 p2) (ns_p55l52_hi p1 p2)`;;

let ns_p55l52_PN = new_definition
 `ns_p55l52_PN h lam cpatch p1 p2 Xk Xc Y n (Fs:num->real^2->real^1)
               (Us:num->real^2->real^1) (Fin:real^2->real^1) (Uin:real^2->real^1) =
    ns_p55l52_pres h n
      (ns_p55l52_chg n (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Fs)
      (ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Us)`;;

(* Function forms of the pointwise definitions.                              *)
let NS_P55L52_FUNS = prove
 (`(!G:real^2->real^1. ns_p55l52_g2 G = (\w. lift(&2 * w$1 * drop(G w)))) /\
   (!n (Fs:num->real^2->real^1) Us.
      ns_p55l52_g4 n Fs Us =
      (\w. lift(sum(0..n) (\i. drop(Us i w) * &2 * w$1 * drop(Fs (n - i) w))))) /\
   (!n (Us:num->real^2->real^1) PR.
      ns_p55l52_g5 n Us PR =
      (\w. lift(sum(0..n) (\i. drop(Us i w) * drop(Us (n - i) w)) - w$1 * drop(PR w)))) /\
   (!h n (Fs:num->real^2->real^1) Us.
      ns_p55l52_prm h n Fs Us = (\w. lift(ns_p55_prhs h Fs Us n (w$1) (w$2)))) /\
   (!h n (Fs:num->real^2->real^1) Us.
      ns_p55l52_pres h n Fs Us =
      (\w. lift(w$1 * ns_avg (ns_p55l52_prm h n Fs Us) (w$1) (w$2)))) /\
   (!Xk Xc (G:real^2->real^1).
      ns_p55l52_cut Xk Xc G = (\w. lift(ns_p55l52_kap Xk Xc (w$1) * drop(G w))))`,
  REWRITE_TAC[FUN_EQ_THM; ns_p55l52_g2; ns_p55l52_g4; ns_p55l52_g5; ns_p55l52_prm;
              ns_p55l52_pres; ns_p55l52_cut]);;

let NS_P55L52_PRES_FUN = prove
 (`!h n (Fs:num->real^2->real^1) Us.
      ns_p55l52_pres h n Fs Us =
      (\w. lift(w$1 * ns_avg (ns_p55l52_prm h n Fs Us) (w$1) (w$2)))`,
  REWRITE_TAC[FUN_EQ_THM; ns_p55l52_pres]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of the order-n source terms on a star-shaped strip.            *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_SMOOTH_SUM = prove
 (`!s k (t:num->real^2->real).
     open s /\ FINITE k /\ (!i. i IN k ==> smooth_map_on s (\x. lift(t i x)))
     ==> smooth_map_on s (\x. lift(sum k (\i. t i x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `\i x. lift((t:num->real^2->real) i x)`; `k:num->bool`]
    SMOOTH_MAP_ON_LIFT_SUM) THEN
  ASM_SIMP_TAC[LIFT_DROP; ETA_AX]);;

let NS_P55L52_V0X_W = prove
 (`!h i (u:real^2->real^1) (w:real^2).
     ns_p55_V0X h i u (w$1) (w$2) = drop(ns_p55_V0Xm h i u w)`,
  REWRITE_TAC[ns_p55_V0Xm; LIFT_DROP]);;

let NS_P55L52_PXX_W = prove
 (`!(f:real^2->real^1) (w:real^2).
     ns_p55_pXX f (w$1) (w$2) = drop(partial_derivative 1 (partial_derivative 1 f) w)`,
  REWRITE_TAC[ns_p55_pXX; NS_P55L52_VEC2_ETA]);;

let NS_P55L52_SMOOTH_DROP_LIFT = prove
 (`!s (f:real^2->real^1). smooth_map_on s f ==> smooth_map_on s (\w. lift(drop(f w)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_P55L52_OMEGA_SMOOTH = prove
 (`!h (Us:num->real^2->real^1) k V.
     &0 < h /\ h < &1 / &2 /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\
     (!i. i <= k ==> smooth_map_on V (Us i))
     ==> smooth_map_on V (\w. lift(ns_p55_omega h Us k (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `V:real^2->bool`] NS_P55L52_L_NZ_ON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i <= k ==> smooth_map_on V (ns_p55_V0Xm h i ((Us:num->real^2->real^1) i)) /\
                   smooth_map_on V (ns_p55_Vm h i (Us i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `i:num`; `V:real^2->bool`; `(Us:num->real^2->real^1) i`]
      NS_P55L52_V0X_SMOOTH) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55_omega; NS_P55L52_VEC2_ETA; NS_P55L52_V0X_W; NS_P55L52_PXX_W;
              NS_P55L52_PX_W; NS_P55L52_PV_W] THEN
  SUBGOAL_THEN
   `smooth_map_on V (\w:real^2. lift(ns_Tb h (ns_p55_lam h k - &1)
                         (ns_p55_V0Xm h k ((Us:num->real^2->real^1) k)) w)) /\
    smooth_map_on V (\w:real^2. lift(drop(partial_derivative 1
                         (partial_derivative 1 (ns_p55_Vm h k (Us k))) w)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_SIM_TB_SMOOTH; LE_REFL; LIFT_DROP; ETA_AX;
                 SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on V
      (\w:real^2. lift(sum(0..k) (\i.
         drop(ns_p55_V0Xm h i ((Us:num->real^2->real^1) i) w) *
         (drop(partial_derivative 1 (ns_p55_Vm h (k - i) (Us (k - i))) w) -
          drop(ns_p55_V0Xm h (k - i) (Us (k - i)) w) / &2) +
         drop(Us i w) *
         ns_Zb h (ns_p55_lam h (k - i) - &1) (ns_p55_V0Xm h (k - i) (Us (k - i))) w)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_SMOOTH_SUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i:num) <= k /\ (k:num) - i <= k` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_map_on V (ns_p55_V0Xm h i ((Us:num->real^2->real^1) i)) /\
      smooth_map_on V (ns_p55_V0Xm h (k - i) (Us (k - i))) /\
      smooth_map_on V (partial_derivative 1 (ns_p55_Vm h (k - i) (Us (k - i)))) /\
      smooth_map_on V (Us i) /\
      smooth_map_on V (\w:real^2. lift(ns_Zb h (ns_p55_lam h (k - i) - &1)
                                    (ns_p55_V0Xm h (k - i) (Us (k - i))) w))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NS_SIM_ZB_SMOOTH; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
    NS_P55L52_SMOOTH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `k = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN NS_P55L52_SMOOTH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `smooth_map_on V (\w:real^2. lift(ns_p55_Z2 h (ns_p55_lam h (k - 1) - &1)
                         (ns_p55_V0Xm h (k - 1) ((Us:num->real^2->real^1) (k - 1))) w))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_p55_Z2; ETA_AX] THEN MATCH_MP_TAC NS_SIM_ZB_SMOOTH THEN
    ASM_SIMP_TAC[NS_SIM_ZB_SMOOTH; ARITH_RULE `k - 1 <= k`];
    ALL_TAC] THEN
  NS_P55L52_SMOOTH_TAC);;

let NS_P55L52_PRM_SMOOTH = prove
 (`!h n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) V.
     &0 < h /\ h < &1 / &2 /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\
     (!i. i <= n ==> smooth_map_on V (Fs i)) /\
     (!i. i < n ==> smooth_map_on V (Us i))
     ==> smooth_map_on V (ns_p55l52_prm h n Fs Us)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_p55l52_prm h n (Fs:num->real^2->real^1) Us =
                (\w. lift(ns_p55_prhs h Fs Us n (w$1) (w$2)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55l52_prm]; ALL_TAC] THEN
  REWRITE_TAC[ns_p55_prhs; NS_P55L52_PV_W] THEN
  SUBGOAL_THEN
   `smooth_map_on V (\w:real^2. lift(sum(0..n) (\i. drop((Fs:num->real^2->real^1) i w) *
                                                  drop(Fs (n - i) w))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_SMOOTH_SUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `smooth_map_on V ((Fs:num->real^2->real^1) i) /\
                  smooth_map_on V ((Fs:num->real^2->real^1) (n - i))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    NS_P55L52_SMOOTH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN NS_P55L52_SMOOTH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `smooth_map_on V
                  (\w:real^2. lift(ns_p55_omega h (Us:num->real^2->real^1) (n - 1)
                                    (w$1) (w$2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_OMEGA_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  NS_P55L52_SMOOTH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The moment data and the coefficient maps: eta-slices, smoothness.         *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_DAT_SLICE = prove
 (`!Y (g:real^2->real^1) x eta.
     drop(ns_p55l52_dat Y g (vector[x;eta])) = Y * ns_avg g Y eta`,
  REWRITE_TAC[ns_p55l52_dat; LIFT_DROP; VECTOR_2]);;

let NS_P55L52_DAT_VALUE = prove
 (`!V (g:real^2->real^1) Y eta.
     open V /\ smooth_map_on V g /\ NS_P55L52_STAR V /\ &0 <= Y /\ vector[Y;eta] IN V
     ==> Y * ns_avg g Y eta = real_integral (real_interval[&0,Y]) (\x. ns_pv g x eta)`,
  REWRITE_TAC[NS_P55L52_STAR] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g:real^2->real^1`] NS_MOM_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `vector[Y;eta]:real^2` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN SIMP_TAC[]);;

let NS_P55L52_DAT_SMOOTH = prove
 (`!V (g:real^2->real^1) Y.
     open V /\ smooth_map_on V g /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> vector[Y; w$2]:real^2 IN V)
     ==> smooth_map_on V (ns_p55l52_dat Y g)`,
  REWRITE_TAC[NS_P55L52_STAR] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g:real^2->real^1`] NS_MOM_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ns_p55l52_dat Y (g:real^2->real^1) =
                (\w:real^2. lift(w$1 * ns_avg g (w$1) (w$2))) o
                (\w:real^2. vector[Y; w$2]:real^2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_p55l52_dat; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
  REWRITE_TAC[SUBSET_UNIV; NS_P55L52_SLICE_SMOOTH]);;

let NS_P55L52_SIG_POS = prove
 (`!cpatch e. &0 < cpatch ==> &0 < ns_p55l52_sig cpatch e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l52_sig] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN
  SIMP_TAC[SQRT_POS_LT; REAL_ARITH `&0 < &2`] THEN MATCH_MP_TAC REAL_LT_MUL THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  MP_TAC(SPEC `e:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let NS_P55L52_SIG_SMOOTH = prove
 (`!cpatch s. open s /\ &0 < cpatch
              ==> smooth_map_on s (\w:real^2. lift(ns_p55l52_sig cpatch (w$2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l52_sig; GSYM real_div] THEN
  SUBGOAL_THEN `!x:real^2. x IN s ==> ~(&1 + x$2 pow 2 = &0)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(SPEC `(x:real^2)$2` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  NS_P55L52_SMOOTH_TAC);;

let NS_P55L52_CU_SLICE = prove
 (`!lam cpatch p1 p2 Y (g1:real^2->real^1) (g4:real^2->real^1) j x eta.
     drop(ns_p55l52_cU lam cpatch p1 p2 Y g1 g4 j (vector[x;eta])) =
     matrix_inv (ns_p55l52_MU lam p1 p2)$j$1 * --(Y * ns_avg g1 Y eta) +
     matrix_inv (ns_p55l52_MU lam p1 p2)$j$2 *
       --((Y * ns_avg g4 Y eta) / ns_p55l52_sig cpatch eta)`,
  REWRITE_TAC[ns_p55l52_cU; LIFT_DROP; NS_P55L52_DAT_SLICE; VECTOR_2]);;

let NS_P55L52_CE_SLICE = prove
 (`!lam cpatch p1 p2 Y (g2:real^2->real^1) (g3:real^2->real^1) (g5:real^2->real^1)
    j x eta.
     drop(ns_p55l52_cE lam cpatch p1 p2 Y g2 g3 g5 j (vector[x;eta])) =
     matrix_inv (ns_p55l52_ME lam p1 p2)$j$1 * --((Y * ns_avg g2 Y eta) / &2) +
     matrix_inv (ns_p55l52_ME lam p1 p2)$j$2 *
       --((Y * ns_avg g3 Y eta) / ns_p55l52_sig cpatch eta) +
     matrix_inv (ns_p55l52_ME lam p1 p2)$j$3 *
       ((Y * ns_avg g5 Y eta) / ns_p55l52_sig cpatch eta)`,
  REWRITE_TAC[ns_p55l52_cE; LIFT_DROP; NS_P55L52_DAT_SLICE; VECTOR_2]);;

let NS_P55L52_CU_SMOOTH = prove
 (`!lam cpatch p1 p2 Y (g1:real^2->real^1) (g4:real^2->real^1) j V.
     &0 < cpatch /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> vector[Y; w$2]:real^2 IN V) /\
     smooth_map_on V g1 /\ smooth_map_on V g4
     ==> smooth_map_on V (ns_p55l52_cU lam cpatch p1 p2 Y g1 g4 j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g1:real^2->real^1`; `Y:real`] NS_P55L52_DAT_SMOOTH) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g4:real^2->real^1`; `Y:real`] NS_P55L52_DAT_SMOOTH) THEN
  MP_TAC(SPECL [`cpatch:real`; `V:real^2->bool`] NS_P55L52_SIG_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> ~(ns_p55l52_sig cpatch (w$2) = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_P55L52_SIG_POS; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55l52_cU lam cpatch p1 p2 Y (g1:real^2->real^1) g4 j =
    (\w. lift(matrix_inv (ns_p55l52_MU lam p1 p2)$j$1 * --(drop(ns_p55l52_dat Y g1 w)) +
              matrix_inv (ns_p55l52_MU lam p1 p2)$j$2 *
                --(drop(ns_p55l52_dat Y g4 w) / ns_p55l52_sig cpatch (w$2))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55l52_cU]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `--x = &0 - x`] THEN NS_P55L52_SMOOTH_TAC);;

let NS_P55L52_CE_SMOOTH = prove
 (`!lam cpatch p1 p2 Y (g2:real^2->real^1) (g3:real^2->real^1) (g5:real^2->real^1) j V.
     &0 < cpatch /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> vector[Y; w$2]:real^2 IN V) /\
     smooth_map_on V g2 /\ smooth_map_on V g3 /\ smooth_map_on V g5
     ==> smooth_map_on V (ns_p55l52_cE lam cpatch p1 p2 Y g2 g3 g5 j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g2:real^2->real^1`; `Y:real`] NS_P55L52_DAT_SMOOTH) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g3:real^2->real^1`; `Y:real`] NS_P55L52_DAT_SMOOTH) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g5:real^2->real^1`; `Y:real`] NS_P55L52_DAT_SMOOTH) THEN
  MP_TAC(SPECL [`cpatch:real`; `V:real^2->bool`] NS_P55L52_SIG_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> ~(ns_p55l52_sig cpatch (w$2) = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_P55L52_SIG_POS; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55l52_cE lam cpatch p1 p2 Y (g2:real^2->real^1) g3 g5 j =
    (\w. lift(matrix_inv (ns_p55l52_ME lam p1 p2)$j$1 * --(drop(ns_p55l52_dat Y g2 w) / &2) +
              matrix_inv (ns_p55l52_ME lam p1 p2)$j$2 *
                --(drop(ns_p55l52_dat Y g3 w) / ns_p55l52_sig cpatch (w$2)) +
              matrix_inv (ns_p55l52_ME lam p1 p2)$j$3 *
                (drop(ns_p55l52_dat Y g5 w) / ns_p55l52_sig cpatch (w$2))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55l52_cE]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `--x = &0 - x`] THEN NS_P55L52_SMOOTH_TAC);;

let NS_P55L52_COR_SMOOTH = prove
 (`!V (G:real^2->real^1) (C:num->real^2->real^1) m lo hi.
     open V /\ smooth_map_on V G /\
     (!j. 1 <= j /\ j <= m ==> smooth_map_on V (C j) /\ lo j < hi j)
     ==> smooth_map_on V (ns_p55l52_cor G C m lo hi)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_p55l52_cor (G:real^2->real^1) C m lo hi =
    (\w. lift(drop(G w) + sum(1..m) (\j. drop(C j w) * ns_p55l52_bmp (lo j) (hi j) (w$1))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55l52_cor]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on V (\w:real^2. lift(sum(1..m) (\j. drop((C:num->real^2->real^1) j w) *
                                       ns_p55l52_bmp (lo j) (hi j) (w$1))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_SMOOTH_SUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `smooth_map_on V
                    (\w:real^2. lift(ns_p55l52_bmp ((lo:num->real) j) ((hi:num->real) j) (w$1)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
      ASM_SIMP_TAC[SUBSET_UNIV; NS_P55L52_BMP_SMOOTH];
      NS_P55L52_SMOOTH_TAC];
    NS_P55L52_SMOOTH_TAC]);;

let NS_P55L52_CUT_PV = prove
 (`!Xk Xc (G:real^2->real^1) x eta.
     ns_pv (ns_p55l52_cut Xk Xc G) x eta = ns_p55l52_kap Xk Xc x * ns_pv G x eta`,
  REWRITE_TAC[ns_pv; ns_p55l52_cut; LIFT_DROP; VECTOR_2]);;

let NS_P55L52_CHG = prove
 (`!n (G:real^2->real^1) Gs k.
     ns_p55l52_chg n G Gs k = if k = n then G else Gs k`,
  REWRITE_TAC[ns_p55l52_chg]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of the whole order-n construction on a strip -d < X.           *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_LOHI = prove
 (`!p1 p2 j. p1 < p2 /\ 1 <= j
             ==> p1 < ns_p55l52_lo p1 p2 j /\
                 ns_p55l52_lo p1 p2 j < ns_p55l52_hi p1 p2 j /\
                 (j <= 3 ==> ns_p55l52_hi p1 p2 j < p2) /\
                 ns_p55l52_hi p1 p2 j < ns_p55l52_lo p1 p2 (j + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55l52_lo; ns_p55l52_hi; GSYM REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `&1 <= &j` ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> p1 < p1 + x`) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `x < y ==> p1 + x < p1 + y`) THEN
    REWRITE_TAC[REAL_ARITH `(a - b) * c < a * c <=> &0 < b * c`] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &6 / &8 * (p2 - p1) /\ p1 < p2 ==> p1 + x < p2`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&2 * &j * (p2 - p1) / &8 = (&2 * &j / &8) * (p2 - p1)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC(REAL_ARITH `x < y ==> p1 + x < p1 + y`) THEN ASM_REAL_ARITH_TAC]);;

let NS_P55L52_CONSTR_SMOOTH = prove
 (`!h lam cpatch p1 p2 Xk Xc c2 Y n d (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Fin:real^2->real^1) (Uin:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < cpatch /\ &0 < d /\ 1 <= n /\
     Xk < Xc /\ Xc < c2 /\ p1 < p2 /\ &0 <= Y /\
     (!k. k < n ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Fs k) /\
                    smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Us k)) /\
     smooth_map_on {w:real^2 | --d < w$1 /\ w$1 < c2 /\ abs(w$2) < &1} Fin /\
     smooth_map_on {w:real^2 | --d < w$1 /\ w$1 < c2 /\ abs(w$2) < &1} Uin
     ==> let V = {w:real^2 | --d < w$1 /\ abs(w$2) < &1} in
         let Fn = ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin
         and Un = ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin in
         smooth_map_on V (ns_p55l52_cut Xk Xc Fin) /\
         smooth_map_on V (ns_p55l52_cut Xk Xc Uin) /\
         smooth_map_on V Fn /\ smooth_map_on V Un /\
         smooth_map_on V (ns_p55l52_prm h n (ns_p55l52_chg n Fn Fs) (ns_p55l52_chg n Un Us)) /\
         smooth_map_on V (ns_p55l52_PN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `V = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  MP_TAC(SPEC `d:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> vector[Y; w$2]:real^2 IN V` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (ns_p55l52_cut Xk Xc (Fin:real^2->real^1)) /\
                smooth_map_on V (ns_p55l52_cut Xk Xc (Uin:real^2->real^1))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN
    SUBGOAL_THEN `!G:real^2->real^1. ns_p55l52_cut Xk Xc G =
                    (\w. lift(ns_p55l52_kap Xk Xc (w$1) * drop(G w)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_p55l52_cut]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_CUT_SMOOTH THEN EXISTS_TAC `c2:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Ft = ns_p55l52_cut Xk Xc (Fin:real^2->real^1)` THEN
  ABBREV_TAC `Ut = ns_p55l52_cut Xk Xc (Uin:real^2->real^1)` THEN
  SUBGOAL_THEN `!k. k <= n ==> smooth_map_on V (ns_p55l52_chg n Ft (Fs:num->real^2->real^1) k) /\
                               smooth_map_on V (ns_p55l52_chg n Ut (Us:num->real^2->real^1) k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[NS_P55L52_CHG] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "V" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (is_forall o concl) o
                  check (fun th -> ns_p55l52_has_const "smooth_map_on" (concl th))) THEN
    ASM_SIMP_TAC[ARITH_RULE `(k:num) <= n /\ ~(k = n) ==> k < n`];
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55l52_FN; ns_p55l52_UN; ns_p55l52_PN] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `F0s = ns_p55l52_chg n Ft (Fs:num->real^2->real^1)` THEN
  ABBREV_TAC `U0s = ns_p55l52_chg n Ut (Us:num->real^2->real^1)` THEN
  SUBGOAL_THEN `smooth_map_on V (ns_p55l52_prm h n (F0s:num->real^2->real^1) Us)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_PRM_SMOOTH THEN ASM_SIMP_TAC[] THEN
    REPEAT STRIP_TAC THEN EXPAND_TAC "V" THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `PR0 = ns_p55l52_prm h n (F0s:num->real^2->real^1) Us` THEN
  SUBGOAL_THEN `smooth_map_on V (ns_p55l52_g2 (Ft:real^2->real^1)) /\
                smooth_map_on V (ns_p55l52_g4 n (F0s:num->real^2->real^1) U0s) /\
                smooth_map_on V (ns_p55l52_g5 n (U0s:num->real^2->real^1) PR0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L52_FUNS; ETA_AX] THEN
    SUBGOAL_THEN
     `smooth_map_on V (\w:real^2. lift(sum(0..n) (\i. drop((U0s:num->real^2->real^1) i w) *
                                     &2 * w$1 * drop((F0s:num->real^2->real^1) (n - i) w)))) /\
      smooth_map_on V (\w:real^2. lift(sum(0..n) (\i. drop((U0s:num->real^2->real^1) i w) *
                                     drop(U0s (n - i) w))))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      (MATCH_MP_TAC NS_P55L52_SMOOTH_SUM THEN
       ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
       X_GEN_TAC `i:num` THEN STRIP_TAC THEN
       (SUBGOAL_THEN `smooth_map_on V ((U0s:num->real^2->real^1) i) /\
                     smooth_map_on V ((U0s:num->real^2->real^1) (n - i)) /\
                     smooth_map_on V ((F0s:num->real^2->real^1) (n - i))`
        STRIP_ASSUME_TAC THENL
         [MAP_EVERY EXPAND_TAC ["U0s"; "F0s"] THEN
          ASM_SIMP_TAC[ARITH_RULE `(n:num) - i <= n`];
          ALL_TAC]) THEN
       NS_P55L52_SMOOTH_TAC);
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN NS_P55L52_SMOOTH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. smooth_map_on V (ns_p55l52_cU lam cpatch p1 p2 Y (Ut:real^2->real^1)
                           (ns_p55l52_g4 n (F0s:num->real^2->real^1) U0s) j) /\
        smooth_map_on V (ns_p55l52_cE lam cpatch p1 p2 Y (ns_p55l52_g2 (Ft:real^2->real^1))
                           PR0 (ns_p55l52_g5 n (U0s:num->real^2->real^1) PR0) j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L52_CU_SMOOTH; MATCH_MP_TAC NS_P55L52_CE_SMOOTH] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j ==> ns_p55l52_lo p1 p2 j < ns_p55l52_hi p1 p2 j` ASSUME_TAC THENL
   [MESON_TAC[NS_P55L52_LOHI; ASSUME `p1 < p2`]; ALL_TAC] THEN
  ABBREV_TAC
   `Fn = ns_p55l52_cor Ft (ns_p55l52_cE lam cpatch p1 p2 Y (ns_p55l52_g2 Ft) PR0
                            (ns_p55l52_g5 n (U0s:num->real^2->real^1) PR0)) 3
           (ns_p55l52_lo p1 p2) (ns_p55l52_hi p1 p2)` THEN
  ABBREV_TAC
   `Un = ns_p55l52_cor Ut (ns_p55l52_cU lam cpatch p1 p2 Y Ut
                            (ns_p55l52_g4 n (F0s:num->real^2->real^1) U0s)) 2
           (ns_p55l52_lo p1 p2) (ns_p55l52_hi p1 p2)` THEN
  SUBGOAL_THEN `smooth_map_on V (Fn:real^2->real^1) /\ smooth_map_on V (Un:real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Fn"; "Un"] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_P55L52_COR_SMOOTH THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (ns_p55l52_prm h n (ns_p55l52_chg n Fn (Fs:num->real^2->real^1))
                                   (ns_p55l52_chg n Un (Us:num->real^2->real^1)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_PRM_SMOOTH THEN ASM_REWRITE_TAC[NS_P55L52_CHG] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "V" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl) o
                  check (fun th -> ns_p55l52_has_const "smooth_map_on" (concl th) &&
                                   ns_p55l52_has_const "<" (concl th))) THEN
    ASM_SIMP_TAC[ARITH_RULE `(i:num) <= n /\ ~(i = n) ==> i < n`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[NS_P55L52_PRES_FUN] THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `ns_p55l52_prm h n (ns_p55l52_chg n Fn (Fs:num->real^2->real^1))
                                    (ns_p55l52_chg n Un (Us:num->real^2->real^1))`]
    NS_MOM_SMOOTH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NS_P55L52_STAR]; SIMP_TAC[]]);;

(* ========================================================================= *)
(* Fragment f10: vanishing of the profile operators where the profiles vanish *)
(* on an open set, and the exterior vanishing of the order-n sources.         *)
(* ========================================================================= *)

let NS_P55L52_ZERO_PD = prove
 (`!O (f:real^2->real^1) w i.
     open O /\ (!y. y IN O ==> f y = vec 0) /\ w IN O
     ==> partial_derivative i f w = vec 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `partial_derivative i ((\y. vec 0):real^2->real^1) w` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `O:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]]);;

let NS_P55L52_ZERO_ZB = prove
 (`!O (f:real^2->real^1) w h b.
     open O /\ (!y. y IN O ==> f y = vec 0) /\ w IN O
     ==> ns_Zb h b f w = &0 /\ ns_Tb h b f w = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_Zb; ns_Tb] THEN
  SUBGOAL_THEN `!i. partial_derivative i (f:real^2->real^1) w = vec 0` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_P55L52_ZERO_PD THEN EXISTS_TAC `O:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[DROP_VEC] THEN REAL_ARITH_TAC]);;

let NS_P55L52_ZERO_OPS = prove
 (`!O (f:real^2->real^1) w h b i.
     open O /\ (!y. y IN O ==> f y = vec 0) /\ w IN O
     ==> drop(f w) = &0 /\ partial_derivative i f w = vec 0 /\
         partial_derivative 1 (partial_derivative 1 f) w = vec 0 /\
         ns_Tb h b f w = &0 /\ ns_Zb h b f w = &0 /\ ns_p55_Z2 h b f w = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[DROP_VEC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L52_ZERO_PD THEN ASM_MESON_TAC[];
    MATCH_MP_TAC NS_P55L52_ZERO_PD THEN EXISTS_TAC `O:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_P55L52_ZERO_PD THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[NS_P55L52_ZERO_ZB];
    ASM_MESON_TAC[NS_P55L52_ZERO_ZB];
    REWRITE_TAC[ns_p55_Z2] THEN
    MP_TAC(ISPECL [`O:real^2->bool`; `\y:real^2. lift(ns_Zb h b (f:real^2->real^1) y)`;
                   `w:real^2`; `h:real`; `b - (&1 / &2 - h)`] NS_P55L52_ZERO_ZB) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_NUM] THEN
      AP_TERM_TAC THEN ASM_MESON_TAC[NS_P55L52_ZERO_ZB];
      SIMP_TAC[]]]);;

(* The exterior half-strip {X > c} is open.                                   *)
let NS_P55L52_OPEN_EXT = prove
 (`!c. open {w:real^2 | c < w$1 /\ abs(w$2) < &1}`,
  GEN_TAC THEN
  SUBGOAL_THEN `{w:real^2 | c < w$1 /\ abs(w$2) < &1} =
                {w | --(--c) < w$1 /\ abs(w$2) < &1}` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_NEG_NEG]; REWRITE_TAC[NS_P55L52_STRIP_OPEN]]);;

(* omega_k vanishes where all velocities U_i, V_i (i <= k) vanish.           *)
let NS_P55L52_OMEGA_ZERO = prove
 (`!h (Us:num->real^2->real^1) k O (w:real^2).
     open O /\ w IN O /\
     (!i y. i <= k /\ y IN O ==> Us i y = vec 0 /\ ns_p55_V0Xm h i (Us i) y = vec 0)
     ==> ns_p55_omega h Us k (w$1) (w$2) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i y. i <= k /\ y IN O ==> ns_p55_Vm h i ((Us:num->real^2->real^1) i) y = vec 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `y:real^2`]) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_p55_Vm; ns_p55_V0Xm; GSYM DROP_EQ; LIFT_DROP; DROP_VEC] THEN
    SIMP_TAC[REAL_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55_omega; NS_P55L52_VEC2_ETA; NS_P55L52_V0X_W; NS_P55L52_PXX_W;
              NS_P55L52_PX_W; NS_P55L52_PV_W] THEN
  SUBGOAL_THEN
   `!i. i <= k ==> (!y. y IN O ==> ns_p55_V0Xm h i ((Us:num->real^2->real^1) i) y = vec 0) /\
                   (!y. y IN O ==> ns_p55_Vm h i (Us i) y = vec 0) /\
                   (!y. y IN O ==> Us i y = vec 0)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum(0..k) (\i. drop(ns_p55_V0Xm h i ((Us:num->real^2->real^1) i) w) *
                   (drop(partial_derivative 1 (ns_p55_Vm h (k - i) (Us (k - i))) w) -
                    drop(ns_p55_V0Xm h (k - i) (Us (k - i)) w) / &2) +
                   drop(Us i w) *
                   ns_Zb h (ns_p55_lam h (k - i) - &1) (ns_p55_V0Xm h (k - i) (Us (k - i))) w) =
    &0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(i:num) <= k` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[DROP_VEC] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_Tb h (ns_p55_lam h k - &1) (ns_p55_V0Xm h k ((Us:num->real^2->real^1) k)) w = &0 /\
    drop(partial_derivative 1 (partial_derivative 1 (ns_p55_Vm h k (Us k))) w) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`O:real^2->bool`; `ns_p55_V0Xm h k ((Us:num->real^2->real^1) k)`;
                     `w:real^2`; `h:real`; `ns_p55_lam h k - &1`] NS_P55L52_ZERO_ZB) THEN
      ASM_SIMP_TAC[LE_REFL];
      REWRITE_TAC[GSYM DROP_VEC] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`O:real^2->bool`; `ns_p55_Vm h k ((Us:num->real^2->real^1) k)`;
                     `w:real^2`; `h:real`; `&0`; `1`] NS_P55L52_ZERO_OPS) THEN
      ASM_SIMP_TAC[LE_REFL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`O:real^2->bool`; `ns_p55_V0Xm h (k - 1) ((Us:num->real^2->real^1) (k - 1))`;
                 `w:real^2`; `h:real`; `ns_p55_lam h (k - 1) - &1`; `1`]
    NS_P55L52_ZERO_OPS) THEN
  ASM_SIMP_TAC[ARITH_RULE `k - 1 <= k`] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of one order-n step (lower orders 0..n-1 finished).        *)
(* ------------------------------------------------------------------------- *)

let ns_p55l52_ctx = new_definition
 `ns_p55l52_ctx h lam Xv cpatch p1 p2 (Fp:real^2->real^1) (U:real^2->real^1)
                Xk Xc c2 Y d n (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
                (Fin:real^2->real^1) (Uin:real^2->real^1) <=>
    &0 < h /\ h < &1 / &2 /\ &0 < lam /\ &0 < cpatch /\ &0 < d /\ 1 <= n /\
    &0 < Xk /\ Xk < Xc /\ Xc < c2 /\ Xc < p1 /\ p1 < p2 /\ p2 < Xv /\ Xv < Y /\
    Fs 0 = Fp /\ Us 0 = U /\
    (!k. k < n ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Fs k) /\
                   smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Us k)) /\
    smooth_map_on {w:real^2 | --d < w$1 /\ w$1 < c2 /\ abs(w$2) < &1} Fin /\
    smooth_map_on {w:real^2 | --d < w$1 /\ w$1 < c2 /\ abs(w$2) < &1} Uin /\
    (!X eta. Xv <= X /\ abs eta < &1
             ==> ns_pv U X eta = &0 /\ ns_p55_V0X h 0 U X eta = &0) /\
    (!k X eta. 1 <= k /\ k < n /\ p2 <= X /\ abs eta < &1
               ==> ns_pv (Fs k) X eta = &0 /\ ns_pv (Us k) X eta = &0 /\
                   ns_p55_V0X h k (Us k) X eta = &0) /\
    (!X eta. p1 <= X /\ X <= p2 /\ abs eta < &1
             ==> ns_pv U X eta = &0 /\
                 ns_profE Fp X eta = cpatch * inv(&1 + eta pow 2) * X rpow (--(&1 / &2 + lam)))`;;

let NS_P55L52_PV_ZERO_VEC = prove
 (`!(f:real^2->real^1) (y:real^2). ns_pv f (y$1) (y$2) = &0 ==> f y = vec 0`,
  REWRITE_TAC[NS_P55L52_PV_W; GSYM DROP_EQ; DROP_VEC]);;

(* The lower orders and the leading velocity vanish beyond p2, resp. Xv.     *)
let NS_P55L52_CTX_VANISH = prove
 (`!h lam Xv cpatch p1 p2 (Fp:real^2->real^1) (U:real^2->real^1)
    Xk Xc c2 Y d n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) Fin Uin.
     ns_p55l52_ctx h lam Xv cpatch p1 p2 Fp U Xk Xc c2 Y d n Fs Us Fin Uin
     ==> (!i X eta. i < n /\ Xv <= X /\ abs eta < &1
                    ==> ns_pv (Us i) X eta = &0 /\ ns_p55_V0X h i (Us i) X eta = &0) /\
         (!i X eta. 1 <= i /\ i < n /\ p2 <= X /\ abs eta < &1
                    ==> ns_pv (Fs i) X eta = &0)`,
  REWRITE_TAC[ns_p55l52_ctx] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_CASES_TAC `i = 0` THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `X:real`; `eta:real`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `~(i = 0)` THEN ARITH_TAC; ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]];
      SIMP_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `X:real`; `eta:real`]) THEN
    ASM_SIMP_TAC[]]);;

(* On the exterior {X > Xv}: all lower-order velocities, Ft and Ut vanish.  *)
let NS_P55L52_CTX_EXT = prove
 (`!h lam Xv cpatch p1 p2 (Fp:real^2->real^1) (U:real^2->real^1)
    Xk Xc c2 Y d n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) Fin Uin.
     ns_p55l52_ctx h lam Xv cpatch p1 p2 Fp U Xk Xc c2 Y d n Fs Us Fin Uin
     ==> !y:real^2. Xv < y$1 /\ abs(y$2) < &1
                    ==> (!i. i < n ==> Us i y = vec 0 /\ ns_p55_V0Xm h i (Us i) y = vec 0) /\
                        (!i. 1 <= i /\ i < n ==> Fs i y = vec 0) /\
                        ns_p55l52_cut Xk Xc Fin y = vec 0 /\
                        ns_p55l52_cut Xk Xc Uin y = vec 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> LABEL_TAC "van" (MATCH_MP NS_P55L52_CTX_VANISH th) THEN
                       STRIP_ASSUME_TAC(REWRITE_RULE[ns_p55l52_ctx] th)) THEN
  X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "van" (MP_TAC o SPECL [`i:num`; `(y:real^2)$1`; `(y:real^2)$2`] o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_PV_ZERO_VEC THEN
    ASM_REWRITE_TAC[ns_pv; ns_p55_V0Xm; LIFT_DROP; VECTOR_2] THEN
    ASM_REWRITE_TAC[GSYM ns_pv];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_PV_ZERO_VEC THEN
    USE_THEN "van" (MP_TAC o SPECL [`i:num`; `(y:real^2)$1`; `(y:real^2)$2`] o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    MATCH_MP_TAC NS_P55L52_PV_ZERO_VEC THEN
    REWRITE_TAC[NS_P55L52_CUT_PV] THEN
    SUBGOAL_THEN `ns_p55l52_kap Xk Xc ((y:real^2)$1) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_P55L52_KAP_0 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    MATCH_MP_TAC NS_P55L52_PV_ZERO_VEC THEN
    REWRITE_TAC[NS_P55L52_CUT_PV] THEN
    SUBGOAL_THEN `ns_p55l52_kap Xk Xc ((y:real^2)$1) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_P55L52_KAP_0 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The order-n source (5.5) under a change of the order-n azimuthal profile. *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_OMEGA_LOCAL = prove
 (`!h (Us:num->real^2->real^1) Us' k.
     (!i. i <= k ==> Us' i = Us i) ==> ns_p55_omega h Us' k = ns_p55_omega h Us k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_p55_omega] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!i. i IN 0..k ==> (Us':num->real^2->real^1) i = Us i /\ Us' (k - i) = Us (k - i)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LE_REFL; ARITH_RULE `k - 1 <= k`] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]);;

let NS_P55L52_PRHS_CHANGE = prove
 (`!h n (Fs':num->real^2->real^1) (F0s:num->real^2->real^1) (Us':num->real^2->real^1)
    (Us:num->real^2->real^1) (Fp:real^2->real^1) x eta.
     1 <= n /\ (!k. ~(k = n) ==> Fs' k = F0s k) /\ F0s 0 = Fp /\
     (!i. i < n ==> Us' i = Us i)
     ==> ns_p55_prhs h Fs' Us' n x eta =
         ns_p55_prhs h F0s Us n x eta +
         &2 * ns_pv Fp x eta * (ns_pv (Fs' n) x eta - ns_pv (F0s n) x eta)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_prhs] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  SUBGOAL_THEN `ns_p55_omega h (Us':num->real^2->real^1) (n - 1) =
                ns_p55_omega h Us (n - 1)` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_P55L52_OMEGA_LOCAL THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `\i. ns_pv ((F0s:num->real^2->real^1) i) x eta`;
                 `\i. ns_pv ((Fs':num->real^2->real^1) i) x eta`;
                 `\i. ns_pv ((F0s:num->real^2->real^1) i) x eta`;
                 `\i. ns_pv ((Fs':num->real^2->real^1) i) x eta`] NS_P55L52_CONV_CHANGE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The moment matrices: entries and invertibility.                           *)
(* ------------------------------------------------------------------------- *)

let NS_P55L52_MU_ENTRIES = prove
 (`!lam p1 p2.
     (!j. j = 1 \/ j = 2
          ==> ns_p55l52_MU lam p1 p2$1$j =
              ns_p55l52_bm (&0) (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j) /\
              ns_p55l52_MU lam p1 p2$2$j =
              ns_p55l52_bm (--lam) (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[ns_p55l52_MU; LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_2]);;

let NS_P55L52_ME_ENTRIES = prove
 (`!lam p1 p2.
     (!j. j = 1 \/ j = 2 \/ j = 3
          ==> ns_p55l52_ME lam p1 p2$1$j =
              ns_p55l52_bm (&1) (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j) /\
              ns_p55l52_ME lam p1 p2$2$j =
              ns_p55l52_bm (--(&1 + lam)) (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j) /\
              ns_p55l52_ME lam p1 p2$3$j =
              ns_p55l52_bm (--lam) (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[ns_p55l52_ME; LAMBDA_BETA; DIMINDEX_3; ARITH; VECTOR_3]);;

let NS_P55L52_MU_DET = prove
 (`!lam p1 p2. &0 < lam /\ &0 < p1 /\ p1 < p2 ==> ~(det(ns_p55l52_MU lam p1 p2) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55l52_MU] THEN
  MATCH_MP_TAC NS_P55L52_DET2 THEN
  MP_TAC(SPECL [`p1:real`; `p2:real`; `1`] NS_P55L52_LOHI) THEN
  MP_TAC(SPECL [`p1:real`; `p2:real`; `2`] NS_P55L52_LOHI) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_P55L52_ME_DET = prove
 (`!lam p1 p2. &0 < lam /\ &0 < p1 /\ p1 < p2 ==> ~(det(ns_p55l52_ME lam p1 p2) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55l52_ME] THEN
  MATCH_MP_TAC NS_P55L52_DET3 THEN
  MP_TAC(SPECL [`p1:real`; `p2:real`; `1`] NS_P55L52_LOHI) THEN
  MP_TAC(SPECL [`p1:real`; `p2:real`; `2`] NS_P55L52_LOHI) THEN
  MP_TAC(SPECL [`p1:real`; `p2:real`; `3`] NS_P55L52_LOHI) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f11: the five moments (5.12) of the constructed order-n profiles *)
(* vanish (Step 2, the finite solves (5.16)).                                 *)
(* ========================================================================= *)

(* Smoothness of the construction from the context.                          *)
let NS_P55L52_CTX_SMOOTH = prove
 (`!h lam Xv cpatch p1 p2 (Fp:real^2->real^1) (U:real^2->real^1)
    Xk Xc c2 Y d n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) Fin Uin.
     ns_p55l52_ctx h lam Xv cpatch p1 p2 Fp U Xk Xc c2 Y d n Fs Us Fin Uin
     ==> let V = {w:real^2 | --d < w$1 /\ abs(w$2) < &1} in
         let Fn = ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin
         and Un = ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin in
         smooth_map_on V (ns_p55l52_cut Xk Xc Fin) /\
         smooth_map_on V (ns_p55l52_cut Xk Xc Uin) /\
         smooth_map_on V Fn /\ smooth_map_on V Un /\
         smooth_map_on V (ns_p55l52_prm h n (ns_p55l52_chg n Fn Fs) (ns_p55l52_chg n Un Us)) /\
         smooth_map_on V (ns_p55l52_PN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55l52_ctx] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_P55L52_CONSTR_SMOOTH THEN EXISTS_TAC `c2:real` THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* Pointwise facts on the bump intervals.                                     *)
let NS_P55L52_CTX_BUMPS = prove
 (`!h lam Xv cpatch p1 p2 (Fp:real^2->real^1) (U:real^2->real^1)
    Xk Xc c2 Y d n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) Fin Uin eta.
     ns_p55l52_ctx h lam Xv cpatch p1 p2 Fp U Xk Xc c2 Y d n Fs Us Fin Uin /\ abs eta < &1
     ==> (!j. 1 <= j /\ j <= 3
              ==> &0 < ns_p55l52_lo p1 p2 j /\
                  ns_p55l52_lo p1 p2 j < ns_p55l52_hi p1 p2 j /\
                  ns_p55l52_hi p1 p2 j < Y /\ Xc < ns_p55l52_lo p1 p2 j /\
                  (!x. ns_pv U x eta * ns_p55l52_bmp (ns_p55l52_lo p1 p2 j)
                                                    (ns_p55l52_hi p1 p2 j) x = &0) /\
                  real_integral (real_interval[ns_p55l52_lo p1 p2 j,ns_p55l52_hi p1 p2 j])
                    (\x. ns_p55l52_bmp (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j) x *
                         (&2 * x * ns_pv Fp x eta)) =
                  ns_p55l52_sig cpatch eta *
                  ns_p55l52_bm (--lam) (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j) /\
                  real_integral (real_interval[ns_p55l52_lo p1 p2 j,ns_p55l52_hi p1 p2 j])
                    (\x. ns_p55l52_bmp (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j) x *
                         (&2 * ns_pv Fp x eta)) =
                  ns_p55l52_sig cpatch eta *
                  ns_p55l52_bm (--(&1 + lam)) (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55l52_ctx] THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p1:real`; `p2:real`; `j:num`] NS_P55L52_LOHI) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p1 <= ns_p55l52_lo p1 p2 j /\ ns_p55l52_hi p1 p2 j <= p2`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P55L52_U_BMP_ZERO THEN
    MAP_EVERY EXISTS_TAC [`p1:real`; `p2:real`] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[ns_p55l52_sig] THEN
    MP_TAC(SPECL [`Fp:real^2->real^1`; `cpatch:real`; `lam:real`; `p1:real`; `p2:real`;
                  `ns_p55l52_lo p1 p2 j`; `ns_p55l52_hi p1 p2 j`; `eta:real`]
      NS_P55L52_PATCH_INT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    REWRITE_TAC[ns_p55l52_sig] THEN
    MP_TAC(SPECL [`Fp:real^2->real^1`; `cpatch:real`; `lam:real`; `p1:real`; `p2:real`;
                  `ns_p55l52_lo p1 p2 j`; `ns_p55l52_hi p1 p2 j`; `eta:real`]
      NS_P55L52_PATCH_INT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]]]);;

(* The U-block: m1 = m4 = 0.                                                   *)
let NS_P55L52_MOM_U = prove
 (`!h lam Xv cpatch p1 p2 (Fp:real^2->real^1) (U:real^2->real^1)
    Xk Xc c2 Y d n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) Fin Uin eta.
     ns_p55l52_ctx h lam Xv cpatch p1 p2 Fp U Xk Xc c2 Y d n Fs Us Fin Uin /\ abs eta < &1
     ==> ns_p55_mom1
           (ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Us)
           n eta = &0 /\
         ns_p55_mom4
           (ns_p55l52_chg n (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Fs)
           (ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Us)
           n eta = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_CTX_SMOOTH) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55L52_CTX_BUMPS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> LABEL_TAC "ext" (MATCH_MP NS_P55L52_CTX_EXT th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_p55l52_ctx] o
              check (fun th -> ns_p55l52_has_const "ns_p55l52_ctx" (concl th))) THEN
  ABBREV_TAC `V = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  MP_TAC(SPEC `d:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Ft = ns_p55l52_cut Xk Xc (Fin:real^2->real^1)` THEN
  ABBREV_TAC `Ut = ns_p55l52_cut Xk Xc (Uin:real^2->real^1)` THEN
  ABBREV_TAC `F0s = ns_p55l52_chg n (Ft:real^2->real^1) Fs` THEN
  ABBREV_TAC `U0s = ns_p55l52_chg n (Ut:real^2->real^1) Us` THEN
  ABBREV_TAC `g4 = ns_p55l52_g4 n (F0s:num->real^2->real^1) U0s` THEN
  ABBREV_TAC `A = ns_p55l52_cU lam cpatch p1 p2 Y (Ut:real^2->real^1) g4` THEN
  SUBGOAL_THEN `ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin =
                ns_p55l52_cor Ut A 2 (ns_p55l52_lo p1 p2) (ns_p55l52_hi p1 p2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_p55l52_UN] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `g2 = ns_p55l52_g2 (Ft:real^2->real^1)` THEN
  ABBREV_TAC `PR0 = ns_p55l52_prm h n (F0s:num->real^2->real^1) Us` THEN
  ABBREV_TAC `g5 = ns_p55l52_g5 n (U0s:num->real^2->real^1) PR0` THEN
  ABBREV_TAC `B = ns_p55l52_cE lam cpatch p1 p2 Y (g2:real^2->real^1) PR0 g5` THEN
  SUBGOAL_THEN `ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin =
                ns_p55l52_cor Ft B 3 (ns_p55l52_lo p1 p2) (ns_p55l52_hi p1 p2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_p55l52_FN] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (g4:real^2->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "g4" THEN REWRITE_TAC[NS_P55L52_FUNS] THEN
    MATCH_MP_TAC NS_P55L52_SMOOTH_SUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!k. k <= n ==> smooth_map_on V ((U0s:num->real^2->real^1) k) /\
                                 smooth_map_on V ((F0s:num->real^2->real^1) k)`
    ASSUME_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["U0s"; "F0s"] THEN REWRITE_TAC[NS_P55L52_CHG] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `k:num` o check (is_forall o concl) o
        check (fun th -> ns_p55l52_has_const "smooth_map_on" (concl th))) THEN
      ASM_SIMP_TAC[ARITH_RULE `(k:num) <= n /\ ~(k = n) ==> k < n`];
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on V ((U0s:num->real^2->real^1) i) /\
                  smooth_map_on V ((F0s:num->real^2->real^1) (n - i))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `(n:num) - i <= n`]; ALL_TAC] THEN
    NS_P55L52_SMOOTH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN real_interval[&0,Y] ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[IN_REAL_INTERVAL; IN_ELIM_THM; VECTOR_2] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[Y;eta]:real^2 IN V` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. Y <= x ==> ns_pv (Ut:real^2->real^1) x eta = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Ut" THEN REWRITE_TAC[NS_P55L52_CUT_PV] THEN
    SUBGOAL_THEN `ns_p55l52_kap Xk Xc x = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_P55L52_KAP_0 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                                    (Us:num->real^2->real^1)`;
                   `n:num`; `Ut:real^2->real^1`; `A:num->real^2->real^1`;
                   `ns_p55l52_lo p1 p2`; `ns_p55l52_hi p1 p2`; `eta:real`; `Y:real`;
                   `\j. drop((A:num->real^2->real^1) j (vector[&0;eta]))`]
      NS_P55L52_MOM1_COR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[NS_P55L52_CHG] THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN EXPAND_TAC "A" THEN REWRITE_TAC[NS_P55L52_CU_SLICE];
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_P55L52_CONT_PV THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
          check (fun th -> ns_p55l52_has_const "ns_p55l52_sig" (concl th))) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `Ut:real^2->real^1`; `Y:real`; `eta:real`]
      NS_P55L52_DAT_VALUE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "A" THEN REWRITE_TAC[NS_P55L52_CU_SLICE; SUM_2] THEN
    MP_TAC(SPECL [`lam:real`; `p1:real`; `p2:real`] NS_P55L52_MU_ENTRIES) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[] (SPEC `1` th));
                                    GSYM(REWRITE_RULE[] (SPEC `2` th))]) THEN
    MP_TAC(SPEC `ns_p55l52_MU lam p1 p2` NS_P55L52_SOLVE2) THEN
    ANTS_TAC THENL [MATCH_MP_TAC NS_P55L52_MU_DET THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o SPECL
      [`--(Y * ns_avg (Ut:real^2->real^1) Y eta)`;
       `--((Y * ns_avg (g4:real^2->real^1) Y eta) / ns_p55l52_sig cpatch eta)`]) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. ns_pv (g4:real^2->real^1) x eta =
                    sum(0..n) (\i. ns_pv ((U0s:num->real^2->real^1) i) x eta * &2 * x *
                                   ns_pv ((F0s:num->real^2->real^1) (n - i)) x eta)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "g4" THEN REWRITE_TAC[ns_p55l52_g4; ns_pv; LIFT_DROP; VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (Fp:real^2->real^1)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (is_forall o concl) o
      check (fun th -> ns_p55l52_has_const "smooth_map_on" (concl th))) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> 0 < n`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ns_p55l52_chg n (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                   (Fs:num->real^2->real^1)`;
    `ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                   (Us:num->real^2->real^1)`;
    `F0s:num->real^2->real^1`; `U0s:num->real^2->real^1`; `n:num`;
    `Ft:real^2->real^1`; `Ut:real^2->real^1`; `Fp:real^2->real^1`; `U:real^2->real^1`;
    `A:num->real^2->real^1`; `B:num->real^2->real^1`;
    `ns_p55l52_lo p1 p2`; `ns_p55l52_hi p1 p2`; `eta:real`; `Y:real`;
    `\j. drop((A:num->real^2->real^1) j (vector[&0;eta]))`;
    `\j. drop((B:num->real^2->real^1) j (vector[&0;eta]))`] NS_P55L52_MOM4_COR) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_P55L52_CHG] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["F0s"; "U0s"] THEN
      ASM_REWRITE_TAC[NS_P55L52_CHG];
      EXPAND_TAC "F0s" THEN REWRITE_TAC[NS_P55L52_CHG];
      EXPAND_TAC "U0s" THEN REWRITE_TAC[NS_P55L52_CHG];
      EXPAND_TAC "F0s" THEN REWRITE_TAC[NS_P55L52_CHG] THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(0 = n)`];
      EXPAND_TAC "U0s" THEN REWRITE_TAC[NS_P55L52_CHG] THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(0 = n)`];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN EXPAND_TAC "A" THEN REWRITE_TAC[NS_P55L52_CU_SLICE];
      REPEAT STRIP_TAC THEN EXPAND_TAC "B" THEN REWRITE_TAC[NS_P55L52_CE_SLICE];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
        check (fun th -> ns_p55l52_has_const "ns_p55l52_sig" (concl th))) THEN
      ASM_SIMP_TAC[];
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN
       `(\x. sum(0..n) (\i. ns_pv ((U0s:num->real^2->real^1) i) x eta * &2 * x *
                            ns_pv ((F0s:num->real^2->real^1) (n - i)) x eta)) =
        (\x. ns_pv (g4:real^2->real^1) x eta)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC NS_P55L52_CONT_PV THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ns_pv ((U0s:num->real^2->real^1) i) x eta = &0`
        (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN
      USE_THEN "ext" (MP_TAC o SPEC `vector[x;eta]:real^2`) THEN
      REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN EXPAND_TAC "U0s" THEN REWRITE_TAC[NS_P55L52_CHG] THEN
      COND_CASES_TAC THEN REWRITE_TAC[ns_pv] THEN ASM_REWRITE_TAC[DROP_VEC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl) o
        check (fun th -> ns_p55l52_has_const "ns_p55_V0Xm" (concl th))) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[DROP_VEC]];
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
        check (fun th -> ns_p55l52_has_const "ns_p55l52_sig" (concl th))) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN
      MATCH_MP_TAC NS_P55L52_CONT_PV THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,Y])
      (\x. sum(0..n) (\i. ns_pv ((U0s:num->real^2->real^1) i) x eta * &2 * x *
                          ns_pv ((F0s:num->real^2->real^1) (n - i)) x eta)) =
    Y * ns_avg (g4:real^2->real^1) Y eta`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `g4:real^2->real^1`; `Y:real`; `eta:real`]
      NS_P55L52_DAT_VALUE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_2] THEN
  SUBGOAL_THEN
   `!j. j = 1 \/ j = 2
        ==> real_integral (real_interval[ns_p55l52_lo p1 p2 j,ns_p55l52_hi p1 p2 j])
              (\x. ns_p55l52_bmp (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j) x *
                   &2 * x * ns_pv (Fp:real^2->real^1) x eta) =
            ns_p55l52_sig cpatch eta * ns_p55l52_MU lam p1 p2$2$j`
  (fun th -> REWRITE_TAC[REWRITE_RULE[] (SPEC `1` th); REWRITE_RULE[] (SPEC `2` th)]) THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_P55L52_MU_ENTRIES] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
      check (fun th -> ns_p55l52_has_const "ns_p55l52_sig" (concl th))) THEN
    ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "A" THEN REWRITE_TAC[NS_P55L52_CU_SLICE] THEN
  MP_TAC(SPEC `ns_p55l52_MU lam p1 p2` NS_P55L52_SOLVE2) THEN
  ANTS_TAC THENL [MATCH_MP_TAC NS_P55L52_MU_DET THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o SPECL
    [`--(Y * ns_avg (Ut:real^2->real^1) Y eta)`;
     `--((Y * ns_avg (g4:real^2->real^1) Y eta) / ns_p55l52_sig cpatch eta)`]) THEN
  MP_TAC(SPECL [`cpatch:real`; `eta:real`] NS_P55L52_SIG_POS) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_p55l52_sig cpatch eta`,`sg:real`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(REAL_FIELD
   `&0 < sg /\ m21 * a1 + m22 * a2 = --(d / sg)
    ==> d + a1 * sg * m21 + a2 * sg * m22 = &0`) THEN
  ASM_REWRITE_TAC[]);;

(* The new pressure gradient: X-derivative of Pn on the strip.                 *)
let NS_P55L52_PRES_PX = prove
 (`!h n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) V x eta.
     open V /\ NS_P55L52_STAR V /\ smooth_map_on V (ns_p55l52_prm h n Fs Us) /\
     vector[x;eta] IN V
     ==> ns_pX (ns_p55l52_pres h n Fs Us) x eta = ns_p55_prhs h Fs Us n x eta`,
  REWRITE_TAC[NS_P55L52_STAR] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `ns_p55l52_prm h n (Fs:num->real^2->real^1) Us`]
    NS_MOM_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `vector[x;eta]:real^2` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[NS_P55L52_PRES_FUN; ns_pX; VECTOR_2] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_pv; ns_p55l52_prm; LIFT_DROP; VECTOR_2]);;

(* The uncorrected source vanishes beyond Xv.                                *)
let NS_P55L52_PR0_EXT = prove
 (`!h lam Xv cpatch p1 p2 (Fp:real^2->real^1) (U:real^2->real^1)
    Xk Xc c2 Y d n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) Fin Uin x eta.
     ns_p55l52_ctx h lam Xv cpatch p1 p2 Fp U Xk Xc c2 Y d n Fs Us Fin Uin /\
     Xv < x /\ abs eta < &1
     ==> ns_p55_prhs h (ns_p55l52_chg n (ns_p55l52_cut Xk Xc Fin) Fs) Us n x eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> LABEL_TAC "ext" (MATCH_MP NS_P55L52_CTX_EXT th)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_p55l52_ctx] o
                check (fun th -> ns_p55l52_has_const "ns_p55l52_ctx" (concl th))) THEN
  REWRITE_TAC[ns_p55_prhs] THEN ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  SUBGOAL_THEN `ns_p55_omega h (Us:num->real^2->real^1) (n - 1) x eta = &0` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `Us:num->real^2->real^1`; `n - 1`;
                   `{w:real^2 | Xv < w$1 /\ abs(w$2) < &1}`; `vector[x;eta]:real^2`]
      NS_P55L52_OMEGA_ZERO) THEN
    REWRITE_TAC[VECTOR_2; NS_P55L52_OPEN_EXT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "ext" (MP_TAC o SPEC `y:real^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `x - &0 / &2 = x`] THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[NS_P55L52_CHG] THEN
  USE_THEN "ext" (MP_TAC o SPEC `vector[x;eta]:real^2`) THEN
  REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `i = 0` THENL
   [ASM_REWRITE_TAC[SUB_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(0 = n)`; ns_pv; DROP_VEC; REAL_MUL_RZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `i = n:num` THENL
   [ASM_REWRITE_TAC[ns_pv; DROP_VEC; REAL_MUL_LZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(Fs:num->real^2->real^1) i (vector[x;eta]) = vec 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pv; DROP_VEC; REAL_MUL_LZERO]);;


(* The E-block: m2 = m3 = m5 = 0.                                              *)
let NS_P55L52_MOM_E = prove
 (`!h lam Xv cpatch p1 p2 (Fp:real^2->real^1) (U:real^2->real^1)
    Xk Xc c2 Y d n (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1) Fin Uin eta.
     ns_p55l52_ctx h lam Xv cpatch p1 p2 Fp U Xk Xc c2 Y d n Fs Us Fin Uin /\ abs eta < &1
     ==> ns_p55_mom2
           (ns_p55l52_chg n (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Fs)
           n eta = &0 /\
         ns_p55_mom3
           (ns_p55l52_chg n (ns_p55l52_PN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Ps)
           n eta = &0 /\
         ns_p55_mom5
           (ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Us)
           (ns_p55l52_chg n (ns_p55l52_PN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Ps)
           n eta = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_CTX_SMOOTH) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55L52_CTX_BUMPS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> LABEL_TAC "ext" (MATCH_MP NS_P55L52_CTX_EXT th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_p55l52_ctx] o
              check (fun th -> ns_p55l52_has_const "ns_p55l52_ctx" (concl th))) THEN
  ABBREV_TAC `V = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  MP_TAC(SPEC `d:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Ft = ns_p55l52_cut Xk Xc (Fin:real^2->real^1)` THEN
  ABBREV_TAC `Ut = ns_p55l52_cut Xk Xc (Uin:real^2->real^1)` THEN
  ABBREV_TAC `F0s = ns_p55l52_chg n (Ft:real^2->real^1) Fs` THEN
  ABBREV_TAC `U0s = ns_p55l52_chg n (Ut:real^2->real^1) Us` THEN
  ABBREV_TAC `g4 = ns_p55l52_g4 n (F0s:num->real^2->real^1) U0s` THEN
  ABBREV_TAC `A = ns_p55l52_cU lam cpatch p1 p2 Y (Ut:real^2->real^1) g4` THEN
  SUBGOAL_THEN `ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin =
                ns_p55l52_cor Ut A 2 (ns_p55l52_lo p1 p2) (ns_p55l52_hi p1 p2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_p55l52_UN] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `g2 = ns_p55l52_g2 (Ft:real^2->real^1)` THEN
  ABBREV_TAC `PR0 = ns_p55l52_prm h n (F0s:num->real^2->real^1) Us` THEN
  ABBREV_TAC `g5 = ns_p55l52_g5 n (U0s:num->real^2->real^1) PR0` THEN
  ABBREV_TAC `B = ns_p55l52_cE lam cpatch p1 p2 Y (g2:real^2->real^1) PR0 g5` THEN
  SUBGOAL_THEN `ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin =
                ns_p55l52_cor Ft B 3 (ns_p55l52_lo p1 p2) (ns_p55l52_hi p1 p2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_p55l52_FN] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (g4:real^2->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "g4" THEN REWRITE_TAC[NS_P55L52_FUNS] THEN
    MATCH_MP_TAC NS_P55L52_SMOOTH_SUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!k. k <= n ==> smooth_map_on V ((U0s:num->real^2->real^1) k) /\
                                 smooth_map_on V ((F0s:num->real^2->real^1) k)`
    ASSUME_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["U0s"; "F0s"] THEN REWRITE_TAC[NS_P55L52_CHG] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `k:num` o check (is_forall o concl) o
        check (fun th -> ns_p55l52_has_const "smooth_map_on" (concl th))) THEN
      ASM_SIMP_TAC[ARITH_RULE `(k:num) <= n /\ ~(k = n) ==> k < n`];
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on V ((U0s:num->real^2->real^1) i) /\
                  smooth_map_on V ((F0s:num->real^2->real^1) (n - i))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `(n:num) - i <= n`]; ALL_TAC] THEN
    NS_P55L52_SMOOTH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN real_interval[&0,Y] ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[IN_REAL_INTERVAL; IN_ELIM_THM; VECTOR_2] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[Y;eta]:real^2 IN V` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. Y <= x ==> ns_pv (Ut:real^2->real^1) x eta = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Ut" THEN REWRITE_TAC[NS_P55L52_CUT_PV] THEN
    SUBGOAL_THEN `ns_p55l52_kap Xk Xc x = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_P55L52_KAP_0 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (Fp:real^2->real^1)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (is_forall o concl) o
      check (fun th -> ns_p55l52_has_const "smooth_map_on" (concl th))) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> 0 < n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k <= n ==> smooth_map_on V ((U0s:num->real^2->real^1) k) /\
                               smooth_map_on V ((F0s:num->real^2->real^1) k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["U0s"; "F0s"] THEN REWRITE_TAC[NS_P55L52_CHG] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `k:num` o check (is_forall o concl) o
      check (fun th -> ns_p55l52_has_const "smooth_map_on" (concl th))) THEN
    ASM_SIMP_TAC[ARITH_RULE `(k:num) <= n /\ ~(k = n) ==> k < n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (PR0:real^2->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "PR0" THEN MATCH_MP_TAC NS_P55L52_PRM_SMOOTH THEN ASM_SIMP_TAC[] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl) o
      check (fun th -> ns_p55l52_has_const "smooth_map_on" (concl th) &&
                       ns_p55l52_has_const "<" (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (g2:real^2->real^1) /\ smooth_map_on V (g5:real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["g2"; "g5"] THEN REWRITE_TAC[NS_P55L52_FUNS] THEN
    SUBGOAL_THEN
     `smooth_map_on V (\w:real^2. lift(sum(0..n) (\i. drop((U0s:num->real^2->real^1) i w) *
                                     drop(U0s (n - i) w))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NS_P55L52_SMOOTH_SUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `smooth_map_on V ((U0s:num->real^2->real^1) i) /\
                    smooth_map_on V ((U0s:num->real^2->real^1) (n - i))`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[ARITH_RULE `(n:num) - i <= n`]; ALL_TAC] THEN
      NS_P55L52_SMOOTH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THEN NS_P55L52_SMOOTH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. ns_pv (g2:real^2->real^1) x eta = &2 * x * ns_pv (Ft:real^2->real^1) x eta) /\
    (!x. ns_pv (PR0:real^2->real^1) x eta =
         ns_p55_prhs h (F0s:num->real^2->real^1) Us n x eta) /\
    (!x. ns_pv (g5:real^2->real^1) x eta =
         sum(0..n) (\i. ns_pv ((U0s:num->real^2->real^1) i) x eta *
                        ns_pv (U0s (n - i)) x eta) - x * ns_pv PR0 x eta)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["g2"; "g5"; "PR0"] THEN
    REWRITE_TAC[ns_p55l52_g2; ns_p55l52_g5; ns_p55l52_prm; ns_pv; LIFT_DROP; VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN real_interval[&0,Y] ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[IN_REAL_INTERVAL; IN_ELIM_THM; VECTOR_2] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[Y;eta]:real^2 IN V` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 <= x
        ==> ns_pX (ns_p55l52_chg n (ns_p55l52_PN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                    (Ps:num->real^2->real^1) n) x eta =
            ns_pv (PR0:real^2->real^1) x eta +
            sum(1..3) (\j. drop((B:num->real^2->real^1) j (vector[&0;eta])) *
                           (ns_p55l52_bmp (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j) x *
                            (&2 * ns_pv (Fp:real^2->real^1) x eta)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
     [EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[NS_P55L52_CHG; ns_p55l52_PN] THEN
    MP_TAC(ISPECL [`h:real`; `n:num`;
                   `ns_p55l52_chg n (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                                  (Fs:num->real^2->real^1)`;
                   `ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                                  (Us:num->real^2->real^1)`;
                   `V:real^2->bool`; `x:real`; `eta:real`] NS_P55L52_PRES_PX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `n:num`;
                   `ns_p55l52_chg n (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                                  (Fs:num->real^2->real^1)`;
                   `F0s:num->real^2->real^1`;
                   `ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                                  (Us:num->real^2->real^1)`;
                   `Us:num->real^2->real^1`; `Fp:real^2->real^1`; `x:real`; `eta:real`]
      NS_P55L52_PRHS_CHANGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_P55L52_CHG] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "F0s" THEN ASM_REWRITE_TAC[NS_P55L52_CHG];
        EXPAND_TAC "F0s" THEN REWRITE_TAC[NS_P55L52_CHG] THEN
        ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(0 = n)`];
        GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[ARITH_RULE `(i:num) < n ==> ~(i = n)`]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[NS_P55L52_CHG] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(F0s:num->real^2->real^1) n = Ft` SUBST1_TAC THENL
     [EXPAND_TAC "F0s" THEN REWRITE_TAC[NS_P55L52_CHG]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Ft:real^2->real^1`; `B:num->real^2->real^1`; `3`;
                   `ns_p55l52_lo p1 p2`; `ns_p55l52_hi p1 p2`; `x:real`; `eta:real`;
                   `\j. drop((B:num->real^2->real^1) j (vector[&0;eta]))`]
      NS_P55L52_COR_PV_SLICE) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "B" THEN REWRITE_TAC[NS_P55L52_CE_SLICE];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ADD_SUB; GSYM SUM_LMUL] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(!x. Y <= x ==> ns_pv (Ft:real^2->real^1) x eta = &0) /\
                (!x. Y <= x ==> ns_pv (PR0:real^2->real^1) x eta = &0) /\
                (!x i. Y <= x /\ i <= n ==> ns_pv ((U0s:num->real^2->real^1) i) x eta = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [EXPAND_TAC "Ft" THEN REWRITE_TAC[NS_P55L52_CUT_PV] THEN
      SUBGOAL_THEN `ns_p55l52_kap Xk Xc x = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC NS_P55L52_KAP_0 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["F0s"; "Ft"] THEN
      MATCH_MP_TAC NS_P55L52_PR0_EXT THEN
      MAP_EVERY EXISTS_TAC [`lam:real`; `Xv:real`; `cpatch:real`; `p1:real`; `p2:real`;
                            `Fp:real^2->real^1`; `U:real^2->real^1`; `c2:real`; `Y:real`;
                            `d:real`; `Uin:real^2->real^1`] THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      USE_THEN "ext" (MP_TAC o SPEC `vector[x;eta]:real^2`) THEN
      REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN EXPAND_TAC "U0s" THEN REWRITE_TAC[NS_P55L52_CHG] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[ns_pv; DROP_VEC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl) o
        check (fun th -> ns_p55l52_has_const "ns_p55_V0Xm" (concl th))) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[DROP_VEC]]];
    ALL_TAC] THEN
  MP_TAC(SPEC `ns_p55l52_ME lam p1 p2` NS_P55L52_SOLVE3) THEN
  ANTS_TAC THENL [MATCH_MP_TAC NS_P55L52_ME_DET THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`--((Y * ns_avg (g2:real^2->real^1) Y eta) / &2)`;
     `--((Y * ns_avg (PR0:real^2->real^1) Y eta) / ns_p55l52_sig cpatch eta)`;
     `(Y * ns_avg (g5:real^2->real^1) Y eta) / ns_p55l52_sig cpatch eta`]) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lam:real`; `p1:real`; `p2:real`] NS_P55L52_ME_ENTRIES) THEN
  DISCH_THEN(fun th -> MP_TAC(REWRITE_RULE[] (SPEC `1` th)) THEN
                       MP_TAC(REWRITE_RULE[] (SPEC `2` th)) THEN
                       MP_TAC(REWRITE_RULE[] (SPEC `3` th))) THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`cpatch:real`; `eta:real`] NS_P55L52_SIG_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* m2 *)
    MP_TAC(ISPECL [`ns_p55l52_chg n (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                                    (Fs:num->real^2->real^1)`;
                   `n:num`; `Ft:real^2->real^1`; `B:num->real^2->real^1`;
                   `ns_p55l52_lo p1 p2`; `ns_p55l52_hi p1 p2`; `eta:real`; `Y:real`;
                   `\j. drop((B:num->real^2->real^1) j (vector[&0;eta]))`]
      NS_P55L52_MOM2_COR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[NS_P55L52_CHG] THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN EXPAND_TAC "B" THEN REWRITE_TAC[NS_P55L52_CE_SLICE];
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
        REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN
        MATCH_MP_TAC NS_P55L52_CONT_PV THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
          check (fun th -> ns_p55l52_has_const "ns_p55l52_sig" (concl th) &&
                           ns_p55l52_has_const "ns_p55l52_lo" (concl th) &&
                           is_forall (concl th))) THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `g2:real^2->real^1`; `Y:real`; `eta:real`]
      NS_P55L52_DAT_VALUE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "B" THEN REWRITE_TAC[NS_P55L52_CE_SLICE; SUM_3] THEN
    UNDISCH_TAC
     `ns_p55l52_ME lam p1 p2$1$1 *
      (matrix_inv (ns_p55l52_ME lam p1 p2)$1$1 * --((Y * ns_avg (g2:real^2->real^1) Y eta) / &2) +
       matrix_inv (ns_p55l52_ME lam p1 p2)$1$2 *
         --((Y * ns_avg (PR0:real^2->real^1) Y eta) / ns_p55l52_sig cpatch eta) +
       matrix_inv (ns_p55l52_ME lam p1 p2)$1$3 *
         ((Y * ns_avg (g5:real^2->real^1) Y eta) / ns_p55l52_sig cpatch eta)) +
      ns_p55l52_ME lam p1 p2$1$2 *
      (matrix_inv (ns_p55l52_ME lam p1 p2)$2$1 * --((Y * ns_avg g2 Y eta) / &2) +
       matrix_inv (ns_p55l52_ME lam p1 p2)$2$2 *
         --((Y * ns_avg PR0 Y eta) / ns_p55l52_sig cpatch eta) +
       matrix_inv (ns_p55l52_ME lam p1 p2)$2$3 *
         ((Y * ns_avg g5 Y eta) / ns_p55l52_sig cpatch eta)) +
      ns_p55l52_ME lam p1 p2$1$3 *
      (matrix_inv (ns_p55l52_ME lam p1 p2)$3$1 * --((Y * ns_avg g2 Y eta) / &2) +
       matrix_inv (ns_p55l52_ME lam p1 p2)$3$2 *
         --((Y * ns_avg PR0 Y eta) / ns_p55l52_sig cpatch eta) +
       matrix_inv (ns_p55l52_ME lam p1 p2)$3$3 *
         ((Y * ns_avg g5 Y eta) / ns_p55l52_sig cpatch eta)) =
      --((Y * ns_avg g2 Y eta) / &2)` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    (* m3 *)
    MP_TAC(ISPECL [`ns_p55l52_chg n (ns_p55l52_PN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                                    (Ps:num->real^2->real^1)`;
                   `n:num`; `\x. ns_pv (PR0:real^2->real^1) x eta`; `Fp:real^2->real^1`;
                   `ns_p55l52_lo p1 p2`; `ns_p55l52_hi p1 p2`; `eta:real`; `Y:real`;
                   `\j. drop((B:num->real^2->real^1) j (vector[&0;eta]))`]
      NS_P55L52_MOM3_COR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_P55L52_CONT_PV THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
          check (fun th -> ns_p55l52_has_const "ns_p55l52_sig" (concl th) &&
                           ns_p55l52_has_const "ns_p55l52_lo" (concl th) &&
                           is_forall (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
        MATCH_MP_TAC NS_P55L52_CONT_PV THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
        DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
        ASM_REAL_ARITH_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `PR0:real^2->real^1`; `Y:real`; `eta:real`]
      NS_P55L52_DAT_VALUE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[SUM_3] THEN
    SUBGOAL_THEN
     `!j. j = 1 \/ j = 2 \/ j = 3
          ==> real_integral (real_interval[ns_p55l52_lo p1 p2 j,ns_p55l52_hi p1 p2 j])
                (\x. ns_p55l52_bmp (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j) x *
                     &2 * ns_pv (Fp:real^2->real^1) x eta) =
              ns_p55l52_sig cpatch eta * ns_p55l52_ME lam p1 p2$2$j`
    (fun th -> REWRITE_TAC[REWRITE_RULE[] (SPEC `1` th); REWRITE_RULE[] (SPEC `2` th);
                           REWRITE_RULE[] (SPEC `3` th)]) THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_P55L52_ME_ENTRIES] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
        check (fun th -> ns_p55l52_has_const "ns_p55l52_sig" (concl th) &&
                         ns_p55l52_has_const "ns_p55l52_lo" (concl th) &&
                         is_forall (concl th))) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "B" THEN REWRITE_TAC[NS_P55L52_CE_SLICE] THEN
    UNDISCH_TAC `&0 < ns_p55l52_sig cpatch eta` THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq (concl th) && rand(concl th) =
      `--((Y * ns_avg (PR0:real^2->real^1) Y eta) / ns_p55l52_sig cpatch eta)`)) THEN
    SPEC_TAC(`ns_p55l52_sig cpatch eta`,`sg:real`) THEN GEN_TAC THEN
    CONV_TAC REAL_FIELD;
    (* m5 *)
    MP_TAC(ISPECL [`ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                                    (Us:num->real^2->real^1)`;
                   `U0s:num->real^2->real^1`;
                   `ns_p55l52_chg n (ns_p55l52_PN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                                    (Ps:num->real^2->real^1)`;
                   `n:num`; `Ut:real^2->real^1`; `U:real^2->real^1`; `Fp:real^2->real^1`;
                   `A:num->real^2->real^1`; `ns_p55l52_lo p1 p2`; `ns_p55l52_hi p1 p2`;
                   `eta:real`; `Y:real`; `\x. ns_pv (PR0:real^2->real^1) x eta`;
                   `\j. drop((A:num->real^2->real^1) j (vector[&0;eta]))`;
                   `\j. drop((B:num->real^2->real^1) j (vector[&0;eta]))`]
      NS_P55L52_MOM5_COR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[NS_P55L52_CHG] THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "U0s" THEN ASM_REWRITE_TAC[NS_P55L52_CHG];
        EXPAND_TAC "U0s" THEN REWRITE_TAC[NS_P55L52_CHG];
        EXPAND_TAC "U0s" THEN REWRITE_TAC[NS_P55L52_CHG] THEN
        ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(0 = n)`];
        ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN EXPAND_TAC "A" THEN REWRITE_TAC[NS_P55L52_CU_SLICE];
        REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
          check (fun th -> ns_p55l52_has_const "ns_p55l52_sig" (concl th) &&
                           ns_p55l52_has_const "ns_p55l52_lo" (concl th) &&
                           is_forall (concl th))) THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          ns_p55l52_has_const "ns_pX" (concl th) && is_forall (concl th))) THEN
        REWRITE_TAC[NS_P55L52_CHG] THEN SIMP_TAC[];
        ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN
         `(\x. sum(0..n) (\i. ns_pv ((U0s:num->real^2->real^1) i) x eta *
                              ns_pv (U0s (n - i)) x eta) - x * ns_pv (PR0:real^2->real^1) x eta) =
          (\x. ns_pv (g5:real^2->real^1) x eta)` SUBST1_TAC THENL
         [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
        MATCH_MP_TAC NS_P55L52_CONT_PV THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        SUBGOAL_THEN `sum(0..n) (\i. ns_pv ((U0s:num->real^2->real^1) i) x eta *
                                     ns_pv (U0s (n - i)) x eta) = &0` SUBST1_TAC THENL
         [MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
          REWRITE_TAC[] THEN
          SUBGOAL_THEN `ns_pv ((U0s:num->real^2->real^1) i) x eta = &0` SUBST1_TAC THENL
           [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
          ALL_TAC] THEN
        SUBGOAL_THEN `ns_pv (PR0:real^2->real^1) x eta = &0` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
          check (fun th -> ns_p55l52_has_const "ns_p55l52_sig" (concl th) &&
                           ns_p55l52_has_const "ns_p55l52_lo" (concl th) &&
                           is_forall (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN
        MATCH_MP_TAC NS_P55L52_CONT_PV THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
        DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
        ASM_REAL_ARITH_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN
     `real_integral (real_interval[&0,Y])
        (\x. sum(0..n) (\i. ns_pv ((U0s:num->real^2->real^1) i) x eta *
                            ns_pv (U0s (n - i)) x eta) - x * ns_pv (PR0:real^2->real^1) x eta) =
      Y * ns_avg (g5:real^2->real^1) Y eta` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`V:real^2->bool`; `g5:real^2->real^1`; `Y:real`; `eta:real`]
        NS_P55L52_DAT_VALUE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUM_3] THEN
    SUBGOAL_THEN
     `!j. j = 1 \/ j = 2 \/ j = 3
          ==> real_integral (real_interval[ns_p55l52_lo p1 p2 j,ns_p55l52_hi p1 p2 j])
                (\x. ns_p55l52_bmp (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j) x *
                     &2 * x * ns_pv (Fp:real^2->real^1) x eta) =
              ns_p55l52_sig cpatch eta * ns_p55l52_ME lam p1 p2$3$j`
    (fun th -> REWRITE_TAC[REWRITE_RULE[] (SPEC `1` th); REWRITE_RULE[] (SPEC `2` th);
                           REWRITE_RULE[] (SPEC `3` th)]) THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_P55L52_ME_ENTRIES] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
        check (fun th -> ns_p55l52_has_const "ns_p55l52_sig" (concl th) &&
                         ns_p55l52_has_const "ns_p55l52_lo" (concl th) &&
                         is_forall (concl th))) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "B" THEN REWRITE_TAC[NS_P55L52_CE_SLICE] THEN
    UNDISCH_TAC `&0 < ns_p55l52_sig cpatch eta` THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq (concl th) && rand(concl th) =
      `(Y * ns_avg (g5:real^2->real^1) Y eta) / ns_p55l52_sig cpatch eta`)) THEN
    SPEC_TAC(`ns_p55l52_sig cpatch eta`,`sg:real`) THEN GEN_TAC THEN
    CONV_TAC REAL_FIELD]);;

(* ========================================================================= *)
(* Fragment f12: locality.  Sequences of profiles agreeing on [0, c) give the  *)
(* same sources (5.5), (5.6) and residuals (5.9) on (0, c).                   *)
(* ========================================================================= *)

let NS_P55L52_LOCAL_ZB = prove
 (`!O (f:real^2->real^1) g w h b.
     open O /\ (!y. y IN O ==> f y = g y) /\ w IN O
     ==> ns_Tb h b f w = ns_Tb h b g w /\ ns_Zb h b f w = ns_Zb h b g w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. partial_derivative j (f:real^2->real^1) w = partial_derivative j g w`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `O:real^2->bool` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_Zb; ns_Tb] THEN ASM_SIMP_TAC[]]);;

let NS_P55L52_LOCAL_OPS = prove
 (`!O (f:real^2->real^1) g w h b i.
     open O /\ (!y. y IN O ==> f y = g y) /\ w IN O
     ==> drop(f w) = drop(g w) /\
         partial_derivative i f w = partial_derivative i g w /\
         partial_derivative 1 (partial_derivative 1 f) w =
         partial_derivative 1 (partial_derivative 1 g) w /\
         ns_Tb h b f w = ns_Tb h b g w /\ ns_Zb h b f w = ns_Zb h b g w /\
         ns_p55_Z2 h b f w = ns_p55_Z2 h b g w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN ASM_MESON_TAC[];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `O:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[NS_P55L52_LOCAL_ZB];
    ASM_MESON_TAC[NS_P55L52_LOCAL_ZB];
    REWRITE_TAC[ns_p55_Z2] THEN
    MP_TAC(ISPECL [`O:real^2->bool`; `\y:real^2. lift(ns_Zb h b (f:real^2->real^1) y)`;
                   `\y:real^2. lift(ns_Zb h b (g:real^2->real^1) y)`; `w:real^2`; `h:real`;
                   `b - (&1 / &2 - h)`] NS_P55L52_LOCAL_ZB) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
      ASM_MESON_TAC[NS_P55L52_LOCAL_ZB];
      SIMP_TAC[]]]);;

(* Agreement on a closed-open X-range [0, c).                                *)
let ns_p55l52_agree = new_definition
 `ns_p55l52_agree c (f:real^2->real^1) (g:real^2->real^1) <=>
    !X e. &0 <= X /\ X < c /\ abs e < &1 ==> f(vector[X;e]) = g(vector[X;e])`;;

let NS_P55L52_AGREE_OPEN = prove
 (`!c (f:real^2->real^1) g.
     ns_p55l52_agree c f g
     ==> !y. y IN {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1} ==> f y = g y`,
  REWRITE_TAC[ns_p55l52_agree; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM NS_P55L52_VEC2_ETA] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_P55L52_OPEN_POS = prove
 (`!c. open {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}`,
  GEN_TAC THEN REWRITE_TAC[NS_P55L52_OPEN_SB]);;

(* Radial averages only see [0, x].                                          *)
let NS_P55L52_LOCAL_AVG = prove
 (`!c (U:real^2->real^1) U' x eta.
     ns_p55l52_agree c U U' /\ &0 < x /\ x < c /\ abs eta < &1
     ==> ns_avg U x eta = ns_avg U' x eta /\
         ns_avg_eta U x eta = ns_avg_eta U' x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_avg] THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
    X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL; ns_pv] THEN STRIP_TAC THEN
    UNDISCH_TAC `ns_p55l52_agree c (U:real^2->real^1) U'` THEN
    REWRITE_TAC[ns_p55l52_agree] THEN DISCH_THEN(MP_TAC o SPECL [`s * x:real`; `eta:real`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `x:real` THEN ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      SIMP_TAC[]];
    REWRITE_TAC[ns_avg_eta] THEN MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN
    EXISTS_TAC `{&0}` THEN REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING] THEN
    X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_peta] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}` THEN
    REWRITE_TAC[NS_P55L52_OPEN_POS] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `x:real` THEN ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(MATCH_MP NS_P55L52_AGREE_OPEN (ASSUME
        `ns_p55l52_agree c (U:real^2->real^1) U'`)) THEN ASM_REWRITE_TAC[]]]);;

let NS_P55L52_LOCAL_V0X = prove
 (`!c h i (U:real^2->real^1) U'.
     ns_p55l52_agree c U U'
     ==> !w. w IN {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}
             ==> ns_p55_V0Xm h i U w = ns_p55_V0Xm h i U' w /\
                 ns_p55_Vm h i U w = ns_p55_Vm h i U' w`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME `(w:real^2) IN
    {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}`) o MATCH_MP NS_P55L52_AGREE_OPEN) THEN
  UNDISCH_TAC `(w:real^2) IN {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `U:real^2->real^1`; `U':real^2->real^1`; `(w:real^2)$1`;
                `(w:real^2)$2`] NS_P55L52_LOCAL_AVG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55_V0Xm; ns_p55_Vm; ns_p55_V0X; NS_P55L52_PV_W] THEN
  ASM_REWRITE_TAC[]);;

(* Agreement of the omega_k sources on (0, c).                                 *)
let NS_P55L52_LOCAL_OMEGA = prove
 (`!c h (Us:num->real^2->real^1) Us' k w.
     (!i. i <= k ==> ns_p55l52_agree c (Us i) (Us' i)) /\
     w IN {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}
     ==> ns_p55_omega h Us k (w$1) (w$2) = ns_p55_omega h Us' k (w$1) (w$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L52_OPEN_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= k
        ==> (!y. y IN {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1} ==> (Us:num->real^2->real^1) i y = Us' i y) /\
            (!y. y IN {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1} ==> ns_p55_V0Xm h i (Us i) y = ns_p55_V0Xm h i (Us' i) y) /\
            (!y. y IN {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1} ==> ns_p55_Vm h i (Us i) y = ns_p55_Vm h i (Us' i) y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP NS_P55L52_LOCAL_V0X
      (ASSUME `ns_p55l52_agree c ((Us:num->real^2->real^1) i) (Us' i)`)) THEN
    MP_TAC(MATCH_MP NS_P55L52_AGREE_OPEN
      (ASSUME `ns_p55l52_agree c ((Us:num->real^2->real^1) i) (Us' i)`)) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55_omega; NS_P55L52_VEC2_ETA; NS_P55L52_V0X_W; NS_P55L52_PXX_W;
              NS_P55L52_PX_W; NS_P55L52_PV_W] THEN
  SUBGOAL_THEN
   `!i. i <= k
        ==> drop((Us:num->real^2->real^1) i w) = drop(Us' i w) /\
            drop(ns_p55_V0Xm h i (Us i) w) = drop(ns_p55_V0Xm h i (Us' i) w) /\
            partial_derivative 1 (ns_p55_Vm h i (Us i)) w =
            partial_derivative 1 (ns_p55_Vm h i (Us' i)) w /\
            partial_derivative 1 (partial_derivative 1 (ns_p55_Vm h i (Us i))) w =
            partial_derivative 1 (partial_derivative 1 (ns_p55_Vm h i (Us' i))) w /\
            (!b. ns_Tb h b (ns_p55_V0Xm h i (Us i)) w = ns_Tb h b (ns_p55_V0Xm h i (Us' i)) w /\
                 ns_Zb h b (ns_p55_V0Xm h i (Us i)) w = ns_Zb h b (ns_p55_V0Xm h i (Us' i)) w /\
                 ns_p55_Z2 h b (ns_p55_V0Xm h i (Us i)) w =
                 ns_p55_Z2 h b (ns_p55_V0Xm h i (Us' i)) w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[];
      MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN ASM_MESON_TAC[];
      MP_TAC(ISPECL [`{w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}`; `ns_p55_Vm h i ((Us:num->real^2->real^1) i)`;
                     `ns_p55_Vm h i ((Us':num->real^2->real^1) i)`; `w:real^2`;
                     `h:real`; `&0`; `1`] NS_P55L52_LOCAL_OPS) THEN
      ASM_SIMP_TAC[];
      GEN_TAC THEN
      MP_TAC(ISPECL [`{w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}`; `ns_p55_V0Xm h i ((Us:num->real^2->real^1) i)`;
                     `ns_p55_V0Xm h i ((Us':num->real^2->real^1) i)`; `w:real^2`;
                     `h:real`; `b:real`; `1`] NS_P55L52_LOCAL_OPS) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LE_REFL; ARITH_RULE `k - 1 <= k`] THEN
  MATCH_MP_TAC(REAL_ARITH `s = s' ==> a + s - b - c = a + s' - b - c`) THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(i:num) <= k /\ k - i <= k` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* The atoms of one profile agree on (0, c) x (-1,1).                           *)
let NS_P55L52_LOCAL_ATOMS = prove
 (`!c (f:real^2->real^1) g w h.
     ns_p55l52_agree c f g /\ w IN {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}
     ==> drop(f w) = drop(g w) /\
         (!i. partial_derivative i f w = partial_derivative i g w) /\
         partial_derivative 1 (partial_derivative 1 f) w =
         partial_derivative 1 (partial_derivative 1 g) w /\
         (!b. ns_Tb h b f w = ns_Tb h b g w /\ ns_Zb h b f w = ns_Zb h b g w /\
              ns_p55_Z2 h b f w = ns_p55_Z2 h b g w) /\
         (!i. ns_p55_V0Xm h i f w = ns_p55_V0Xm h i g w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP NS_P55L52_AGREE_OPEN (ASSUME `ns_p55l52_agree c (f:real^2->real^1) g`)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`{w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}`;
                 `f:real^2->real^1`; `g:real^2->real^1`; `w:real^2`; `h:real`]
    NS_P55L52_LOCAL_OPS) THEN
  ASM_REWRITE_TAC[NS_P55L52_OPEN_POS] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[NS_P55L52_LOCAL_V0X]);;

let NS_P55L52_LOCAL_PRHS = prove
 (`!c h n (Fs:num->real^2->real^1) Fs' (Us:num->real^2->real^1) Us' w.
     (!i. i <= n ==> ns_p55l52_agree c (Fs i) (Fs' i)) /\
     (!i. i < n ==> ns_p55l52_agree c (Us i) (Us' i)) /\
     w IN {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}
     ==> ns_p55_prhs h Fs Us n (w$1) (w$2) = ns_p55_prhs h Fs' Us' n (w$1) (w$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55_prhs; NS_P55L52_PV_W] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN BINOP_TAC THEN AP_TERM_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl) o
        check (fun th -> ns_p55l52_has_const "<=" (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];
      FIRST_ASSUM(MP_TAC o SPEC `n - i:num` o check (is_forall o concl) o
        check (fun th -> ns_p55l52_has_const "<=" (concl th))) THEN
      ANTS_TAC THENL [ARITH_TAC; ALL_TAC]] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NS_P55L52_AGREE_OPEN) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_P55L52_LOCAL_OMEGA THEN EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `~(n = 0)` THEN UNDISCH_TAC `i <= n - 1` THEN ARITH_TAC]);;

let NS_P55L52_LOCAL_RTH = prove
 (`!c h n (Fs:num->real^2->real^1) Fs' (Us:num->real^2->real^1) Us' w.
     (!i. i <= n ==> ns_p55l52_agree c (Fs i) (Fs' i) /\ ns_p55l52_agree c (Us i) (Us' i)) /\
     w IN {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}
     ==> ns_p55_rth h Fs Us n (w$1) (w$2) = ns_p55_rth h Fs' Us' n (w$1) (w$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i <= n
        ==> (drop((Fs:num->real^2->real^1) i w) = drop(Fs' i w) /\
             (!j. partial_derivative j (Fs i) w = partial_derivative j (Fs' i) w) /\
             partial_derivative 1 (partial_derivative 1 (Fs i)) w =
             partial_derivative 1 (partial_derivative 1 (Fs' i)) w /\
             (!b. ns_Tb h b (Fs i) w = ns_Tb h b (Fs' i) w /\
                  ns_Zb h b (Fs i) w = ns_Zb h b (Fs' i) w /\
                  ns_p55_Z2 h b (Fs i) w = ns_p55_Z2 h b (Fs' i) w)) /\
            (drop((Us:num->real^2->real^1) i w) = drop(Us' i w) /\
             (!j. ns_p55_V0Xm h j (Us i) w = ns_p55_V0Xm h j (Us' i) w))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:real`; `(Fs:num->real^2->real^1) i`; `(Fs':num->real^2->real^1) i`;
                     `w:real^2`; `h:real`] NS_P55L52_LOCAL_ATOMS) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`c:real`; `(Us:num->real^2->real^1) i`; `(Us':num->real^2->real^1) i`;
                     `w:real^2`; `h:real`] NS_P55L52_LOCAL_ATOMS) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55_rth; NS_P55L52_VEC2_ETA; NS_P55L52_V0X_W; NS_P55L52_PXX_W;
              NS_P55L52_PX_W; NS_P55L52_PV_W] THEN
  ASM_SIMP_TAC[LE_REFL; ARITH_RULE `n - 1 <= n`] THEN
  MATCH_MP_TAC(REAL_ARITH `s = s' ==> a + s - b - c = a + s' - b - c`) THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(i:num) <= n /\ n - i <= n` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let NS_P55L52_LOCAL_RZ = prove
 (`!c h n (Us:num->real^2->real^1) Us' (Ps:num->real^2->real^1) Ps' w.
     (!i. i <= n ==> ns_p55l52_agree c (Us i) (Us' i)) /\
     ns_p55l52_agree c (Ps n) (Ps' n) /\
     w IN {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}
     ==> ns_p55_rz h Us Ps n (w$1) (w$2) = ns_p55_rz h Us' Ps' n (w$1) (w$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i <= n
        ==> drop((Us:num->real^2->real^1) i w) = drop(Us' i w) /\
            (!j. partial_derivative j (Us i) w = partial_derivative j (Us' i) w) /\
            partial_derivative 1 (partial_derivative 1 (Us i)) w =
            partial_derivative 1 (partial_derivative 1 (Us' i)) w /\
            (!b. ns_Tb h b (Us i) w = ns_Tb h b (Us' i) w /\
                 ns_Zb h b (Us i) w = ns_Zb h b (Us' i) w /\
                 ns_p55_Z2 h b (Us i) w = ns_p55_Z2 h b (Us' i) w) /\
            (!j. ns_p55_V0Xm h j (Us i) w = ns_p55_V0Xm h j (Us' i) w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:real`; `(Us:num->real^2->real^1) i`; `(Us':num->real^2->real^1) i`;
                   `w:real^2`; `h:real`] NS_P55L52_LOCAL_ATOMS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:real`; `(Ps:num->real^2->real^1) n`; `(Ps':num->real^2->real^1) n`;
                 `w:real^2`; `h:real`] NS_P55L52_LOCAL_ATOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55_rz; NS_P55L52_VEC2_ETA; NS_P55L52_V0X_W; NS_P55L52_PXX_W;
              NS_P55L52_PX_W; NS_P55L52_PV_W] THEN
  ASM_SIMP_TAC[LE_REFL; ARITH_RULE `n - 1 <= n`] THEN
  MATCH_MP_TAC(REAL_ARITH `s = s' ==> a + s + p - b - c = a + s' + p - b - c`) THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(i:num) <= n /\ n - i <= n` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Fragment f13: agreement with the inner solution on [0, Xkeep], exterior    *)
(* vanishing of the constructed profiles, and the pressure (Steps 1 and 3).   *)
(* ========================================================================= *)

(* Near the axis the corrected cut profile is the inner one.                   *)
let NS_P55L52_COR_INNER = prove
 (`!(G:real^2->real^1) (C:num->real^2->real^1) m Xk Xc p1 p2 X e.
     Xk < Xc /\ Xc < p1 /\ p1 < p2 /\ X <= Xk
     ==> ns_p55l52_cor (ns_p55l52_cut Xk Xc G) C m (ns_p55l52_lo p1 p2)
                       (ns_p55l52_hi p1 p2) (vector[X;e]) = G (vector[X;e])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l52_cor; ns_p55l52_cut; VECTOR_2; LIFT_DROP] THEN
  ASM_SIMP_TAC[NS_P55L52_KAP_1; REAL_MUL_LID] THEN
  SUBGOAL_THEN `sum(1..m) (\j. drop((C:num->real^2->real^1) j (vector[X;e])) *
                               ns_p55l52_bmp (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j) X) =
                &0` SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p1:real`; `p2:real`; `j:num`] NS_P55L52_LOHI) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ns_p55l52_bmp (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j) X = &0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NS_P55L52_BMP_0 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ADD_RID; LIFT_DROP]]);;

(* Beyond the patch the corrected cut profile vanishes.                        *)
let NS_P55L52_COR_EXT = prove
 (`!(G:real^2->real^1) (C:num->real^2->real^1) m Xk Xc p1 p2 X e.
     Xk < Xc /\ Xc < p1 /\ p1 < p2 /\ m <= 3 /\ p2 <= X
     ==> ns_pv (ns_p55l52_cor (ns_p55l52_cut Xk Xc G) C m (ns_p55l52_lo p1 p2)
                              (ns_p55l52_hi p1 p2)) X e = &0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_pv; ns_p55l52_cor; ns_p55l52_cut; VECTOR_2; LIFT_DROP] THEN
  SUBGOAL_THEN `ns_p55l52_kap Xk Xc X = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_P55L52_KAP_0 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID] THEN
  MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p1:real`; `p2:real`; `j:num`] NS_P55L52_LOHI) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_p55l52_hi p1 p2 j < p2` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55l52_bmp (ns_p55l52_lo p1 p2 j) (ns_p55l52_hi p1 p2 j) X = &0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_P55L52_BMP_0 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* Vanishing total moment and compact support give A_X(U) = d_eta A_X(U) = 0    *)
(* beyond the support, hence V_n / X = 0 there ((5.18) and Step 3).            *)
let NS_P55L52_AVG_EXT = prove
 (`!d (G:real^2->real^1) p X eta.
     &0 < d /\ smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} G /\
     &0 < p /\ p <= X /\ abs eta < &1 /\
     (!x e. p <= x /\ abs e < &1 ==> ns_pv G x e = &0) /\
     (!e. abs e < &1 ==> real_integral {x | &0 <= x} (\x. ns_pv G x e) = &0)
     ==> ns_avg G X eta = &0 /\ ns_avg_eta G X eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `V = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  MP_TAC(SPEC `d:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!e x. abs e < &1 /\ &0 <= x ==> vector[x;e]:real^2 IN V` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. abs e < &1
                    ==> real_integral (real_interval[&0,X]) (\x. ns_pv (G:real^2->real^1) x e) =
                        &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\x. ns_pv (G:real^2->real^1) x e`; `X:real`] NS_P55L52_HALFLINE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_P55L52_CONT_PV THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_MESON_TAC[];
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `G:real^2->real^1`] NS_MOM_SMOOTH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NS_P55L52_STAR]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `vector[X;eta]:real^2` o last o CONJUNCTS) THEN
  REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN `X * ns_avg (G:real^2->real^1) X eta = &0 /\
                X * ns_avg_eta (G:real^2->real^1) X eta = &0` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `G:real^2->real^1`; `0`; `X:real`; `eta:real`;
                   `&1 - abs eta`] NS_P55L52_WMOM_ETA_ZERO) THEN
    REWRITE_TAC[real_pow; REAL_MUL_LID; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GSYM NS_P55L52_STAR] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ENTIRE] THEN
  SUBGOAL_THEN `~(X = &0)` (fun th -> REWRITE_TAC[th]) THEN ASM_REAL_ARITH_TAC);;

(* The pressure X A_X(prhs) is the integral of prhs from the axis.             *)
let NS_P55L52_PRES_INT = prove
 (`!h n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) V X e.
     open V /\ NS_P55L52_STAR V /\ smooth_map_on V (ns_p55l52_prm h n Fs Us) /\
     vector[X;e] IN V /\ &0 <= X
     ==> ns_pv (ns_p55l52_pres h n Fs Us) X e =
         real_integral (real_interval[&0,X]) (\x. ns_p55_prhs h Fs Us n x e)`,
  REWRITE_TAC[NS_P55L52_STAR] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `ns_p55l52_prm h n (Fs:num->real^2->real^1) Us`]
    NS_MOM_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `vector[X;e]:real^2` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_pv; ns_p55l52_pres; ns_p55l52_prm; LIFT_DROP; VECTOR_2] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* The constructed pressure agrees with the inner one on [0, Xm].               *)
let NS_P55L52_PN_AGREE = prove
 (`!h n (Fs':num->real^2->real^1) (Us':num->real^2->real^1) (Fi:num->real^2->real^1)
    (Ui:num->real^2->real^1) (Pin:num->real^2->real^1) V W Xm c2 d X e.
     open V /\ NS_P55L52_STAR V /\ smooth_map_on V (ns_p55l52_prm h n Fs' Us') /\
     &0 < d /\ {w:real^2 | --d < w$1 /\ abs(w$2) < &1} SUBSET V /\
     (!i. i <= n ==> ns_p55l52_agree Xm (Fs' i) (Fi i)) /\
     (!i. i < n ==> ns_p55l52_agree Xm (Us' i) (Ui i)) /\
     Xm <= c2 /\ open W /\
     {w:real^2 | &0 <= w$1 /\ w$1 <= c2 /\ abs(w$2) < &1} SUBSET W /\
     smooth_map_on W (Pin n) /\
     (!X e. &0 <= X /\ X <= c2 /\ abs e < &1
            ==> ns_pX (Pin n) X e = ns_p55_prhs h Fi Ui n X e) /\
     (!e. abs e < &1 ==> ns_pv (Pin n) (&0) e = &0) /\
     &0 <= X /\ X <= Xm /\ abs e < &1
     ==> ns_pv (ns_p55l52_pres h n Fs' Us') X e = ns_pv (Pin n) X e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[X;e]:real^2 IN V` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET]
      (ASSUME `{w:real^2 | --d < w$1 /\ abs(w$2) < &1} SUBSET V`)) THEN
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Fs':num->real^2->real^1`; `Us':num->real^2->real^1`;
                 `V:real^2->bool`; `X:real`; `e:real`] NS_P55L52_PRES_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,X]) (\x. ns_p55_prhs h (Fs':num->real^2->real^1) Us' n x e) =
    real_integral (real_interval[&0,X]) (\x. ns_pX ((Pin:num->real^2->real^1) n) x e)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0, X}` THEN
    SIMP_TAC[REAL_NEGLIGIBLE_FINITE; FINITE_INSERT; FINITE_EMPTY] THEN
    X_GEN_TAC `x:real` THEN
    REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; IN_REAL_INTERVAL; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < x /\ x < X` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`Xm:real`; `h:real`; `n:num`; `Fs':num->real^2->real^1`;
                   `Fi:num->real^2->real^1`; `Us':num->real^2->real^1`;
                   `Ui:num->real^2->real^1`; `vector[x;e]:real^2`] NS_P55L52_LOCAL_PRHS) THEN
    ASM_REWRITE_TAC[VECTOR_2; IN_ELIM_THM] THEN ANTS_TAC THENL
     [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. ns_pv ((Pin:num->real^2->real^1) n) x e`;
                 `\x. ns_pX ((Pin:num->real^2->real^1) n) x e`; `&0`; `X:real`]
    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NS_P55L52_PV_HAS_DERIV_X THEN
    MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET]
      (ASSUME `{w:real^2 | &0 <= w$1 /\ w$1 <= c2 /\ abs(w$2) < &1} SUBSET W`)) THEN
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

(* The constructed pressure vanishes beyond the support of its source once    *)
(* the third moment vanishes (Step 3).                                          *)
let NS_P55L52_PRES_EXT = prove
 (`!h n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) V X e Y0.
     open V /\ NS_P55L52_STAR V /\ smooth_map_on V (ns_p55l52_prm h n Fs Us) /\
     (!x. &0 <= x ==> vector[x;e]:real^2 IN V) /\ &0 <= Y0 /\ Y0 <= X /\
     (!x. Y0 <= x ==> ns_p55_prhs h Fs Us n x e = &0) /\
     real_integral {x | &0 <= x} (\x. ns_pX (ns_p55l52_pres h n Fs Us) x e) = &0
     ==> ns_pv (ns_p55l52_pres h n Fs Us) X e = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                 `V:real^2->bool`; `X:real`; `e:real`] NS_P55L52_PRES_INT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`\x. ns_p55_prhs h (Fs:num->real^2->real^1) Us n x e`; `X:real`]
    NS_P55L52_HALFLINE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MP_TAC(ISPECL [`V:real^2->bool`; `ns_p55l52_prm h n (Fs:num->real^2->real^1) Us`;
                     `e:real`; `real_interval[&0,X]`] NS_P55L52_CONT_PV) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[ns_pv; ns_p55l52_prm; LIFT_DROP; VECTOR_2]];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `real_integral {x | &0 <= x}
                (\x. ns_pX (ns_p55l52_pres h n (Fs:num->real^2->real^1) Us) x e)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC NS_P55L52_PRES_PX THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_SIMP_TAC[]);;

(* The corrected order-n source vanishes beyond Xv.                           *)
let NS_P55L52_PRN_EXT = prove
 (`!h lam Xv cpatch p1 p2 (Fp:real^2->real^1) (U:real^2->real^1)
    Xk Xc c2 Y d n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) Fin Uin x eta.
     ns_p55l52_ctx h lam Xv cpatch p1 p2 Fp U Xk Xc c2 Y d n Fs Us Fin Uin /\
     Xv < x /\ abs eta < &1
     ==> ns_p55_prhs h
           (ns_p55l52_chg n (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Fs)
           (ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Us)
           n x eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55L52_PR0_EXT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_p55l52_ctx] o
              check (fun th -> ns_p55l52_has_const "ns_p55l52_ctx" (concl th))) THEN
  MP_TAC(ISPECL [`h:real`; `n:num`;
                 `ns_p55l52_chg n (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                                (Fs:num->real^2->real^1)`;
                 `ns_p55l52_chg n (ns_p55l52_cut Xk Xc Fin) (Fs:num->real^2->real^1)`;
                 `ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)
                                (Us:num->real^2->real^1)`;
                 `Us:num->real^2->real^1`; `Fp:real^2->real^1`; `x:real`; `eta:real`]
    NS_P55L52_PRHS_CHANGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_P55L52_CHG] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(0 = n)`; ARITH_RULE `i < n ==> ~(i = n:num)`];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[NS_P55L52_CHG] THEN
  SUBGOAL_THEN `ns_pv (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) x eta = &0 /\
                ns_pv (ns_p55l52_cut Xk Xc (Fin:real^2->real^1)) x eta = &0`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ns_p55l52_FN] THEN MATCH_MP_TAC NS_P55L52_COR_EXT THEN
      REWRITE_TAC[ARITH_RULE `3 <= 3`] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[NS_P55L52_CUT_PV] THEN
      SUBGOAL_THEN `ns_p55l52_kap Xk Xc x = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC NS_P55L52_KAP_0 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    REAL_ARITH_TAC]);;

(* The constructed pressure vanishes beyond Xv.                               *)
let NS_P55L52_PN_EXT = prove
 (`!h lam Xv cpatch p1 p2 (Fp:real^2->real^1) (U:real^2->real^1)
    Xk Xc c2 Y d n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) Fin Uin X eta.
     ns_p55l52_ctx h lam Xv cpatch p1 p2 Fp U Xk Xc c2 Y d n Fs Us Fin Uin /\
     Xv < X /\ abs eta < &1
     ==> ns_pv (ns_p55l52_PN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) X eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_CTX_SMOOTH) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Xv:real`; `cpatch:real`; `p1:real`; `p2:real`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `Xk:real`; `Xc:real`; `c2:real`;
                 `Y:real`; `d:real`; `n:num`; `Fs:num->real^2->real^1`;
                 `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`;
                 `Fin:real^2->real^1`; `Uin:real^2->real^1`; `eta:real`] NS_P55L52_MOM_E) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_p55l52_ctx] o
              check (fun th -> ns_p55l52_has_const "ns_p55l52_ctx" (concl th))) THEN
  MP_TAC(SPEC `d:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55l52_PN] THEN MATCH_MP_TAC NS_P55L52_PRES_EXT THEN
  MAP_EVERY EXISTS_TAC [`{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`; `X:real`] THEN
  ASM_REWRITE_TAC[GSYM ns_p55l52_PN] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_PRN_EXT THEN
    MAP_EVERY EXISTS_TAC [`Xv:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                          `c2:real`; `d:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    UNDISCH_TAC `ns_p55_mom3 (ns_p55l52_chg n
       (ns_p55l52_PN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) (Ps:num->real^2->real^1))
       n eta = &0` THEN
    REWRITE_TAC[ns_p55_mom3; NS_P55L52_CHG; ns_p55l52_PN]]);;

(* Beyond the patch: Fn = Un = 0, A_X(Un) = 0 and V_n / X = 0 ((5.18)).      *)
let NS_P55L52_UN_EXT = prove
 (`!h lam Xv cpatch p1 p2 (Fp:real^2->real^1) (U:real^2->real^1)
    Xk Xc c2 Y d n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) Fin Uin X eta.
     ns_p55l52_ctx h lam Xv cpatch p1 p2 Fp U Xk Xc c2 Y d n Fs Us Fin Uin /\
     p2 <= X /\ abs eta < &1
     ==> ns_pv (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) X eta = &0 /\
         ns_pv (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) X eta = &0 /\
         ns_avg (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) X eta = &0 /\
         ns_p55_V0X h n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) X eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_CTX_SMOOTH) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_p55l52_ctx] o
              check (fun th -> ns_p55l52_has_const "ns_p55l52_ctx" (concl th))) THEN
  SUBGOAL_THEN
   `!x e. p2 <= x /\ abs e < &1
          ==> ns_pv (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) x e = &0 /\
              ns_pv (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) x e = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l52_FN; ns_p55l52_UN] THEN
    MATCH_MP_TAC NS_P55L52_COR_EXT THEN REWRITE_TAC[ARITH] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`d:real`; `ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin`;
                 `p2:real`; `X:real`; `eta:real`] NS_P55L52_AVG_EXT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[];
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:real`; `lam:real`; `Xv:real`; `cpatch:real`; `p1:real`; `p2:real`;
                     `Fp:real^2->real^1`; `U:real^2->real^1`; `Xk:real`; `Xc:real`;
                     `c2:real`; `Y:real`; `d:real`; `n:num`; `Fs:num->real^2->real^1`;
                     `Us:num->real^2->real^1`; `Fin:real^2->real^1`; `Uin:real^2->real^1`;
                     `e:real`] NS_P55L52_MOM_U) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[ns_p55_mom1; NS_P55L52_CHG]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ns_p55_V0X] THEN REAL_ARITH_TAC);;

(* Axis traces of the construction.                                           *)
let NS_P55L52_CONSTR_AXIS = prove
 (`!h lam cpatch p1 p2 Xk Xc Y n (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Fin:real^2->real^1) (Uin:real^2->real^1) eta.
     &0 <= Xk /\ Xk < Xc /\ Xc < p1 /\ p1 < p2 /\
     ns_pv Fin (&0) eta = &0 /\ ns_pv Uin (&0) eta = &0
     ==> ns_pv (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) (&0) eta = &0 /\
         ns_pv (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) (&0) eta = &0 /\
         ns_pv (ns_p55l52_PN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) (&0) eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_p55l52_FN; ns_pv] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) NS_P55L52_COR_INNER
                              (rand(lhand w))));
    REWRITE_TAC[ns_p55l52_UN; ns_pv] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) NS_P55L52_COR_INNER
                              (rand(lhand w))));
    REWRITE_TAC[ns_p55l52_PN; ns_pv; ns_p55l52_pres; VECTOR_2; LIFT_DROP; REAL_MUL_LZERO]] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_pv]) THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f14: the uniformity hypotheses on the inner hierarchy, the fixed *)
(* radii, the order-n hypothesis bundle and the constructed profiles.        *)
(* ========================================================================= *)

(* Uniformity of the inner hierarchy (statement problems I1, I2): for n >= 1 *)
(* Fi n, Ui n are smooth on a uniform strip -d < X < a^2 and all their      *)
(* derivatives are bounded on 0 <= X < a^2, |eta| < 1 (paper Lemma 5.1:     *)
(* bounded holomorphic extension uniformly in xi; Lean Regular: joint       *)
(* smoothness on (-R, R) x U).                                              *)
let ns_p55l52_unif = new_definition
 `ns_p55l52_unif a (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) <=>
    !n. 1 <= n
        ==> (?d. &0 < d /\
                 smooth_map_on {w:real^2 | --d < w$1 /\ w$1 < a pow 2 /\ abs(w$2) < &1} (Fi n) /\
                 smooth_map_on {w:real^2 | --d < w$1 /\ w$1 < a pow 2 /\ abs(w$2) < &1} (Ui n)) /\
            (!l. ALL (\i. 1 <= i /\ i <= 2) l
                 ==> ?M. !w. &0 <= w$1 /\ w$1 < a pow 2 /\ abs(w$2) < &1
                             ==> norm(iterated_partial l (Fi n) w) <= M /\
                                 norm(iterated_partial l (Ui n) w) <= M)`;;

(* The fixed radii: Xm < Xkeep < Xcut at the quarter points of (Xa, c0),     *)
(* c0 = min(a^2, p1), and Xp the midpoint of (Xv, Xb).                       *)
let ns_p55l52_rXm = new_definition
 `ns_p55l52_rXm Xa a p1 = Xa + (min (a pow 2) p1 - Xa) / &4`;;

let ns_p55l52_rXk = new_definition
 `ns_p55l52_rXk Xa a p1 = Xa + (min (a pow 2) p1 - Xa) / &2`;;

let ns_p55l52_rXc = new_definition
 `ns_p55l52_rXc Xa a p1 = Xa + &3 * (min (a pow 2) p1 - Xa) / &4`;;

let ns_p55l52_rXp = new_definition
 `ns_p55l52_rXp Xv Xb = (Xv + Xb) / &2`;;

let NS_P55L52_RADII = prove
 (`!Xa a p1 p2 Xv Xb.
     Xa < a pow 2 /\ Xa < p1 /\ p1 < p2 /\ p2 < Xv /\ Xv < Xb
     ==> Xa < ns_p55l52_rXm Xa a p1 /\
         ns_p55l52_rXm Xa a p1 < ns_p55l52_rXk Xa a p1 /\
         ns_p55l52_rXk Xa a p1 < ns_p55l52_rXc Xa a p1 /\
         ns_p55l52_rXc Xa a p1 < a pow 2 /\ ns_p55l52_rXc Xa a p1 < p1 /\
         Xv < ns_p55l52_rXp Xv Xb /\ ns_p55l52_rXp Xv Xb < Xb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55l52_rXm; ns_p55l52_rXk; ns_p55l52_rXc; ns_p55l52_rXp] THEN
  SUBGOAL_THEN `Xa < min (a pow 2) p1 /\ min (a pow 2) p1 <= a pow 2 /\
                min (a pow 2) p1 <= p1` MP_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`min (a pow 2) p1`,`c0:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REAL_ARITH_TAC);;

(* The hypothesis bundle of one order-n step (lower orders 1..n-1 final).   *)
let ns_p55l52_H = new_definition
 `ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
     (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
     (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
     n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) <=>
   ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
   ns_p55_terminal h Xa Xb cinf Fp U Pi /\
   Fi 0 = Fp /\ Ui 0 = U /\ Pin 0 = Pi /\ ns_p55_inner h Xa Xan a Fi Ui Pin /\
   ns_p55l52_unif a Fi Ui /\
   1 <= n /\ Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
   (!j. 1 <= j /\ j < n
        ==> ns_p55_final h p2 (ns_p55l52_rXm Xa a p1) (ns_p55l52_rXp Xv Xb) Fi Ui Pin
                         Fs Us Ps j)`;;

(* The constructed order-n profiles at the fixed radii.                      *)
let ns_p55l52_oF = new_definition
 `ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n (Fs:num->real^2->real^1)
               (Us:num->real^2->real^1) (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) =
    ns_p55l52_FN h lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1) (ns_p55l52_rXc Xa a p1)
                 (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n)`;;

let ns_p55l52_oU = new_definition
 `ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n (Fs:num->real^2->real^1)
               (Us:num->real^2->real^1) (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) =
    ns_p55l52_UN lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1) (ns_p55l52_rXc Xa a p1)
                 (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n)`;;

let ns_p55l52_oP = new_definition
 `ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n (Fs:num->real^2->real^1)
               (Us:num->real^2->real^1) (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) =
    ns_p55l52_PN h lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1) (ns_p55l52_rXc Xa a p1)
                 (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n)`;;

let NS_P55L52_STRIP_MONO = prove
 (`!d d' (f:real^2->real^1).
     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} f /\ d' <= d
     ==> smooth_map_on {w:real^2 | --d' < w$1 /\ abs(w$2) < &1} f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_P55L52_STRIP_MONO2 = prove
 (`!d d' c (f:real^2->real^1).
     smooth_map_on {w:real^2 | --d < w$1 /\ w$1 < c /\ abs(w$2) < &1} f /\ d' <= d
     ==> smooth_map_on {w:real^2 | --d' < w$1 /\ w$1 < c /\ abs(w$2) < &1} f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `{w:real^2 | --d < w$1 /\ w$1 < c /\ abs(w$2) < &1}` THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

(* The order-n context of the construction, with a common strip width.      *)
let NS_P55L52_GET_CTX = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps
     ==> ?d. &0 < d /\
             ns_p55l52_ctx h lam Xv cpatch p1 p2 Fp U (ns_p55l52_rXk Xa a p1)
               (ns_p55l52_rXc Xa a p1) (a pow 2) (ns_p55l52_rXp Xv Xb) d n Fs Us (Fi n) (Ui n) /\
             (!k. k < n ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Ps k)) /\
             smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
               (\w. lift(ns_profV0X h U (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55l52_H] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_SMOOTH) THEN
  SUBGOAL_THEN `&0 < a /\ Xa < a pow 2 /\ a pow 2 <= Xan` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_p55_inner h Xa Xan a (Fi:num->real^2->real^1) Ui Pin` THEN
    REWRITE_TAC[ns_p55_inner] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Xa:real`; `a:real`; `p1:real`; `p2:real`; `Xv:real`; `Xb:real`]
    NS_P55L52_RADII) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  UNDISCH_TAC `ns_p55l52_unif a (Fi:num->real^2->real^1) Ui` THEN
  REWRITE_TAC[ns_p55l52_unif] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `\j d. smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
                        ((Fs:num->real^2->real^1) j) /\
                      smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
                        ((Us:num->real^2->real^1) j) /\
                      smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
                        ((Ps:num->real^2->real^1) j)` NS_P55L52_COMMON_WIDTH) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MESON_TAC[NS_P55L52_STRIP_MONO]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_FIN_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `p2:real`; `ns_p55l52_rXm Xa a p1`;
                          `ns_p55l52_rXp Xv Xb`; `Fi:num->real^2->real^1`;
                          `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d0 (min d1 d2)` THEN
  SUBGOAL_THEN `&0 < min d0 (min d1 d2) /\ min d0 (min d1 d2) <= d0 /\
                min d0 (min d1 d2) <= d1 /\ min d0 (min d1 d2) <= d2`
  MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`min d0 (min d1 d2)`,`d:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_p55l52_ctx] THEN
  SUBGOAL_THEN
   `!k. k < n ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} ((Fs:num->real^2->real^1) k) /\
                  smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} ((Us:num->real^2->real^1) k) /\
                  smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} ((Ps:num->real^2->real^1) k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_CASES_TAC `k = 0` THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_STRIP_MONO THEN
      EXISTS_TAC `d0:real` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (is_forall o concl) o
        check (fun th -> ns_p55l52_has_const "smooth_map_on" (concl th))) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MESON_TAC[NS_P55L52_STRIP_MONO; ASSUME `d <= d2`]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_P55L52_STRIP_MONO2 THEN EXISTS_TAC `d1:real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L52_STRIP_MONO2 THEN EXISTS_TAC `d1:real` THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL NS_P55L52_LP_UEXT) THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `p2:real`; `ns_p55l52_rXm Xa a p1`; `ns_p55l52_rXp Xv Xb`;
                   `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`;
                   `Pin:num->real^2->real^1`; `Fs:num->real^2->real^1`;
                   `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`; `k:num`]
      NS_P55L52_FIN_P2) THEN
    ANTS_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN ASM_SIMP_TAC[];
    MP_TAC(SPEC_ALL NS_P55L52_LP_PATCH) THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_P55L52_STRIP_MONO THEN EXISTS_TAC `d0:real` THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment f15: the order-n final conditions (5.12)-(5.18) of the           *)
(* construction, except the bounds (5.17).                                   *)
(* ========================================================================= *)

let NS_P55L52_H_NUM = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps
     ==> &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ Xa < p1 /\ p1 < p2 /\
         p2 < Xv /\ Xv < Xb /\ &0 < a /\ Xa < a pow 2 /\ a pow 2 <= Xan /\ 1 <= n /\
         Xa < ns_p55l52_rXm Xa a p1 /\
         ns_p55l52_rXm Xa a p1 < ns_p55l52_rXk Xa a p1 /\
         ns_p55l52_rXk Xa a p1 < ns_p55l52_rXc Xa a p1 /\
         ns_p55l52_rXc Xa a p1 < a pow 2 /\ ns_p55l52_rXc Xa a p1 < p1 /\
         Xv < ns_p55l52_rXp Xv Xb /\ ns_p55l52_rXp Xv Xb < Xb`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55l52_H] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  SUBGOAL_THEN `&0 < a /\ Xa < a pow 2 /\ a pow 2 <= Xan` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_p55_inner h Xa Xan a (Fi:num->real^2->real^1) Ui Pin` THEN
    REWRITE_TAC[ns_p55_inner] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Xa:real`; `a:real`; `p1:real`; `p2:real`; `Xv:real`; `Xb:real`]
    NS_P55L52_RADII) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* Unpack the hypothesis bundle (keeping it as an assumption).               *)
let NS_P55L52_H_TAC =
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_P55L52_H_NUM th) THEN
                       STRIP_ASSUME_TAC(REWRITE_RULE[ns_p55l52_H] th) THEN
                       ASSUME_TAC th);;

(* Agreement of the whole order-<=n sequences with the inner hierarchy.      *)
let NS_P55L52_AGREE_ALL = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps
     ==> !i. i <= n
             ==> ns_p55l52_agree (ns_p55l52_rXm Xa a p1)
                   (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs i)
                   (Fi i) /\
                 ns_p55l52_agree (ns_p55l52_rXm Xa a p1)
                   (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us i)
                   (Ui i)`,
  REPEAT GEN_TAC THEN NS_P55L52_H_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[NS_P55L52_CHG; ns_p55l52_agree] THEN
  ASM_CASES_TAC `i = n:num` THENL
   [ASM_REWRITE_TAC[ns_p55l52_oF; ns_p55l52_oU; ns_p55l52_FN; ns_p55l52_UN] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_COR_INNER THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `i = 0` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `p2:real`; `ns_p55l52_rXm Xa a p1`; `ns_p55l52_rXp Xv Xb`;
                 `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`;
                 `Pin:num->real^2->real^1`; `Fs:num->real^2->real^1`;
                 `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`; `i:num`]
    NS_P55L52_FIN_AGREE) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  (FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `e:real`]) THEN
   ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]));;

(* All final conditions except the bounds (5.17), which are assumed here.   *)
let NS_P55L52_FINAL_A = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps /\
     (!l. ALL (\i. 1 <= i /\ i <= 2) l
          ==> ?M. !w. &0 <= w$1 /\ abs(w$2) < &1
                ==> norm(iterated_partial l
                       (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) w) <= M /\
                    norm(iterated_partial l
                       (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) w) <= M /\
                    norm(iterated_partial l
                       (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) w) <= M /\
                    norm(iterated_partial l (ns_p55_V0Xm h n
                       (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui)) w) <= M /\
                    norm(iterated_partial l (ns_p55_avgm
                       (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui)) w) <= M)
     ==> ns_p55_final h p2 (ns_p55l52_rXm Xa a p1) (ns_p55l52_rXp Xv Xb) Fi Ui Pin
           (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
           (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
           (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps) n`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  NS_P55L52_H_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_GET_CTX) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_AGREE_ALL) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_CTX_SMOOTH) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPEC `d:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55_final; NS_P55L52_CHG] THEN
  REWRITE_TAC[ns_p55l52_oF; ns_p55l52_oU; ns_p55l52_oP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_p55l52_oF; ns_p55l52_oU; ns_p55l52_oP]) THEN
  REPEAT CONJ_TAC THENL
   [(* C1 smooth *)
    EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[];
    (* C2 pressure equation *)
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l52_PN] THEN
    MATCH_MP_TAC NS_P55L52_PRES_PX THEN
    EXISTS_TAC `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    (* C3 moments *)
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `lam:real`; `Xv:real`; `cpatch:real`; `p1:real`; `p2:real`;
                   `Fp:real^2->real^1`; `U:real^2->real^1`; `ns_p55l52_rXk Xa a p1`;
                   `ns_p55l52_rXc Xa a p1`; `a pow 2`; `ns_p55l52_rXp Xv Xb`; `d:real`;
                   `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                   `(Fi:num->real^2->real^1) n`; `(Ui:num->real^2->real^1) n`; `eta:real`]
      NS_P55L52_MOM_U) THEN
    MP_TAC(ISPECL [`h:real`; `lam:real`; `Xv:real`; `cpatch:real`; `p1:real`; `p2:real`;
                   `Fp:real^2->real^1`; `U:real^2->real^1`; `ns_p55l52_rXk Xa a p1`;
                   `ns_p55l52_rXc Xa a p1`; `a pow 2`; `ns_p55l52_rXp Xv Xb`; `d:real`;
                   `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                   `Ps:num->real^2->real^1`;
                   `(Fi:num->real^2->real^1) n`; `(Ui:num->real^2->real^1) n`; `eta:real`]
      NS_P55L52_MOM_E) THEN
    ASM_SIMP_TAC[];
    (* C4 beyond Xp *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `lam:real`; `Xv:real`; `cpatch:real`; `p1:real`; `p2:real`;
                   `Fp:real^2->real^1`; `U:real^2->real^1`; `ns_p55l52_rXk Xa a p1`;
                   `ns_p55l52_rXc Xa a p1`; `a pow 2`; `ns_p55l52_rXp Xv Xb`; `d:real`;
                   `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                   `(Fi:num->real^2->real^1) n`; `(Ui:num->real^2->real^1) n`;
                   `X:real`; `eta:real`] NS_P55L52_UN_EXT) THEN
    MP_TAC(ISPECL [`h:real`; `lam:real`; `Xv:real`; `cpatch:real`; `p1:real`; `p2:real`;
                   `Fp:real^2->real^1`; `U:real^2->real^1`; `ns_p55l52_rXk Xa a p1`;
                   `ns_p55l52_rXc Xa a p1`; `a pow 2`; `ns_p55l52_rXp Xv Xb`; `d:real`;
                   `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                   `(Fi:num->real^2->real^1) n`; `(Ui:num->real^2->real^1) n`;
                   `X:real`; `eta:real`] NS_P55L52_PN_EXT) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `Xv < X /\ p2 <= X` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    (* C5 agreement *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ns_p55l52_FN] THEN MATCH_MP_TAC NS_P55L52_COR_INNER THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ns_p55l52_UN] THEN MATCH_MP_TAC NS_P55L52_COR_INNER THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM DROP_EQ; GSYM ns_pv] THEN
    UNDISCH_TAC `ns_p55_inner h Xa Xan a (Fi:num->real^2->real^1) Ui Pin` THEN
    REWRITE_TAC[ns_p55_inner] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT2 o
      CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `W:real^2->bool` STRIP_ASSUME_TAC)
                               (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(!X e. &0 <= X /\ X <= a pow 2 /\ abs e < &1
             ==> ns_pX ((Pin:num->real^2->real^1) n) X e = ns_p55_prhs h Fi Ui n X e) /\
      (!e. abs e < &1 ==> ns_pv ((Pin:num->real^2->real^1) n) (&0) e = &0)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!i. i <= n
           ==> ns_p55l52_agree (ns_p55l52_rXm Xa a p1)
                 (ns_p55l52_chg n (ns_p55l52_FN h lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1)
                    (ns_p55l52_rXc Xa a p1) (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n)) Fs i)
                 ((Fi:num->real^2->real^1) i)) /\
      (!i. i < n
           ==> ns_p55l52_agree (ns_p55l52_rXm Xa a p1)
                 (ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1)
                    (ns_p55l52_rXc Xa a p1) (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n)) Us i)
                 ((Ui:num->real^2->real^1) i))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        ns_p55l52_has_const "ns_p55l52_agree" (concl th))) THEN
      ASM_SIMP_TAC[LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_p55l52_rXm Xa a p1 <= a pow 2` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_p55l52_PN] THEN MATCH_MP_TAC NS_P55L52_PN_AGREE THEN
    MAP_EVERY EXISTS_TAC [`Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`;
                          `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`; `W:real^2->bool`;
                          `ns_p55l52_rXm Xa a p1`; `a pow 2`; `d:real`] THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    (* C6 beyond p2 *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `lam:real`; `Xv:real`; `cpatch:real`; `p1:real`; `p2:real`;
                   `Fp:real^2->real^1`; `U:real^2->real^1`; `ns_p55l52_rXk Xa a p1`;
                   `ns_p55l52_rXc Xa a p1`; `a pow 2`; `ns_p55l52_rXp Xv Xb`; `d:real`;
                   `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                   `(Fi:num->real^2->real^1) n`; `(Ui:num->real^2->real^1) n`;
                   `X:real`; `eta:real`] NS_P55L52_UN_EXT) THEN
    ASM_SIMP_TAC[];
    (* C7 axis *)
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN MATCH_MP_TAC NS_P55L52_CONSTR_AXIS THEN
    UNDISCH_TAC `ns_p55_inner h Xa Xan a (Fi:num->real^2->real^1) Ui Pin` THEN
    REWRITE_TAC[ns_p55_inner] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT2 o
      CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `eta:real` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    (* C8 bounds *)
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment f16: bounded jets on S_R = {0 < X < R, |eta| < 1} for real       *)
(* expressions (lift form), the coefficient functions, and the profile       *)
(* operators T_b, Z_b, Z^[2], radial averages and V / X.                    *)
(* ========================================================================= *)

let NS_P55L52_BJ_LADD = prove
 (`!S (f:real^2->real) g.
     open S /\ ns_p55l52_bj S (\w. lift(f w)) /\ ns_p55l52_bj S (\w. lift(g w))
     ==> ns_p55l52_bj S (\w. lift(f w + g w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD] THEN
  MATCH_MP_TAC NS_P55L52_BJ_ADD THEN ASM_REWRITE_TAC[]);;

let NS_P55L52_BJ_LSUB = prove
 (`!S (f:real^2->real) g.
     open S /\ ns_p55l52_bj S (\w. lift(f w)) /\ ns_p55l52_bj S (\w. lift(g w))
     ==> ns_p55l52_bj S (\w. lift(f w - g w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
  MATCH_MP_TAC NS_P55L52_BJ_SUB THEN ASM_REWRITE_TAC[]);;

let NS_P55L52_BJ_LMUL = prove
 (`!S (f:real^2->real) g.
     open S /\ ns_p55l52_bj S (\w. lift(f w)) /\ ns_p55l52_bj S (\w. lift(g w))
     ==> ns_p55l52_bj S (\w. lift(f w * g w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^2->bool`; `\w:real^2. lift(f w)`; `\w:real^2. lift(g w)`]
    NS_P55L52_BJ_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_P55L52_BJ_LNEG = prove
 (`!S (f:real^2->real).
     open S /\ ns_p55l52_bj S (\w. lift(f w)) ==> ns_p55l52_bj S (\w. lift(--(f w)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_NEG; VECTOR_ARITH `--x:real^N = --(&1) % x`] THEN
  MATCH_MP_TAC NS_P55L52_BJ_CMUL THEN ASM_REWRITE_TAC[]);;

let NS_P55L52_BJ_LCONST = prove
 (`!S c. ns_p55l52_bj S (\w:real^2. lift c)`,
  REWRITE_TAC[NS_P55L52_BJ_CONST]);;

let NS_P55L52_BJ_LDROP = prove
 (`!S (f:real^2->real^1). ns_p55l52_bj S f ==> ns_p55l52_bj S (\w. lift(drop(f w)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_P55L52_BJ_LPOW = prove
 (`!S (f:real^2->real) k.
     open S /\ ns_p55l52_bj S (\w. lift(f w)) ==> ns_p55l52_bj S (\w. lift(f w pow k))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[real_pow; NS_P55L52_BJ_LCONST] THEN
  STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_LMUL THEN ASM_SIMP_TAC[]);;

let NS_P55L52_BJ_LSUM = prove
 (`!S k (t:num->real^2->real).
     open S /\ FINITE k /\ (!i. i IN k ==> ns_p55l52_bj S (\w. lift(t i w)))
     ==> ns_p55l52_bj S (\w. lift(sum k (\i. t i w)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`k:num->bool`,`k:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; NS_P55L52_BJ_LCONST; IN_INSERT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_LADD THEN ASM_SIMP_TAC[]);;

(* The tactic: decompose bj S (\w. lift(expr)) along + - * neg pow sum.      *)
let NS_P55L52_BJ_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC NS_P55L52_BJ_LCONST;
    (ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN NO_TAC);
    MATCH_MP_TAC NS_P55L52_BJ_LADD THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_P55L52_BJ_LSUB THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_P55L52_BJ_LMUL THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_P55L52_BJ_LNEG THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L52_BJ_LPOW THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L52_BJ_LSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC]);;

(* Coefficient functions: smooth where L(eta) > 0, hence bounded jets on S_R. *)
let NS_P55L52_OPEN_LPOS = prove
 (`!h. open {w:real^2 | &0 < &1 - &2 * h * w$2 pow 2}`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\w:real^2. lift(&1 - &2 * h * w$2 pow 2)`; `{y:real^1 | y$1 > &0}`]
    CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM; GSYM drop; LIFT_DROP;
              real_gt] THEN
  DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `(\w:real^2. lift(&1 - &2 * h * w$2 pow 2)) continuous_on (:real^2)`
  MP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
    SUBGOAL_THEN `open (:real^2)` ASSUME_TAC THENL [REWRITE_TAC[OPEN_UNIV]; ALL_TAC] THEN
    NS_P55L52_SMOOTH_TAC;
    SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]]);;

let NS_P55L52_CLOSURE_SR = prove
 (`!R. closure {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} SUBSET
       {w:real^2 | abs(w$2) <= &1}`,
  GEN_TAC THEN MATCH_MP_TAC CLOSURE_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `{w:real^2 | abs(w$2) <= &1} = {w | w$2 <= &1} INTER {w | w$2 >= --(&1)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_INTER THEN
  REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]);;

let NS_P55L52_BJ_COEF = prove
 (`!h R (f:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on {w:real^2 | &0 < &1 - &2 * h * w$2 pow 2} f
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_COMPACT THEN
  EXISTS_TAC `{w:real^2 | &0 < &1 - &2 * h * w$2 pow 2}` THEN
  ASM_REWRITE_TAC[NS_P55L52_OPEN_SB; NS_P55L52_OPEN_LPOS; NS_P55L52_BOUNDED_STRIP] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `{w:real^2 | abs(w$2) <= &1}` THEN
  REWRITE_TAC[NS_P55L52_CLOSURE_SR] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w:real^2)$2 pow 2 <= &1` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    DISCH_TAC] THEN
  SUBGOAL_THEN `&2 * h * (w:real^2)$2 pow 2 <= &2 * h * &1` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_P55L52_LPOS_NZ = prove
 (`!h. !w:real^2. w IN {w:real^2 | &0 < &1 - &2 * h * w$2 pow 2}
                  ==> ~(&1 - &2 * h * w$2 pow 2 = &0)`,
  REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC);;

(* Coordinates and 1 / L. *)
let NS_P55L52_BJ_BASICS = prove
 (`!h R. &0 < h /\ h < &1 / &2
         ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                          (\w. lift(w$1)) /\
             ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                          (\w. lift(w$2)) /\
             ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                          (\w. lift(inv(&1 - &2 * h * w$2 pow 2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_COEF THEN EXISTS_TAC `h:real` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `h:real` NS_P55L52_OPEN_LPOS) THEN DISCH_TAC THEN
  MP_TAC(SPEC `h:real` NS_P55L52_LPOS_NZ) THEN DISCH_TAC THEN
  TRY(MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  REWRITE_TAC[REAL_ARITH `inv x = &1 / x`] THEN
  NS_P55L52_SMOOTH_TAC THEN ASM_SIMP_TAC[]);;


(* The similarity operators preserve bounded jets on S_R.                      *)
let NS_P55L52_BJ_ZB_TB = prove
 (`!h b R (f:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} f
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (\w. lift(ns_Zb h b f w)) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (\w. lift(ns_Tb h b f w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `R:real`] NS_P55L52_BJ_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L52_OPEN_SB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                 (partial_derivative 1 (f:real^2->real^1)) /\
    ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                 (partial_derivative 2 (f:real^2->real^1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_PARTIAL THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[ns_Zb; ns_Tb; real_div] THEN CONJ_TAC THEN NS_P55L52_BJ_TAC);;

let NS_P55L52_BJ_ZB = prove
 (`!h b R (f:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} f
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (\w. lift(ns_Zb h b f w))`,
  MESON_TAC[NS_P55L52_BJ_ZB_TB]);;

let NS_P55L52_BJ_TB = prove
 (`!h b R (f:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} f
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (\w. lift(ns_Tb h b f w))`,
  MESON_TAC[NS_P55L52_BJ_ZB_TB]);;

let NS_P55L52_BJ_Z2 = prove
 (`!h a R (f:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} f
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (\w. lift(ns_p55_Z2 h a f w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_Z2] THEN
  MATCH_MP_TAC NS_P55L52_BJ_ZB THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_P55L52_BJ_ZB THEN ASM_REWRITE_TAC[]);;

(* Radial averages, A_X, d_eta A_X, V / X and V on S_R.                        *)
let NS_P55L52_AVG_AVK = prove
 (`!(U:real^2->real^1).
     ns_p55_avgm U = ns_p55l52_avk 0 U /\
     (\w:real^2. lift(ns_avg_eta U (w$1) (w$2))) = ns_p55l52_avk 0 (partial_derivative 2 U)`,
  REWRITE_TAC[FUN_EQ_THM; ns_p55_avgm; ns_p55l52_avk; ns_avg; ns_avg_eta; real_pow;
              REAL_MUL_LID; ns_peta; ns_pv]);;

let NS_P55L52_BJ_AVGS = prove
 (`!h n R V (U:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < R /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\ smooth_map_on V U /\
     {w:real^2 | &0 <= w$1 /\ w$1 < R /\ abs(w$2) < &1} SUBSET V /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} U
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (ns_p55_avgm U) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (\w. lift(ns_avg_eta U (w$1) (w$2))) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (ns_p55_V0Xm h n U) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (ns_p55_Vm h n U)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `R:real`] NS_P55L52_BJ_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L52_OPEN_SB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (ns_p55_avgm U) /\
    ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                 (\w. lift(ns_avg_eta U (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L52_AVG_AVK] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_P55L52_BJ_AVK THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
    MATCH_MP_TAC NS_P55L52_BJ_PARTIAL THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (ns_p55_V0Xm h n U)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ns_p55_V0Xm h n (U:real^2->real^1) =
      (\w. lift((&2 * w$2 * drop(U w) -
                 &2 * w$2 * ((&1 / &2 - h) + ns_p55_lam h n) * drop(ns_p55_avgm U w) -
                 (&1 - w$2 pow 2) * drop((\w. lift(ns_avg_eta U (w$1) (w$2))) w)) *
                inv(&1 - &2 * h * w$2 pow 2)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_p55_V0Xm; ns_p55_V0X; ns_p55_avgm; LIFT_DROP; ns_dd;
                  ns_Lh; real_div; NS_P55L52_PV_W] THEN REWRITE_TAC[REAL_MUL_ASSOC];
      NS_P55L52_BJ_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_p55_Vm h n (U:real^2->real^1) =
                (\w. lift(w$1 * drop(ns_p55_V0Xm h n U w)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55_Vm; ns_p55_V0Xm; LIFT_DROP]; NS_P55L52_BJ_TAC]);;

(* The bounded-jet tactic with the profile operators.                          *)
let NS_P55L52_BJ_OP_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC NS_P55L52_BJ_LCONST;
    (ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN NO_TAC);
    MATCH_MP_TAC NS_P55L52_BJ_LADD THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_P55L52_BJ_LSUB THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_P55L52_BJ_LMUL THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_P55L52_BJ_LNEG THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L52_BJ_LPOW THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L52_BJ_ZB THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC NS_P55L52_BJ_TB THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC NS_P55L52_BJ_Z2 THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    (REWRITE_TAC[LIFT_DROP; ETA_AX] THEN MATCH_MP_TAC NS_P55L52_BJ_PARTIAL THEN
     ASM_REWRITE_TAC[ARITH] THEN NO_TAC);
    (REWRITE_TAC[LIFT_DROP; ETA_AX] THEN MATCH_MP_TAC NS_P55L52_BJ_PARTIAL THEN
     ASM_REWRITE_TAC[ARITH] THEN MATCH_MP_TAC NS_P55L52_BJ_PARTIAL THEN
     ASM_REWRITE_TAC[ARITH] THEN NO_TAC)]);;

(* omega_k, the pressure source and the residuals have bounded jets on S_R.  *)
let NS_P55L52_BJ_OMEGA = prove
 (`!h (Us:num->real^2->real^1) k R.
     &0 < h /\ h < &1 / &2 /\
     (!i. i <= k ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Us i) /\
                     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                                  (ns_p55_V0Xm h i (Us i)))
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (\w. lift(ns_p55_omega h Us k (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `R:real`] NS_P55L52_BJ_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L52_OPEN_SB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= k ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                                (ns_p55_Vm h i ((Us:num->real^2->real^1) i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ns_p55_Vm h i ((Us:num->real^2->real^1) i) =
                  (\w. lift(w$1 * drop(ns_p55_V0Xm h i (Us i) w)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_p55_Vm; ns_p55_V0Xm; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC NS_P55L52_BJ_LMUL THEN ASM_SIMP_TAC[LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55_omega; NS_P55L52_VEC2_ETA; NS_P55L52_V0X_W; NS_P55L52_PXX_W;
              NS_P55L52_PX_W; NS_P55L52_PV_W] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
     (\w:real^2. lift(sum(0..k) (\i.
         drop(ns_p55_V0Xm h i ((Us:num->real^2->real^1) i) w) *
         (drop(partial_derivative 1 (ns_p55_Vm h (k - i) (Us (k - i))) w) -
          drop(ns_p55_V0Xm h (k - i) (Us (k - i)) w) / &2) +
         drop(Us i w) *
         ns_Zb h (ns_p55_lam h (k - i) - &1) (ns_p55_V0Xm h (k - i) (Us (k - i))) w)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_BJ_LSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i:num) <= k /\ (k:num) - i <= k` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                   ((Us:num->real^2->real^1) i) /\
      ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                   (ns_p55_V0Xm h i ((Us:num->real^2->real^1) i)) /\
      ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                   (ns_p55_V0Xm h (k - i) ((Us:num->real^2->real^1) (k - i))) /\
      ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                   (ns_p55_Vm h (k - i) ((Us:num->real^2->real^1) (k - i)))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN NS_P55L52_BJ_OP_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                 (ns_p55_V0Xm h k ((Us:num->real^2->real^1) k)) /\
    ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                 (ns_p55_Vm h k ((Us:num->real^2->real^1) k))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
  ASM_CASES_TAC `k = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN NS_P55L52_BJ_OP_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                 (ns_p55_V0Xm h (k - 1) ((Us:num->real^2->real^1) (k - 1)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `k - 1 <= k`]; ALL_TAC] THEN
  NS_P55L52_BJ_OP_TAC);;

let NS_P55L52_BJ_PRM = prove
 (`!h n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) R.
     &0 < h /\ h < &1 / &2 /\
     (!i. i <= n ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Fs i)) /\
     (!i. i < n ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Us i) /\
                    ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                                 (ns_p55_V0Xm h i (Us i)))
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (ns_p55l52_prm h n Fs Us)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L52_OPEN_SB]; ALL_TAC] THEN
  REWRITE_TAC[NS_P55L52_FUNS; ns_p55_prhs; NS_P55L52_PV_W] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
      (\w:real^2. lift(sum(0..n) (\i. drop((Fs:num->real^2->real^1) i w) *
                                       drop(Fs (n - i) w))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_BJ_LSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_LMUL THEN
    ASM_SIMP_TAC[LIFT_DROP; ETA_AX; ARITH_RULE `(n:num) - i <= n`];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN NS_P55L52_BJ_OP_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
      (\w. lift(ns_p55_omega h (Us:num->real^2->real^1) (n - 1) (w$1) (w$2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_BJ_OMEGA THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      ns_p55l52_has_const "ns_p55_V0Xm" (concl th))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN NS_P55L52_BJ_OP_TAC);;

let NS_P55L52_BJ_RTH = prove
 (`!h n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) R.
     &0 < h /\ h < &1 / &2 /\
     (!i. i <= n ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Fs i) /\
                     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Us i) /\
                     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                                  (ns_p55_V0Xm h i (Us i)))
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (\w. lift(ns_p55_rth h Fs Us n (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `R:real`] NS_P55L52_BJ_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L52_OPEN_SB]; ALL_TAC] THEN
  REWRITE_TAC[ns_p55_rth; NS_P55L52_VEC2_ETA; NS_P55L52_V0X_W; NS_P55L52_PXX_W;
              NS_P55L52_PX_W; NS_P55L52_PV_W] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
     (\w:real^2. lift(sum(0..n) (\i.
         drop(ns_p55_V0Xm h i ((Us:num->real^2->real^1) i) w) *
         (w$1 * drop(partial_derivative 1 ((Fs:num->real^2->real^1) (n - i)) w) +
          drop(Fs (n - i) w)) +
         drop(Us i w) * ns_Zb h (--(&1 + h) + ns_p55_lam h (n - i)) (Fs (n - i)) w)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_BJ_LSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i:num) <= n /\ (n:num) - i <= n` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                   ((Us:num->real^2->real^1) i) /\
      ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                   (ns_p55_V0Xm h i ((Us:num->real^2->real^1) i)) /\
      ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                   ((Fs:num->real^2->real^1) (n - i))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    NS_P55L52_BJ_OP_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                 ((Fs:num->real^2->real^1) n)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN NS_P55L52_BJ_OP_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                 ((Fs:num->real^2->real^1) (n - 1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `n - 1 <= n`]; ALL_TAC] THEN
  NS_P55L52_BJ_OP_TAC);;

let NS_P55L52_BJ_RZ = prove
 (`!h n (Us:num->real^2->real^1) (Ps:num->real^2->real^1) R.
     &0 < h /\ h < &1 / &2 /\
     (!i. i <= n ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Us i) /\
                     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                                  (ns_p55_V0Xm h i (Us i))) /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Ps n)
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (\w. lift(ns_p55_rz h Us Ps n (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `R:real`] NS_P55L52_BJ_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L52_OPEN_SB]; ALL_TAC] THEN
  REWRITE_TAC[ns_p55_rz; NS_P55L52_VEC2_ETA; NS_P55L52_V0X_W; NS_P55L52_PXX_W;
              NS_P55L52_PX_W; NS_P55L52_PV_W] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
     (\w:real^2. lift(sum(0..n) (\i.
         drop(ns_p55_V0Xm h i ((Us:num->real^2->real^1) i) w) * w$1 *
         drop(partial_derivative 1 (Us (n - i)) w) +
         drop(Us i w) * ns_Zb h (--(&1 / &2 + h) + ns_p55_lam h (n - i)) (Us (n - i)) w)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_BJ_LSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i:num) <= n /\ (n:num) - i <= n` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                   ((Us:num->real^2->real^1) i) /\
      ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                   (ns_p55_V0Xm h i ((Us:num->real^2->real^1) i)) /\
      ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                   ((Us:num->real^2->real^1) (n - i))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    NS_P55L52_BJ_OP_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                 ((Us:num->real^2->real^1) n)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN NS_P55L52_BJ_OP_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                 ((Us:num->real^2->real^1) (n - 1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `n - 1 <= n`]; ALL_TAC] THEN
  NS_P55L52_BJ_OP_TAC);;

(* ========================================================================= *)
(* Fragment f17: bounded jets of the construction on S_R and the bounds       *)
(* (5.17) on X >= 0.                                                          *)
(* ========================================================================= *)

let NS_P55L52_BJ_AVGM = prove
 (`!V R (g:real^2->real^1).
     open V /\ NS_P55L52_STAR V /\ smooth_map_on V g /\ &0 < R /\
     {w:real^2 | &0 <= w$1 /\ w$1 < R /\ abs(w$2) < &1} SUBSET V /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} g
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (ns_p55_avgm g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_P55L52_AVG_AVK] THEN
  MATCH_MP_TAC NS_P55L52_BJ_AVK THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]);;

let NS_P55L52_BJ_DAT = prove
 (`!V R Y (g:real^2->real^1).
     open V /\ NS_P55L52_STAR V /\ smooth_map_on V g /\ &0 < Y /\ Y < R /\
     {w:real^2 | &0 <= w$1 /\ w$1 < R /\ abs(w$2) < &1} SUBSET V /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} g
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (ns_p55l52_dat Y g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L52_OPEN_SB]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55l52_dat Y (g:real^2->real^1) =
                (\w. (\w'. lift(Y * drop(ns_p55_avgm g w'))) (vector[Y; w$2]))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55l52_dat; ns_p55_avgm; LIFT_DROP; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_BJ_SLICE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L52_BJ_LMUL THEN ASM_REWRITE_TAC[NS_P55L52_BJ_LCONST] THEN
    REWRITE_TAC[LIFT_DROP; ETA_AX] THEN MATCH_MP_TAC NS_P55L52_BJ_AVGM THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC]);;

let NS_P55L52_BJ_INVSIG = prove
 (`!cpatch R. &0 < cpatch
              ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                               (\w. lift(inv(ns_p55l52_sig cpatch (w$2))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_COEF THEN EXISTS_TAC `&1 / &4` THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN
  SUBGOAL_THEN `(\w:real^2. lift(inv(ns_p55l52_sig cpatch (w$2)))) =
                (\w. lift((&1 + w$2 pow 2) / (sqrt(&2) * cpatch)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55l52_sig] THEN GEN_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `&0 < sqrt(&2) /\ &0 < &1 + (x:real^2)$2 pow 2` MP_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `(x:real^2)$2` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `&0 < cpatch` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `open(:real^2) /\ !x:real^2. x IN (:real^2) ==> ~(sqrt(&2) * cpatch = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[OPEN_UNIV; REAL_ENTIRE; DE_MORGAN_THM] THEN
    MP_TAC(SPEC `&2` SQRT_POS_LT) THEN ASM_REAL_ARITH_TAC;
    NS_P55L52_SMOOTH_TAC]);;

let NS_P55L52_BJ_BMP = prove
 (`!lo hi R. lo < hi
             ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                              (\w. lift(ns_p55l52_bmp lo hi (w$1)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_COEF THEN EXISTS_TAC `&1 / &4` THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
  ASM_SIMP_TAC[SUBSET_UNIV; NS_P55L52_BMP_SMOOTH]);;

let NS_P55L52_BJ_COR = prove
 (`!R (G:real^2->real^1) (C:num->real^2->real^1) m lo hi.
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} G /\
     (!j. 1 <= j /\ j <= m
          ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (C j) /\
              lo j < hi j)
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (ns_p55l52_cor G C m lo hi)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L52_OPEN_SB]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55l52_cor (G:real^2->real^1) C m lo hi =
    (\w. lift(drop(G w) + sum(1..m) (\j. drop(C j w) * ns_p55l52_bmp (lo j) (hi j) (w$1))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55l52_cor]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_BJ_LADD THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  MATCH_MP_TAC NS_P55L52_BJ_LSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_P55L52_BJ_LMUL THEN ASM_SIMP_TAC[LIFT_DROP; ETA_AX; NS_P55L52_BJ_BMP]);;

let NS_P55L52_BJ_CU_CE = prove
 (`!lam cpatch p1 p2 Y (g1:real^2->real^1) g2 g3 g4 g5 j R.
     &0 < cpatch /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (ns_p55l52_dat Y g1) /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (ns_p55l52_dat Y g2) /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (ns_p55l52_dat Y g3) /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (ns_p55l52_dat Y g4) /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (ns_p55l52_dat Y g5)
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (ns_p55l52_cU lam cpatch p1 p2 Y g1 g4 j) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                      (ns_p55l52_cE lam cpatch p1 p2 Y g2 g3 g5 j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`cpatch:real`; `R:real`] NS_P55L52_BJ_INVSIG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L52_OPEN_SB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g4. ns_p55l52_cU lam cpatch p1 p2 Y (g1:real^2->real^1) g4 j =
          (\w. lift(matrix_inv (ns_p55l52_MU lam p1 p2)$j$1 * --(drop(ns_p55l52_dat Y g1 w)) +
                    matrix_inv (ns_p55l52_MU lam p1 p2)$j$2 *
                      --(drop(ns_p55l52_dat Y g4 w) * inv(ns_p55l52_sig cpatch (w$2)))))) /\
    (!g3 g5. ns_p55l52_cE lam cpatch p1 p2 Y (g2:real^2->real^1) g3 g5 j =
          (\w. lift(matrix_inv (ns_p55l52_ME lam p1 p2)$j$1 *
                      --(drop(ns_p55l52_dat Y g2 w) * inv(&2)) +
                    matrix_inv (ns_p55l52_ME lam p1 p2)$j$2 *
                      --(drop(ns_p55l52_dat Y g3 w) * inv(ns_p55l52_sig cpatch (w$2))) +
                    matrix_inv (ns_p55l52_ME lam p1 p2)$j$3 *
                      (drop(ns_p55l52_dat Y g5 w) * inv(ns_p55l52_sig cpatch (w$2))))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55l52_cU; ns_p55l52_cE; real_div]; ALL_TAC] THEN
  CONJ_TAC THEN NS_P55L52_BJ_TAC);;

(* Bounded jets of the lower orders on S_R from the hypothesis bundle.          *)
let NS_P55L52_BJ_LOWER = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) R.
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps
     ==> !k. k < n
             ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Fs k) /\
                 ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Us k) /\
                 ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Ps k) /\
                 ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                              (ns_p55_V0Xm h k (Us k))`,
  REPEAT GEN_TAC THEN NS_P55L52_H_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPEC_ALL NS_P55L52_LP_BJ) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `p2:real`; `ns_p55l52_rXm Xa a p1`; `ns_p55l52_rXp Xv Xb`;
                 `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`;
                 `Pin:num->real^2->real^1`; `Fs:num->real^2->real^1`;
                 `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`; `k:num`; `R:real`]
    NS_P55L52_FIN_BJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; SIMP_TAC[]]);;

(* Bounded jets of the whole construction on S_R.                             *)
let NS_P55L52_BJ_CONSTR = prove
 (`!h lam Xv cpatch p1 p2 (Fp:real^2->real^1) (U:real^2->real^1)
    Xk Xc c2 Y d n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) Fin Uin R.
     ns_p55l52_ctx h lam Xv cpatch p1 p2 Fp U Xk Xc c2 Y d n Fs Us Fin Uin /\ Y < R /\
     (!k. k < n
          ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Fs k) /\
              ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} (Us k) /\
              ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
                           (ns_p55_V0Xm h k (Us k))) /\
     (!l. ALL (\i. 1 <= i /\ i <= 2) l
          ==> ?M. !w. &0 <= w$1 /\ w$1 < c2 /\ abs(w$2) < &1
                      ==> norm(iterated_partial l Fin w) <= M /\
                          norm(iterated_partial l Uin w) <= M)
     ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
           (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
           (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
           (ns_p55l52_PN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
           (ns_p55_V0Xm h n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
           (ns_p55_avgm (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)) /\
         ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
           (ns_p55l52_prm h n
              (ns_p55l52_chg n (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Fs)
              (ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Us))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "low") (LABEL_TAC "inb")) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_CTX_SMOOTH) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_p55l52_ctx] o
              check (fun th -> ns_p55l52_has_const "ns_p55l52_ctx" (concl th))) THEN
  ABBREV_TAC `V = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  MP_TAC(SPEC `d:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `S = {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (S:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[NS_P55L52_OPEN_SB]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < R /\ &0 < Y /\
                {w:real^2 | &0 <= w$1 /\ w$1 < R /\ abs(w$2) < &1} SUBSET V`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `R:real`] NS_P55L52_BJ_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the cut inner profiles *)
  SUBGOAL_THEN `ns_p55l52_bj S (ns_p55l52_cut Xk Xc (Fin:real^2->real^1)) /\
                ns_p55l52_bj S (ns_p55l52_cut Xk Xc (Uin:real^2->real^1))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[NS_P55L52_FUNS] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_P55L52_CUT_BJ THEN EXISTS_TAC `d:real` THEN EXISTS_TAC `c2:real` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    USE_THEN "inb" (MP_TAC o C MATCH_MP (ASSUME `ALL (\i. 1 <= i /\ i <= 2) (l:num list)`) o
                    SPEC `l:num list`) THEN
    DISCH_THEN(X_CHOOSE_THEN `M:real` ASSUME_TAC) THEN EXISTS_TAC `M:real` THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Ft = ns_p55l52_cut Xk Xc (Fin:real^2->real^1)` THEN
  ABBREV_TAC `Ut = ns_p55l52_cut Xk Xc (Uin:real^2->real^1)` THEN
  ABBREV_TAC `F0s = ns_p55l52_chg n (Ft:real^2->real^1) Fs` THEN
  ABBREV_TAC `U0s = ns_p55l52_chg n (Ut:real^2->real^1) Us` THEN
  SUBGOAL_THEN
   `!k. k <= n ==> smooth_map_on V ((U0s:num->real^2->real^1) k) /\
                   smooth_map_on V ((F0s:num->real^2->real^1) k) /\
                   ns_p55l52_bj S (U0s k) /\ ns_p55l52_bj S (F0s k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["U0s"; "F0s"] THEN REWRITE_TAC[NS_P55L52_CHG] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `k < n:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "low" (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k < n ==> ns_p55l52_bj S (ns_p55_V0Xm h k ((Us:num->real^2->real^1) k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "low" (MP_TAC o SPEC `k:num`) THEN
    EXPAND_TAC "S" THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k < n ==> ns_p55l52_bj S ((Us:num->real^2->real^1) k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "low" (MP_TAC o SPEC `k:num`) THEN
    EXPAND_TAC "S" THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the moment data maps *)
  ABBREV_TAC `g4 = ns_p55l52_g4 n (F0s:num->real^2->real^1) U0s` THEN
  ABBREV_TAC `g2 = ns_p55l52_g2 (Ft:real^2->real^1)` THEN
  ABBREV_TAC `PR0 = ns_p55l52_prm h n (F0s:num->real^2->real^1) Us` THEN
  ABBREV_TAC `g5 = ns_p55l52_g5 n (U0s:num->real^2->real^1) PR0` THEN
  SUBGOAL_THEN `smooth_map_on V (PR0:real^2->real^1) /\ ns_p55l52_bj S PR0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "PR0" THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L52_PRM_SMOOTH THEN ASM_SIMP_TAC[] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `smooth_map_on V ((Us:num->real^2->real^1) i)` MP_TAC THENL
       [ASM_SIMP_TAC[]; SIMP_TAC[]];
      EXPAND_TAC "S" THEN MATCH_MP_TAC NS_P55L52_BJ_PRM THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "S" THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on V (g4:real^2->real^1) /\ ns_p55l52_bj S g4 /\
    smooth_map_on V (g2:real^2->real^1) /\ ns_p55l52_bj S g2 /\
    smooth_map_on V (g5:real^2->real^1) /\ ns_p55l52_bj S g5`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["g4"; "g2"; "g5"] THEN REWRITE_TAC[NS_P55L52_FUNS] THEN
    SUBGOAL_THEN
     `smooth_map_on V (\w:real^2. lift(sum(0..n) (\i. drop((U0s:num->real^2->real^1) i w) *
                                     &2 * w$1 * drop((F0s:num->real^2->real^1) (n - i) w)))) /\
      ns_p55l52_bj S (\w:real^2. lift(sum(0..n) (\i. drop((U0s:num->real^2->real^1) i w) *
                                     &2 * w$1 * drop((F0s:num->real^2->real^1) (n - i) w)))) /\
      smooth_map_on V (\w:real^2. lift(sum(0..n) (\i. drop((U0s:num->real^2->real^1) i w) *
                                     drop(U0s (n - i) w)))) /\
      ns_p55l52_bj S (\w:real^2. lift(sum(0..n) (\i. drop((U0s:num->real^2->real^1) i w) *
                                     drop(U0s (n - i) w))))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      ((MATCH_MP_TAC NS_P55L52_SMOOTH_SUM ORELSE MATCH_MP_TAC NS_P55L52_BJ_LSUM) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `smooth_map_on V ((U0s:num->real^2->real^1) i) /\
                    smooth_map_on V ((U0s:num->real^2->real^1) (n - i)) /\
                    smooth_map_on V ((F0s:num->real^2->real^1) (n - i)) /\
                    ns_p55l52_bj S ((U0s:num->real^2->real^1) i) /\
                    ns_p55l52_bj S ((U0s:num->real^2->real^1) (n - i)) /\
                    ns_p55l52_bj S ((F0s:num->real^2->real^1) (n - i))`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[ARITH_RULE `(n:num) - i <= n`]; ALL_TAC] THEN
      TRY NS_P55L52_SMOOTH_TAC THEN EXPAND_TAC "S" THEN NS_P55L52_BJ_TAC THEN
      ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY NS_P55L52_SMOOTH_TAC THEN
    EXPAND_TAC "S" THEN NS_P55L52_BJ_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the coefficient maps *)
  SUBGOAL_THEN `!g:real^2->real^1. smooth_map_on V g /\ ns_p55l52_bj S g
                                   ==> ns_p55l52_bj S (ns_p55l52_dat Y g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN MATCH_MP_TAC NS_P55L52_BJ_DAT THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `A = ns_p55l52_cU lam cpatch p1 p2 Y (Ut:real^2->real^1) g4` THEN
  ABBREV_TAC `B = ns_p55l52_cE lam cpatch p1 p2 Y (g2:real^2->real^1) PR0 g5` THEN
  SUBGOAL_THEN `!j. ns_p55l52_bj S ((A:num->real^2->real^1) j) /\
                    ns_p55l52_bj S ((B:num->real^2->real^1) j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MAP_EVERY EXPAND_TAC ["A"; "B"] THEN EXPAND_TAC "S" THEN
    MATCH_MP_TAC NS_P55L52_BJ_CU_CE THEN EXPAND_TAC "S" THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj S (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) /\
    ns_p55l52_bj S (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_p55l52_UN; ns_p55l52_FN] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN
    (EXPAND_TAC "S" THEN
     MATCH_MP_TAC NS_P55L52_BJ_COR THEN EXPAND_TAC "S" THEN ASM_REWRITE_TAC[] THEN
     X_GEN_TAC `j:num` THEN STRIP_TAC THEN
     MP_TAC(SPECL [`p1:real`; `p2:real`; `j:num`] NS_P55L52_LOHI) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj S (ns_p55_V0Xm h n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin)) /\
    ns_p55l52_bj S (ns_p55_avgm (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `n:num`; `R:real`; `V:real^2->bool`;
                   `ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin`]
      NS_P55L52_BJ_AVGS) THEN
    EXPAND_TAC "S" THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55l52_bj S
      (ns_p55l52_prm h n
         (ns_p55l52_chg n (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Fs)
         (ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Us))`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_P55L52_BJ_PRM THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[NS_P55L52_CHG] THEN CONJ_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    (SUBGOAL_THEN `i < n:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     USE_THEN "low" (MP_TAC o C MATCH_MP (ASSUME `i < n:num`) o SPEC `i:num`) THEN
     ASM_REWRITE_TAC[] THEN SIMP_TAC[]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_p55l52_PN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin =
                (\w. lift(w$1 * drop(ns_p55_avgm
                   (ns_p55l52_prm h n
                     (ns_p55l52_chg n (ns_p55l52_FN h lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Fs)
                     (ns_p55l52_chg n (ns_p55l52_UN lam cpatch p1 p2 Xk Xc Y n Fs Us Fin Uin) Us))
                   w)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55l52_PN; ns_p55l52_pres; ns_p55_avgm; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_BJ_LMUL THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  EXPAND_TAC "S" THEN MATCH_MP_TAC NS_P55L52_BJ_AVGM THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN ASM_REWRITE_TAC[]);;

let NS_P55L52_ITERATED_PARTIAL_ZERO = prove
 (`!l (w:real^2). iterated_partial l ((\x. vec 0):real^2->real^1) w = vec 0`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[iterated_partial; NS_P55L52_ITERATED_PARTIAL_CONST] THEN
  REWRITE_TAC[GSYM iterated_partial; NS_P55L52_ITERATED_PARTIAL_CONST]);;

(* Bounded jets on S_R, smoothness across the axis and vanishing for X > c   *)
(* give the bounds (5.17) on X >= 0.                                         *)
let NS_P55L52_BOUNDS_FROM_BJ = prove
 (`!d R c (f:real^2->real^1).
     &0 < d /\ smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} f /\
     ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} f /\
     &0 < c /\ c < R /\ (!w:real^2. c < w$1 /\ abs(w$2) < &1 ==> f w = vec 0)
     ==> !l. ALL (\i. 1 <= i /\ i <= 2) l
             ==> ?M. !w:real^2. &0 <= w$1 /\ abs(w$2) < &1
                                ==> norm(iterated_partial l f w) <= M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} f` THEN
  REWRITE_TAC[NS_P55L52_BJ_LISTS] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list` o CONJUNCT2) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `M0:real`) THEN EXISTS_TAC `max M0 (&0)` THEN
  SUBGOAL_THEN
   `!w:real^2. &0 < w$1 /\ abs(w$2) < &1 ==> norm(iterated_partial l (f:real^2->real^1) w) <= max M0 (&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(w:real^2)$1 < R` THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= M0 ==> x <= max M0 (&0)`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:num list`; `{w:real^2 | c < w$1 /\ abs(w$2) < &1}`;
                   `f:real^2->real^1`; `(\x. vec 0):real^2->real^1`; `w:real^2`]
      NS_JET_ITERATED_PARTIAL_LOCAL_AT) THEN
    REWRITE_TAC[NS_P55L52_OPEN_EXT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[NS_P55L52_ITERATED_PARTIAL_ZERO; NORM_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0 < (w:real^2)$1` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `w = vector[&0; (w:real^2)$2]:real^2` SUBST1_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_BOUND_AXIS THEN
  MAP_EVERY EXISTS_TAC [`{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`; `R:real`] THEN
  ASM_REWRITE_TAC[NS_P55L52_STRIP_OPEN; IN_ELIM_THM; VECTOR_2] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN
    ASM_REWRITE_TAC[NS_P55L52_STRIP_OPEN];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The bounds (5.17) for the constructed order-n profiles.                    *)
let NS_P55L52_FINAL_B = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps
     ==> !l. ALL (\i. 1 <= i /\ i <= 2) l
             ==> ?M. !w. &0 <= w$1 /\ abs(w$2) < &1
                   ==> norm(iterated_partial l
                          (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) w) <= M /\
                       norm(iterated_partial l
                          (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) w) <= M /\
                       norm(iterated_partial l
                          (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) w) <= M /\
                       norm(iterated_partial l (ns_p55_V0Xm h n
                          (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui)) w) <= M /\
                       norm(iterated_partial l (ns_p55_avgm
                          (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui)) w) <= M`,
  REPEAT GEN_TAC THEN NS_P55L52_H_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_GET_CTX) THEN
  FIRST_ASSUM(MP_TAC o SPEC `ns_p55l52_rXp Xv Xb + &1` o MATCH_MP NS_P55L52_BJ_LOWER) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_CTX_SMOOTH) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPEC `d:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Xv:real`; `cpatch:real`; `p1:real`; `p2:real`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `ns_p55l52_rXk Xa a p1`;
                 `ns_p55l52_rXc Xa a p1`; `a pow 2`; `ns_p55l52_rXp Xv Xb`; `d:real`;
                 `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                 `(Fi:num->real^2->real^1) n`; `(Ui:num->real^2->real^1) n`;
                 `ns_p55l52_rXp Xv Xb + &1`] NS_P55L52_BJ_CONSTR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_ARITH `x < x + &1`] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      UNDISCH_TAC `ns_p55l52_unif a (Fi:num->real^2->real^1) Ui` THEN
      REWRITE_TAC[ns_p55l52_unif] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
      ASM_SIMP_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`;
                `ns_p55l52_UN lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1) (ns_p55l52_rXc Xa a p1)
                   (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n)`] NS_P55L52_V0X_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p2 < ns_p55l52_rXp Xv Xb + &1 /\ Xv < ns_p55l52_rXp Xv Xb + &1 /\
                &0 < p2 /\ &0 < Xv` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. p2 < w$1 /\ abs(w$2) < &1
       ==> ns_p55l52_FN h lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1) (ns_p55l52_rXc Xa a p1)
             (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n) w = vec 0 /\
           ns_p55l52_UN lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1) (ns_p55l52_rXc Xa a p1)
             (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n) w = vec 0 /\
           ns_p55_V0Xm h n (ns_p55l52_UN lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1)
             (ns_p55l52_rXc Xa a p1) (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n)) w = vec 0 /\
           ns_p55_avgm (ns_p55l52_UN lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1)
             (ns_p55l52_rXc Xa a p1) (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n)) w = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `lam:real`; `Xv:real`; `cpatch:real`; `p1:real`; `p2:real`;
                   `Fp:real^2->real^1`; `U:real^2->real^1`; `ns_p55l52_rXk Xa a p1`;
                   `ns_p55l52_rXc Xa a p1`; `a pow 2`; `ns_p55l52_rXp Xv Xb`; `d:real`;
                   `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                   `(Fi:num->real^2->real^1) n`; `(Ui:num->real^2->real^1) n`;
                   `(w:real^2)$1`; `(w:real^2)$2`] NS_P55L52_UN_EXT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_PV_ZERO_VEC THEN
    ASM_REWRITE_TAC[ns_pv; ns_p55_V0Xm; ns_p55_avgm; LIFT_DROP; VECTOR_2] THEN
    ASM_REWRITE_TAC[GSYM ns_pv];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. Xv < w$1 /\ abs(w$2) < &1
       ==> ns_p55l52_PN h lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1) (ns_p55l52_rXc Xa a p1)
             (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n) w = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_PV_ZERO_VEC THEN
    MATCH_MP_TAC NS_P55L52_PN_EXT THEN
    MAP_EVERY EXISTS_TAC [`Xv:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                          `a pow 2`; `d:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_p55l52_oF; ns_p55l52_oU; ns_p55l52_oP] THEN
  MP_TAC(ISPECL [`d:real`; `ns_p55l52_rXp Xv Xb + &1`; `p2:real`;
                 `ns_p55l52_FN h lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1) (ns_p55l52_rXc Xa a p1)
                    (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n)`] NS_P55L52_BOUNDS_FROM_BJ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M1:real`) THEN
  MP_TAC(ISPECL [`d:real`; `ns_p55l52_rXp Xv Xb + &1`; `p2:real`;
                 `ns_p55l52_UN lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1) (ns_p55l52_rXc Xa a p1)
                    (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n)`] NS_P55L52_BOUNDS_FROM_BJ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M2:real`) THEN
  MP_TAC(ISPECL [`d:real`; `ns_p55l52_rXp Xv Xb + &1`; `Xv:real`;
                 `ns_p55l52_PN h lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1) (ns_p55l52_rXc Xa a p1)
                    (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n)`] NS_P55L52_BOUNDS_FROM_BJ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M3:real`) THEN
  MP_TAC(ISPECL [`d:real`; `ns_p55l52_rXp Xv Xb + &1`; `p2:real`;
                 `ns_p55_V0Xm h n (ns_p55l52_UN lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1)
                    (ns_p55l52_rXc Xa a p1) (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n))`]
    NS_P55L52_BOUNDS_FROM_BJ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M4:real`) THEN
  MP_TAC(ISPECL [`d:real`; `ns_p55l52_rXp Xv Xb + &1`; `p2:real`;
                 `ns_p55_avgm (ns_p55l52_UN lam cpatch p1 p2 (ns_p55l52_rXk Xa a p1)
                    (ns_p55l52_rXc Xa a p1) (ns_p55l52_rXp Xv Xb) n Fs Us (Fi n) (Ui n))`]
    NS_P55L52_BOUNDS_FROM_BJ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M5:real`) THEN
  EXISTS_TAC `max M1 (max M2 (max M3 (max M4 M5)))` THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
    ns_p55l52_has_const "iterated_partial" (concl th) &&
    is_forall (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* Lemma 5.2, the final conditions of order n.                                 *)
let NS_P55L52_FINAL = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps
     ==> ns_p55_final h p2 (ns_p55l52_rXm Xa a p1) (ns_p55l52_rXp Xv Xb) Fi Ui Pin
           (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
           (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
           (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55L52_FINAL_B) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL NS_P55L52_FINAL_A) THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f18: facts about the leading profile used by the order-1 stress: *)
(* Z_(-(1+h)) Fp vanishes beyond Xb (the heat profile is self-similar), the  *)
(* order-0 moment identity int_0^Xb x Z_(-(1+h)) Fp dx = 0 (from (4.28)),   *)
(* and the flatness of the order-1 angular stress tail at Xb.                *)
(* ========================================================================= *)

let NS_P55L52_HEAT_FP_FORM = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !X eta. Xb <= X /\ abs eta < &1
                 ==> ns_pv Fp X eta =
                     (cinf / sqrt(&2)) * X rpow (--(&1 + h)) * ns_heat_H h (&2 * ns_dd eta / X)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_LP_HEAT) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN ASM_REWRITE_TAC[ns_profE] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * X) = sqrt(&2) * X rpow (&1 / &2) /\ &0 < sqrt(&2) /\
                &0 < X rpow (&1 / &2) /\
                X rpow (--(&1 + h)) = X rpow (--(&1 / &2 + h)) / X rpow (&1 / &2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_MUL; RPOW_SQRT; REAL_LT_IMP_LE; SQRT_POS_LT; RPOW_POS_LT;
                 REAL_ARITH `&0 < &2`; GSYM RPOW_SUB] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t -> UNDISCH_TAC t)
   [`&0 < sqrt(&2)`; `&0 < X rpow (&1 / &2)`] THEN
  CONV_TAC REAL_FIELD);;

let NS_P55L52_HEAT_DERIV1 = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> ?H1. !s. &0 < s ==> (ns_heat_H h has_real_derivative H1 s) (atreal s)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_HEAT_H_DERIVATIVES) THEN
  DISCH_THEN(X_CHOOSE_THEN `Hd:num->real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(Hd:num->real->real) 1` THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `s:real`] o check (fun th ->
    ns_p55l52_has_const "has_real_derivative" (concl th))) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; ONE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ns_heat_H h`; `(Hd:num->real->real) (SUC 0) s`; `s:real`;
                 `{x:real | x > &0}`] HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
  REWRITE_TAC[IN_ELIM_THM; REAL_OPEN_HALFSPACE_GT; real_gt] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
  EXISTS_TAC `{s:real | &0 <= s}` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

(* Derivatives of the heat profile along the coordinate lines.                 *)
let NS_P55L52_LINE_DERIV_X = prove
 (`!(H:real->real) H1 c a d X.
     &0 < X /\ &0 < d /\ (!s. &0 < s ==> (H has_real_derivative H1 s) (atreal s))
     ==> ((\t. c * ((X + t) rpow a * H(d / (X + t)))) has_real_derivative
          c * (a * X rpow (a - &1) * H(d / X) - X rpow a * H1(d / X) * d / X pow 2))
         (atreal (&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
  SUBGOAL_THEN `((\t. X + t) has_real_derivative &1) (atreal (&0))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\t:real. (X:real)`; `&0`; `\t:real. t`; `&1`; `atreal (&0)`]
      HAS_REAL_DERIVATIVE_ADD) THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; HAS_REAL_DERIVATIVE_ID; REAL_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t. (X + t) rpow a) has_real_derivative a * X rpow (a - &1)) (atreal (&0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\t:real. (X:real) + t`; `&1`; `&0`; `a:real`] NS_SIM_RPOW_CHAIN) THEN
    ASM_REWRITE_TAC[REAL_ADD_RID; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t. d / (X + t)) has_real_derivative --(d / X pow 2)) (atreal (&0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\t:real. (d:real)`; `&0`; `\t:real. (X:real) + t`; `&1`; `&0`]
      HAS_REAL_DERIVATIVE_DIV_ATREAL) THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_ADD_RID] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t. (H:real->real)(d / (X + t))) has_real_derivative
                 --(d / X pow 2) * H1(d / X)) (atreal (&0))` ASSUME_TAC THENL
   [MP_TAC(INST [`H1:real->real`,`g':real->real`; `--((d:real) / (X:real) pow 2)`,`f':real`]
     (ISPECL [`\s:real. &0 < s`; `\t:real. (d:real) / ((X:real) + t)`; `H:real->real`]
      HAS_REAL_DERIVATIVE_CHAIN)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `&0` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[REAL_ADD_RID] THEN ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. ((X:real) + t) rpow a`; `a * (X:real) rpow (a - &1)`;
                 `\t. (H:real->real)((d:real) / ((X:real) + t))`; `--((d:real) / (X:real) pow 2) * (H1:real->real)(d / X)`; `&0`]
    HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD);;

let NS_P55L52_LINE_DERIV_ETA = prove
 (`!(H:real->real) H1 c B X eta.
     &0 < X /\ abs eta < &1 /\ (!s. &0 < s ==> (H has_real_derivative H1 s) (atreal s))
     ==> ((\t. c * (B * H(&2 * ns_dd (eta + t) / X))) has_real_derivative
          c * (B * (--(&4) * eta / X * H1(&2 * ns_dd eta / X))))
         (atreal (&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
  SUBGOAL_THEN `&0 < &2 * ns_dd eta / X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[ns_dd] THEN
    REWRITE_TAC[REAL_SUB_LT] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC REAL_POW_1_LT THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t. &2 * ns_dd (eta + t) / X) has_real_derivative --(&4) * eta / X)
                (atreal (&0))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_dd] THEN
    SUBGOAL_THEN `((\t. eta + t) has_real_derivative &1) (atreal (&0))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\t:real. (eta:real)`; `&0`; `\t:real. t`; `&1`; `atreal (&0)`]
        HAS_REAL_DERIVATIVE_ADD) THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; HAS_REAL_DERIVATIVE_ID; REAL_ADD_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\t:real. (eta:real) + t`; `&1`; `&0`; `2`]
      HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\t:real. &1`; `&0`; `\t:real. ((eta:real) + t) pow 2`;
                   `&2 * ((eta:real) + &0) pow (2 - 1) * &1`; `atreal (&0)`]
      HAS_REAL_DERIVATIVE_SUB) THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\t:real. &1 - ((eta:real) + t) pow 2`;
                   `&0 - &2 * ((eta:real) + &0) pow (2 - 1) * &1`;
                   `\t:real. (X:real)`; `&0`; `&0`] HAS_REAL_DERIVATIVE_DIV_ATREAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `&2` o MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(INST [`H1:real->real`,`g':real->real`; `--(&4) * eta / X`,`f':real`]
   (ISPECL [`\s:real. &0 < s`; `\t:real. &2 * ns_dd ((eta:real) + t) / X`; `H:real->real`]
    HAS_REAL_DERIVATIVE_CHAIN)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `&0` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RING);;

let NS_P55L52_ZERO_RIGHT = prove
 (`!f a b. a < b /\ f real_continuous_on real_interval[a,b] /\
           (!x. a < x /\ x <= b ==> f x = &0)
           ==> f a = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:real->real) real_continuous (atreal a within real_interval[a,b])`
  MP_TAC THENL
   [UNDISCH_TAC `(f:real->real) real_continuous_on real_interval[a,b]` THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `abs((f:real->real) a)` o
             REWRITE_RULE[REAL_CONTINUOUS_WITHINREAL; REALLIM_WITHINREAL]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM REAL_ABS_NZ]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a + min d (b - a) / &2`) THEN
  SUBGOAL_THEN `(f:real->real) (a + min d (b - a) / &2) = &0` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC);;

let NS_P55L52_LINE_X_ID = prove
 (`!X eta s. vector[X;eta] + s % basis 1 = vector[X + s; eta]:real^2 /\
             vector[X;eta] + s % basis 2 = vector[X; eta + s]:real^2`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC);;

(* Z_(-(1+h)) of the heat profile vanishes: beyond Xb, Z_(-(1+h)) Fp = 0.      *)
let NS_P55L52_ZA_OPEN = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !X eta. Xb < X /\ abs eta < &1
                 ==> ns_Zb h (--(&1 + h)) Fp (vector[X;eta]) = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_SMOOTH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_HEAT_FP_FORM) THEN
  MP_TAC(SPEC `h:real` NS_P55L52_HEAT_DERIV1) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `H1:real->real`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X /\ &0 < &2 * ns_dd eta` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &2`; ns_dd] THEN
    REWRITE_TAC[REAL_SUB_LT] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC REAL_POW_1_LT THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Fp:real^2->real^1) differentiable (at (vector[X;eta]))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN
    EXISTS_TAC `{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
    ASM_REWRITE_TAC[NS_P55L52_STRIP_OPEN; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative 1 (Fp:real^2->real^1) (vector[X;eta]) =
    lift((cinf / sqrt(&2)) *
         (--(&1 + h) * X rpow (--(&1 + h) - &1) * ns_heat_H h ((&2 * ns_dd eta) / X) -
          X rpow (--(&1 + h)) * H1((&2 * ns_dd eta) / X) * (&2 * ns_dd eta) / X pow 2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_PD_LINE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\t. (cinf / sqrt(&2)) * ((X + t) rpow (--(&1 + h)) *
                      ns_heat_H h ((&2 * ns_dd eta) / (X + t)))` THEN
    EXISTS_TAC `X - Xb` THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      REWRITE_TAC[NS_P55L52_LINE_X_ID; GSYM ns_pv] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`X + t:real`; `eta:real`] o check (fun th ->
        ns_p55l52_has_const "ns_heat_H" (concl th) && is_forall (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[real_div; REAL_MUL_ASSOC];
      MATCH_MP_TAC NS_P55L52_LINE_DERIV_X THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative 2 (Fp:real^2->real^1) (vector[X;eta]) =
    lift((cinf / sqrt(&2)) * (X rpow (--(&1 + h)) *
         (--(&4) * eta / X * H1(&2 * ns_dd eta / X))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_PD_LINE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\t. (cinf / sqrt(&2)) * (X rpow (--(&1 + h)) *
                      ns_heat_H h (&2 * ns_dd (eta + t) / X))` THEN
    EXISTS_TAC `&1 - abs eta` THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      REWRITE_TAC[NS_P55L52_LINE_X_ID; GSYM ns_pv] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta + t:real`] o check (fun th ->
        ns_p55l52_has_const "ns_heat_H" (concl th) && is_forall (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[REAL_MUL_ASSOC];
      MATCH_MP_TAC NS_P55L52_LINE_DERIV_ETA THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
    ns_p55l52_has_const "ns_heat_H" (concl th) && is_forall (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[ns_pv] THEN DISCH_TAC] THEN
  ASM_REWRITE_TAC[ns_Zb; VECTOR_2; LIFT_DROP] THEN
  SUBGOAL_THEN `X rpow (--(&1 + h) - &1) = X rpow (--(&1 + h)) / X` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_SUB] THEN REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * ns_dd eta) / X = &2 * ns_dd eta / X` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[real_div; REAL_MUL_LZERO] `!x y. x = &0 ==> x / y = &0`) THEN
  SUBGOAL_THEN `&0 < sqrt(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `A0 = ns_heat_H h (&2 * ns_dd eta / X)` THEN
  ABBREV_TAC `A1 = (H1:real->real) (&2 * ns_dd eta / X)` THEN
  ABBREV_TAC `XA = X rpow (--(&1 + h))` THEN
  REWRITE_TAC[ns_dd] THEN
  UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < sqrt(&2)` THEN CONV_TAC REAL_FIELD);;

let NS_P55L52_ZA_EXT = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !X eta. Xb <= X /\ abs eta < &1
                 ==> ns_Zb h (--(&1 + h)) Fp (vector[X;eta]) = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_SMOOTH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_ZA_OPEN) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `Xb < X` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(X:real) = Xb` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. ns_Zb h (--(&1 + h)) (Fp:real^2->real^1) (vector[x;eta])`;
                 `Xb:real`; `Xb + &1`] NS_P55L52_ZERO_RIGHT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P55L52_CONT_ZB THEN
    EXISTS_TAC `{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
    ASM_REWRITE_TAC[NS_P55L52_STRIP_OPEN; IN_ELIM_THM; VECTOR_2; IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_P55L52_HEAT_H1 = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> ?H1. (!s. &0 < s ==> (ns_heat_H h has_real_derivative H1 s) (atreal s)) /\
                (!s. &0 <= s ==> abs(H1 s) <= &1) /\
                (!s. &0 <= s ==> abs(ns_heat_H h s - &1) <= s)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_HEAT_H_DERIVATIVES) THEN
  DISCH_THEN(X_CHOOSE_THEN `Hd:num->real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(Hd:num->real->real) 1` THEN
  SUBGOAL_THEN `!s. &0 <= s ==> abs((Hd:num->real->real) 1 s) <= &1` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `product {k | k < 1} (\k. h + &k) * product {k | k < 1} (\k. &1 + h + &k)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> ns_p55l52_has_const "product" (concl th))) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[NS_PRODUCT_LT_1; REAL_ADD_RID] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &2) * (&1 + &1 / &2)` THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. &0 <= s ==> (ns_heat_H h has_real_derivative (Hd:num->real->real) 1 s)
                                  (atreal s within {s | &0 <= s})` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `s:real`] o check (fun th ->
      ns_p55l52_has_const "has_real_derivative" (concl th) && is_forall (concl th))) THEN
    ASM_REWRITE_TAC[ONE];
    ALL_TAC] THEN
  MP_TAC(SPEC `h:real` NS_HEAT_H_ZERO) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns_heat_H h`; `(Hd:num->real->real) 1 s`; `s:real`;
                   `{x:real | x > &0}`] HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
    REWRITE_TAC[IN_ELIM_THM; REAL_OPEN_HALFSPACE_GT; real_gt] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
    EXISTS_TAC `{s:real | &0 <= s}` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns_heat_H h`; `(Hd:num->real->real) 1`; `&0`; `s:real`]
      REAL_MVT_VERY_SIMPLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
      EXISTS_TAC `{s:real | &0 <= s}` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_REAL_INTERVAL] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `abs((Hd:num->real->real) 1 x) <= &1` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `x IN real_interval[&0,s]` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `ns_heat_H h s - ns_heat_H h (&0) = (Hd:num->real->real) 1 x * (s - &0)` THEN
    ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_TAC THEN ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * abs s` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ASM_REAL_ARITH_TAC]]);;

let NS_P55L52_PD2_HEAT = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) H1.
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     (!s. &0 < s ==> (ns_heat_H h has_real_derivative H1 s) (atreal s))
     ==> !X eta. Xb < X /\ abs eta < &1
                 ==> ns_peta Fp X eta =
                     (cinf / sqrt(&2)) * (X rpow (--(&1 + h)) *
                       (--(&4) * eta / X * H1(&2 * ns_dd eta / X)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_SMOOTH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_HEAT_FP_FORM) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(Fp:real^2->real^1) differentiable (at (vector[X;eta]))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN
    EXISTS_TAC `{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
    ASM_REWRITE_TAC[NS_P55L52_STRIP_OPEN; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_peta] THEN
  SUBGOAL_THEN
   `partial_derivative 2 (Fp:real^2->real^1) (vector[X;eta]) =
    lift((cinf / sqrt(&2)) * (X rpow (--(&1 + h)) *
         (--(&4) * eta / X * H1(&2 * ns_dd eta / X))))`
  (fun th -> REWRITE_TAC[th; LIFT_DROP]) THEN
  MATCH_MP_TAC NS_SIM_PD_LINE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  EXISTS_TAC `\t. (cinf / sqrt(&2)) * (X rpow (--(&1 + h)) *
                    ns_heat_H h (&2 * ns_dd (eta + t) / X))` THEN
  EXISTS_TAC `&1 - abs eta` THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    REWRITE_TAC[NS_P55L52_LINE_X_ID; GSYM ns_pv] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta + t:real`] o check (fun th ->
      ns_p55l52_has_const "ns_heat_H" (concl th) && is_forall (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[REAL_MUL_ASSOC];
    MATCH_MP_TAC NS_P55L52_LINE_DERIV_ETA THEN ASM_REWRITE_TAC[ETA_AX]]);;

(* The integral of the far-field power law H_inf = sqrt(2X) cinf X^-(1/2+h).      *)
let NS_P55L52_PINF_INT = prove
 (`!h cinf Y. &0 < h /\ h < &1 / &2 /\ &0 <= Y
     ==> ((\x. sqrt(&2 * x) * cinf * x rpow (--(&1 / &2 + h))) has_real_integral
          (sqrt(&2) * cinf * Y rpow (&1 - h) / (&1 - h))) (real_interval[&0,Y])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. sqrt(&2) * cinf * x rpow (&1 - h) / (&1 - h)`;
                 `\x. sqrt(&2 * x) * cinf * x rpow (--(&1 / &2 + h))`; `&0`; `Y:real`]
    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`x:real`; `&1 - h`] HAS_REAL_DERIVATIVE_RPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `sqrt(&2) * cinf / (&1 - h)` o
               MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      SUBGOAL_THEN `~(&1 - h = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `sqrt(&2 * x) = sqrt(&2) * x rpow (&1 / &2) /\ &0 < x rpow (&1 / &2) /\
                  x rpow (&1 - h - &1) = x rpow (&1 / &2) * x rpow (--(&1 / &2 + h))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_MUL; RPOW_SQRT; REAL_LT_IMP_LE; RPOW_POS_LT; GSYM RPOW_ADD] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(&1 - h = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < x rpow (&1 / &2)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_ZERO] THEN
  SUBGOAL_THEN `~(&1 - h = &0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_RZERO]);;

(* The order-0 identity at finite Y: L m(Y) = (1-h) eta I(Y) + dd d_eta-moment - eta Y DH(Y). *)
let NS_P55L52_ORD0_IDENT = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !Y eta. &0 < Y /\ abs eta < &1
         ==> ns_Lh h eta *
             real_integral (real_interval[&0,Y])
               (\x. x pow 1 * ns_Zb h (--(&1 + h)) Fp (vector[x;eta])) =
             (&1 - h) * eta *
             real_integral (real_interval[&0,Y])
               (\x. ns_profH Fp x eta - sqrt(&2 * x) * cinf * x rpow (--(&1 / &2 + h))) +
             ns_dd eta * real_integral (real_interval[&0,Y]) (\x. x pow 1 * ns_peta Fp x eta) -
             eta * Y * (ns_profH Fp Y eta - sqrt(&2 * Y) * cinf * Y rpow (--(&1 / &2 + h)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_SMOOTH) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `V = {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (V:real^2->bool) /\
                (!x. x IN real_interval[&0,Y] ==> vector[x;eta]:real^2 IN V)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[NS_P55L52_STRIP_OPEN; IN_REAL_INTERVAL; IN_ELIM_THM;
                                    VECTOR_2] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `--(&1 + h)`; `V:real^2->bool`; `Fp:real^2->real^1`; `Y:real`;
                 `eta:real`; `1`] NS_P55L52_ZB_WINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`h:real`; `cinf:real`; `Y:real`] NS_P55L52_PINF_INT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,Y])
      (\x. ns_profH (Fp:real^2->real^1) x eta - sqrt(&2 * x) * cinf * x rpow (--(&1 / &2 + h))) =
    &2 * real_integral (real_interval[&0,Y]) (\x. x pow 1 * ns_pv Fp x eta) -
    sqrt(&2) * cinf * Y rpow (&1 - h) / (&1 - h)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\x. ns_profH (Fp:real^2->real^1) x eta`;
                   `\x. sqrt(&2 * x) * cinf * x rpow (--(&1 / &2 + h))`;
                   `real_interval[&0,Y]`] REAL_INTEGRAL_SUB) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ns_profH] THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
        NS_P55L52_CONT_TAC;
        REWRITE_TAC[real_integrable_on] THEN ASM_MESON_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`\x. x pow 1 * ns_pv (Fp:real^2->real^1) x eta`; `&2`; `real_interval[&0,Y]`]
      REAL_INTEGRAL_LMUL) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; ns_profH; REAL_POW_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * Y) = sqrt(&2) * Y rpow (&1 / &2) /\ &0 < sqrt(&2) /\
                &0 < Y rpow (&1 / &2) /\
                Y rpow (&1 - h) = Y * Y rpow (&1 / &2) * Y rpow (--(&1 / &2 + h))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SQRT_MUL; RPOW_SQRT; REAL_LT_IMP_LE];
      MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[RPOW_POS_LT];
      ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM REAL_POW_1] THEN
      REWRITE_TAC[GSYM RPOW_POW] THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_profH] THEN
  SUBGOAL_THEN `~(ns_Lh h eta = &0) /\ ~(&1 - h = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_Lh] THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x < &1 ==> ~(&1 - x = &0)`) THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&2 * h * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> UNDISCH_TAC t) [`~(ns_Lh h eta = &0)`; `~(&1 - h = &0)`] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN CONV_TAC REAL_FIELD);;

let NS_P55L52_LIM_NRPOW = prove
 (`!h. &0 < h ==> ((\n. &n rpow (--h)) ---> &0) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\n. &n rpow (--h)) = (\n. inv(&n) rpow h)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RPOW_NEG; RPOW_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`sequentially`; `\n. inv(&n)`; `&0`; `h:real`] REALLIM_RPOW) THEN
  REWRITE_TAC[REALLIM_1_OVER_N; RPOW_ZERO] THEN
  SUBGOAL_THEN `~(h = &0)` (fun th -> REWRITE_TAC[th]) THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* Beyond Xb: |Y (H - H_inf)(Y)| <= 2 sqrt 2 cinf Y^-h.                          *)
let NS_P55L52_DH_BOUND = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !Y eta. Xb <= Y /\ abs eta < &1
                 ==> abs(Y * (ns_profH Fp Y eta - sqrt(&2 * Y) * cinf * Y rpow (--(&1 / &2 + h))))
                     <= &2 * sqrt(&2) * cinf * Y rpow (--h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_HEAT_FP_FORM) THEN
  MP_TAC(SPEC `h:real` NS_P55L52_HEAT_H1) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `H1:real->real` STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 * ns_dd eta / Y /\ &2 * ns_dd eta / Y <= &2 / Y` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_dd; real_div] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
      REWRITE_TAC[REAL_SUB_LE] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_POS] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
      MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_heat_H h (&2 * ns_dd eta / Y) - &1) <= &2 / Y` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * ns_dd eta / Y` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * Y) = sqrt(&2) * Y rpow (&1 / &2) /\ &0 < sqrt(&2) /\
                &0 < Y rpow (&1 / &2) /\ &0 < Y rpow (--h) /\
                Y rpow (--(&1 + h)) = Y rpow (--h) / Y /\
                Y rpow (--(&1 / &2 + h)) = Y rpow (--h) / Y rpow (&1 / &2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SQRT_MUL; RPOW_SQRT; REAL_LT_IMP_LE];
      MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[RPOW_POS_LT];
      ASM_SIMP_TAC[RPOW_POS_LT];
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_POW_1] THEN
      REWRITE_TAC[GSYM RPOW_POW] THEN ASM_SIMP_TAC[GSYM RPOW_SUB] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[GSYM RPOW_SUB] THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_profH] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Y:real`; `eta:real`] o check (fun th ->
    ns_p55l52_has_const "ns_heat_H" (concl th) && is_forall (concl th) &&
    ns_p55l52_has_const "ns_pv" (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `Y * (&2 * Y * cinf / sqrt (&2) * Y rpow --h / Y * ns_heat_H h (&2 * ns_dd eta / Y) -
         (sqrt(&2) * Y rpow (&1 / &2)) * cinf * Y rpow --h / Y rpow (&1 / &2)) =
    (sqrt(&2) * cinf * Y rpow --h) * (Y * (ns_heat_H h (&2 * ns_dd eta / Y) - &1))`
  SUBST1_TAC THENL
   [MAP_EVERY (fun t -> UNDISCH_TAC t) [`&0 < Y`; `&0 < sqrt(&2)`; `&0 < Y rpow (&1 / &2)`] THEN
    SUBGOAL_THEN `sqrt(&2) pow 2 = &2` MP_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs(sqrt(&2)) = sqrt(&2) /\ abs cinf = cinf /\
                abs(Y rpow --h) = Y rpow --h /\ abs Y = Y`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[REAL_ABS_REFL] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `Y * abs(ns_heat_H h (&2 * ns_dd eta / Y) - &1) <= &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Y * &2 / Y` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      UNDISCH_TAC `&0 < Y` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(sqrt(&2) * cinf * Y rpow --h) * &2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    REAL_ARITH_TAC]);;

let NS_P55L52_ABS_MUL_LE = prove
 (`!a b. &0 <= a /\ abs b <= &1 ==> abs(a * b) <= a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= a ==> abs a = a`] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[]);;

(* |x d_eta Fp| <= 4 (cinf/sqrt 2) x^-(1+h) beyond Xb.                          *)
let NS_P55L52_PETA_BOUND = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !x e. Xb < x /\ abs e < &1
               ==> abs(x pow 1 * ns_peta Fp x e) <=
                   &4 * (cinf / sqrt(&2)) * x rpow (--(&1 + h))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  MP_TAC(SPEC `h:real` NS_P55L52_HEAT_H1) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `H1:real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`; `H1:real->real`]
    NS_P55L52_PD2_HEAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_POW_1] THEN
  SUBGOAL_THEN `&0 < x /\ &0 < sqrt(&2) /\ &0 < x rpow (--(&1 + h)) /\
                &0 <= &2 * ns_dd e / x` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ns_dd; real_div] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_SUB_LE] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
        MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((H1:real->real) (&2 * ns_dd e / x)) <= &1` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall (concl th) && ns_p55l52_has_const "real_abs" (concl th) &&
      not(ns_p55l52_has_const "ns_heat_H" (concl th)))) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x * cinf / sqrt (&2) * x rpow --(&1 + h) * -- &4 * e / x * H1 (&2 * ns_dd e / x) =
    (&4 * (cinf / sqrt(&2)) * x rpow (--(&1 + h))) * (--e * (H1:real->real) (&2 * ns_dd e / x))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_ABS_MUL_LE THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_DIV];
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

(* int_n^m x^-(1+h) dx = (n^-h - m^-h) / h.                                        *)
let NS_P55L52_TAIL_INT = prove
 (`!h n m. &0 < h /\ &0 < n /\ n <= m
           ==> ((\x. x rpow (--(&1 + h))) has_real_integral
                ((n rpow (--h) - m rpow (--h)) / h)) (real_interval[n,m])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. --(x rpow (--h)) / h`; `\x. x rpow (--(&1 + h))`; `n:real`; `m:real`]
    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MP_TAC(SPECL [`x:real`; `--h`] HAS_REAL_DERIVATIVE_RPOW) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_REAL_DERIVATIVE_NEG) THEN
    DISCH_THEN(MP_TAC o SPEC `inv h` o MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; real_div] THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `--h - &1 = --(&1 + h)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_P55L52_I_DECOMP = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !Y e. &0 <= Y /\ abs e < &1
         ==> real_integral (real_interval[&0,Y])
               (\x. ns_profH Fp x e - sqrt(&2 * x) * cinf * x rpow (--(&1 / &2 + h))) =
             &2 * real_integral (real_interval[&0,Y]) (\x. x pow 1 * ns_pv Fp x e) -
             sqrt(&2) * cinf * Y rpow (&1 - h) / (&1 - h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_SMOOTH) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `V = {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (V:real^2->bool) /\
                (!x. x IN real_interval[&0,Y] ==> vector[x;e]:real^2 IN V)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[NS_P55L52_STRIP_OPEN; IN_REAL_INTERVAL; IN_ELIM_THM;
                                    VECTOR_2] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `cinf:real`; `Y:real`] NS_P55L52_PINF_INT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`\x. ns_profH (Fp:real^2->real^1) x e`;
                 `\x. sqrt(&2 * x) * cinf * x rpow (--(&1 / &2 + h))`;
                 `real_interval[&0,Y]`] REAL_INTEGRAL_SUB) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ns_profH] THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      NS_P55L52_CONT_TAC;
      REWRITE_TAC[real_integrable_on] THEN ASM_MESON_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`\x. x pow 1 * ns_pv (Fp:real^2->real^1) x e`; `&2`; `real_interval[&0,Y]`]
    REAL_INTEGRAL_LMUL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; ns_profH; REAL_POW_1] THEN REAL_ARITH_TAC);;

let NS_P55L52_I_LIM = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !e. abs e < &1
         ==> ((\n. real_integral (real_interval[&0,&n])
                     (\x. ns_profH Fp x e - sqrt(&2 * x) * cinf * x rpow (--(&1 / &2 + h))))
              ---> &0) sequentially`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `e:real` o MATCH_MP NS_P55L52_LP_MOMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\X. ns_profH (Fp:real^2->real^1) X e -
                       sqrt(&2 * X) * cinf * X rpow (--(&1 / &2 + h))`; `&0`]
    NS_REAL_INTEGRAL_HALFLINE_LIM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REALLIM_POSINFINITY_SEQUENTIALLY) THEN
  REWRITE_TAC[]);;

let NS_P55L52_NRPOW_MONO = prove
 (`!h a b. &0 < h /\ &0 < a /\ a <= b ==> b rpow (--h) <= a rpow (--h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]);;

let NS_P55L52_CAUCHY_ARITH = prove
 (`!K h a b ep. &0 < K /\ &0 < h /\ &0 <= b /\ a < ep * h / K ==> K * ((a - b) / h) < ep`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `K * ((a - b) / h) = (K / h) * (a - b) /\ ep = (K / h) * (ep * h / K)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MAP_EVERY (fun t -> UNDISCH_TAC t) [`&0 < K`; `&0 < h`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]);;

(* Uniform Cauchy property of the eta-derivative moments.                       *)
let NS_P55L52_MOMETA_CAUCHY = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !ep. &0 < ep
         ==> ?N. !m n e. N <= m /\ N <= n /\ abs e < &1
                 ==> abs(real_integral (real_interval[&0,&m]) (\x. x pow 1 * ns_peta Fp x e) -
                         real_integral (real_interval[&0,&n]) (\x. x pow 1 * ns_peta Fp x e))
                     < ep`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_SMOOTH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_PETA_BOUND) THEN
  X_GEN_TAC `ep:real` THEN DISCH_TAC THEN
  ABBREV_TAC `K = &4 * (cinf / sqrt(&2))` THEN
  SUBGOAL_THEN `&0 < K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &4`] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `h:real` NS_P55L52_LIM_NRPOW) THEN ASM_REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `ep * h / K`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  MP_TAC(SPEC `Xb + &1` REAL_ARCH_SIMPLE) THEN DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  EXISTS_TAC `N1 + N2:num` THEN
  SUBGOAL_THEN
   `!m n e. N1 + N2 <= n /\ n <= m /\ abs e < &1
      ==> abs(real_integral (real_interval[&0,&m]) (\x. x pow 1 * ns_peta (Fp:real^2->real^1) x e) -
              real_integral (real_interval[&0,&n]) (\x. x pow 1 * ns_peta Fp x e)) < ep`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(N1:num) <= n /\ (N2:num) <= n` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `N1 + N2:num` THEN
      ASM_REWRITE_TAC[LE_ADD; LE_ADDR];
      ALL_TAC] THEN
    SUBGOAL_THEN `Xb + &1 <= &n /\ &n <= &m` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N2` THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LE];
        ASM_REWRITE_TAC[REAL_OF_NUM_LE]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN real_interval[&0,&m]
                      ==> vector[x;e]:real^2 IN {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL; IN_ELIM_THM; VECTOR_2] THEN
      REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(\x. x pow 1 * ns_peta (Fp:real^2->real^1) x e)
                  real_integrable_on real_interval[&0,&m]` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      ABBREV_TAC `V = {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
      SUBGOAL_THEN `open (V:real^2->bool)` ASSUME_TAC THENL
       [EXPAND_TAC "V" THEN REWRITE_TAC[NS_P55L52_STRIP_OPEN]; ALL_TAC] THEN
      NS_P55L52_CONT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x. x pow 1 * ns_peta (Fp:real^2->real^1) x e`; `&0`; `&m`; `&n`]
      REAL_INTEGRAL_COMBINE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_ARITH `(a + b) - a:real = b`] THEN
    MP_TAC(SPECL [`h:real`; `&n`; `&m`] NS_P55L52_TAIL_INT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&n,&m]) (\x. K * x rpow (--(&1 + h)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
        MAP_EVERY EXISTS_TAC [`&0`; `&m`] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN REWRITE_TAC[real_integrable_on] THEN
        ASM_MESON_TAC[];
        X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
        EXPAND_TAC "K" THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[BETA_RULE(MATCH_MP REAL_INTEGRAL_LMUL
      (MATCH_MP HAS_REAL_INTEGRAL_INTEGRABLE th))]) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
    SUBGOAL_THEN `abs(&n rpow (--h) - &0) < ep * h / K /\ &0 <= &m rpow (--h)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS]];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_P55L52_CAUCHY_ARITH THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(ARITH_RULE `n <= m \/ m <= n:num`) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The eta-derivative moments tend to 0 (derivative of the vanishing limit).      *)
let NS_P55L52_MOMETA_LIM = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !eta. abs eta < &1
         ==> ((\n. real_integral (real_interval[&0,&n]) (\x. x pow 1 * ns_peta Fp x eta))
              ---> &0) sequentially`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_SMOOTH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_I_DECOMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_I_LIM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_MOMETA_CAUCHY) THEN
  X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
  ABBREV_TAC `s = real_interval(--(&1),&1)` THEN
  SUBGOAL_THEN `!e. e IN s <=> abs e < &1` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `f = \n e. real_integral (real_interval[&0,&n])
                    (\x. ns_profH (Fp:real^2->real^1) x e -
                         sqrt(&2 * x) * cinf * x rpow (--(&1 / &2 + h)))` THEN
  ABBREV_TAC `f' = \n e. &2 * real_integral (real_interval[&0,&n])
                    (\x. x pow 1 * ns_peta (Fp:real^2->real^1) x e)` THEN
  (* the derivatives *)
  SUBGOAL_THEN `!n e. e IN s ==> ((f:num->real->real) n has_real_derivative f' n e)
                                   (atreal e within s)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\e'. &2 * real_integral (real_interval[&0,&n])
                       (\x. x pow 1 * ns_pv (Fp:real^2->real^1) x e') -
                     sqrt(&2) * cinf * &n rpow (&1 - h) / (&1 - h)` THEN
    EXISTS_TAC `&1 - abs e` THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `e':real` THEN DISCH_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        ns_p55l52_has_const "ns_profH" (concl th) && is_forall (concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        ns_p55l52_has_const "real_sub" (concl th) &&
        not(ns_p55l52_has_const "sequentially" (concl th)))) THEN
      REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "f'" THEN REWRITE_TAC[] THEN
      MP_TAC(SPEC `d0:real` NS_P55L52_STRIP_PROPS) THEN
      ASM_REWRITE_TAC[NS_P55L52_STAR] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}`; `Fp:real^2->real^1`; `1`;
                     `&n`; `e:real`] NS_P55L52_WMOM_DERIV) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[REAL_POS; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `&2` o MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
      DISCH_THEN(MP_TAC o C CONJ (ISPECL [`sqrt(&2) * cinf * &n rpow (&1 - h) / (&1 - h)`;
                                          `atreal e`] HAS_REAL_DERIVATIVE_CONST)) THEN
      DISCH_THEN(MP_TAC o MATCH_MP HAS_REAL_DERIVATIVE_SUB) THEN
      REWRITE_TAC[REAL_SUB_RZERO]];
    ALL_TAC] THEN
  (* the uniform limit of the derivatives *)
  SUBGOAL_THEN
   `?gl:real->real^1. !ep. &0 < ep
        ==> ?N. !n x. N <= n /\ x IN s ==> dist(lift((f':num->real->real) n x),gl x) < ep`
  (X_CHOOSE_TAC `gl:real->real^1`) THENL
   [MP_TAC(ISPECL [`\x:real. x IN s`; `\n x. lift((f':num->real->real) n x)`]
      UNIFORMLY_CONVERGENT_EQ_CAUCHY) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `ep:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ep / &2` o check (fun th ->
      ns_p55l52_has_const "ns_peta" (concl th) && is_forall (concl th) &&
      length(fst(strip_forall(concl th))) = 1)) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
    REPEAT STRIP_TAC THEN EXPAND_TAC "f'" THEN REWRITE_TAC[DIST_LIFT] THEN
    REWRITE_TAC[REAL_ARITH `&2 * a - &2 * b = &2 * (a - b)`; REAL_ABS_MUL; REAL_ABS_NUM] THEN
    MATCH_MP_TAC(REAL_ARITH `x < ep / &2 ==> &2 * x < ep`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real->bool`; `f:num->real->real`; `f':num->real->real`;
                 `\x. drop((gl:real->real^1) x)`] HAS_REAL_DERIVATIVE_SEQUENCE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[IS_REALINTERVAL_INTERVAL];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `ep:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ep:real` o check (fun th ->
        ns_p55l52_has_const "distance" (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
      REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[GE]) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:real`]) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[dist; GSYM DROP_SUB; LIFT_DROP; NORM_1] THEN
      REWRITE_TAC[DROP_SUB; LIFT_DROP] THEN REAL_ARITH_TAC;
      EXISTS_TAC `eta:real` THEN EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "f" THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:real->real`) THEN
  SUBGOAL_THEN `!x. x IN s ==> (g:real->real) x = &0` ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
    EXISTS_TAC `\n. (f:num->real->real) n x` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      EXPAND_TAC "f" THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        ns_p55l52_has_const "sequentially" (concl th) &&
        ns_p55l52_has_const "ns_profH" (concl th))) THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop((gl:real->real^1) eta) = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    EXISTS_TAC `g:real->real` THEN EXISTS_TAC `eta:real` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`g:real->real`; `drop((gl:real->real^1) eta)`; `eta:real`; `s:real->bool`]
        HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN REWRITE_TAC[REAL_OPEN_REAL_INTERVAL];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
        ns_p55l52_has_const "has_real_derivative" (concl th) &&
        can (find_term (fun t -> t = `g:real->real`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
      EXISTS_TAC `\x:real. &0` THEN EXISTS_TAC `&1 - abs eta` THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  (* f' n eta -> 0 *)
  SUBGOAL_THEN `((\n. (f':num->real->real) n eta) ---> &0) sequentially` MP_TAC THENL
   [REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN X_GEN_TAC `ep:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ep:real` o check (fun th ->
      ns_p55l52_has_const "distance" (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `eta:real`] o check (fun th ->
      ns_p55l52_has_const "distance" (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `drop((gl:real->real^1) eta) = &0` THEN
    REWRITE_TAC[dist; NORM_1; DROP_SUB; LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXPAND_TAC "f'" THEN REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(&2)` o MATCH_MP REALLIM_LMUL) THEN
  REWRITE_TAC[REAL_MUL_ASSOC; REAL_MUL_RZERO] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[REAL_MUL_LID; ETA_AX]);;

let NS_P55L52_LIM3 = prove
 (`!(A:num->real) B C a b c.
     (A ---> &0) sequentially /\ (B ---> &0) sequentially /\ (C ---> &0) sequentially
     ==> ((\n. a * A n + b * B n - c * C n) ---> &0) sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `a:real` (MATCH_MP REALLIM_LMUL
    (ASSUME `((A:num->real) ---> &0) sequentially`))) THEN
  MP_TAC(SPEC `b:real` (MATCH_MP REALLIM_LMUL
    (ASSUME `((B:num->real) ---> &0) sequentially`))) THEN
  MP_TAC(SPEC `c:real` (MATCH_MP REALLIM_LMUL
    (ASSUME `((C:num->real) ---> &0) sequentially`))) THEN
  REWRITE_TAC[REAL_MUL_RZERO] THEN REPEAT DISCH_TAC THEN
  MP_TAC(MATCH_MP REALLIM_SUB (CONJ
    (ASSUME `((\x. b * (B:num->real) x) ---> &0) sequentially`)
    (ASSUME `((\x. c * (C:num->real) x) ---> &0) sequentially`))) THEN
  REWRITE_TAC[REAL_SUB_REFL] THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP REALLIM_ADD (CONJ
    (ASSUME `((\x. a * (A:num->real) x) ---> &0) sequentially`)
    (ASSUME `((\x. b * (B:num->real) x - c * C x) ---> &0) sequentially`))) THEN
  REWRITE_TAC[REAL_ADD_LID]);;

(* The order-0 moment identity int_0^Xb x Z_(-(1+h)) Fp = 0 (from (4.28)).        *)
let NS_P55L52_ORDER0_IDENTITY = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !eta. abs eta < &1
               ==> real_integral (real_interval[&0,Xb])
                     (\x. x * ns_Zb h (--(&1 + h)) Fp (vector[x;eta])) = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_SMOOTH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_ZA_EXT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_ORD0_IDENT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_I_LIM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_MOMETA_LIM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_DH_BOUND) THEN
  X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
  ABBREV_TAC `mz = \Y. real_integral (real_interval[&0,Y])
                    (\x. x pow 1 * ns_Zb h (--(&1 + h)) (Fp:real^2->real^1) (vector[x;eta]))` THEN
  SUBGOAL_THEN `!Y. Xb <= Y ==> (mz:real->real) Y = mz Xb` ASSUME_TAC THENL
   [X_GEN_TAC `Y:real` THEN DISCH_TAC THEN EXPAND_TAC "mz" THEN REWRITE_TAC[] THEN
    ABBREV_TAC `V = {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
    MP_TAC(SPEC `d0:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x. x IN real_interval[&0,Y] ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
     [EXPAND_TAC "V" THEN REWRITE_TAC[IN_REAL_INTERVAL; IN_ELIM_THM; VECTOR_2] THEN
      REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x. x pow 1 * ns_Zb h (--(&1 + h)) (Fp:real^2->real^1) (vector[x;eta])`;
                   `&0`; `Y:real`; `Xb:real`] REAL_INTEGRAL_COMBINE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC(REAL_ARITH `b = &0 ==> a + b = a`) THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `real_integral (real_interval[Xb,Y]) (\x:real. &0)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ENTIRE] THEN DISJ2_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall (concl th) &&
      length(fst(strip_forall(concl th))) = 2 &&
      ns_p55l52_has_const "ns_Zb" (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\n. ns_Lh h eta * (mz:real->real) (&n)) ---> &0) sequentially` ASSUME_TAC THENL
   [MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC
     `\n. (&1 - h) * eta *
          real_integral (real_interval[&0,&n])
            (\x. ns_profH (Fp:real^2->real^1) x eta -
                 sqrt(&2 * x) * cinf * x rpow (--(&1 / &2 + h))) +
          ns_dd eta * real_integral (real_interval[&0,&n]) (\x. x pow 1 * ns_peta Fp x eta) -
          eta * (&n * (ns_profH Fp (&n) eta -
                       sqrt(&2 * &n) * cinf * (&n) rpow (--(&1 / &2 + h))))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN EXPAND_TAC "mz" THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`&n:real`; `eta:real`] o check (fun th ->
        ns_p55l52_has_const "ns_Lh" (concl th) && is_forall (concl th))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN UNDISCH_TAC `1 <= n` THEN ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_P55L52_LIM3 THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `!f. (f ---> &0) sequentially ==> ((\n. eta * f n) ---> &0) sequentially`
      MATCH_MP_TAC THENL
       [REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o MATCH_MP REALLIM_LMUL) THEN
        REWRITE_TAC[REAL_MUL_RZERO];
        ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
    EXISTS_TAC `\n. &2 * sqrt(&2) * cinf * &n rpow (--h)` THEN CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
      MP_TAC(SPEC `Xb:real` REAL_ARCH_SIMPLE) THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
      EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        ns_p55l52_has_const "sqrt" (concl th) && is_forall (concl th) &&
        ns_p55l52_has_const "real_abs" (concl th) &&
        not(ns_p55l52_has_const "sequentially" (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N` THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE];
      ALL_TAC] THEN
    MP_TAC(SPEC `h:real` NS_P55L52_LIM_NRPOW) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `&2 * sqrt(&2) * cinf` o MATCH_MP REALLIM_LMUL) THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Lh h eta * (mz:real->real) Xb = &0` MP_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
    EXISTS_TAC `\n. ns_Lh h eta * (mz:real->real) (&n)` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\n:num. ns_Lh h eta * (mz:real->real) Xb` THEN
    REWRITE_TAC[REALLIM_CONST; EVENTUALLY_SEQUENTIALLY] THEN
    MP_TAC(SPEC `Xb:real` REAL_ARCH_SIMPLE) THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_Lh h eta = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Lh] THEN MATCH_MP_TAC(REAL_ARITH `x < &1 ==> ~(&1 - x = &0)`) THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&2 * h * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ENTIRE] THEN EXPAND_TAC "mz" THEN REWRITE_TAC[REAL_POW_1]);;

(* The flatness of the order-1 angular stress tail at Xb relative to |T0|       *)
(* (proved, modulo one lemma, in the final fragment): with                       *)
(* G(X, eta) = -(int_X^Xb x Z^[2]_(-(1+h)) Fp (x, eta) dx) / X, every derivative  *)
(* of G is O(|T0| delta^-N) near Xb.                                             *)
let ns_p55l52_tflat = new_definition
 `ns_p55l52_tflat h Xa Xb (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) <=>
    ?Xs. Xa < Xs /\ Xs < Xb /\
         !l. ALL (\i. 1 <= i /\ i <= 2) l
             ==> ?C N. !X eta. Xs < X /\ X < Xb /\ abs eta < &1
                   ==> norm(iterated_partial l
                              (\w:real^2. lift(--(real_integral (real_interval[w$1,Xb])
                                 (\x. x * ns_p55_Z2 h (--(&1 + h)) Fp (vector[x; w$2])) /
                                 w$1)))
                              (vector[X; eta]))
                       <= C * sqrt(ns_profT0th h Fp U X eta pow 2 +
                                   ns_profT0z h Fp U Pi X eta pow 2) *
                          min (&1) (min (log(X / Xa)) (log(Xb / X))) rpow (--(&N))`;;

(* ========================================================================= *)
(* Fragment f19: the order-n residuals (5.9) and stresses of the            *)
(* construction: smoothness, averaged forms, vanishing near the axis.        *)
(* ========================================================================= *)

let NS_P55L52_RTH_RZ_SMOOTH = prove
 (`!h n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) V.
     &0 < h /\ h < &1 / &2 /\ open V /\ NS_P55L52_STAR V /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\
     (!i. i <= n ==> smooth_map_on V (Fs i) /\ smooth_map_on V (Us i)) /\
     smooth_map_on V (Ps n)
     ==> smooth_map_on V (\w. lift(ns_p55_rth h Fs Us n (w$1) (w$2))) /\
         smooth_map_on V (\w. lift(ns_p55_rz h Us Ps n (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `V:real^2->bool`] NS_P55L52_L_NZ_ON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i <= n ==> smooth_map_on V (ns_p55_V0Xm h i ((Us:num->real^2->real^1) i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `i:num`; `V:real^2->bool`; `(Us:num->real^2->real^1) i`]
      NS_P55L52_V0X_SMOOTH) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55_rth; ns_p55_rz; NS_P55L52_VEC2_ETA; NS_P55L52_V0X_W; NS_P55L52_PXX_W;
              NS_P55L52_PX_W; NS_P55L52_PV_W] THEN
  SUBGOAL_THEN
   `smooth_map_on V
     (\w:real^2. lift(sum(0..n) (\i.
         drop(ns_p55_V0Xm h i ((Us:num->real^2->real^1) i) w) *
         (w$1 * drop(partial_derivative 1 ((Fs:num->real^2->real^1) (n - i)) w) +
          drop(Fs (n - i) w)) +
         drop(Us i w) * ns_Zb h (--(&1 + h) + ns_p55_lam h (n - i)) (Fs (n - i)) w))) /\
    smooth_map_on V
     (\w:real^2. lift(sum(0..n) (\i.
         drop(ns_p55_V0Xm h i ((Us:num->real^2->real^1) i) w) * w$1 *
         drop(partial_derivative 1 (Us (n - i)) w) +
         drop(Us i w) * ns_Zb h (--(&1 / &2 + h) + ns_p55_lam h (n - i)) (Us (n - i)) w)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_SMOOTH_SUM THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    (SUBGOAL_THEN `(i:num) <= n /\ (n:num) - i <= n` STRIP_ASSUME_TAC THENL
      [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN
      `smooth_map_on V (ns_p55_V0Xm h i ((Us:num->real^2->real^1) i)) /\
       smooth_map_on V ((Us:num->real^2->real^1) i) /\
       smooth_map_on V ((Fs:num->real^2->real^1) (n - i)) /\
       smooth_map_on V ((Us:num->real^2->real^1) (n - i)) /\
       smooth_map_on V (partial_derivative 1 ((Fs:num->real^2->real^1) (n - i))) /\
       smooth_map_on V (partial_derivative 1 ((Us:num->real^2->real^1) (n - i))) /\
       smooth_map_on V (\w:real^2. lift(ns_Zb h (--(&1 + h) + ns_p55_lam h (n - i))
                                     ((Fs:num->real^2->real^1) (n - i)) w)) /\
       smooth_map_on V (\w:real^2. lift(ns_Zb h (--(&1 / &2 + h) + ns_p55_lam h (n - i))
                                     ((Us:num->real^2->real^1) (n - i)) w))`
     STRIP_ASSUME_TAC THENL
      [ASM_SIMP_TAC[NS_SIM_ZB_SMOOTH; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
     NS_P55L52_SMOOTH_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on V ((Fs:num->real^2->real^1) n) /\ smooth_map_on V ((Us:num->real^2->real^1) n) /\
    smooth_map_on V (\w:real^2. lift(ns_Tb h (--(&1 + h) + ns_p55_lam h n) (Fs n) w)) /\
    smooth_map_on V (\w:real^2. lift(ns_Tb h (--(&1 / &2 + h) + ns_p55_lam h n) (Us n) w)) /\
    smooth_map_on V (\w:real^2. lift(ns_Zb h (--(&1 + &2 * h) + ns_p55_lam h n)
                                  ((Ps:num->real^2->real^1) n) w)) /\
    smooth_map_on V (\w:real^2. lift(drop(partial_derivative 1 (partial_derivative 1 (Fs n)) w))) /\
    smooth_map_on V (\w:real^2. lift(drop(partial_derivative 1 (partial_derivative 1 (Us n)) w))) /\
    smooth_map_on V (\w:real^2. lift(drop(partial_derivative 1 (Fs n) w))) /\
    smooth_map_on V (\w:real^2. lift(drop(partial_derivative 1 (Us n) w)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_REFL; NS_SIM_TB_SMOOTH; NS_SIM_ZB_SMOOTH; LIFT_DROP; ETA_AX;
                 SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THEN NS_P55L52_SMOOTH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `smooth_map_on V (\w:real^2. lift(ns_p55_Z2 h (--(&1 + h) + ns_p55_lam h (n - 1))
                                 ((Fs:num->real^2->real^1) (n - 1)) w)) /\
    smooth_map_on V (\w:real^2. lift(ns_p55_Z2 h (--(&1 / &2 + h) + ns_p55_lam h (n - 1))
                                 ((Us:num->real^2->real^1) (n - 1)) w))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_p55_Z2; ETA_AX] THEN CONJ_TAC THEN MATCH_MP_TAC NS_SIM_ZB_SMOOTH THEN
    ASM_SIMP_TAC[NS_SIM_ZB_SMOOTH; ARITH_RULE `n - 1 <= n`];
    ALL_TAC] THEN
  CONJ_TAC THEN NS_P55L52_SMOOTH_TAC);;

(* The stresses as radial averages.                                            *)
let NS_P55L52_AVG_AT0 = prove
 (`!(g:real^2->real^1) eta. (!e. g(vector[&0;e]) = vec 0) ==> ns_avg g (&0) eta = &0`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_avg; ns_pv; REAL_MUL_RZERO; DROP_VEC] THEN
  REWRITE_TAC[REAL_INTEGRAL_0]);;

let NS_P55L52_STRESS_AVG = prove
 (`!h n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) V X eta.
     open V /\ NS_P55L52_STAR V /\
     smooth_map_on V (\w. lift(w$1 * ns_p55_rth h Fs Us n (w$1) (w$2))) /\
     smooth_map_on V (\w. lift(ns_p55_rz h Us Ps n (w$1) (w$2))) /\
     vector[X;eta] IN V /\ &0 <= X
     ==> ns_p55_Tth h Fs Us n X eta =
         --(ns_avg (\w. lift(w$1 * ns_p55_rth h Fs Us n (w$1) (w$2))) X eta) /\
         ns_p55_Tz h Us Ps n X eta =
         --(X * ns_avg (\w. lift(ns_p55_rz h Us Ps n (w$1) (w$2))) X eta) / sqrt(&2 * X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55_Tth; ns_p55_Tz] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\w:real^2. lift(w$1 * ns_p55_rth h Fs Us n (w$1) (w$2))`;
                 `X:real`; `eta:real`] NS_P55L52_DAT_VALUE) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\w:real^2. lift(ns_p55_rz h Us Ps n (w$1) (w$2))`;
                 `X:real`; `eta:real`] NS_P55L52_DAT_VALUE) THEN
  ASM_REWRITE_TAC[ns_pv; LIFT_DROP; VECTOR_2] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  ASM_CASES_TAC `X = &0` THENL
   [ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_RZERO; REAL_NEG_0] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[REAL_NEG_EQ_0] THEN
    REWRITE_TAC[GSYM ns_pv] THEN MATCH_MP_TAC NS_P55L52_AVG_AT0 THEN
    REWRITE_TAC[VECTOR_2; REAL_MUL_LZERO; LIFT_NUM];
    UNDISCH_TAC `~(X = &0)` THEN CONV_TAC REAL_FIELD]);;

let NS_P55L52_SMOOTH_LNEG = prove
 (`!s (f:real^2->real).
     open s /\ smooth_map_on s (\x. lift(f x)) ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `\x:real^2. lift(f x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

(* Smoothness of the stresses for X > 0.                                       *)
let NS_P55L52_STRESS_SMOOTH = prove
 (`!h n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) d.
     &0 < h /\ h < &1 / &2 /\ &0 < d /\
     (!i. i <= n ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Fs i) /\
                     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Us i)) /\
     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Ps n)
     ==> smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1} (ns_p55_Tthm h Fs Us n) /\
         smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1} (ns_p55_Tzm h Us Ps n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `V = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  MP_TAC(SPEC `d:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                 `Ps:num->real^2->real^1`; `V:real^2->bool`] NS_P55L52_RTH_RZ_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on V (\w:real^2. lift(w$1 * ns_p55_rth h Fs Us n (w$1) (w$2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$1 /\ abs(w$2) < &1} /\
                {w:real^2 | &0 < w$1 /\ abs(w$2) < &1} SUBSET V`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[REAL_NEG_0] (SPEC `&0` NS_P55L52_OPEN_EXT)] THEN
    EXPAND_TAC "V" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `0`; `V:real^2->bool`;
                 `\w:real^2. lift(w$1 * ns_p55_rth h Fs Us n (w$1) (w$2))`]
    NS_P55L52_V0X_SMOOTH) THEN
  MP_TAC(ISPECL [`h:real`; `0`; `V:real^2->bool`;
                 `\w:real^2. lift(ns_p55_rz h Us Ps n (w$1) (w$2))`]
    NS_P55L52_V0X_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^2. lift(--(drop(ns_p55_avgm
                  (\w:real^2. lift(w$1 * ns_p55_rth h Fs Us n (w$1) (w$2))) w)))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:real^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[ns_p55_Tthm; ns_p55_avgm; LIFT_DROP] THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`h:real`; `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                     `Ps:num->real^2->real^1`; `V:real^2->bool`; `(w:real^2)$1`; `(w:real^2)$2`]
        NS_P55L52_STRESS_AVG) THEN
      ASM_REWRITE_TAC[NS_P55L52_VEC2_ETA] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
            ns_p55l52_has_const "SUBSET" (concl th))) THEN
          ASM_REWRITE_TAC[IN_ELIM_THM];
          ASM_REAL_ARITH_TAC];
        SIMP_TAC[]];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_P55L52_SMOOTH_LNEG THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]];
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^2. lift(--(w$1 * drop(ns_p55_avgm
                  (\w:real^2. lift(ns_p55_rz h Us Ps n (w$1) (w$2))) w)) / sqrt(&2 * w$1))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:real^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[ns_p55_Tzm; ns_p55_avgm; LIFT_DROP] THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`h:real`; `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                     `Ps:num->real^2->real^1`; `V:real^2->bool`; `(w:real^2)$1`; `(w:real^2)$2`]
        NS_P55L52_STRESS_AVG) THEN
      ASM_REWRITE_TAC[NS_P55L52_VEC2_ETA] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
            ns_p55l52_has_const "SUBSET" (concl th))) THEN
          ASM_REWRITE_TAC[IN_ELIM_THM];
          ASM_REAL_ARITH_TAC];
        SIMP_TAC[]];
      SUBGOAL_THEN `smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}
                      (ns_p55_avgm (\w:real^2. lift(ns_p55_rz h Us Ps n (w$1) (w$2))))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}
                      (\w:real^2. lift(sqrt(&2 * w$1)))` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`;
                       `\w:real^2. lift(&2 * w$1)`] SMOOTH_MAP_ON_LIFT_SQRT) THEN
        REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [NS_P55L52_SMOOTH_TAC; ALL_TAC] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `!w:real^2. w IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}
                               ==> ~(sqrt(&2 * w$1) = &0)` ASSUME_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MP_TAC(SPEC `&2 * (w:real^2)$1` SQRT_POS_LT) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      NS_P55L52_SMOOTH_TAC THEN MATCH_MP_TAC NS_P55L52_SMOOTH_LNEG THEN
      ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN NS_P55L52_SMOOTH_TAC]]);;

(* An integral over [0,X] of a function vanishing on (0,X).                   *)
let NS_P55L52_INT_ZERO_OPEN = prove
 (`!f X. (!x. &0 < x /\ x < X ==> f x = &0)
         ==> real_integral (real_interval[&0,X]) f = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[&0,X]) (\x:real. &0)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0, X}` THEN
    SIMP_TAC[REAL_NEGLIGIBLE_FINITE; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; IN_REAL_INTERVAL; DE_MORGAN_THM] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_INTEGRAL_0]]);;

(* The order-n stresses vanish on [0, Xm] (agreement with the inner solution). *)
let NS_P55L52_STRESS_AXIS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps
     ==> !X eta. &0 <= X /\ X <= ns_p55l52_rXm Xa a p1 /\ abs eta < &1
                 ==> ns_p55_Tth h
                       (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
                       (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
                       n X eta = &0 /\
                     ns_p55_Tz h
                       (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
                       (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps)
                       n X eta = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_AGREE_ALL) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_FINAL) THEN
  REWRITE_TAC[ns_p55_final; NS_P55L52_CHG] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_P55L52_H_NUM th) THEN
                          STRIP_ASSUME_TAC(REWRITE_RULE[ns_p55l52_H] th)) THEN
  SUBGOAL_THEN
   `!x eta. &0 <= x /\ x <= a pow 2 /\ abs eta < &1
            ==> ns_p55_rth h Fi Ui n x eta = &0 /\
                ns_p55_rz h Ui (Pin:num->real^2->real^1) n x eta = &0`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ns_p55_inner h Xa Xan a (Fi:num->real^2->real^1) Ui Pin` THEN
    REWRITE_TAC[ns_p55_inner] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT2 o
      CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55l52_agree (ns_p55l52_rXm Xa a p1)
      (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps n)
      ((Pin:num->real^2->real^1) n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_p55l52_agree; NS_P55L52_CHG] THEN
    X_GEN_TAC `x:real` THEN X_GEN_TAC `e:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `e:real`] o check (fun th ->
      vfree_in `Pin:num->real^2->real^1` (concl th) && is_forall (concl th) &&
      ns_p55l52_has_const "ns_p55l52_oP" (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55_Tth; ns_p55_Tz] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,X])
      (\x. x * ns_p55_rth h
          (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
          (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
          n x eta) = &0 /\
    real_integral (real_interval[&0,X])
      (\x. ns_p55_rz h
          (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
          (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps)
          n x eta) = &0`
  (fun th -> REWRITE_TAC[th; REAL_NEG_0; real_div; REAL_MUL_LZERO]) THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_INT_ZERO_OPEN THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`ns_p55l52_rXm Xa a p1`; `h:real`; `n:num`;
                   `ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs`;
                   `Fi:num->real^2->real^1`;
                   `ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us`;
                   `Ui:num->real^2->real^1`; `vector[x;eta]:real^2`] NS_P55L52_LOCAL_RTH);
    MP_TAC(ISPECL [`ns_p55l52_rXm Xa a p1`; `h:real`; `n:num`;
                   `ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us`;
                   `Ui:num->real^2->real^1`;
                   `ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps`;
                   `Pin:num->real^2->real^1`; `vector[x;eta]:real^2`] NS_P55L52_LOCAL_RZ)] THEN
  ASM_SIMP_TAC[VECTOR_2; IN_ELIM_THM] THEN
  (ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
   REWRITE_TAC[REAL_ENTIRE] THEN TRY DISJ2_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o check (fun th ->
     ns_p55l52_has_const "ns_p55_rz" (concl th) && is_forall (concl th) &&
     not (ns_p55l52_has_const "ns_p55l52_chg" (concl th)))) THEN
   ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]));;

(* ========================================================================= *)
(* Fragment f20: Step 4 for the construction.  The total residual integrals *)
(* vanish beyond the support, hence the stresses vanish beyond Xb (n = 1)    *)
(* and beyond Xp (n >= 2).                                                   *)
(* ========================================================================= *)

(* d/d eta of a vanishing family of weighted moments.                          *)
let NS_P55L52_WMOM_ETA_ZERO_GEN = prove
 (`!V (G:num->real^2->real^1) (H:real^2->real^1) m k Y eta r.
     open V /\ (!i. i IN 0..m ==> smooth_map_on V (G i)) /\ smooth_map_on V H /\
     (!w s. w IN V /\ s IN real_interval[&0,&1] ==> vector[s * w$1; w$2]:real^2 IN V) /\
     &0 <= Y /\ vector[Y;eta] IN V /\ &0 < r /\
     (!e. abs(e - eta) < r
          ==> sum(0..m) (\i. real_integral (real_interval[&0,Y])
                               (\x. x pow k * ns_pv (G i) x e)) +
              real_integral (real_interval[&0,Y]) (\x. x pow k * ns_pv H x e) = &0)
     ==> sum(0..m) (\i. real_integral (real_interval[&0,Y])
                          (\x. x pow k * ns_peta (G i) x eta)) +
         real_integral (real_interval[&0,Y]) (\x. x pow k * ns_peta H x eta) = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  EXISTS_TAC `\e. sum(0..m) (\i. real_integral (real_interval[&0,Y])
                                   (\x. x pow k * ns_pv ((G:num->real^2->real^1) i) x e)) +
                  real_integral (real_interval[&0,Y])
                    (\x. x pow k * ns_pv (H:real^2->real^1) x e)` THEN
  EXISTS_TAC `eta:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [MP_TAC(INST [`\i. real_integral (real_interval[&0,Y])
                        (\x. x pow k * ns_peta ((G:num->real^2->real^1) i) x eta)`,
                   `f':num->real`]
       (ISPECL
       [`\i e. real_integral (real_interval[&0,Y])
                 (\x. x pow k * ns_pv ((G:num->real^2->real^1) i) x e)`;
        `atreal eta`; `0..m`] HAS_REAL_DERIVATIVE_SUM)) THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_P55L52_WMOM_DERIV THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_P55L52_WMOM_DERIV THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\e:real. &0` THEN EXISTS_TAC `r:real` THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_CONST]]);;

(* A profile vanishing for X >= c has vanishing value, X-derivative and Z_b  *)
(* beyond c.                                                                 *)
let NS_P55L52_EXT_ZERO = prove
 (`!(G:real^2->real^1) c.
     (!x e. c <= x /\ abs e < &1 ==> ns_pv G x e = &0)
     ==> !Y eta h b. c < Y /\ abs eta < &1
                     ==> ns_pv G Y eta = &0 /\ ns_pX G Y eta = &0 /\
                         ns_Zb h b G (vector[Y;eta]) = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{w:real^2 | c < w$1 /\ abs(w$2) < &1}`; `G:real^2->real^1`;
                 `vector[Y;eta]:real^2`; `h:real`; `b:real`; `1`] NS_P55L52_ZERO_OPS) THEN
  REWRITE_TAC[NS_P55L52_OPEN_EXT; IN_ELIM_THM; VECTOR_2] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_PV_ZERO_VEC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[ns_pX; DROP_VEC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* Support, smoothness and moment facts for the order-<=n sequences.         *)
let NS_P55L52_SUPP = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps
     ==> let Fs' = ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs
         and Us' = ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us
         and Ps' = ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps in
         (?d. &0 < d /\
              (!k. k <= n ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Fs' k) /\
                              smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Us' k)) /\
              smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Ps' n)) /\
         (!k x e. 1 <= k /\ k <= n /\ p2 <= x /\ abs e < &1
                  ==> ns_pv (Fs' k) x e = &0 /\ ns_pv (Us' k) x e = &0 /\
                      ns_p55_V0X h k (Us' k) x e = &0) /\
         (!x e. Xv < x /\ abs e < &1 ==> ns_pv (Ps' n) x e = &0) /\
         (!e. abs e < &1
              ==> ns_p55_mom1 Us' n e = &0 /\ ns_p55_mom2 Fs' n e = &0 /\
                  ns_p55_mom3 Ps' n e = &0 /\ ns_p55_mom4 Fs' Us' n e = &0 /\
                  ns_p55_mom5 Us' Ps' n e = &0) /\
         (!k e. 1 <= k /\ k < n /\ abs e < &1
                ==> ns_p55_mom1 Us k e = &0 /\ ns_p55_mom2 Fs k e = &0) /\
         Fs' 0 = Fp /\ Us' 0 = U /\ Ps' 0 = Pi /\
         (!k. k < n ==> Fs' k = Fs k /\ Us' k = Us k /\ Ps' k = Ps k) /\
         (!X eta. Xv <= X /\ abs eta < &1
                  ==> ns_pv U X eta = &0 /\ ns_p55_V0X h 0 U X eta = &0 /\
                      ns_momM U X eta = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_FINAL) THEN
  REWRITE_TAC[ns_p55_final; NS_P55L52_CHG] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_GET_CTX) THEN
  FIRST_X_ASSUM(fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_P55L52_H_NUM th) THEN
                          STRIP_ASSUME_TAC(REWRITE_RULE[ns_p55l52_H] th)) THEN
  UNDISCH_TAC `ns_p55l52_ctx h lam Xv cpatch p1 p2 Fp U (ns_p55l52_rXk Xa a p1)
                 (ns_p55l52_rXc Xa a p1) (a pow 2) (ns_p55l52_rXp Xv Xb) d n Fs Us
                 ((Fi:num->real^2->real^1) n) (Ui n)` THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP NS_P55L52_CTX_SMOOTH th) THEN
                       ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[ns_p55l52_ctx] th)) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(0 = n)`; ARITH_RULE `k < n ==> ~(k = n:num)`] THEN
  REPEAT CONJ_TAC THENL
   [(* smoothness *)
    EXISTS_TAC `min d d0` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `min d d0 <= d /\ min d d0 <= d0` STRIP_ASSUME_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
       [REWRITE_TAC[ns_p55l52_oF; ns_p55l52_oU] THEN
        CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_STRIP_MONO THEN EXISTS_TAC `d:real` THEN
        ASM_REWRITE_TAC[];
        SUBGOAL_THEN `k < n:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_STRIP_MONO THEN EXISTS_TAC `d:real` THEN
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC NS_P55L52_STRIP_MONO THEN EXISTS_TAC `d0:real` THEN ASM_REWRITE_TAC[]];
    (* vanishing beyond p2 *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`h:real`; `p2:real`; `ns_p55l52_rXm Xa a p1`; `ns_p55l52_rXp Xv Xb`;
                   `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`;
                   `Pin:num->real^2->real^1`; `Fs:num->real^2->real^1`;
                   `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`; `k:num`]
      NS_P55L52_FIN_P2) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN(MP_TAC o SPECL [`x:real`; `e:real`]) THEN ASM_SIMP_TAC[]];
    (* pressure beyond Xv *)
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l52_oP] THEN MATCH_MP_TAC NS_P55L52_PN_EXT THEN
    MAP_EVERY EXISTS_TAC [`Xv:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                          `a pow 2`; `d:real`] THEN
    ASM_REWRITE_TAC[];
    (* lower moments *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `p2:real`; `ns_p55l52_rXm Xa a p1`; `ns_p55l52_rXp Xv Xb`;
                   `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`;
                   `Pin:num->real^2->real^1`; `Fs:num->real^2->real^1`;
                   `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`; `k:num`]
      NS_P55L52_FIN_MOM) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_SIMP_TAC[]];
    (* U beyond Xv *)
    MP_TAC(SPEC_ALL NS_P55L52_LP_UEXT) THEN ASM_SIMP_TAC[]]);;

let NS_P55L52_INT_SCALE = prove
 (`!f c s. f real_integrable_on s /\ real_integral s (\x. c * f x) = &0 /\ ~(c = &0)
           ==> real_integral s f = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `c:real`; `s:real->bool`] REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[REAL_ENTIRE]);;

(* The moment conditions (5.12) as integrals over [0, Y], Y beyond the support. *)
let NS_P55L52_MOMY = prove
 (`!n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) d c Y e.
     &0 < d /\
     (!k. k <= n ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Fs k) /\
                     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Us k)) /\
     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Ps n) /\
     &0 <= c /\ c < Y /\ abs e < &1 /\
     (!x e. c <= x /\ abs e < &1
            ==> ns_pv (Fs n) x e = &0 /\ ns_pv (Us n) x e = &0 /\ ns_pv (Ps n) x e = &0 /\
                (!i. i <= n ==> ns_pv (Us i) x e * ns_pv (Fs (n - i)) x e = &0 /\
                                ns_pv (Us i) x e * ns_pv (Us (n - i)) x e = &0)) /\
     ns_p55_mom1 Us n e = &0 /\ ns_p55_mom2 Fs n e = &0 /\
     ns_p55_mom4 Fs Us n e = &0 /\ ns_p55_mom5 Us Ps n e = &0
     ==> real_integral (real_interval[&0,Y]) (\x. x pow 1 * ns_pv (Fs n) x e) = &0 /\
         real_integral (real_interval[&0,Y]) (\x. x pow 0 * ns_pv (Us n) x e) = &0 /\
         sum(0..n) (\i. real_integral (real_interval[&0,Y])
                          (\x. x pow 1 * ns_pv (\w. lift(drop(Us i w) * drop(Fs (n - i) w))) x e)) +
         real_integral (real_interval[&0,Y]) (\x. x pow 1 * ns_pv (\w:real^2. vec 0:real^1) x e) =
         &0 /\
         sum(0..n) (\i. real_integral (real_interval[&0,Y])
                          (\x. x pow 0 * ns_pv (\w. lift(drop(Us i w) * drop(Us (n - i) w))) x e)) +
         real_integral (real_interval[&0,Y]) (\x. x pow 0 * ns_pv (Ps n) x e) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `V = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  MP_TAC(SPEC `d:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. &0 <= x ==> vector[x;e]:real^2 IN V` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN real_interval[&0,Y] ==> vector[x;e]:real^2 IN V` ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!k. k <= n ==> smooth_map_on V ((Fs:num->real^2->real^1) k) /\
                               smooth_map_on V ((Us:num->real^2->real^1) k)`
  ASSUME_TAC THENL [EXPAND_TAC "V" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V ((Ps:num->real^2->real^1) n)` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "van" o check (fun th ->
      ns_p55l52_has_const "ns_pv" (concl th) && is_forall (concl th) &&
      length(fst(strip_forall(concl th))) = 2)) THEN
  SUBGOAL_THEN `!x e. c <= x /\ abs e < &1 ==> ns_pv ((Ps:num->real^2->real^1) n) x e = &0`
  (ASSUME_TAC o MATCH_MP NS_P55L52_EXT_ZERO) THENL
   [REPEAT STRIP_TAC THEN USE_THEN "van" (MP_TAC o SPECL [`x:real`; `e':real`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f real_continuous_on real_interval[&0,Y] /\ (!x. Y <= x ==> f x = &0) /\
        real_integral {x | &0 <= x} f = &0
        ==> real_integral (real_interval[&0,Y]) f = &0`
  (LABEL_TAC "half") THENL
   [REPEAT STRIP_TAC THEN MP_TAC(ISPECL [`f:real->real`; `Y:real`] NS_P55L52_HALFLINE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k <= n ==> smooth_map_on V ((Fs:num->real^2->real^1) (n - k)) /\
                               smooth_map_on V ((Us:num->real^2->real^1) (n - k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `n - k <= n:num`]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. Y <= x ==> c <= x /\ abs e < &1` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V ((Fs:num->real^2->real^1) n) /\
                smooth_map_on V ((Us:num->real^2->real^1) n)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* mom2 *)
    MATCH_MP_TAC NS_P55L52_INT_SCALE THEN EXISTS_TAC `&2` THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_EQ_CONV) THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC THEN
      ASM_SIMP_TAC[LE_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_1; REAL_MUL_ASSOC] THEN USE_THEN "half" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [NS_P55L52_CONT_TAC THEN ASM_SIMP_TAC[LE_REFL];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "van" (MP_TAC o SPECL [`x:real`; `e:real`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN SIMP_TAC[REAL_MUL_RZERO];
      UNDISCH_TAC `ns_p55_mom2 (Fs:num->real^2->real^1) n e = &0` THEN
      REWRITE_TAC[ns_p55_mom2; REAL_MUL_ASSOC]];
    (* mom1 *)
    REWRITE_TAC[real_pow; REAL_MUL_LID] THEN USE_THEN "half" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [NS_P55L52_CONT_TAC THEN ASM_SIMP_TAC[LE_REFL];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "van" (MP_TAC o SPECL [`x:real`; `e:real`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN SIMP_TAC[];
      UNDISCH_TAC `ns_p55_mom1 (Us:num->real^2->real^1) n e = &0` THEN
      REWRITE_TAC[ns_p55_mom1]];
    (* mom4 *)
    REWRITE_TAC[ns_pv; DROP_VEC; REAL_MUL_RZERO; REAL_INTEGRAL_0; REAL_ADD_RID] THEN
    REWRITE_TAC[LIFT_DROP; GSYM ns_pv; REAL_POW_1] THEN
    SUBGOAL_THEN
     `!i. i IN 0..n
          ==> (\x. x * ns_pv ((Us:num->real^2->real^1) i) x e *
                    ns_pv ((Fs:num->real^2->real^1) (n - i)) x e)
              real_integrable_on real_interval[&0,Y]`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      SUBGOAL_THEN `smooth_map_on V ((Us:num->real^2->real^1) i) /\
                    smooth_map_on V ((Fs:num->real^2->real^1) (n - i))` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\i x. x * ns_pv ((Us:num->real^2->real^1) i) x e *
                            ns_pv ((Fs:num->real^2->real^1) (n - i)) x e`;
                   `real_interval[&0,Y]`; `0..n`] REAL_INTEGRAL_SUM) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; ETA_AX] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC NS_P55L52_INT_SCALE THEN EXISTS_TAC `&2` THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_EQ_CONV) THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_SUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; ETA_AX];
      ALL_TAC] THEN
    USE_THEN "half" (fun th -> MP_TAC(SPEC
      `\x. sum(0..n) (\i. ns_pv ((Us:num->real^2->real^1) i) x e * &2 * x *
                          ns_pv ((Fs:num->real^2->real^1) (n - i)) x e)` th)) THEN
    REWRITE_TAC[GSYM ns_p55_mom4] THEN
    REWRITE_TAC[ASSUME `ns_p55_mom4 (Fs:num->real^2->real^1) Us n e = &0`] THEN
    SUBGOAL_THEN
     `(\x. &2 * sum(0..n) (\i. x * ns_pv ((Us:num->real^2->real^1) i) x e *
                               ns_pv ((Fs:num->real^2->real^1) (n - i)) x e)) =
      (\x. sum(0..n) (\i. ns_pv (Us i) x e * &2 * x * ns_pv (Fs (n - i)) x e))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM SUM_LMUL] THEN GEN_TAC THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `smooth_map_on V ((Us:num->real^2->real^1) i) /\
                    smooth_map_on V ((Fs:num->real^2->real^1) (n - i))` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      NS_P55L52_CONT_TAC;
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "van" (MP_TAC o SPECL [`x:real`; `e:real`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num` o last o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC REAL_RING];
    (* mom5 *)
    REWRITE_TAC[ns_pv; LIFT_DROP] THEN REWRITE_TAC[GSYM ns_pv; real_pow; REAL_MUL_LID] THEN
    SUBGOAL_THEN
     `!i. i IN 0..n
          ==> (\x. ns_pv ((Us:num->real^2->real^1) i) x e * ns_pv (Us (n - i)) x e)
              real_integrable_on real_interval[&0,Y]`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      SUBGOAL_THEN `smooth_map_on V ((Us:num->real^2->real^1) i) /\
                    smooth_map_on V ((Us:num->real^2->real^1) (n - i))` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\i x. ns_pv ((Us:num->real^2->real^1) i) x e * ns_pv (Us (n - i)) x e`;
                   `real_interval[&0,Y]`; `0..n`] REAL_INTEGRAL_SUM) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; ETA_AX] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `(Ps:num->real^2->real^1) n`; `e:real`; `Y:real`; `0`]
      NS_P55L52_XPOW_FTC) THEN
    ASM_REWRITE_TAC[ARITH; real_pow; REAL_POW_1; REAL_MUL_LID] THEN
    SUBGOAL_THEN `ns_pv ((Ps:num->real^2->real^1) n) Y e = &0` SUBST1_TAC THENL
     [USE_THEN "van" (MP_TAC o SPECL [`Y:real`; `e:real`]) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_LZERO] THEN DISCH_TAC THEN
    USE_THEN "half" (fun th -> MP_TAC(SPEC
      `\x. sum(0..n) (\i. ns_pv ((Us:num->real^2->real^1) i) x e * ns_pv (Us (n - i)) x e) -
           x * ns_pX ((Ps:num->real^2->real^1) n) x e` th)) THEN
    REWRITE_TAC[GSYM ns_p55_mom5] THEN
    REWRITE_TAC[ASSUME `ns_p55_mom5 (Us:num->real^2->real^1) Ps n e = &0`] THEN
    SUBGOAL_THEN
     `(\x. ns_pv ((Ps:num->real^2->real^1) n) x e) real_integrable_on real_interval[&0,Y] /\
      (\x. x * ns_pX ((Ps:num->real^2->real^1) n) x e) real_integrable_on real_interval[&0,Y] /\
      (\x. sum(0..n) (\i. ns_pv ((Us:num->real^2->real^1) i) x e * ns_pv (Us (n - i)) x e))
        real_integrable_on real_interval[&0,Y]`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC;
        MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC;
        MATCH_MP_TAC REAL_INTEGRABLE_SUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; ETA_AX]];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
          X_GEN_TAC `i:num` THEN STRIP_TAC THEN
          SUBGOAL_THEN `smooth_map_on V ((Us:num->real^2->real^1) i) /\
                        smooth_map_on V ((Us:num->real^2->real^1) (n - i))`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          NS_P55L52_CONT_TAC;
          NS_P55L52_CONT_TAC];
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `ns_pX ((Ps:num->real^2->real^1) n) x e = &0` SUBST1_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `e:real`; `&0`; `&0`] o check (fun th ->
            ns_p55l52_has_const "ns_Zb" (concl th) && is_forall (concl th))) THEN
          ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
          ALL_TAC] THEN
        REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
        MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        REWRITE_TAC[] THEN
        USE_THEN "van" (MP_TAC o SPECL [`x:real`; `e:real`]) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `i:num` o last o CONJUNCTS) THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INTEGRAL_SUB] THEN
    MATCH_ACCEPT_TAC(REAL_ARITH `!a b. a - --b = &0 ==> a + b = &0`)]);;

(* A vanishing half-line moment of a profile supported in [0, c], c < Y.       *)
let NS_P55L52_MOM_TO_Y = prove
 (`!(G:real^2->real^1) d c Y e k c0.
     &0 < d /\ smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} G /\
     &0 <= c /\ c < Y /\ abs e < &1 /\ (!x. c <= x ==> ns_pv G x e = &0) /\
     real_integral {x | &0 <= x} (\x. c0 * (x pow k * ns_pv G x e)) = &0 /\ ~(c0 = &0)
     ==> real_integral (real_interval[&0,Y]) (\x. x pow k * ns_pv G x e) = &0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `V = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (V:real^2->bool) /\ !x. x IN real_interval[&0,Y] ==> vector[x;e]:real^2 IN V`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[NS_P55L52_STRIP_OPEN; IN_REAL_INTERVAL; IN_ELIM_THM;
                                    VECTOR_2] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_INT_SCALE THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. c0 * (x pow k * ns_pv (G:real^2->real^1) x e)`; `Y:real`]
    NS_P55L52_HALFLINE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      NS_P55L52_CONT_TAC;
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ns_pv (G:real^2->real^1) x e = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    MESON_TAC[]]);;

(* int_0^Y x Z_(-(1+h)) Fp = 0 and Z_(-(1+h)) Fp (Y) = 0 for Y >= Xb.       *)
let NS_P55L52_ZA_INT_Y = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !Y e. Xb <= Y /\ abs e < &1
               ==> real_integral (real_interval[&0,Y])
                     (\x. x pow 1 * ns_Zb h (--(&1 + h)) Fp (vector[x;e])) = &0 /\
                   ns_Zb h (--(&1 + h)) Fp (vector[Y;e]) = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_SMOOTH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_ZA_EXT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_ORDER0_IDENTITY) THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `V = {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
  MP_TAC(SPEC `d0:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN real_interval[&0,Y] ==> vector[x;e]:real^2 IN V` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[IN_REAL_INTERVAL; IN_ELIM_THM; VECTOR_2] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. x pow 1 * ns_Zb h (--(&1 + h)) (Fp:real^2->real^1) (vector[x;e]))
                real_integrable_on real_interval[&0,Y]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NS_P55L52_CONT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. x pow 1 * ns_Zb h (--(&1 + h)) (Fp:real^2->real^1) (vector[x;e])`;
                 `&0`; `Y:real`; `Xb:real`] REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `real_integral (real_interval[Xb,Y])
      (\x. x pow 1 * ns_Zb h (--(&1 + h)) (Fp:real^2->real^1) (vector[x;e])) = &0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `real_integral (real_interval[Xb,Y]) (\x:real. &0)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ENTIRE] THEN DISJ2_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall (concl th) &&
      length(fst(strip_forall(concl th))) = 2)) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_ADD_RID; REAL_POW_1] THEN ASM_SIMP_TAC[]]);;

let NS_P55L52_PV_PETA_ZERO = prove
 (`!x e. ns_pv ((\w:real^2. vec 0):real^2->real^1) x e = &0 /\
         ns_peta ((\w:real^2. vec 0):real^2->real^1) x e = &0`,
  REWRITE_TAC[ns_pv; ns_peta; PARTIAL_DERIVATIVE_CONST; DROP_VEC]);;

(* The total angular residual integral of the construction vanishes.          *)
let NS_P55L52_TOT_TH = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) Y eta.
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps /\
     ns_p55l52_rXp Xv Xb <= Y /\ (n = 1 ==> Xb <= Y) /\ abs eta < &1
     ==> real_integral (real_interval[&0,Y])
           (\x. x * ns_p55_rth h
                  (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
                  (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
                  n x eta) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_H_NUM) THEN
  MP_TAC(SPEC_ALL NS_P55L52_SUPP) THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `Fs' = ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs` THEN
  ABBREV_TAC `Us' = ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us` THEN
  ABBREV_TAC `Ps' = ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pv") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mom") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lmom") STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "lp" o check (fun th ->
    ns_p55l52_has_const "ns_momM" (concl th))) THEN
  MP_TAC(SPEC `d:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= Y /\
    (!x. x IN real_interval[&0,Y]
         ==> vector[x;eta]:real^2 IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}) /\
    (!x e. x IN real_interval[&0,Y] /\ abs e < &1
           ==> vector[x;e]:real^2 IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}) /\
    vector[Y;eta]:real^2 IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL; IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w s. w IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1} /\ s IN real_interval[&0,&1]
          ==> vector[s * w$1; w$2]:real^2 IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}`
  ASSUME_TAC THENL [ASM_MESON_TAC[NS_P55L52_STAR]; ALL_TAC] THEN
  ABBREV_TAC `c = (Xv + Y) / &2` THEN
  SUBGOAL_THEN `Xv < c /\ c < Y /\ p2 < c /\ &0 <= c` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x e. 1 <= k /\ k <= n /\ p2 <= x /\ abs e < &1
            ==> ns_pv ((Fs':num->real^2->real^1) k) x e = &0 /\
                ns_pv ((Us':num->real^2->real^1) k) x e = &0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "p2" (MP_TAC o SPECL [`k:num`; `x:real`; `e:real`]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x e. c <= x /\ abs e < &1
          ==> ns_pv ((Fs':num->real^2->real^1) n) x e = &0 /\
              ns_pv ((Us':num->real^2->real^1) n) x e = &0 /\
              ns_pv ((Ps':num->real^2->real^1) n) x e = &0 /\
              (!i. i <= n ==> ns_pv (Us' i) x e * ns_pv (Fs' (n - i)) x e = &0 /\
                              ns_pv (Us' i) x e * ns_pv (Us' (n - i)) x e = &0)`
  (LABEL_TAC "van") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `p2 <= x /\ Xv < x` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[LE_REFL];
      ASM_SIMP_TAC[LE_REFL];
      USE_THEN "pv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i = 0` THENL
     [ASM_SIMP_TAC[SUB_0; LE_REFL; REAL_MUL_RZERO];
      ASM_SIMP_TAC[ARITH_RULE `~(i = 0) ==> 1 <= i`; REAL_MUL_LZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. abs e < &1
        ==> real_integral (real_interval[&0,Y])
              (\x. x pow 1 * ns_pv ((Fs':num->real^2->real^1) n) x e) = &0 /\
            real_integral (real_interval[&0,Y])
              (\x. x pow 0 * ns_pv ((Us':num->real^2->real^1) n) x e) = &0 /\
            sum(0..n) (\i. real_integral (real_interval[&0,Y])
                             (\x. x pow 1 * ns_pv (\w. lift(drop(Us' i w) * drop(Fs' (n - i) w))) x e)) +
            real_integral (real_interval[&0,Y])
              (\x. x pow 1 * ns_pv (\w:real^2. vec 0:real^1) x e) = &0 /\
            sum(0..n) (\i. real_integral (real_interval[&0,Y])
                             (\x. x pow 0 * ns_pv (\w. lift(drop(Us' i w) * drop(Us' (n - i) w))) x e)) +
            real_integral (real_interval[&0,Y])
              (\x. x pow 0 * ns_pv ((Ps':num->real^2->real^1) n) x e) = &0`
  (LABEL_TAC "my") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_P55L52_MOMY THEN
    MAP_EVERY EXISTS_TAC [`d:real`; `c:real`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mom" (MP_TAC o SPEC `e:real`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Fs':num->real^2->real^1`; `Us':num->real^2->real^1`; `n:num`;
                 `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`; `Y:real`; `eta:real`]
    NS_P55L52_RTH_TOTAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `c <= Y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "my" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `abs eta < &1`) o SPEC `eta:real`) THEN
    REPEAT CONJ_TAC THENL
     [(* boundary values of Fs' n *)
      MP_TAC(ISPECL [`(Fs':num->real^2->real^1) n`; `p2:real`] NS_P55L52_EXT_ZERO) THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:real`; `e:real`] o
          check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
        ASM_SIMP_TAC[LE_REFL];
        DISCH_THEN(MP_TAC o SPECL [`Y:real`; `eta:real`; `h:real`; `&0`]) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
      MP_TAC(ISPECL [`(Fs':num->real^2->real^1) n`; `p2:real`] NS_P55L52_EXT_ZERO) THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:real`; `e:real`] o
          check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
        ASM_SIMP_TAC[LE_REFL];
        DISCH_THEN(MP_TAC o SPECL [`Y:real`; `eta:real`; `h:real`; `&0`]) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
      (* products at Y *)
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "van" (MP_TAC o SPECL [`Y:real`; `eta:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num` o last o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `i = n:num` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        USE_THEN "p2" (MP_TAC o SPECL [`n:num`; `Y:real`; `eta:real`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        SIMP_TAC[REAL_MUL_LZERO];
        ASM_CASES_TAC `i = 0` THENL
         [ASM_REWRITE_TAC[SUB_0] THEN
          USE_THEN "van" (MP_TAC o SPECL [`Y:real`; `eta:real`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN SIMP_TAC[REAL_MUL_RZERO];
          SUBGOAL_THEN `ns_pv ((Fs':num->real^2->real^1) (n - i)) Y eta = &0`
            (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
          FIRST_X_ASSUM(MP_TAC o SPECL [`n - i:num`; `Y:real`; `eta:real`] o
            check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[ARITH_RULE `n - i <= n:num`] THEN CONJ_TAC THENL
             [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
            SIMP_TAC[]]]];
      (* the first moment *)
      ASM_REWRITE_TAC[];
      (* the eta-derivative of the first moment *)
      MATCH_MP_TAC NS_P55L52_WMOM_ETA_ZERO THEN
      EXISTS_TAC `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
      EXISTS_TAC `&1 - abs eta` THEN ASM_SIMP_TAC[LE_REFL] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      USE_THEN "my" (MP_TAC o SPEC `e:real`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      (* the transport moments *)
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq (concl th) &&
        ns_p55l52_has_const "sum" (concl th) &&
        can (find_term (fun t -> t = `vec 0:real^1`)) (concl th) &&
        can (find_term (fun t -> t = `Fs':num->real^2->real^1`)) (concl th))) THEN
      REWRITE_TAC[NS_P55L52_PV_PETA_ZERO; NS_P55L52_PV_PROD; REAL_MUL_RZERO; REAL_INTEGRAL_0;
                  REAL_ADD_RID; REAL_POW_1; ETA_AX];
      (* their eta-derivatives *)
      MP_TAC(ISPECL [`{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`;
                     `\i w:real^2. lift(drop((Us':num->real^2->real^1) i w) *
                                        drop((Fs':num->real^2->real^1) (n - i) w))`;
                     `(\w:real^2. vec 0):real^2->real^1`; `n:num`; `1`; `Y:real`; `eta:real`;
                     `&1 - abs eta`] NS_P55L52_WMOM_ETA_ZERO_GEN) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN REPEAT CONJ_TAC THENL
         [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
          REWRITE_TAC[NS_P55L52_PROD_LIFT] THEN
          MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
          ASM_SIMP_TAC[ARITH_RULE `n - i <= n:num`; ETA_AX];
          ASM_REAL_ARITH_TAC;
          X_GEN_TAC `e:real` THEN DISCH_TAC THEN
          USE_THEN "my" (MP_TAC o SPEC `e:real`) THEN
          ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
        REWRITE_TAC[NS_P55L52_PV_PETA_ZERO; REAL_MUL_RZERO;
                    REAL_INTEGRAL_0; REAL_ADD_RID; REAL_POW_1]]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_NEG_EQ_0] THEN
  ASM_CASES_TAC `n = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[ARITH; ns_p55_lam; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_RID] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real`; `--(&1 + h)`; `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`;
                   `Fp:real^2->real^1`; `Y:real`; `1`; `eta:real`] NS_P55L52_Z2_FROM_ZB) THEN
    REWRITE_TAC[REAL_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th ->
        ns_p55l52_has_const "smooth_map_on" (concl th) && is_forall (concl th) &&
        can (find_term (fun t -> t = `Fs':num->real^2->real^1`)) (concl th))) THEN
      ASM_REWRITE_TAC[ARITH_RULE `0 <= 1`] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    UNDISCH_TAC `ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
                   (Fp:real^2->real^1) U Pi a Fi Ui Pin 1 Fs Us Ps` THEN
    REWRITE_TAC[ns_p55l52_H] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_ZA_INT_Y) THEN
    DISCH_THEN(MP_TAC o SPECL [`Y:real`; `e:real`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[REAL_POW_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= n /\ 1 <= n - 1 /\ n - 1 < n /\ n - 1 <= n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN

  SUBGOAL_THEN
   `!x e. p2 <= x /\ abs e < &1 ==> ns_pv ((Fs':num->real^2->real^1) (n - 1)) x e = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n - 1`; `x:real`; `e:real`] o
      check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `--(&1 + h) + ns_p55_lam h (n - 1)`;
                 `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`;
                 `(Fs':num->real^2->real^1) (n - 1)`; `Y:real`; `1`; `eta:real`]
    NS_P55L52_Z2_MOM_ZERO) THEN
  REWRITE_TAC[REAL_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n - 1` o check (fun th ->
      ns_p55l52_has_const "smooth_map_on" (concl th) && is_forall (concl th) &&
      can (find_term (fun t -> t = `Fs':num->real^2->real^1`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(Fs':num->real^2->real^1) (n - 1)`; `p2:real`] NS_P55L52_EXT_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`Y:real`; `e:real`; `h:real`;
                             `--(&1 + h) + ns_p55_lam h (n - 1)`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(Fs':num->real^2->real^1) (n - 1)`; `d:real`; `p2:real`; `Y:real`;
                 `e:real`; `1`; `&2`] NS_P55L52_MOM_TO_Y) THEN
  REWRITE_TAC[REAL_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_EQ_CONV) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n - 1` o check (fun th ->
      ns_p55l52_has_const "smooth_map_on" (concl th) && is_forall (concl th) &&
      can (find_term (fun t -> t = `Fs':num->real^2->real^1`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(Fs':num->real^2->real^1) (n - 1) = Fs (n - 1)` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `n - 1` o check (fun th ->
        can (find_term (fun t -> t = `Ps':num->real^2->real^1`)) (concl th) &&
        is_forall (concl th) && length(fst(strip_forall(concl th))) = 1 &&
        not(ns_p55l52_has_const "smooth_map_on" (concl th)))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "lmom" (MP_TAC o SPECL [`n - 1`; `e:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_p55_mom2; REAL_POW_1] THEN SIMP_TAC[]]);;

(* The total axial residual integral of the construction vanishes.            *)
let NS_P55L52_TOT_Z = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) Y eta.
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps /\
     ns_p55l52_rXp Xv Xb <= Y /\ abs eta < &1
     ==> real_integral (real_interval[&0,Y])
           (\x. ns_p55_rz h
                  (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
                  (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps)
                  n x eta) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_H_NUM) THEN
  MP_TAC(SPEC_ALL NS_P55L52_SUPP) THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `Fs' = ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs` THEN
  ABBREV_TAC `Us' = ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us` THEN
  ABBREV_TAC `Ps' = ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pv") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mom") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lmom") STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "lp" o check (fun th ->
    ns_p55l52_has_const "ns_momM" (concl th))) THEN
  MP_TAC(SPEC `d:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= Y /\
    (!x. x IN real_interval[&0,Y]
         ==> vector[x;eta]:real^2 IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}) /\
    (!x e. x IN real_interval[&0,Y] /\ abs e < &1
           ==> vector[x;e]:real^2 IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}) /\
    vector[Y;eta]:real^2 IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL; IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w s. w IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1} /\ s IN real_interval[&0,&1]
          ==> vector[s * w$1; w$2]:real^2 IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}`
  ASSUME_TAC THENL [ASM_MESON_TAC[NS_P55L52_STAR]; ALL_TAC] THEN
  ABBREV_TAC `c = (Xv + Y) / &2` THEN
  SUBGOAL_THEN `Xv < c /\ c < Y /\ p2 < c /\ &0 <= c` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x e. 1 <= k /\ k <= n /\ p2 <= x /\ abs e < &1
            ==> ns_pv ((Fs':num->real^2->real^1) k) x e = &0 /\
                ns_pv ((Us':num->real^2->real^1) k) x e = &0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "p2" (MP_TAC o SPECL [`k:num`; `x:real`; `e:real`]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x e. c <= x /\ abs e < &1
          ==> ns_pv ((Fs':num->real^2->real^1) n) x e = &0 /\
              ns_pv ((Us':num->real^2->real^1) n) x e = &0 /\
              ns_pv ((Ps':num->real^2->real^1) n) x e = &0 /\
              (!i. i <= n ==> ns_pv (Us' i) x e * ns_pv (Fs' (n - i)) x e = &0 /\
                              ns_pv (Us' i) x e * ns_pv (Us' (n - i)) x e = &0)`
  (LABEL_TAC "van") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `p2 <= x /\ Xv < x` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[LE_REFL];
      ASM_SIMP_TAC[LE_REFL];
      USE_THEN "pv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i = 0` THENL
     [ASM_SIMP_TAC[SUB_0; LE_REFL; REAL_MUL_RZERO];
      ASM_SIMP_TAC[ARITH_RULE `~(i = 0) ==> 1 <= i`; REAL_MUL_LZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. abs e < &1
        ==> real_integral (real_interval[&0,Y])
              (\x. x pow 1 * ns_pv ((Fs':num->real^2->real^1) n) x e) = &0 /\
            real_integral (real_interval[&0,Y])
              (\x. x pow 0 * ns_pv ((Us':num->real^2->real^1) n) x e) = &0 /\
            sum(0..n) (\i. real_integral (real_interval[&0,Y])
                             (\x. x pow 1 * ns_pv (\w. lift(drop(Us' i w) * drop(Fs' (n - i) w))) x e)) +
            real_integral (real_interval[&0,Y])
              (\x. x pow 1 * ns_pv (\w:real^2. vec 0:real^1) x e) = &0 /\
            sum(0..n) (\i. real_integral (real_interval[&0,Y])
                             (\x. x pow 0 * ns_pv (\w. lift(drop(Us' i w) * drop(Us' (n - i) w))) x e)) +
            real_integral (real_interval[&0,Y])
              (\x. x pow 0 * ns_pv ((Ps':num->real^2->real^1) n) x e) = &0`
  (LABEL_TAC "my") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_P55L52_MOMY THEN
    MAP_EVERY EXISTS_TAC [`d:real`; `c:real`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mom" (MP_TAC o SPEC `e:real`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Us':num->real^2->real^1`; `Ps':num->real^2->real^1`; `n:num`;
                 `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`; `Y:real`; `eta:real`]
    NS_P55L52_RZ_TOTAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `c <= Y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "my" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `abs eta < &1`) o SPEC `eta:real`) THEN
    USE_THEN "van" (STRIP_ASSUME_TAC o C MATCH_MP (CONJ (ASSUME `c <= Y`) (ASSUME `abs eta < &1`)) o
                    SPECL [`Y:real`; `eta:real`]) THEN
    REPEAT CONJ_TAC THENL
     [(* smoothness of Us' k *)
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
        ns_p55l52_has_const "smooth_map_on" (concl th) && is_forall (concl th) &&
        can (find_term (fun t -> t = `Fs':num->real^2->real^1`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      (* the X-derivative of Us' n at Y *)
      MP_TAC(ISPECL [`(Us':num->real^2->real^1) n`; `p2:real`] NS_P55L52_EXT_ZERO) THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:real`; `e:real`] o
          check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
        ASM_SIMP_TAC[LE_REFL];
        DISCH_THEN(MP_TAC o SPECL [`Y:real`; `eta:real`; `h:real`; `&0`]) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
      ASM_REWRITE_TAC[];
      (* products at Y *)
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall (concl th) && length(fst(strip_forall(concl th))) = 1 &&
        ns_p55l52_has_const "real_mul" (concl th) &&
        can (find_term (fun t -> t = `Us':num->real^2->real^1`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `i = n:num` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        USE_THEN "p2" (MP_TAC o SPECL [`n:num`; `Y:real`; `eta:real`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        SIMP_TAC[REAL_MUL_LZERO];
        ASM_CASES_TAC `i = 0` THENL
         [ASM_REWRITE_TAC[SUB_0; REAL_MUL_RZERO];
          SUBGOAL_THEN `ns_pv ((Us':num->real^2->real^1) (n - i)) Y eta = &0`
            (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
          FIRST_X_ASSUM(MP_TAC o SPECL [`n - i:num`; `Y:real`; `eta:real`] o
            check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[ARITH_RULE `n - i <= n:num`] THEN CONJ_TAC THENL
             [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
            SIMP_TAC[]]]];
      (* the zeroth moment *)
      UNDISCH_TAC `real_integral (real_interval[&0,Y])
                     (\x. x pow 0 * ns_pv ((Us':num->real^2->real^1) n) x eta) = &0` THEN
      REWRITE_TAC[real_pow; REAL_MUL_LID];
      (* its eta-derivative *)
      MP_TAC(ISPECL [`{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`; `(Us':num->real^2->real^1) n`;
                     `0`; `Y:real`; `eta:real`; `&1 - abs eta`] NS_P55L52_WMOM_ETA_ZERO) THEN
      REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[LE_REFL] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      USE_THEN "my" (MP_TAC o SPEC `e:real`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[real_pow; REAL_MUL_LID] THEN SIMP_TAC[];
      (* the quadratic moments *)
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq (concl th) &&
        ns_p55l52_has_const "sum" (concl th) &&
        can (find_term (fun t -> t = `Ps':num->real^2->real^1`)) (concl th))) THEN
      REWRITE_TAC[NS_P55L52_PV_PROD; real_pow; REAL_MUL_LID; ETA_AX] THEN REAL_ARITH_TAC;
      (* their eta-derivatives *)
      MP_TAC(ISPECL [`{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`;
                     `\i w:real^2. lift(drop((Us':num->real^2->real^1) i w) *
                                        drop((Us':num->real^2->real^1) (n - i) w))`;
                     `(Ps':num->real^2->real^1) n`; `n:num`; `0`; `Y:real`; `eta:real`;
                     `&1 - abs eta`] NS_P55L52_WMOM_ETA_ZERO_GEN) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
          REWRITE_TAC[NS_P55L52_PROD_LIFT] THEN
          MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
          ASM_SIMP_TAC[ARITH_RULE `n - i <= n:num`; ETA_AX];
          ASM_REAL_ARITH_TAC;
          X_GEN_TAC `e:real` THEN DISCH_TAC THEN
          USE_THEN "my" (MP_TAC o SPEC `e:real`) THEN
          ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
        REWRITE_TAC[real_pow; REAL_MUL_LID] THEN REAL_ARITH_TAC]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_NEG_EQ_0] THEN
  SUBGOAL_THEN `smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
                  ((Us':num->real^2->real^1) (n - 1))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n - 1` o check (fun th ->
      ns_p55l52_has_const "smooth_map_on" (concl th) && is_forall (concl th) &&
      can (find_term (fun t -> t = `Fs':num->real^2->real^1`)) (concl th))) THEN
    SIMP_TAC[ARITH_RULE `n - 1 <= n`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `--(&1 / &2 + h) + ns_p55_lam h (n - 1)`;
                 `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`;
                 `(Us':num->real^2->real^1) (n - 1)`; `Y:real`; `0`; `eta:real`]
    NS_P55L52_Z2_MOM_ZERO) THEN
  REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[ARITH] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!x e. Xv <= x /\ abs e < &1 ==> ns_pv (U:real^2->real^1) x e = &0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "lp" (MP_TAC o SPECL [`x:real`; `e':real`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`U:real^2->real^1`; `Xv:real`] NS_P55L52_EXT_ZERO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`Y:real`; `e:real`; `h:real`;
                               `--(&1 / &2 + h) + ns_p55_lam h 0`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lp" (MP_TAC o SPECL [`Y:real`; `e:real`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_momM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= n /\ 1 <= n - 1 /\ n - 1 < n /\ n - 1 <= n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x e. p2 <= x /\ abs e < &1 ==> ns_pv ((Us':num->real^2->real^1) (n - 1)) x e = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n - 1`; `x:real`; `e':real`] o
      check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(Us':num->real^2->real^1) (n - 1)`; `p2:real`] NS_P55L52_EXT_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`Y:real`; `e:real`; `h:real`;
                             `--(&1 / &2 + h) + ns_p55_lam h (n - 1)`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(Us':num->real^2->real^1) (n - 1)`; `d:real`; `p2:real`; `Y:real`;
                 `e:real`; `0`; `&1`] NS_P55L52_MOM_TO_Y) THEN
  REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_EQ_CONV) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(Us':num->real^2->real^1) (n - 1) = Us (n - 1)` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `n - 1` o check (fun th ->
        can (find_term (fun t -> t = `Ps':num->real^2->real^1`)) (concl th) &&
        is_forall (concl th) && length(fst(strip_forall(concl th))) = 1 &&
        not(ns_p55l52_has_const "smooth_map_on" (concl th)))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "lmom" (MP_TAC o SPECL [`n - 1`; `e:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_p55_mom1] THEN SIMP_TAC[]]);;

(* The stresses vanish beyond Xb, and beyond Xp for n >= 2.                    *)
let NS_P55L52_STRESS_FAR = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps
     ==> !X eta. abs eta < &1 /\ (Xb <= X \/ (2 <= n /\ ns_p55l52_rXp Xv Xb <= X))
                 ==> ns_p55_Tth h
                       (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
                       (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
                       n X eta = &0 /\
                     ns_p55_Tz h
                       (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
                       (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps)
                       n X eta = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_H_NUM) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dj")) THEN
  (SUBGOAL_THEN `ns_p55l52_rXp Xv Xb <= X /\ (n = 1 ==> Xb <= X)` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
      [USE_THEN "dj" STRIP_ASSUME_TAC THEN ASM_REAL_ARITH_TAC;
       DISCH_TAC THEN USE_THEN "dj" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
       TRY(UNDISCH_TAC `2 <= n` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC)];
     ALL_TAC] THEN
   REWRITE_TAC[ns_p55_Tth; ns_p55_Tz] THEN
   MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                 `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`; `a:real`;
                 `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                 `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                 `Ps:num->real^2->real^1`; `X:real`; `eta:real`] NS_P55L52_TOT_TH) THEN
   MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                 `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`; `a:real`;
                 `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                 `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                 `Ps:num->real^2->real^1`; `X:real`; `eta:real`] NS_P55L52_TOT_Z) THEN
   ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
   REWRITE_TAC[REAL_NEG_0; real_div; REAL_MUL_LZERO]));;

(* ========================================================================= *)
(* Fragment f21: bounded jets of the order-n stresses and the weighted       *)
(* stress bounds (5.13).                                                      *)
(* ========================================================================= *)

let NS_P55L52_ITERATED_PARTIAL_NEG = prove
 (`!l s (f:real^2->real^1).
      open s /\ smooth_map_on s f
      ==> !x. x IN s ==> iterated_partial l (\x. --(f x)) x = --(iterated_partial l f x)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  MAP_EVERY X_GEN_TAC [`s:real^2->bool`; `f:real^2->real^1`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h (\y. --(iterated_partial t (f:real^2->real^1) y)) (x:real^2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `s:real^2->bool` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_NEG THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^2->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

(* Coefficients smooth for X > a0 / 2 have bounded jets on a0 < X < R.         *)
let NS_P55L52_BJ_COEF2 = prove
 (`!a0 R (f:real^2->real^1).
     &0 < a0 /\ smooth_map_on {w:real^2 | a0 / &2 < w$1} f
     ==> ns_p55l52_bj {w:real^2 | a0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_COMPACT THEN
  EXISTS_TAC `{w:real^2 | a0 / &2 < w$1}` THEN
  ASM_REWRITE_TAC[NS_P55L52_OPEN_SB; NS_P55L52_BOUNDED_STRIP] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `{w:real^2 | a0 <= w$1}` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CLOSURE_MINIMAL THEN
    REWRITE_TAC[GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; real_ge] THEN REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC]);;

(* Bounded jets of the order-n stresses on Xa < X < R.                          *)
let NS_P55L52_STRESS_BJ = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) R.
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps /\
     ns_p55l52_rXp Xv Xb < R
     ==> ns_p55l52_bj {w:real^2 | Xa < w$1 /\ w$1 < R /\ abs(w$2) < &1}
           (ns_p55_Tthm h
             (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
             (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us) n) /\
         ns_p55l52_bj {w:real^2 | Xa < w$1 /\ w$1 < R /\ abs(w$2) < &1}
           (ns_p55_Tzm h
             (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
             (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_H_NUM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_GET_CTX) THEN
  FIRST_ASSUM(MP_TAC o SPEC `R:real` o MATCH_MP NS_P55L52_BJ_LOWER) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Xv:real`; `cpatch:real`; `p1:real`; `p2:real`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `ns_p55l52_rXk Xa a p1`;
                 `ns_p55l52_rXc Xa a p1`; `a pow 2`; `ns_p55l52_rXp Xv Xb`; `d:real`;
                 `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                 `(Fi:num->real^2->real^1) n`; `(Ui:num->real^2->real^1) n`;
                 `R:real`] NS_P55L52_BJ_CONSTR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      UNDISCH_TAC `ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
                     (Fp:real^2->real^1) U Pi a Fi Ui Pin n Fs Us Ps` THEN
      REWRITE_TAC[ns_p55l52_H; ns_p55l52_unif] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
        ns_p55l52_has_const "iterated_partial" (concl th))) THEN
      ASM_SIMP_TAC[]];
    STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ns_p55l52_oF; GSYM ns_p55l52_oU; GSYM ns_p55l52_oP]) THEN
  MP_TAC(SPEC_ALL NS_P55L52_SUPP) THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!i. i <= n
        ==> ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
              (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs i) /\
            ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
              (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us i) /\
            ns_p55l52_bj {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}
              (ns_p55_V0Xm h i
                (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[NS_P55L52_CHG] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `i < n:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      ns_p55l52_has_const "ns_p55l52_bj" (concl th) && is_forall (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i <= n
                    ==> smooth_map_on {w:real^2 | --d1 < w$1 /\ abs(w$2) < &1}
                          (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs i) /\
                        smooth_map_on {w:real^2 | --d1 < w$1 /\ abs(w$2) < &1}
                          (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us i)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `d1:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`;
                 `ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs`;
                 `ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us`;
                 `ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps`;
                 `{w:real^2 | --d1 < w$1 /\ abs(w$2) < &1}`] NS_P55L52_RTH_RZ_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < R /\ {w:real^2 | &0 <= w$1 /\ w$1 < R /\ abs(w$2) < &1} SUBSET
                          {w:real^2 | --d1 < w$1 /\ abs(w$2) < &1} /\
                {w:real^2 | Xa < w$1 /\ w$1 < R /\ abs(w$2) < &1} SUBSET
                {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* the angular stress *)
    MATCH_MP_TAC NS_P55L52_BJ_SUBSET THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_P55L52_BJ_EQ THEN
    EXISTS_TAC `\w:real^2. lift(--(drop(ns_p55_avgm
       (\w:real^2. lift(w$1 * ns_p55_rth h
          (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
          (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
          n (w$1) (w$2))) w)))` THEN
    REWRITE_TAC[NS_P55L52_OPEN_SB] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L52_BJ_LNEG THEN REWRITE_TAC[NS_P55L52_OPEN_SB; LIFT_DROP; ETA_AX] THEN
      MATCH_MP_TAC NS_P55L52_BJ_AVGM THEN
      EXISTS_TAC `{w:real^2 | --d1 < w$1 /\ abs(w$2) < &1}` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC NS_P55L52_BJ_LMUL THEN REWRITE_TAC[NS_P55L52_OPEN_SB] THEN
      MP_TAC(SPECL [`h:real`; `R:real`] NS_P55L52_BJ_BASICS) THEN ASM_SIMP_TAC[] THEN
      DISCH_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_RTH THEN ASM_SIMP_TAC[];
      X_GEN_TAC `w:real^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[ns_p55_Tthm; ns_p55_avgm; LIFT_DROP] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`h:real`; `n:num`;
                 `ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs`;
                 `ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us`;
                 `ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps`;
                 `{w:real^2 | --d1 < w$1 /\ abs(w$2) < &1}`; `(w:real^2)$1`; `(w:real^2)$2`]
        NS_P55L52_STRESS_AVG) THEN
      REWRITE_TAC[NS_P55L52_VEC2_ETA] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[];
        SIMP_TAC[]]];
    (* the axial stress *)
    SUBGOAL_THEN
     `ns_p55l52_bj {w:real^2 | Xa < w$1 /\ w$1 < R /\ abs(w$2) < &1}
        (ns_p55_avgm (\w:real^2. lift(ns_p55_rz h
          (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
          (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps)
          n (w$1) (w$2))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NS_P55L52_BJ_SUBSET THEN
      EXISTS_TAC `{w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_P55L52_BJ_AVGM THEN
      EXISTS_TAC `{w:real^2 | --d1 < w$1 /\ abs(w$2) < &1}` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_P55L52_BJ_RZ THEN ASM_SIMP_TAC[] THEN
      ASM_REWRITE_TAC[NS_P55L52_CHG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_p55l52_bj {w:real^2 | Xa < w$1 /\ w$1 < R /\ abs(w$2) < &1} (\w. lift(w$1)) /\
      ns_p55l52_bj {w:real^2 | Xa < w$1 /\ w$1 < R /\ abs(w$2) < &1}
        (\w. lift(inv(sqrt(&2 * w$1))))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_COEF2 THEN ASM_REWRITE_TAC[] THEN
      (SUBGOAL_THEN `open {w:real^2 | Xa / &2 < w$1}` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
      TRY(MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      SUBGOAL_THEN `smooth_map_on {w:real^2 | Xa / &2 < w$1} (\w:real^2. lift(sqrt(&2 * w$1)))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`{w:real^2 | Xa / &2 < w$1}`; `\w:real^2. lift(&2 * w$1)`]
          SMOOTH_MAP_ON_LIFT_SQRT) THEN
        REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [NS_P55L52_SMOOTH_TAC; ALL_TAC] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `!w:real^2. w IN {w:real^2 | Xa / &2 < w$1} ==> ~(sqrt(&2 * w$1) = &0)`
      ASSUME_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MP_TAC(SPEC `&2 * (w:real^2)$1` SQRT_POS_LT) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `inv x = &1 / x`] THEN NS_P55L52_SMOOTH_TAC);
      ALL_TAC] THEN
    MATCH_MP_TAC NS_P55L52_BJ_EQ THEN
    EXISTS_TAC `\w:real^2. lift(--(w$1 * drop(ns_p55_avgm (\w:real^2. lift(ns_p55_rz h
          (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
          (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps)
          n (w$1) (w$2))) w)) * inv(sqrt(&2 * w$1)))` THEN
    REWRITE_TAC[NS_P55L52_OPEN_SB] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `open {w:real^2 | Xa < w$1 /\ w$1 < R /\ abs(w$2) < &1}` ASSUME_TAC THENL
       [REWRITE_TAC[NS_P55L52_OPEN_SB]; ALL_TAC] THEN
      NS_P55L52_BJ_TAC;
      X_GEN_TAC `w:real^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[ns_p55_Tzm; ns_p55_avgm; LIFT_DROP; GSYM real_div] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`h:real`; `n:num`;
                 `ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs`;
                 `ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us`;
                 `ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps`;
                 `{w:real^2 | --d1 < w$1 /\ abs(w$2) < &1}`; `(w:real^2)$1`; `(w:real^2)$2`]
        NS_P55L52_STRESS_AVG) THEN
      REWRITE_TAC[NS_P55L52_VEC2_ETA] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[];
        SIMP_TAC[]]]]);;

(* |T0| is bounded below on compact subintervals of (Xa, Xb).                  *)
let NS_P55L52_ZETA_MIN = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) A0 B0.
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     Xa < A0 /\ A0 <= B0 /\ B0 < Xb
     ==> ?m0. &0 < m0 /\
              !X eta. A0 <= X /\ X <= B0 /\ abs eta < &1
                      ==> m0 <= sqrt(ns_profT0th h Fp U X eta pow 2 +
                                     ns_profT0z h Fp U Pi X eta pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_LP_ZETA) THEN
  DISCH_THEN(X_CHOOSE_THEN `zeta:real->real` (X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`zeta:real->real`; `real_interval[A0,B0]`] REAL_CONTINUOUS_ATTAINS_INF) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_COMPACT_INTERVAL; REAL_INTERVAL_EQ_EMPTY; REAL_NOT_LT] THEN
    ASM_REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c * zeta(x0:real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `c * zeta(X:real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* The weight delta^(-N) is at least 1 on (Xa, Xb).                             *)
let NS_P55L52_DELTA_GE1 = prove
 (`!Xa Xb X N.
     &0 < Xa /\ Xa < X /\ X < Xb
     ==> &1 <= min (&1) (min (log(X / Xa)) (log(Xb / X))) rpow (--(&N))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_1_LE THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(X / Xa) /\ &0 < log(Xb / X)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < min (&1) (min (log(X / Xa)) (log(Xb / X))) /\
                min (&1) (min (log(X / Xa)) (log(Xb / X))) <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RPOW_1_LE THEN ASM_REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC]);;

let NS_P55L52_SUM01 = prove
 (`!f. sum(0..1) f = f 0 + f 1`,
  REWRITE_TAC[num_CONV `1`; SUM_CLAUSES_NUMSEG; LE_0] THEN REWRITE_TAC[ARITH]);;

(* Beyond the patch the order-1 angular residual is -Z^[2] Fp.                  *)
let NS_P55L52_RTH1_TAIL = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) x eta.
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin 1 Fs Us Ps /\
     p2 < x /\ abs eta < &1
     ==> ns_p55_rth h
           (ns_p55l52_chg 1 (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb 1 Fs Us Fi Ui) Fs)
           (ns_p55l52_chg 1 (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb 1 Fs Us Fi Ui) Us)
           1 x eta =
         --(ns_p55_Z2 h (--(&1 + h)) Fp (vector[x;eta]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`; `a:real`;
                `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                `1`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `Ps:num->real^2->real^1`] NS_P55L52_SUPP) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `F1 = ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb 1 Fs Us Fi Ui` THEN
  ABBREV_TAC `U1 = ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb 1 Fs Us Fi Ui` THEN
  REWRITE_TAC[NS_P55L52_CHG] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `1`) (K ALL_TAC)) THEN
  REWRITE_TAC[LE_REFL; ARITH] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_p55_rth; NS_P55L52_SUM01; ARITH; NS_P55L52_CHG] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_p55l52_H] o check (fun th ->
    ns_p55l52_has_const "ns_p55l52_H" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_pv (U1:real^2->real^1) x eta = &0 /\ ns_p55_V0X h 1 U1 x eta = &0`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{w:real^2 | p2 < w$1 /\ abs(w$2) < &1}`; `F1:real^2->real^1`;
                 `vector[x;eta]:real^2`; `h:real`; `--(&1 + h) + ns_p55_lam h 1`; `1`]
    NS_P55L52_ZERO_OPS) THEN
  MP_TAC(ISPECL [`{w:real^2 | p2 < w$1 /\ abs(w$2) < &1}`; `F1:real^2->real^1`;
                 `vector[x;eta]:real^2`; `h:real`; `--(&1 + h) + ns_p55_lam h 0`; `1`]
    NS_P55L52_ZERO_OPS) THEN
  REWRITE_TAC[NS_P55L52_OPEN_EXT; IN_ELIM_THM; VECTOR_2] THEN
  SUBGOAL_THEN `!y:real^2. p2 < y$1 /\ abs(y$2) < &1 ==> (F1:real^2->real^1) y = vec 0`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_PV_ZERO_VEC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(y:real^2)$1`; `(y:real^2)$2`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_pv; ns_pX; ns_p55_pXX; DROP_VEC; ns_p55_lam; REAL_MUL_LZERO;
                  REAL_MUL_RZERO; REAL_ADD_RID] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_pv]) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_P55L52_DIV_HELPER = prove
 (`!a c x:real. a + --c = &0 ==> --a / x = --(c / x)`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `a:real = c` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* The order-1 angular stress beyond the patch, from the vanishing total.        *)
let NS_P55L52_TTH1_TAIL = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) X eta.
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin 1 Fs Us Ps /\
     p2 < X /\ X <= Xb /\ abs eta < &1
     ==> ns_p55_Tth h
           (ns_p55l52_chg 1 (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb 1 Fs Us Fi Ui) Fs)
           (ns_p55l52_chg 1 (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb 1 Fs Us Fi Ui) Us)
           1 X eta =
         --(real_integral (real_interval[X,Xb])
               (\x. x * ns_p55_Z2 h (--(&1 + h)) Fp (vector[x;eta])) / X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_H_NUM) THEN
  MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`; `a:real`;
                `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                `1`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `Ps:num->real^2->real^1`] NS_P55L52_SUPP) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `Fs' = ns_p55l52_chg 1 (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb 1 Fs Us Fi Ui) Fs` THEN
  ABBREV_TAC `Us' = ns_p55l52_chg 1 (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb 1 Fs Us Fi Ui) Us` THEN
  ABBREV_TAC `Ps' = ns_p55l52_chg 1 (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb 1 Fs Us Fi Ui) Ps` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `d1:real` NS_P55L52_STRIP_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `1`; `Fs':num->real^2->real^1`; `Us':num->real^2->real^1`;
                 `Ps':num->real^2->real^1`; `{w:real^2 | --d1 < w$1 /\ abs(w$2) < &1}`]
    NS_P55L52_RTH_RZ_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. x * ns_p55_rth h (Fs':num->real^2->real^1) Us' 1 x eta)
    real_integrable_on real_interval[&0,Xb] /\
    (\x. x * ns_p55_Z2 h (--(&1 + h)) (Fp:real^2->real^1) (vector[x;eta]))
    real_integrable_on real_interval[X,Xb]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THENL
     [MP_TAC(ISPECL [`{w:real^2 | --d1 < w$1 /\ abs(w$2) < &1}`;
                     `\w:real^2. lift(w$1 * ns_p55_rth h (Fs':num->real^2->real^1) Us' 1
                                   (w$1) (w$2))`;
                     `eta:real`; `real_interval[&0,Xb]`] NSMF_PV_CONT) THEN
      REWRITE_TAC[ns_pv; LIFT_DROP; VECTOR_2; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_REAL_INTERVAL; IN_ELIM_THM; VECTOR_2] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `smooth_map_on {w:real^2 | --d1 < w$1 /\ abs(w$2) < &1} (Fp:real^2->real^1)`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th ->
          ns_p55l52_has_const "smooth_map_on" (concl th) && is_forall (concl th) &&
          can (find_term (fun t -> t = `Fs':num->real^2->real^1`)) (concl th))) THEN
        ASM_REWRITE_TAC[LE_0] THEN SIMP_TAC[];
        ALL_TAC] THEN
      ABBREV_TAC `V = {w:real^2 | --d1 < w$1 /\ abs(w$2) < &1}` THEN
      SUBGOAL_THEN `!x. x IN real_interval[X,Xb] ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
       [EXPAND_TAC "V" THEN REWRITE_TAC[IN_REAL_INTERVAL; IN_ELIM_THM; VECTOR_2] THEN
        REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      NS_P55L52_CONT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. x * ns_p55_rth h (Fs':num->real^2->real^1) Us' 1 x eta`;
                 `&0`; `Xb:real`; `X:real`] REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`; `a:real`;
                `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                `1`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `Ps:num->real^2->real^1`; `Xb:real`; `eta:real`] NS_P55L52_TOT_TH) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `real_integral (real_interval[X,Xb])
      (\x. x * ns_p55_rth h (Fs':num->real^2->real^1) Us' 1 x eta) =
    --(real_integral (real_interval[X,Xb])
         (\x. x * ns_p55_Z2 h (--(&1 + h)) (Fp:real^2->real^1) (vector[x;eta])))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_INTEGRAL_NEG] THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["Fs'"; "Us'"] THEN
    MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                  `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                  `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`; `a:real`;
                  `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                  `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                  `Ps:num->real^2->real^1`; `x:real`; `eta:real`] NS_P55L52_RTH1_TAIL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55_Tth] THEN MATCH_ACCEPT_TAC NS_P55L52_DIV_HELPER);;

(* The axial stress vanishes beyond Xp for every n >= 1.                         *)
let NS_P55L52_TZ_FAR = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) X eta.
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps /\
     ns_p55l52_rXp Xv Xb <= X /\ abs eta < &1
     ==> ns_p55_Tz h
           (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
           (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps)
           n X eta = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_Tz] THEN
  MP_TAC(INST [`X:real`,`Y:real`] (SPEC_ALL NS_P55L52_TOT_Z)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_NEG_0; real_div; REAL_MUL_LZERO]);;

let NS_P55L52_IP_LOCAL_ZERO = prove
 (`!l s (f:real^2->real^1) w.
     open s /\ w IN s /\ (!y. y IN s ==> f y = vec 0) ==> iterated_partial l f w = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^2->bool`; `f:real^2->real^1`;
                 `(\x. vec 0):real^2->real^1`; `w:real^2`] NS_JET_ITERATED_PARTIAL_LOCAL_AT) THEN
  ASM_SIMP_TAC[NS_P55L52_ITERATED_PARTIAL_ZERO]);;

(* The case analysis of the stress bound (5.13).                                *)
let NS_P55L52_CASES_BOUND = prove
 (`!a b t dl A m0 C3 Xa Xm Xst Xb X n.
     Xa < X /\ X < Xb /\ &0 < m0 /\ &0 <= t /\ &1 <= dl /\
     (X < Xm ==> a = &0 /\ b = &0) /\
     (Xm <= X /\ X <= Xst ==> a <= A /\ b <= A /\ m0 <= t) /\
     (Xst < X ==> b = &0 /\ (2 <= n ==> a = &0) /\ (~(2 <= n) ==> a <= C3 * t * dl)) /\
     &0 <= a /\ &0 <= b
     ==> a + b <= (abs C3 + &2 * abs A / m0) * t * dl /\
         (2 <= n ==> a + b <= (&2 * abs A / m0) * t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `K = &2 * abs A / m0` THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs C3 * t * dl /\ &0 <= K * t /\ &0 <= K * t * dl /\
                K * t <= K * t * dl /\ C3 * t * dl <= abs C3 * t * dl`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= t * dl` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abs C3 + K) * t * dl = abs C3 * t * dl + K * t * dl` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `X < Xm` THENL
   [SUBGOAL_THEN `a = &0 /\ b = &0` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ADD_LID] THEN REPEAT STRIP_TAC THEN
    TRY(MATCH_MP_TAC REAL_LE_ADD) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `X <= Xst` THENL
   [SUBGOAL_THEN `a <= A /\ b <= A /\ m0 <= t` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(X < Xm)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `a + b <= K * t` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K * m0` THEN CONJ_TAC THENL
       [EXPAND_TAC "K" THEN
        SUBGOAL_THEN `(&2 * abs A / m0) * m0 = &2 * abs A` SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < m0` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
        MP_TAC(SPEC `A:real` REAL_ABS_LE) THEN
        UNDISCH_TAC `a <= A` THEN UNDISCH_TAC `b <= A` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC(REAL_ARITH `!x y z w. x <= y /\ y <= z /\ &0 <= w ==> x <= w + z`) THEN
    EXISTS_TAC `K * t` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `b = &0 /\ (2 <= n ==> a = &0) /\ (~(2 <= n) ==> a <= C3 * t * dl)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `~(X <= Xst)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `2 <= n` THENL
   [SUBGOAL_THEN `a = &0` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ADD_LID] THEN REPEAT STRIP_TAC THEN
    TRY(MATCH_MP_TAC REAL_LE_ADD) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `a <= C3 * t * dl` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ADD_RID] THEN
    MATCH_MP_TAC(REAL_ARITH `!x y z w. x <= y /\ y <= w /\ &0 <= z ==> x <= w + z`) THEN
    EXISTS_TAC `C3 * t * dl` THEN ASM_REWRITE_TAC[]]);;

let NS_P55L52_CASES_BOUND1 = prove
 (`!a b t dl A m0 C3 Xa Xm Xst Xb X n.
     Xa < X /\ X < Xb /\ &0 < m0 /\ &0 <= t /\ &1 <= dl /\
     (X < Xm ==> a = &0 /\ b = &0) /\
     (Xm <= X /\ X <= Xst ==> a <= A /\ b <= A /\ m0 <= t) /\
     (Xst < X ==> b = &0 /\ (2 <= n ==> a = &0) /\ (~(2 <= n) ==> a <= C3 * t * dl)) /\
     &0 <= a /\ &0 <= b
     ==> a + b <= (abs C3 + &2 * abs A / m0) * t * dl`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_P55L52_CASES_BOUND) THEN
  SIMP_TAC[]);;

let NS_P55L52_CASES_BOUND2 = prove
 (`!a b t A m0 Xa Xm Xst Xb X n.
     2 <= n /\ Xa < X /\ X < Xb /\ &0 < m0 /\ &0 <= t /\
     (X < Xm ==> a = &0 /\ b = &0) /\
     (Xm <= X /\ X <= Xst ==> a <= A /\ b <= A /\ m0 <= t) /\
     (Xst < X ==> b = &0 /\ (2 <= n ==> a = &0)) /\
     &0 <= a /\ &0 <= b
     ==> a + b <= (&2 * abs A / m0) * t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `t:real`; `&1`; `A:real`; `m0:real`; `&0`; `Xa:real`;
                `Xm:real`; `Xst:real`; `Xb:real`; `X:real`; `n:num`] NS_P55L52_CASES_BOUND) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN ANTS_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp (concl th) && can (find_term (fun t -> t = `Xst:real`)) (lhand(concl th)) &&
      not(can (find_term (fun t -> t = `Xm:real`)) (lhand(concl th))))) THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* The weighted stress bounds (5.13) of the order-n construction.              *)
let NS_P55L52_STRESS_BOUNDS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps /\
     ns_p55l52_tflat h Xa Xb Fp U Pi
     ==> let Tt = ns_p55_Tthm h
                    (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
                    (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us) n
         and Tz = ns_p55_Tzm h
                    (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
                    (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps) n in
         (!l. ALL (\i. 1 <= i /\ i <= 2) l
              ==> ?C N. !X eta. Xa < X /\ X < Xb /\ abs eta < &1
                    ==> norm(iterated_partial l Tt (vector[X; eta])) +
                        norm(iterated_partial l Tz (vector[X; eta]))
                        <= C * sqrt(ns_profT0th h Fp U X eta pow 2 +
                                    ns_profT0z h Fp U Pi X eta pow 2) *
                           min (&1) (min (log(X / Xa)) (log(Xb / X))) rpow (--(&N))) /\
         (2 <= n ==> !l. ALL (\i. 1 <= i /\ i <= 2) l
                         ==> ?C. !X eta. Xa < X /\ X < Xb /\ abs eta < &1
                                 ==> norm(iterated_partial l Tt (vector[X; eta])) +
                                     norm(iterated_partial l Tz (vector[X; eta]))
                                     <= C * sqrt(ns_profT0th h Fp U X eta pow 2 +
                                                 ns_profT0z h Fp U Pi X eta pow 2))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ns_p55l52_tflat; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `Xs:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "flat")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_H_NUM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_p55l52_H] o check (fun th ->
    ns_p55l52_has_const "ns_p55l52_H" (concl th))) THEN
  ABBREV_TAC `Xst = (max Xs (ns_p55l52_rXp Xv Xb) + Xb) / &2` THEN
  SUBGOAL_THEN `Xs < Xst /\ ns_p55l52_rXp Xv Xb < Xst /\ Xst < Xb /\
                ns_p55l52_rXm Xa a p1 <= Xst`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Xst" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                `ns_p55l52_rXm Xa a p1`; `Xst:real`] NS_P55L52_ZETA_MIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`; `a:real`;
                `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `Ps:num->real^2->real^1`; `Xb + &1`] NS_P55L52_STRESS_BJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_P55L52_BJ_LISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bjt" o CONJUNCT2) (LABEL_TAC "bjz" o CONJUNCT2)) THEN
  (* vanishing near the axis *)
  SUBGOAL_THEN
   `!l X eta. &0 < X /\ X < ns_p55l52_rXm Xa a p1 /\ abs eta < &1
      ==> iterated_partial l (ns_p55_Tthm h
            (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
            (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us) n)
            (vector[X;eta]) = vec 0 /\
          iterated_partial l (ns_p55_Tzm h
            (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
            (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps) n)
            (vector[X;eta]) = vec 0`
  (LABEL_TAC "z1") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
    (MATCH_MP_TAC NS_P55L52_IP_LOCAL_ZERO THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ w$1 < ns_p55l52_rXm Xa a p1 /\ abs(w$2) < &1}` THEN
    ASM_REWRITE_TAC[NS_P55L52_OPEN_SB; IN_ELIM_THM; VECTOR_2] THEN
    X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
    REWRITE_TAC[ns_p55_Tthm; ns_p55_Tzm; GSYM LIFT_NUM; LIFT_EQ] THEN
    MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                  `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                  `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`; `a:real`;
                  `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                  `n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                  `Ps:num->real^2->real^1`] NS_P55L52_STRESS_AXIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`(y:real^2)$1`; `(y:real^2)$2`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  (* vanishing far out *)
  SUBGOAL_THEN
   `!l X eta. ns_p55l52_rXp Xv Xb < X /\ abs eta < &1
      ==> iterated_partial l (ns_p55_Tzm h
            (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
            (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps) n)
            (vector[X;eta]) = vec 0 /\
          (2 <= n ==> iterated_partial l (ns_p55_Tthm h
            (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
            (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us) n)
            (vector[X;eta]) = vec 0)`
  (LABEL_TAC "z2") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN TRY DISCH_TAC THEN
    MATCH_MP_TAC NS_P55L52_IP_LOCAL_ZERO THEN
    EXISTS_TAC `{w:real^2 | ns_p55l52_rXp Xv Xb < w$1 /\ abs(w$2) < &1}` THEN
    ASM_REWRITE_TAC[NS_P55L52_OPEN_EXT; IN_ELIM_THM; VECTOR_2] THEN
    X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
    REWRITE_TAC[ns_p55_Tthm; ns_p55_Tzm; GSYM LIFT_NUM; LIFT_EQ] THENL
     [MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                    `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                    `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`; `a:real`;
                    `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`;
                    `Pin:num->real^2->real^1`; `n:num`; `Fs:num->real^2->real^1`;
                    `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`;
                    `(y:real^2)$1`; `(y:real^2)$2`] NS_P55L52_TZ_FAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                    `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                    `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`; `a:real`;
                    `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`;
                    `Pin:num->real^2->real^1`; `n:num`; `Fs:num->real^2->real^1`;
                    `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`] NS_P55L52_STRESS_FAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`(y:real^2)$1`; `(y:real^2)$2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  (* the order-1 tail *)
  SUBGOAL_THEN
   `n = 1 ==> !l X eta. p2 < X /\ X < Xb /\ abs eta < &1
      ==> iterated_partial l (ns_p55_Tthm h
            (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
            (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us) n)
            (vector[X;eta]) =
          iterated_partial l
            (\w:real^2. lift(--(real_integral (real_interval[w$1,Xb])
               (\x. x * ns_p55_Z2 h (--(&1 + h)) Fp (vector[x; w$2])) / w$1)))
            (vector[X;eta])`
  (LABEL_TAC "z4") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `{w:real^2 | p2 < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}` THEN
    ASM_REWRITE_TAC[NS_P55L52_OPEN_SB; IN_ELIM_THM; VECTOR_2] THEN
    X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN REWRITE_TAC[ns_p55_Tthm] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_P55L52_TTH1_TAIL THEN
    MAP_EVERY EXISTS_TAC [`Xan:real`; `cinf:real`; `m1:real`; `m2:real`; `U:real^2->real^1`;
                          `Pi:real^2->real^1`; `Pin:num->real^2->real^1`;
                          `Ps:num->real^2->real^1`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!X eta. Xa < X /\ X < Xb /\ abs eta < &1
                        ==> &0 <= sqrt(ns_profT0th h Fp U X eta pow 2 +
                                       ns_profT0z h Fp U Pi X eta pow 2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SQRT_POS_LE THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    USE_THEN "bjt" (MP_TAC o C MATCH_MP (ASSUME `ALL (\i. 1 <= i /\ i <= 2) (l:num list)`) o
                    SPEC `l:num list`) THEN
    DISCH_THEN(X_CHOOSE_TAC `A1:real`) THEN
    USE_THEN "bjz" (MP_TAC o C MATCH_MP (ASSUME `ALL (\i. 1 <= i /\ i <= 2) (l:num list)`) o
                    SPEC `l:num list`) THEN
    DISCH_THEN(X_CHOOSE_TAC `A2:real`) THEN
    USE_THEN "flat" (MP_TAC o C MATCH_MP (ASSUME `ALL (\i. 1 <= i /\ i <= 2) (l:num list)`) o
                    SPEC `l:num list`) THEN
    DISCH_THEN(X_CHOOSE_THEN `C3:real` (X_CHOOSE_TAC `N3:num`)) THEN
    EXISTS_TAC `abs C3 + &2 * abs (max A1 A2) / m0` THEN EXISTS_TAC `N3:num` THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_CASES_BOUND1 THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `ns_p55l52_rXm Xa a p1`; `Xst:real`; `Xb:real`;
                          `X:real`; `n:num`] THEN
    ASM_SIMP_TAC[NORM_POS_LE; NS_P55L52_DELTA_GE1] THEN REPEAT CONJ_TAC THENL
     [(* near the axis *)
      DISCH_TAC THEN USE_THEN "z1" (MP_TAC o SPECL [`l:num list`; `X:real`; `eta:real`]) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[NORM_0]];
      (* the middle range *)
      STRIP_TAC THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A1:real` THEN
          REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
      TRY(MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A2:real` THEN
          REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      (* the outer range *)
      DISCH_TAC THEN
      USE_THEN "z2" (MP_TAC o SPECL [`l:num list`; `X:real`; `eta:real`]) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[NORM_0] THEN CONJ_TAC THENL
       [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
        ASM_SIMP_TAC[NORM_0];
        DISCH_TAC THEN SUBGOAL_THEN `n = 1` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        USE_THEN "z4" (MP_TAC o C MATCH_MP (ASSUME `n = 1`)) THEN
        DISCH_THEN(MP_TAC o SPECL [`l:num list`; `X:real`; `eta:real`]) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]];
    DISCH_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    USE_THEN "bjt" (MP_TAC o C MATCH_MP (ASSUME `ALL (\i. 1 <= i /\ i <= 2) (l:num list)`) o
                    SPEC `l:num list`) THEN
    DISCH_THEN(X_CHOOSE_TAC `A1:real`) THEN
    USE_THEN "bjz" (MP_TAC o C MATCH_MP (ASSUME `ALL (\i. 1 <= i /\ i <= 2) (l:num list)`) o
                    SPEC `l:num list`) THEN
    DISCH_THEN(X_CHOOSE_TAC `A2:real`) THEN
    EXISTS_TAC `&2 * abs (max A1 A2) / m0` THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_CASES_BOUND2 THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `ns_p55l52_rXm Xa a p1`; `Xst:real`; `Xb:real`;
                          `X:real`; `n:num`] THEN
    ASM_SIMP_TAC[NORM_POS_LE] THEN REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN USE_THEN "z1" (MP_TAC o SPECL [`l:num list`; `X:real`; `eta:real`]) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[NORM_0]];
      STRIP_TAC THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A1:real` THEN
          REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
      TRY(MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A2:real` THEN
          REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      USE_THEN "z2" (MP_TAC o SPECL [`l:num list`; `X:real`; `eta:real`]) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[NORM_0]]]]);;

(* ========================================================================= *)
(* Fragment f22: the stress conditions, the order-n step and Lemma 5.2 with  *)
(* the uniformity hypotheses on the inner hierarchy.                          *)
(* ========================================================================= *)

let NS_P55L52_FSTRESS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps /\
     ns_p55l52_tflat h Xa Xb Fp U Pi
     ==> ns_p55_fstress h Xa Xb Fp U Pi (ns_p55l52_rXm Xa a p1) (ns_p55l52_rXp Xv Xb)
           (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
           (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
           (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_H_NUM) THEN
  MP_TAC(SPEC_ALL NS_P55L52_STRESS_BOUNDS) THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55L52_SUPP) THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_p55_fstress] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `n:num`;
                   `ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs`;
                   `ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us`;
                   `ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps`;
                   `d:real`] NS_P55L52_STRESS_SMOOTH) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`h:real`; `n:num`;
                   `ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs`;
                   `ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us`;
                   `ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps`;
                   `d:real`] NS_P55L52_STRESS_SMOOTH) THEN
    ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THENL
     [MP_TAC(SPEC_ALL NS_P55L52_STRESS_AXIS) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC_ALL NS_P55L52_STRESS_FAR) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL NS_P55L52_STRESS_FAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* One order-n step of Lemma 5.2.                                              *)
let NS_P55L52_STEP = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55l52_H h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi a Fi Ui Pin n Fs Us Ps /\
     ns_p55l52_tflat h Xa Xb Fp U Pi
     ==> ns_p55_final h p2 (ns_p55l52_rXm Xa a p1) (ns_p55l52_rXp Xv Xb) Fi Ui Pin
           (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
           (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
           (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps) n /\
         ns_p55_fstress h Xa Xb Fp U Pi (ns_p55l52_rXm Xa a p1) (ns_p55l52_rXp Xv Xb)
           (ns_p55l52_chg n (ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Fs)
           (ns_p55l52_chg n (ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Us)
           (ns_p55l52_chg n (ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui) Ps) n`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPEC_ALL NS_P55L52_FINAL); MP_TAC(SPEC_ALL NS_P55L52_FSTRESS)] THEN
  ASM_REWRITE_TAC[]);;

(* Lemma 5.2 (the inductive extension step), with the uniformity hypotheses   *)
(* ns_p55l52_unif on the inner hierarchy (statement problems I1, I2: they are  *)
(* not implied by ns_p55_inner), conditional on the terminal flatness          *)
(* ns_p55l52_tflat of the leading profile (a property of Theorem 4.6 data).    *)
let NS_P55L52_LEMMA_5_2_COND = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     ns_p55_terminal h Xa Xb cinf Fp U Pi /\
     Fi 0 = Fp /\ Ui 0 = U /\ Pin 0 = Pi /\ ns_p55_inner h Xa Xan a Fi Ui Pin /\
     ns_p55l52_unif a Fi Ui /\ ns_p55l52_tflat h Xa Xb Fp U Pi
     ==> ?Xm Xp.
           Xa < Xm /\ Xm < a pow 2 /\ Xv <= Xp /\ Xp < Xb /\
           !n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
             1 <= n /\ Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
             (!j. 1 <= j /\ j < n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps j)
             ==> ?(Fn:real^2->real^1) (Un:real^2->real^1) (Pn:real^2->real^1).
                   ns_p55_final h p2 Xm Xp Fi Ui Pin
                     (\k. if k = n then Fn else Fs k) (\k. if k = n then Un else Us k)
                     (\k. if k = n then Pn else Ps k) n /\
                   ns_p55_fstress h Xa Xb Fp U Pi Xm Xp
                     (\k. if k = n then Fn else Fs k) (\k. if k = n then Un else Us k)
                     (\k. if k = n then Pn else Ps k) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ns_p55l52_rXm Xa a p1`; `ns_p55l52_rXp Xv Xb`] THEN
  SUBGOAL_THEN `Xa < a pow 2 /\ Xa < p1 /\ p1 < p2 /\ p2 < Xv /\ Xv < Xb` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_p55_inner h Xa Xan a (Fi:num->real^2->real^1) Ui Pin` THEN
    UNDISCH_TAC `ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
                   (Fp:real^2->real^1) U Pi` THEN
    REWRITE_TAC[ns_leading_profiles; ns_p55_inner] THEN REPEAT STRIP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_RADII) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ns_p55l52_oF h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui`;
    `ns_p55l52_oU lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui`;
    `ns_p55l52_oP h lam cpatch p1 p2 Xa a Xv Xb n Fs Us Fi Ui`] THEN
  MP_TAC(SPEC_ALL NS_P55L52_STEP) THEN REWRITE_TAC[ns_p55l52_chg] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[ns_p55l52_H]);;

(* ========================================================================= *)
(* Fragment t1: weighted jet bounds (pointwise bounds A x on all iterated    *)
(* partials up to order m; adapted from ns_jet_bound of ns_jet_bounds.ml)    *)
(* and the weighted classes wcls S W q: smooth maps with                     *)
(* |d^l f| <= C W q^N on S, used for the flatness at Xb of the order-1       *)
(* stress (weight W = exp(-4 / log(Xb / X)^2), q = 1 / log(Xb / X)).         *)
(* ========================================================================= *)

let ns_p55l52_wjb = new_definition
 `ns_p55l52_wjb m (s:real^M->bool) (f:real^M->real^N) (A:real^M->real) <=>
    !l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m /\ x IN s
          ==> norm(iterated_partial l f x) <= A x`;;

let NS_P55L52_WJB_MONO = prove
 (`!m n s (f:real^M->real^N) A B.
      ns_p55l52_wjb m s f A /\ n <= m /\ (!x. x IN s ==> A x <= B x)
      ==> ns_p55l52_wjb n s f B`,
  REWRITE_TAC[ns_p55l52_wjb] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a")
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b"))) THEN
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `(A:real^M->real) x` THEN
  CONJ_TAC THENL
   [USE_THEN "a" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    USE_THEN "b" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_P55L52_WJB_LE = prove
 (`!m s (f:real^M->real^N) A B.
      ns_p55l52_wjb m s f A /\ (!x. x IN s ==> A x <= B x)
      ==> ns_p55l52_wjb m s f B`,
  MESON_TAC[NS_P55L52_WJB_MONO; LE_REFL]);;

let NS_P55L52_WJB_SUC_IMP = prove
 (`!m s (f:real^M->real^N) A.
      ns_p55l52_wjb (SUC m) s f A ==> ns_p55l52_wjb m s f A`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_WJB_MONO THEN
  MAP_EVERY EXISTS_TAC [`SUC m`; `A:real^M->real`] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN ARITH_TAC);;

let NS_P55L52_WJB_EQ_OPEN = prove
 (`!m s (f:real^M->real^N) g A.
      open s /\ (!x. x IN s ==> f x = g x) /\ ns_p55l52_wjb m s f A
      ==> ns_p55l52_wjb m s g A`,
  REWRITE_TAC[ns_p55l52_wjb] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (g:real^M->real^N) x = iterated_partial l f x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_P55L52_WJB_0 = prove
 (`!s (f:real^M->real^N) A.
      ns_p55l52_wjb 0 s f A <=> !x. x IN s ==> norm(f x) <= A x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55l52_wjb; LE; LENGTH_EQ_NIL] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `x:real^M`]) THEN
    ASM_REWRITE_TAC[ALL; iterated_partial];
    ASM_SIMP_TAC[ALL; iterated_partial]]);;

let NS_P55L52_WJB_SUC = prove
 (`!m s (f:real^M->real^N) A.
      ns_p55l52_wjb (SUC m) s f A <=>
      (!x. x IN s ==> norm(f x) <= A x) /\
      (!i. 1 <= i /\ i <= dimindex(:M)
           ==> ns_p55l52_wjb m s (partial_derivative i f) A)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[ns_p55l52_wjb] THEN DISCH_TAC THEN CONJ_TAC THENL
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
    REWRITE_TAC[ns_p55l52_wjb] THEN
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
       `ns_p55l52_wjb m s (partial_derivative i (f:real^M->real^N)) A`
      MP_TAC THENL
       [USE_THEN "d" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ns_p55l52_wjb] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let NS_P55L52_WJB_ADD = prove
 (`!m s (f:real^M->real^N) g A B.
    open s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_p55l52_wjb m s f A /\ ns_p55l52_wjb m s g B
    ==> ns_p55l52_wjb m s (\x. f x + g x) (\x. A x + B x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55l52_wjb] THEN STRIP_TAC THEN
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

let NS_P55L52_WJB_MUL = prove
 (`!m s (f:real^M->real^1) (g:real^M->real^N) A B.
    open s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_p55l52_wjb m s f A /\ ns_p55l52_wjb m s g B
    ==> ns_p55l52_wjb m s (\x. drop(f x) % g x) (\x. &2 pow m * A x * B x)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[NS_P55L52_WJB_0; real_pow; REAL_MUL_LID] THEN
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
   `ns_p55l52_wjb m s (f:real^M->real^1) A /\
    ns_p55l52_wjb m s (g:real^M->real^N) B`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_WJB_SUC_IMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ns_p55l52_wjb (SUC m) s (g:real^M->real^N) B` THEN
  UNDISCH_TAC `ns_p55l52_wjb (SUC m) s (f:real^M->real^1) A` THEN
  REWRITE_TAC[NS_P55L52_WJB_SUC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f0") (LABEL_TAC "f1")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0") (LABEL_TAC "g1")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `norm((f:real^M->real^1) x) <= A x /\ norm((g:real^M->real^N) x) <= B x`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
    MATCH_MP_TAC NS_JET_MUL_ARITH0 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_P55L52_WJB_EQ_OPEN THEN
  EXISTS_TAC
   `\x. drop((f:real^M->real^1) x) % partial_derivative i (g:real^M->real^N) x +
        drop(partial_derivative i f x) % g x` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_JET_PARTIAL_MUL_OPEN THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_WJB_LE THEN
  EXISTS_TAC `\x:real^M. &2 pow m * A x * B x + &2 pow m * A x * B x` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NS_P55L52_WJB_ADD THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_MUL_DROP_OPEN; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE;
               ETA_AX] THEN
  CONJ_TAC THEN USE_THEN "IH" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX]);;

let NS_P55L52_WJB_OF_JET = prove
 (`!m s (f:real^M->real^N) A.
      ns_jet_bound m s f A ==> ns_p55l52_wjb m s f (\x. A)`,
  REWRITE_TAC[ns_jet_bound; ns_p55l52_wjb]);;

(* The weighted classes.                                                      *)
let ns_p55l52_wok = new_definition
 `ns_p55l52_wok (S:real^2->bool) (W:real^2->real) (q:real^2->real) <=>
    open S /\ !w. w IN S ==> &0 <= W w /\ &1 <= q w`;;

let ns_p55l52_wcls = new_definition
 `ns_p55l52_wcls (S:real^2->bool) (W:real^2->real) (q:real^2->real) (f:real^2->real^1) <=>
    smooth_map_on S f /\
    !m. ?C N. &0 <= C /\ ns_p55l52_wjb m S f (\w. C * W w * q w pow N)`;;

let NS_P55L52_WARITH_LE = prove
 (`!C1 C2 W q N1 N2.
     &0 <= C1 /\ C1 <= C2 /\ &0 <= W /\ &1 <= q /\ N1 <= N2
     ==> C1 * W * q pow N1 <= C2 * W * q pow N2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]]);;

let NS_P55L52_WARITH_ADD = prove
 (`!C1 C2 W q N1 N2.
     &0 <= C1 /\ &0 <= C2 /\ &0 <= W /\ &1 <= q
     ==> C1 * W * q pow N1 + C2 * W * q pow N2 <= (C1 + C2) * W * q pow (N1 + N2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `C1 * W * q pow N1 <= C1 * W * q pow (N1 + N2) /\
                C2 * W * q pow N2 <= C2 * W * q pow (N1 + N2)` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_WARITH_LE THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_P55L52_WCLS_ADD = prove
 (`!S W q (f:real^2->real^1) g.
     ns_p55l52_wok S W q /\ ns_p55l52_wcls S W q f /\ ns_p55l52_wcls S W q g
     ==> ns_p55l52_wcls S W q (\w. f w + g w)`,
  REWRITE_TAC[ns_p55l52_wok; ns_p55l52_wcls] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_ADD_OPEN]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `N2:num` STRIP_ASSUME_TAC) o
                SPEC `m:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC) o
                SPEC `m:num`) THEN
  MAP_EVERY EXISTS_TAC [`C1 + C2:real`; `N1 + N2:num`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_WJB_LE THEN
  EXISTS_TAC `\w:real^2. C1 * W w * q w pow N1 + C2 * W w * q w pow N2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L52_WJB_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_P55L52_WARITH_ADD THEN ASM_SIMP_TAC[]);;

let NS_P55L52_WCLS_MUL = prove
 (`!S W1 W2 q (f:real^2->real^1) g.
     ns_p55l52_wok S W1 q /\ ns_p55l52_wok S W2 q /\
     ns_p55l52_wcls S W1 q f /\ ns_p55l52_wcls S W2 q g
     ==> ns_p55l52_wcls S (\w. W1 w * W2 w) q (\w. lift(drop(f w) * drop(g w)))`,
  REWRITE_TAC[ns_p55l52_wok; ns_p55l52_wcls; NS_P55L52_PROD_LIFT] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_MUL_DROP_OPEN]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `N2:num` STRIP_ASSUME_TAC) o
                SPEC `m:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC) o
                SPEC `m:num`) THEN
  MAP_EVERY EXISTS_TAC [`&2 pow m * C1 * C2`; `N1 + N2:num`] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_WJB_LE THEN
  EXISTS_TAC `\w:real^2. &2 pow m * (C1 * W1 w * q w pow N1) * (C2 * W2 w * q w pow N2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L52_WJB_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD] THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

let NS_P55L52_WCLS_BJ = prove
 (`!S q (f:real^2->real^1).
     ns_p55l52_bj S f ==> ns_p55l52_wcls S (\w. &1) q f`,
  REWRITE_TAC[ns_p55l52_bj; ns_p55l52_wcls] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `A:real` o SPEC `m:num`) THEN
  MAP_EVERY EXISTS_TAC [`max A (&0)`; `0`] THEN
  REWRITE_TAC[REAL_ARITH `&0 <= max A (&0)`; real_pow; REAL_MUL_RID] THEN
  MATCH_MP_TAC NS_P55L52_WJB_LE THEN EXISTS_TAC `\w:real^2. (A:real)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L52_WJB_OF_JET THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let NS_P55L52_WOK_ONE = prove
 (`!S W q. ns_p55l52_wok S W q ==> ns_p55l52_wok S (\w. &1) q`,
  REWRITE_TAC[ns_p55l52_wok; REAL_POS] THEN MESON_TAC[]);;

let NS_P55L52_WCLS_MUL_BJ = prove
 (`!S W q (c:real^2->real^1) f.
     ns_p55l52_wok S W q /\ ns_p55l52_bj S c /\ ns_p55l52_wcls S W q f
     ==> ns_p55l52_wcls S W q (\w. lift(drop(c w) * drop(f w)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_WOK_ONE) THEN
  MP_TAC(ISPECL [`S:real^2->bool`; `\w:real^2. &1`; `W:real^2->real`; `q:real^2->real`;
                 `c:real^2->real^1`; `f:real^2->real^1`] NS_P55L52_WCLS_MUL) THEN
  ASM_SIMP_TAC[NS_P55L52_WCLS_BJ; REAL_MUL_LID; ETA_AX]);;

let NS_P55L52_WCLS_LMUL = prove
 (`!S W q (a:real^2->real) f.
     ns_p55l52_wok S W q /\ ns_p55l52_bj S (\w. lift(a w)) /\ ns_p55l52_wcls S W q f
     ==> ns_p55l52_wcls S W q (\w. lift(a w * drop(f w)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^2->bool`; `W:real^2->real`; `q:real^2->real`;
                 `\w:real^2. lift(a w)`; `f:real^2->real^1`] NS_P55L52_WCLS_MUL_BJ) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_P55L52_WCLS_PARTIAL = prove
 (`!S W q (f:real^2->real^1) i.
     ns_p55l52_wok S W q /\ ns_p55l52_wcls S W q f /\ 1 <= i /\ i <= 2
     ==> ns_p55l52_wcls S W q (partial_derivative i f)`,
  REWRITE_TAC[ns_p55l52_wok; ns_p55l52_wcls] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) o
                SPEC `SUC m`) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `N:num`] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_p55l52_wjb (SUC m) S (f:real^2->real^1) (\w. C * W w * q w pow N)` THEN
  REWRITE_TAC[NS_P55L52_WJB_SUC; DIMINDEX_2] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

let NS_P55L52_WCLS_EQ = prove
 (`!S W q (f:real^2->real^1) g.
     open S /\ ns_p55l52_wcls S W q f /\ (!w. w IN S ==> f w = g w)
     ==> ns_p55l52_wcls S W q g`,
  REWRITE_TAC[ns_p55l52_wcls] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `f:real^2->real^1` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) o
                  SPEC `m:num`) THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `N:num`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_P55L52_WJB_EQ_OPEN THEN EXISTS_TAC `f:real^2->real^1` THEN
    ASM_REWRITE_TAC[]]);;

let NS_P55L52_WCLS_LADD = prove
 (`!S W q (f:real^2->real) g.
     ns_p55l52_wok S W q /\ ns_p55l52_wcls S W q (\w. lift(f w)) /\
     ns_p55l52_wcls S W q (\w. lift(g w))
     ==> ns_p55l52_wcls S W q (\w. lift(f w + g w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD] THEN
  MATCH_MP_TAC NS_P55L52_WCLS_ADD THEN ASM_REWRITE_TAC[]);;

let NS_P55L52_WCLS_LCMUL = prove
 (`!S W q c (f:real^2->real).
     ns_p55l52_wok S W q /\ ns_p55l52_wcls S W q (\w. lift(f w))
     ==> ns_p55l52_wcls S W q (\w. lift(c * f w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^2->bool`; `W:real^2->real`; `q:real^2->real`;
                 `\w:real^2. (c:real)`; `\w:real^2. lift(f w)`] NS_P55L52_WCLS_LMUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; NS_P55L52_BJ_LCONST]);;

let NS_P55L52_WCLS_LNEG = prove
 (`!S W q (f:real^2->real).
     ns_p55l52_wok S W q /\ ns_p55l52_wcls S W q (\w. lift(f w))
     ==> ns_p55l52_wcls S W q (\w. lift(--(f w)))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_NEG_MINUS1] THEN
  MATCH_MP_TAC NS_P55L52_WCLS_LCMUL THEN ASM_REWRITE_TAC[]);;

let NS_P55L52_WCLS_LSUB = prove
 (`!S W q (f:real^2->real) g.
     ns_p55l52_wok S W q /\ ns_p55l52_wcls S W q (\w. lift(f w)) /\
     ns_p55l52_wcls S W q (\w. lift(g w))
     ==> ns_p55l52_wcls S W q (\w. lift(f w - g w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_sub] THEN
  MATCH_MP_TAC NS_P55L52_WCLS_LADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_P55L52_WCLS_LNEG THEN ASM_REWRITE_TAC[]);;

let NS_P55L52_WCLS_DROP = prove
 (`!S W q (f:real^2->real^1).
     ns_p55l52_wcls S W q (\w. lift(drop(f w))) <=> ns_p55l52_wcls S W q f`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

(* Three-term linear combinations with bounded-jet coefficients, and Z_b.      *)
let NS_P55L52_WCLS_LIN3 = prove
 (`!S W q (a1:real^2->real) a2 a3 (f1:real^2->real^1) f2 f3.
     ns_p55l52_wok S W q /\
     ns_p55l52_bj S (\w. lift(a1 w)) /\ ns_p55l52_bj S (\w. lift(a2 w)) /\
     ns_p55l52_bj S (\w. lift(a3 w)) /\
     ns_p55l52_wcls S W q f1 /\ ns_p55l52_wcls S W q f2 /\ ns_p55l52_wcls S W q f3
     ==> ns_p55l52_wcls S W q
           (\w. lift(a1 w * drop(f1 w) + a2 w * drop(f2 w) + a3 w * drop(f3 w)))`,
  REPEAT STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC NS_P55L52_WCLS_LADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  MATCH_MP_TAC NS_P55L52_WCLS_LMUL THEN ASM_REWRITE_TAC[]);;

let NS_P55L52_WCLS_ZB = prove
 (`!S W q h b (f:real^2->real^1).
     ns_p55l52_wok S W q /\ ns_p55l52_wcls S W q f /\
     ns_p55l52_bj S (\w. lift(w$1)) /\ ns_p55l52_bj S (\w. lift(w$2)) /\
     ns_p55l52_bj S (\w. lift(inv(&1 - &2 * h * w$2 pow 2)))
     ==> ns_p55l52_wcls S W q (\w. lift(ns_Zb h b f w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (S:real^2->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_p55l52_wok]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55l52_wcls S W q (partial_derivative 1 (f:real^2->real^1)) /\
    ns_p55l52_wcls S W q (partial_derivative 2 (f:real^2->real^1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_WCLS_PARTIAL THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w. lift(ns_Zb h b (f:real^2->real^1) w)) =
    (\w. lift((&2 * b * w$2 * inv(&1 - &2 * h * w$2 pow 2)) * drop(f w) +
              ((&1 - w$2 pow 2) * inv(&1 - &2 * h * w$2 pow 2)) *
                drop(partial_derivative 2 f w) +
              (--(&2 * w$2 * w$1) * inv(&1 - &2 * h * w$2 pow 2)) *
                drop(partial_derivative 1 f w)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_Zb; real_div] THEN GEN_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_WCLS_LIN3 THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN NS_P55L52_BJ_TAC);;

(* The bootstrap: if d_1 f = a f and d_2 f = 0 on S, with a polynomially      *)
(* singular at the order of the bounds already known for f, then f is in the  *)
(* class (induction on the order).                                            *)
let NS_P55L52_WJB_ZERO = prove
 (`!m s (f:real^2->real^1) A.
      open s /\ (!x. x IN s ==> f x = vec 0) /\ (!x. x IN s ==> &0 <= A x)
      ==> ns_p55l52_wjb m s f A`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l52_wjb] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `iterated_partial l (f:real^2->real^1) x = vec 0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_P55L52_IP_LOCAL_ZERO THEN EXISTS_TAC `s:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[NORM_0]]);;

let NS_P55L52_WCLS_BOOT = prove
 (`!S W q (f:real^2->real^1) (a:real^2->real).
     ns_p55l52_wok S W q /\ smooth_map_on S f /\ smooth_map_on S (\w. lift(a w)) /\
     (?C0 N0. &0 <= C0 /\ !w. w IN S ==> norm(f w) <= C0 * W w * q w pow N0) /\
     (!w. w IN S ==> partial_derivative 1 f w = a w % f w) /\
     (!w. w IN S ==> partial_derivative 2 f w = vec 0) /\
     (!m C N. &0 <= C /\ ns_p55l52_wjb m S f (\w. C * W w * q w pow N)
              ==> ?C' N'. &0 <= C' /\
                          ns_p55l52_wjb m S (\w. lift(a w)) (\w. C' * q w pow N'))
     ==> ns_p55l52_wcls S W q f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55l52_wok] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `N0:num`
    STRIP_ASSUME_TAC)) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d2") (LABEL_TAC "a")) THEN
  ASM_REWRITE_TAC[ns_p55l52_wcls] THEN INDUCT_TAC THENL
   [MAP_EVERY EXISTS_TAC [`C0:real`; `N0:num`] THEN ASM_REWRITE_TAC[NS_P55L52_WJB_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "a" (MP_TAC o SPECL [`m:num`; `C:real`; `N:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ns_p55l52_wjb m S (partial_derivative 1 (f:real^2->real^1))
      (\w. &2 pow m * (C1 * q w pow N1) * (C * W w * q w pow N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_WJB_EQ_OPEN THEN
    EXISTS_TAC `\w:real^2. drop((\w. lift(a w)) w) % (f:real^2->real^1) w` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[LIFT_DROP] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
      USE_THEN "d1" (fun th -> ASM_SIMP_TAC[th]);
      MATCH_MP_TAC NS_P55L52_WJB_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55l52_wjb m S (partial_derivative 2 (f:real^2->real^1)) (\w. &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_WJB_ZERO THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    USE_THEN "d2" ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`C0 + &2 pow m * C1 * C`; `N0 + N1 + N:num`] THEN
  SUBGOAL_THEN `&0 <= &2 pow m * C1 * C` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_P55L52_WJB_SUC; DIMINDEX_2] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `C0 * W(w:real^2) * q w pow N0` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_P55L52_WARITH_LE THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ARITH_TAC]];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55L52_WJB_LE THEN
    EXISTS_TAC `\w:real^2. &2 pow m * (C1 * q w pow N1) * (C * W w * q w pow N)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&2 pow m * (C1 * q(w:real^2) pow N1) * (C * W w * q w pow N) =
                  (&2 pow m * C1 * C) * W w * q w pow (N1 + N)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_P55L52_WARITH_LE THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ARITH_TAC];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55L52_WJB_LE THEN
    EXISTS_TAC `\w:real^2. &0` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE THEN
    SUBGOAL_THEN `&1 <= (q:real^2->real) w` MP_TAC THENL
     [ASM_SIMP_TAC[]; REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* Fragment t2: the collar functions on S = {Xs < X < Xb, |eta| < 1}:        *)
(* q = 1 / log(Xb / X) is polynomially singular, phi = exp(-4 / log(Xb/X)^2) *)
(* is in the class with weight phi itself (both by the bootstrap of t1).     *)
(* ========================================================================= *)

let ns_p55l52_lq = new_definition
 `ns_p55l52_lq Xb (w:real^2) = inv(log(Xb / w$1))`;;

let ns_p55l52_lphi = new_definition
 `ns_p55l52_lphi Xb (w:real^2) = exp(--(&4) / log(Xb / w$1) pow 2)`;;

(* Translation of a real derivative and partials of maps of X alone.          *)
let NS_P55L52_HRD_SHIFT = prove
 (`!(g:real->real) d a.
     (g has_real_derivative d) (atreal a)
     ==> ((\s. g(a + s)) has_real_derivative d) (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`\x:real. (d:real)`,`g':real->real`; `&1`,`f':real`]
     (ISPECL [`\x:real. x = a`; `\s:real. a + s`; `g:real->real`]
             HAS_REAL_DERIVATIVE_CHAIN)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `&0` o CONJUNCT2) THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  REAL_DIFF_TAC THEN REAL_ARITH_TAC);;

let NS_P55L52_PD_X1D = prove
 (`!(g:real->real) d (w:real^2).
     (\w:real^2. lift(g(w$1))) differentiable (at w) /\
     (g has_real_derivative d) (atreal (w$1))
     ==> partial_derivative 1 (\w:real^2. lift(g(w$1))) w = lift d /\
         partial_derivative 2 (\w:real^2. lift(g(w$1))) w = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_SIM_PD_LINE THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
    SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
             DIMINDEX_2; ARITH; REAL_MUL_RID] THEN
    MATCH_MP_TAC NS_P55L52_HRD_SHIFT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM LIFT_NUM] THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN
    SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
             DIMINDEX_2; ARITH; REAL_MUL_RZERO; REAL_ADD_RID;
             HAS_REAL_DERIVATIVE_CONST]]);;

(* Elementary facts on the strip near Xb.                                      *)
let NS_P55L52_SS_PROPS = prove
 (`!Xs Xb (w:real^2).
     &0 < Xs /\ Xs < Xb /\ Xb <= Xs * exp(&1) /\ Xs < w$1 /\ w$1 < Xb
     ==> &0 < w$1 /\ &1 < Xb / w$1 /\ &0 < log(Xb / w$1) /\ log(Xb / w$1) < &1 /\
         &0 < ns_p55l52_lq Xb w /\ &1 <= ns_p55l52_lq Xb w /\
         &0 < ns_p55l52_lphi Xb w /\ ns_p55l52_lphi Xb w <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (w:real^2)$1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 < Xb / (w:real^2)$1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(Xb / (w:real^2)$1)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `log(Xb / (w:real^2)$1) < &1` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV) [GSYM LOG_EXP] THEN
    SUBGOAL_THEN `&0 < Xb / (w:real^2)$1 /\ &0 < exp(&1)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MONO_LT] THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    SUBGOAL_THEN `Xs * exp(&1) < (w:real^2)$1 * exp(&1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_p55l52_lq; ns_p55l52_lphi; REAL_EXP_POS_LT] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ];
    MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REAL_ARITH_TAC;
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE; real_div; REAL_MUL_LNEG; REAL_NEG_LE0] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_LE_POW_2]]);;

let NS_P55L52_OPEN_HALF1 = prove
 (`!c. open {w:real^2 | c < w$1}`,
  GEN_TAC THEN REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]);;

(* Smoothness of lifted log, exp, inv expressions.                              *)
let NS_P55L52_SMOOTH_LLOG = prove
 (`!s (f:real^2->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(log(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `\x:real^2. lift(f x)`] SMOOTH_MAP_ON_LIFT_LOG) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_P55L52_SMOOTH_LEXP = prove
 (`!s (f:real^2->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(exp(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `\x:real^2. lift(f x)`] SMOOTH_MAP_ON_LIFT_EXP) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_P55L52_SMOOTH_LINV = prove
 (`!s (f:real^2->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> ~(f x = &0))
     ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `\x:real^2. lift(f x)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_P55L52_LQ_LPHI_SMOOTH = prove
 (`!Xb s. open s /\ (!w:real^2. w IN s ==> &0 < w$1 /\ w$1 < Xb)
          ==> smooth_map_on s (\w. lift(ns_p55l52_lq Xb w)) /\
              smooth_map_on s (\w. lift(ns_p55l52_lphi Xb w)) /\
              smooth_map_on s (\w. lift(inv(w$1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w:real^2. w IN s ==> ~(w$1 = &0) /\ &0 < Xb / w$1 /\
                                    ~(log(Xb / w$1) = &0) /\ ~(log(Xb / w$1) pow 2 = &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (w:real^2)$1 /\ (w:real^2)$1 < Xb` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 < Xb / (w:real^2)$1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < log(Xb / (w:real^2)$1)` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_POW_NZ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (\w:real^2. lift(log(Xb / w$1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_SMOOTH_LLOG THEN ASM_SIMP_TAC[] THEN NS_P55L52_SMOOTH_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55l52_lq; ns_p55l52_lphi] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L52_SMOOTH_LINV THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_P55L52_SMOOTH_LEXP THEN ASM_REWRITE_TAC[] THEN
    NS_P55L52_SMOOTH_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_P55L52_SMOOTH_LINV THEN ASM_SIMP_TAC[] THEN NS_P55L52_SMOOTH_TAC]);;

(* The derivatives of q and phi in X.                                           *)
let NS_P55L52_LQ_DERIV = prove
 (`!Xb X. &0 < X /\ X < Xb
          ==> ((\x. inv(log(Xb / x))) has_real_derivative
               (inv X * inv(log(Xb / X))) * inv(log(Xb / X))) (atreal X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 < Xb / X` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(Xb / X)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Xb` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_DIFF_TAC THEN REPEAT CONJ_TAC THEN
  TRY(ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN NO_TAC) THEN
  TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
  ABBREV_TAC `L = log(Xb / X)` THEN
  MAP_EVERY UNDISCH_TAC [`&0 < L`; `&0 < X`; `&0 < Xb`] THEN
  CONV_TAC REAL_FIELD);;

let NS_P55L52_LPHI_DERIV = prove
 (`!Xb X. &0 < X /\ X < Xb
          ==> ((\x. exp(--(&4) / log(Xb / x) pow 2)) has_real_derivative
               (--(&8) * inv X * inv(log(Xb / X)) pow 3) *
               exp(--(&4) / log(Xb / X) pow 2)) (atreal X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 < Xb / X` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(Xb / X)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Xb` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_DIFF_TAC THEN REPEAT CONJ_TAC THEN
  TRY(ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_POW_NZ] THEN NO_TAC) THEN
  TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
  ABBREV_TAC `L = log(Xb / X)` THEN
  ABBREV_TAC `E = exp(--(&4) / L pow 2)` THEN
  MAP_EVERY UNDISCH_TAC [`&0 < L`; `&0 < X`; `&0 < Xb`] THEN
  CONV_TAC REAL_FIELD);;

(* Partials of q and phi on the strip.                                          *)
let NS_P55L52_LQ_LPHI_PD = prove
 (`!Xb s (w:real^2).
     open s /\ (!w:real^2. w IN s ==> &0 < w$1 /\ w$1 < Xb) /\ w IN s
     ==> partial_derivative 1 (\w. lift(ns_p55l52_lq Xb w)) w =
         (inv(w$1) * ns_p55l52_lq Xb w) % lift(ns_p55l52_lq Xb w) /\
         partial_derivative 2 (\w. lift(ns_p55l52_lq Xb w)) w = vec 0 /\
         partial_derivative 1 (\w. lift(ns_p55l52_lphi Xb w)) w =
         (--(&8) * inv(w$1) * ns_p55l52_lq Xb w pow 3) % lift(ns_p55l52_lphi Xb w) /\
         partial_derivative 2 (\w. lift(ns_p55l52_lphi Xb w)) w = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Xb:real`; `s:real^2->bool`] NS_P55L52_LQ_LPHI_SMOOTH) THEN
  ASM_REWRITE_TAC[ns_p55l52_lq; ns_p55l52_lphi] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (w:real^2)$1 /\ (w:real^2)$1 < Xb` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. inv(log(Xb / x))`;
                 `(inv((w:real^2)$1) * inv(log(Xb / w$1))) * inv(log(Xb / w$1))`;
                 `w:real^2`] NS_P55L52_PD_X1D) THEN
  MP_TAC(ISPECL [`\x. exp(--(&4) / log(Xb / x) pow 2)`;
                 `(--(&8) * inv((w:real^2)$1) * inv(log(Xb / w$1)) pow 3) *
                  exp(--(&4) / log(Xb / w$1) pow 2)`;
                 `w:real^2`] NS_P55L52_PD_X1D) THEN
  ASM_SIMP_TAC[NS_P55L52_LQ_DERIV; NS_P55L52_LPHI_DERIV] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN EXISTS_TAC `s:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN EXISTS_TAC `s:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[GSYM LIFT_CMUL]);;

(* ========================================================================= *)
(* Fragment t3: the strip S = {Xs < X < Xb, |eta| < 1} near Xb (with         *)
(* Xb <= e Xs), bounded-jet coefficients on S, and the classes of q and phi. *)
(* ========================================================================= *)

let NS_P55L52_SS_SUB = prove
 (`!Xs Xb. &0 < Xs
           ==> {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1} SUBSET
               {w:real^2 | &0 < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}`,
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_P55L52_SS_CLOSURE = prove
 (`!Xs Xb. closure {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1} SUBSET
           {w:real^2 | Xs <= w$1}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC CLOSURE_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE]]);;

let NS_P55L52_SS_BJ_INVX = prove
 (`!Xs Xb. &0 < Xs
           ==> ns_p55l52_bj {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}
                            (\w. lift(inv(w$1)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_COMPACT THEN
  EXISTS_TAC `{w:real^2 | Xs / &2 < w$1}` THEN
  REWRITE_TAC[NS_P55L52_OPEN_SB; NS_P55L52_OPEN_HALF1; NS_P55L52_BOUNDED_STRIP] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `{w:real^2 | Xs <= w$1}` THEN
    REWRITE_TAC[NS_P55L52_SS_CLOSURE] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P55L52_SMOOTH_LINV THEN
    REWRITE_TAC[NS_P55L52_OPEN_HALF1; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN REWRITE_TAC[NS_P55L52_OPEN_HALF1];
      REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC]]);;

(* The standing facts on S.                                                    *)
let NS_P55L52_SS_FACTS = prove
 (`!h Xs Xb.
     &0 < h /\ h < &1 / &2 /\ &0 < Xs /\ Xs < Xb /\ Xb <= Xs * exp(&1)
     ==> let S = {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1} in
         open S /\ (!w. w IN S ==> &0 < w$1 /\ w$1 < Xb) /\
         ns_p55l52_wok S (\w. &1) (ns_p55l52_lq Xb) /\
         ns_p55l52_wok S (ns_p55l52_lphi Xb) (ns_p55l52_lq Xb) /\
         ns_p55l52_bj S (\w. lift(w$1)) /\ ns_p55l52_bj S (\w. lift(w$2)) /\
         ns_p55l52_bj S (\w. lift(inv(&1 - &2 * h * w$2 pow 2))) /\
         ns_p55l52_bj S (\w. lift(inv(w$1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[NS_P55L52_OPEN_SB] THEN
  SUBGOAL_THEN `!w:real^2. w IN {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}
                           ==> &0 < w$1 /\ w$1 < Xb` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`h:real`; `Xb:real`] NS_P55L52_BJ_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_P55L52_SS_BJ_INVX] THEN
  REWRITE_TAC[ns_p55l52_wok; NS_P55L52_OPEN_SB; IN_ELIM_THM; REAL_POS] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(SPECL [`Xs:real`; `Xb:real`; `w:real^2`]
      NS_P55L52_SS_PROPS) THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MP_TAC(SPECL [`Xs:real`; `Xb:real`; `w:real^2`]
      NS_P55L52_SS_PROPS) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC NS_P55L52_BJ_SUBSET THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}` THEN
    ASM_SIMP_TAC[NS_P55L52_SS_SUB];
    MATCH_MP_TAC NS_P55L52_BJ_SUBSET THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}` THEN
    ASM_SIMP_TAC[NS_P55L52_SS_SUB];
    MATCH_MP_TAC NS_P55L52_BJ_SUBSET THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}` THEN
    ASM_SIMP_TAC[NS_P55L52_SS_SUB]]);;

(* Products with a bounded-jet factor at a fixed order.                         *)
let NS_P55L52_WJB_BJ_MUL = prove
 (`!m S (c:real^2->real^1) (f:real^2->real^1) B.
     open S /\ ns_p55l52_bj S c /\ smooth_map_on S f /\ ns_p55l52_wjb m S f B
     ==> ?A. &0 <= A /\
             ns_p55l52_wjb m S (\w. lift(drop(c w) * drop(f w))) (\w. &2 pow m * A * B w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55l52_bj] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `A:real` o SPEC `m:num`) THEN
  EXISTS_TAC `max A (&0)` THEN REWRITE_TAC[REAL_ARITH `&0 <= max A (&0)`] THEN
  REWRITE_TAC[NS_P55L52_PROD_LIFT] THEN
  MP_TAC(ISPECL [`m:num`; `S:real^2->bool`; `c:real^2->real^1`; `f:real^2->real^1`;
                 `\w:real^2. max A (&0)`; `B:real^2->real`] NS_P55L52_WJB_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC NS_P55L52_WJB_LE THEN EXISTS_TAC `\w:real^2. (A:real)` THEN
  ASM_SIMP_TAC[NS_P55L52_WJB_OF_JET] THEN REAL_ARITH_TAC);;

(* Powers in the weight-one class, and products with a real-valued factor.     *)
let NS_P55L52_WCLS_LPOW1 = prove
 (`!S q (f:real^2->real) n.
     ns_p55l52_wok S (\w. &1) q /\ ns_p55l52_wcls S (\w. &1) q (\w. lift(f w))
     ==> ns_p55l52_wcls S (\w. &1) q (\w. lift(f w pow n))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [STRIP_TAC THEN REWRITE_TAC[real_pow] THEN MATCH_MP_TAC NS_P55L52_WCLS_BJ THEN
    REWRITE_TAC[NS_P55L52_BJ_LCONST];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ns_p55l52_wcls S (\w. &1) q (\w:real^2. lift(f w pow n))` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[real_pow] THEN
  MP_TAC(ISPECL [`S:real^2->bool`; `\w:real^2. &1`; `\w:real^2. &1`; `q:real^2->real`;
                 `\w:real^2. lift(f w)`; `\w:real^2. lift(f w pow n)`] NS_P55L52_WCLS_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; REAL_MUL_LID]);;

let NS_P55L52_WCLS_LMULR = prove
 (`!S W q (a:real^2->real) (g:real^2->real).
     ns_p55l52_wok S W q /\ ns_p55l52_bj S (\w. lift(a w)) /\
     ns_p55l52_wcls S W q (\w. lift(g w))
     ==> ns_p55l52_wcls S W q (\w. lift(a w * g w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^2->bool`; `W:real^2->real`; `q:real^2->real`;
                 `a:real^2->real`; `\w:real^2. lift(g w)`] NS_P55L52_WCLS_LMUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

(* The classes of q (weight 1) and phi (weight phi).                            *)
let NS_P55L52_LQ_CLS = prove
 (`!h Xs Xb.
     &0 < h /\ h < &1 / &2 /\ &0 < Xs /\ Xs < Xb /\ Xb <= Xs * exp(&1)
     ==> ns_p55l52_wcls {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}
                        (\w. &1) (ns_p55l52_lq Xb) (\w. lift(ns_p55l52_lq Xb w))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_SS_FACTS) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `S = {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`Xb:real`; `S:real^2->bool`] NS_P55L52_LQ_LPHI_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_P55L52_WCLS_BOOT THEN
  EXISTS_TAC `\w:real^2. inv(w$1) * ns_p55l52_lq Xb w` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [NS_P55L52_SMOOTH_TAC;
    MAP_EVERY EXISTS_TAC [`&1`; `1`] THEN REWRITE_TAC[REAL_POS; REAL_POW_1; REAL_MUL_LID] THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> abs x <= x`) THEN
    UNDISCH_TAC `(w:real^2) IN S` THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN MP_TAC(SPECL [`Xs:real`; `Xb:real`; `w:real^2`] NS_P55L52_SS_PROPS) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Xb:real`; `S:real^2->bool`; `w:real^2`] NS_P55L52_LQ_LPHI_PD) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Xb:real`; `S:real^2->bool`; `w:real^2`] NS_P55L52_LQ_LPHI_PD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `S:real^2->bool`; `\w:real^2. lift(inv(w$1))`;
                 `\w:real^2. lift(ns_p55l52_lq Xb w)`;
                 `\w:real^2. C * (\w:real^2. &1) w * ns_p55l52_lq Xb w pow N`]
                NS_P55L52_WJB_BJ_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`&2 pow m * A * C`; `N:num`] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_POS] THEN
  MATCH_MP_TAC NS_P55L52_WJB_LE THEN
  EXISTS_TAC `\w:real^2. &2 pow m * A * C * &1 * ns_p55l52_lq Xb w pow N` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

let NS_P55L52_LPHI_CLS = prove
 (`!h Xs Xb.
     &0 < h /\ h < &1 / &2 /\ &0 < Xs /\ Xs < Xb /\ Xb <= Xs * exp(&1)
     ==> ns_p55l52_wcls {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}
                        (ns_p55l52_lphi Xb) (ns_p55l52_lq Xb)
                        (\w. lift(ns_p55l52_lphi Xb w))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L52_LQ_CLS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L52_SS_FACTS) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `S = {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`Xb:real`; `S:real^2->bool`] NS_P55L52_LQ_LPHI_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_p55l52_wcls S (\w. &1) (ns_p55l52_lq Xb)
      (\w:real^2. lift(--(&8) * inv(w$1) * ns_p55l52_lq Xb w pow 3))`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC NS_P55L52_WCLS_LMULR THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [NS_P55L52_BJ_TAC;
      MATCH_MP_TAC NS_P55L52_WCLS_LPOW1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_WCLS_BOOT THEN
  EXISTS_TAC `\w:real^2. --(&8) * inv(w$1) * ns_p55l52_lq Xb w pow 3` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [NS_P55L52_SMOOTH_TAC;
    MAP_EVERY EXISTS_TAC [`&1`; `0`] THEN
    REWRITE_TAC[REAL_POS; real_pow; REAL_MUL_LID; REAL_MUL_RID] THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> abs x <= x`) THEN
    UNDISCH_TAC `(w:real^2) IN S` THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN MP_TAC(SPECL [`Xs:real`; `Xb:real`; `w:real^2`] NS_P55L52_SS_PROPS) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Xb:real`; `S:real^2->bool`; `w:real^2`] NS_P55L52_LQ_LPHI_PD) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Xb:real`; `S:real^2->bool`; `w:real^2`] NS_P55L52_LQ_LPHI_PD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `ns_p55l52_wcls S (\w. &1) (ns_p55l52_lq Xb)
                 (\w:real^2. lift(--(&8) * inv(w$1) * ns_p55l52_lq Xb w pow 3))` THEN
  REWRITE_TAC[ns_p55l52_wcls; REAL_MUL_LID] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num` o CONJUNCT2) THEN REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment t4: the heat profile P = (cinf / sqrt 2) X^-(1+h) H(2 dd / X):   *)
(* smooth for X > 0 with Z_(-(1+h)) P = 0, bounded jets on S; on the         *)
(* terminal collar Fp = P - P g phi, so Z^[2] Fp = -Z^[2](P g phi) and       *)
(* X Z^[2] Fp lies in the flat class (weight phi) on S.                      *)
(* ========================================================================= *)

let ns_p55l52_heatP = new_definition
 `ns_p55l52_heatP h cinf (w:real^2) =
    lift((cinf / sqrt(&2)) * w$1 rpow (--(&1 + h)) * ns_heat_H h (&2 * ns_dd (w$2) / w$1))`;;

let NS_P55L52_SUM_TERM_LE = prove
 (`!(f:num->real) m k. (!j. &0 <= f j) /\ k <= m ==> f k <= sum(0..m) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:num->real`; `0..m`; `k:num`] SUM_DELETE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= s ==> s = t - a ==> a <= t`) THEN
  MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG]);;

let NS_P55L52_OPEN_V0 = prove
 (`open {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`,
  MP_TAC(SPECL [`&0`; `&0`] NS_P55L52_STRIP_OPEN) THEN REWRITE_TAC[REAL_NEG_0] THEN
  SIMP_TAC[]);;

let NS_P55L52_REAL_OPEN_POS = prove
 (`real_open {x:real | &0 < x}`,
  REWRITE_TAC[GSYM real_gt; REAL_OPEN_HALFSPACE_GT]);;

(* The derivative sequence of H on (0, oo), with bounds uniform in x.        *)
let NS_P55L52_HEAT_SEQ = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> ?Hd. Hd 0 = ns_heat_H h /\
                (!k x. &0 < x ==> (Hd k has_real_derivative Hd (SUC k) x) (atreal x)) /\
                (!m. ?B. &0 <= B /\ !k x. k <= m /\ &0 < x ==> abs(Hd k x) <= B)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_HEAT_H_DERIVATIVES) THEN
  DISCH_THEN(X_CHOOSE_THEN `Hd:num->real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `Hd:num->real->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`k:num`; `x:real`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `x:real`] o check (fun th ->
      ns_p55l52_has_const "has_real_derivative" (concl th))) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(Hd:num->real->real) k`; `(Hd:num->real->real) (SUC k) x`; `x:real`;
                   `{x:real | x > &0}`] HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
    REWRITE_TAC[IN_ELIM_THM; REAL_OPEN_HALFSPACE_GT; real_gt] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
    EXISTS_TAC `{s:real | &0 <= s}` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN
  SUBGOAL_THEN `!j. &0 <= product {i | i < j} (\i. h + &i) *
                       product {i | i < j} (\i. &1 + h + &i)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC PRODUCT_POS_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN MP_TAC(SPEC `i:num` REAL_POS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `sum(0..m) (\j. product {i | i < j} (\i. h + &i) *
                             product {i | i < j} (\i. &1 + h + &i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `x:real`] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `product {i | i < k} (\i. h + &i) * product {i | i < k} (\i. &1 + h + &i)` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `x:real`] o check (fun th ->
      ns_p55l52_has_const "product" (concl th) && is_forall (concl th) &&
      not (ns_p55l52_has_const "has_real_derivative" (concl th)))) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MP_TAC(ISPECL [`\j. product {i | i < j} (\i. h + &i) *
                        product {i | i < j} (\i. &1 + h + &i)`; `m:num`; `k:num`]
           NS_P55L52_SUM_TERM_LE) THEN
    ASM_REWRITE_TAC[]]);;

(* Smoothness of the heat profile for X > 0.                                  *)
let NS_P55L52_SMOOTH_LRPOW = prove
 (`!s (f:real^2->real) a.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(f x rpow a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `\x:real^2. lift(f x)`; `a:real`]
         SMOOTH_MAP_ON_LIFT_RPOW) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_P55L52_ZARG_POS = prove
 (`!X eta. &0 < X /\ abs eta < &1 ==> &0 < &2 * ns_dd eta / X`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[ns_dd] THEN
  REWRITE_TAC[REAL_SUB_LT] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
  MATCH_MP_TAC REAL_POW_1_LT THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ARITH_TAC);;

let NS_P55L52_HEATP_SMOOTH = prove
 (`!h cinf V.
     &0 < h /\ h < &1 / &2 /\ open V /\ (!w:real^2. w IN V ==> &0 < w$1 /\ abs(w$2) < &1)
     ==> smooth_map_on V (ns_p55l52_heatP h cinf) /\
         smooth_map_on V (\w:real^2. lift(ns_heat_H h (&2 * ns_dd(w$2) / w$1))) /\
         smooth_map_on V (\w:real^2. lift(w$1 rpow (--(&1 + h))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_P55L52_HEAT_SEQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Hd:num->real->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> &0 < &2 * ns_dd(w$2) / w$1 /\ ~(w$1 = &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (w:real^2)$1 /\ abs((w:real^2)$2) < &1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L52_ZARG_POS THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\w:real^2. lift(&2 * ns_dd(w$2) / w$1))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_dd] THEN NS_P55L52_SMOOTH_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\w:real^2. lift(ns_heat_H h (&2 * ns_dd(w$2) / w$1)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `{x:real | &0 < x}`;
                   `\w:real^2. lift(&2 * ns_dd(w$2) / w$1)`; `Hd:num->real->real`; `0`]
           NS_JET_SMOOTH_COMPOSE_SEQ) THEN
    ASM_SIMP_TAC[LIFT_DROP; NS_P55L52_REAL_OPEN_POS; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\w:real^2. lift(w$1 rpow (--(&1 + h))))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_SMOOTH_LRPOW THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_p55l52_heatP h cinf =
    (\w:real^2. lift((cinf / sqrt(&2)) * w$1 rpow (--(&1 + h)) *
                     ns_heat_H h (&2 * ns_dd (w$2) / w$1)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55l52_heatP]; NS_P55L52_SMOOTH_TAC]);;

(* Z_(-(1+h)) of the heat profile vanishes for X > 0 (as in ZA_OPEN).          *)
let NS_P55L52_HEATP_ZA = prove
 (`!h cinf X eta.
     &0 < h /\ h < &1 / &2 /\ &0 < X /\ abs eta < &1
     ==> ns_Zb h (--(&1 + h)) (ns_p55l52_heatP h cinf) (vector[X;eta]) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_P55L52_HEAT_DERIV1) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `H1:real->real`) THEN
  SUBGOAL_THEN `&0 < &2 * ns_dd eta` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &2`; ns_dd] THEN
    REWRITE_TAC[REAL_SUB_LT] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC REAL_POW_1_LT THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(ns_p55l52_heatP h cinf) differentiable (at (vector[X;eta]))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}` THEN
    REWRITE_TAC[NS_P55L52_OPEN_V0; IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real`; `cinf:real`; `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`]
      NS_P55L52_HEATP_SMOOTH) THEN
    ASM_SIMP_TAC[NS_P55L52_OPEN_V0; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative 1 (ns_p55l52_heatP h cinf) (vector[X;eta]) =
    lift((cinf / sqrt(&2)) *
         (--(&1 + h) * X rpow (--(&1 + h) - &1) * ns_heat_H h ((&2 * ns_dd eta) / X) -
          X rpow (--(&1 + h)) * H1((&2 * ns_dd eta) / X) * (&2 * ns_dd eta) / X pow 2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_PD_LINE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\t. (cinf / sqrt(&2)) * ((X + t) rpow (--(&1 + h)) *
                      ns_heat_H h ((&2 * ns_dd eta) / (X + t)))` THEN
    EXISTS_TAC `X:real` THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      REWRITE_TAC[NS_P55L52_LINE_X_ID; ns_p55l52_heatP; VECTOR_2; LIFT_DROP] THEN
      REWRITE_TAC[real_div; REAL_MUL_ASSOC];
      MATCH_MP_TAC NS_P55L52_LINE_DERIV_X THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative 2 (ns_p55l52_heatP h cinf) (vector[X;eta]) =
    lift((cinf / sqrt(&2)) * (X rpow (--(&1 + h)) *
         (--(&4) * eta / X * H1(&2 * ns_dd eta / X))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_PD_LINE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\t. (cinf / sqrt(&2)) * (X rpow (--(&1 + h)) *
                      ns_heat_H h (&2 * ns_dd (eta + t) / X))` THEN
    EXISTS_TAC `&1 - abs eta` THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      REWRITE_TAC[NS_P55L52_LINE_X_ID; ns_p55l52_heatP; VECTOR_2; LIFT_DROP] THEN
      REWRITE_TAC[REAL_MUL_ASSOC];
      MATCH_MP_TAC NS_P55L52_LINE_DERIV_ETA THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_Zb; VECTOR_2; LIFT_DROP; ns_p55l52_heatP] THEN
  SUBGOAL_THEN `X rpow (--(&1 + h) - &1) = X rpow (--(&1 + h)) / X` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_SUB] THEN REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * ns_dd eta) / X = &2 * ns_dd eta / X` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[real_div; REAL_MUL_LZERO] `!x y. x = &0 ==> x / y = &0`) THEN
  SUBGOAL_THEN `&0 < sqrt(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `A0 = ns_heat_H h (&2 * ns_dd eta / X)` THEN
  ABBREV_TAC `A1 = (H1:real->real) (&2 * ns_dd eta / X)` THEN
  ABBREV_TAC `XA = X rpow (--(&1 + h))` THEN
  REWRITE_TAC[ns_dd] THEN
  UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < sqrt(&2)` THEN CONV_TAC REAL_FIELD);;

(* Bounded jets of the heat profile on S.                                      *)
let NS_P55L52_HEATP_BJ = prove
 (`!h cinf Xs Xb.
     &0 < h /\ h < &1 / &2 /\ &0 < Xs
     ==> ns_p55l52_bj {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}
                      (ns_p55l52_heatP h cinf)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S = {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (S:real^2->bool) /\ bounded S` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[NS_P55L52_OPEN_SB; NS_P55L52_BOUNDED_STRIP]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN S ==> &0 < w$1 /\ abs(w$2) < &1` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `closure (S:real^2->bool) SUBSET {w:real^2 | Xs / &2 < w$1}` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `{w:real^2 | Xs <= w$1}` THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[NS_P55L52_SS_CLOSURE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN {w:real^2 | Xs / &2 < w$1} ==> ~(w$1 = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `Xs / &2` NS_P55L52_OPEN_HALF1) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `cinf:real`; `S:real^2->bool`] NS_P55L52_HEATP_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_p55l52_bj S (\w:real^2. lift(&2 * ns_dd(w$2) / w$1)) /\
                ns_p55l52_bj S (\w:real^2. lift(w$1 rpow (--(&1 + h))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_BJ_COMPACT THEN
    EXISTS_TAC `{w:real^2 | Xs / &2 < w$1}` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[ns_dd] THEN NS_P55L52_SMOOTH_TAC;
      MATCH_MP_TAC NS_P55L52_SMOOTH_LRPOW THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55l52_bj S (\w:real^2. lift(ns_heat_H h (&2 * ns_dd(w$2) / w$1)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_p55l52_bj] THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN
    MP_TAC(SPEC `h:real` NS_P55L52_HEAT_SEQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Hd:num->real->real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC o SPEC `m:num`) THEN
    UNDISCH_TAC `ns_p55l52_bj S (\w:real^2. lift(&2 * ns_dd(w$2) / w$1))` THEN
    REWRITE_TAC[ns_p55l52_bj] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `A0:real` o SPEC `m:num`)) THEN
    MP_TAC(INST_TYPE [`:2`,`:M`] (SPEC `m:num` NS_JET_BOUND_COMPOSE_REAL)) THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (MP_TAC o CONJUNCT2)) THEN
    DISCH_THEN(MP_TAC o ISPECL
      [`S:real^2->bool`; `{x:real | &0 < x}`; `\w:real^2. lift(&2 * ns_dd(w$2) / w$1)`;
       `Hd:num->real->real`; `max A0 (&0)`; `B:real`]) THEN
    ASM_REWRITE_TAC[LIFT_DROP; NS_P55L52_REAL_OPEN_POS; IN_ELIM_THM;
                    REAL_ARITH `&0 <= max A0 (&0)`] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L52_ZARG_POS THEN ASM_SIMP_TAC[] THEN
          NO_TAC) THEN
      TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
      REPEAT STRIP_TAC THEN
      UNDISCH_TAC `ns_jet_bound m S (\w:real^2. lift(&2 * ns_dd(w$2) / w$1)) A0` THEN
      REWRITE_TAC[ns_jet_bound] THEN DISCH_THEN(MP_TAC o SPECL [`l:num list`; `x:real^2`]) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      DISCH_TAC THEN EXISTS_TAC `C * B * (&1 + max A0 (&0)) pow m` THEN
      ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55l52_heatP h cinf =
    (\w:real^2. lift((cinf / sqrt(&2)) * w$1 rpow (--(&1 + h)) *
                     ns_heat_H h (&2 * ns_dd (w$2) / w$1)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55l52_heatP]; NS_P55L52_BJ_TAC]);;

let NS_P55L52_TERM_ALG = prove
 (`!S2 R FF cinf XA HH EE GG.
     &0 < S2 /\ &0 < R /\ (S2 * R) * FF = cinf * XA * HH * (&1 - EE * GG)
     ==> FF = (cinf / S2) * (XA / R) * HH - ((cinf / S2) * (XA / R) * HH) * (GG * EE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(S2 * R) * FF = cinf * XA * HH * (&1 - EE * GG)`; `&0 < S2`; `&0 < R`] THEN
  CONV_TAC REAL_FIELD);;

(* The terminal collar, in function form.                                       *)
let NS_P55L52_TERM_FORM = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     ns_p55_terminal h Xa Xb cinf Fp U Pi
     ==> ?Xt (g:real->real) c.
           Xa < Xt /\ Xt < Xb /\ &0 < c /\ smooth_map_on (:real^1) (lift o g o drop) /\
           (!w:real^2. Xt < w$1 /\ w$1 < Xb /\ abs(w$2) < &1
                ==> Fp w = ns_p55l52_heatP h cinf w -
                           lift(drop(ns_p55l52_heatP h cinf w) *
                                (g(w$1) * ns_p55l52_lphi Xb w))) /\
           (!X eta. Xt <= X /\ X < Xb /\ abs eta < &1
                ==> c * ns_p55l52_lphi Xb (vector[X;eta]) <=
                    sqrt(ns_profT0th h Fp U X eta pow 2 + ns_profT0z h Fp U Pi X eta pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  UNDISCH_TAC `ns_p55_terminal h Xa Xb cinf (Fp:real^2->real^1) U Pi` THEN
  REWRITE_TAC[ns_p55_terminal] THEN
  DISCH_THEN(X_CHOOSE_THEN `Xt:real` (X_CHOOSE_THEN `g:real->real`
    (X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`Xt:real`; `g:real->real`; `c:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[ns_profE; NS_P55L52_PV_W] THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[GSYM DROP_EQ] THEN
    REWRITE_TAC[DROP_SUB; LIFT_DROP; ns_p55l52_heatP; ns_p55l52_lphi] THEN
    SUBGOAL_THEN `&0 < (w:real^2)$1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `sqrt(&2 * (w:real^2)$1) = sqrt(&2) * w$1 rpow (&1 / &2) /\
                  &0 < sqrt(&2) /\ &0 < (w:real^2)$1 rpow (&1 / &2) /\
                  (w:real^2)$1 rpow (--(&1 + h)) =
                  w$1 rpow (--(&1 / &2 + h)) / w$1 rpow (&1 / &2)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_MUL; RPOW_SQRT; REAL_LT_IMP_LE; SQRT_POS_LT; RPOW_POS_LT;
                   REAL_ARITH `&0 < &2`; GSYM RPOW_SUB] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `drop((Fp:real^2->real^1) w)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_P55L52_TERM_ALG THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l52_lphi; VECTOR_2] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN ASM_SIMP_TAC[]]);;

(* Linearity of Z_b at a point, and the collar identity for Z^[2].              *)
let NS_P55L52_ZB_SUB_NEG = prove
 (`!h b (f:real^2->real^1) (g:real^2->real^1) w.
     f differentiable (at w) /\ g differentiable (at w)
     ==> ns_Zb h b (\w. f w - g w) w = ns_Zb h b f w - ns_Zb h b g w /\
         ns_Zb h b (\w. --(f w)) w = --(ns_Zb h b f w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Zb] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_SUB; PARTIAL_DERIVATIVE_NEG; DROP_SUB; DROP_NEG] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_P55L52_Z2_COLLAR = prove
 (`!h a O (Ff:real^2->real^1) (P:real^2->real^1) (Q:real^2->real^1) (w:real^2).
     &0 < h /\ h < &1 / &2 /\ open O /\ (!y:real^2. y IN O ==> abs(y$2) < &1) /\
     smooth_map_on O P /\ smooth_map_on O Q /\
     (!y. y IN O ==> Ff y = P y - Q y) /\ (!y. y IN O ==> ns_Zb h a P y = &0) /\ w IN O
     ==> ns_p55_Z2 h a Ff w = --(ns_p55_Z2 h a Q w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `O:real^2->bool`] NS_P55L52_L_NZ_ON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_p55_Z2 h a (Ff:real^2->real^1) w =
                ns_p55_Z2 h a (\y. (P:real^2->real^1) y - Q y) w` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`O:real^2->bool`; `Ff:real^2->real^1`;
                   `\y:real^2. (P:real^2->real^1) y - Q y`;
                   `w:real^2`; `h:real`; `a:real`; `1`] NS_P55L52_LOCAL_OPS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55_Z2] THEN
  SUBGOAL_THEN
   `!y. y IN O ==> lift(ns_Zb h a (\y. (P:real^2->real^1) y - Q y) y) =
                   --(lift(ns_Zb h a (Q:real^2->real^1) y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(P:real^2->real^1) differentiable (at y) /\
                  (Q:real^2->real^1) differentiable (at y)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN
      EXISTS_TAC `O:real^2->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NS_P55L52_ZB_SUB_NEG] THEN REWRITE_TAC[LIFT_NEG; REAL_SUB_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:real^2->bool`;
                 `\w:real^2. lift(ns_Zb h a (\y. (P:real^2->real^1) y - Q y) w)`;
                 `\w:real^2. --(lift(ns_Zb h a (Q:real^2->real^1) w))`; `w:real^2`;
                 `h:real`; `a - (&1 / &2 - h)`] NS_P55L52_LOCAL_ZB) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`h:real`; `a - (&1 / &2 - h)`;
                 `\w:real^2. lift(ns_Zb h a (Q:real^2->real^1) w)`;
                 `\w:real^2. lift(ns_Zb h a (Q:real^2->real^1) w)`; `w:real^2`]
         NS_P55L52_ZB_SUB_NEG) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(TAUT `p ==> p /\ p`) THEN
    MATCH_MP_TAC NS_P55L52_SMOOTH_DIFF THEN EXISTS_TAC `O:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_SIM_ZB_SMOOTH THEN ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* X Z^[2] Fp is flat at Xb on S.                                               *)
let NS_P55L52_G_FLAT = prove
 (`!h cinf Xt Xs Xb (g:real->real) (Fp:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < Xt /\ Xt <= Xs /\ Xs < Xb /\ Xb <= Xs * exp(&1) /\
     smooth_map_on (:real^1) (lift o g o drop) /\
     (!w:real^2. Xt < w$1 /\ w$1 < Xb /\ abs(w$2) < &1
                 ==> Fp w = ns_p55l52_heatP h cinf w -
                            lift(drop(ns_p55l52_heatP h cinf w) *
                                 (g(w$1) * ns_p55l52_lphi Xb w)))
     ==> ns_p55l52_wcls {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}
           (ns_p55l52_lphi Xb) (ns_p55l52_lq Xb)
           (\w. lift(w$1 * ns_p55_Z2 h (--(&1 + h)) Fp w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Xs` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `S = {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}` THEN
  MP_TAC(SPECL [`h:real`; `Xs:real`; `Xb:real`] NS_P55L52_LPHI_CLS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `cinf:real`; `Xs:real`; `Xb:real`] NS_P55L52_HEATP_BJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Xs:real`; `Xb:real`] NS_P55L52_SS_FACTS) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `O = {w:real^2 | Xt < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (O:real^2->bool) /\
                (!y:real^2. y IN O ==> &0 < y$1 /\ y$1 < Xb /\ abs(y$2) < &1) /\
                (S:real^2->bool) SUBSET O` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["O"; "S"] THEN
    REWRITE_TAC[NS_P55L52_OPEN_SB; SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* smoothness on O *)
  MP_TAC(ISPECL [`h:real`; `cinf:real`; `O:real^2->bool`] NS_P55L52_HEATP_SMOOTH) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Xb:real`; `O:real^2->bool`] NS_P55L52_LQ_LPHI_SMOOTH) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^2) (\w:real^2. lift(g(w$1)))` ASSUME_TAC THENL
   [SUBGOAL_THEN `(\w:real^2. lift(g(w$1))) = (lift o g o drop) o (\w:real^2. lift(w$1))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55l52_bj S (\w:real^2. lift(g(w$1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_BJ_COMPACT THEN EXISTS_TAC `(:real^2)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[NS_P55L52_BOUNDED_STRIP];
    ALL_TAC] THEN
  ABBREV_TAC `Q = \w:real^2. lift(drop(ns_p55l52_heatP h cinf w) *
                                 (g(w$1) * ns_p55l52_lphi Xb w))` THEN
  SUBGOAL_THEN `smooth_map_on O (Q:real^2->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    SUBGOAL_THEN `smooth_map_on O (\w:real^2. lift(g(w$1)))` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ALL_TAC] THEN
    NS_P55L52_SMOOTH_TAC THEN
    REWRITE_TAC[LIFT_DROP; ETA_AX] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55l52_wcls S (ns_p55l52_lphi Xb) (ns_p55l52_lq Xb) (Q:real^2->real^1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC NS_P55L52_WCLS_LMULR THEN
    ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
    MATCH_MP_TAC NS_P55L52_WCLS_LMULR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. w IN S
       ==> ns_p55_Z2 h (--(&1 + h)) (Fp:real^2->real^1) w =
           --(ns_p55_Z2 h (--(&1 + h)) (Q:real^2->real^1) w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_P55L52_Z2_COLLAR THEN
    MAP_EVERY EXISTS_TAC [`O:real^2->bool`; `ns_p55l52_heatP h cinf`] THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN EXPAND_TAC "Q" THEN BETA_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(y:real^2) IN O` THEN EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM];
      X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC[GSYM NS_P55L52_VEC2_ETA] THEN
      MATCH_MP_TAC NS_P55L52_HEATP_ZA THEN ASM_SIMP_TAC[];
      ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_WCLS_EQ THEN
  EXISTS_TAC `\w:real^2. lift(--(w$1) *
                ns_Zb h (--(&1 + h) - (&1 / &2 - h))
                  (\w. lift(ns_Zb h (--(&1 + h)) (Q:real^2->real^1) w)) w)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L52_WCLS_LMULR THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [NS_P55L52_BJ_TAC;
      MATCH_MP_TAC NS_P55L52_WCLS_ZB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_P55L52_WCLS_ZB THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[ns_p55_Z2] THEN AP_TERM_TAC THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment t5: the tail average.  For x in [X, Xb), phi(x) q(x)^N is at     *)
(* most (N+1)^N phi(X) q(X)^N (FLAT_SUP); the tail integral over [X, Xb] is  *)
(* (Xb - X) times an average over [0,1], a translated radial average whose   *)
(* partials are averages of partials; hence it inherits the flat class.      *)
(* ========================================================================= *)

let NS_P55L52_FLAT_SUP0 = prove
 (`!N A B. &1 <= B /\ B <= A
           ==> exp(--(&4) * A pow 2) * A pow N <=
               &(N + 1) pow N * (exp(--(&4) * B pow 2) * B pow N)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `y = A - B` THEN
  SUBGOAL_THEN `&0 <= y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `K = &(N + 1)` THEN
  SUBGOAL_THEN `&1 <= K /\ &N <= K` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `A pow N <= B pow N * (&1 + y) pow N` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (B - &1) * y` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 + y <= K * exp(y / K)` ASSUME_TAC THENL
   [MP_TAC(SPEC `y / K` REAL_EXP_LE_X) THEN DISCH_TAC THEN
    SUBGOAL_THEN `K * (&1 + y / K) <= K * exp(y / K)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `K * (&1 + y / K) = K + y` SUBST1_TAC THENL
     [UNDISCH_TAC `&1 <= K` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + y) pow N <= K pow N * exp(&N * y / K)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_N; GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(&4) * A pow 2) <= exp(--(&4) * B pow 2) * exp(--(&4) * y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `A = B + y` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (B - &1) * y /\ &0 <= y pow 2` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_LE_POW_2]];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(&4) * y) * exp(&N * y / K) <= &1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `&N * y / K <= y` MP_TAC THENL
     [SUBGOAL_THEN `&N * y / K = (&N / K) * y` SUBST1_TAC THENL
       [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < K` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(exp(--(&4) * B pow 2) * exp(--(&4) * y)) *
              (B pow N * (K pow N * exp(&N * y / K)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B pow N * (&1 + y) pow N` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K pow N * exp(--(&4) * B pow 2) * B pow N` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(exp(--(&4) * B pow 2) * exp(--(&4) * y)) * (B pow N * (K pow N * exp(&N * y / K))) =
    (K pow N * exp(--(&4) * B pow 2) * B pow N) * (exp(--(&4) * y) * exp(&N * y / K))`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 <= K pow N * exp(--(&4) * B pow 2) * B pow N` THEN REAL_ARITH_TAC);;

let NS_P55L52_FLAT_SUP = prove
 (`!N Xb X x eta e.
     &0 < X /\ X <= x /\ x < Xb /\ log(Xb / X) <= &1
     ==> ns_p55l52_lphi Xb (vector[x;eta]) * ns_p55l52_lq Xb (vector[x;eta]) pow N <=
         &(N + 1) pow N *
         (ns_p55l52_lphi Xb (vector[X;e]) * ns_p55l52_lq Xb (vector[X;e]) pow N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55l52_lphi; ns_p55l52_lq; VECTOR_2] THEN
  SUBGOAL_THEN `&0 < x /\ &0 < Xb` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(Xb / x) /\ log(Xb / x) <= log(Xb / X)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `t = log(Xb / x)` THEN ABBREV_TAC `s = log(Xb / X)` THEN
  SUBGOAL_THEN `--(&4) / t pow 2 = --(&4) * inv t pow 2 /\
                --(&4) / s pow 2 = --(&4) * inv s pow 2` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[real_div; REAL_POW_INV]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L52_FLAT_SUP0 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]]);;

(* Translations commute with iterated partials.                                 *)
let NS_P55L52_IP_TRANSLATE = prove
 (`!l (u:real^M->real^N) c.
     iterated_partial l (\z. u(z + c)) = (\x. iterated_partial l u (x + c))`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[iterated_partial; ETA_AX] THEN
  REWRITE_TAC[PARTIAL_DERIVATIVE_TRANSLATE]);;

(* A bound on the open segment (a, b) x {eta} extends to the end b.             *)
let NS_P55L52_BOUND_ENDPOINT = prove
 (`!V (f:real^2->real^N) M a b eta.
     open V /\ f continuous_on V /\ vector[b;eta] IN V /\ a < b /\
     (!x. a < x /\ x < b ==> norm(f(vector[x;eta])) <= M)
     ==> norm(f(vector[b;eta])) <= M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_CBALL]) THEN
  DISCH_THEN(MP_TAC o SPEC `vector[b;eta]:real^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_ON_CLOSURE_NORM_LE THEN
  EXISTS_TAC `{w:real^2 | a < w$1 /\ w$1 < b /\ w$2 = eta} INTER ball(vector[b;eta],r)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `cball(vector[b;eta]:real^2,r)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CLOSURE_MINIMAL THEN REWRITE_TAC[CLOSED_CBALL] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_BALL; IN_CBALL] THEN MESON_TAC[REAL_LT_IMP_LE];
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[GSYM NS_P55L52_VEC2_ETA] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[CLOSURE_APPROACHABLE] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    EXISTS_TAC `vector[b - min (e / &2) (min (r / &2) ((b - a) / &2)); eta]:real^2` THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_BALL; VECTOR_2; NS_P55L52_DIST_VEC2_X] THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN REWRITE_TAC[NS_P55L52_DIST_VEC2_X] THEN
    ASM_REAL_ARITH_TAC]);;

(* The tail integral as an average over [0,1].                                  *)
let NS_P55L52_TAIL_ID = prove
 (`!(f:real->real) X Xb.
     X < Xb /\ f real_continuous_on real_interval[X,Xb]
     ==> real_integral (real_interval[X,Xb]) f =
         (Xb - X) * real_integral (real_interval[&0,&1]) (\s. f(s * (X - Xb) + Xb))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f has_real_integral real_integral (real_interval[X,Xb]) f)
                (real_interval[X,Xb])` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real->real`; `real_integral (real_interval[X,Xb]) f`; `X:real`;
                 `Xb:real`; `X - Xb`; `Xb:real`] HAS_REAL_INTEGRAL_AFFINITY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv(X - Xb) < &0` ASSUME_TAC THENL
   [SUBGOAL_THEN `inv(X - Xb) = --inv(Xb - X)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_INV_NEG] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_NEG_LT0; REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\x. inv(X - Xb) * (x - Xb)) (real_interval[X,Xb]) =
                real_interval[&0,&1]` SUBST1_TAC THENL
   [SUBGOAL_THEN `(\x. inv(X - Xb) * (x - Xb)) = (\x. inv(X - Xb) * x + --(inv(X - Xb) * Xb))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[IMAGE_AFFINITY_REAL_INTERVAL; REAL_INTERVAL_EQ_EMPTY] THEN
    SUBGOAL_THEN `~(Xb < X) /\ ~(&0 <= inv(X - Xb))` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CONS_11; PAIR_EQ] THEN CONJ_TAC THEN
    UNDISCH_TAC `X < Xb` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN `(\x. f((X - Xb) * x + Xb)) = (\s. (f:real->real)(s * (X - Xb) + Xb))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `abs(X - Xb) = Xb - X` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `X < Xb` THEN CONV_TAC REAL_FIELD);;

(* Partials of the translated radial average (the tail average).                 *)
let NS_P55L52_VEC_SHIFT = prove
 (`!(w:real^2) s Xb.
     vector[s * (w + vector[--Xb; &0])$1; (w + vector[--Xb; &0])$2] + vector[Xb; &0] =
     vector[s * (w$1 - Xb) + Xb; w$2]:real^2`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_P55L52_VH_PROPS = prove
 (`!d. &0 < d
       ==> open {z:real^2 | --d < z$1 /\ abs(z$2) < &1} /\
           NS_P55L52_STAR {z:real^2 | --d < z$1 /\ abs(z$2) < &1}`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[NS_P55L52_STRIP_OPEN; NS_P55L52_STAR] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL; VECTOR_2] THEN
  MAP_EVERY X_GEN_TAC [`z:real^2`; `s:real`] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&0 <= (z:real^2)$1` THENL
   [SUBGOAL_THEN `&0 <= s * (z:real^2)$1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `&0 <= (&1 - s) * --((z:real^2)$1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let NS_P55L52_TAV_PARTIAL = prove
 (`!(G:real^2->real^1) Xb d0 l (w:real^2).
     &0 < d0 /\ &0 < Xb /\ smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} G /\
     ALL (\i. 1 <= i /\ i <= 2) l /\ --(d0 + Xb) < w$1 - Xb /\ abs(w$2) < &1
     ==> iterated_partial l
           (\w. ns_p55l52_avk 0 (\z. G(z + vector[Xb; &0])) (w + vector[--Xb; &0])) w =
         lift(real_integral (real_interval[&0,&1])
                (\s. s pow (LENGTH(FILTER (\i. i = 1) l)) *
                     drop(iterated_partial l G (vector[s * (w$1 - Xb) + Xb; w$2]))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `VH = {z:real^2 | --(d0 + Xb) < z$1 /\ abs(z$2) < &1}` THEN
  SUBGOAL_THEN `open (VH:real^2->bool) /\ NS_P55L52_STAR VH` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "VH" THEN MATCH_MP_TAC NS_P55L52_VH_PROPS THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on VH (\z:real^2. (G:real^2->real^1)(z + vector[Xb; &0]))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\z:real^2. (G:real^2->real^1)(z + vector[Xb; &0])) =
                  G o (\z. z + vector[Xb; &0])` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
    ASM_REWRITE_TAC[NS_P55L52_STRIP_OPEN] THEN CONJ_TAC THENL
     [EXPAND_TAC "VH" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_ADD_COMPONENT; VECTOR_2] THEN
      REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
      ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; SMOOTH_MAP_ON_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:real^2) + vector[--Xb; &0] IN VH` ASSUME_TAC THENL
   [EXPAND_TAC "VH" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_ADD_COMPONENT; VECTOR_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NS_P55L52_IP_TRANSLATE] THEN
  MP_TAC(SPEC `VH:real^2->bool` NS_P55L52_AVK_ITER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `\z:real^2. (G:real^2->real^1)(z + vector[Xb; &0])`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(w:real^2) + vector[--Xb; &0]`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_p55l52_avk; ns_pv; NS_P55L52_IP_TRANSLATE; ADD_CLAUSES] THEN
  REWRITE_TAC[NS_P55L52_VEC_SHIFT]);;

(* The tail average is in the flat class on S.                                    *)
let NS_P55L52_TAV_CLS = prove
 (`!(G:real^2->real^1) Xs Xb d0.
     &0 < Xs /\ Xs < Xb /\ Xb <= Xs * exp(&1) /\ &0 < d0 /\
     smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} G /\
     ns_p55l52_wcls {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}
       (ns_p55l52_lphi Xb) (ns_p55l52_lq Xb) G
     ==> ns_p55l52_wcls {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}
           (ns_p55l52_lphi Xb) (ns_p55l52_lq Xb)
           (\w. ns_p55l52_avk 0 (\z. G(z + vector[Xb; &0])) (w + vector[--Xb; &0]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}` THEN
  ABBREV_TAC `V = {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (S:real^2->bool) /\ open (V:real^2->bool)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S"; "V"] THEN
    REWRITE_TAC[NS_P55L52_OPEN_SB; NS_P55L52_STRIP_OPEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN S ==> --(d0 + Xb) < w$1 - Xb /\ abs(w$2) < &1 /\
                                      Xs < w$1 /\ w$1 < Xb`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55l52_wcls] THEN CONJ_TAC THENL
   [(* smoothness on S: the avk is smooth on VH, composed with a translation *)
    ABBREV_TAC `VH = {z:real^2 | --(d0 + Xb) < z$1 /\ abs(z$2) < &1}` THEN
    SUBGOAL_THEN `open (VH:real^2->bool) /\ NS_P55L52_STAR VH` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "VH" THEN MATCH_MP_TAC NS_P55L52_VH_PROPS THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on VH (\z:real^2. (G:real^2->real^1)(z + vector[Xb; &0]))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(\z:real^2. (G:real^2->real^1)(z + vector[Xb; &0])) =
                    G o (\z. z + vector[Xb; &0])` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MAP_EVERY EXPAND_TAC ["VH"; "V"] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_ADD_COMPONENT; VECTOR_2] THEN
        REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
        ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; SMOOTH_MAP_ON_CONST]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\w. ns_p55l52_avk 0 (\z. (G:real^2->real^1)(z + vector[Xb; &0]))
                          (w + vector[--Xb; &0])) =
      ns_p55l52_avk 0 (\z. G(z + vector[Xb; &0])) o (\w:real^2. w + vector[--Xb; &0])`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `VH:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
      EXPAND_TAC "VH" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_ADD_COMPONENT; VECTOR_2] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
        can (find_term ((=) `d0 + Xb`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
      ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; SMOOTH_MAP_ON_CONST];
      MP_TAC(ISPECL [`VH:real^2->bool`; `\z:real^2. (G:real^2->real^1)(z + vector[Xb; &0])`;
                     `0`] NS_P55L52_AVK_SMOOTH) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the bounds *)
  X_GEN_TAC `m:num` THEN
  UNDISCH_TAC `ns_p55l52_wcls S (ns_p55l52_lphi Xb) (ns_p55l52_lq Xb) (G:real^2->real^1)` THEN
  REWRITE_TAC[ns_p55l52_wcls] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) o
             SPEC `m:num` o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC [`C * &(N + 1) pow N`; `N:num`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55l52_wjb; DIMINDEX_2] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `w:real^2`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(w:real^2) IN S`) o check (fun th ->
    can (find_term ((=) `d0 + Xb`)) (concl th))) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`G:real^2->real^1`; `Xb:real`; `d0:real`; `l:num list`; `w:real^2`]
         NS_P55L52_TAV_PARTIAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Xs:real`; `Xb:real`; `w:real^2`] NS_P55L52_SS_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `K = (C * &(N + 1) pow N) * ns_p55l52_lphi Xb w * ns_p55l52_lq Xb w pow N` THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE]];
    ALL_TAC] THEN
  (* the integrand bound on [w$1, Xb) and at the end *)
  SUBGOAL_THEN
   `!x. (w:real^2)$1 <= x /\ x < Xb
        ==> norm(iterated_partial l (G:real^2->real^1) (vector[x; w$2])) <= K`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `C * ns_p55l52_lphi Xb (vector[x; (w:real^2)$2]) *
                ns_p55l52_lq Xb (vector[x; w$2]) pow N` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ns_p55l52_wjb; DIMINDEX_2] o check (fun th ->
        ns_p55l52_has_const "ns_p55l52_wjb" (concl th))) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "K" THEN
    SUBGOAL_THEN `(C * &(N + 1) pow N) * ns_p55l52_lphi Xb w * ns_p55l52_lq Xb w pow N =
                  C * (&(N + 1) pow N * (ns_p55l52_lphi Xb w * ns_p55l52_lq Xb w pow N))`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `Xb:real`; `(w:real^2)$1`; `x:real`; `(w:real^2)$2`;
                  `(w:real^2)$2`] NS_P55L52_FLAT_SUP) THEN
    REWRITE_TAC[NS_P55L52_VEC2_ETA] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(iterated_partial l (G:real^2->real^1) (vector[Xb; (w:real^2)$2])) <= K`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_BOUND_ENDPOINT THEN
    MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `(w:real^2)$1`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
      EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `j = LENGTH(FILTER (\i. i = 1) (l:num list))` THEN
  ABBREV_TAC `Gl = iterated_partial l (G:real^2->real^1)` THEN
  SUBGOAL_THEN `smooth_map_on V (Gl:real^2->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "Gl" THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN real_interval[&0,&1]
        ==> abs(s pow j * drop((Gl:real^2->real^1)
                   (vector[s * ((w:real^2)$1 - Xb) + Xb; w$2]))) <= K`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `abs(drop((Gl:real^2->real^1) (vector[s * ((w:real^2)$1 - Xb) + Xb; w$2]))) <= K`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM NORM_1] THEN ASM_CASES_TAC `s = &0` THENL
       [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID];
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `K:real`)) (concl th) && is_forall (concl th))) THEN
        CONJ_TAC THENL
         [SUBGOAL_THEN `&0 <= (&1 - s) * (Xb - (w:real^2)$1)` MP_TAC THENL
           [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
          SUBGOAL_THEN `&0 < s * (Xb - (w:real^2)$1)` MP_TAC THENL
           [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    SIMP_TAC[REAL_POW_LE; REAL_ABS_POS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NORM_LIFT] THEN
  MP_TAC(ISPECL [`\s. s pow j * drop((Gl:real^2->real^1)
                     (vector[s * ((w:real^2)$1 - Xb) + Xb; w$2]))`;
                 `&0`; `&1`;
                 `real_integral (real_interval[&0,&1])
                    (\s. s pow j * drop((Gl:real^2->real^1)
                       (vector[s * ((w:real^2)$1 - Xb) + Xb; w$2])))`;
                 `K:real`] HAS_REAL_INTEGRAL_BOUND) THEN
  REWRITE_TAC[REAL_SUB_RZERO; REAL_MUL_RID] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_POS] THEN
    REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
    SIMP_TAC[REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_ID] THEN
    SUBGOAL_THEN
     `(\s. drop((Gl:real^2->real^1) (vector[s * ((w:real^2)$1 - Xb) + Xb; w$2]))) =
      (\t. ns_pv Gl t (w$2)) o (\s. s * (w$1 - Xb) + Xb)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pv]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN
      SIMP_TAC[REAL_CONTINUOUS_ON_RMUL; REAL_CONTINUOUS_ON_ID; REAL_CONTINUOUS_ON_CONST];
      ALL_TAC] THEN
    MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN EXPAND_TAC "V" THEN
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= (&1 - s) * (Xb - (w:real^2)$1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* Fragment t6: the terminal flatness of the leading profile.  On            *)
(* S = {Xs < X < Xb, |eta| < 1} (Xs close to Xb) the order-1 angular stress  *)
(* tail -(1/X) int_X^Xb x Z^[2] Fp is -(Xb - X)/X times the tail average of  *)
(* x Z^[2] Fp, hence in the flat class; with |T0| >= c phi this gives the   *)
(* bound of ns_p55l52_tflat.                                                 *)
(* ========================================================================= *)

let NS_P55L52_LOG_MIN = prove
 (`!Xa Xb X.
     &0 < Xa /\ Xa < Xb /\ (Xa + Xb) / &2 <= X /\ X < Xb /\ log(Xb / X) <= &1
     ==> min (&1) (min (log(X / Xa)) (log(Xb / X))) = log(Xb / X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log(Xb / X) <= log(X / Xa)` MP_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `X / Xa - Xb / X = (X * X - Xa * Xb) / (Xa * X)` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < Xa`; `&0 < X`] THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (X * X - Xa * Xb) / (Xa * X)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
       [SUBGOAL_THEN `((Xa + Xb) / &2) * ((Xa + Xb) / &2) <= X * X` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPEC `Xb - Xa` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let NS_P55L52_TERMINAL_FLAT = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     ns_p55_terminal h Xa Xb cinf Fp U Pi
     ==> ns_p55l52_tflat h Xa Xb Fp U Pi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_NUM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55L52_LP_SMOOTH) THEN
  MP_TAC(SPEC_ALL NS_P55L52_TERM_FORM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Xt:real` (X_CHOOSE_THEN `g:real->real`
    (X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC))) THEN
  (* the strip near Xb *)
  ABBREV_TAC `Xs = max Xt (max (Xb * inv(exp(&1))) ((Xa + Xb) / &2))` THEN
  SUBGOAL_THEN `&0 < inv(exp(&1)) /\ inv(exp(&1)) < &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LT_INV_EQ; REAL_EXP_POS_LT] THEN MATCH_MP_TAC REAL_INV_LT_1 THEN
    MATCH_MP_TAC REAL_EXP_LT_1 THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Xb * inv(exp(&1)) < Xb` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Xt <= Xs /\ Xb * inv(exp(&1)) <= Xs /\ (Xa + Xb) / &2 <= Xs /\ Xs < Xb /\
                &0 < Xt /\ &0 < Xs /\ Xa < Xs`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "Xs" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Xb <= Xs * exp(&1)` ASSUME_TAC THENL
   [SUBGOAL_THEN `Xb / exp(&1) <= Xs` MP_TAC THENL
     [ASM_REWRITE_TAC[real_div]; SIMP_TAC[REAL_LE_LDIV_EQ; REAL_EXP_POS_LT]];
    ALL_TAC] THEN
  ABBREV_TAC `S = {w:real^2 | Xs < w$1 /\ w$1 < Xb /\ abs(w$2) < &1}` THEN
  ABBREV_TAC `V = {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (S:real^2->bool) /\ open (V:real^2->bool)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S"; "V"] THEN
    REWRITE_TAC[NS_P55L52_OPEN_SB; NS_P55L52_STRIP_OPEN];
    ALL_TAC] THEN
  (* G = x Z^[2] Fp: flat on S, smooth on V *)
  ABBREV_TAC `G = \z:real^2. lift(z$1 * ns_p55_Z2 h (--(&1 + h)) (Fp:real^2->real^1) z)` THEN
  SUBGOAL_THEN `ns_p55l52_wcls S (ns_p55l52_lphi Xb) (ns_p55l52_lq Xb) (G:real^2->real^1)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S"; "G"] THEN MATCH_MP_TAC NS_P55L52_G_FLAT THEN
    MAP_EVERY EXISTS_TAC [`cinf:real`; `Xt:real`; `g:real->real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (G:real^2->real^1)` ASSUME_TAC THENL
   [SUBGOAL_THEN `smooth_map_on V (Fp:real^2->real^1)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!w:real^2. w IN V ==> ~(&1 - &2 * h * w$2 pow 2 = &0)` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_P55L52_L_NZ_ON THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "V" THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on V (\w:real^2. lift(ns_p55_Z2 h (--(&1 + h)) Fp w))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ns_p55_Z2; ETA_AX] THEN MATCH_MP_TAC NS_SIM_ZB_SMOOTH THEN
      ASM_SIMP_TAC[NS_SIM_ZB_SMOOTH];
      ALL_TAC] THEN
    EXPAND_TAC "G" THEN NS_P55L52_SMOOTH_TAC;
    ALL_TAC] THEN
  (* the tail average and T *)
  MP_TAC(SPECL [`G:real^2->real^1`; `Xs:real`; `Xb:real`; `d0:real`] NS_P55L52_TAV_CLS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `TA = \w:real^2. ns_p55l52_avk 0 (\z. (G:real^2->real^1)(z + vector[Xb; &0]))
                                (w + vector[--Xb; &0])` THEN
  MP_TAC(SPECL [`h:real`; `Xs:real`; `Xb:real`] NS_P55L52_SS_FACTS) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_p55l52_wcls S (ns_p55l52_lphi Xb) (ns_p55l52_lq Xb)
      (\w:real^2. lift(--((Xb - w$1) * inv(w$1)) * drop((TA:real^2->real^1) w)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L52_WCLS_LMUL THEN ASM_REWRITE_TAC[] THEN NS_P55L52_BJ_TAC;
    ALL_TAC] THEN
  (* the tflat function agrees with that on S *)
  SUBGOAL_THEN
   `!w:real^2. w IN S
      ==> lift(--(real_integral (real_interval[w$1,Xb])
                    (\x. x * ns_p55_Z2 h (--(&1 + h)) Fp (vector[x; w$2])) / w$1)) =
          lift(--((Xb - w$1) * inv(w$1)) * drop((TA:real^2->real^1) w))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `Xs < (w:real^2)$1 /\ w$1 < Xb /\ abs(w$2) < &1` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(w:real^2) IN S` THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `drop((TA:real^2->real^1) w) =
      real_integral (real_interval[&0,&1])
        (\s. (\x. x * ns_p55_Z2 h (--(&1 + h)) (Fp:real^2->real^1) (vector[x; w$2]))
             (s * (w$1 - Xb) + Xb))`
    SUBST1_TAC THENL
     [MP_TAC(SPECL [`G:real^2->real^1`; `Xb:real`; `d0:real`; `[]:num list`; `w:real^2`]
             NS_P55L52_TAV_PARTIAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[ALL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      EXPAND_TAC "TA" THEN REWRITE_TAC[iterated_partial; FILTER; LENGTH; real_pow] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
      MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      EXPAND_TAC "G" THEN REWRITE_TAC[LIFT_DROP; VECTOR_2; REAL_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x. x * ns_p55_Z2 h (--(&1 + h)) (Fp:real^2->real^1) (vector[x; (w:real^2)$2])`;
                   `(w:real^2)$1`; `Xb:real`] NS_P55L52_TAIL_ID) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(\x. x * ns_p55_Z2 h (--(&1 + h)) (Fp:real^2->real^1) (vector[x; (w:real^2)$2])) =
        (\t. ns_pv (G:real^2->real^1) t (w$2))` SUBST1_TAC THENL
       [EXPAND_TAC "G" THEN REWRITE_TAC[FUN_EQ_THM; ns_pv; LIFT_DROP; VECTOR_2];
        ALL_TAC] THEN
      MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the bound *)
  REWRITE_TAC[ns_p55l52_tflat] THEN EXISTS_TAC `Xs:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `ns_p55l52_wcls S (ns_p55l52_lphi Xb) (ns_p55l52_lq Xb)
      (\w:real^2. lift(--((Xb - w$1) * inv(w$1)) * drop((TA:real^2->real^1) w)))` THEN
  REWRITE_TAC[ns_p55l52_wcls] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) o
             SPEC `LENGTH(l:num list)` o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC [`C / c`; `N:num`] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[X;eta]:real^2 IN S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial l
      (\w:real^2. lift(--(real_integral (real_interval[w$1,Xb])
                    (\x. x * ns_p55_Z2 h (--(&1 + h)) (Fp:real^2->real^1) (vector[x; w$2])) /
                    w$1)))
      (vector[X;eta]) =
    iterated_partial l
      (\w:real^2. lift(--((Xb - w$1) * inv(w$1)) * drop((TA:real^2->real^1) w)))
      (vector[X;eta])`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `S:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `C * ns_p55l52_lphi Xb (vector[X;eta]) * ns_p55l52_lq Xb (vector[X;eta]) pow N` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ns_p55l52_wjb; DIMINDEX_2] o check (fun th ->
      ns_p55l52_has_const "ns_p55l52_wjb" (concl th))) THEN
    ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55l52_lq Xb (vector[X;eta]) pow N =
                min (&1) (min (log(X / Xa)) (log(Xb / X))) rpow (--(&N))` SUBST1_TAC THENL
   [MP_TAC(SPECL [`Xa:real`; `Xb:real`; `X:real`] NS_P55L52_LOG_MIN) THEN
    MP_TAC(SPECL [`Xs:real`; `Xb:real`; `vector[X;eta]:real^2`] NS_P55L52_SS_PROPS) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ns_p55l52_lq; VECTOR_2; RPOW_NEG; RPOW_POW; REAL_POW_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= min (&1) (min (log(X / Xa)) (log(Xb / X))) rpow (--(&N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN
    MP_TAC(SPECL [`Xa:real`; `Xb:real`; `X:real`] NS_P55L52_LOG_MIN) THEN
    MP_TAC(SPECL [`Xs:real`; `Xb:real`; `vector[X;eta]:real^2`] NS_P55L52_SS_PROPS) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `c * ns_p55l52_lphi Xb (vector[X;eta]) <=
                sqrt(ns_profT0th h Fp U X eta pow 2 + ns_profT0z h Fp U Pi X eta pow 2)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      ns_p55l52_has_const "ns_profT0th" (concl th) && is_forall (concl th))) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Q = min (&1) (min (log(X / Xa)) (log(Xb / X))) rpow (--(&N))` THEN
  ABBREV_TAC `T0 = sqrt(ns_profT0th h Fp U X eta pow 2 + ns_profT0z h Fp U Pi X eta pow 2)` THEN
  ABBREV_TAC `PH = ns_p55l52_lphi Xb (vector[X;eta])` THEN
  SUBGOAL_THEN `C * PH * Q = (C / c) * (c * PH) * Q` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Final fragment: the corrected Lemma 5.2, from the conditional form        *)
(* NS_P55L52_LEMMA_5_2_COND (f22) and the terminal flatness                  *)
(* NS_P55L52_TERMINAL_FLAT (t6).                                              *)
(* ------------------------------------------------------------------------- *)

(* Lemma 5.2 (the inductive extension step), with the uniformity hypotheses   *)
(* ns_p55l52_unif on the inner hierarchy (statement problems I1, I2).          *)
let NS_P55L52_LEMMA_5_2_UNIF = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     ns_p55_terminal h Xa Xb cinf Fp U Pi /\
     Fi 0 = Fp /\ Ui 0 = U /\ Pin 0 = Pi /\ ns_p55_inner h Xa Xan a Fi Ui Pin /\
     ns_p55l52_unif a Fi Ui
     ==> ?Xm Xp.
           Xa < Xm /\ Xm < a pow 2 /\ Xv <= Xp /\ Xp < Xb /\
           !n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
             1 <= n /\ Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
             (!j. 1 <= j /\ j < n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps j)
             ==> ?(Fn:real^2->real^1) (Un:real^2->real^1) (Pn:real^2->real^1).
                   ns_p55_final h p2 Xm Xp Fi Ui Pin
                     (\k. if k = n then Fn else Fs k) (\k. if k = n then Un else Us k)
                     (\k. if k = n then Pn else Ps k) n /\
                   ns_p55_fstress h Xa Xb Fp U Pi Xm Xp
                     (\k. if k = n then Fn else Fs k) (\k. if k = n then Un else Us k)
                     (\k. if k = n then Pn else Ps k) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_p55l52_tflat h Xa Xb (Fp:real^2->real^1) U Pi` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL NS_P55L52_TERMINAL_FLAT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_P55L52_LEMMA_5_2_COND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

