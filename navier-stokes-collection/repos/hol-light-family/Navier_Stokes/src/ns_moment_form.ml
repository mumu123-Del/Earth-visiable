(* ========================================================================= *)
(* Lemma 4.3 of the paper (moment form of the integrated sources).           *)
(* For fixed eta the radial integrals over [0,X] of H Sq and of Sn are        *)
(* expressed through the moments I, J, M, S of (4.15), integrals of          *)
(* eta-partials, and boundary values at X.                                   *)
(* Route (paper proof): d/dx (x W) = 1 - 2 D eta U - d U_eta (W is built     *)
(* from the radial averages, x A_X(U) = M), integration by parts against     *)
(* D_X H and D_X U, and for the pressure the boundary terms of x Pi and      *)
(* x Pi_eta together with Pi_X = F^2, whence Pi_X_eta = 2 F F_eta.            *)
(* Part f0: derivatives and continuity along the coordinate lines.          *)
(* ========================================================================= *)

needs "src/ns_profiles.ml";;
needs "src/ns_similarity.ml";;

prioritize_real();;

type_invention_error := true;;

(* Derivatives along the X-line and the eta-line (from NS_SIM_PATH_CHAIN_2D). *)
let NSMF_PV_DERIV_X = prove
 (`!V (g:real^2->real^1) x eta.
     open V /\ smooth_map_on V g /\ vector[x;eta] IN V
     ==> ((\t. ns_pv g t eta) has_real_derivative ns_pX g x eta) (atreal x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv; ns_pX] THEN
  MP_TAC(ISPECL [`g:real^2->real^1`; `\t:real. t`; `\t:real. (eta:real)`;
                 `&1`; `&0`; `x:real`] NS_SIM_PATH_CHAIN_2D) THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; HAS_REAL_DERIVATIVE_CONST] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO; REAL_ADD_RID]);;

let NSMF_PV_DERIV_ETA = prove
 (`!V (g:real^2->real^1) x eta.
     open V /\ smooth_map_on V g /\ vector[x;eta] IN V
     ==> ((\e. ns_pv g x e) has_real_derivative ns_peta g x eta) (atreal eta)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv; ns_peta] THEN
  MP_TAC(ISPECL [`g:real^2->real^1`; `\t:real. (x:real)`; `\t:real. t`;
                 `&0`; `&1`; `eta:real`] NS_SIM_PATH_CHAIN_2D) THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; HAS_REAL_DERIVATIVE_CONST] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO; REAL_ADD_LID]);;

let NSMF_PX_DERIV_X = prove
 (`!V (g:real^2->real^1) x eta.
     open V /\ smooth_map_on V g /\ vector[x;eta] IN V
     ==> ((\t. ns_pX g t eta) has_real_derivative
          ns_pX (partial_derivative 1 g) x eta) (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `partial_derivative 1 (g:real^2->real^1)`;
                 `x:real`; `eta:real`] NSMF_PV_DERIV_X) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
  REWRITE_TAC[ns_pv; ns_pX]);;

let NSMF_PETA_DERIV_X = prove
 (`!V (g:real^2->real^1) x eta.
     open V /\ smooth_map_on V g /\ vector[x;eta] IN V
     ==> ((\t. ns_peta g t eta) has_real_derivative
          ns_pX (partial_derivative 2 g) x eta) (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `partial_derivative 2 (g:real^2->real^1)`;
                 `x:real`; `eta:real`] NSMF_PV_DERIV_X) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
  REWRITE_TAC[ns_pv; ns_pX; ns_peta]);;

(* Continuity of the profile values and partials along the X-line.          *)
let NSMF_PV_CONT = prove
 (`!V (g:real^2->real^1) eta s.
     open V /\ smooth_map_on V g /\ (!x. x IN s ==> vector[x;eta] IN V)
     ==> (\t. ns_pv g t eta) real_continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
  EXISTS_TAC `ns_pX (g:real^2->real^1) x eta` THEN
  MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_SIMP_TAC[]);;

let NSMF_PX_CONT = prove
 (`!V (g:real^2->real^1) eta s.
     open V /\ smooth_map_on V g /\ (!x. x IN s ==> vector[x;eta] IN V)
     ==> (\t. ns_pX g t eta) real_continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `partial_derivative 1 (g:real^2->real^1)`;
                 `eta:real`; `s:real->bool`] NSMF_PV_CONT) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
  REWRITE_TAC[ns_pv; ns_pX]);;

let NSMF_PETA_CONT = prove
 (`!V (g:real^2->real^1) eta s.
     open V /\ smooth_map_on V g /\ (!x. x IN s ==> vector[x;eta] IN V)
     ==> (\t. ns_peta g t eta) real_continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `partial_derivative 2 (g:real^2->real^1)`;
                 `eta:real`; `s:real->bool`] NSMF_PV_CONT) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
  REWRITE_TAC[ns_pv; ns_peta]);;

(* The strip hypothesis of the lemma, pointwise.                            *)
let NSMF_STRIP_IN = prove
 (`!V X. {w:real^2 | &0 <= w$1 /\ w$1 <= X /\ abs(w$2) < &1} SUBSET V
         ==> !x e. &0 <= x /\ x <= X /\ abs e < &1 ==> vector[x;e] IN V`,
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[VECTOR_2]);;

(* ========================================================================= *)
(* Part f1: the radial average as a moment (x A_X(U) = M), the derivative    *)
(* of x W, integration by parts on [a,b], and the mixed pressure partial.    *)
(* ========================================================================= *)

(* Profile values of the partial maps are the partials of the profile.       *)
let NSMF_PV_PARTIAL = prove
 (`!(g:real^2->real^1) x e.
     ns_pv (partial_derivative 1 g) x e = ns_pX g x e /\
     ns_pv (partial_derivative 2 g) x e = ns_peta g x e`,
  REWRITE_TAC[ns_pv; ns_pX; ns_peta]);;

(* Change of variables s = t / X on [0,1].                                   *)
let NSMF_STRETCH_01 = prove
 (`!(f:real->real) X.
     &0 <= X /\ f real_continuous_on real_interval[&0,X]
     ==> X * real_integral (real_interval[&0,&1]) (\s. f(s * X)) =
         real_integral (real_interval[&0,X]) f`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `X = &0` THENL
   [ASM_SIMP_TAC[REAL_INTEGRAL_NULL; REAL_LE_REFL; REAL_MUL_LZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `k = real_integral (real_interval[&0,X]) (f:real->real)` THEN
  SUBGOAL_THEN `((f:real->real) has_real_integral k) (real_interval[&0,X])`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real->real`; `k:real`; `&0`; `X:real`; `X:real`]
    HAS_REAL_INTEGRAL_STRETCH) THEN
  ASM_REWRITE_TAC[IMAGE_STRETCH_REAL_INTERVAL; REAL_INTERVAL_EQ_EMPTY] THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_ARITH `&0 < X ==> ~(X < &0)`;
               REAL_MUL_RZERO; REAL_MUL_LINV; REAL_ARITH `&0 < X ==> abs X = X`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN `(\x. (f:real->real)(X * x)) = (\s. f(s * X))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_LID]);;

(* x A_X(g) and x d_eta A_X(g) are the moments of g and g_eta.               *)
let NSMF_AVG_MOMENT = prove
 (`!V (g:real^2->real^1) X eta.
     open V /\ smooth_map_on V g /\ &0 <= X /\
     (!x. x IN real_interval[&0,X] ==> vector[x;eta] IN V)
     ==> X * ns_avg g X eta =
         real_integral (real_interval[&0,X]) (\t. ns_pv g t eta) /\
         X * ns_avg_eta g X eta =
         real_integral (real_interval[&0,X]) (\t. ns_peta g t eta)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_avg; ns_avg_eta] THENL
   [MP_TAC(ISPECL [`\t. ns_pv (g:real^2->real^1) t eta`; `X:real`] NSMF_STRETCH_01);
    MP_TAC(ISPECL [`\t. ns_peta (g:real^2->real^1) t eta`; `X:real`]
      NSMF_STRETCH_01)] THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC NSMF_PV_CONT; MATCH_MP_TAC NSMF_PETA_CONT] THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]);;

(* d/dx (x W) = 1 - 2 D eta U - d U_eta, within [0,X].                        *)
let NSMF_XW_DERIV = prove
 (`!V (U:real^2->real^1) h X eta x.
     open V /\ smooth_map_on V U /\
     (!t. t IN real_interval[&0,X] ==> vector[t;eta] IN V) /\
     x IN real_interval[&0,X]
     ==> ((\t. t * ns_profW h U t eta) has_real_derivative
          (&1 - &2 * (&1 / &2 - h) * eta * ns_pv U x eta -
           ns_dd eta * ns_peta U x eta))
         (atreal x within real_interval[&0,X])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\t. real_integral (real_interval[&0,t]) (\s. ns_pv (U:real^2->real^1) s eta))
     has_real_derivative ns_pv U x eta) (atreal x within real_interval[&0,X])`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s. ns_pv (U:real^2->real^1) s eta`; `&0`; `X:real`]
      REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\t. real_integral (real_interval[&0,t]) (\s. ns_peta (U:real^2->real^1) s eta))
     has_real_derivative ns_peta U x eta) (atreal x within real_interval[&0,X])`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s. ns_peta (U:real^2->real^1) s eta`; `&0`; `X:real`]
      REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC NSMF_PETA_CONT THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
  EXISTS_TAC
   `\t. t - &2 * (&1 / &2 - h) * eta *
            real_integral (real_interval[&0,t]) (\s. ns_pv (U:real^2->real^1) s eta) -
            ns_dd eta * real_integral (real_interval[&0,t]) (\s. ns_peta U s eta)` THEN
  EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `t:real`; `eta:real`]
      NSMF_AVG_MOMENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
      DISCH_THEN(CONJUNCTS_THEN (fun th -> REWRITE_TAC[GSYM th])) THEN
      REWRITE_TAC[ns_profW] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THENL
       [REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
        REPEAT(MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_WITHIN) THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_WITHIN THEN ASM_REWRITE_TAC[]]]);;

(* Integration by parts on [a,b] in fundamental-theorem form.                *)
let NSMF_FTC_PRODUCT = prove
 (`!(g:real->real) g' (k:real->real) k' a b.
     a <= b /\
     (!x. x IN real_interval[a,b]
          ==> (g has_real_derivative g' x) (atreal x within real_interval[a,b]) /\
              (k has_real_derivative k' x) (atreal x within real_interval[a,b]))
     ==> ((\x. g x * k' x + g' x * k x) has_real_integral (g b * k b - g a * k a))
         (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (g:real->real) x * k x`;
                 `\x. (g:real->real) x * k' x + g' x * k x`;
                 `a:real`; `b:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_WITHIN THEN ASM_SIMP_TAC[]);;

(* Pi_X = F^2 on the eta-line gives Pi_eta_X = 2 F F_eta (mixed partials).   *)
let NSMF_PI_MIXED = prove
 (`!V (Fp:real^2->real^1) (Pi:real^2->real^1) x eta.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V Pi /\ abs eta < &1 /\
     (!e. abs e < &1 ==> vector[x;e] IN V /\ ns_pX Pi x e = ns_pv Fp x e pow 2)
     ==> ns_pX (partial_derivative 2 Pi) x eta =
         &2 * ns_pv Fp x eta * ns_peta Fp x eta`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `vector[x;eta] IN (V:real^2->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pX (partial_derivative 2 Pi) x eta =
    ns_peta (partial_derivative 1 (Pi:real^2->real^1)) x eta`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pX; ns_peta] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_SYM THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    UNDISCH_TAC `smooth_map_on V (Pi:real^2->real^1)` THEN SIMP_TAC[smooth_map_on];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  EXISTS_TAC `\e. ns_pv (Fp:real^2->real^1) x e pow 2` THEN
  EXISTS_TAC `eta:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\e. ns_pv (partial_derivative 1 (Pi:real^2->real^1)) x e` THEN
    EXISTS_TAC `&1 - abs eta` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [X_GEN_TAC `e:real` THEN DISCH_TAC THEN REWRITE_TAC[NSMF_PV_PARTIAL] THEN
      SUBGOAL_THEN `abs e < &1` (fun th -> ASM_MESON_TAC[th]) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]];
    MP_TAC(ISPECL [`\e. ns_pv (Fp:real^2->real^1) x e`; `ns_peta (Fp:real^2->real^1) x eta`;
                   `eta:real`; `2`] HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[REAL_POW_1]]]);;

(* ========================================================================= *)
(* Part f2: linear combinations of integrals, continuity glue, and the      *)
(* angular source integral (first identity of Lemma 4.3).                   *)
(* ========================================================================= *)

(* Integral of a pointwise linear combination of integrable functions.      *)
let NSMF_INT_LIN5 = prove
 (`!(f:real->real) a b c d e k1 k2 k3 k4 k5 s.
     a real_integrable_on s /\ b real_integrable_on s /\ c real_integrable_on s /\
     d real_integrable_on s /\ e real_integrable_on s /\
     (!x. x IN s ==> f x = k1 * a x + k2 * b x + k3 * c x + k4 * d x + k5 * e x)
     ==> real_integral s f =
         k1 * real_integral s a + k2 * real_integral s b + k3 * real_integral s c +
         k4 * real_integral s d + k5 * real_integral s e`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
  EXISTS_TAC `\x. k1 * (a:real->real) x + k2 * b x + k3 * c x + k4 * d x + k5 * e x` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC) THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]);;

let NSMF_INT_LIN7 = prove
 (`!(f:real->real) a b c d e g l k1 k2 k3 k4 k5 k6 k7 s.
     a real_integrable_on s /\ b real_integrable_on s /\ c real_integrable_on s /\
     d real_integrable_on s /\ e real_integrable_on s /\ g real_integrable_on s /\
     l real_integrable_on s /\
     (!x. x IN s
          ==> f x = k1 * a x + k2 * b x + k3 * c x + k4 * d x + k5 * e x +
                    k6 * g x + k7 * l x)
     ==> real_integral s f =
         k1 * real_integral s a + k2 * real_integral s b + k3 * real_integral s c +
         k4 * real_integral s d + k5 * real_integral s e + k6 * real_integral s g +
         k7 * real_integral s l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
  EXISTS_TAC `\x. k1 * (a:real->real) x + k2 * b x + k3 * c x + k4 * d x + k5 * e x +
                  k6 * g x + k7 * l x` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC) THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]);;

let NSMF_SQRT_CONT = prove
 (`!(f:real->real) s. f real_continuous_on s
                      ==> (\x. sqrt(f x)) real_continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. sqrt((f:real->real) x)) = sqrt o f` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
  ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_SQRT]);;

(* Continuity of polynomial expressions in continuous functions, closing    *)
(* the leaves with REAL_CONTINUOUS_ON_CONST / _ID and the assumptions.        *)
let NSMF_CONT_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_CONST;
    MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_ID;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW;
    MATCH_MP_TAC NSMF_SQRT_CONT]);;

(* d/dx H = d/dx (2 x F) = 2 F + 2 x F_X.                                     *)
let NSMF_H_DERIV = prove
 (`!V (Fp:real^2->real^1) x eta.
     open V /\ smooth_map_on V Fp /\ vector[x;eta] IN V
     ==> ((\t. ns_profH Fp t eta) has_real_derivative
          (&2 * ns_pv Fp x eta + &2 * x * ns_pX Fp x eta)) (atreal x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_profH] THEN
  MP_TAC(ISPECL [`\t:real. t`; `&1`; `\t. ns_pv (Fp:real^2->real^1) t eta`;
                 `ns_pX (Fp:real^2->real^1) x eta`; `x:real`]
    HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN ANTS_TAC THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `&2` o MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&2 * (x * ns_pX (Fp:real^2->real^1) x eta + &1 * ns_pv Fp x eta) =
    &2 * ns_pv Fp x eta + &2 * x * ns_pX Fp x eta`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_ACCEPT_TAC);;

(* E^2 = 2 x F^2 for x >= 0.                                                  *)
let NSMF_PROFE_SQ = prove
 (`!(Fp:real^2->real^1) x eta.
     &0 <= x ==> ns_profE Fp x eta pow 2 = &2 * x * ns_pv Fp x eta pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_profE; REAL_POW_MUL] THEN
  ASM_SIMP_TAC[SQRT_POW_2; REAL_LE_MUL; REAL_POS] THEN REAL_ARITH_TAC);;

(* The angular source: int_0^X H Sq dx in moment form.                       *)
let NSMF_SQ_INTEGRAL = prove
 (`!h X eta (Fp:real^2->real^1) (U:real^2->real^1) V.
     open V /\ &0 <= X /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     (!x. x IN real_interval[&0,X]
          ==> vector[x;eta] IN V /\ ~(ns_pv Fp x eta = &0))
     ==> real_integral (real_interval[&0,X])
           (\x. ns_profH Fp x eta * ns_profSq h Fp U x eta) =
         --(X * ns_profW h U X eta * ns_profH Fp X eta) + (&1 - h) * ns_momI Fp X eta -
         (&1 / &2 - h) * eta *
           real_integral (real_interval[&0,X]) (\x. &2 * x * ns_peta Fp x eta) -
         ns_dd eta * real_integral (real_interval[&0,X])
                       (\x. ns_peta U x eta * ns_profH Fp x eta +
                            ns_pv U x eta * &2 * x * ns_peta Fp x eta) +
         &2 * (h - (&1 / &2 - h)) * eta * ns_momJ Fp U X eta`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN real_interval[&0,X] ==> vector[x;eta] IN (V:real^2->bool)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. ns_pv (Fp:real^2->real^1) t eta) real_continuous_on real_interval[&0,X] /\
    (\t. ns_pv (U:real^2->real^1) t eta) real_continuous_on real_interval[&0,X] /\
    (\t. ns_peta (Fp:real^2->real^1) t eta) real_continuous_on real_interval[&0,X] /\
    (\t. ns_peta (U:real^2->real^1) t eta) real_continuous_on real_interval[&0,X]`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC NSMF_PV_CONT ORELSE MATCH_MP_TAC NSMF_PETA_CONT) THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. t * ns_profW h (U:real^2->real^1) t eta`;
    `\t. &1 - &2 * (&1 / &2 - h) * eta * ns_pv (U:real^2->real^1) t eta -
         ns_dd eta * ns_peta U t eta`;
    `\t. ns_profH (Fp:real^2->real^1) t eta`;
    `\t. &2 * ns_pv (Fp:real^2->real^1) t eta + &2 * t * ns_pX Fp t eta`;
    `&0`; `X:real`] NSMF_FTC_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NSMF_XW_DERIV THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC NSMF_H_DERIV THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\x. ns_profH (Fp:real^2->real^1) x eta * ns_profSq h Fp (U:real^2->real^1) x eta`;
    `\x. (x * ns_profW h (U:real^2->real^1) x eta) *
         (&2 * ns_pv (Fp:real^2->real^1) x eta + &2 * x * ns_pX Fp x eta) +
         (&1 - &2 * (&1 / &2 - h) * eta * ns_pv U x eta - ns_dd eta * ns_peta U x eta) *
         ns_profH Fp x eta`;
    `\x. ns_profH (Fp:real^2->real^1) x eta`;
    `\x. ns_pv (U:real^2->real^1) x eta * ns_profH (Fp:real^2->real^1) x eta`;
    `\x. &2 * x * ns_peta (Fp:real^2->real^1) x eta`;
    `\x. ns_peta (U:real^2->real^1) x eta * ns_profH (Fp:real^2->real^1) x eta +
         ns_pv U x eta * &2 * x * ns_peta Fp x eta`;
    `--(&1)`; `&1 - h`; `&2 * (h - (&1 / &2 - h)) * eta`;
    `--((&1 / &2 - h) * eta)`; `--(ns_dd eta)`;
    `real_interval[&0,X]`] NSMF_INT_LIN5) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE];
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN REWRITE_TAC[ns_profH] THEN
      NSMF_CONT_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN REWRITE_TAC[ns_profH] THEN
      NSMF_CONT_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NSMF_CONT_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN REWRITE_TAC[ns_profH] THEN
      NSMF_CONT_TAC;
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(ns_pv (Fp:real^2->real^1) x eta = &0)` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ns_profH; ns_profSq; ns_profl; ns_profHc] THEN
      CONV_TAC REAL_FIELD];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[ns_momI; ns_momJ] THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Part f3: the axial source integral (second identity of Lemma 4.3) and    *)
(* the lemma itself.                                                         *)
(* ========================================================================= *)

(* The axial source: int_0^X Sn dx in moment form.                           *)
let NSMF_SN_INTEGRAL = prove
 (`!h X eta (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) V.
     open V /\ &0 <= X /\ abs eta < &1 /\
     smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
     (!x e. &0 <= x /\ x <= X /\ abs e < &1
            ==> vector[x;e] IN V /\ ns_pX Pi x e = ns_pv Fp x e pow 2)
     ==> real_integral (real_interval[&0,X]) (\x. ns_profSn h U Pi x eta) =
         --(X * ns_profW h U X eta * ns_pv U X eta) +
         (&1 / &2 - h) *
           (ns_momM U X eta -
            eta * real_integral (real_interval[&0,X]) (\x. ns_peta U x eta)) +
         &4 * h * eta * ns_momS Fp U X eta -
         ns_dd eta * real_integral (real_interval[&0,X])
                       (\x. &2 * ns_pv U x eta * ns_peta U x eta -
                            &2 * x * ns_pv Fp x eta * ns_peta Fp x eta) +
         X * (&4 * (&1 / &2 + h) * eta * ns_pv Pi X eta - ns_dd eta * ns_peta Pi X eta)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN real_interval[&0,X] ==> vector[x;eta] IN (V:real^2->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN real_interval[&0,X]
        ==> ns_pX (Pi:real^2->real^1) x eta = ns_pv (Fp:real^2->real^1) x eta pow 2 /\
            ns_pX (partial_derivative 2 Pi) x eta =
            &2 * ns_pv Fp x eta * ns_peta Fp x eta`
  (LABEL_TAC "pw") THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THENL
     [ASM_MESON_TAC[];
      MATCH_MP_TAC NSMF_PI_MIXED THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. ns_pv (Fp:real^2->real^1) t eta) real_continuous_on real_interval[&0,X] /\
    (\t. ns_pv (U:real^2->real^1) t eta) real_continuous_on real_interval[&0,X] /\
    (\t. ns_peta (Fp:real^2->real^1) t eta) real_continuous_on real_interval[&0,X] /\
    (\t. ns_peta (U:real^2->real^1) t eta) real_continuous_on real_interval[&0,X]`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC NSMF_PV_CONT ORELSE MATCH_MP_TAC NSMF_PETA_CONT) THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. t * ns_profW h (U:real^2->real^1) t eta`;
    `\t. &1 - &2 * (&1 / &2 - h) * eta * ns_pv (U:real^2->real^1) t eta -
         ns_dd eta * ns_peta U t eta`;
    `\t. ns_pv (U:real^2->real^1) t eta`;
    `\t. ns_pX (U:real^2->real^1) t eta`;
    `&0`; `X:real`] NSMF_FTC_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NSMF_XW_DERIV THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real. t`; `\t:real. &1`;
    `\t. ns_pv (Pi:real^2->real^1) t eta`; `\t. ns_pX (Pi:real^2->real^1) t eta`;
    `&0`; `X:real`] NSMF_FTC_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real. t`; `\t:real. &1`;
    `\t. ns_peta (Pi:real^2->real^1) t eta`;
    `\t. ns_pX (partial_derivative 2 (Pi:real^2->real^1)) t eta`;
    `&0`; `X:real`] NSMF_FTC_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NSMF_PETA_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\x. ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) x eta`;
    `\x. (x * ns_profW h (U:real^2->real^1) x eta) * ns_pX U x eta +
         (&1 - &2 * (&1 / &2 - h) * eta * ns_pv U x eta - ns_dd eta * ns_peta U x eta) *
         ns_pv U x eta`;
    `\x. ns_pv (U:real^2->real^1) x eta`;
    `\x. ns_peta (U:real^2->real^1) x eta`;
    `\x. ns_pv (U:real^2->real^1) x eta pow 2 -
         ns_profE (Fp:real^2->real^1) x eta pow 2 / &2`;
    `\x. &2 * ns_pv (U:real^2->real^1) x eta * ns_peta U x eta -
         &2 * x * ns_pv (Fp:real^2->real^1) x eta * ns_peta Fp x eta`;
    `\x. x * ns_pX (Pi:real^2->real^1) x eta + &1 * ns_pv Pi x eta`;
    `\x. x * ns_pX (partial_derivative 2 (Pi:real^2->real^1)) x eta +
         &1 * ns_peta Pi x eta`;
    `--(&1)`; `&1 / &2 - h`; `--((&1 / &2 - h) * eta)`; `&4 * h * eta`;
    `--(ns_dd eta)`; `&4 * (&1 / &2 + h) * eta`; `--(ns_dd eta)`;
    `real_interval[&0,X]`] NSMF_INT_LIN7) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE];
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NSMF_CONT_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NSMF_CONT_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      REWRITE_TAC[ns_profE; real_div] THEN NSMF_CONT_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN NSMF_CONT_TAC;
      ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE];
      ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE];
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_profSn; ns_profHc] THEN
      USE_THEN "pw" (MP_TAC o C MATCH_MP (ASSUME `x IN real_interval[&0,X]`)) THEN
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
      SUBGOAL_THEN
       `ns_profE (Fp:real^2->real^1) x eta pow 2 = &2 * x * ns_pv Fp x eta pow 2`
      SUBST1_TAC THENL
       [MATCH_MP_TAC NSMF_PROFE_SQ THEN
        UNDISCH_TAC `x IN real_interval[&0,X]` THEN
        REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE)) THEN
  REWRITE_TAC[ns_momM; ns_momS] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma 4.3 (paper L1444): for profiles smooth on an open set V containing  *)
(* the strip 0 <= x <= X, abs(eta) < 1, with Fp > 0 and Pi_X = Fp^2 there,   *)
(* the integrated sources int_0^X H Sq and int_0^X Sn have the moment form   *)
(* (4.16) multiplied out by X H and X; the eta-derivatives of the moments    *)
(* appear as integrals of eta-partials.                                      *)
(* ------------------------------------------------------------------------- *)

let NS_LEMMA_4_3 = prove
 (`!h X eta (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) V.
    &0 < h /\ h < &1 / &2 /\ open V /\ &0 < X /\ abs eta < &1 /\
    {w:real^2 | &0 <= w$1 /\ w$1 <= X /\ abs(w$2) < &1} SUBSET V /\
    smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
    (!x e. &0 <= x /\ x <= X /\ abs e < &1 ==> &0 < ns_pv Fp x e /\ ns_pX Pi x e = ns_pv Fp x e pow 2)
    ==> real_integral (real_interval[&0,X]) (\x. ns_profH Fp x eta * ns_profSq h Fp U x eta) =
          --(X * ns_profW h U X eta * ns_profH Fp X eta) + (&1 - h) * ns_momI Fp X eta -
          (&1 / &2 - h) * eta * real_integral (real_interval[&0,X]) (\x. &2 * x * ns_peta Fp x eta) -
          ns_dd eta * real_integral (real_interval[&0,X])
                        (\x. ns_peta U x eta * ns_profH Fp x eta + ns_pv U x eta * &2 * x * ns_peta Fp x eta) +
          &2 * (h - (&1 / &2 - h)) * eta * ns_momJ Fp U X eta /\
        real_integral (real_interval[&0,X]) (\x. ns_profSn h U Pi x eta) =
          --(X * ns_profW h U X eta * ns_pv U X eta) +
          (&1 / &2 - h) * (ns_momM U X eta - eta * real_integral (real_interval[&0,X]) (\x. ns_peta U x eta)) +
          &4 * h * eta * ns_momS Fp U X eta -
          ns_dd eta * real_integral (real_interval[&0,X])
                        (\x. &2 * ns_pv U x eta * ns_peta U x eta - &2 * x * ns_pv Fp x eta * ns_peta Fp x eta) +
          X * (&4 * (&1 / &2 + h) * eta * ns_pv Pi X eta - ns_dd eta * ns_peta Pi X eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NSMF_STRIP_IN) THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSMF_SQ_INTEGRAL THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    MATCH_MP_TAC NSMF_SN_INTEGRAL THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

