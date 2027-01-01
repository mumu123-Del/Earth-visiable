(* ========================================================================= *)
(* Unit ns_t46_a4e: sub-unit (e) of the proof of Prop A.4 in ns_t46_l49r:    *)
(*   NS_T46L49R_CONE_C, the normalized cone on [xv, xc] (paper Section A.5   *)
(*   "Profile interpolation and exterior transition") and the amplitude      *)
(*   bound at xc ((A.17)).                                                   *)
(* Route: fix eta, y = log x, Xs = exp(yend - 1/2).  Beyond Xs, U = M = J =  *)
(* 0, so Wm = 1 and (MF_ODE) g = x^2 F Qm has g' = x F src with             *)
(* src = -l - h - D eta F_eta / F >= lam/2 before Xrel and >= 0 after.      *)
(* CONE_B gives g(Xs) > 0, hence Qm >= lam/6 on [xv, Xrel] (H decreasing),   *)
(* Qm >= lam / (6 e^2) on [Xrel, Xre]; on [Xre, xc] the renormalized         *)
(* angular identity gives Qm >= rho/(1-rho).  Nm is bounded by tail          *)
(* integrals of E^2 (S(oo) = 0, Pi(oo) = 0, the uniform rate l <= -h, and    *)
(* the rate lam for the eta-derivatives before X1 = exp(yrel - 1/2)).        *)
(* Fragments: f0 header; f1 generic tools; f2 the profile and its           *)
(* derivatives; f3 slope and source bounds; f4 moments beyond Xs; f5 the    *)
(* lower bounds of Qm; f6, f7 the bounds of Nm; f8 the assembly.           *)
(* Loaded units: ns_t46_a4a, ns_t46_a4tools, ns_t46_a4tools2 and ns_t46_a4d  *)
(* (CONE_B, used once, in NS_T46A4E_CONEB_P1), and ns_t46_a4b (MOMENTS,      *)
(* PRESSURE).                                                                *)
(* ========================================================================= *)

needs "src/ns_t46_l49r_base.ml";;
needs "src/ns_t46_a4a.ml";;
needs "src/ns_t46_a4tools.ml";;
needs "src/ns_t46_a4tools2.ml";;
needs "src/ns_t46_a4d.ml";;
needs "src/ns_t46_a4b.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f1: generic tools (derivative comparison, functions constant on *)
(* an interval, regime combinators, the shape constant of sigma and the     *)
(* bump, half-line integrals, limits at infinity).                          *)
(* ========================================================================= *)

(* (NS_T46A4D_PD1_REAL, SMOOTH1_DERIV, DERIV_LOCAL_CONST,                    *)
(* BOUNDED_COMPACT_SUPPORT, DIV_LE_DIV, FLATW_MONO, SIG_MONO, BUMP_DERIV,    *)
(* ABS_MUL_LE, DIFF_TAC and NS_T46A4C_HALF_SPLIT are used from the loaded    *)
(* units ns_t46_a4d.ml and ns_t46_a4tools2.ml.)                              *)
(* ------------------------------------------------------------------------- *)
(* The shape constant: sigma and the bump are differentiable everywhere,     *)
(* sigma' >= 0, and both derivatives are bounded by K (adapted from          *)
(* NS_T46A4D_SIG_DERIV, NS_T46A4D_BUMP_DERIV of ns_t46_a4d.ml).              *)
(* ------------------------------------------------------------------------- *)

let ns_a4e_K = new_definition
 `ns_a4e_K K <=>
    &1 <= K /\
    (!t. (ns_l49_sig has_real_derivative real_derivative ns_l49_sig t) (atreal t)) /\
    (!t. &0 <= real_derivative ns_l49_sig t /\ real_derivative ns_l49_sig t <= K) /\
    (!t. (ns_l49r_bump has_real_derivative real_derivative ns_l49r_bump t) (atreal t)) /\
    (!t. abs(real_derivative ns_l49r_bump t) <= K)`;;

let NS_T46A4E_SIG_DERIV = prove
 (`?sg. (!t. (ns_l49_sig has_real_derivative sg t) (atreal t)) /\
        (!t. &0 <= sg t) /\ (?K. &0 < K /\ !t. sg t <= K)`,
  MESON_TAC[NS_T46A4D_SIG_DERIV]);;

let NS_T46A4E_K_EXISTS = prove
 (`?K. ns_a4e_K K`,
  X_CHOOSE_THEN `sg:real->real` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `K1:real` STRIP_ASSUME_TAC)))
    NS_T46A4E_SIG_DERIV THEN
  X_CHOOSE_THEN `bd:real->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `K2:real` STRIP_ASSUME_TAC))
    NS_T46A4D_BUMP_DERIV THEN
  SUBGOAL_THEN `(!t. real_derivative ns_l49_sig t = (sg:real->real) t) /\
                (!t. real_derivative ns_l49r_bump t = (bd:real->real) t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_DERIVATIVE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `max (&1) (max K1 K2)` THEN ASM_REWRITE_TAC[ns_a4e_K] THEN
  REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `t:real` (ASSUME `!t. (sg:real->real) t <= K1`)) THEN REAL_ARITH_TAC;
    GEN_TAC THEN MP_TAC(SPEC `t:real` (ASSUME `!t. abs((bd:real->real) t) <= K2`)) THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Derivative tools.                                                         *)
(* ------------------------------------------------------------------------- *)

(* A function constant on [a,b] (a < b) has derivative 0 at every point of  *)
(* [a,b] where it is differentiable (one-sided at the end points).           *)
let NS_T46A4E_DERIV_CONST_ON = prove
 (`!g D a b c t. a < b /\ a <= t /\ t <= b /\ (!s. a <= s /\ s <= b ==> g s = c) /\
                 (g has_real_derivative D) (atreal t) ==> D = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_REAL_DERIVATIVE_UNIQUE_WITHIN THEN
  MAP_EVERY EXISTS_TAC [`g:real->real`; `real_interval[a,b]`; `t:real`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`real_interval[a,b]`; `t:real`] TRIVIAL_LIMIT_WITHIN_REALINTERVAL) THEN
    REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_REAL_INTERVAL; IN_SING] THEN
    ASM_CASES_TAC `t:real = a` THENL
     [DISCH_THEN(MP_TAC o SPEC `b:real`) THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o SPEC `a:real`) THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`\s:real. c:real`; `&1`] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_LT_01; IN_REAL_INTERVAL] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Comparison of increments by comparison of derivatives on [a,b] (the     *)
(* case kap = 1 of NS_T46A4C_COMP).                                          *)
let NS_T46A4E_DERIV_COMPARE = prove
 (`!f f' g g' a b.
     a <= b /\
     (!x. a <= x /\ x <= b
          ==> (f has_real_derivative f' x) (atreal x) /\
              (g has_real_derivative g' x) (atreal x) /\ f' x <= g' x)
     ==> f b - f a <= g b - g a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `f:real->real`; `g':real->real`; `f':real->real`; `&1`;
                 `a:real`; `b:real`] NS_T46A4C_COMP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_MUL_LID] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REAL_ARITH_TAC]);;

(* Monotonicity on [a,b] from the sign of the derivative.                   *)
let NS_T46A4E_DERIV_MONO = prove
 (`!f f' a b.
     a <= b /\
     (!x. a <= x /\ x <= b ==> (f has_real_derivative f' x) (atreal x) /\ &0 <= f' x)
     ==> f a <= f b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real. &0`; `\x:real. &0`; `f:real->real`; `f':real->real`;
                 `a:real`; `b:real`] NS_T46A4E_DERIV_COMPARE) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_CONST] THEN REAL_ARITH_TAC);;

let NS_T46A4E_DERIV_ANTI = prove
 (`!f f' a b.
     a <= b /\
     (!x. a <= x /\ x <= b ==> (f has_real_derivative f' x) (atreal x) /\ f' x <= &0)
     ==> f b <= f a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `f':real->real`; `\x:real. &0`; `\x:real. &0`;
                 `a:real`; `b:real`] NS_T46A4E_DERIV_COMPARE) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_CONST] THEN REAL_ARITH_TAC);;

(* Regime combinators: NS_T46A4T_EV_AND, NS_T46A4T_EV_MONO of ns_t46_a4tools.ml. *)

(* ------------------------------------------------------------------------- *)
(* Half-line integrals (NS_BP_HALFLINE_SPLIT, NS_BP_HALFLINE_EQ of           *)
(* ns_t46_asm.ml, renamed).                                                  *)
(* ------------------------------------------------------------------------- *)

let NS_T46A4E_HALFLINE_EQ = prove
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

(* A function integrable on [0, oo) is integrable on every [c, oo), c >= 0. *)
let NS_T46A4E_HALFLINE_SUB = prove
 (`!f:real->real c. &0 <= c /\ f real_integrable_on {x | &0 <= x}
                    ==> f real_integrable_on {x | c <= x}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN
  EXISTS_TAC `{x:real | &0 <= x}` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[is_realinterval; IN_ELIM_THM] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Limits at infinity: a function tending to 0 whose increments f(X) - f(X')  *)
(* (X' >= X) lie in [lo, hi] has f(X) in [lo, hi]; an eventually constant  *)
(* function tending to 0 vanishes.                                           *)
(* ------------------------------------------------------------------------- *)

let NS_T46A4E_LIM0_BOUNDS = prove
 (`!f:real->real X lo hi.
     (f ---> &0) at_posinfinity /\
     (!X'. X <= X' ==> lo <= f X - f X' /\ f X - f X' <= hi)
     ==> lo <= f X /\ f X <= hi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `((\X'. f X - f X') ---> f X - &0) at_posinfinity` MP_TAC THENL
   [MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC[REALLIM_CONST]; ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_LBOUND) THEN
    EXISTS_TAC `\X'. (f:real->real) X - f X'` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY; EVENTUALLY_AT_POSINFINITY] THEN
    EXISTS_TAC `X:real` THEN REWRITE_TAC[real_ge] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_UBOUND) THEN
    EXISTS_TAC `\X'. (f:real->real) X - f X'` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY; EVENTUALLY_AT_POSINFINITY] THEN
    EXISTS_TAC `X:real` THEN REWRITE_TAC[real_ge] THEN ASM_SIMP_TAC[]]);;

let NS_T46A4E_LIM0_CONST = prove
 (`!f:real->real X c. (f ---> &0) at_posinfinity /\ (!X'. X <= X' ==> f X' = c)
                      ==> c = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:real->real) X = c` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real->real`; `X:real`; `&0`; `&0`] NS_T46A4E_LIM0_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `X':real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `X':real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    UNDISCH_TAC `(f:real->real) X = c` THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f2: the profile beyond the pulse and its partial derivatives.   *)
(* For y <= ytail + 1 the terminal factor is 1, so E = A Sh bf with the     *)
(* angular bump factor bf = 1 + a1 B1 + a2 B2.  For the template maps:      *)
(* ns_profl FT = l0 + thd (f - 1/2) / Sh + (a1 B1' + a2 B2') / bf and        *)
(* F_eta / F = th f' / Sh + (a1' B1 + a2' B2) / bf, f' = -2 eta f^2.         *)
(* ========================================================================= *)

let ns_a4e_thd = new_definition
 `ns_a4e_thd Md lam y =
    --(real_derivative ns_l49_sig ((y - ns_l49r_yend Md lam) / &200) / &200)`;;

let ns_a4e_bf = new_definition
 `ns_a4e_bf Md lam (a1:real->real) (a2:real->real) y eta =
    &1 + a1 eta * ns_l49r_B1 Md lam y + a2 eta * ns_l49r_B2 Md lam y`;;

let ns_a4e_B1d = new_definition
 `ns_a4e_B1d Md lam y =
    real_derivative ns_l49r_bump ((y - (ns_l49r_yrel Md lam - &3)) / (&3 / &10) + &1 / &2) /
    (&3 / &10)`;;

let ns_a4e_B2d = new_definition
 `ns_a4e_B2d Md lam y =
    real_derivative ns_l49r_bump ((y - (ns_l49r_yrel Md lam - &1)) / (&3 / &10) + &1 / &2) /
    (&3 / &10)`;;

let NS_T46A4E_TH_DERIV = prove
 (`!K Md lam y. ns_a4e_K K
     ==> (ns_l49r_th Md lam has_real_derivative ns_a4e_thd Md lam y) (atreal y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_a4e_K] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_th Md lam = (\y. &1 - ns_l49_sig((y - ns_l49r_yend Md lam) / &200))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_th]; ALL_TAC] THEN
  NS_T46A4D_DIFF_TAC
    [ASSUME `!t. (ns_l49_sig has_real_derivative real_derivative ns_l49_sig t) (atreal t)`] THEN
  REWRITE_TAC[ns_a4e_thd] THEN REAL_ARITH_TAC);;

let NS_T46A4E_B_DERIV = prove
 (`!K Md lam y. ns_a4e_K K
     ==> (ns_l49r_B1 Md lam has_real_derivative ns_a4e_B1d Md lam y) (atreal y) /\
         (ns_l49r_B2 Md lam has_real_derivative ns_a4e_B2d Md lam y) (atreal y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_a4e_K] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_l49r_B1 Md lam =
    (\y. ns_l49r_bump((y - (ns_l49r_yrel Md lam - &3)) / (&3 / &10) + &1 / &2)) /\
    ns_l49r_B2 Md lam =
    (\y. ns_l49r_bump((y - (ns_l49r_yrel Md lam - &1)) / (&3 / &10) + &1 / &2))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_l49r_B1; ns_l49r_B2; ns_l49r_bumpc]; ALL_TAC] THEN
  CONJ_TAC THEN
  NS_T46A4D_DIFF_TAC
    [ASSUME `!t. (ns_l49r_bump has_real_derivative real_derivative ns_l49r_bump t) (atreal t)`] THEN
  REWRITE_TAC[ns_a4e_B1d; ns_a4e_B2d] THEN REAL_ARITH_TAC);;

(* The derivative of A is NS_T46A4T_ADERIV of ns_t46_a4tools.ml.            *)

let NS_T46A4E_ET_LOCAL = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) y eta.
     &0 < h /\ h < &1 /\ y <= ns_l49r_ytail Md lam h + &1
     ==> ns_l49r_Et Md Pstar lam h a1 a2 y eta =
         ns_l49r_A Md Pstar lam h y * ns_l49r_Sh Md lam y eta * ns_a4e_bf Md lam a1 a2 y eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_Et; ns_l49r_E0; ns_a4e_bf] THEN
  ASM_SIMP_TAC[NS_T46A4A_TM_VALUES] THEN REAL_ARITH_TAC);;

let NS_T46A4E_DERIV_EQ = prove
 (`!f a b net. (f has_real_derivative a) net /\ a = b ==> (f has_real_derivative b) net`,
  MESON_TAC[]);;

(* The y-derivative of the template E for y < ytail + 1.                     *)
let NS_T46A4E_ET_DY = prove
 (`!K Md Pstar lam h (a1:real->real) (a2:real->real) y eta.
     ns_a4e_K K /\ &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     y < ns_l49r_ytail Md lam h + &1
     ==> ((\y. ns_l49r_Et Md Pstar lam h a1 a2 y eta) has_real_derivative
          ns_l49r_A Md Pstar lam h y *
          ((ns_l49r_l0 Md lam h y - &1 / &2) * ns_l49r_Sh Md lam y eta *
           ns_a4e_bf Md lam a1 a2 y eta +
           ns_a4e_thd Md lam y * (ns_l49r_f eta - &1 / &2) * ns_a4e_bf Md lam a1 a2 y eta +
           ns_l49r_Sh Md lam y eta *
           (a1 eta * ns_a4e_B1d Md lam y + a2 eta * ns_a4e_B2d Md lam y))) (atreal y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  EXISTS_TAC `\y. ns_l49r_A Md Pstar lam h y *
                  (ns_l49r_th Md lam y * ns_l49r_f eta + (&1 - ns_l49r_th Md lam y) / &2) *
                  (&1 + a1 eta * ns_l49r_B1 Md lam y + a2 eta * ns_l49r_B2 Md lam y)` THEN
  EXISTS_TAC `ns_l49r_ytail Md lam h + &1 - y` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:real` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                  `a2:real->real`; `z:real`; `eta:real`] NS_T46A4E_ET_LOCAL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ns_l49r_Sh; ns_a4e_bf];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. (ns_l49r_A Md Pstar lam h has_real_derivative
          ns_l49r_A Md Pstar lam h y * (ns_l49r_l0 Md lam h y - &1 / &2)) (atreal y)) /\
    (!y. (ns_l49r_th Md lam has_real_derivative ns_a4e_thd Md lam y) (atreal y)) /\
    (!y. (ns_l49r_B1 Md lam has_real_derivative ns_a4e_B1d Md lam y) (atreal y)) /\
    (!y. (ns_l49r_B2 Md lam has_real_derivative ns_a4e_B2d Md lam y) (atreal y))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46A4T_ADERIV; NS_T46A4E_TH_DERIV; NS_T46A4E_B_DERIV]; ALL_TAC] THEN
  NS_T46A4D_DIFF_TAC
    [ASSUME `!y. (ns_l49r_A Md Pstar lam h has_real_derivative
                  ns_l49r_A Md Pstar lam h y * (ns_l49r_l0 Md lam h y - &1 / &2)) (atreal y)`;
     ASSUME `!y. (ns_l49r_th Md lam has_real_derivative ns_a4e_thd Md lam y) (atreal y)`;
     ASSUME `!y. (ns_l49r_B1 Md lam has_real_derivative ns_a4e_B1d Md lam y) (atreal y)`;
     ASSUME `!y. (ns_l49r_B2 Md lam has_real_derivative ns_a4e_B2d Md lam y) (atreal y)`] THEN
  REWRITE_TAC[ns_l49r_Sh; ns_a4e_bf] THEN CONV_TAC REAL_RING);;

(* The eta-derivative of the template E for y <= ytail + 1, at a point eta  *)
(* where the angular coefficients are differentiable.                        *)
let NS_T46A4E_ET_DETA = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) y eta D1 D2.
     &0 < h /\ h < &1 /\ y <= ns_l49r_ytail Md lam h + &1 /\
     (a1 has_real_derivative D1) (atreal eta) /\ (a2 has_real_derivative D2) (atreal eta)
     ==> ((\s. ns_l49r_Et Md Pstar lam h a1 a2 y s) has_real_derivative
          ns_l49r_A Md Pstar lam h y *
          (ns_l49r_th Md lam y * (--(&2 * eta) * ns_l49r_f eta pow 2) *
           ns_a4e_bf Md lam a1 a2 y eta +
           ns_l49r_Sh Md lam y eta * (D1 * ns_l49r_B1 Md lam y + D2 * ns_l49r_B2 Md lam y)))
         (atreal eta)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\s. ns_l49r_Et Md Pstar lam h a1 a2 y s) =
     (\s. ns_l49r_A Md Pstar lam h y *
          ((ns_l49r_th Md lam y * inv(&1 + s pow 2) + (&1 - ns_l49r_th Md lam y) / &2) *
           (&1 + a1 s * ns_l49r_B1 Md lam y + a2 s * ns_l49r_B2 Md lam y)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:real` THEN
    ASM_SIMP_TAC[NS_T46A4E_ET_LOCAL] THEN REWRITE_TAC[ns_l49r_Sh; ns_l49r_f; ns_a4e_bf] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
  MATCH_MP_TAC NS_T46A4E_DERIV_EQ THEN
  EXISTS_TAC `(ns_l49r_th Md lam y * inv(&1 + eta pow 2) + (&1 - ns_l49r_th Md lam y) / &2) *
              (D1 * ns_l49r_B1 Md lam y + D2 * ns_l49r_B2 Md lam y) +
              (ns_l49r_th Md lam y * (--(&2 * eta) * inv(&1 + eta pow 2) pow 2)) *
              (&1 + a1 eta * ns_l49r_B1 Md lam y + a2 eta * ns_l49r_B2 Md lam y)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[ns_l49r_Sh; ns_l49r_f; ns_a4e_bf] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN CONJ_TAC THENL
   [REAL_DIFF_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(&1 + eta pow 2 = &0)` MP_TAC THENL
     [MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
      [REAL_ARITH `D1 * b1 + D2 * b2 = &0 + (D1 * b1 + D2 * b2)`] THEN
    REPEAT(MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC) THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_ATREAL THEN ASM_REWRITE_TAC[]]);;

(* Bounds of the eta-shape and of the bump factor.                           *)
let NS_T46A4E_SH_BOUNDS = prove
 (`!Md lam y eta. abs eta <= &1
     ==> &1 / &2 <= ns_l49r_Sh Md lam y eta /\ ns_l49r_Sh Md lam y eta <= &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
  MP_TAC(SPEC `eta:real` NS_T46A4A_F_HALF) THEN
  MP_TAC NS_T46A4A_F THEN ASM_REWRITE_TAC[ns_l49r_Sh] THEN
  DISCH_THEN(MP_TAC o SPEC `eta:real` o CONJUNCT2) THEN
  SPEC_TAC(`ns_l49r_f eta`,`f:real`) THEN SPEC_TAC(`ns_l49r_th Md lam y`,`t:real`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= t * (f - &1 / &2) ==> &1 / &2 <= t * f + (&1 - t) / &2`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `t * f <= t * &1 /\ t <= &1 ==> t * f + (&1 - t) / &2 <= &1`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

let NS_T46A4E_BF_BOUNDS = prove
 (`!Md lam (a1:real->real) (a2:real->real) y eta d.
     &0 < lam /\ lam < &1 / &1000 /\ abs(a1 eta) <= d /\ abs(a2 eta) <= d
     ==> &1 - d <= ns_a4e_bf Md lam a1 a2 y eta /\ ns_a4e_bf Md lam a1 a2 y eta <= &1 + d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4A_BUMPS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `y:real` (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
                       ASSUME_TAC(SPEC `y:real` (CONJUNCT1(CONJUNCT2 th)))) THEN
  STRIP_TAC THEN REWRITE_TAC[ns_a4e_bf] THEN
  ASM_CASES_TAC `ns_l49r_B1 Md lam y = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN
    MATCH_MP_TAC(REAL_ARITH `abs(x) <= d ==> &1 - d <= &1 + x /\ &1 + x <= &1 + d`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `ns_l49r_B2 Md lam y = &0` SUBST1_TAC THENL
     [UNDISCH_TAC `~(ns_l49r_B1 Md lam y = &0) ==> ns_l49r_B2 Md lam y = &0` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN
    MATCH_MP_TAC(REAL_ARITH `abs(x) <= d ==> &1 - d <= &1 + x /\ &1 + x <= &1 + d`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46A4E_A_POS = prove
 (`!Md Pstar lam h y. &0 < Pstar ==> &0 < ns_l49r_A Md Pstar lam h y`,
  SIMP_TAC[ns_l49r_A; REAL_LT_MUL; REAL_EXP_POS_LT]);;

(* The x-derivative of a map of the form E(log x, eta) / sqrt(2 x).           *)
let NS_T46A4E_FMAP_DX = prove
 (`!(E:real->real->real) E' x eta.
     &0 < x /\ ((\y. E y eta) has_real_derivative E') (atreal (log x))
     ==> ((\t. E (log t) eta / sqrt(&2 * t)) has_real_derivative
          (E' - E (log x) eta / &2) / (x * sqrt(&2 * x))) (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\t. (E:real->real->real) (log t) eta) has_real_derivative E' * inv x)
                (atreal x)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`log`; `(\y. (E:real->real->real) y eta)`; `inv x`; `E':real`; `x:real`]
                  REAL_DIFF_CHAIN_ATREAL) THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_LOG; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t. sqrt(&2 * t)) has_real_derivative inv(&2 * sqrt(&2 * x)) * &2)
                (atreal x)` ASSUME_TAC THENL
   [REAL_DIFF_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * x) /\ sqrt(&2 * x) pow 2 = &2 * x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
                    MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. (E:real->real->real) (log t) eta`; `E' * inv x`; `\t. sqrt(&2 * t)`;
                 `inv(&2 * sqrt(&2 * x)) * &2`; `x:real`] HAS_REAL_DERIVATIVE_DIV_ATREAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ABBREV_TAC `s = sqrt(&2 * x)` THEN ABBREV_TAC `Ex = (E:real->real->real) (log x) eta` THEN
  UNDISCH_TAC `&0 < x` THEN UNDISCH_TAC `&0 < s` THEN UNDISCH_TAC `s pow 2 = &2 * x` THEN
  CONV_TAC REAL_FIELD);;

(* The open strip of the template maps and the membership of a point.        *)
let NS_T46A4E_STRIP_IN = prove
 (`!e x eta. &0 < x /\ abs eta < &1 + e
             ==> vector[x; eta] IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`,
  SIMP_TAC[IN_ELIM_THM; VECTOR_2]);;

(* The X-partial of the template map FT for log x < ytail + 1.                *)
let NS_T46A4E_FT_PX = prove
 (`!K Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta.
     ns_a4e_K K /\ &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     ns_l49r_ampreg e Amp c1 c2 a1 a2 /\ &0 < x /\ log x < ns_l49r_ytail Md lam h + &1 /\
     abs eta < &1 + e
     ==> ns_pX (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
         (ns_l49r_A Md Pstar lam h (log x) *
          ((ns_l49r_l0 Md lam h (log x) - &1 / &2) * ns_l49r_Sh Md lam (log x) eta *
           ns_a4e_bf Md lam a1 a2 (log x) eta +
           ns_a4e_thd Md lam (log x) * (ns_l49r_f eta - &1 / &2) *
           ns_a4e_bf Md lam a1 a2 (log x) eta +
           ns_l49r_Sh Md lam (log x) eta *
           (a1 eta * ns_a4e_B1d Md lam (log x) + a2 eta * ns_a4e_B2d Md lam (log x))) -
          ns_l49r_Et Md Pstar lam h a1 a2 (log x) eta / &2) / (x * sqrt(&2 * x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t eta`; `x:real`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
    ASM_SIMP_TAC[NS_T46A4A_OPEN_STRIPS; NS_T46A4E_STRIP_IN] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                  `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`; `e:real`]
                 NS_T46A4A_FTUT_SMOOTH) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC
   [`\t. ns_l49r_Et Md Pstar lam h a1 a2 (log t) eta / sqrt(&2 * t)`; `x:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC[ns_l49r_FT] THEN
    SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46A4A_FMAP];
    MATCH_MP_TAC NS_T46A4E_FMAP_DX THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46A4E_ET_DY THEN ASM_MESON_TAC[]]);;

(* The slope l = ns_profl of the template map for log x < ytail + 1.         *)
let NS_T46A4E_FT_PROFL = prove
 (`!K Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta.
     ns_a4e_K K /\ &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\
     &2 * h < lam /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\ &0 < x /\
     log x < ns_l49r_ytail Md lam h + &1 /\ abs eta <= &1
     ==> ns_profl (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
         ns_l49r_l0 Md lam h (log x) +
         ns_a4e_thd Md lam (log x) * (ns_l49r_f eta - &1 / &2) / ns_l49r_Sh Md lam (log x) eta +
         (a1 eta * ns_a4e_B1d Md lam (log x) + a2 eta * ns_a4e_B2d Md lam (log x)) /
         ns_a4e_bf Md lam a1 a2 (log x) eta`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e /\ abs((a1:real->real) eta) <= &1 / &2 /\ abs((a2:real->real) eta) <= &1 / &2`
  STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `ns_l49r_ampreg e Amp c1 c2 a1 a2` THEN REWRITE_TAC[ns_l49r_ampreg] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_profl] THEN
  MP_TAC(SPECL [`K:real`; `Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`; `e:real`;
                `x:real`; `eta:real`] NS_T46A4E_FT_PX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ns_l49r_FT] THEN ASM_SIMP_TAC[NS_T46A4A_FMAP] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`; `log x`; `eta:real`] NS_T46A4E_ET_LOCAL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `log x`; `eta:real`] NS_T46A4E_SH_BOUNDS) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `a1:real->real`; `a2:real->real`; `log x`; `eta:real`;
                `&1 / &2`] NS_T46A4E_BF_BOUNDS) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `log x`] NS_T46A4E_A_POS) THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * x)` MP_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`sqrt(&2 * x)`,`s:real`) THEN
  SPEC_TAC(`ns_l49r_A Md Pstar lam h (log x)`,`A:real`) THEN
  SPEC_TAC(`ns_l49r_Sh Md lam (log x) eta`,`S:real`) THEN
  SPEC_TAC(`ns_a4e_bf Md lam a1 a2 (log x) eta`,`B:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(A = &0) /\ ~(S = &0) /\ ~(B = &0) /\ ~(s = &0) /\ ~(x = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

(* The eta-partial ratio F_eta / F of the template map for log x <= ytail+1. *)
let NS_T46A4E_FT_PETA = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta D1 D2.
     &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     ns_l49r_ampreg e Amp c1 c2 a1 a2 /\ &0 < x /\
     log x <= ns_l49r_ytail Md lam h + &1 /\ abs eta <= &1 /\
     (a1 has_real_derivative D1) (atreal eta) /\ (a2 has_real_derivative D2) (atreal eta)
     ==> ns_peta (ns_l49r_FT Md Pstar lam h a1 a2) x eta /
         ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
         ns_l49r_th Md lam (log x) * (--(&2 * eta) * ns_l49r_f eta pow 2) /
         ns_l49r_Sh Md lam (log x) eta +
         (D1 * ns_l49r_B1 Md lam (log x) + D2 * ns_l49r_B2 Md lam (log x)) /
         ns_a4e_bf Md lam a1 a2 (log x) eta`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e /\ abs((a1:real->real) eta) <= &1 / &2 /\ abs((a2:real->real) eta) <= &1 / &2`
  STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `ns_l49r_ampreg e Amp c1 c2 a1 a2` THEN REWRITE_TAC[ns_l49r_ampreg] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_peta (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
    (ns_l49r_A Md Pstar lam h (log x) *
     (ns_l49r_th Md lam (log x) * (--(&2 * eta) * ns_l49r_f eta pow 2) *
      ns_a4e_bf Md lam a1 a2 (log x) eta +
      ns_l49r_Sh Md lam (log x) eta *
      (D1 * ns_l49r_B1 Md lam (log x) + D2 * ns_l49r_B2 Md lam (log x)))) *
    inv(sqrt(&2 * x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\s. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) x s`; `eta:real`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN
      EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
      ASM_SIMP_TAC[NS_T46A4A_OPEN_STRIPS; NS_T46A4E_STRIP_IN;
                   REAL_ARITH `abs eta <= &1 /\ &0 < e ==> abs eta < &1 + e`] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                    `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                    `e:real`] NS_T46A4A_FTUT_SMOOTH) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(\s. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) x s) =
                  (\s. ns_l49r_Et Md Pstar lam h a1 a2 (log x) s * inv(sqrt(&2 * x)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_l49r_FT] THEN GEN_TAC THEN
      ASM_SIMP_TAC[NS_T46A4A_FMAP; real_div];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_ATREAL THEN
    MATCH_MP_TAC NS_T46A4E_ET_DETA THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_FT] THEN ASM_SIMP_TAC[NS_T46A4A_FMAP] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`; `log x`; `eta:real`] NS_T46A4E_ET_LOCAL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `log x`; `eta:real`] NS_T46A4E_SH_BOUNDS) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `a1:real->real`; `a2:real->real`; `log x`; `eta:real`;
                `&1 / &2`] NS_T46A4E_BF_BOUNDS) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `log x`] NS_T46A4E_A_POS) THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * x)` MP_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`sqrt(&2 * x)`,`s:real`) THEN
  SPEC_TAC(`ns_l49r_A Md Pstar lam h (log x)`,`A:real`) THEN
  SPEC_TAC(`ns_l49r_Sh Md lam (log x) eta`,`S:real`) THEN
  SPEC_TAC(`ns_a4e_bf Md lam a1 a2 (log x) eta`,`B:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(A = &0) /\ ~(S = &0) /\ ~(B = &0) /\ ~(s = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

(* ========================================================================= *)
(* Fragment f3: the slope l0, the log-amplitude LA, the amplitude A, and the *)
(* bounds of the slope l and of the source of the Qm equation beyond the    *)
(* pulse.                                                                    *)
(* ========================================================================= *)

let NS_T46A4E_SIGD_ZERO = prove
 (`!K t. ns_a4e_K K /\ (t < &0 \/ &1 < t) ==> real_derivative ns_l49_sig t = &0`,
  REWRITE_TAC[ns_a4e_K] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46A4D_DERIV_LOCAL_CONST THENL
   [MAP_EVERY EXISTS_TAC [`ns_l49_sig`; `t - &1`; `&0`; `&0`; `t:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4A_SIG0 THEN ASM_REAL_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`ns_l49_sig`; `&1`; `t + &1`; `&1`; `t:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4A_SIG1 THEN ASM_REAL_ARITH_TAC]);;

let NS_T46A4E_BUMPD_ZERO = prove
 (`!K t. ns_a4e_K K /\ (t < &0 \/ &1 < t) ==> real_derivative ns_l49r_bump t = &0`,
  REWRITE_TAC[ns_a4e_K] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46A4D_DERIV_LOCAL_CONST THENL
   [MAP_EVERY EXISTS_TAC [`ns_l49r_bump`; `t - &1`; `&0`; `&0`; `t:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1(SPEC_ALL(CONJUNCT2 NS_T46A4A_BUMP))) THEN
    ASM_REAL_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`ns_l49r_bump`; `&1`; `t + &1`; `&0`; `t:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1(SPEC_ALL(CONJUNCT2 NS_T46A4A_BUMP))) THEN
    ASM_REAL_ARITH_TAC]);;

(* The values and bounds of the base slope l0.                               *)
let NS_T46A4E_L0_RANGE = prove
 (`!Md lam h y.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
     ==> -- &1 <= ns_l49r_l0 Md lam h y /\ ns_l49r_l0 Md lam h y <= &3 / &5 /\
         (&1 <= y ==> ns_l49r_l0 Md lam h y <= &0) /\
         (ns_l49r_Td Md + &2 <= y ==> ns_l49r_l0 Md lam h y <= --h) /\
         (ns_l49r_Td Md + &2 <= y /\ y <= ns_l49r_yrel Md lam
          ==> ns_l49r_l0 Md lam h y = --lam) /\
         (ns_l49r_yrel Md lam + &1 <= y /\ y <= ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h
          ==> ns_l49r_l0 Md lam h y = -- &1) /\
         (ns_l49r_yre Md lam h <= y ==> ns_l49r_l0 Md lam h y = --h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_L0_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= log(inv lam) /\ &0 < ns_l49r_yrel Md lam - (ns_l49r_Td Md + &2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_l49r_yrel; ns_l49r_yend; ns_l49r_yps] THEN
    MP_TAC(SPEC `lam:real` REAL_LT_INV) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`&13`; `lam:real`] REAL_LT_DIV) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `s0 = ns_l49_sig y` THEN
  ABBREV_TAC `s1 = ns_l49_sig(y - (ns_l49r_Td Md + &1))` THEN
  ABBREV_TAC `s2 = ns_l49_sig(y - ns_l49r_yrel Md lam)` THEN
  ABBREV_TAC `s3 = ns_l49_sig(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h))` THEN
  SUBGOAL_THEN `ns_l49r_l0 Md lam h y =
                &3 / &5 * (&1 - s0) - lam * s1 - (&1 - lam) * s2 + (&1 - h) * s3`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[ns_l49r_l0]; ALL_TAC] THEN
  SUBGOAL_THEN `(&0 <= s0 /\ s0 <= &1) /\ (&0 <= s1 /\ s1 <= &1) /\
                (&0 <= s2 /\ s2 <= &1) /\ (&0 <= s3 /\ s3 <= &1)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s0"; "s1"; "s2"; "s3"] THEN REWRITE_TAC[NS_T46A4A_SIG_BASIC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lam * (&1 - s1) /\ &0 <= (&1 - lam) * (&1 - s2) /\
                &0 <= (&1 - h) * s3 /\ &0 <= (&1 - h) * (&1 - s3) /\
                &0 <= (&1 - lam) * s2 /\ &0 <= lam * s1` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 <= y ==> s0 = &1) /\ (ns_l49r_Td Md + &2 <= y ==> s1 = &1) /\
                (y <= ns_l49r_yrel Md lam ==> s2 = &0) /\
                (ns_l49r_yrel Md lam + &1 <= y ==> s2 = &1) /\
                (y <= ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h ==> s3 = &0) /\
                (ns_l49r_yre Md lam h <= y ==> s3 = &1)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s0"; "s1"; "s2"; "s3"] THEN REPEAT CONJ_TAC THEN
    DISCH_TAC THEN
    (MATCH_MP_TAC NS_T46A4A_SIG1 ORELSE MATCH_MP_TAC NS_T46A4A_SIG0) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_Td Md + &2 <= ns_l49r_yrel Md lam /\ &1 <= ns_l49r_Td Md + &2`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_CASES_TAC `y <= ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h` THENL
     [SUBGOAL_THEN `s3 = &0` SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `s0 = &1 /\ s1 = &1 /\ s2 = &1` STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]];
    DISCH_TAC THEN
    SUBGOAL_THEN `s0 = &1` SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `y <= ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h` THENL
     [SUBGOAL_THEN `s3 = &0` SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `s1 = &1 /\ s2 = &1` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]];
    DISCH_TAC THEN
    SUBGOAL_THEN `s0 = &1 /\ s1 = &1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `ns_l49r_yrel Md lam + &1 <= y` THENL
     [SUBGOAL_THEN `s2 = &1` SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `s3 = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]];
    STRIP_TAC THEN
    SUBGOAL_THEN `s0 = &1 /\ s1 = &1 /\ s2 = &0 /\ s3 = &0` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    STRIP_TAC THEN
    SUBGOAL_THEN `s0 = &1 /\ s1 = &1 /\ s2 = &1 /\ s3 = &0` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `s0 = &1 /\ s1 = &1 /\ s2 = &1 /\ s3 = &1` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]]);;

let NS_T46A4E_EXP_NLOG = prove
 (`!n u. &0 < u ==> exp(--(&n * log(inv u))) = u pow n`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LOG_INV; REAL_MUL_RNEG; REAL_NEG_NEG; REAL_EXP_N; EXP_LOG]);;

(* The log-amplitude LA: LA(y) <= y/10, LA decreases at rate >= 1/2 beyond 1. *)
let NS_T46A4E_LA_FACTS = prove
 (`!Md lam h. &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
     ==> (!y. &0 <= y ==> ns_l49r_LA Md lam h y <= y / &10) /\
         (!y1 y2. &1 <= y1 /\ y1 <= y2
                  ==> ns_l49r_LA Md lam h y2 <= ns_l49r_LA Md lam h y1 - (y2 - y1) / &2) /\
         (!y. &0 <= y ==> ns_l49r_LA Md lam h y <= &1 / &10)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. (ns_l49r_LA Md lam h has_real_derivative ns_l49r_l0 Md lam h y - &1 / &2)
                    (atreal y)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46A4A_LA_DERIV]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. &0 <= y ==> ns_l49r_LA Md lam h y <= y / &10` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ns_l49r_LA Md lam h`; `\y. ns_l49r_l0 Md lam h y - &1 / &2`;
                   `\y:real. y / &10`; `\y:real. &1 / &10`; `&0`; `y:real`]
                  NS_T46A4E_DERIV_COMPARE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `z:real` THEN STRIP_TAC THEN BETA_TAC THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REAL_DIFF_TAC THEN REAL_ARITH_TAC;
        MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `z:real`] NS_T46A4E_L0_RANGE) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      SUBGOAL_THEN `ns_l49r_LA Md lam h (&0) = &0` (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[ns_l49r_LA; REAL_LE_REFL; REAL_INTEGRAL_REFL]; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y1 y2. &1 <= y1 /\ y1 <= y2
                        ==> ns_l49r_LA Md lam h y2 <= ns_l49r_LA Md lam h y1 - (y2 - y1) / &2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ns_l49r_LA Md lam h`; `\y. ns_l49r_l0 Md lam h y - &1 / &2`;
                   `\y:real. --(y / &2)`; `\y:real. --(&1 / &2)`; `y1:real`; `y2:real`]
                  NS_T46A4E_DERIV_COMPARE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `z:real` THEN STRIP_TAC THEN BETA_TAC THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REAL_DIFF_TAC THEN REAL_ARITH_TAC;
        MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `z:real`] NS_T46A4E_L0_RANGE) THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `y <= &1` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th ->
      not (is_imp (snd(strip_forall(concl th))) &&
           is_conj (lhand(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`&1`; `y:real`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN
    REWRITE_TAC[REAL_POS; REAL_LE_REFL] THEN ASM_REAL_ARITH_TAC]);;

(* The amplitude A: monotone beyond 1; its size at yend and at yre.          *)
let NS_T46A4E_A_EST = prove
 (`!Md Pstar lam h.
     &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
     ==> (!y1 y2. &1 <= y1 /\ y1 <= y2
                  ==> ns_l49r_A Md Pstar lam h y2 <= ns_l49r_A Md Pstar lam h y1) /\
         ns_l49r_A Md Pstar lam h (ns_l49r_yend Md lam) <=
         Pstar * exp((ns_l49r_Td Md + &2) / &10) * lam pow 30 /\
         ns_l49r_A Md Pstar lam h (ns_l49r_yre Md lam h) <= Pstar * exp(&1 / &10) * h pow 6`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4E_LA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_l49r_A] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`y1:real`; `y2:real`]) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `ns_l49r_Td Md + &2`;
                  `ns_l49r_yend Md lam`; `--lam`] NS_T46A4A_LA_AFFINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`&13`; `lam:real`] REAL_LT_DIV) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4E_L0_RANGE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))))) THEN
      ASM_REAL_ARITH_TAC;
      DISCH_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `exp((ns_l49r_Td Md + &2) / &10) * lam pow 30 =
                  exp((ns_l49r_Td Md + &2) / &10 + --(&30 * log(inv lam)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_EXP_ADD; NS_T46A4E_EXP_NLOG]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ns_l49r_Td Md + &2` o check (fun th ->
      not (is_imp (snd(strip_forall(concl th))) &&
           is_conj (lhand(snd(strip_forall(concl th))))) &&
      can (find_term (fun t -> t = `&10`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `&0 <= lam * (ns_l49r_yend Md lam - (ns_l49r_Td Md + &2))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      MP_TAC(SPECL [`&13`; `lam:real`] REAL_LT_DIV) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_l49r_Tw lam = &60 * log(inv lam)` ASSUME_TAC THENL
     [REWRITE_TAC[ns_l49r_Tw]; ALL_TAC] THEN
    MP_TAC(SPECL [`&13`; `lam:real`] REAL_LT_DIV) THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `ns_l49r_yrel Md lam + &1`;
                  `ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h`; `-- &1`] NS_T46A4A_LA_AFFINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4E_L0_RANGE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))))) THEN
      ASM_REAL_ARITH_TAC;
      DISCH_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `exp(&1 / &10) * h pow 6 = exp(&1 / &10 + --(&6 * log(inv h)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_EXP_ADD; NS_T46A4E_EXP_NLOG]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `&0 < ns_l49r_yrel Md lam` ASSUME_TAC THENL
     [REWRITE_TAC[ns_l49r_yrel; ns_l49r_yend] THEN
      MP_TAC(SPECL [`&13`; `lam:real`] REAL_LT_DIV) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h`;
                                  `ns_l49r_yre Md lam h`] o check (fun th ->
      is_imp (snd(strip_forall(concl th))) &&
      is_conj (lhand(snd(strip_forall(concl th)))))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ns_l49r_yrel Md lam + &1` o check (fun th ->
      not (is_imp (snd(strip_forall(concl th))) &&
           is_conj (lhand(snd(strip_forall(concl th))))) &&
      can (find_term (fun t -> t = `&1 / &10`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `ns_l49r_Tl h = &4 * log(inv h)` ASSUME_TAC THENL
     [REWRITE_TAC[ns_l49r_Tl]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

(* Real-arithmetic core of the slope and source bounds: l = l0 + Tq + Bq    *)
(* with Tq = td (fv - 1/2) / S in [-K/200, 0], |Bq| <= 14 K d; the eta-ratio  *)
(* r = Rq + Cq with eta Rq <= 0 (the c_eta term), |Rq| <= 2, |Cq| <= 3 d.  *)
let NS_T46A4E_SLOPE_ALG = prove
 (`!h K d l0 td fv S th b1 b2 p1 p2 A1 A2 D1 D2 B eta.
     &0 < h /\ h < &1 / &2 /\ &1 <= K /\ &0 <= d /\ d <= &1 / &4 /\ abs eta <= &1 /\
     --(K / &200) <= td /\ td <= &0 /\ &1 / &2 <= fv /\ fv <= &1 /\
     &1 / &2 <= S /\ S <= &1 /\ &0 <= th /\ th <= &1 /\ th * fv <= S /\
     &0 <= b1 /\ b1 <= &1 /\ &0 <= b2 /\ b2 <= &1 /\
     abs p1 <= &10 / &3 * K /\ abs p2 <= &10 / &3 * K /\
     abs A1 <= d /\ abs A2 <= d /\ abs D1 <= d /\ abs D2 <= d /\ &1 - d <= B
     ==> l0 + td * (fv - &1 / &2) / S + (A1 * p1 + A2 * p2) / B <= l0 + &14 * K * d /\
         l0 - K / &100 - &14 * K * d <= l0 + td * (fv - &1 / &2) / S + (A1 * p1 + A2 * p2) / B /\
         --l0 - h - &16 * K * d <=
         --(l0 + td * (fv - &1 / &2) / S + (A1 * p1 + A2 * p2) / B) - h -
         (&1 / &2 - h) * eta *
         (th * (--(&2 * eta) * fv pow 2) / S + (D1 * b1 + D2 * b2) / B) /\
         abs(th * (--(&2 * eta) * fv pow 2) / S + (D1 * b1 + D2 * b2) / B) <= &2 + &3 * d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < S /\ &3 / &4 <= B /\ &0 < B` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `--(K / &200) <= td * (fv - &1 / &2) / S /\ td * (fv - &1 / &2) / S <= &0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= --td * (fv - &1 / &2) /\ --td * (fv - &1 / &2) <= K / &400`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `x <= (K / &200) * (&1 / &2) ==> x <= K / &400`) THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `td * (fv - &1 / &2) / S = --((--td * (fv - &1 / &2)) / S)` SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (--td * (fv - &1 / &2)) / S /\ (--td * (fv - &1 / &2)) / S <= K / &200`
    MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K / &400` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `(K / &200) * (&1 / &2) <= (K / &200) * S ==> K / &400 <= K / &200 * S`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((A1 * p1 + A2 * p2) / B) <= &14 * K * d` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(A1 * p1 + A2 * p2) <= &20 / &3 * K * d` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `abs(x:real) <= &10 / &3 * K * d /\ abs(y:real) <= &10 / &3 * K * d
                               ==> abs(x + y) <= &20 / &3 * K * d`) THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN
      ONCE_REWRITE_TAC[REAL_ARITH `&10 / &3 * K * d = d * (&10 / &3 * K)`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_DIV] THEN
    SUBGOAL_THEN `abs B = B` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&20 / &3 * K * d` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= K * d` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&3 / &4 <= B` THEN
    SPEC_TAC(`K * d`,`kd:real`) THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= kd /\ &0 <= kd * (B - &3 / &4) ==>
                             &20 / &3 * kd <= (&14 * kd) * B`) THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `eta * (th * (--(&2 * eta) * fv pow 2) / S) <= &0 /\
                abs(th * (--(&2 * eta) * fv pow 2) / S) <= &2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `th * (--(&2 * eta) * fv pow 2) / S = --(&2 * (eta * (((th * fv) / S) * fv)))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < S` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (th * fv) / S /\ (th * fv) / S <= &1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    UNDISCH_TAC `&0 <= (th * fv) / S` THEN UNDISCH_TAC `(th * fv) / S <= &1` THEN
    SPEC_TAC(`(th * fv) / S`,`q:real`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= q * fv /\ abs(q * fv) <= &1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= &1 * &1 ==> x <= &1`) THEN
      MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `eta * --(&2 * (eta * x)) = --(&2 * ((eta * eta) * x))`] THEN
      REWRITE_TAC[REAL_NEG_LE0] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[REAL_LE_SQUARE];
      MATCH_MP_TAC(REAL_ARITH `abs(x) <= &1 * &1 ==> abs(--(&2 * x)) <= &2`) THEN
      MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((D1 * b1 + D2 * b2) / B) <= &3 * d` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_DIV] THEN
    SUBGOAL_THEN `abs B = B` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * d` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `abs x <= d /\ abs y <= d ==> abs(x + y) <= &2 * d`) THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= d /\ &0 <= d * (B - &3 / &4)
                               ==> &2 * d <= (&3 * d) * B`) THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `Tq = td * (fv - &1 / &2) / S` THEN
  ABBREV_TAC `Bq = (A1 * p1 + A2 * p2) / B` THEN
  ABBREV_TAC `Rq = th * (--(&2 * eta) * fv pow 2) / S` THEN
  ABBREV_TAC `Cq = (D1 * b1 + D2 * b2) / B` THEN
  SUBGOAL_THEN `(&1 / &2 - h) * eta * (Rq + Cq) =
                (&1 / &2 - h) * (eta * Rq) + (&1 / &2 - h) * (eta * Cq)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 / &2 - h) * (eta * Rq) <= &0` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= a * --x ==> a * x <= &0`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&1 / &2 - h) * (eta * Cq)) <= &3 / &2 * d` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &1 / &2 * &1 * &3 * d ==> x <= &3 / &2 * d`) THEN
    MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K * d` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `d <= K * d` MP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= (K - &1) * d ==> d <= K * d`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `abs Bq <= &14 * K * d` THEN UNDISCH_TAC `abs Cq <= &3 * d` THEN
  UNDISCH_TAC `abs Rq <= &2` THEN UNDISCH_TAC `--(K / &200) <= Tq` THEN
  UNDISCH_TAC `Tq <= &0` THEN UNDISCH_TAC `(&1 / &2 - h) * (eta * Rq) <= &0` THEN
  UNDISCH_TAC `abs((&1 / &2 - h) * (eta * Cq)) <= &3 / &2 * d` THEN UNDISCH_TAC `&1 <= K` THEN
  SPEC_TAC(`(&1 / &2 - h) * (eta * Cq)`,`v:real`) THEN
  SPEC_TAC(`(&1 / &2 - h) * (eta * Rq)`,`u:real`) THEN
  SPEC_TAC(`K * d`,`kd:real`) THEN REPEAT GEN_TAC THEN REAL_ARITH_TAC);;

(* The slope l and the source of the Qm equation for the template beyond   *)
(* the pulse (log x >= yend - 1/2), at a point eta where the angular        *)
(* coefficients are differentiable and small (|a_i|, |a_i'| <= d).          *)
let NS_T46A4E_SLOPE_SRC = prove
 (`!K Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta d D1 D2.
     ns_a4e_K K /\ &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\
     &2 * h < lam /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\ &0 < x /\
     ns_l49r_yend Md lam - &1 / &2 <= log x /\ log x < ns_l49r_ytail Md lam h + &1 /\
     abs eta <= &1 /\ &0 <= d /\ d <= &1 / &4 /\ abs(a1 eta) <= d /\ abs(a2 eta) <= d /\
     (a1 has_real_derivative D1) (atreal eta) /\ (a2 has_real_derivative D2) (atreal eta) /\
     abs D1 <= d /\ abs D2 <= d
     ==> (log x <= ns_l49r_yrel Md lam
          ==> ns_profl (ns_l49r_FT Md Pstar lam h a1 a2) x eta <= --lam + &14 * K * d /\
              lam - h - &16 * K * d <=
              --(ns_profl (ns_l49r_FT Md Pstar lam h a1 a2) x eta) - h -
              (&1 / &2 - h) * eta *
              (ns_peta (ns_l49r_FT Md Pstar lam h a1 a2) x eta /
               ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) x eta)) /\
         (ns_l49r_yrel Md lam <= log x
          ==> ns_profl (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
              ns_l49r_l0 Md lam h (log x) /\
              ns_peta (ns_l49r_FT Md Pstar lam h a1 a2) x eta /
              ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) x eta = &0) /\
         ns_l49r_l0 Md lam h (log x) - K / &100 - &14 * K * d <=
         ns_profl (ns_l49r_FT Md Pstar lam h a1 a2) x eta /\
         abs(ns_peta (ns_l49r_FT Md Pstar lam h a1 a2) x eta /
             ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) x eta) <= &2 + &3 * d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`K:real`; `Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`; `e:real`;
                `x:real`; `eta:real`] NS_T46A4E_FT_PROFL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`; `e:real`;
                `x:real`; `eta:real`; `D1:real`; `D2:real`] NS_T46A4E_FT_PETA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  UNDISCH_TAC `ns_a4e_K K` THEN REWRITE_TAC[ns_a4e_K] THEN STRIP_TAC THEN
  ABBREV_TAC `y = log x` THEN
  SUBGOAL_THEN `ns_l49r_Td Md + &2 <= y` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&13`; `lam:real`] REAL_LT_DIV) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`; `eta:real`] NS_T46A4E_SH_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `a1:real->real`; `a2:real->real`; `y:real`; `eta:real`;
                `d:real`] NS_T46A4E_BF_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  STRIP_ASSUME_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
  MP_TAC(SPEC `eta:real` NS_T46A4A_F_HALF) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(MP (SPECL [`Md:real`; `lam:real`] NS_T46A4A_BUMPS)
            (CONJ (ASSUME `&0 < lam`) (ASSUME `lam < &1 / &1000`))) THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(SPEC `y:real` (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
                       ASSUME_TAC(SPEC `y:real` (CONJUNCT1 th))) THEN
  SUBGOAL_THEN `ns_l49r_f eta <= &1` ASSUME_TAC THENL
   [MESON_TAC[NS_T46A4A_F]; ALL_TAC] THEN
  SUBGOAL_THEN `--(K / &200) <= ns_a4e_thd Md lam y /\ ns_a4e_thd Md lam y <= &0`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4e_thd] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(y - ns_l49r_yend Md lam) / &200` o check (fun th ->
      is_forall(concl th) &&
      is_conj(snd(dest_forall(concl th))) &&
      can (find_term (fun t -> t = `ns_l49_sig`)) (concl th))) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_a4e_B1d Md lam y) <= &10 / &3 * K /\ abs(ns_a4e_B2d Md lam y) <= &10 / &3 * K`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4e_B1d; ns_a4e_B2d] THEN
    MATCH_MP_TAC(REAL_ARITH `abs u <= K /\ abs v <= K
                             ==> abs(u / (&3 / &10)) <= &10 / &3 * K /\
                                 abs(v / (&3 / &10)) <= &10 / &3 * K`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_th Md lam y * ns_l49r_f eta <= ns_l49r_Sh Md lam y eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_Sh] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `K:real`; `d:real`; `ns_l49r_l0 Md lam h y`; `ns_a4e_thd Md lam y`;
                `ns_l49r_f eta`; `ns_l49r_Sh Md lam y eta`; `ns_l49r_th Md lam y`;
                `ns_l49r_B1 Md lam y`; `ns_l49r_B2 Md lam y`; `ns_a4e_B1d Md lam y`;
                `ns_a4e_B2d Md lam y`; `(a1:real->real) eta`; `(a2:real->real) eta`;
                `D1:real`; `D2:real`; `ns_a4e_bf Md lam a1 a2 y eta`; `eta:real`]
               NS_T46A4E_SLOPE_ALG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REAL_ARITH_TAC;
    STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4E_L0_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    UNDISCH_TAC `ns_l49r_l0 Md lam h y = --lam` THEN DISCH_THEN SUBST_ALL_TAC THEN
    CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `ns_a4e_thd Md lam y = &0 /\ ns_a4e_B1d Md lam y = &0 /\
                  ns_a4e_B2d Md lam y = &0 /\ ns_l49r_th Md lam y = &0 /\
                  ns_l49r_B1 Md lam y = &0 /\ ns_l49r_B2 Md lam y = &0`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ns_a4e_thd; ns_a4e_B1d; ns_a4e_B2d] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`K:real`; `(y - ns_l49r_yend Md lam) / &200`] NS_T46A4E_SIGD_ZERO) THEN
        REWRITE_TAC[ns_a4e_K] THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 < &200`] THEN
          ASM_REAL_ARITH_TAC;
          SIMP_TAC[] THEN REAL_ARITH_TAC];
        MP_TAC(SPECL [`K:real`; `(y - (ns_l49r_yrel Md lam - &3)) / (&3 / &10) + &1 / &2`]
                     NS_T46A4E_BUMPD_ZERO) THEN
        REWRITE_TAC[ns_a4e_K] THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
          MATCH_MP_TAC(REAL_ARITH `&1 / &2 < z ==> &1 < z + &1 / &2`) THEN
          SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 < &3 / &10`] THEN ASM_REAL_ARITH_TAC;
          SIMP_TAC[] THEN REAL_ARITH_TAC];
        MP_TAC(SPECL [`K:real`; `(y - (ns_l49r_yrel Md lam - &1)) / (&3 / &10) + &1 / &2`]
                     NS_T46A4E_BUMPD_ZERO) THEN
        REWRITE_TAC[ns_a4e_K] THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
          MATCH_MP_TAC(REAL_ARITH `&1 / &2 < z ==> &1 < z + &1 / &2`) THEN
          SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 < &3 / &10`] THEN ASM_REAL_ARITH_TAC;
          SIMP_TAC[] THEN REAL_ARITH_TAC];
        UNDISCH_TAC `ns_l49r_yend Md lam + &200 <= y ==> ns_l49r_th Md lam y = &0` THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        UNDISCH_TAC `y <= ns_l49r_yrel Md lam - &4 \/ ns_l49r_yrel Md lam - &1 / &2 <= y
                     ==> ns_l49r_B1 Md lam y = &0 /\ ns_l49r_B2 Md lam y = &0` THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        UNDISCH_TAC `y <= ns_l49r_yrel Md lam - &4 \/ ns_l49r_yrel Md lam - &1 / &2 <= y
                     ==> ns_l49r_B1 Md lam y = &0 /\ ns_l49r_B2 Md lam y = &0` THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_RID; real_div] THEN
    REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment f4: the specific reference profile beyond Xs = exp(yend - 1/2). *)
(* The hypotheses used from MOMENTS, PRESSURE and CONE_B (p1 > 0 at Xs) and *)
(* the smallness of lam and h are collected in ns_a4e_hyp.  Beyond          *)
(* exp(yend - 3/4) the axial velocity U vanishes for every eta; beyond Xs   *)
(* M = J = 0 and their eta-derivatives vanish, so Wm = 1 and the moment-     *)
(* form Qm satisfies (x^2 F Qm)' = x F src with src = -l - h - D eta F_eta/F.*)
(* ========================================================================= *)

let ns_a4e_hyp = new_definition
 `ns_a4e_hyp K Md Pstar lam h e <=>
    ns_a4e_K K /\ &0 < Md /\ &1 <= Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\
    &4 * h < lam /\ h < &1 / &100 /\ &4 <= ns_l49r_T7 lam h /\
    ns_l49r_ampreg e (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                   (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h)
                   (ns_l49r_a2 Md Pstar lam h) /\
    (!eta. abs eta <= &1
           ==> abs(ns_l49r_a1 Md Pstar lam h eta) <= lam pow 20 /\
               abs(ns_l49r_a2 Md Pstar lam h eta) <= lam pow 20 /\
               ns_l49r_dbound (ns_l49r_a1 Md Pstar lam h) eta (lam pow 20) /\
               ns_l49r_dbound (ns_l49r_a2 Md Pstar lam h) eta (lam pow 20)) /\
    (!x eta. ns_l49r_xv Md lam <= x /\ abs eta <= &1
             ==> ns_momM (ns_l49r_Un Md Pstar lam h) x eta = &0 /\
                 ns_momJ (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta = &0) /\
    (!eta. abs eta <= &1
           ==> ((\x. ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta)
                ---> &0) at_posinfinity /\
               (\x. ns_profH (ns_l49r_Fn Md Pstar lam h) x eta -
                    sqrt(&2 * x) * ns_l49r_cex Md Pstar lam h * x rpow (--(&1 / &2 + h)))
                 real_integrable_on {x | &0 <= x} /\
               real_integral {x | &0 <= x}
                 (\x. ns_profH (ns_l49r_Fn Md Pstar lam h) x eta -
                      sqrt(&2 * x) * ns_l49r_cex Md Pstar lam h * x rpow (--(&1 / &2 + h))) =
               &0) /\
    (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
         smooth_map_on O (lift o ns_l49r_Pi0 Md Pstar lam h o drop)) /\
    (!eta. abs eta <= &1
           ==> (\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t eta pow 2) real_integrable_on
                 {t | &0 <= t} /\
               ns_l49r_Pi0 Md Pstar lam h eta =
               --(real_integral {t | &0 <= t}
                    (\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t eta pow 2))) /\
    (!eta. abs eta <= &1
           ==> &0 < ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)
                                 (exp(ns_l49r_yend Md lam - &1 / &2)) eta) /\
    &64 * K * lam <= &1 /\
    &5000 * K * Pstar * exp((ns_l49r_Td Md + &2) / &10) * lam <= &1 /\
    &10000 * K * Pstar * h <= &1`;;

(* The specific maps are the template maps at the specific amplitudes       *)
(* (NS_T46L49R_FN_EQ, NS_T46L49R_UN_EQ of ns_t46_l49r.ml, renamed).          *)
let NS_T46A4E_FN_EQ = prove
 (`!Md Pstar lam h.
     ns_l49r_Fn Md Pstar lam h =
     ns_l49r_FT Md Pstar lam h (ns_l49r_a1 Md Pstar lam h) (ns_l49r_a2 Md Pstar lam h)`,
  REWRITE_TAC[ns_l49r_Fn; ns_l49r_FT; ns_l49r_E]);;

let NS_T46A4E_UN_EQ = prove
 (`!Md Pstar lam h.
     ns_l49r_Un Md Pstar lam h =
     ns_l49r_UT Md Pstar lam h (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
       (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h) (ns_l49r_a2 Md Pstar lam h)`,
  REWRITE_TAC[ns_l49r_Un; ns_l49r_UT; ns_l49r_U]);;

(* The basic consequences of the hypotheses.                                 *)
let NS_T46A4E_HYP_BASIC = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> ns_a4e_K K /\ &1 <= K /\ &0 < Md /\ &0 < Pstar /\ &1 <= Pstar /\ &0 < lam /\
         lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\ &4 * h < lam /\ h < &1 / &100 /\
         &4 <= ns_l49r_T7 lam h /\ &0 < e /\
         ns_l49r_ampreg e (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                        (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h)
                        (ns_l49r_a2 Md Pstar lam h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_a4e_hyp] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ns_a4e_K K` THEN SIMP_TAC[ns_a4e_K];
    ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    UNDISCH_TAC `ns_l49r_ampreg e (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                   (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h)
                   (ns_l49r_a2 Md Pstar lam h)` THEN SIMP_TAC[ns_l49r_ampreg]]);;

(* Smoothness of the specific pair on the strip V, integrability, F > 0.     *)
let NS_T46A4E_HYP_SMOOTH = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> open {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} /\
         {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} SUBSET {w:real^2 | &0 < w$1} /\
         ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
           (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) /\
         (!x s. vector[x;s] IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
                ==> ns_l49r_integ (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x s) /\
         (!x s. &0 < x /\ abs s <= &1 ==> &0 < ns_pv (ns_l49r_Fn Md Pstar lam h) x s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`;
                `ns_l49r_Amp Md Pstar lam h`; `ns_l49r_c1 Md Pstar lam h`;
                `ns_l49r_c2 Md Pstar lam h`; `ns_l49r_a1 Md Pstar lam h`;
                `ns_l49r_a2 Md Pstar lam h`; `e:real`] NS_T46L49R_SCHEDULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM NS_T46A4E_FN_EQ; GSYM NS_T46A4E_UN_EQ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[NS_T46A4A_OPEN_STRIPS] THEN CONJ_TAC THENL
   [SET_TAC[];
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* The template axial velocity vanishes beyond yend - 3/4 (every eta).      *)
let NS_T46A4E_UT_ZERO = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) y s.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     ns_l49r_yend Md lam - &3 / &4 <= y
     ==> ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y s = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_l49r_Ut] THEN
  SUBGOAL_THEN `ns_l49r_k Md y = &0` SUBST1_TAC THENL
   [MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(SPECL [`&13`; `lam:real`] REAL_LT_DIV) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_Rb lam Amp c1 c2 (y - ns_l49r_yps Md lam) s = &0` SUBST1_TAC THENL
   [ALL_TAC; REAL_ARITH_TAC] THEN
  ABBREV_TAC `t = y - ns_l49r_yps Md lam` THEN
  SUBGOAL_THEN `&13 / lam - &3 / &4 <= t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_Rb; ns_l49r_b1; ns_l49r_b2] THEN
  SUBGOAL_THEN `ns_l49r_R0(lam * t) = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 NS_T46A4A_R0)) THEN
    SUBGOAL_THEN `lam * t >= lam * (&13 / lam - &3 / &4)` MP_TAC THENL
     [REWRITE_TAC[real_ge] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `lam * (&13 / lam - &3 / &4) = &13 - &3 / &4 * lam` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&13 / lam - &3`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
  MP_TAC(SPECL [`&13 / lam - &1`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
  REWRITE_TAC[REAL_ARITH `&0 < &3 / &10`] THEN
  DISCH_THEN(MP_TAC o SPEC `t:real` o CONJUNCT2) THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `t:real` o CONJUNCT2) THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_bumpc (&13 / lam - &3) (&3 / &10) t = &0 /\
                ns_l49r_bumpc (&13 / lam - &1) (&3 / &10) t = &0`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* The specific U vanishes beyond exp(yend - 3/4), with its x-partial.       *)
let NS_T46A4E_UN_ZERO = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> (!x s. exp(ns_l49r_yend Md lam - &3 / &4) <= x
                ==> ns_pv (ns_l49r_Un Md Pstar lam h) x s = &0) /\
         (!x s. exp(ns_l49r_yend Md lam - &3 / &4) < x /\ abs s <= &1
                ==> ns_pX (ns_l49r_Un Md Pstar lam h) x s = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  SUBGOAL_THEN `!x s. exp(ns_l49r_yend Md lam - &3 / &4) <= x
                      ==> ns_pv (ns_l49r_Un Md Pstar lam h) x s = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[NS_T46A4E_UN_EQ; ns_l49r_UT; NS_T46A4A_UMAP] THEN
    MATCH_MP_TAC NS_T46A4E_UT_ZERO THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
     [MP_TAC(SPEC `ns_l49r_yend Md lam - &3 / &4` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`exp(ns_l49r_yend Md lam - &3 / &4)`; `x:real`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  MATCH_MP_TAC NS_T46A4D_DERIV_LOCAL_CONST THEN
  MAP_EVERY EXISTS_TAC [`\t. ns_pv (ns_l49r_Un Md Pstar lam h) t s`;
                        `exp(ns_l49r_yend Md lam - &3 / &4)`; `x + &1`; `&0`; `x:real`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NSMF_PV_DERIV_X THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
                   (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)` THEN
    SIMP_TAC[ns_bp_msmooth] THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN
    MP_TAC(SPEC `ns_l49r_yend Md lam - &3 / &4` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC]);;

(* A cumulative-integral map constant in eta on [-1,1] has zero eta-partial. *)
let NS_T46A4E_DETA_ZERO = prove
 (`!V (m:real->real->real) X eta c.
     open V /\ smooth_map_on V (ns_bp_mmap m) /\ vector[X;eta] IN V /\ abs eta <= &1 /\
     (!s. abs s <= &1 ==> m X s = c)
     ==> ns_bp_deta m X eta = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46MF_DETA_EQ] THEN
  MATCH_MP_TAC NS_T46A4E_DERIV_CONST_ON THEN
  MAP_EVERY EXISTS_TAC [`\s. ns_pv (ns_bp_mmap m) X s`; `-- &1`; `&1`; `c:real`; `eta:real`] THEN
  REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_pv; ns_bp_mmap; VECTOR_2; LIFT_DROP] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* A function with zero derivative on [a,b] takes equal values at a and b. *)
let NS_T46A4E_DERIV_ZERO_EQ = prove
 (`!f a b. a <= b /\ (!t. a <= t /\ t <= b ==> (f has_real_derivative &0) (atreal t))
           ==> f a = f b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4E_DERIV_MONO THEN EXISTS_TAC `\t:real. &0`;
    MATCH_MP_TAC NS_T46A4E_DERIV_ANTI THEN EXISTS_TAC `\t:real. &0`] THEN
  ASM_SIMP_TAC[REAL_LE_REFL]);;

(* Beyond Xs: M = J = 0 (|eta| <= 1).                                         *)
let NS_T46A4E_MJ_VAL = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x eta. exp(ns_l49r_yend Md lam - &1 / &2) <= x /\ abs eta <= &1
                 ==> ns_momM (ns_l49r_Un Md Pstar lam h) x eta = &0 /\
                     ns_momJ (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_UN_ZERO) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ns_a4e_hyp]) THEN
  DISCH_THEN(fun th -> LABEL_TAC "MJ0" (el 11 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `exp(ns_l49r_yend Md lam - &3 / &4) < exp(ns_l49r_yend Md lam - &1 / &2) /\
                exp(ns_l49r_yend Md lam - &1 / &2) <= ns_l49r_xv Md lam /\
                &0 < exp(ns_l49r_yend Md lam - &3 / &4)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LT; REAL_EXP_MONO_LE; ns_l49r_xv; REAL_EXP_POS_LT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `ns_l49r_xv Md lam <= x` THENL
   [USE_THEN "MJ0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "MJ0" (MP_TAC o SPECL [`ns_l49r_xv Md lam`; `eta:real`]) THEN
  REWRITE_TAC[REAL_LE_REFL; ASSUME `abs eta <= &1`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m") (LABEL_TAC "j")) THEN CONJ_TAC THENL
   [REMOVE_THEN "m" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
      [`\t. ns_momM (ns_l49r_Un Md Pstar lam h) t eta`; `x:real`; `ns_l49r_xv Md lam`]
      NS_T46A4E_DERIV_ZERO_EQ));
    REMOVE_THEN "j" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
      [`\t. ns_momJ (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) t eta`; `x:real`;
       `ns_l49r_xv Md lam`] NS_T46A4E_DERIV_ZERO_EQ))] THEN
  (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`; `ns_l49r_Fn Md Pstar lam h`;
                `ns_l49r_Un Md Pstar lam h`; `t:real`; `eta:real`] NS_T46MF_MOM_DERIVS) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
     ALL_TAC]) THEN
  (SUBGOAL_THEN `ns_pv (ns_l49r_Un Md Pstar lam h) t eta = &0` (fun th -> REWRITE_TAC[th]) THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  REWRITE_TAC[REAL_MUL_LZERO] THEN SIMP_TAC[]);;

(* Beyond Xs the eta-partials of M and J vanish too (one-sided at +-1).     *)
let NS_T46A4E_MJ_ZERO = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x eta. exp(ns_l49r_yend Md lam - &1 / &2) <= x /\ abs eta <= &1
                 ==> ns_momM (ns_l49r_Un Md Pstar lam h) x eta = &0 /\
                     ns_momJ (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta = &0 /\
                     ns_bp_deta (ns_momM (ns_l49r_Un Md Pstar lam h)) x eta = &0 /\
                     ns_bp_deta (ns_momJ (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h))
                       x eta = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "MJ" o MATCH_MP NS_T46A4E_MJ_VAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "MJ" (MP_TAC o SPECL [`x:real`; `eta:real`]) THEN
  REWRITE_TAC[ASSUME `abs eta <= &1`; ASSUME `exp(ns_l49r_yend Md lam - &1 / &2) <= x`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
                 (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)` THEN
  REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[x;eta] IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN
    MP_TAC(SPEC `ns_l49r_yend Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_T46A4E_DETA_ZERO THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN EXISTS_TAC `&0` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  USE_THEN "MJ" (MP_TAC o SPECL [`x:real`; `s:real`]) THEN
  REWRITE_TAC[ASSUME `abs s <= &1`; ASSUME `exp(ns_l49r_yend Md lam - &1 / &2) <= x`] THEN
  SIMP_TAC[]);;

(* Beyond Xs: Wm = 1 and the reduced forms of Qm and Nm (any pressure map).  *)
let NS_T46A4E_QN_FORMS = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x eta (Pi:real^2->real^1).
           exp(ns_l49r_yend Md lam - &1 / &2) <= x /\ abs eta <= &1
           ==> ns_bp_Wm h (ns_l49r_Un Md Pstar lam h) x eta = &1 /\
               ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta =
               --(&1) +
               ((&1 - h) * ns_momI (ns_l49r_Fn Md Pstar lam h) x eta -
                (&1 / &2 - h) * eta * ns_bp_deta (ns_momI (ns_l49r_Fn Md Pstar lam h)) x eta) /
               (x * ns_profH (ns_l49r_Fn Md Pstar lam h) x eta) /\
               ns_bp_Nm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) Pi x eta =
               (&4 * h * eta * ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta -
                ns_dd eta *
                ns_bp_deta (ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)) x eta) /
               x +
               &4 * (&1 / &2 + h) * eta * ns_pv Pi x eta - ns_dd eta * ns_peta Pi x eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o MATCH_MP NS_T46A4E_MJ_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_pv (ns_l49r_Un Md Pstar lam h) x eta = &0` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o MATCH_MP NS_T46A4E_UN_ZERO) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(ns_l49r_yend Md lam - &1 / &2)` THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_Wm h (ns_l49r_Un Md Pstar lam h) x eta = &1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_bp_Wm; REAL_MUL_RZERO; REAL_ADD_RID; real_div; REAL_MUL_LZERO;
                    REAL_SUB_RZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_bp_Qm; ns_bp_Nm; REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_SUB_RZERO;
                  REAL_ADD_RID; REAL_ADD_LID; REAL_SUB_REFL; REAL_NEG_0] THEN
  REAL_ARITH_TAC);;

(* The equation of Qm beyond Xs: (x^2 F Qm)' = x F src (MF_ODE, Pax = 0).   *)
let NS_T46A4E_Q_ODE = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !X eta. exp(ns_l49r_yend Md lam - &1 / &2) <= X /\ abs eta <= &1
                 ==> ((\x. x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta *
                           ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta)
                      has_real_derivative
                      X * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta *
                      (--(ns_profl (ns_l49r_Fn Md Pstar lam h) X eta) - h -
                       (&1 / &2 - h) * eta *
                       (ns_peta (ns_l49r_Fn Md Pstar lam h) X eta /
                        ns_pv (ns_l49r_Fn Md Pstar lam h) X eta))) (atreal X)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yend Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`; `h:real`;
                `ns_l49r_Fn Md Pstar lam h`; `ns_l49r_Un Md Pstar lam h`; `\e:real. &0`;
                `X:real`; `eta:real`] NS_T46L49R_MF_ODE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`; `ns_l49r_Fn Md Pstar lam h`] o
              MATCH_MP NS_T46A4E_QN_FORMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `ns_pv (ns_l49r_Un Md Pstar lam h) X eta = &0` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o MATCH_MP NS_T46A4E_UN_ZERO) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(ns_l49r_yend Md lam - &1 / &2)` THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_profHc; REAL_MUL_RZERO; REAL_MUL_LID; REAL_SUB_RZERO; REAL_ADD_RID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f5: the slope and the source for the specific profile, and the  *)
(* lower bounds of Qm on [xv, xc]:                                           *)
(*   Qm >= lam / 6 on [xv, Xrel] (forward from Xs, where CONE_B gives       *)
(*   Qm > 0; the source is >= lam / 2 and H = 2 x F is nonincreasing);       *)
(*   Qm >= lam / (6 e^2) on [Xrel, Xre] (x H grows by at most e^2);          *)
(*   Qm >= rho / (1 - rho) on [Xre, xc] (backward, renormalized identity).  *)
(* ========================================================================= *)

(* Powers of the small parameter.                                            *)
let NS_T46A4E_LAM_POW = prove
 (`!lam K. &0 < lam /\ lam < &1 / &1000 /\ &1 <= K /\ &64 * K * lam <= &1
           ==> &0 <= lam pow 20 /\ lam pow 20 <= &1 / &4 /\
               &16 * K * lam pow 20 <= lam / &4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lam pow 20 <= lam pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO_INV THEN REWRITE_TAC[ARITH_RULE `2 <= 20`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `lam pow 2 <= lam` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&16 * K * lam pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_2] THEN
      MATCH_MP_TAC(REAL_ARITH `lam * (&64 * K * lam) <= lam * &1 ==> &16 * K * lam * lam <= lam / &4`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]]);;

(* log x from x, beyond Xs.                                                  *)
let NS_T46A4E_LOG_GE = prove
 (`!a x. exp a <= x ==> &0 < x /\ a <= log x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [MP_TAC(SPEC `a:real` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`exp a`; `x:real`] LOG_MONO_LE_IMP) THEN
  ASM_REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT]);;

(* The slope and the source of the Qm equation for the specific profile.   *)
let NS_T46A4E_SPEC_SLOPE = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x eta. exp(ns_l49r_yend Md lam - &1 / &2) <= x /\
                 log x < ns_l49r_ytail Md lam h + &1 /\ abs eta <= &1
                 ==> (log x <= ns_l49r_yrel Md lam
                      ==> ns_profl (ns_l49r_Fn Md Pstar lam h) x eta <= --(lam / &2) /\
                          lam / &2 <=
                          --(ns_profl (ns_l49r_Fn Md Pstar lam h) x eta) - h -
                          (&1 / &2 - h) * eta *
                          (ns_peta (ns_l49r_Fn Md Pstar lam h) x eta /
                           ns_pv (ns_l49r_Fn Md Pstar lam h) x eta)) /\
                     (ns_l49r_yrel Md lam <= log x
                      ==> ns_profl (ns_l49r_Fn Md Pstar lam h) x eta =
                          ns_l49r_l0 Md lam h (log x) /\
                          ns_peta (ns_l49r_Fn Md Pstar lam h) x eta /
                          ns_pv (ns_l49r_Fn Md Pstar lam h) x eta = &0) /\
                     --(&2) - K / &100 <= ns_profl (ns_l49r_Fn Md Pstar lam h) x eta /\
                     abs(ns_peta (ns_l49r_Fn Md Pstar lam h) x eta /
                         ns_pv (ns_l49r_Fn Md Pstar lam h) x eta) <= &3`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ns_a4e_hyp]) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `eta:real` (el 10 (CONJUNCTS th))) THEN
                       ASSUME_TAC(el 16 (CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[ns_l49r_dbound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `D1:real`) (X_CHOOSE_TAC `D2:real`)))) THEN
  MP_TAC(SPECL [`lam:real`; `K:real`] NS_T46A4E_LAM_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`ns_l49r_yend Md lam - &1 / &2`; `x:real`] NS_T46A4E_LOG_GE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`K:real`; `Md:real`; `Pstar:real`; `lam:real`; `h:real`;
                `ns_l49r_Amp Md Pstar lam h`; `ns_l49r_c1 Md Pstar lam h`;
                `ns_l49r_c2 Md Pstar lam h`; `ns_l49r_a1 Md Pstar lam h`;
                `ns_l49r_a2 Md Pstar lam h`; `e:real`; `x:real`; `eta:real`;
                `lam pow 20`; `D1:real`; `D2:real`] NS_T46A4E_SLOPE_SRC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM NS_T46A4E_FN_EQ] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `log x`] NS_T46A4E_L0_RANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= K * lam pow 20` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `log x <= ns_l49r_yrel Md lam`)) THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `ns_l49r_yrel Md lam <= log x`)) THEN
    SIMP_TAC[];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* The order of the stage coordinates used beyond the pulse.                 *)
let NS_T46A4E_POS_ORDER = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> ns_l49r_Td Md + &2 <= ns_l49r_yend Md lam - &1 / &2 /\
         ns_l49r_yend Md lam + &200 <= ns_l49r_yrel Md lam - &4 /\
         ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h + &1 = ns_l49r_yre Md lam h /\
         &0 < ns_l49r_Tl h /\
         ns_l49r_yre Md lam h + &4 <= ns_l49r_ytail Md lam h /\
         ns_l49r_ytail Md lam h = ns_l49r_yre Md lam h + ns_l49r_T7 lam h /\
         ns_l49r_xv Md lam = exp(ns_l49r_yend Md lam) /\
         ns_l49r_xc Md lam h = exp(ns_l49r_ytail Md lam h - &4) /\
         ns_l49r_xtail Md lam h = exp(ns_l49r_ytail Md lam h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[ns_l49r_xv; ns_l49r_xc; ns_l49r_xtail; ns_l49r_ytail] THEN
  MP_TAC(SPECL [`&13`; `lam:real`] REAL_LT_DIV) THEN ASM_REAL_ARITH_TAC);;

(* The x-derivative of H = 2 x F for a smooth profile map.                    *)
let NS_T46A4E_PROFH_DERIV = prove
 (`!V (g:real^2->real^1) x eta.
     open V /\ smooth_map_on V g /\ vector[x;eta] IN V /\ ~(ns_pv g x eta = &0)
     ==> ((\t. ns_profH g t eta) has_real_derivative &2 * ns_pv g x eta * ns_profl g x eta)
         (atreal x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_profH] THEN
  MP_TAC(SPECL [`V:real^2->bool`; `g:real^2->real^1`; `x:real`; `eta:real`] NSMF_PV_DERIV_X) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46A4E_DERIV_EQ THEN
  EXISTS_TAC `&2 * (x * ns_pX g x eta + &1 * ns_pv g x eta)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
    REWRITE_TAC[ns_profl] THEN UNDISCH_TAC `~(ns_pv g x eta = &0)` THEN CONV_TAC REAL_FIELD]);;

(* H = 2 x F is nonincreasing on [Xs, Xrel] (l <= -lam/2 < 0 there).         *)
let NS_T46A4E_H_ANTI = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !eta x1 x2. abs eta <= &1 /\ exp(ns_l49r_yend Md lam - &1 / &2) <= x1 /\ x1 <= x2 /\
                     log x2 <= ns_l49r_yrel Md lam
                     ==> ns_profH (ns_l49r_Fn Md Pstar lam h) x2 eta <=
                         ns_profH (ns_l49r_Fn Md Pstar lam h) x1 eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_POS_ORDER) THEN
  FIRST_ASSUM(LABEL_TAC "SL" o MATCH_MP NS_T46A4E_SPEC_SLOPE) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
    [`\t. ns_profH (ns_l49r_Fn Md Pstar lam h) t eta`;
     `\t. &2 * ns_pv (ns_l49r_Fn Md Pstar lam h) t eta * ns_profl (ns_l49r_Fn Md Pstar lam h) t eta`;
     `x1:real`; `x2:real`] NS_T46A4E_DERIV_ANTI)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `exp(ns_l49r_yend Md lam - &1 / &2) <= t /\ &0 < t` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yend Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log t <= ns_l49r_yrel Md lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log x2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv (ns_l49r_Fn Md Pstar lam h) t eta` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4E_PROFH_DERIV THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN
    UNDISCH_TAC `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
                   (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)` THEN
    SIMP_TAC[ns_bp_msmooth] THEN DISCH_TAC THEN ASM_REAL_ARITH_TAC;
    USE_THEN "SL" (MP_TAC o SPECL [`t:real`; `eta:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C MP (ASSUME `log t <= ns_l49r_yrel Md lam`) o CONJUNCT1) THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= &2 * f * --l ==> &2 * f * l <= &0`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

(* At Xs = exp(yend - 1/2): g = x^2 F Qm > 0, from p1 > 0 (the CONE_B fact   *)
(* of ns_a4e_hyp; its only use).                                              *)
let NS_T46A4E_G_XS = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !eta. abs eta <= &1
               ==> &0 < exp(ns_l49r_yend Md lam - &1 / &2) pow 2 *
                        ns_pv (ns_l49r_Fn Md Pstar lam h) (exp(ns_l49r_yend Md lam - &1 / &2)) eta *
                        ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)
                          (exp(ns_l49r_yend Md lam - &1 / &2)) eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  FIRST_ASSUM(MP_TAC o SPEC `eta:real` o el 15 o CONJUNCTS o GEN_REWRITE_RULE I [ns_a4e_hyp]) THEN
  ASM_REWRITE_TAC[ns_bp_ps1m] THEN
  ABBREV_TAC `Xs = exp(ns_l49r_yend Md lam - &1 / &2)` THEN
  ABBREV_TAC `Q = ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) Xs eta` THEN
  SUBGOAL_THEN `&0 < Xs` ASSUME_TAC THENL [EXPAND_TAC "Xs" THEN REWRITE_TAC[REAL_EXP_POS_LT];
                                           ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Lh h eta` ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46A4T_LH) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv (ns_l49r_Fn Md Pstar lam h) Xs eta` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `~(q <= &0) ==> &0 < q`) THEN DISCH_TAC THEN
    UNDISCH_TAC `&0 < Xs * Q / ns_Lh h eta` THEN REWRITE_TAC[REAL_NOT_LT] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x * --y ==> x * y <= &0`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div; GSYM REAL_MUL_LNEG] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]]);;

(* Qm >= lam / 6 on [xv, Xrel].                                              *)
let NS_T46A4E_Q_LOW1 = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !eta X. abs eta <= &1 /\ ns_l49r_xv Md lam <= X /\ log X <= ns_l49r_yrel Md lam
                 ==> lam / &6 <=
                     ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) X eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_POS_ORDER) THEN
  FIRST_ASSUM(LABEL_TAC "SL" o MATCH_MP NS_T46A4E_SPEC_SLOPE) THEN
  FIRST_ASSUM(LABEL_TAC "ODE" o MATCH_MP NS_T46A4E_Q_ODE) THEN
  FIRST_ASSUM(LABEL_TAC "HA" o MATCH_MP NS_T46A4E_H_ANTI) THEN
  FIRST_ASSUM(MP_TAC o SPEC `eta:real` o MATCH_MP NS_T46A4E_G_XS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "G0") THEN
  SUBGOAL_THEN `&0 < exp(ns_l49r_yend Md lam - &1 / &2) /\
                exp(ns_l49r_yend Md lam - &1 / &2) <= X /\
                &3 * exp(ns_l49r_yend Md lam - &1 / &2) <= &2 * X` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(ns_l49r_yend Md lam) =
                  exp(&1 / &2) * exp(ns_l49r_yend Md lam - &1 / &2)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `&1 / &2` REAL_EXP_LE_X) THEN
    MP_TAC(SPEC `ns_l49r_yend Md lam - &1 / &2` REAL_EXP_POS_LT) THEN
    UNDISCH_TAC `ns_l49r_xv Md lam <= X` THEN
    UNDISCH_TAC `exp(ns_l49r_yend Md lam) =
                 exp(&1 / &2) * exp(ns_l49r_yend Md lam - &1 / &2)` THEN
    UNDISCH_TAC `ns_l49r_xv Md lam = exp(ns_l49r_yend Md lam)` THEN
    SPEC_TAC(`exp(ns_l49r_yend Md lam - &1 / &2)`,`a:real`) THEN
    SPEC_TAC(`exp(&1 / &2)`,`b:real`) THEN
    SPEC_TAC(`exp(ns_l49r_yend Md lam)`,`c:real`) THEN
    SPEC_TAC(`ns_l49r_xv Md lam`,`v:real`) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&3 / &2 * a <= b * a` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Xs = exp(ns_l49r_yend Md lam - &1 / &2)` THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv (ns_l49r_Fn Md Pstar lam h) X eta` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `FX = ns_pv (ns_l49r_Fn Md Pstar lam h) X eta` THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\x:real. (lam / &4 * (&2 * X * FX)) * x`; `\x:real. lam / &4 * (&2 * X * FX)`;
     `\x. x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta *
          ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`;
     `\x. x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta *
          (--(ns_profl (ns_l49r_Fn Md Pstar lam h) x eta) - h -
           (&1 / &2 - h) * eta *
           (ns_peta (ns_l49r_Fn Md Pstar lam h) x eta / ns_pv (ns_l49r_Fn Md Pstar lam h) x eta))`;
     `Xs:real`; `X:real`] NS_T46A4E_DERIV_COMPARE)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < x /\ log x <= ns_l49r_yrel Md lam` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log X` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
      USE_THEN "ODE" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "SL" (MP_TAC o SPECL [`x:real`; `eta:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C MP (ASSUME `log x <= ns_l49r_yrel Md lam`) o CONJUNCT1) THEN
    STRIP_TAC THEN
    USE_THEN "HA" (MP_TAC o SPECL [`eta:real`; `x:real`; `X:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_profH; ASSUME `ns_pv (ns_l49r_Fn Md Pstar lam h) X eta = FX`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&0 < ns_pv (ns_l49r_Fn Md Pstar lam h) x eta` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta) * lam / &2` THEN CONJ_TAC THENL
     [UNDISCH_TAC `&2 * X * FX <= &2 * x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta` THEN
      MP_TAC(ASSUME `&0 < lam`) THEN
      SPEC_TAC(`x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta`,`u:real`) THEN
      SPEC_TAC(`X * FX`,`v:real`) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `lam * v <= lam * u` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "CMP") THEN
  SUBGOAL_THEN `&0 < X pow 2 * FX` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (lam / &2 * X * FX) * (&2 / &3 * X - Xs)` (LABEL_TAC "HINT") THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(X pow 2 * FX) * lam / &6 <=
                (X pow 2 * FX) *
                ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) X eta`
  MP_TAC THENL
   [REMOVE_THEN "CMP" (MP_TAC o REWRITE_RULE[ASSUME `ns_pv (ns_l49r_Fn Md Pstar lam h) X eta = FX`]) THEN
    REMOVE_THEN "G0" MP_TAC THEN REMOVE_THEN "HINT" MP_TAC THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ]]);;

(* Beyond yrel - 1/2 the template E is A Tm / 2, independent of eta.         *)
let NS_T46A4E_E_LATE = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) y s.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     ns_l49r_yrel Md lam - &1 / &2 <= y
     ==> ns_l49r_Et Md Pstar lam h a1 a2 y s =
         ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4A_BUMPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:real` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_l49r_th Md lam y = &0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_l49r_Et; ns_l49r_E0; ns_l49r_Sh] THEN REAL_ARITH_TAC);;

(* sqrt(exp y) = exp(y / 2).                                                 *)
let NS_T46A4E_SQRT_EXP = prove
 (`!y. sqrt(exp y) = exp(y / &2)`,
  GEN_TAC THEN MATCH_MP_TAC SQRT_UNIQUE THEN
  REWRITE_TAC[REAL_EXP_POS_LE; GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* Gamma = x^2 F on [exp(yrel - 1/2), exp(ytail + 1)].                       *)
let NS_T46A4E_GAMMA_FORM = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !X eta. &0 < X /\ ns_l49r_yrel Md lam - &1 / &2 <= log X /\
                 log X <= ns_l49r_ytail Md lam h + &1
                 ==> X pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta =
                     Pstar / (&2 * sqrt(&2)) *
                     exp(&3 / &2 * log X + ns_l49r_LA Md lam h (log X))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  ASM_SIMP_TAC[NS_T46A4E_FN_EQ; ns_l49r_FT; NS_T46A4A_FMAP] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_a1 Md Pstar lam h`;
                `ns_l49r_a2 Md Pstar lam h`; `log X`; `eta:real`] NS_T46A4E_E_LATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `log X`] NS_T46A4A_TM_VALUES) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[ns_l49r_A] THEN
  SUBGOAL_THEN `X = exp(log X)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV) [th] THEN
                                          GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV) [th])
  THENL [ASM_SIMP_TAC[EXP_LOG]; ALL_TAC] THEN
  REWRITE_TAC[SQRT_MUL; NS_T46A4E_SQRT_EXP; LOG_EXP] THEN
  SUBGOAL_THEN `&0 < sqrt(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `exp(&3 / &2 * log X + ns_l49r_LA Md lam h (log X)) =
                exp(log X) pow 2 * exp(ns_l49r_LA Md lam h (log X)) / exp(log X / &2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD; GSYM REAL_EXP_SUB] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `log X / &2` REAL_EXP_POS_LT) THEN
  UNDISCH_TAC `&0 < sqrt(&2)` THEN CONV_TAC REAL_FIELD);;

(* Lambda = (3/2) y + LA(y) grows by at most 2 on [yrel, yre].               *)
let NS_T46A4E_LAMBDA_BOUND = prove
 (`!Md lam h y.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     ns_l49r_yrel Md lam <= y /\ y <= ns_l49r_yre Md lam h
     ==> &3 / &2 * y + ns_l49r_LA Md lam h y <=
         &3 / &2 * ns_l49r_yrel Md lam + ns_l49r_LA Md lam h (ns_l49r_yrel Md lam) + &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_l49r_yrel Md lam` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&13`; `lam:real`] REAL_LT_DIV) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2. ns_l49r_yrel Md lam <= y1 /\ y1 <= y2
            ==> ns_l49r_LA Md lam h y2 - ns_l49r_LA Md lam h y1 <= --(&1 / &2) * (y2 - y1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y1:real`; `y2:real`; `-- &1`; `&0`]
                 NS_T46A4T_LA_MVT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:real` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `z:real`] NS_T46A4E_L0_RANGE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> CONJ_TAC THENL
        [ACCEPT_TAC(CONJUNCT1 th);
         MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN ASM_REAL_ARITH_TAC]);
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. ns_l49r_yrel Md lam + &1 <= y /\ y <= ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h
        ==> ns_l49r_LA Md lam h y =
            ns_l49r_LA Md lam h (ns_l49r_yrel Md lam + &1) +
            (-- &1 - &1 / &2) * (y - (ns_l49r_yrel Md lam + &1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real` THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46A4A_LA_AFFINE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `w:real`] NS_T46A4E_L0_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o el 5 o CONJUNCTS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `y <= ns_l49r_yrel Md lam + &1` THENL
   [FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `-- &1 - &1 / &2`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`ns_l49r_yrel Md lam`; `y:real`]) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ns_l49r_yrel Md lam`; `ns_l49r_yrel Md lam + &1`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `--(&1 / &2)`)) (concl th))) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  ASM_CASES_TAC `y <= ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h` THENL
   [FIRST_ASSUM(MP_TAC o SPEC `y:real` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `-- &1 - &1 / &2`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h` o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `-- &1 - &1 / &2`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h`; `y:real`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `--(&1 / &2)`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN ASM_REAL_ARITH_TAC);;

(* exp(z + 2) <= 9 exp z.                                                      *)
let NS_T46A4E_EXP2_LE = prove
 (`!z. exp(z + &2) <= &9 * exp z`,
  GEN_TAC THEN REWRITE_TAC[REAL_EXP_ADD] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp z * &9` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MP_TAC NS_T46A4T_NUMS THEN STRIP_TAC THEN
    SUBGOAL_THEN `exp(&2) = exp(&1) pow 2` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &3 * &3 ==> x <= &9`) THEN
    REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    REAL_ARITH_TAC]);;

(* The algebra of the comparison step on [Xrel, Xre].                         *)
let NS_T46A4E_QL2_ALG = prove
 (`!gx gr qx qr lam.
     &0 < gx /\ &0 < gr /\ &0 < lam /\ lam / &6 <= qr /\ gx <= &9 * gr /\ gr * qr <= gx * qx
     ==> lam / &60 <= qx`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `gx * (lam / &54) <= gx * qx` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `gr * qr` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `gr * lam / &6` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&9 * gr) * (lam / &54)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN ASM_REAL_ARITH_TAC]);;

(* Qm >= lam / 60 on [Xrel, Xre].                                            *)
let NS_T46A4E_Q_LOW2 = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !eta X. abs eta <= &1 /\ exp(ns_l49r_yrel Md lam) <= X /\
                 log X <= ns_l49r_yre Md lam h
                 ==> lam / &60 <=
                     ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) X eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_POS_ORDER) THEN
  FIRST_ASSUM(LABEL_TAC "SL" o MATCH_MP NS_T46A4E_SPEC_SLOPE) THEN
  FIRST_ASSUM(LABEL_TAC "ODE" o MATCH_MP NS_T46A4E_Q_ODE) THEN
  FIRST_ASSUM(LABEL_TAC "GF" o MATCH_MP NS_T46A4E_GAMMA_FORM) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`eta:real`; `exp(ns_l49r_yrel Md lam)`] o
              MATCH_MP NS_T46A4E_Q_LOW1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LOG_EXP; REAL_LE_REFL; REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL [`ns_l49r_yrel Md lam`; `X:real`] NS_T46A4E_LOG_GE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `Xr = exp(ns_l49r_yrel Md lam)` THEN
  SUBGOAL_THEN `&0 < Xr /\ log Xr = ns_l49r_yrel Md lam` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Xr" THEN REWRITE_TAC[REAL_EXP_POS_LT; LOG_EXP]; ALL_TAC] THEN
  (* G(X) >= G(Xr): the source vanishes or is positive beyond Xrel. *)
  MP_TAC(BETA_RULE(ISPECL
    [`\x. x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta *
          ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`;
     `\x. x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta *
          (--(ns_profl (ns_l49r_Fn Md Pstar lam h) x eta) - h -
           (&1 / &2 - h) * eta *
           (ns_peta (ns_l49r_Fn Md Pstar lam h) x eta / ns_pv (ns_l49r_Fn Md Pstar lam h) x eta))`;
     `Xr:real`; `X:real`] NS_T46A4E_DERIV_MONO)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < x /\ ns_l49r_yrel Md lam <= log x /\ log x <= ns_l49r_yre Md lam h`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
       [UNDISCH_TAC `log Xr = ns_l49r_yrel Md lam` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log X` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `exp(ns_l49r_yend Md lam - &1 / &2) <= x` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Xr:real` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "Xr" THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "ODE" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "SL" (MP_TAC o SPECL [`x:real`; `eta:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C MP (ASSUME `ns_l49r_yrel Md lam <= log x`) o CONJUNCT1 o CONJUNCT2) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
    SUBGOAL_THEN `ns_l49r_Td Md + &2 <= log x` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `log x`] NS_T46A4E_L0_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C MP (ASSUME `ns_l49r_Td Md + &2 <= log x`) o el 3 o CONJUNCTS) THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC]];
    DISCH_TAC] THEN
  (* Gamma(X) <= e^2 Gamma(Xr). *)
  SUBGOAL_THEN `X pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta <=
                &9 * (Xr pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) Xr eta)` ASSUME_TAC THENL
   [USE_THEN "GF" (fun th -> MP_TAC(SPECL [`X:real`; `eta:real`] th) THEN
                             MP_TAC(SPECL [`Xr:real`; `eta:real`] th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `log X`] NS_T46A4E_LAMBDA_BOUND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `&0 < Pstar / (&2 * sqrt(&2))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `&9 * c * x = c * (&9 * x)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `exp(&3 / &2 * ns_l49r_yrel Md lam +
                    ns_l49r_LA Md lam h (ns_l49r_yrel Md lam) + &2)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_EXP_MONO_LE]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `a + b + &2 = (a + b) + &2`; NS_T46A4E_EXP2_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta /\
                &0 < Xr pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) Xr eta`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4E_QL2_ALG THEN
  MAP_EVERY EXISTS_TAC [`X pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta`;
                        `Xr pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) Xr eta`;
                        `ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) Xr eta`] THEN
  ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC]);;

(* Hpow(t) = sqrt(2t) c t^(-1/2-h) = sqrt2 c t^(-h) for t >= 0, and its      *)
(* integral over [0, X].                                                     *)
let NS_T46A4E_HPOW_EQ = prove
 (`!c h t. &0 <= t /\ &0 < h
           ==> sqrt(&2 * t) * c * t rpow (--(&1 / &2 + h)) = sqrt(&2) * c * t rpow (--h)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `t = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_RZERO; SQRT_0; REAL_MUL_LZERO; RPOW_ZERO] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SQRT_MUL] THEN ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `t rpow (--h) = t rpow (&1 / &2) * t rpow (--(&1 / &2 + h))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let NS_T46A4E_HPOW_INT = prove
 (`!c h X. &0 < h /\ h < &1 /\ &0 <= X
           ==> (\t. sqrt(&2 * t) * c * t rpow (--(&1 / &2 + h)))
                 real_integrable_on real_interval[&0,X] /\
               real_integral (real_interval[&0,X])
                 (\t. sqrt(&2 * t) * c * t rpow (--(&1 / &2 + h))) =
               (sqrt(&2) * c) * X rpow (&1 - h) / (&1 - h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `((\t. sqrt(&2 * t) * c * t rpow (--(&1 / &2 + h))) has_real_integral
                 ((sqrt(&2) * c) * X rpow (&1 - h) / (&1 - h))) (real_interval[&0,X])`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\t. (sqrt(&2) * c) * t rpow (--h)` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[NS_T46A4E_HPOW_EQ] THEN REAL_ARITH_TAC;
      MP_TAC(SPECL [`sqrt(&2) * c`; `--h`; `X:real`] NS_T46A4A_POWER_INTEGRAL) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `--h + &1 = &1 - h`]];
    MESON_TAC[real_integrable_on; REAL_INTEGRAL_UNIQUE]]);;

(* The explicit tail of E for the specific profile (every eta), and the      *)
(* eta-independence of F beyond exp(yrel - 1/2).                             *)
let NS_T46A4E_E_TAIL = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> (!x s. ns_l49r_xc Md lam h <= x
                ==> ns_profE (ns_l49r_Fn Md Pstar lam h) x s <=
                    ns_l49r_cex Md Pstar lam h * x rpow (--(&1 / &2 + h))) /\
         (!x s. exp(ns_l49r_yre Md lam h) <= x /\ x <= ns_l49r_xc Md lam h
                ==> ns_profE (ns_l49r_Fn Md Pstar lam h) x s =
                    (&1 - ns_l49r_rho h) * ns_l49r_cex Md Pstar lam h *
                    x rpow (--(&1 / &2 + h))) /\
         (!x s. exp(ns_l49r_yrel Md lam - &1 / &2) <= x
                ==> ns_pv (ns_l49r_Fn Md Pstar lam h) x s =
                    (ns_l49r_A Md Pstar lam h (log x) * ns_l49r_Tm Md lam h (log x) / &2) /
                    sqrt(&2 * x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_POS_ORDER) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`;
                `ns_l49r_Amp Md Pstar lam h`; `ns_l49r_c1 Md Pstar lam h`;
                `ns_l49r_c2 Md Pstar lam h`; `ns_l49r_a1 Md Pstar lam h`;
                `ns_l49r_a2 Md Pstar lam h`; `e:real`] NS_T46L49R_SCHEDULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM NS_T46A4E_FN_EQ; GSYM NS_T46A4E_UN_EQ] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
     [MP_TAC(SPEC `ns_l49r_ytail Md lam h - &4` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; RPOW_POS_LT];
      MP_TAC(SPEC `ns_l49r_rho h` NS_T46A4A_FO) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`ns_l49r_yre Md lam h`; `x:real`] NS_T46A4E_LOG_GE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `log x <= ns_l49r_ytail Md lam h - &4` ASSUME_TAC THENL
     [SUBGOAL_THEN `log x <= log(exp(ns_l49r_ytail Md lam h - &4))` MP_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_MESON_TAC[];
        REWRITE_TAC[LOG_EXP]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46A4E_FN_EQ; ns_l49r_FT; NS_T46A4A_FMAP] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_a1 Md Pstar lam h`;
                  `ns_l49r_a2 Md Pstar lam h`; `log x`; `s:real`] NS_T46A4E_E_LATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `log x`] NS_T46A4A_TM_VALUES) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MP (CONJUNCT1 th)
                          (REAL_ARITH `log x <= ns_l49r_ytail Md lam h - &4
                                       ==> log x <= ns_l49r_ytail Md lam h + &1`
                           |> C MP (ASSUME `log x <= ns_l49r_ytail Md lam h - &4`))]) THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `ns_l49r_yre Md lam h`; `log x`; `--h`]
                 NS_T46A4A_LA_AFFINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4E_L0_RANGE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o el 6 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    ASM_SIMP_TAC[rpow; ns_l49r_cex; ns_l49r_A; REAL_MUL_RID] THEN
    SUBGOAL_THEN `&0 < &1 - ns_l49r_rho h` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `exp(ns_l49r_LA Md lam h (ns_l49r_yre Md lam h) +
          (--h - &1 / &2) * (log x - ns_l49r_yre Md lam h)) =
      exp(ns_l49r_LA Md lam h (ns_l49r_yre Md lam h)) *
      exp((&1 / &2 + h) * ns_l49r_yre Md lam h) * exp(--(&1 / &2 + h) * log x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < &1 - ns_l49r_rho h` THEN CONV_TAC REAL_FIELD;
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`ns_l49r_yrel Md lam - &1 / &2`; `x:real`] NS_T46A4E_LOG_GE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[NS_T46A4E_FN_EQ; ns_l49r_FT; NS_T46A4A_FMAP; NS_T46A4E_E_LATE]]);;

(* Positivity of the amplitude constants and the order xv <= xc.             *)
let NS_T46A4E_HYP_POS = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> &0 < ns_l49r_cex Md Pstar lam h /\ &0 < ns_l49r_rho h /\
         ns_l49r_rho h <= h / &100 /\ ns_l49r_xv Md lam <= ns_l49r_xc Md lam h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4A_POSITIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

(* Generalize every real_integral term of the goal (alpha-variant set        *)
(* comprehensions become one variable), for the arithmetic deciders          *)
(* (NS_BP_GEN_INTEGRALS_TAC of ns_t46_asm.ml, renamed).                      *)
let NS_T46A4E_GEN_INTEGRALS_TAC (asl,w as gl) =
  let is_int t = is_comb t &&
                 (try fst(dest_const(fst(strip_comb t))) = "real_integral" with Failure _ -> false) &&
                 length(snd(strip_comb t)) = 2 in
  let ints = find_terms is_int w in
  let ints = itlist (fun t acc -> if exists (aconv t) acc then acc else t::acc) ints [] in
  let ints = filter (fun t -> frees t = intersect (frees t) (frees w)) ints in
  (MAP_EVERY (fun (t,i) -> SPEC_TAC(t, mk_var("ri_" ^ string_of_int i, `:real`)))
             (zip ints (1--length ints)) THEN REPEAT GEN_TAC) gl;;

(* H = sqrt(2x) E for x >= 0.                                                *)
let NS_T46A4E_PROFH_E = prove
 (`!(g:real^2->real^1) x eta. &0 <= x ==> ns_profH g x eta = sqrt(&2 * x) * ns_profE g x eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_profH; ns_profE; REAL_MUL_ASSOC] THEN
  SUBGOAL_THEN `sqrt(&2 * x) * sqrt(&2 * x) = &2 * x` (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM REAL_POW_2] THEN MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC);;

(* The renormalized identity makes the angular moment I eta-independent     *)
(* beyond exp(yrel - 1/2).                                                    *)
let NS_T46A4E_I_INDEP = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !X s eta. exp(ns_l49r_yrel Md lam - &1 / &2) <= X /\ abs s <= &1 /\ abs eta <= &1
                   ==> ns_momI (ns_l49r_Fn Md Pstar lam h) X s =
                       ns_momI (ns_l49r_Fn Md Pstar lam h) X eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  FIRST_ASSUM(LABEL_TAC "IND" o el 2 o CONJUNCTS o MATCH_MP NS_T46A4E_E_TAIL) THEN
  FIRST_ASSUM(MP_TAC o el 12 o CONJUNCTS o GEN_REWRITE_RULE I [ns_a4e_hyp]) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `s:real` th) THEN MP_TAC(SPEC `eta:real` th)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yrel Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Hp = \x. sqrt(&2 * x) * ns_l49r_cex Md Pstar lam h * x rpow (--(&1 / &2 + h))` THEN
  ABBREV_TAC `Fs = \x. ns_profH (ns_l49r_Fn Md Pstar lam h) x s` THEN
  ABBREV_TAC `Fe = \x. ns_profH (ns_l49r_Fn Md Pstar lam h) x eta` THEN
  SUBGOAL_THEN `(\x. (Fs:real->real) x - Hp x) real_integrable_on {x | &0 <= x} /\
                real_integral {x | &0 <= x} (\x. (Fs:real->real) x - Hp x) = &0 /\
                (\x. (Fe:real->real) x - Hp x) real_integrable_on {x | &0 <= x} /\
                real_integral {x | &0 <= x} (\x. (Fe:real->real) x - Hp x) = &0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Hp"; "Fs"; "Fe"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `phi = \x. ((Fs:real->real) x - Hp x) - ((Fe:real->real) x - Hp x)` THEN
  SUBGOAL_THEN `(phi:real->real) real_integrable_on {x | &0 <= x} /\
                real_integral {x | &0 <= x} phi = &0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "phi" THEN
    ASM_SIMP_TAC[REAL_INTEGRAL_SUB; REAL_INTEGRABLE_SUB] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`phi:real->real`; `&0`; `X:real`] NS_T46A4C_HALF_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN
      EXISTS_TAC `{x:real | &0 <= x}` THEN ASM_REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN
      REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4E_HALFLINE_SUB THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral {x | X <= x} (phi:real->real) = &0` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`phi:real->real`; `\x:real. &0`; `X:real`] NS_T46A4E_HALFLINE_EQ) THEN
    REWRITE_TAC[REAL_INTEGRABLE_0; REAL_INTEGRAL_0] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["phi"; "Fs"; "Fe"] THEN
    BETA_TAC THEN REWRITE_TAC[ns_profH] THEN
    SUBGOAL_THEN `exp(ns_l49r_yrel Md lam - &1 / &2) <= x` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "IND" (fun th -> REWRITE_TAC[
      MP (SPECL [`x:real`; `s:real`] th) (ASSUME `exp(ns_l49r_yrel Md lam - &1 / &2) <= x`);
      MP (SPECL [`x:real`; `eta:real`] th) (ASSUME `exp(ns_l49r_yrel Md lam - &1 / &2) <= x`)]) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ADD_RID] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,X]) phi =
                ns_momI (ns_l49r_Fn Md Pstar lam h) X s -
                ns_momI (ns_l49r_Fn Md Pstar lam h) X eta` SUBST1_TAC THENL
   [ALL_TAC; REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `vector[X;s] IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} /\
                vector[X;eta] IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_momI] THEN
  SUBGOAL_THEN `(Fs:real->real) real_integrable_on real_interval[&0,X] /\
                (Fe:real->real) real_integrable_on real_interval[&0,X]` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Fs"; "Fe"] THEN CONJ_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ns_l49r_integ" with Failure _ -> false))
          (concl th))) THEN
    REWRITE_TAC[ns_l49r_integ] THEN DISCH_THEN(fun th ->
      MP_TAC(SPECL [`X:real`; `s:real`] th) THEN MP_TAC(SPECL [`X:real`; `eta:real`] th)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,X]) phi =
                real_integral (real_interval[&0,X]) (\x. (Fs:real->real) x - Fe x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN EXPAND_TAC "phi" THEN REPEAT STRIP_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_SUB] THEN MAP_EVERY EXPAND_TAC ["Fs"; "Fe"] THEN
  REWRITE_TAC[ETA_AX]);;

(* Hence I_eta = 0 beyond exp(yrel - 1/2) (one-sided at eta = +-1).          *)
let NS_T46A4E_IETA_ZERO = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !X eta. exp(ns_l49r_yrel Md lam - &1 / &2) <= X /\ abs eta <= &1
                 ==> ns_bp_deta (ns_momI (ns_l49r_Fn Md Pstar lam h)) X eta = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  FIRST_ASSUM(LABEL_TAC "II" o MATCH_MP NS_T46A4E_I_INDEP) THEN
  MATCH_MP_TAC NS_T46A4E_DETA_ZERO THEN
  MAP_EVERY EXISTS_TAC [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`;
                        `ns_momI (ns_l49r_Fn Md Pstar lam h) X eta`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
                   (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)` THEN
    SIMP_TAC[ns_bp_msmooth];
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN
    MP_TAC(SPEC `ns_l49r_yrel Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN USE_THEN "II" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* I(X) >= int_0^X Hpow beyond Xre (H <= Hpow beyond Xre, the renormalized *)
(* identity).                                                                 *)
let NS_T46A4E_I_LOWER = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !X eta. exp(ns_l49r_yre Md lam h) <= X /\ abs eta <= &1
                 ==> (sqrt(&2) * ns_l49r_cex Md Pstar lam h) * X rpow (&1 - h) / (&1 - h) <=
                     ns_momI (ns_l49r_Fn Md Pstar lam h) X eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_POS_ORDER) THEN
  FIRST_ASSUM(LABEL_TAC "ET" o MATCH_MP NS_T46A4E_E_TAIL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_POS) THEN
  FIRST_ASSUM(MP_TAC o SPEC `eta:real` o el 12 o CONJUNCTS o GEN_REWRITE_RULE I [ns_a4e_hyp]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yre Md lam h` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Hp = \x. sqrt(&2 * x) * ns_l49r_cex Md Pstar lam h * x rpow (--(&1 / &2 + h))` THEN
  ABBREV_TAC `Fe = \x. ns_profH (ns_l49r_Fn Md Pstar lam h) x eta` THEN
  SUBGOAL_THEN `(\x. (Fe:real->real) x - Hp x) real_integrable_on {x | &0 <= x} /\
                real_integral {x | &0 <= x} (\x. (Fe:real->real) x - Hp x) = &0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Hp"; "Fe"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. (Fe:real->real) x - Hp x`; `&0`; `X:real`] NS_T46A4C_HALF_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN
      EXISTS_TAC `{x:real | &0 <= x}` THEN ASM_REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN
      REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4E_HALFLINE_SUB THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `real_integral {x | X <= x} (\x. (Fe:real->real) x - Hp x) <= &0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `real_integral {x | X <= x} (\x:real. &0)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_LE THEN REWRITE_TAC[REAL_INTEGRABLE_0] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46A4E_HALFLINE_SUB THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["Fe"; "Hp"] THEN BETA_TAC THEN
      SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[NS_T46A4E_PROFH_E; REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> a - b <= &0`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `ns_l49r_xc Md lam h <= x` THENL
       [USE_THEN "ET" (MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "ET" (MP_TAC o SPECL [`x:real`; `eta:real`] o CONJUNCT1 o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= r * c ==> (&1 - r) * c <= c`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[RPOW_POS_LT]];
      REWRITE_TAC[REAL_INTEGRAL_0; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Fe:real->real) real_integrable_on real_interval[&0,X] /\
                (Hp:real->real) real_integrable_on real_interval[&0,X] /\
                real_integral (real_interval[&0,X]) Hp =
                (sqrt(&2) * ns_l49r_cex Md Pstar lam h) * X rpow (&1 - h) / (&1 - h)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "Fe" THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ns_l49r_integ" with Failure _ -> false))
            (concl th))) THEN
      REWRITE_TAC[ns_l49r_integ; IN_ELIM_THM; VECTOR_2] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      EXPAND_TAC "Hp" THEN
      MP_TAC(SPECL [`ns_l49r_cex Md Pstar lam h`; `h:real`; `X:real`] NS_T46A4E_HPOW_INT) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      EXPAND_TAC "Hp" THEN
      MP_TAC(SPECL [`ns_l49r_cex Md Pstar lam h`; `h:real`; `X:real`] NS_T46A4E_HPOW_INT) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_momI] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,X]) (\x. ns_profH (ns_l49r_Fn Md Pstar lam h) x eta) =
                real_integral (real_interval[&0,X]) (\x. (Fe:real->real) x - Hp x) +
                real_integral (real_interval[&0,X]) Hp` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_INTEGRAL_SUB] THEN EXPAND_TAC "Fe" THEN REWRITE_TAC[ETA_AX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = `real_integral (real_interval[&0,X]) (Hp:real->real)`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) && lhand(concl th) = `&0`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_binary "real_le" (concl th) &&
      rand(concl th) = `&0` &&
      (try fst(dest_const(fst(strip_comb(lhand(concl th))))) = "real_integral"
       with Failure _ -> false))) THEN
  NS_T46A4E_GEN_INTEGRALS_TAC THEN REAL_ARITH_TAC);;

let NS_T46A4E_QL3_ALG = prove
 (`!rho P J. &0 < P /\ &0 < &1 - rho /\ P <= J
             ==> rho / (&1 - rho) <= --(&1) + J / ((&1 - rho) * P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (&1 - rho) * P` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `rho / (&1 - rho) = --(&1) + P / ((&1 - rho) * P)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < P` THEN UNDISCH_TAC `&0 < &1 - rho` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> --(&1) + a <= --(&1) + b`) THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]);;

(* Qm >= rho / (1 - rho) on [Xre, xc] (backward from the renormalized       *)
(* identity: I >= int_0^X Hpow, x H = (1 - rho) x Hpow).                     *)
let NS_T46A4E_Q_LOW3 = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !X eta. exp(ns_l49r_yre Md lam h) <= X /\ X <= ns_l49r_xc Md lam h /\ abs eta <= &1
                 ==> ns_l49r_rho h / (&1 - ns_l49r_rho h) <=
                     ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) X eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_POS_ORDER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_POS) THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yre Md lam h` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `exp(ns_l49r_yend Md lam - &1 / &2) <= X /\
                exp(ns_l49r_yrel Md lam - &1 / &2) <= X` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `exp(ns_l49r_yre Md lam h)` THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`; `ns_l49r_Fn Md Pstar lam h`] o
              MATCH_MP NS_T46A4E_QN_FORMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2)] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o MATCH_MP NS_T46A4E_IETA_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o MATCH_MP NS_T46A4E_I_LOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `X * ns_profH (ns_l49r_Fn Md Pstar lam h) X eta =
                (&1 - ns_l49r_rho h) * ((sqrt(&2) * ns_l49r_cex Md Pstar lam h) * X rpow (&1 - h))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[NS_T46A4E_PROFH_E; REAL_LT_IMP_LE] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o CONJUNCT1 o CONJUNCT2 o
                MATCH_MP NS_T46A4E_E_TAIL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `sqrt(&2 * X) * ns_l49r_cex Md Pstar lam h * X rpow (--(&1 / &2 + h)) =
                  sqrt(&2) * ns_l49r_cex Md Pstar lam h * X rpow (--h)` MP_TAC THENL
     [MATCH_MP_TAC NS_T46A4E_HPOW_EQ THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `X rpow (&1 - h) = X * X rpow (--h)` SUBST1_TAC THENL
     [SUBGOAL_THEN `&1 - h = &1 + --h` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RPOW_ADD] THEN
      SUBGOAL_THEN `X rpow &1 = X` (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[RPOW_POW; REAL_POW_1];
      ALL_TAC] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4E_QL3_ALG THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[RPOW_POS_LT]];
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < &1 - h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(sqrt(&2) * ns_l49r_cex Md Pstar lam h) * X rpow (&1 - h) =
                  (&1 - h) * ((sqrt(&2) * ns_l49r_cex Md Pstar lam h) * X rpow (&1 - h) / (&1 - h))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < &1 - h` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f6: the bounds of Nm on [xv, xc].  With Psi_r = x^(2+2r) F^2    *)
(* nonincreasing where l <= -r (r = h on [Xs, xc], r = lam/2 on [Xs, Xrel]),*)
(* the tail comparison gives |S|, |Pi| (from S(oo) = 0, Pi(oo) = 0) and     *)
(* |S_eta|, |Pi_eta| (from their vanishing beyond X1 = exp(yrel - 1/2)), so *)
(* |Nm| <= (4 / lam) E^2.                                                     *)
(* ========================================================================= *)

(* Tail comparison: |f'| <= c x^(-1-a) on [X, X'] bounds the increment.     *)
let NS_T46A4E_TAIL_CMP = prove
 (`!f f' X X' c a.
     &0 < X /\ X <= X' /\ &0 < a /\ &0 <= c /\
     (!x. X <= x /\ x <= X'
          ==> (f has_real_derivative f' x) (atreal x) /\
              abs(f' x) <= c * x rpow (--(&1 + a)))
     ==> abs(f X - f X') <= c * X rpow (--a) / a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. X <= x /\ x <= X'
                    ==> ((\x. --(c * x rpow (--a) / a)) has_real_derivative
                         c * x rpow (--(&1 + a))) (atreal x)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(\x. --(c * x rpow (--a) / a)) = (\x. --(c / a) * x rpow (--a))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; real_div] THEN GEN_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46A4E_DERIV_EQ THEN
    EXISTS_TAC `--(c / a) * (--a * x rpow (--a - &1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_RPOW THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `--a - &1 = --(&1 + a)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= c * X' rpow (--a) / a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`f:real->real`; `f':real->real`;
                           `\x:real. --(c * x rpow (--a) / a)`; `\x:real. c * x rpow (--(&1 + a))`;
                           `X:real`; `X':real`] NS_T46A4E_DERIV_COMPARE)) THEN
  MP_TAC(BETA_RULE(ISPECL [`\x:real. --((f:real->real) x)`; `\x:real. --((f':real->real) x)`;
                           `\x:real. --(c * x rpow (--a) / a)`; `\x:real. c * x rpow (--(&1 + a))`;
                           `X:real`; `X':real`] NS_T46A4E_DERIV_COMPARE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
      is_conj(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_NEG] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
      is_conj(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* rpow algebra.                                                             *)
let NS_T46A4E_RPOW_ALG = prove
 (`!X r. &0 < X
         ==> X rpow (&2 + &2 * r) * X rpow (--(&2 * r)) = X pow 2 /\
             X rpow (&2 + &2 * r) * X rpow (--(&1 + &2 * r)) = X /\
             X rpow (&2 + &2 * r) = X * X rpow (&1 + &2 * r) /\
             (!x. &0 < x ==> x * x rpow (--(&1 + &2 * r)) * x rpow (&1 + &2 * r) = x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THENL
   [REWRITE_TAC[REAL_ARITH `(&2 + &2 * r) + --(&2 * r) = &2`; RPOW_POW];
    REWRITE_TAC[REAL_ARITH `(&2 + &2 * r) + --(&1 + &2 * r) = &1`; RPOW_POW; REAL_POW_1];
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM REAL_POW_1] THEN
    ASM_SIMP_TAC[GSYM RPOW_POW; GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH `--(&1 + &2 * r) + &1 + &2 * r = &0`; RPOW_0; REAL_MUL_RID]]);;

(* Psi_r = x^(2+2r) F^2 is nonincreasing where l <= -r.                       *)
let NS_T46A4E_MAJ_ANTI = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !eta r x1 x2.
           abs eta <= &1 /\ exp(ns_l49r_yend Md lam - &1 / &2) <= x1 /\ x1 <= x2 /\ &0 <= r /\
           (!x. x1 <= x /\ x <= x2 ==> ns_profl (ns_l49r_Fn Md Pstar lam h) x eta <= --r)
           ==> x2 rpow (&2 + &2 * r) * ns_pv (ns_l49r_Fn Md Pstar lam h) x2 eta pow 2 <=
               x1 rpow (&2 + &2 * r) * ns_pv (ns_l49r_Fn Md Pstar lam h) x1 eta pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
    [`\x. x rpow (&2 + &2 * r) * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2`;
     `\x. &2 * x rpow (&1 + &2 * r) * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2 *
          (r + ns_profl (ns_l49r_Fn Md Pstar lam h) x eta)`;
     `x1:real`; `x2:real`] NS_T46A4E_DERIV_ANTI)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yend Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv (ns_l49r_Fn Md Pstar lam h) x eta` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`; `ns_l49r_Fn Md Pstar lam h`;
                  `x:real`; `eta:real`] NSMF_PV_DERIV_X) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN
      UNDISCH_TAC `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
                     (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)` THEN
      SIMP_TAC[ns_bp_msmooth] THEN ASM_REAL_ARITH_TAC;
      DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o BETA_RULE o SPEC `2` o MATCH_MP HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`x:real`; `&2 + &2 * r`] HAS_REAL_DERIVATIVE_RPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_T46A4E_DERIV_EQ THEN
    EXISTS_TAC `x rpow (&2 + &2 * r) *
                (&2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow (2 - 1) *
                 ns_pX (ns_l49r_Fn Md Pstar lam h) x eta) +
                ((&2 + &2 * r) * x rpow ((&2 + &2 * r) - &1)) *
                ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `2 - 1 = 1`; REAL_POW_1; ns_profl] THEN
    SUBGOAL_THEN `x rpow (&2 + &2 * r) = x * x rpow (&1 + &2 * r)` SUBST1_TAC THENL
     [ASM_MESON_TAC[NS_T46A4E_RPOW_ALG]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `(&2 + &2 * r) - &1 = &1 + &2 * r`] THEN
    UNDISCH_TAC `&0 < ns_pv (ns_l49r_Fn Md Pstar lam h) x eta` THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC(REAL_ARITH `&0 <= &2 * a * b * --c ==> &2 * a * b * c <= &0`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ns_profl" with Failure _ -> false))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* x^(2+2r) F^2 = (E x^(1/2+r))^2 / 2.                                        *)
let NS_T46A4E_PSI_FORM = prove
 (`!(g:real^2->real^1) x eta r.
     &0 < x
     ==> x rpow (&2 + &2 * r) * ns_pv g x eta pow 2 =
         (ns_profE g x eta * x rpow (&1 / &2 + r)) pow 2 / &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_profE] THEN
  SUBGOAL_THEN `x rpow (&1 / &2 + r) pow 2 = x rpow (&1 + &2 * r)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_2; GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * x) pow 2 = &2 * x` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `r:real`] NS_T46A4E_RPOW_ALG) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC);;

(* l <= -h on [Xs, xc].                                                       *)
let NS_T46A4E_SLOPE_H = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x eta. exp(ns_l49r_yend Md lam - &1 / &2) <= x /\ x <= ns_l49r_xc Md lam h /\
                 abs eta <= &1
                 ==> ns_profl (ns_l49r_Fn Md Pstar lam h) x eta <= --h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_POS_ORDER) THEN
  MP_TAC(SPECL [`ns_l49r_yend Md lam - &1 / &2`; `x:real`] NS_T46A4E_LOG_GE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `log x <= ns_l49r_ytail Md lam h - &4` ASSUME_TAC THENL
   [SUBGOAL_THEN `log x <= log(exp(ns_l49r_ytail Md lam h - &4))` MP_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_MESON_TAC[]; REWRITE_TAC[LOG_EXP]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o MATCH_MP NS_T46A4E_SPEC_SLOPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_CASES_TAC `log x <= ns_l49r_yrel Md lam` THENL
   [FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `log x <= ns_l49r_yrel Md lam`)) THEN
    ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o C MP (REAL_ARITH `~(log x <= ns_l49r_yrel Md lam)
                                             ==> ns_l49r_yrel Md lam <= log x`
      |> C MP (ASSUME `~(log x <= ns_l49r_yrel Md lam)`))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `log x`] NS_T46A4E_L0_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS) THEN ASM_REAL_ARITH_TAC]);;

(* The uniform majorant: for Xs <= X <= xc <= ... and x >= X,                *)
(* x^(2+2h) F(x)^2 <= X^(2+2h) F(X)^2 / (1 - rho)^2.                         *)
let NS_T46A4E_PSI_TAIL = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !eta X x. abs eta <= &1 /\ exp(ns_l49r_yend Md lam - &1 / &2) <= X /\
                   X <= ns_l49r_xc Md lam h /\ X <= x
                   ==> x rpow (&2 + &2 * h) * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2 <=
                       (X rpow (&2 + &2 * h) * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2) /
                       (&1 - ns_l49r_rho h) pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_POS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_POS_ORDER) THEN
  SUBGOAL_THEN `&0 < ns_l49r_xc Md lam h /\ exp(ns_l49r_yre Md lam h) <= ns_l49r_xc Md lam h`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_EXP_POS_LT; REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th)))) THEN
  FIRST_ASSUM(LABEL_TAC "MA" o MATCH_MP NS_T46A4E_MAJ_ANTI) THEN
  FIRST_ASSUM(LABEL_TAC "SH" o MATCH_MP NS_T46A4E_SLOPE_H) THEN
  FIRST_ASSUM(LABEL_TAC "ET" o MATCH_MP NS_T46A4E_E_TAIL) THEN
  SUBGOAL_THEN `&0 < X /\ &0 < x` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yend Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&1 - ns_l49r_rho h) pow 2 /\ (&1 - ns_l49r_rho h) pow 2 <= &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `PX = X rpow (&2 + &2 * h) * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2` THEN
  SUBGOAL_THEN `&0 <= PX` ASSUME_TAC THENL
   [EXPAND_TAC "PX" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `PX <= PX / (&1 - ns_l49r_rho h) pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `x <= ns_l49r_xc Md lam h` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `PX:real` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "PX" THEN USE_THEN "MA" MATCH_MP_TAC THEN
    REWRITE_TAC[ASSUME `abs eta <= &1`] THEN
    REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN USE_THEN "SH" MATCH_MP_TAC THEN
    REWRITE_TAC[ASSUME `abs eta <= &1`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_xc Md lam h rpow (&2 + &2 * h) *
                ns_pv (ns_l49r_Fn Md Pstar lam h) (ns_l49r_xc Md lam h) eta pow 2 <= PX`
  ASSUME_TAC THENL
   [EXPAND_TAC "PX" THEN USE_THEN "MA" MATCH_MP_TAC THEN
    REWRITE_TAC[ASSUME `abs eta <= &1`] THEN
    REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN USE_THEN "SH" MATCH_MP_TAC THEN
    REWRITE_TAC[ASSUME `abs eta <= &1`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_xc Md lam h rpow (&2 + &2 * h) *
                ns_pv (ns_l49r_Fn Md Pstar lam h) (ns_l49r_xc Md lam h) eta pow 2 =
                (&1 - ns_l49r_rho h) pow 2 * ns_l49r_cex Md Pstar lam h pow 2 / &2`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_T46A4E_PSI_FORM] THEN
    USE_THEN "ET" (MP_TAC o SPECL [`ns_l49r_xc Md lam h`; `eta:real`] o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; GSYM RPOW_ADD] THEN
    REWRITE_TAC[REAL_ARITH `--(&1 / &2 + h) + &1 / &2 + h = &0`; RPOW_0] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x rpow (&2 + &2 * h) * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2 <=
                ns_l49r_cex Md Pstar lam h pow 2 / &2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_T46A4E_PSI_FORM] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> a / &2 <= b / &2`) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN
      ASM_SIMP_TAC[ns_profE] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_IMP_LE THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "ns_pv" with Failure _ -> false))
              (concl th) && is_imp(snd(strip_forall(concl th))) &&
          can (find_term (fun t -> t = `&0 < x`)) (lhand(snd(strip_forall(concl th)))))) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(ns_l49r_cex Md Pstar lam h * x rpow (--(&1 / &2 + h))) * x rpow (&1 / &2 + h)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN
      USE_THEN "ET" (MATCH_MP_TAC o CONJUNCT1) THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; GSYM RPOW_ADD] THEN
      REWRITE_TAC[REAL_ARITH `--(&1 / &2 + h) + &1 / &2 + h = &0`; RPOW_0] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `ns_l49r_cex Md Pstar lam h pow 2 / &2` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  UNDISCH_TAC `ns_l49r_xc Md lam h rpow (&2 + &2 * h) *
               ns_pv (ns_l49r_Fn Md Pstar lam h) (ns_l49r_xc Md lam h) eta pow 2 <= PX` THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* The derivative bound used for S and Pi: x F^2 <= c x^(-1-2h) and          *)
(* F^2 <= c x^(-2-2h) beyond X, with c = X^(2+2h) F(X)^2 / (1-rho)^2.       *)
let NS_T46A4E_F2_TAIL = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !eta X x. abs eta <= &1 /\ exp(ns_l49r_yend Md lam - &1 / &2) <= X /\
                   X <= ns_l49r_xc Md lam h /\ X <= x
                   ==> x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2 <=
                       (X rpow (&2 + &2 * h) * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2) /
                       (&1 - ns_l49r_rho h) pow 2 * x rpow (--(&1 + &2 * h)) /\
                       ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2 <=
                       (X rpow (&2 + &2 * h) * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2) /
                       (&1 - ns_l49r_rho h) pow 2 * x rpow (--(&1 + (&1 + &2 * h)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`eta:real`; `X:real`; `x:real`] o MATCH_MP NS_T46A4E_PSI_TAIL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yend Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `c = (X rpow (&2 + &2 * h) * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2) /
                  (&1 - ns_l49r_rho h) pow 2` THEN
  ABBREV_TAC `p = ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2` THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `x * p = (x rpow (&2 + &2 * h) * p) * x rpow (--(&1 + &2 * h))` SUBST1_TAC THENL
     [MP_TAC(SPECL [`x:real`; `h:real`] NS_T46A4E_RPOW_ALG) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(x rpow (&2 + &2 * h) * p) * x rpow (--(&1 + &2 * h)) =
                    (x rpow (&2 + &2 * h) * x rpow (--(&1 + &2 * h))) * p` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
    SUBGOAL_THEN `p = (x rpow (&2 + &2 * h) * p) * x rpow (--(&1 + (&1 + &2 * h)))` SUBST1_TAC THENL
     [SUBGOAL_THEN `(x rpow (&2 + &2 * h) * p) * x rpow (--(&1 + (&1 + &2 * h))) =
                    (x rpow (&2 + &2 * h) * x rpow (--(&1 + (&1 + &2 * h)))) * p` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
      REWRITE_TAC[REAL_ARITH `(&2 + &2 * h) + --(&1 + (&1 + &2 * h)) = &0`; RPOW_0] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]]);;

(* The algebra of the S and Pi bounds.                                          *)
let NS_T46A4E_BOUND_ALG = prove
 (`!X p r h. &0 < X /\ &0 < h /\ &0 < &1 - r
             ==> ((X rpow (&2 + &2 * h) * p) / (&1 - r) pow 2) * X rpow (--(&2 * h)) / (&2 * h) =
                 X pow 2 * p / (&2 * h * (&1 - r) pow 2) /\
                 ((X rpow (&2 + &2 * h) * p) / (&1 - r) pow 2) * X rpow (--(&1 + &2 * h)) /
                 (&1 + &2 * h) =
                 X * p / ((&1 + &2 * h) * (&1 - r) pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:real`; `h:real`] NS_T46A4E_RPOW_ALG) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (&1 - r) pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `X rpow (&2 + &2 * h) * X rpow (--(&2 * h)) = X pow 2` THEN
  UNDISCH_TAC `X rpow (&2 + &2 * h) * X rpow (--(&1 + &2 * h)) = X` THEN
  UNDISCH_TAC `&0 < h` THEN
  SPEC_TAC(`X rpow (&2 + &2 * h)`,`a1:real`) THEN SPEC_TAC(`X rpow (--(&2 * h))`,`a2:real`) THEN
  SPEC_TAC(`X rpow (--(&1 + &2 * h))`,`a3:real`) THEN
  SPEC_TAC(`(&1 - r) pow 2`,`r2:real`) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(r2 = &0) /\ ~(h = &0) /\ ~(&1 + &2 * h = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `a1 * a2 = X pow 2` THEN UNDISCH_TAC `a1 * a3 = X` THEN CONV_TAC REAL_FIELD);;

(* |S| <= X^2 F^2 / (2 h (1 - rho)^2) on [Xs, xc] (S(oo) = 0, rate h).         *)
let NS_T46A4E_S_BOUND = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !eta X. abs eta <= &1 /\ exp(ns_l49r_yend Md lam - &1 / &2) <= X /\
                 X <= ns_l49r_xc Md lam h
                 ==> abs(ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) X eta) <=
                     X pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2 /
                     (&2 * h * (&1 - ns_l49r_rho h) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_POS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  FIRST_ASSUM(LABEL_TAC "UZ" o CONJUNCT1 o MATCH_MP NS_T46A4E_UN_ZERO) THEN
  FIRST_ASSUM(LABEL_TAC "F2" o MATCH_MP NS_T46A4E_F2_TAIL) THEN
  FIRST_ASSUM(MP_TAC o SPEC `eta:real` o el 12 o CONJUNCTS o GEN_REWRITE_RULE I [ns_a4e_hyp]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "LIM" o CONJUNCT1) THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yend Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `c = (X rpow (&2 + &2 * h) * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2) /
                  (&1 - ns_l49r_rho h) pow 2` THEN
  SUBGOAL_THEN `&0 <= c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_LE_POW_2];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `c * X rpow (--(&2 * h)) / (&2 * h) =
                X pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2 /
                (&2 * h * (&1 - ns_l49r_rho h) pow 2)` (SUBST1_TAC o SYM) THENL
   [EXPAND_TAC "c" THEN
    MP_TAC(SPECL [`X:real`; `ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2`; `ns_l49r_rho h`;
                  `h:real`] NS_T46A4E_BOUND_ALG) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `--b <= s /\ s <= b ==> abs s <= b`) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
    [`\x. ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`; `X:real`]
    NS_T46A4E_LIM0_BOUNDS)) THEN
  CONJ_TAC THENL [USE_THEN "LIM" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `X':real` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `abs d <= b ==> --b <= d /\ d <= b`) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
    [`\x. ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`;
     `\x. ns_pv (ns_l49r_Un Md Pstar lam h) x eta pow 2 -
          ns_profE (ns_l49r_Fn Md Pstar lam h) x eta pow 2 / &2`;
     `X:real`; `X':real`] NS_T46A4E_TAIL_CMP)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `&0 < x /\ exp(ns_l49r_yend Md lam - &3 / &4) <= x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(ns_l49r_yend Md lam - &1 / &2)` THEN
    CONJ_TAC THENL [REWRITE_TAC[REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`; `ns_l49r_Fn Md Pstar lam h`;
                  `ns_l49r_Un Md Pstar lam h`; `x:real`; `eta:real`] NS_T46MF_MOM_DERIVS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "UZ" (fun th -> REWRITE_TAC[MP (SPECL [`x:real`; `eta:real`] th)
                                         (ASSUME `exp(ns_l49r_yend Md lam - &3 / &4) <= x`)]) THEN
  REWRITE_TAC[ns_profE; REAL_POW_MUL] THEN
  SUBGOAL_THEN `sqrt(&2 * x) pow 2 = &2 * x` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "F2" (MP_TAC o SPECL [`eta:real`; `X:real`; `x:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f7: the pressure Pi = Pi0 + Cp (Pi(oo) = 0, |Pi| bound), the    *)
(* eta-independence of S and Pi beyond X1 = exp(yrel - 1/2) (so S_eta =     *)
(* Pi_eta = 0 there), the bounds of S_eta and Pi_eta, and the bound of Nm.  *)
(* ========================================================================= *)

(* The pressure map as a moment map.                                         *)
let NS_T46A4E_PRESS_VAL = prove
 (`!(Pax:real->real) (Fp:real^2->real^1) x eta.
     ns_pv (ns_bp_press Pax Fp) x eta = Pax eta + ns_momCp Fp x eta`,
  REWRITE_TAC[ns_pv; ns_bp_press; LIFT_DROP; VECTOR_2]);;

let NS_T46A4E_PRESS_MMAP = prove
 (`!(Pax:real->real) (Fp:real^2->real^1).
     ns_bp_press Pax Fp = ns_bp_mmap (\x s. Pax s + ns_momCp Fp x s)`,
  REWRITE_TAC[FUN_EQ_THM; ns_bp_press; ns_bp_mmap] THEN BETA_TAC THEN REWRITE_TAC[]);;

let NS_T46A4E_PI_PETA = prove
 (`!(Pax:real->real) (Fp:real^2->real^1) x eta.
     ns_peta (ns_bp_press Pax Fp) x eta = ns_bp_deta (\x s. Pax s + ns_momCp Fp x s) x eta`,
  REWRITE_TAC[ns_peta; ns_bp_deta; NS_T46A4E_PRESS_MMAP]);;

(* Pi(oo) = 0: Pi0 = - int_0^oo F^2.                                          *)
let NS_T46A4E_PI_LIM = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !eta. abs eta <= &1
               ==> ((\x. ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h)
                                            (ns_l49r_Fn Md Pstar lam h)) x eta) ---> &0)
                   at_posinfinity`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `eta:real` o el 14 o CONJUNCTS o GEN_REWRITE_RULE I [ns_a4e_hyp]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[NS_T46A4E_PRESS_VAL; ns_momCp] THEN
  SUBGOAL_THEN
   `((\x. ns_l49r_Pi0 Md Pstar lam h eta +
          real_integral (real_interval[&0,x]) (\x. ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2))
     ---> ns_l49r_Pi0 Md Pstar lam h eta +
          real_integral {t | &0 <= t} (\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t eta pow 2))
    at_posinfinity` MP_TAC THENL
   [MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST] THEN
    MATCH_MP_TAC NS_REAL_INTEGRAL_HALFLINE_LIM THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[REAL_ADD_LINV]]);;

(* Pi_x = F^2.                                                               *)
let NS_T46A4E_PI_DERIV = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x eta. &0 < x /\ abs eta <= &1
                 ==> ((\x. ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h)
                                              (ns_l49r_Fn Md Pstar lam h)) x eta)
                      has_real_derivative ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2) (atreal x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  REWRITE_TAC[NS_T46A4E_PRESS_VAL] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_ADD_LID] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
  MP_TAC(SPECL [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`; `ns_l49r_Fn Md Pstar lam h`;
                `ns_l49r_Un Md Pstar lam h`; `x:real`; `eta:real`] NS_T46MF_MOM_DERIVS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4E_STRIP_IN THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(ACCEPT_TAC o el 8 o CONJUNCTS)]);;

(* |Pi| <= X F^2 / ((1 + 2h)(1 - rho)^2) on [Xs, xc] (Pi(oo) = 0, rate h).    *)
let NS_T46A4E_PI_BOUND = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !eta X. abs eta <= &1 /\ exp(ns_l49r_yend Md lam - &1 / &2) <= X /\
                 X <= ns_l49r_xc Md lam h
                 ==> abs(ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h)
                                            (ns_l49r_Fn Md Pstar lam h)) X eta) <=
                     X * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2 /
                     ((&1 + &2 * h) * (&1 - ns_l49r_rho h) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_POS) THEN
  FIRST_ASSUM(LABEL_TAC "F2" o MATCH_MP NS_T46A4E_F2_TAIL) THEN
  FIRST_ASSUM(LABEL_TAC "PD" o MATCH_MP NS_T46A4E_PI_DERIV) THEN
  FIRST_ASSUM(MP_TAC o SPEC `eta:real` o MATCH_MP NS_T46A4E_PI_LIM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "LIM") THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yend Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `c = (X rpow (&2 + &2 * h) * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2) /
                  (&1 - ns_l49r_rho h) pow 2` THEN
  SUBGOAL_THEN `&0 <= c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_LE_POW_2];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `c * X rpow (--(&1 + &2 * h)) / (&1 + &2 * h) =
                X * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2 /
                ((&1 + &2 * h) * (&1 - ns_l49r_rho h) pow 2)` (SUBST1_TAC o SYM) THENL
   [EXPAND_TAC "c" THEN
    MP_TAC(SPECL [`X:real`; `ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2`; `ns_l49r_rho h`;
                  `h:real`] NS_T46A4E_BOUND_ALG) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `--b <= s /\ s <= b ==> abs s <= b`) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
    [`\x. ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta`;
     `X:real`] NS_T46A4E_LIM0_BOUNDS)) THEN
  CONJ_TAC THENL [USE_THEN "LIM" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `X':real` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `abs d <= b ==> --b <= d /\ d <= b`) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
    [`\x. ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta`;
     `\x. ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2`;
     `X:real`; `X':real`] NS_T46A4E_TAIL_CMP)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "PD" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "F2" (MP_TAC o SPECL [`eta:real`; `X:real`; `x:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2` MP_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* Two functions vanishing at infinity with the same derivative beyond X1   *)
(* agree beyond X1.                                                          *)
let NS_T46A4E_TAIL_INDEP = prove
 (`!f g f' X1 X.
     (f ---> &0) at_posinfinity /\ (g ---> &0) at_posinfinity /\ X1 <= X /\
     (!x. X1 <= x ==> (f has_real_derivative f' x) (atreal x) /\
                      (g has_real_derivative f' x) (atreal x))
     ==> f X = g X`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real. (f:real->real) x - g x`; `X:real`; `(f:real->real) X - g X`]
                NS_T46A4E_LIM0_CONST) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`at_posinfinity`; `f:real->real`; `g:real->real`; `&0`; `&0`] REALLIM_SUB) THEN
      ASM_REWRITE_TAC[REAL_SUB_REFL];
      ALL_TAC] THEN
    X_GEN_TAC `X':real` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`\x:real. (f:real->real) x - g x`; `X:real`; `X':real`] NS_T46A4E_DERIV_ZERO_EQ) THEN
    BETA_TAC THEN DISCH_THEN(fun th -> CONV_TAC SYM_CONV THEN MATCH_MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 = (f':real->real) t - f' t` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* An open neighbourhood of (0, oo) x [-1, 1] on which the pressure is      *)
(* smooth (the strip; Pi0 is smooth everywhere, NS_T46A4C_PI0_SMOOTH).       *)
let NS_T46A4E_PRESS_CTX = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> ?V. open V /\ V SUBSET {w:real^2 | &0 < w$1} /\
             ns_bp_msmooth V (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) /\
             (!x s. vector[x;s] IN V
                    ==> ns_l49r_integ (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x s) /\
             smooth_map_on V (\w:real^2. lift(ns_l49r_Pi0 Md Pstar lam h (w$2))) /\
             (!x s. &0 < x /\ abs s <= &1 ==> vector[x;s] IN V)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
  ASM_SIMP_TAC[NS_T46A4C_PI0_SMOOTH] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC);;

(* The pressure is smooth there; the X-derivative of Pi_eta.                 *)
let NS_T46A4E_PRESS_SMOOTH = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> ?V. open V /\ (!x s. &0 < x /\ abs s <= &1 ==> vector[x;s] IN V) /\
             smooth_map_on V (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) /\
             (!x s. &0 < x /\ abs s <= &1
                    ==> ((\t. ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h)
                                                   (ns_l49r_Fn Md Pstar lam h)) t s)
                         has_real_derivative
                         &2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x s *
                         ns_peta (ns_l49r_Fn Md Pstar lam h) x s) (atreal x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_PRESS_CTX) THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `ns_l49r_Fn Md Pstar lam h`; `ns_l49r_Un Md Pstar lam h`;
                   `ns_l49r_Pi0 Md Pstar lam h`; `&1`; `&0`] NS_T46MF_PRESS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN REAL_ARITH_TAC; SIMP_TAC[]];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `ns_l49r_Fn Md Pstar lam h`; `ns_l49r_Un Md Pstar lam h`;
                   `ns_l49r_Pi0 Md Pstar lam h`; `x:real`; `s:real`] NS_T46MF_PRESS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* Beyond X1 the moment S does not depend on eta (S(oo) = 0, U = 0 and E     *)
(* independent of eta there).                                                *)
let NS_T46A4E_S_INDEP = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x s eta. exp(ns_l49r_yrel Md lam - &1 / &2) <= x /\ abs s <= &1 /\ abs eta <= &1
                   ==> ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x s =
                       ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  FIRST_ASSUM(LABEL_TAC "UZ" o CONJUNCT1 o MATCH_MP NS_T46A4E_UN_ZERO) THEN
  FIRST_ASSUM(LABEL_TAC "ET" o el 2 o CONJUNCTS o MATCH_MP NS_T46A4E_E_TAIL) THEN
  SUBGOAL_THEN `exp(ns_l49r_yend Md lam - &3 / &4) <= exp(ns_l49r_yrel Md lam - &1 / &2)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4E_POS_ORDER) THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o el 12 o CONJUNCTS o GEN_REWRITE_RULE I [ns_a4e_hyp]) THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT1(MP (SPEC `s:real` th) (ASSUME `abs s <= &1`))) THEN
                       MP_TAC(CONJUNCT1(MP (SPEC `eta:real` th) (ASSUME `abs eta <= &1`)))) THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
    [`\x. ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x s`;
     `\x. ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`;
     `\t. ns_pv (ns_l49r_Un Md Pstar lam h) t eta pow 2 -
          ns_profE (ns_l49r_Fn Md Pstar lam h) t eta pow 2 / &2`;
     `exp(ns_l49r_yrel Md lam - &1 / &2)`; `x:real`] NS_T46A4E_TAIL_INDEP)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < t /\ exp(ns_l49r_yend Md lam - &3 / &4) <= t` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yrel Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`; `ns_l49r_Fn Md Pstar lam h`;
                  `ns_l49r_Un Md Pstar lam h`; `t:real`; `s:real`] NS_T46MF_MOM_DERIVS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4E_STRIP_IN THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o el 6 o CONJUNCTS)] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "UZ" (fun th -> REWRITE_TAC[MP (SPECL [`t:real`; `s:real`] th)
                                           (ASSUME `exp(ns_l49r_yend Md lam - &3 / &4) <= t`);
                                         MP (SPECL [`t:real`; `eta:real`] th)
                                           (ASSUME `exp(ns_l49r_yend Md lam - &3 / &4) <= t`)]) THEN
    REWRITE_TAC[ns_profE] THEN
    USE_THEN "ET" (fun th -> REWRITE_TAC[MP (SPECL [`t:real`; `s:real`] th)
                                           (ASSUME `exp(ns_l49r_yrel Md lam - &1 / &2) <= t`);
                                         MP (SPECL [`t:real`; `eta:real`] th)
                                           (ASSUME `exp(ns_l49r_yrel Md lam - &1 / &2) <= t`)]);
    MP_TAC(SPECL [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`; `ns_l49r_Fn Md Pstar lam h`;
                  `ns_l49r_Un Md Pstar lam h`; `t:real`; `eta:real`] NS_T46MF_MOM_DERIVS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4E_STRIP_IN THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN(ACCEPT_TAC o el 6 o CONJUNCTS)]]);;

(* Beyond X1 the pressure does not depend on eta.                            *)
let NS_T46A4E_PI_INDEP = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x s eta. exp(ns_l49r_yrel Md lam - &1 / &2) <= x /\ abs s <= &1 /\ abs eta <= &1
                   ==> ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x s =
                       ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "ET" o el 2 o CONJUNCTS o MATCH_MP NS_T46A4E_E_TAIL) THEN
  FIRST_ASSUM(LABEL_TAC "PD" o MATCH_MP NS_T46A4E_PI_DERIV) THEN
  FIRST_ASSUM(LABEL_TAC "LIM" o MATCH_MP NS_T46A4E_PI_LIM) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
    [`\x. ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x s`;
     `\x. ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta`;
     `\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t eta pow 2`;
     `exp(ns_l49r_yrel Md lam - &1 / &2)`; `x:real`] NS_T46A4E_TAIL_INDEP)) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "LIM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "LIM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yrel Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `ns_pv (ns_l49r_Fn Md Pstar lam h) t eta = ns_pv (ns_l49r_Fn Md Pstar lam h) t s`
    SUBST1_TAC THENL
     [USE_THEN "ET" (fun th -> REWRITE_TAC[MP (SPECL [`t:real`; `s:real`] th)
                                             (ASSUME `exp(ns_l49r_yrel Md lam - &1 / &2) <= t`);
                                           MP (SPECL [`t:real`; `eta:real`] th)
                                             (ASSUME `exp(ns_l49r_yrel Md lam - &1 / &2) <= t`)]);
      USE_THEN "PD" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    USE_THEN "PD" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Hence S_eta = Pi_eta = 0 beyond X1.                                         *)
let NS_T46A4E_S_ETA0 = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x eta. exp(ns_l49r_yrel Md lam - &1 / &2) <= x /\ abs eta <= &1
                 ==> ns_bp_deta (ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h))
                       x eta = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yrel Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4E_DETA_ZERO THEN
  MAP_EVERY EXISTS_TAC [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`;
                        `ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
                   (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)` THEN
    SIMP_TAC[ns_bp_msmooth];
    ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC NS_T46A4E_STRIP_IN THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP NS_T46A4E_S_INDEP) THEN ASM_REWRITE_TAC[]);;

let NS_T46A4E_PI_ETA0 = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x eta. exp(ns_l49r_yrel Md lam - &1 / &2) <= x /\ abs eta <= &1
                 ==> ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h))
                       x eta = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_PRESS_SMOOTH) THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yrel Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_T46A4E_PI_PETA] THEN
  MATCH_MP_TAC NS_T46A4E_DETA_ZERO THEN
  MAP_EVERY EXISTS_TAC [`V:real^2->bool`;
     `ns_l49r_Pi0 Md Pstar lam h eta + ns_momCp (ns_l49r_Fn Md Pstar lam h) x eta`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[GSYM NS_T46A4E_PRESS_MMAP; ETA_AX]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[GSYM NS_T46A4E_PRESS_VAL; ETA_AX] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP NS_T46A4E_PI_INDEP) THEN ASM_REWRITE_TAC[]);;

(* Small algebra: |a| <= k b from |a / b| <= k, b > 0; rpow scaling.         *)
let NS_T46A4E_RATIO_LE = prove
 (`!a b k. &0 < b /\ abs(a / b) <= k ==> abs a <= k * b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs a = abs(a / b) * b` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_DIV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < b ==> abs b = b`; REAL_DIV_RMUL; REAL_LT_IMP_NZ];
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let NS_T46A4E_RPOW_BOUND = prove
 (`!x r p c. &0 < x /\ x rpow (&2 + &2 * r) * p <= c
             ==> x * p <= c * x rpow (--(&1 + &2 * r)) /\
                 p <= c * x rpow (--(&1 + (&1 + &2 * r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `x * p = (x rpow (&2 + &2 * r) * p) * x rpow (--(&1 + &2 * r))` SUBST1_TAC THENL
     [MP_TAC(SPECL [`x:real`; `r:real`] NS_T46A4E_RPOW_ALG) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(x rpow (&2 + &2 * r) * p) * x rpow (--(&1 + &2 * r)) =
                    (x rpow (&2 + &2 * r) * x rpow (--(&1 + &2 * r))) * p` SUBST1_TAC THENL
       [REAL_ARITH_TAC;
        REWRITE_TAC[ASSUME `x rpow (&2 + &2 * r) * x rpow (--(&1 + &2 * r)) = x`]];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
    SUBGOAL_THEN `p = (x rpow (&2 + &2 * r) * p) * x rpow (--(&1 + (&1 + &2 * r)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(x rpow (&2 + &2 * r) * p) * x rpow (--(&1 + (&1 + &2 * r))) =
                    (x rpow (&2 + &2 * r) * x rpow (--(&1 + (&1 + &2 * r)))) * p` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
      REWRITE_TAC[REAL_ARITH `(&2 + &2 * r) + --(&1 + (&1 + &2 * r)) = &0`; RPOW_0] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]]);;

let NS_T46A4E_ETA_ALG = prove
 (`!x f g. &0 < x /\ &0 < f /\ abs g <= &3 * f
           ==> abs(&2 * x * f * g) <= &6 * (x * f pow 2) /\ abs(&2 * f * g) <= &6 * f pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&6 * (x * f pow 2) = &2 * x * f * (&3 * f)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `&6 * f pow 2 = &2 * f * (&3 * f)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[]]);;

(* On [X, X1] with l <= -r (r > 0): both eta-derivatives vanish at X1, and   *)
(* |S_eta'| <= 6 x F^2, |Pi_eta'| <= 6 F^2 with x^(2+2r) F^2 nonincreasing. *)
let NS_T46A4E_ETA_TAIL = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !eta X r. abs eta <= &1 /\ exp(ns_l49r_yend Md lam - &1 / &2) <= X /\
                   X <= exp(ns_l49r_yrel Md lam - &1 / &2) /\ &0 < r /\
                   (!x. X <= x /\ x <= exp(ns_l49r_yrel Md lam - &1 / &2)
                        ==> ns_profl (ns_l49r_Fn Md Pstar lam h) x eta <= --r)
                   ==> abs(ns_bp_deta (ns_momS (ns_l49r_Fn Md Pstar lam h)
                                               (ns_l49r_Un Md Pstar lam h)) X eta) <=
                       &6 * X pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2 / (&2 * r) /\
                       abs(ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h)
                                                (ns_l49r_Fn Md Pstar lam h)) X eta) <=
                       &6 * X * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2 / (&1 + &2 * r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_SMOOTH) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `V:real^2->bool` (LABEL_TAC "PS" o last o CONJUNCTS) o
              MATCH_MP NS_T46A4E_PRESS_SMOOTH) THEN
  FIRST_ASSUM(LABEL_TAC "UZ" o CONJUNCT1 o MATCH_MP NS_T46A4E_UN_ZERO) THEN
  FIRST_ASSUM(LABEL_TAC "SL" o MATCH_MP NS_T46A4E_SPEC_SLOPE) THEN
  FIRST_ASSUM(LABEL_TAC "MA" o MATCH_MP NS_T46A4E_MAJ_ANTI) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`exp(ns_l49r_yrel Md lam - &1 / &2)`; `eta:real`] o
              MATCH_MP NS_T46A4E_S_ETA0) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`exp(ns_l49r_yrel Md lam - &1 / &2)`; `eta:real`] o
              MATCH_MP NS_T46A4E_PI_ETA0) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < X /\ &0 < ns_pv (ns_l49r_Fn Md Pstar lam h) X eta` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yend Md lam - &1 / &2` REAL_EXP_POS_LT) THEN
    DISCH_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_yrel Md lam < ns_l49r_ytail Md lam h` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4E_POS_ORDER) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `c = X rpow (&2 + &2 * r) * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2` THEN
  SUBGOAL_THEN `&0 <= c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. X <= x /\ x <= exp(ns_l49r_yrel Md lam - &1 / &2)
        ==> &0 < x /\ exp(ns_l49r_yend Md lam - &3 / &4) <= x /\
            &0 < ns_pv (ns_l49r_Fn Md Pstar lam h) x eta /\
            abs(ns_peta (ns_l49r_Fn Md Pstar lam h) x eta) <=
            &3 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta /\
            x rpow (&2 + &2 * r) * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2 <= c`
  (LABEL_TAC "KEY") THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ns_pv (ns_l49r_Fn Md Pstar lam h) x eta` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(ns_l49r_yend Md lam - &1 / &2)` THEN
      CONJ_TAC THENL [REWRITE_TAC[REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4E_RATIO_LE THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "SL" (MP_TAC o SPECL [`x:real`; `eta:real`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `ns_l49r_yrel Md lam - &1 / &2` THEN
        CONJ_TAC THENL
         [SUBGOAL_THEN `log x <= log(exp(ns_l49r_yrel Md lam - &1 / &2))` MP_TAC THENL
           [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]; REWRITE_TAC[LOG_EXP]];
          ASM_REAL_ARITH_TAC];
        SIMP_TAC[]];
      ALL_TAC] THEN
    EXPAND_TAC "c" THEN USE_THEN "MA" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `&6 * X pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2 / (&2 * r) =
                  (&6 * c) * X rpow (--(&2 * r)) / (&2 * r)` SUBST1_TAC THENL
     [MP_TAC(SPECL [`X:real`; `r:real`] NS_T46A4E_RPOW_ALG) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)]) THEN
      EXPAND_TAC "c" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_bp_deta (ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)) X eta =
      ns_bp_deta (ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)) X eta -
      ns_bp_deta (ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h))
        (exp(ns_l49r_yrel Md lam - &1 / &2)) eta` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[REAL_SUB_RZERO]; ALL_TAC] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
      [`\x. ns_bp_deta (ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)) x eta`;
       `\x. &2 * ns_pv (ns_l49r_Un Md Pstar lam h) x eta * ns_peta (ns_l49r_Un Md Pstar lam h) x eta -
            &2 * x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta *
            ns_peta (ns_l49r_Fn Md Pstar lam h) x eta`;
       `X:real`; `exp(ns_l49r_yrel Md lam - &1 / &2)`] NS_T46A4E_TAIL_CMP)) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    USE_THEN "KEY" (MP_TAC o SPEC `x:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`; `ns_l49r_Fn Md Pstar lam h`;
                    `ns_l49r_Un Md Pstar lam h`; `x:real`; `eta:real`] NS_T46MF_MOM_DERIVS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4E_STRIP_IN THEN ASM_REAL_ARITH_TAC;
        DISCH_THEN(ACCEPT_TAC o el 7 o CONJUNCTS)];
      ALL_TAC] THEN
    USE_THEN "UZ" (fun th -> REWRITE_TAC[MP (SPECL [`x:real`; `eta:real`] th)
                                           (ASSUME `exp(ns_l49r_yend Md lam - &3 / &4) <= x`)]) THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_LZERO; REAL_ABS_NEG] THEN
    MP_TAC(SPECL [`x:real`; `r:real`; `ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2`; `c:real`]
                 NS_T46A4E_RPOW_BOUND) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`x:real`; `ns_pv (ns_l49r_Fn Md Pstar lam h) x eta`;
                  `ns_peta (ns_l49r_Fn Md Pstar lam h) x eta`] NS_T46A4E_ETA_ALG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&6 * X * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2 / (&1 + &2 * r) =
                (&6 * c) * X rpow (--(&1 + &2 * r)) / (&1 + &2 * r)` SUBST1_TAC THENL
   [MP_TAC(SPECL [`X:real`; `r:real`] NS_T46A4E_RPOW_ALG) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN EXPAND_TAC "c" THEN
    SUBGOAL_THEN `(&6 * (X rpow (&2 + &2 * r) * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2)) *
                  X rpow (--(&1 + &2 * r)) / (&1 + &2 * r) =
                  &6 * (X rpow (&2 + &2 * r) * X rpow (--(&1 + &2 * r))) *
                  ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2 / (&1 + &2 * r)` SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      REWRITE_TAC[ASSUME `X rpow (&2 + &2 * r) * X rpow (--(&1 + &2 * r)) = X`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) X eta =
    ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) X eta -
    ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h))
      (exp(ns_l49r_yrel Md lam - &1 / &2)) eta` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[REAL_SUB_RZERO]; ALL_TAC] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
    [`\x. ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta`;
     `\x. &2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta * ns_peta (ns_l49r_Fn Md Pstar lam h) x eta`;
     `X:real`; `exp(ns_l49r_yrel Md lam - &1 / &2)`] NS_T46A4E_TAIL_CMP)) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  USE_THEN "KEY" (MP_TAC o SPEC `x:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "PS" (MP_TAC o SPECL [`x:real`; `eta:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `r:real`; `ns_pv (ns_l49r_Fn Md Pstar lam h) x eta pow 2`; `c:real`]
               NS_T46A4E_RPOW_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `ns_pv (ns_l49r_Fn Md Pstar lam h) x eta`;
                `ns_peta (ns_l49r_Fn Md Pstar lam h) x eta`] NS_T46A4E_ETA_ALG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

(* |S_eta| <= 6 X^2 F^2 / lam and |Pi_eta| <= 6 X F^2 on [Xs, xc] (zero      *)
(* beyond X1; before X1 the rate is lam / 2).                                 *)
let NS_T46A4E_ETA_BOUND = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !eta X. abs eta <= &1 /\ exp(ns_l49r_yend Md lam - &1 / &2) <= X /\
                 X <= ns_l49r_xc Md lam h
                 ==> abs(ns_bp_deta (ns_momS (ns_l49r_Fn Md Pstar lam h)
                                             (ns_l49r_Un Md Pstar lam h)) X eta) <=
                     &6 * X pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2 / lam /\
                     abs(ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h)
                                              (ns_l49r_Fn Md Pstar lam h)) X eta) <=
                     &6 * X * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yend Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_yrel Md lam < ns_l49r_ytail Md lam h` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4E_POS_ORDER) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &6 * X pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2 / lam /\
                &0 <= &6 * X * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_POW_2; REAL_POW_LE; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `exp(ns_l49r_yrel Md lam - &1 / &2) <= X` THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o MATCH_MP NS_T46A4E_S_ETA0) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o MATCH_MP NS_T46A4E_PI_ETA0) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[REAL_ABS_0];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`eta:real`; `X:real`; `lam / &2`] o MATCH_MP NS_T46A4E_ETA_TAIL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `log x <= ns_l49r_yrel Md lam - &1 / &2` ASSUME_TAC THENL
     [SUBGOAL_THEN `log x <= log(exp(ns_l49r_yrel Md lam - &1 / &2))` MP_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[LOG_EXP]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o MATCH_MP NS_T46A4E_SPEC_SLOPE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&2 * lam / &2 = lam`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&6 * X * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2 / (&1 + lam)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < lam ==> &0 < &1 + lam`] THEN
  SUBGOAL_THEN `&0 <= ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2 * lam` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* Scalar bounds used in |Nm|.                                                *)
let NS_T46A4E_ABS_SCALE = prove
 (`!c eta a. &0 <= c /\ abs eta <= &1 ==> abs(c * eta * a) <= c * abs a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= c ==> abs c = c`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_T46A4E_ABS_D = prove
 (`!d a. &0 <= d /\ d <= &1 ==> abs(d * a) <= abs a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= c ==> abs c = c`] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

(* The algebra of |Nm| (Nm in the form of NS_T46A4E_QN_FORMS).                *)
let NS_T46A4E_NM_ALG = prove
 (`!h lam rho eta d s se P pe X p.
     &0 < h /\ &0 < lam /\ &0 < X /\ &0 <= p /\ &0 <= rho /\ rho < &1 /\
     abs eta <= &1 /\ &0 <= d /\ d <= &1 /\
     abs s <= X pow 2 * p / (&2 * h * (&1 - rho) pow 2) /\
     abs se <= &6 * X pow 2 * p / lam /\
     abs P <= X * p / ((&1 + &2 * h) * (&1 - rho) pow 2) /\
     abs pe <= &6 * X * p
     ==> abs((&4 * h * eta * s - d * se) / X + &4 * (&1 / &2 + h) * eta * P - d * pe) <=
         &4 * (X * p) / (&1 - rho) pow 2 + &6 * (X * p) / lam + &6 * (X * p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(h = &0) /\ ~(&1 - rho = &0) /\ ~((&1 - rho) pow 2 = &0) /\
                ~(&1 + &2 * h = &0) /\ ~(X = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `u = (X * p) / (&1 - rho) pow 2` THEN
  SUBGOAL_THEN `abs((&4 * h) * eta * s) <= (&4 * h) * abs s /\
                abs((&4 * (&1 / &2 + h)) * eta * P) <= (&4 * (&1 / &2 + h)) * abs P /\
                abs(d * se) <= abs se /\ abs(d * pe) <= abs pe` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4E_ABS_SCALE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4E_ABS_SCALE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4E_ABS_D THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4E_ABS_D THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&4 * h) * abs s <= &2 * X * u` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * X * u = (&4 * h) * (X pow 2 * p / (&2 * h * (&1 - rho) pow 2))`
    SUBST1_TAC THENL
     [EXPAND_TAC "u" THEN
      MAP_EVERY UNDISCH_TAC [`~(h = &0)`; `~(&1 - rho = &0)`; `~((&1 - rho) pow 2 = &0)`] THEN
      CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&4 * (&1 / &2 + h)) * abs P <= &2 * u` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * u = (&4 * (&1 / &2 + h)) * (X * p / ((&1 + &2 * h) * (&1 - rho) pow 2))`
    SUBST1_TAC THENL
     [EXPAND_TAC "u" THEN
      MAP_EVERY UNDISCH_TAC [`~(&1 + &2 * h = &0)`; `~(&1 - rho = &0)`;
                             `~((&1 - rho) pow 2 = &0)`] THEN
      CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&4 * h * eta * s - d * se) / X) <= &2 * u + &6 * (X * p) / lam`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_DIV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < X ==> abs X = X`; REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `(&2 * u + &6 * (X * p) / lam) * X = &2 * X * u + &6 * X pow 2 * p / lam`
    SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs(&4 * h * eta * s) = abs((&4 * h) * eta * s)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(&4 * (&1 / &2 + h) * eta * P) = abs((&4 * (&1 / &2 + h)) * eta * P)`
  SUBST1_TAC THENL [AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* |Nm| <= 4 E^2 / lam on [Xs, xc].                                            *)
let NS_T46A4E_NM_BOUND = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !eta X. abs eta <= &1 /\ exp(ns_l49r_yend Md lam - &1 / &2) <= X /\
                 X <= ns_l49r_xc Md lam h
                 ==> abs(ns_bp_Nm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)
                           (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h))
                           X eta) <=
                     &4 * ns_profE (ns_l49r_Fn Md Pstar lam h) X eta pow 2 / lam`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_POS) THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_l49r_yend Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_dd eta /\ ns_dd eta <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_dd] THEN
    MP_TAC(SPECL [`eta:real`; `&1`] REAL_LE_SQUARE_ABS) THEN
    REWRITE_TAC[REAL_ABS_NUM; REAL_POW_ONE] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`;
    `ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)`] o
    MATCH_MP NS_T46A4E_QN_FORMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`eta:real`; `X:real`] o MATCH_MP NS_T46A4E_S_BOUND) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`eta:real`; `X:real`] o MATCH_MP NS_T46A4E_PI_BOUND) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`eta:real`; `X:real`] o MATCH_MP NS_T46A4E_ETA_BOUND) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `lam:real`; `ns_l49r_rho h`; `eta:real`; `ns_dd eta`;
                `ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) X eta`;
                `ns_bp_deta (ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h))
                   X eta`;
                `ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h))
                   X eta`;
                `ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h))
                   X eta`;
                `X:real`; `ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2`] NS_T46A4E_NM_ALG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_profE (ns_l49r_Fn Md Pstar lam h) X eta pow 2 =
                &2 * (X * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_profE; REAL_POW_MUL] THEN
    SUBGOAL_THEN `sqrt(&2 * X) pow 2 = &2 * X` SUBST1_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `q = X * ns_pv (ns_l49r_Fn Md Pstar lam h) X eta pow 2` THEN
  SUBGOAL_THEN `&0 <= q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `q / (&1 - ns_l49r_rho h) pow 2 <= &2 * q` ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 / &2 <= (&1 - ns_l49r_rho h) pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `ns_l49r_rho h` REAL_LE_SQUARE) THEN REWRITE_TAC[REAL_POW_2] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (&1 - ns_l49r_rho h) pow 2` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `&0 <= q * ((&1 - ns_l49r_rho h) pow 2 - &1 / &2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1000 * q <= q / lam` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN `&0 <= q * (&1 - &1000 * lam)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`q / (&1 - ns_l49r_rho h) pow 2 <= &2 * q`; `&1000 * q <= q / lam`;
                         `&0 <= q`] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f8: the cone on [xv, xc] and the amplitude at xc.  On [xv, xc]: *)
(* bs = 0 (U = 0), a = 2 - 2 l >= 2 + 2h, Qm >= rho (lam / 60 before Xre),   *)
(* E <= 2 A(log x), so |w| = |Nm| / (E Qm) <= 4 E / (lam Qm) is small; the   *)
(* cone holds with c0 = rho and Bd = 6 + K.                                  *)
(* ========================================================================= *)

(* E = A Sh bf with Sh in [1/2, 1] and bf in [1 - d, 1 + d].                  *)
let NS_T46A4E_PROD3 = prove
 (`!A S B d. &0 < A /\ &1 / &2 <= S /\ S <= &1 /\ &1 - d <= B /\ B <= &1 + d /\
             &0 <= d /\ d <= &1 / &4
             ==> &0 < A * S * B /\ A * S * B <= &2 * A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `S * B <= &1 * (&1 + d)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let NS_T46A4E_E_UP = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x s. &0 < x /\ log x <= ns_l49r_ytail Md lam h + &1 /\ abs s <= &1
               ==> &0 < ns_profE (ns_l49r_Fn Md Pstar lam h) x s /\
                   ns_profE (ns_l49r_Fn Md Pstar lam h) x s <=
                   &2 * ns_l49r_A Md Pstar lam h (log x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `s:real` o el 10 o CONJUNCTS o GEN_REWRITE_RULE I [ns_a4e_hyp]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o el 16 o CONJUNCTS o GEN_REWRITE_RULE I [ns_a4e_hyp]) THEN
  MP_TAC(SPECL [`lam:real`; `K:real`] NS_T46A4E_LAM_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[NS_T46A4E_FN_EQ; ns_l49r_FT; NS_T46A4A_FMAP] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_a1 Md Pstar lam h`;
                `ns_l49r_a2 Md Pstar lam h`; `log x`; `s:real`] NS_T46A4E_ET_LOCAL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NS_T46A4E_PROD3 THEN EXISTS_TAC `lam pow 20` THEN
  ASM_SIMP_TAC[NS_T46A4E_A_POS; NS_T46A4E_SH_BOUNDS] THEN
  MATCH_MP_TAC NS_T46A4E_BF_BOUNDS THEN ASM_REWRITE_TAC[]);;

(* On [xv, xc]: E <= 2 A(yend) and, beyond e^yre, E <= 2 A(yre).              *)
let NS_T46A4E_E_SMALL = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x s. ns_l49r_xv Md lam <= x /\ x <= ns_l49r_xc Md lam h /\ abs s <= &1
               ==> &0 < ns_profE (ns_l49r_Fn Md Pstar lam h) x s /\
                   ns_profE (ns_l49r_Fn Md Pstar lam h) x s <=
                   &2 * (Pstar * exp((ns_l49r_Td Md + &2) / &10)) * lam pow 30 /\
                   (ns_l49r_yre Md lam h <= log x
                    ==> ns_profE (ns_l49r_Fn Md Pstar lam h) x s <=
                        &2 * Pstar * exp(&1 / &10) * h pow 6)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  SUBGOAL_THEN `&0 < x /\ ns_l49r_yend Md lam <= log x /\ log x <= ns_l49r_ytail Md lam h - &4`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`ns_l49r_yend Md lam`; `x:real`] NS_T46A4E_LOG_GE) THEN
    REWRITE_TAC[GSYM ns_l49r_xv] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `log x <= log(exp(ns_l49r_ytail Md lam h - &4))` MP_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[GSYM ns_l49r_xc]; REWRITE_TAC[LOG_EXP]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_POS_ORDER) THEN
  SUBGOAL_THEN `ns_l49r_yend Md lam <= ns_l49r_yre Md lam h` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th)))) THEN
  SUBGOAL_THEN `&1 <= ns_l49r_yend Md lam` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < ns_l49r_Td Md` MP_TAC THENL
     [REWRITE_TAC[ns_l49r_Td] THEN MP_TAC(SPEC `Md:real` REAL_EXP_POS_LT) THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `s:real`] o MATCH_MP NS_T46A4E_E_UP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4E_A_EST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "AM") STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [USE_THEN "AM" (MP_TAC o SPECL [`ns_l49r_yend Md lam`; `log x`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ns_l49r_A Md Pstar lam h (ns_l49r_yend Md lam) <=
                 Pstar * exp((ns_l49r_Td Md + &2) / &10) * lam pow 30` THEN
    UNDISCH_TAC `ns_profE (ns_l49r_Fn Md Pstar lam h) x s <=
                 &2 * ns_l49r_A Md Pstar lam h (log x)` THEN
    REAL_ARITH_TAC;
    DISCH_TAC THEN
    USE_THEN "AM" (MP_TAC o SPECL [`ns_l49r_yre Md lam h`; `log x`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ns_l49r_A Md Pstar lam h (ns_l49r_yre Md lam h) <=
                 Pstar * exp(&1 / &10) * h pow 6` THEN
    UNDISCH_TAC `ns_profE (ns_l49r_Fn Md Pstar lam h) x s <=
                 &2 * ns_l49r_A Md Pstar lam h (log x)` THEN
    REAL_ARITH_TAC]);;

(* On [xv, xc]: Qm >= rho, and Qm >= lam / 60 before e^yre.                   *)
let NS_T46A4E_Q_LOW = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x eta. ns_l49r_xv Md lam <= x /\ x <= ns_l49r_xc Md lam h /\ abs eta <= &1
                 ==> ns_l49r_rho h <=
                     ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta /\
                     (log x <= ns_l49r_yre Md lam h
                      ==> lam / &60 <=
                          ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)
                            x eta)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_POS) THEN
  SUBGOAL_THEN `&0 < &1 - ns_l49r_rho h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_rho h <= lam / &60 /\
                ns_l49r_rho h <= ns_l49r_rho h / (&1 - ns_l49r_rho h)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[ns_l49r_rho] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN `&0 <= ns_l49r_rho h * ns_l49r_rho h` MP_TAC THENL
     [REWRITE_TAC[REAL_LE_SQUARE]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x /\ ns_l49r_yend Md lam <= log x` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`ns_l49r_yend Md lam`; `x:real`] NS_T46A4E_LOG_GE) THEN
    REWRITE_TAC[GSYM ns_l49r_xv] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `log x <= ns_l49r_yrel Md lam` THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`eta:real`; `x:real`] o MATCH_MP NS_T46A4E_Q_LOW1) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `log x <= ns_l49r_yre Md lam h` THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`eta:real`; `x:real`] o MATCH_MP NS_T46A4E_Q_LOW2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `exp(ns_l49r_yrel Md lam) <= exp(log x)` MP_TAC THENL
       [REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[EXP_LOG]];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o MATCH_MP NS_T46A4E_Q_LOW3) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `exp(ns_l49r_yre Md lam h) <= exp(log x)` MP_TAC THENL
     [REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[EXP_LOG]];
    ASM_REAL_ARITH_TAC]);;

(* The algebra of w = Nm / (E Qm): 10 K |w| <= 1 from 40 K E <= lam Qm.        *)
let NS_T46A4E_W_ALG = prove
 (`!N E Q lam K. &0 < E /\ &0 < Q /\ &0 < lam /\ &0 <= K /\
                 abs N <= &4 * E pow 2 / lam /\ &40 * K * E <= lam * Q
                 ==> &10 * K * abs(N / (E * Q)) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < E * Q` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  SUBGOAL_THEN `&10 * K * abs N / (E * Q) = (&10 * K * abs N) / (E * Q)` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
  SUBGOAL_THEN `&10 * K * abs N <= &10 * K * (&4 * E pow 2 / lam)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&10 * K * (&4 * E pow 2 / lam) <= E * Q` MP_TAC THENL
   [SUBGOAL_THEN `&10 * K * (&4 * E pow 2 / lam) = (E * (&40 * K * E)) / lam` SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `E * (&40 * K * E) <= E * (lam * Q)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

(* 40 K E <= lam Qm before e^yre (E <= 2 G lam^30, Qm >= lam / 60).            *)
let NS_T46A4E_CASEA_ALG = prove
 (`!K G lam E Q. &0 <= K /\ &0 <= G /\ &0 < lam /\ lam <= &1 /\
                 &5000 * K * G * lam <= &1 /\ E <= &2 * G * lam pow 30 /\ lam / &60 <= Q
                 ==> &40 * K * E <= lam * Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&40 * K * E <= &40 * K * (&2 * G * lam pow 30)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(K * G * lam) * lam pow 29 <= (&1 / &5000) * lam pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `lam * lam / &60 <= lam * Q` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(SPEC `lam:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC);;

(* 40 K E <= lam Qm beyond e^yre (E <= 2 Pstar e^(1/10) h^6, Qm >= h / 1000).  *)
let NS_T46A4E_CASEB_ALG = prove
 (`!K P c h lam E Q. &0 <= K /\ &0 <= P /\ &0 <= c /\ c <= &2 /\ &0 < h /\ h <= &1 / &100 /\
                     &4 * h <= lam /\ &10000 * K * P * h <= &1 /\
                     E <= &2 * P * c * h pow 6 /\ h / &1000 <= Q
                     ==> &40 * K * E <= lam * Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&40 * K * E <= &40 * K * (&2 * P * c * h pow 6)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h pow 2 /\ &0 <= h pow 5 /\ h pow 3 <= (&1 / &100) pow 3`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(K * P * h) * (c * h pow 5) <= (&1 / &10000) * (&2 * h pow 5)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `h pow 3 * h pow 2 <= (&1 / &100) pow 3 * h pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lam * h / &1000 <= lam * Q /\ (&4 * h) * h / &1000 <= lam * h / &1000`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* On [xv, xc]: Qm >= rho and 10 K |p2 / p1| <= 1.                              *)
let NS_T46A4E_W_BOUND = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x eta. ns_l49r_xv Md lam <= x /\ x <= ns_l49r_xc Md lam h /\ abs eta <= &1
                 ==> ns_l49r_rho h <=
                     ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta /\
                     &10 * K *
                     abs(ns_bp_ps2m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)
                           (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h))
                           x eta /
                         ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)
                           x eta) <= &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o el 17 o CONJUNCTS o GEN_REWRITE_RULE I [ns_a4e_hyp]) THEN
  FIRST_ASSUM(ASSUME_TAC o el 18 o CONJUNCTS o GEN_REWRITE_RULE I [ns_a4e_hyp]) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o MATCH_MP NS_T46A4E_Q_LOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o MATCH_MP NS_T46A4E_E_SMALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ exp(ns_l49r_yend Md lam - &1 / &2) <= x` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(ns_l49r_yend Md lam - &1 / &2) <= ns_l49r_xv Md lam` MP_TAC THENL
     [REWRITE_TAC[ns_l49r_xv; REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `ns_l49r_yend Md lam - &1 / &2` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`eta:real`; `x:real`] o MATCH_MP NS_T46A4E_NM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46A4T_LH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `ns_l49r_Fn Md Pstar lam h`; `ns_l49r_Un Md Pstar lam h`;
                 `ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)`;
                 `x:real`; `eta:real`] NS_T46A4T_W_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `&0 <= Pstar * exp((ns_l49r_Td Md + &2) / &10) /\ &0 <= exp(&1 / &10) /\
                exp(&1 / &10) <= &2 /\ ns_l49r_rho h = h / &1000` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE];
      REWRITE_TAC[REAL_EXP_POS_LE];
      MP_TAC(SPEC `&1 / &10` REAL_EXP_BOUND_LEMMA) THEN REAL_ARITH_TAC;
      REWRITE_TAC[ns_l49r_rho]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4E_W_ALG THEN EXISTS_TAC `lam:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  ASM_CASES_TAC `log x <= ns_l49r_yre Md lam h` THENL
   [MATCH_MP_TAC NS_T46A4E_CASEA_ALG THEN
    EXISTS_TAC `Pstar * exp((ns_l49r_Td Md + &2) / &10)` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_T46A4E_CASEB_ALG THEN
    MAP_EVERY EXISTS_TAC [`Pstar:real`; `exp(&1 / &10)`; `h:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46A4E_DIV0 = prove
 (`!a. &0 / a = &0`,
  REWRITE_TAC[real_div; REAL_MUL_LZERO]);;

(* The cone conditions at a point with bs = 0 (c0 = rho, Bd = 6 + K).          *)
let NS_T46A4E_CONE_ALG = prove
 (`!a w p1 rho K.
     &1 <= K /\ &0 < rho /\ rho <= &1 / &1000 /\ rho <= p1 /\ rho <= a - &2 /\
     a - &2 <= &4 + K / &50 /\ &10 * K * abs w <= &1
     ==> rho <= p1 /\ rho <= a /\ abs a <= &6 + K /\ abs(&0) <= &6 + K /\ abs w <= &6 + K /\
         rho <= a - &0 * w /\
         rho <= &2 - (&2 * &0 * w + &0 pow 2 / a + (a - &2) * w pow 2) /\
         rho <= (a + &0 pow 2 / a) - &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_0; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ARITH `&0 pow 2 = &0`;
              NS_T46A4E_DIV0; REAL_SUB_RZERO; REAL_ADD_RID; REAL_ADD_LID] THEN
  SUBGOAL_THEN `abs w <= &1 / &10 /\ K * abs w <= &1 / &10` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= (K - &1) * abs w` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a - &2) * w pow 2 <= &1 / &20` ASSUME_TAC THENL
   [SUBGOAL_THEN `w pow 2 = abs w * abs w` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_2; REAL_POW2_ABS]; ALL_TAC] THEN
    SUBGOAL_THEN `(a - &2) * (abs w * abs w) <= (&5 * K) * (abs w * abs w)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_SQUARE] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(K * abs w) * abs w <= (&1 / &10) * (&1 / &10)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* p1 = x Qm / Lh >= Qm for x >= 1 and Lh in [1/2, 1].                          *)
let NS_T46A4E_P1_ALG = prove
 (`!x Q L rho. &1 <= x /\ &1 / &2 <= L /\ L <= &1 /\ rho <= Q /\ &0 < rho
               ==> rho <= x * Q / L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Q <= Q / L` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&1 / &2 <= L ==> &0 < L`] THEN
    SUBGOAL_THEN `&0 <= Q * (&1 - L)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 * Q / L <= x * Q / L` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* The cone at a point of [xv, xc].                                            *)
let NS_T46A4E_CONE_PT = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> !x eta. ns_l49r_xv Md lam <= x /\ x <= ns_l49r_xc Md lam h /\ abs eta <= &1
                 ==> let a = ns_profa (ns_l49r_Fn Md Pstar lam h) x eta
                     and bs = ns_profbs (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta
                     and p1 = ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)
                                x eta
                     and p2 = ns_bp_ps2m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)
                                (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h)
                                             (ns_l49r_Fn Md Pstar lam h)) x eta in
                     ns_l49r_rho h <= p1 /\ ns_l49r_rho h <= a /\ abs a <= &6 + K /\
                     abs bs <= &6 + K /\ abs(p2 / p1) <= &6 + K /\
                     ns_l49r_rho h <= a - bs * (p2 / p1) /\
                     ns_l49r_rho h <=
                     &2 - (&2 * bs * (p2 / p1) + bs pow 2 / a + (a - &2) * (p2 / p1) pow 2) /\
                     (ns_l49r_xgood Md <= x ==> ns_l49r_rho h <= (a + bs pow 2 / a) - &2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_POS) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o MATCH_MP NS_T46A4E_W_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= x /\ exp(ns_l49r_yend Md lam - &3 / &4) < x /\
                exp(ns_l49r_yend Md lam - &1 / &2) <= x /\
                log x < ns_l49r_ytail Md lam h + &1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= ns_l49r_yend Md lam` ASSUME_TAC THENL
     [REWRITE_TAC[ns_l49r_yend; ns_l49r_yps; ns_l49r_Td; ns_l49r_Tw] THEN
      MP_TAC(SPEC `Md:real` REAL_EXP_POS_LT) THEN
      MP_TAC(SPECL [`&13`; `lam:real`] REAL_LT_DIV) THEN
      SUBGOAL_THEN `&0 <= log(inv lam)` MP_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `exp(ns_l49r_yend Md lam - &3 / &4) < ns_l49r_xv Md lam /\
                  exp(ns_l49r_yend Md lam - &1 / &2) <= ns_l49r_xv Md lam /\
                  &1 <= ns_l49r_xv Md lam` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ns_l49r_xv; REAL_EXP_MONO_LT; REAL_EXP_MONO_LE] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46A4T_EXP_GE1 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `log(ns_l49r_xc Md lam h)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ns_l49r_xc; LOG_EXP] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_profbs (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta = &0`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_profbs] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o CONJUNCT2 o MATCH_MP NS_T46A4E_UN_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_MUL_RZERO; NS_T46A4E_DIV0];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o MATCH_MP NS_T46A4E_SLOPE_H) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o MATCH_MP NS_T46A4E_SPEC_SLOPE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_profa (ns_l49r_Fn Md Pstar lam h) x eta =
                &2 - &2 * ns_profl (ns_l49r_Fn Md Pstar lam h) x eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_profa; ns_profl] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_rho h <=
                ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_ps1m] THEN MATCH_MP_TAC NS_T46A4E_P1_ALG THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46A4T_LH THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns_profa (ns_l49r_Fn Md Pstar lam h) x eta`;
                `ns_bp_ps2m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)
                   (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta /
                 ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`;
                `ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`;
                `ns_l49r_rho h`; `K:real`] NS_T46A4E_CONE_ALG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_l49r_rho] THEN ASM_REAL_ARITH_TAC;
    SIMP_TAC[]]);;

(* The amplitude at xc: cex xc^(-1/2-h) = E(xc) / (1 - rho) <= rho h.          *)
let NS_T46A4E_AMP_ALG = prove
 (`!P c h r Z E. &0 <= P /\ &0 <= c /\ c <= &2 /\ &0 < h /\ h <= &1 / &100 /\
                 &10000 * P * h <= &1 /\ &0 <= r /\ r <= &1 / &10 /\ &0 <= Z /\
                 (&1 - r) * Z = E /\ E <= &2 * P * c * h pow 6
                 ==> Z <= (h / &1000) * h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `r * Z <= (&1 / &10) * Z` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h pow 2 /\ &0 <= h pow 5 /\ &0 <= h pow 6 /\
                h pow 3 <= (&1 / &100) pow 3` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&2 - c) * (P * h pow 6)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P * h) * h pow 5 <= (&1 / &10000) * h pow 5` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `h pow 3 * h pow 2 <= (&1 / &100) pow 3 * h pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46A4E_AMP = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> ns_l49r_cex Md Pstar lam h * ns_l49r_xc Md lam h rpow (--(&1 / &2 + h)) <=
         ns_l49r_rho h * h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_HYP_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o el 18 o CONJUNCTS o GEN_REWRITE_RULE I [ns_a4e_hyp]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4E_POS_ORDER) THEN
  SUBGOAL_THEN `exp(ns_l49r_yre Md lam h) <= ns_l49r_xc Md lam h /\
                ns_l49r_yre Md lam h <= log(ns_l49r_xc Md lam h) /\
                &0 < ns_l49r_xc Md lam h`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_xc; LOG_EXP; REAL_EXP_MONO_LE; REAL_EXP_POS_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th)))) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ns_l49r_xc Md lam h`; `&0`] o el 1 o CONJUNCTS o
              MATCH_MP NS_T46A4E_E_TAIL) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ns_l49r_xc Md lam h`; `&0`] o MATCH_MP NS_T46A4E_E_SMALL) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ABS_0; REAL_POS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&10000 * Pstar * h <= &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= (K - &1) * (Pstar * h)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(&1 / &10) <= &2 /\ &0 <= exp(&1 / &10) /\
                &0 <= ns_l49r_cex Md Pstar lam h * ns_l49r_xc Md lam h rpow (--(&1 / &2 + h))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC NS_T46A4T_NUMS THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_EXP_POS_LE];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; RPOW_POS_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_rho] THEN
  MATCH_MP_TAC NS_T46A4E_AMP_ALG THEN
  MAP_EVERY EXISTS_TAC [`Pstar:real`; `exp(&1 / &10)`; `ns_l49r_rho h`;
                        `ns_profE (ns_l49r_Fn Md Pstar lam h) (ns_l49r_xc Md lam h) (&0)`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* The cone and the amplitude at fixed parameters, from the hypotheses.       *)
let NS_T46A4E_CONE_FIXED = prove
 (`!K Md Pstar lam h e.
     ns_a4e_hyp K Md Pstar lam h e
     ==> ns_l49r_cone h (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)
                      (ns_l49r_Un Md Pstar lam h) (ns_l49r_xgood Md)
                      (ns_l49r_xv Md lam) (ns_l49r_xc Md lam h) /\
         ns_l49r_cex Md Pstar lam h * ns_l49r_xc Md lam h rpow (--(&1 / &2 + h)) <=
         ns_l49r_rho h * h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM(ACCEPT_TAC o MATCH_MP NS_T46A4E_AMP)] THEN
  REWRITE_TAC[ns_l49r_cone] THEN
  MAP_EVERY EXISTS_TAC [`ns_l49r_rho h`; `&6 + K`] THEN
  CONJ_TAC THENL [FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4E_HYP_POS) THEN SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `eta:real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:real`; `eta:real`] o MATCH_MP NS_T46A4E_CONE_PT) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE SINGLE USE OF CONE_B (NS_T46L49R_CONE_B of ns_t46_a4d.ml): the cone  *)
(* on [e^yps, xv] gives p1 > 0 at Xs = e^(yend - 1/2), the start point of    *)
(* the forward Q-comparison (NS_T46A4E_G_XS).  Re-check this lemma if CONE_B *)
(* is restated.                                                              *)
(* ------------------------------------------------------------------------- *)
let NS_T46A4E_CONEB_P1 = prove
 (`!Md Pstar lam h.
     &0 < lam /\ lam < &1 / &1000 /\
     ns_l49r_cone h (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)
                  (ns_l49r_Un Md Pstar lam h) (ns_l49r_xgood Md)
                  (exp(ns_l49r_yps Md lam)) (ns_l49r_xv Md lam)
     ==> !eta. abs eta <= &1
               ==> &0 < ns_bp_ps1m h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)
                                   (exp(ns_l49r_yend Md lam - &1 / &2)) eta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49r_cone] THEN STRIP_TAC THEN
  X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 / &2 <= &13 / lam` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`exp(ns_l49r_yend Md lam - &1 / &2)`; `eta:real`]) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ns_l49r_xv; REAL_EXP_MONO_LE] THEN
    REWRITE_TAC[ns_l49r_yend] THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* The shape constant fixed once and for all.                                   *)
let ns_a4e_K0 = new_definition
 `ns_a4e_K0 = @K. ns_a4e_K K`;;

let NS_T46A4E_K0 = prove
 (`ns_a4e_K ns_a4e_K0 /\ &1 <= ns_a4e_K0`,
  SUBGOAL_THEN `ns_a4e_K ns_a4e_K0` (fun th -> REWRITE_TAC[th] THEN MP_TAC th) THENL
   [REWRITE_TAC[ns_a4e_K0] THEN CONV_TAC SELECT_CONV THEN ACCEPT_TAC NS_T46A4E_K_EXISTS;
    SIMP_TAC[ns_a4e_K]]);;

let NS_T46A4E_GE1_MUL = prove
 (`!x y. &1 <= x /\ &1 <= y ==> &1 <= x * y`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`&1`; `x:real`; `&1`; `y:real`] REAL_LE_MUL2) THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID]);;

(* The regime: the explicit smallness conditions of ns_a4e_hyp.                *)
let NS_T46A4E_THR = prove
 (`ns_l49r_ev (\Md Pstar lam h.
     &0 < Md /\ &1 <= Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &4 * h < lam /\
     h < &1 / &100 /\ &64 * ns_a4e_K0 * lam <= &1 /\
     &5000 * ns_a4e_K0 * Pstar * exp((ns_l49r_Td Md + &2) / &10) * lam <= &1 /\
     &10000 * ns_a4e_K0 * Pstar * h <= &1)`,
  MP_TAC NS_T46A4E_K0 THEN STRIP_TAC THEN
  REWRITE_TAC[ns_l49r_ev] THEN
  EXISTS_TAC `&1` THEN X_GEN_TAC `Md:real` THEN DISCH_TAC THEN
  EXISTS_TAC `&1` THEN X_GEN_TAC `Pstar:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= exp((ns_l49r_Td Md + &2) / &10)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4T_EXP_GE1 THEN REWRITE_TAC[ns_l49r_Td] THEN
    MP_TAC(SPEC `Md:real` REAL_EXP_POS_LT) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `E1 = exp((ns_l49r_Td Md + &2) / &10)` THEN
  SUBGOAL_THEN `&1 <= ns_a4e_K0 * Pstar /\ &1 <= Pstar * E1 /\ &1 <= ns_a4e_K0 * Pstar * E1 /\
                ns_a4e_K0 * &1 <= ns_a4e_K0 * Pstar * E1` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4E_GE1_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46A4E_GE1_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46A4E_GE1_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46A4E_GE1_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46A4E_GE1_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `inv(&5000 * ns_a4e_K0 * Pstar * E1)` THEN
  CONJ_TAC THENL [REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `lam:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&5000 * ns_a4e_K0 * Pstar * E1) * lam < &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `(&5000 * ns_a4e_K0 * Pstar * E1) * inv(&5000 * ns_a4e_K0 * Pstar * E1) = &1`
    (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THENL
     [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_a4e_K0 * lam /\ &0 <= (ns_a4e_K0 - &1) * lam /\
                &0 <= (ns_a4e_K0 * Pstar * E1 - ns_a4e_K0 * &1) * lam`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `min (lam / &4) (inv(&10000 * ns_a4e_K0 * Pstar))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN; REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `h:real` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&10000 * ns_a4e_K0 * Pstar) * h < &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `(&10000 * ns_a4e_K0 * Pstar) * inv(&10000 * ns_a4e_K0 * Pstar) = &1`
    (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THENL
     [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (ns_a4e_K0 * Pstar - &1) * h` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* NS_T46L49R_CONE_C ((A.31), (A.17)).                                       *)
(* ------------------------------------------------------------------------- *)
let NS_T46L49R_CONE_C = prove
 (`ns_l49r_ev (\Md Pstar lam h.
     ns_l49r_cone h (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)
                  (ns_l49r_Un Md Pstar lam h) (ns_l49r_xgood Md)
                  (ns_l49r_xv Md lam) (ns_l49r_xc Md lam h) /\
     ns_l49r_cex Md Pstar lam h * ns_l49r_xc Md lam h rpow (--(&1 / &2 + h)) <=
     ns_l49r_rho h * h)`,
  MP_TAC(MATCH_MP NS_T46A4T_EV_AND
          (CONJ NS_T46L49R_MOMENTS
                (MATCH_MP NS_T46A4T_EV_AND
                   (CONJ NS_T46L49R_PRESSURE
                         (MATCH_MP NS_T46A4T_EV_AND (CONJ NS_T46L49R_CONE_B NS_T46A4E_THR)))))) THEN
  MATCH_MP_TAC NS_T46A4T_EV_MONO THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46A4E_CONE_FIXED THEN
  MAP_EVERY EXISTS_TAC [`ns_a4e_K0`; `e:real`] THEN
  REWRITE_TAC[ns_a4e_hyp; NS_T46A4E_K0] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `&9 / &10`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ASM_MESON_TAC[];
    MATCH_MP_TAC NS_T46A4E_CONEB_P1 THEN ASM_REWRITE_TAC[]]);;

