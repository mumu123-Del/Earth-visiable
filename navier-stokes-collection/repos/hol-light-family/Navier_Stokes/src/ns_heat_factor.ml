needs "src/ns_smooth_elem.ml";;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* The heat factor H of paper Lemma A.6 (unit ns_heat_factor).               *)
(*   H(Z) = N(Z) / N(0), N(Z) = integral over v >= 0 of                      *)
(*          exp(-v) v^h (1 + Z v)^(-h),  so that N(0) = Gamma(1+h).          *)
(* Part 0: generic differentiation under the integral sign with an           *)
(* integrable majorant independent of the parameter.  The parameter ranges   *)
(* over a real interval (one-sided derivatives at its endpoints), the        *)
(* integration domain is arbitrary; the special case of an improper          *)
(* integral over [0,oo) with a parameter in a closed half-line is            *)
(* NS_HAS_REAL_DERIVATIVE_IMPROPER_INTEGRAL.                                 *)
(* ========================================================================= *)

(* Sequential characterisation of real limits within a set.                  *)

let NS_REALLIM_WITHINREAL_SEQUENTIALLY = prove
 (`!f:real->real l a s.
        (f ---> l) (atreal a within s) <=>
        !x. (!n. x n IN s DELETE a) /\ (x ---> a) sequentially
            ==> ((f o x) ---> l) sequentially`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REALLIM_WITHINREAL_WITHIN; TENDSTO_REAL; LIM_WITHIN_SEQUENTIALLY] THEN
  GEN_REWRITE_TAC LAND_CONV [FORALL_LIFT_FUN] THEN
  REWRITE_TAC[o_DEF; LIFT_DROP; IN_DELETE; IN_IMAGE_LIFT_DROP; LIFT_EQ]);;

let NS_IS_REALINTERVAL_BETWEEN = prove
 (`!s x y d. is_realinterval s /\ x IN s /\ y IN s /\ &0 <= d /\ d <= &1
             ==> x + (y - x) * d IN s`,
  REWRITE_TAC[is_realinterval] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  DISJ_CASES_TAC (REAL_ARITH `x <= y \/ y <= x`) THENL
   [SUBGOAL_THEN `&0 <= (y - x) * d /\ (y - x) * d <= (y - x) * &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`x:real`; `y:real`];
    SUBGOAL_THEN `&0 <= (x - y) * d /\ (x - y) * d <= (x - y) * &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`y:real`; `x:real`]] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* Differentiation under the integral sign, general form.  The integrable  *)
(* majorant g bounds the parameter derivative uniformly; s is a real       *)
(* interval with at least two points.                                       *)

let NS_HAS_REAL_DERIVATIVE_INTEGRAL_DOMINATED = prove
 (`!f:real->real->real f' g s t.
        is_realinterval s /\
        (!x. x IN s ==> f x real_integrable_on t) /\
        g real_integrable_on t /\
        (!x v. x IN s /\ v IN t
               ==> ((\x. f x v) has_real_derivative f' x v)
                   (atreal x within s)) /\
        (!x v. x IN s /\ v IN t ==> abs(f' x v) <= g v)
        ==> !x. x IN s /\ (?y. y IN s /\ ~(y = x))
                ==> f' x real_integrable_on t /\
                    ((\x. real_integral t (f x)) has_real_derivative
                     real_integral t (f' x)) (atreal x within s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ivl") (CONJUNCTS_THEN2
    (LABEL_TAC "fint") (CONJUNCTS_THEN2 (LABEL_TAC "gint")
    (CONJUNCTS_THEN2 (LABEL_TAC "der") (LABEL_TAC "bd"))))) THEN
  X_GEN_TAC `x:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `y0:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!y v. y IN s /\ v IN t
          ==> abs((f:real->real->real) y v - f x v) <= g v * abs(y - x)`
  (LABEL_TAC "lip") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
      [`\z. (f:real->real->real) z v`; `\z. (f':real->real->real) z v`;
       `s:real->bool`; `(g:real->real) v`] REAL_DIFFERENTIABLE_BOUND)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o SPECL [`y:real`; `x:real`]) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:num->real.
        (!n. y n IN s DELETE x) /\ (y ---> x) sequentially
        ==> (f':real->real->real) x real_integrable_on t /\
            ((\n. (real_integral t ((f:real->real->real) (y n)) -
                   real_integral t (f x)) / (y n - x)) --->
             real_integral t (f' x)) sequentially`
  (LABEL_TAC "seq") THENL
   [X_GEN_TAC `y:num->real` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. (real_integral t ((f:real->real->real) ((y:num->real) n)) -
           real_integral t (f x)) / (y n - x) =
          real_integral t (\v. (f (y n) v - f x v) / (y n - x))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[real_div] THEN
      ASM_SIMP_TAC[REAL_INTEGRAL_RMUL; REAL_INTEGRABLE_SUB; REAL_INTEGRAL_SUB;
                   ETA_AX];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\n v. ((f:real->real->real) ((y:num->real) n) v - f x v) / (y n - x)`;
      `(f':real->real->real) x`; `g:real->real`; `t:real->bool`]
     REAL_DOMINATED_CONVERGENCE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN REWRITE_TAC[real_div] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_RMUL THEN
      MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN ASM_SIMP_TAC[ETA_AX];
      MAP_EVERY X_GEN_TAC [`n:num`; `v:real`] THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_ABS_DIV] THEN
      SUBGOAL_THEN `&0 < abs(y(n:num) - x)` ASSUME_TAC THENL
       [ASM_MESON_TAC[REAL_ABS_NZ; REAL_SUB_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ];
      X_GEN_TAC `v:real` THEN DISCH_TAC THEN
      USE_THEN "der" (MP_TAC o SPECL [`x:real`; `v:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_WITHINREAL;
                  NS_REALLIM_WITHINREAL_SEQUENTIALLY] THEN
      DISCH_THEN(MP_TAC o SPEC `y:num->real`) THEN
      ASM_REWRITE_TAC[IN_DELETE; o_DEF]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "seq" (MP_TAC o SPEC `\n:num. x + (y0 - x) * inv(&n + &1)`) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    SUBGOAL_THEN `!n. &0 < inv(&n + &1) /\ inv(&n + &1) <= &1`
    ASSUME_TAC THENL
     [GEN_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV; MATCH_MP_TAC REAL_INV_LE_1] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_DELETE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_IS_REALINTERVAL_BETWEEN THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        REWRITE_TAC[REAL_ARITH `x + a = x <=> a = &0`; REAL_ENTIRE] THEN
        ASM_SIMP_TAC[REAL_SUB_0; REAL_LT_IMP_NZ]];
      SUBGOAL_THEN
       `((\n. x + (y0 - x) * inv(&n + &1)) ---> x + &0) sequentially`
      MP_TAC THENL
       [MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST] THEN
        MATCH_MP_TAC REALLIM_NULL_LMUL THEN
        REWRITE_TAC[REALLIM_1_OVER_N_OFFSET];
        REWRITE_TAC[REAL_ADD_RID]]];
    REWRITE_TAC[HAS_REAL_DERIVATIVE_WITHINREAL;
                NS_REALLIM_WITHINREAL_SEQUENTIALLY] THEN
    X_GEN_TAC `y:num->real` THEN DISCH_TAC THEN
    REMOVE_THEN "seq" (MP_TAC o SPEC `y:num->real`) THEN
    ASM_REWRITE_TAC[o_DEF] THEN SIMP_TAC[]]);;

(* The improper integral over [0,oo), parameter in the half-line a <= x.     *)

let NS_HAS_REAL_DERIVATIVE_IMPROPER_INTEGRAL = prove
 (`!f:real->real->real f' g a.
        (!x. a <= x ==> f x real_integrable_on {v | &0 <= v}) /\
        g real_integrable_on {v | &0 <= v} /\
        (!x v. a <= x /\ &0 <= v
               ==> ((\x. f x v) has_real_derivative f' x v)
                   (atreal x within {x | a <= x})) /\
        (!x v. a <= x /\ &0 <= v ==> abs(f' x v) <= g v)
        ==> !x. a <= x
                ==> f' x real_integrable_on {v | &0 <= v} /\
                    ((\x. real_integral {v | &0 <= v} (f x))
                     has_real_derivative
                     real_integral {v | &0 <= v} (f' x))
                    (atreal x within {x | a <= x})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:real->real->real`; `f':real->real->real`; `g:real->real`;
                 `{x:real | a <= x}`; `{v:real | &0 <= v}`]
         NS_HAS_REAL_DERIVATIVE_INTEGRAL_DOMINATED) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; IS_REALINTERVAL_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `x + &1` THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Part 1: improper integrals over half-lines.  Limits of integrals over     *)
(* [a,b] as b tends to infinity, the fundamental theorem of calculus on a    *)
(* half-line, monotone convergence on a half-line, and the integrability     *)
(* of the Euler integrands exp(-v) v^p (1 + Z v)^(-q) for p, q, Z >= 0.      *)
(* ========================================================================= *)

let NS_REAL_INTEGRAL_HALFLINE_LIM = prove
 (`!f:real->real a.
        f real_integrable_on {x | a <= x}
        ==> ((\b. real_integral (real_interval[a,b]) f) --->
             real_integral {x | a <= x} f) at_posinfinity`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HAS_REAL_INTEGRAL_INTEGRAL] THEN
  GEN_REWRITE_TAC LAND_CONV [HAS_REAL_INTEGRAL_ALT] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:real` THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`min (--B) a`; `b:real`]) THEN
  REWRITE_TAC[REAL_INTEGRAL_RESTRICT_INTER] THEN
  SUBGOAL_THEN
   `{x:real | a <= x} INTER real_interval[min (--B) a,b] =
    real_interval[a,b]`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC);;

let NS_REAL_INTEGRAL_HALFLINE_DERIVATIVE = prove
 (`!g:real->real g' a.
        g real_continuous_on {x | a <= x} /\
        (!x. a < x ==> (g has_real_derivative g' x) (atreal x)) /\
        g' real_integrable_on {x | a <= x} /\
        (g ---> &0) at_posinfinity
        ==> real_integral {x | a <= x} g' = --(g a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\b. real_integral (real_interval[a,b]) (g':real->real)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN
  ASM_SIMP_TAC[NS_REAL_INTEGRAL_HALFLINE_LIM] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\b. (g:real->real) b - g a` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `a:real` THEN
    X_GEN_TAC `b:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `{x:real | a <= x}` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [REAL_ARITH `--x = &0 - x`] THEN
    MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC[REALLIM_CONST]]);;

(* NS_HALFLINE_MCT, NS_EXP_INTERVAL, NS_EXP_HALFLINE and NS_POW_EXP_BOUND    *)
(* are adapted from BMF_HALFLINE_MCT, BMF_EXP_INTERVAL, BMF_EXP_HALFLINE and *)
(* BMF_POW_EXP_BOUND, from earlier HOL Light work.                          *)

let NS_HALFLINE_MCT = prove
 (`!f:real->real a l.
     (!x. a <= x ==> &0 <= f x) /\
     (!b. f real_integrable_on real_interval[a,b]) /\
     ((\j. real_integral (real_interval[a,a + &j]) f) ---> l) sequentially
     ==> (f has_real_integral l) {x | a <= x}`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `fj = \j:num u:real. if u IN real_interval[a,a + &j] then f u else &0` THEN
  SUBGOAL_THEN
   `!j. ((fj:num->real->real) j has_real_integral
         real_integral (real_interval[a,a + &j]) f) {u | a <= u}`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN EXPAND_TAC "fj" THEN REWRITE_TAC[] THEN
    MP_TAC(INST [`real_integral (real_interval[a,a + &j]) (f:real->real)`,`i:real`]
     (ISPECL [`f:real->real`; `real_interval[a,a + &j]`; `{u:real | a <= u}`]
      HAS_REAL_INTEGRAL_RESTRICT)) THEN
    REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. real_integral {u | a <= u} ((fj:num->real->real) j) =
        real_integral (real_interval[a,a + &j]) f`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`fj:num->real->real`; `f:real->real`; `{u:real | a <= u}`]
    REAL_MONOTONE_CONVERGENCE_INCREASING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[real_integrable_on];
      MAP_EVERY X_GEN_TAC [`j:num`; `u:real`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_TAC THEN EXPAND_TAC "fj" THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL]) THEN
      TRY(FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC) THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `u:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC REALLIM_EVENTUALLY THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
      MP_TAC(SPEC `u - a:real` REAL_ARCH_SIMPLE) THEN
      DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN EXPAND_TAC "fj" THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN
      SUBGOAL_THEN `&N <= &n` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
      DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP REAL_CONVERGENT_IMP_BOUNDED) THEN
      REWRITE_TAC[REAL_BOUNDED_POS; FORALL_IN_IMAGE; FORALL_IN_GSPEC; IN_UNIV]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `real_integral {u | a <= u} (f:real->real) = l` (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
    EXISTS_TAC `\j. real_integral (real_interval[a,a + &j]) (f:real->real)` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY];
    REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN ASM_REWRITE_TAC[]]);;

let NS_EXP_INTERVAL = prove
 (`!t a b. a <= b
           ==> ((\x. t * exp(--(t * x))) has_real_integral
                (exp(--(t * a)) - exp(--(t * b)))) (real_interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. --exp(--(t * x))`; `\x. t * exp(--(t * x))`; `a:real`; `b:real`]
    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[REAL_ARITH `--x - --y = y - x:real`] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  MP_TAC(REAL_DIFF_CONV `((\x. --exp(--(t * x))) has_real_derivative f') (atreal x)`) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_EXP_HALFLINE = prove
 (`!t a. &0 < t
         ==> ((\x. t * exp(--(t * x))) has_real_integral exp(--(t * a))) {x | a <= x}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_HALFLINE_MCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE];
    X_GEN_TAC `b:real` THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    SUBGOAL_THEN `(\x. exp(--(t * x))) = exp o (\x. --(t * x))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC[REAL_CONTINUOUS_ON_EXP] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\j. exp(--(t * a)) - exp(--(t * a)) * exp(--t) pow j` THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `j:num` THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
      SUBGOAL_THEN `exp(--(t * a)) * exp(--t) pow j = exp(--(t * (a + &j)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC NS_EXP_INTERVAL THEN REWRITE_TAC[REAL_LE_ADDR; REAL_POS]];
      SUBGOAL_THEN
       `((\j. exp(--(t * a)) - exp(--(t * a)) * exp(--t) pow j) --->
         exp(--(t * a)) - exp(--(t * a)) * &0) sequentially`
      MP_TAC THENL
       [MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC[REALLIM_CONST] THEN
        MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_POWN THEN
        REWRITE_TAC[REAL_ABS_EXP] THEN ONCE_REWRITE_TAC[GSYM REAL_EXP_0] THEN
        REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO]]]]);;


let NS_POW_EXP_BOUND = prove
 (`!m y. &0 <= y ==> y pow m <= &m pow m * exp y`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
    MP_TAC(SPEC `y:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &m` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(&m = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `exp y = exp(y / &m) pow m` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(&m = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `y pow m = &m pow m * (y / &m) pow m` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(&m = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (y:real) / &m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `(y:real) / &m` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC);;

let NS_RPOW_LE_1_ADD_POW = prove
 (`!v p n. &0 <= v /\ &0 <= p /\ p <= &n ==> v rpow p <= &1 + v pow n`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `v <= &1` THENL
   [MATCH_MP_TAC(REAL_ARITH `a <= &1 /\ &0 <= b ==> a <= &1 + b`) THEN
    ASM_SIMP_TAC[RPOW_1_LE; REAL_POW_LE];
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= &1 + b`) THEN
    REWRITE_TAC[GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_LE THEN
    ASM_REAL_ARITH_TAC]);;

let NS_EXP_RPOW_LE = prove
 (`!p n v. &0 <= p /\ p <= &n /\ &0 <= v
           ==> exp(--v) * v rpow p <= (&1 + (&2 * &n) pow n) * exp(--(v / &2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `v pow n <= (&2 * &n) pow n * exp(v / &2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `v pow n = &2 pow n * (v / &2) pow n` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
    MATCH_MP_TAC NS_POW_EXP_BOUND THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--v) <= exp(--(v / &2))` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `exp(--v) * v pow n <= (&2 * &n) pow n * exp(--(v / &2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `exp(--v) * ((&2 * &n) pow n * exp(v / &2))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      REWRITE_TAC[REAL_ARITH `--(v / &2) = --v + v / &2`; REAL_EXP_ADD] THEN
      REWRITE_TAC[REAL_MUL_AC; REAL_LE_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(--v) * (&1 + v pow n)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC NS_RPOW_LE_1_ADD_POW THEN ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC]);;

let NS_EXP_RPOW_CONTINUOUS = prove
 (`!p. &0 <= p
       ==> (\v. exp(--v) * v rpow p) real_continuous_on {v | &0 <= v}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(\v. exp(--v)) = exp o (\v. --v)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_EXP] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN ASM_REWRITE_TAC[]]);;

let NS_AFFINE_RPOW_CONTINUOUS = prove
 (`!Z q. &0 <= Z
         ==> (\v. (&1 + Z * v) rpow q) real_continuous_on {v | &0 <= v}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\v. (&1 + Z * v) rpow q) = (\y. y rpow q) o (\v. &1 + Z * v)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`Z:real`; `v:real`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC]);;

let NS_HEAT_INTEGRAND_CONTINUOUS = prove
 (`!p q Z. &0 <= p /\ &0 <= Z
           ==> (\v. exp(--v) * v rpow p * (&1 + Z * v) rpow q)
               real_continuous_on {v | &0 <= v}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\v. exp(--v) * v rpow p`; `\v. (&1 + Z * v) rpow q`;
                 `{v:real | &0 <= v}`] REAL_CONTINUOUS_ON_MUL) THEN
  ASM_SIMP_TAC[NS_EXP_RPOW_CONTINUOUS; NS_AFFINE_RPOW_CONTINUOUS;
               REAL_MUL_ASSOC]);;

let NS_AFFINE_RPOW_NEG_BOUNDS = prove
 (`!Z v q. &0 <= Z /\ &0 <= v /\ &0 <= q
           ==> &0 < (&1 + Z * v) rpow (--q) /\ (&1 + Z * v) rpow (--q) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &1 + Z * v` ASSUME_TAC THENL
   [MP_TAC(SPECL [`Z:real`; `v:real`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
    MATCH_MP_TAC RPOW_LE_1 THEN ASM_REWRITE_TAC[]]);;

let NS_EXP_RPOW_ABS_INTEGRABLE = prove
 (`!p. &0 <= p
       ==> (\v. exp(--v) * v rpow p) absolutely_real_integrable_on
           {v | &0 <= v}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC
   `\v. (&1 + (&2 * &n) pow n) * &2 * (&1 / &2 * exp(--(&1 / &2 * v)))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_EXP_RPOW_CONTINUOUS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM real_ge; REAL_CLOSED_HALFSPACE_GE]];
    REWRITE_TAC[real_integrable_on] THEN
    EXISTS_TAC `(&1 + (&2 * &n) pow n) * &2 * exp(--(&1 / &2 * &0))` THEN
    REPEAT(MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL) THEN
    MATCH_MP_TAC NS_EXP_HALFLINE THEN REAL_ARITH_TAC;
    X_GEN_TAC `v:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&2 * (&1 / &2 * exp(--(&1 / &2 * v))) = exp(--(v / &2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ARITH `&1 / &2 * v = v / &2`] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= y ==> abs x <= y`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE; RPOW_POS_LE];
      MATCH_MP_TAC NS_EXP_RPOW_LE THEN ASM_REWRITE_TAC[]]]);;

let NS_HEAT_INTEGRAND_ABS_INTEGRABLE = prove
 (`!p q Z. &0 <= p /\ &0 <= q /\ &0 <= Z
           ==> (\v. exp(--v) * v rpow p * (&1 + Z * v) rpow (--q))
               absolutely_real_integrable_on {v | &0 <= v}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\v. exp(--v) * v rpow p` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_HEAT_INTEGRAND_CONTINUOUS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM real_ge; REAL_CLOSED_HALFSPACE_GE]];
    MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NS_EXP_RPOW_ABS_INTEGRABLE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `v:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Z:real`; `v:real`; `q:real`] NS_AFFINE_RPOW_NEG_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= exp(--v) * v rpow p` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE; RPOW_POS_LE];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!x y. &0 <= x * y /\ x * y <= x * &1 ==> abs(x * y) <= x`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]]);;

let NS_EXP_NEG_HALF_LIM = prove
 (`((\v. exp(--(v / &2))) ---> &0) at_posinfinity`,
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO; REAL_ABS_EXP; real_ge] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `&2 * inv e` THEN
  X_GEN_TAC `v:real` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_EXP_NEG] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
  MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  MP_TAC(SPEC `v / &2` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC);;

let NS_EXP_RPOW_LIM = prove
 (`!p. &0 <= p ==> ((\v. exp(--v) * v rpow p) ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\v. (&1 + (&2 * &n) pow n) * exp(--(v / &2))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN EXISTS_TAC `&0` THEN
    X_GEN_TAC `v:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= y ==> abs x <= y`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE; RPOW_POS_LE];
      MATCH_MP_TAC NS_EXP_RPOW_LE THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[NS_EXP_NEG_HALF_LIM]]);;

(* ========================================================================= *)
(* Part 2: the heat factor.  ns_heat_H is the heat factor H = N(Z) / N(0);   *)
(* ns_heat_J h m Z is the m-th moment integral                               *)
(*   integral over v >= 0 of exp(-v) v^(h+m) (1 + Z v)^(-(h+m)),             *)
(* so that H = J_0 / J_0(0) and H^(m) = (-1)^m (h)_m J_m / J_0(0).           *)
(* ========================================================================= *)

let ns_heat_H = new_definition
 `ns_heat_H h Z =
    real_integral {v | &0 <= v} (\v. exp(--v) * v rpow h * (&1 + Z * v) rpow (--h)) /
    real_integral {v | &0 <= v} (\v. exp(--v) * v rpow h)`;;

let ns_heat_J = new_definition
 `ns_heat_J h m Z =
    real_integral {v | &0 <= v}
     (\v. exp(--v) * v rpow (h + &m) * (&1 + Z * v) rpow (--(h + &m)))`;;

let NS_PRODUCT_LT_CLAUSES = prove
 (`(!f:num->real. product {k | k < 0} f = &1) /\
   (!f:num->real m. product {k | k < SUC m} f = f m * product {k | k < m} f)`,
  REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
  SIMP_TAC[PRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL]);;

let NS_HEAT_J_ZERO = prove
 (`!h m. ns_heat_J h m (&0) =
         real_integral {v | &0 <= v} (\v. exp(--v) * v rpow (h + &m))`,
  REWRITE_TAC[ns_heat_J; REAL_MUL_LZERO; REAL_ADD_RID; RPOW_ONE;
              REAL_MUL_RID]);;

let NS_HEAT_H_EQ = prove
 (`!h Z. ns_heat_H h Z = ns_heat_J h 0 Z / ns_heat_J h 0 (&0)`,
  REWRITE_TAC[ns_heat_H; NS_HEAT_J_ZERO] THEN
  REWRITE_TAC[ns_heat_J; REAL_ADD_RID]);;

let NS_HEAT_J_INTEGRABLE = prove
 (`!h m Z. &0 <= h /\ &0 <= Z
           ==> (\v. exp(--v) * v rpow (h + &m) * (&1 + Z * v) rpow (--(h + &m)))
               absolutely_real_integrable_on {v | &0 <= v}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_HEAT_INTEGRAND_ABS_INTEGRABLE THEN
  ASM_SIMP_TAC[REAL_LE_ADD; REAL_POS]);;

let NS_RPOW_ADD_1 = prove
 (`!v p. &0 <= v /\ &0 <= p ==> v rpow (p + &1) = v rpow p * v`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `v = &0` THENL
   [ASM_REWRITE_TAC[RPOW_ZERO; REAL_MUL_RZERO] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < v` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_ADD; RPOW_POW; REAL_POW_1]]);;

let NS_HEAT_INTEGRAND_BOUNDS = prove
 (`!p q Z v. &0 <= p /\ &0 <= q /\ &0 <= Z /\ &0 <= v
             ==> &0 <= exp(--v) * v rpow p * (&1 + Z * v) rpow (--q) /\
                 exp(--v) * v rpow p * (&1 + Z * v) rpow (--q) <=
                 exp(--v) * v rpow p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Z:real`; `v:real`; `q:real`] NS_AFFINE_RPOW_NEG_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= exp(--v) * v rpow p` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE; RPOW_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

let NS_HEAT_J_DERIV = prove
 (`!h m Z. &0 <= h /\ &0 <= Z
           ==> ((\Z. ns_heat_J h m Z) has_real_derivative
                --(h + &m) * ns_heat_J h (SUC m) Z)
               (atreal Z within {Z | &0 <= Z})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= h + &m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_ADD; REAL_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\Z v. exp(--v) * v rpow (h + &m) * (&1 + Z * v) rpow (--(h + &m))`;
    `\Z v. --(h + &m) *
           (exp(--v) * v rpow (h + &(SUC m)) *
            (&1 + Z * v) rpow (--(h + &(SUC m))))`;
    `\v. (h + &m) * (exp(--v) * v rpow (h + &(SUC m)))`; `&0`]
   NS_HAS_REAL_DERIVATIVE_IMPROPER_INTEGRAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC NS_HEAT_J_INTEGRABLE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN
      MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC NS_EXP_RPOW_ABS_INTEGRABLE THEN
      ASM_SIMP_TAC[REAL_LE_ADD; REAL_POS];
      MAP_EVERY X_GEN_TAC [`x:real`; `v:real`] THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      SUBGOAL_THEN `&0 < &1 + x * v` ASSUME_TAC THENL
       [MP_TAC(SPECL [`x:real`; `v:real`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ADD_ASSOC;
                  REAL_ARITH `!p. --p - &1 = --(p + &1)`] THEN
      ASM_SIMP_TAC[NS_RPOW_ADD_1] THEN REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`x:real`; `v:real`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`h + &(SUC m)`; `h + &(SUC m)`; `x:real`; `v:real`]
        NS_HEAT_INTEGRAND_BOUNDS) THEN
      ASM_SIMP_TAC[REAL_LE_ADD; REAL_POS] THEN STRIP_TAC THEN
      REWRITE_TAC[REAL_MUL_LNEG; REAL_ABS_NEG] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ a <= b ==> abs a <= b`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]];
    DISCH_THEN(MP_TAC o SPEC `Z:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC EQ_IMP THEN REWRITE_TAC[ns_heat_J] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
    MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NS_HEAT_J_INTEGRABLE THEN ASM_REWRITE_TAC[]]);;

(* Positivity of the moment integrals and monotonicity in Z.                *)

let NS_REAL_INTEGRAL_POS_LOWER = prove
 (`!f:real->real s a b c.
        real_interval[a,b] SUBSET s /\ a < b /\ &0 < c /\
        f real_integrable_on s /\ f real_integrable_on real_interval[a,b] /\
        (!x. x IN s ==> &0 <= f x) /\
        (!x. x IN real_interval[a,b] ==> c <= f x)
        ==> &0 < real_integral s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[a,b]) (f:real->real)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[a,b]) (\x:real. c)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_INTEGRAL_CONST; REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INTEGRAL_LE THEN
      ASM_SIMP_TAC[REAL_INTEGRABLE_CONST]];
    MATCH_MP_TAC REAL_INTEGRAL_SUBSET_LE THEN ASM_SIMP_TAC[]]);;

let NS_HEAT_INTEGRAND_INTEGRAL_POS = prove
 (`!p q Z. &0 <= p /\ &0 <= q /\ &0 <= Z
           ==> &0 < real_integral {v | &0 <= v}
                     (\v. exp(--v) * v rpow p * (&1 + Z * v) rpow (--q))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_REAL_INTEGRAL_POS_LOWER THEN
  MAP_EVERY EXISTS_TAC
   [`&1`; `&2`; `exp(--(&2)) * (&1 + &2 * Z) rpow (--q)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NS_HEAT_INTEGRAND_ABS_INTEGRABLE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{v:real | &0 <= v}` THEN
    ASM_SIMP_TAC[NS_HEAT_INTEGRAND_CONTINUOUS] THEN
    REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    X_GEN_TAC `v:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:real`; `q:real`; `Z:real`; `v:real`]
      NS_HEAT_INTEGRAND_BOUNDS) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `v:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `exp(--(&2)) <= exp(--v)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= v rpow p` ASSUME_TAC THENL
     [MATCH_MP_TAC RPOW_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= Z * v /\ Z * v <= Z * &2` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_LMUL] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&1 + &2 * Z) rpow (--q) <= (&1 + Z * v) rpow (--q)`
    ASSUME_TAC THENL
     [REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (&1 + &2 * Z) rpow (--q)` ASSUME_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_LT_IMP_LE] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POS]]);;

let NS_HEAT_J_POS = prove
 (`!h m Z. &0 <= h /\ &0 <= Z ==> &0 < ns_heat_J h m Z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_heat_J] THEN
  MATCH_MP_TAC NS_HEAT_INTEGRAND_INTEGRAL_POS THEN
  ASM_SIMP_TAC[REAL_LE_ADD; REAL_POS]);;

let NS_HEAT_J_LE = prove
 (`!h m Z. &0 <= h /\ &0 <= Z ==> ns_heat_J h m Z <= ns_heat_J h m (&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_HEAT_J_ZERO] THEN
  REWRITE_TAC[ns_heat_J] THEN MATCH_MP_TAC REAL_INTEGRAL_LE THEN
  SUBGOAL_THEN `&0 <= h + &m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_ADD; REAL_POS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NS_HEAT_J_INTEGRABLE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NS_EXP_RPOW_ABS_INTEGRABLE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `v:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`h + &m`; `h + &m`; `Z:real`; `v:real`]
      NS_HEAT_INTEGRAND_BOUNDS) THEN
    ASM_SIMP_TAC[]]);;

(* The Euler integral recursion, Gamma(p+2) = (p+1) Gamma(p+1), and hence  *)
(* J_m(0) = (1+h)_m J_0(0) with the rising factorial as a product.          *)

let NS_EULER_RECURRENCE = prove
 (`!p. &0 <= p
       ==> real_integral {v | &0 <= v} (\v. exp(--v) * v rpow (p + &1)) =
           (p + &1) * real_integral {v | &0 <= v} (\v. exp(--v) * v rpow p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!r. &0 <= r
        ==> (\v. exp(--v) * v rpow r) real_integrable_on {v | &0 <= v}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NS_EXP_RPOW_ABS_INTEGRABLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\v. exp(--v) * v rpow (p + &1)`;
    `\v. (p + &1) * (exp(--v) * v rpow p) - exp(--v) * v rpow (p + &1)`;
    `&0`] NS_REAL_INTEGRAL_HALFLINE_DERIVATIVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_EXP_RPOW_CONTINUOUS THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `v:real` THEN DISCH_TAC THEN REAL_DIFF_TAC THEN
      ASM_REWRITE_TAC[REAL_ARITH `(p + &1) - &1 = p`] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRABLE_LMUL; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_EXP_RPOW_LIM THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_ZERO; REAL_MUL_RZERO; REAL_NEG_0] THEN
  COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0] THEN
  SUBGOAL_THEN `&0 <= p + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_SUB; REAL_INTEGRABLE_LMUL; REAL_INTEGRAL_LMUL] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `!a b c. c * a - b = &0 ==> b = c * a`) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let NS_HEAT_J_ZERO_PRODUCT = prove
 (`!h m. &0 <= h
         ==> ns_heat_J h m (&0) =
             product {k | k < m} (\k. &1 + h + &k) * ns_heat_J h 0 (&0)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[NS_PRODUCT_LT_CLAUSES; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_heat_J h (SUC m) (&0) = (&1 + h + &m) * ns_heat_J h m (&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[NS_HEAT_J_ZERO; GSYM REAL_OF_NUM_SUC; REAL_ADD_ASSOC] THEN
    ASM_SIMP_TAC[NS_EULER_RECURRENCE; REAL_LE_ADD; REAL_POS] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[NS_PRODUCT_LT_CLAUSES; REAL_MUL_ASSOC]]);;

(* ========================================================================= *)
(* Part 3: the ODE (A.37).  Integrating the derivative of                    *)
(*   exp(-v) v^(1+h) (1 + Z v)^(-(1+h))                                      *)
(* over v >= 0 (both boundary terms vanish) gives                            *)
(*   (1+h) Z^2 J_2 - (1 + 2(1+h)Z) J_1 + (1+h) J_0 = 0.                      *)
(* ========================================================================= *)

let NS_RPOW_ADD_NUM = prove
 (`!x y n. &0 < x ==> x rpow (y + &n) = x rpow y * x pow n`,
  SIMP_TAC[RPOW_ADD; RPOW_POW]);;

let NS_RPOW_NEG_ADD_NUM = prove
 (`!x y n. &0 < x ==> x rpow (--(y + &n)) = x rpow (--y) * inv(x pow n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_NEG_ADD; RPOW_ADD] THEN
  AP_TERM_TAC THEN REWRITE_TAC[RPOW_NEG; RPOW_POW]);;

let NS_HEAT_ODE_INTEGRAND_DERIV = prove
 (`!h Z v. &0 <= h /\ &0 <= Z /\ &0 < v
           ==> ((\v. exp(--v) * v rpow (h + &1) * (&1 + Z * v) rpow (--(h + &1)))
                has_real_derivative
                ((&1 + h) * Z pow 2 *
                 (exp(--v) * v rpow (h + &2) * (&1 + Z * v) rpow (--(h + &2))) -
                 (&1 + &2 * (&1 + h) * Z) *
                 (exp(--v) * v rpow (h + &1) * (&1 + Z * v) rpow (--(h + &1))) +
                 (&1 + h) *
                 (exp(--v) * v rpow (h + &0) * (&1 + Z * v) rpow (--(h + &0)))))
               (atreal v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &1 + Z * v` ASSUME_TAC THENL
   [MP_TAC(SPECL [`Z:real`; `v:real`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ARITH `!h. (h + &1) - &1 = h`;
              REAL_ARITH `!h. --(h + &1) - &1 = --(h + &2)`;
              REAL_ADD_RID] THEN
  ASM_SIMP_TAC[NS_RPOW_ADD_NUM; NS_RPOW_NEG_ADD_NUM] THEN
  REWRITE_TAC[REAL_POW_1; REAL_POW_2] THEN
  SUBGOAL_THEN `~(&1 + Z * v = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_HEAT_J_ODE = prove
 (`!h Z. &0 <= h /\ &0 <= Z
         ==> (&1 + h) * Z pow 2 * ns_heat_J h 2 Z -
             (&1 + &2 * (&1 + h) * Z) * ns_heat_J h 1 Z +
             (&1 + h) * ns_heat_J h 0 Z = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. (\v. exp(--v) * v rpow (h + &k) * (&1 + Z * v) rpow (--(h + &k)))
        real_integrable_on {v | &0 <= v}`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NS_HEAT_J_INTEGRABLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\v. exp(--v) * v rpow (h + &1) * (&1 + Z * v) rpow (--(h + &1))`;
    `\v. (&1 + h) * Z pow 2 *
         (exp(--v) * v rpow (h + &2) * (&1 + Z * v) rpow (--(h + &2))) -
         (&1 + &2 * (&1 + h) * Z) *
         (exp(--v) * v rpow (h + &1) * (&1 + Z * v) rpow (--(h + &1))) +
         (&1 + h) *
         (exp(--v) * v rpow (h + &0) * (&1 + Z * v) rpow (--(h + &0)))`;
    `&0`] NS_REAL_INTEGRAL_HALFLINE_DERIVATIVE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_HEAT_INTEGRAND_CONTINUOUS THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `v:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_HEAT_ODE_INTEGRAND_DERIV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_INTEGRABLE_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN CONJ_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN
      TRY(MATCH_MP_TAC REAL_INTEGRABLE_LMUL) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
      EXISTS_TAC `\v. exp(--v) * v rpow (h + &1)` THEN CONJ_TAC THENL
       [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
        EXISTS_TAC `&0` THEN X_GEN_TAC `v:real` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`h + &1`; `h + &1`; `Z:real`; `v:real`]
          NS_HEAT_INTEGRAND_BOUNDS) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC NS_EXP_RPOW_LIM THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_ZERO; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0] THEN
  COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0] THEN
  SUBGOAL_THEN
   `!k. ((\v. exp(--v) * v rpow (h + &k) * (&1 + Z * v) rpow (--(h + &k)))
         has_real_integral ns_heat_J h k Z) {v | &0 <= v}`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_heat_J] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral {v | &0 <= v}
     (\v. (&1 + h) * Z pow 2 *
          (exp(--v) * v rpow (h + &2) * (&1 + Z * v) rpow (--(h + &2))) -
          (&1 + &2 * (&1 + h) * Z) *
          (exp(--v) * v rpow (h + &1) * (&1 + Z * v) rpow (--(h + &1))) +
          (&1 + h) *
          (exp(--v) * v rpow (h + &0) * (&1 + Z * v) rpow (--(h + &0)))) =
    (&1 + h) * Z pow 2 * ns_heat_J h 2 Z -
    (&1 + &2 * (&1 + h) * Z) * ns_heat_J h 1 Z +
    (&1 + h) * ns_heat_J h 0 Z`
  (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN CONJ_TAC; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL) THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part 4: the statements of paper Lemma A.6 used by Theorem 3.1(iii):       *)
(* NS_HEAT_H_BOUNDS, NS_HEAT_H_ZERO and NS_HEAT_H_DERIVATIVES, with the      *)
(* derivative sequence Hd n = (-1)^n (h)_n J_n / J_0(0).                     *)
(* ========================================================================= *)

let NS_PRODUCT_LT_1 = prove
 (`!f:num->real. product {k | k < 1} f = f 0`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`f:num->real`; `0`] (CONJUNCT2 NS_PRODUCT_LT_CLAUSES)) THEN
  REWRITE_TAC[CONJUNCT1 NS_PRODUCT_LT_CLAUSES; REAL_MUL_RID; GSYM ONE]);;

let NS_PRODUCT_LT_2 = prove
 (`!f:num->real. product {k | k < 2} f = f 0 * f 1`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`f:num->real`; `1`] (CONJUNCT2 NS_PRODUCT_LT_CLAUSES)) THEN
  REWRITE_TAC[NS_PRODUCT_LT_1; GSYM TWO] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC);;

let NS_HEAT_H_ZERO = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> ns_heat_H h (&0) = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_HEAT_H_EQ] THEN
  MATCH_MP_TAC REAL_DIV_REFL THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  MATCH_MP_TAC NS_HEAT_J_POS THEN ASM_REAL_ARITH_TAC);;

let NS_HEAT_H_BOUNDS = prove
 (`!h Z. &0 < h /\ h < &1 / &2 /\ &0 <= Z
         ==> &0 < ns_heat_H h Z /\ ns_heat_H h Z <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NS_HEAT_H_EQ] THEN
  SUBGOAL_THEN `&0 <= h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_heat_J h 0 (&0)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_HEAT_J_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_heat_J h 0 Z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_HEAT_J_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_heat_J h 0 Z <= ns_heat_J h 0 (&0)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_HEAT_J_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_MUL_LID]);;

let NS_HEAT_HD_DERIV = prove
 (`!h n x. &0 <= h /\ &0 <= x
           ==> ((\Z. ((-- &1) pow n * product {k | k < n} (\k. h + &k) /
                      ns_heat_J h 0 (&0)) * ns_heat_J h n Z)
                has_real_derivative
                (((-- &1) pow (SUC n) * product {k | k < SUC n} (\k. h + &k) /
                  ns_heat_J h 0 (&0)) * ns_heat_J h (SUC n) x))
               (atreal x within {s | &0 <= s})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `x:real`] NS_HEAT_J_DERIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o
    SPEC `(-- &1) pow n * product {k | k < n} (\k. h + &k) /
          ns_heat_J h 0 (&0)` o
    MATCH_MP HAS_REAL_DERIVATIVE_LMUL_WITHIN) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[real_pow; NS_PRODUCT_LT_CLAUSES; real_div] THEN
  ABBREV_TAC `P = product {k | k < n} (\k. h + &k)` THEN
  REAL_ARITH_TAC);;

let NS_HD_BOUND_ARITH = prove
 (`!s P N J Q. abs s = &1 /\ &0 < P /\ &0 < N /\ &0 <= J /\ J <= Q * N
               ==> abs((s * P / N) * J) <= P * Q`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_MUL_LID;
               REAL_ARITH `&0 < x ==> abs x = x`;
               REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ]);;

let NS_HEAT_HD_BOUND = prove
 (`!h n x. &0 < h /\ &0 <= x
           ==> abs(((-- &1) pow n * product {k | k < n} (\k. h + &k) /
                    ns_heat_J h 0 (&0)) * ns_heat_J h n x) <=
               product {k | k < n} (\k. h + &k) *
               product {k | k < n} (\k. &1 + h + &k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_HD_BOUND_ARITH THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_POW; REAL_ABS_NEG; REAL_ABS_NUM; REAL_POW_ONE];
    MATCH_MP_TAC PRODUCT_POS_LT THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `k:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_HEAT_J_POS THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC NS_HEAT_J_POS THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[GSYM NS_HEAT_J_ZERO_PRODUCT] THEN
    MATCH_MP_TAC NS_HEAT_J_LE THEN ASM_REWRITE_TAC[]]);;

let NS_HEAT_HD_ODE = prove
 (`!h x. &0 <= h /\ &0 <= x
         ==> x pow 2 *
             (((-- &1) pow 2 * product {k | k < 2} (\k. h + &k) /
               ns_heat_J h 0 (&0)) * ns_heat_J h 2 x) +
             (&1 + &2 * (&1 + h) * x) *
             (((-- &1) pow 1 * product {k | k < 1} (\k. h + &k) /
               ns_heat_J h 0 (&0)) * ns_heat_J h 1 x) +
             (&1 + h) * h *
             (((-- &1) pow 0 * product {k | k < 0} (\k. h + &k) /
               ns_heat_J h 0 (&0)) * ns_heat_J h 0 x) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `x:real`] NS_HEAT_J_ODE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NS_PRODUCT_LT_2; NS_PRODUCT_LT_1; NS_PRODUCT_LT_CLAUSES] THEN
  REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING);;

let NS_HEAT_H_DERIVATIVES = prove
 (`!h. &0 < h /\ h < &1 / &2
      ==> ?Hd. Hd 0 = ns_heat_H h /\
               (!n x. &0 <= x ==> (Hd n has_real_derivative Hd (SUC n) x) (atreal x within {s | &0 <= s})) /\
               (!n x. &0 <= x ==> abs(Hd n x) <= product {k | k < n} (\k. h + &k) * product {k | k < n} (\k. &1 + h + &k)) /\
               (!x. &0 <= x ==> x pow 2 * Hd 2 x + (&1 + &2 * (&1 + h) * x) * Hd 1 x +
                                (&1 + h) * h * Hd 0 x = &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `\n:num Z:real. ((-- &1) pow n * product {k | k < n} (\k. h + &k) /
                    ns_heat_J h 0 (&0)) * ns_heat_J h n Z` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `Z:real` THEN
    REWRITE_TAC[NS_HEAT_H_EQ; real_pow; NS_PRODUCT_LT_CLAUSES; real_div] THEN
    REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_HEAT_HD_DERIV THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_HEAT_HD_BOUND THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_HEAT_HD_ODE THEN
    ASM_REWRITE_TAC[]]);;

