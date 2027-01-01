needs "src/ns_smooth_elem.ml";;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* Invertible moment matrices: paper Lemma A.1 (Appendix A, L6588).          *)
(* Part 0: a nonzero combination of m distinct real powers x rpow al i has   *)
(* fewer than m positive zeros (divide by one power, differentiate, Rolle,   *)
(* induction on m).  The core statement is about strictly increasing chains  *)
(* of zeros; the counting form NS_POWER_SUM_ZEROS follows by sorting a       *)
(* finite subset of the zero set (TOPOLOGICAL_SORT).                         *)
(* ========================================================================= *)

(* Factoring out the last power: for t > 0 the power sum over 1..SUC m is    *)
(* t rpow al(SUC m) times a shifted sum over 1..m plus a constant.           *)

let NS_POWER_SUM_FACTOR = prove
 (`!m (c:num->real) (al:num->real) t.
     &0 < t
     ==> sum(1..SUC m) (\i. c i * t rpow al i) =
         t rpow al(SUC m) *
         (sum(1..m) (\i. c i * t rpow (al i - al(SUC m))) + c(SUC m))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC m`] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; GSYM SUM_LMUL] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[RPOW_SUB] THEN
    SUBGOAL_THEN `~((t:real) rpow (al:num->real)(SUC m) = &0)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_NZ THEN ASM_SIMP_TAC[RPOW_POS_LT];
      CONV_TAC REAL_FIELD];
    REAL_ARITH_TAC]);;

(* Derivative of the shifted sum, termwise (HAS_REAL_DERIVATIVE_RPOW).       *)

let NS_POWER_SUM_SHIFT_DERIV = prove
 (`!m (c:num->real) (al:num->real) e d t.
     &0 < t
     ==> ((\t. sum(1..m) (\i. c i * t rpow (al i - e)) + d) has_real_derivative
          sum(1..m) (\i. (c i * (al i - e)) * t rpow (al i - e - &1)))
         (atreal t)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_ADD_RID] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_RPOW THEN ASM_REWRITE_TAC[]);;

(* Rolle along a chain: SUC m increasing positive zeros of f give m          *)
(* increasing positive zeros of its derivative.                              *)

let NS_ROLLE_CHAIN = prove
 (`!(f:real->real) (f':real->real) m (x:num->real).
     (!t. &0 < t ==> (f has_real_derivative f' t) (atreal t)) /\
     (!k. 1 <= k /\ k <= SUC m ==> &0 < x k /\ f(x k) = &0) /\
     (!k. 1 <= k /\ k < SUC m ==> x k < x(k + 1))
     ==> ?z. (!k. 1 <= k /\ k <= m ==> &0 < z k /\ f'(z k) = &0) /\
             (!k. 1 <= k /\ k < m ==> z k < z(k + 1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= m
        ==> ?y. y IN real_interval((x:num->real) k,x(k + 1)) /\
                (f':real->real) y = &0`
  MP_TAC THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (x:num->real) k /\ (f:real->real)(x k) = &0`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (x:num->real)(k + 1) /\ (f:real->real)(x(k + 1)) = &0`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(x:num->real) k < x(k + 1)` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:real->real`; `f':real->real`; `(x:num->real) k`;
                   `(x:num->real)(k + 1)`] REAL_ROLLE_SIMPLE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; IN_REAL_INTERVAL] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:num->real` THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `k <= m ==> k <= SUC m`; REAL_LT_TRANS];
    ASM_MESON_TAC[ARITH_RULE `k < m ==> k <= m /\ 1 <= k + 1 /\ k + 1 <= m`;
                  REAL_LT_TRANS]]);;

(* The core: no nonzero combination of m distinct powers vanishes along a    *)
(* strictly increasing chain of m positive points.  The distinctness         *)
(* hypothesis is in contrapositive form (no bare-variable conclusion).       *)

let NS_POWER_SUM_NO_ZERO_CHAIN = prove
 (`!m (c:num->real) (al:num->real) (x:num->real).
     (!i j. 1 <= i /\ i <= m /\ 1 <= j /\ j <= m /\ ~(i = j)
            ==> ~(al i = al j)) /\
     ~(!i. 1 <= i /\ i <= m ==> c i = &0) /\
     (!k. 1 <= k /\ k <= m ==> &0 < x k) /\
     (!k. 1 <= k /\ k < m ==> x k < x(k + 1))
     ==> ~(!k. 1 <= k /\ k <= m ==> sum(1..m) (\i. c i * x k rpow al i) = &0)`,
  INDUCT_TAC THENL
   [MESON_TAC[ARITH_RULE `~(1 <= i /\ i <= 0)`]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:num->real`; `al:num->real`; `x:num->real`] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= SUC m
        ==> sum(1..m) (\i. (c:num->real) i *
                           (x:num->real) k rpow ((al:num->real) i - al(SUC m))) +
            c(SUC m) = &0`
  (LABEL_TAC "qz") THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `c:num->real`; `al:num->real`; `(x:num->real) k`]
      NS_POWER_SUM_FACTOR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[REAL_ENTIRE; RPOW_POS_LT; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  ASM_CASES_TAC `!i. 1 <= i /\ i <= m ==> (c:num->real) i = &0` THENL
   [SUBGOAL_THEN `(c:num->real)(SUC m) = &0` ASSUME_TAC THENL
     [USE_THEN "qz" (MP_TAC o SPEC `1`) THEN
      REWRITE_TAC[ARITH_RULE `1 <= 1 /\ 1 <= SUC m`] THEN
      MATCH_MP_TAC(REAL_ARITH `s = &0 ==> s + c = &0 ==> c = &0`) THEN
      MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN ASM_SIMP_TAC[REAL_MUL_LZERO];
      ALL_TAC] THEN
    UNDISCH_TAC `~(!i. 1 <= i /\ i <= SUC m ==> (c:num->real) i = &0)` THEN
    REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `i = SUC m` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. sum(1..m) (\i. (c:num->real) i * t rpow ((al:num->real) i - al(SUC m))) +
         c(SUC m)`;
    `\t. sum(1..m) (\i. ((c:num->real) i * ((al:num->real) i - al(SUC m))) *
                        t rpow (al i - al(SUC m) - &1))`;
    `m:num`; `x:num->real`] NS_ROLLE_CHAIN) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_POWER_SUM_SHIFT_DERIV THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "qz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\i. (c:num->real) i * ((al:num->real) i - al(SUC m))`;
    `\i. (al:num->real) i - al(SUC m) - &1`; `z:num->real`]) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `~(a = b) ==> ~(a - e - &1 = b - e - &1)`) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[REAL_ENTIRE; REAL_SUB_0] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[]]);;

(* A set of reals containing no strictly increasing chain of m points is     *)
(* finite with fewer than m elements (sort an m-element subset).             *)

let NS_FINITE_CARD_LT_CHAIN = prove
 (`!(s:real->bool) m.
     ~(?x:num->real. (!k. 1 <= k /\ k <= m ==> x k IN s) /\
                     (!k. 1 <= k /\ k < m ==> x k < x(k + 1)))
     ==> FINITE s /\ CARD s < m`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[DE_MORGAN_THM; NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?t:real->bool. t SUBSET s /\ t HAS_SIZE m` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC CHOOSE_SUBSET_STRONG THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `(<):real->real->bool` TOPOLOGICAL_SORT) THEN
  ANTS_TAC THENL [MESON_TAC[REAL_LT_ANTISYM; REAL_LT_TRANS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`m:num`; `t:real->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i j. i IN 1..m /\ j IN 1..m /\ (f:num->real) i = f j ==> i = j`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:num->real`; `1..m`] CARD_IMAGE_EQ_INJ) THEN
    REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_MESON_TAC[HAS_SIZE];
    ALL_TAC] THEN
  EXISTS_TAC `f:num->real` THEN CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:num->real) k IN t` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[IN_NUMSEG];
      ASM SET_TAC[]];
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `k IN 1..m /\ (k + 1) IN 1..m` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `!j k. j IN 1..m /\ k IN 1..m /\ j < k ==> ~((f:num->real) k < f j)` THEN
    DISCH_THEN(MP_TAC o SPECL [`k:num`; `k + 1`]) THEN
    UNDISCH_TAC `!i j. i IN 1..m /\ j IN 1..m /\ (f:num->real) i = f j ==> i = j` THEN
    DISCH_THEN(MP_TAC o SPECL [`k:num`; `k + 1`]) THEN
    ASM_REWRITE_TAC[ARITH_RULE `k < k + 1`; ARITH_RULE `~(k = k + 1)`] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Target 1 (paper Lemma A.1, first step): a nonzero combination of m        *)
(* distinct powers has finitely many, and fewer than m, positive zeros.      *)
(* ------------------------------------------------------------------------- *)

let NS_POWER_SUM_ZEROS = prove
 (`!(c:num->real) (al:num->real) m.
     (!i j. 1 <= i /\ i <= m /\ 1 <= j /\ j <= m /\ al i = al j ==> i = j) /\
     ~(!i. 1 <= i /\ i <= m ==> c i = &0)
     ==> FINITE {x | &0 < x /\ sum(1..m) (\i. c i * x rpow al i) = &0} /\
         CARD {x | &0 < x /\ sum(1..m) (\i. c i * x rpow al i) = &0} < m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_FINITE_CARD_LT_CHAIN THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`m:num`; `c:num->real`; `al:num->real`; `x:num->real`]
    NS_POWER_SUM_NO_ZERO_CHAIN) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* Part 1: the moment matrix with entries the integral over [lo_j,hi_j] of   *)
(* x rpow al_i times b_j(x) is invertible.  If its determinant vanished,     *)
(* its transpose would kill a nonzero vector c, so every b_j-weighted        *)
(* integral of the power sum p(x) = sum_i c_i x rpow al_i would vanish; p    *)
(* then has a zero in each [lo_j,hi_j] (sign argument), and these zeros form *)
(* an increasing chain of positive zeros, contradicting Part 0.              *)
(* ========================================================================= *)

(* A continuous nonnegative function on [a,b] that is positive somewhere has *)
(* positive integral (via HAS_REAL_INTEGRAL_NEGLIGIBLE_EQ).                  *)

let NS_REAL_INTEGRAL_POS_LT = prove
 (`!(f:real->real) a b x0.
     a < b /\ f real_continuous_on real_interval[a,b] /\
     (!x. x IN real_interval[a,b] ==> &0 <= f x) /\
     x0 IN real_interval[a,b] /\ &0 < f x0
     ==> &0 < real_integral (real_interval[a,b]) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:real->real) real_integrable_on real_interval[a,b]`
  ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_INTEGRABLE_CONTINUOUS]; ALL_TAC] THEN
  REWRITE_TAC[REAL_LT_LE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `real_negligible {x | x IN real_interval[a,b] /\ ~((f:real->real) x = &0)}`
  MP_TAC THENL
   [MP_TAC(ISPECL [`f:real->real`; `real_interval[a,b]`]
      HAS_REAL_INTEGRAL_NEGLIGIBLE_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[REAL_INTEGRABLE_INTEGRAL];
    ALL_TAC] THEN
  UNDISCH_TAC `(f:real->real) real_continuous_on real_interval[a,b]` THEN
  REWRITE_TAC[real_continuous_on] THEN
  DISCH_THEN(MP_TAC o SPEC `x0:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(f:real->real) x0`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `real_negligible(real_interval[max a (x0 - d / &2),min b (x0 + d / &2)])`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `{x | x IN real_interval[a,b] /\ ~((f:real->real) x = &0)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:real) IN real_interval[a,b] /\ abs(y - x0) < d`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(y:real) IN real_interval[max a (x0 - d / &2),min b (x0 + d / &2)]` THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_REAL_INTERVAL; REAL_INTERVAL_EQ_EMPTY] THEN
  UNDISCH_TAC `(x0:real) IN real_interval[a,b]` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC);;

(* A continuous function without zeros on [a,b] has constant sign (IVT).     *)

let NS_CONTINUOUS_NONZERO_SIGN = prove
 (`!(f:real->real) a b.
     f real_continuous_on real_interval[a,b] /\
     (!x. x IN real_interval[a,b] ==> ~(f x = &0))
     ==> (!x. x IN real_interval[a,b] ==> &0 < f x) \/
         (!x. x IN real_interval[a,b] ==> f x < &0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `~(~p /\ ~q) ==> p \/ q`) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC)
                             (X_CHOOSE_THEN `v:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(f:real->real) u < &0 /\ &0 < f v` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_ARITH `~(&0 < x) /\ ~(x = &0) ==> x < &0`;
                  REAL_ARITH `~(x < &0) /\ ~(x = &0) ==> &0 < x`];
    ALL_TAC] THEN
  SUBGOAL_THEN `?z. z IN real_interval[a,b] /\ (f:real->real) z = &0`
  (fun th -> ASM_MESON_TAC[th]) THEN
  UNDISCH_TAC `(u:real) IN real_interval[a,b]` THEN
  UNDISCH_TAC `(v:real) IN real_interval[a,b]` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT DISCH_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `(u:real) <= v \/ v <= u`) THENL
   [MP_TAC(ISPECL [`f:real->real`; `u:real`; `v:real`; `&0`]
      REAL_IVT_INCREASING);
    MP_TAC(ISPECL [`f:real->real`; `v:real`; `u:real`; `&0`]
      REAL_IVT_DECREASING)] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  (ANTS_TAC THENL
    [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
     EXISTS_TAC `real_interval[a,b]` THEN
     ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
     ALL_TAC]) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* If a continuous p integrates to 0 against a continuous weight w >= 0      *)
(* that is not identically 0 on [a,b], then p vanishes somewhere on [a,b].   *)

let NS_INTEGRAL_WEIGHT_ROOT = prove
 (`!(p:real->real) (w:real->real) a b.
     a < b /\ p real_continuous_on real_interval[a,b] /\
     w real_continuous_on real_interval[a,b] /\
     (!x. x IN real_interval[a,b] ==> &0 <= w x) /\
     (?x. x IN real_interval[a,b] /\ ~(w x = &0)) /\
     real_integral (real_interval[a,b]) (\x. p x * w x) = &0
     ==> ?z. z IN real_interval[a,b] /\ p z = &0`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?z. z IN real_interval[a,b] /\ (p:real->real) z = &0` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < (w:real->real) x` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= y /\ ~(y = &0) ==> &0 < y`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:real->real`; `a:real`; `b:real`]
    NS_CONTINUOUS_NONZERO_SIGN) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL [`\x. (p:real->real) x * w x`; `a:real`; `b:real`; `x:real`]
      NS_REAL_INTEGRAL_POS_LT) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX];
        X_GEN_TAC `y:real` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[REAL_LT_REFL]];
    MP_TAC(ISPECL [`\x. --((p:real->real) x) * w x`; `a:real`; `b:real`;
                   `x:real`] NS_REAL_INTEGRAL_POS_LT) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN ASM_REWRITE_TAC[ETA_AX];
        X_GEN_TAC `y:real` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_NEG_GE0; REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_NEG_GT0]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `real_integral (real_interval[a,b]) (\x. --((p:real->real) x) * w x) =
      --(real_integral (real_interval[a,b]) (\x. p x * w x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_MUL_LNEG] THEN MATCH_MP_TAC REAL_INTEGRAL_NEG THEN
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX];
      ASM_REWRITE_TAC[REAL_NEG_0; REAL_LT_REFL]]]);;

(* Linearity: the w-weighted integral of a power sum on [lo,hi], lo > 0, is  *)
(* the combination of the moments of the single powers.                      *)

let NS_MOMENT_COMBINATION = prove
 (`!(c:num->real) (al:num->real) (w:real->real) lo hi m.
     &0 < lo /\ w real_continuous_on real_interval[lo,hi]
     ==> real_integral (real_interval[lo,hi])
           (\x. sum(1..m) (\i. c i * x rpow al i) * w x) =
         sum(1..m) (\i. real_integral (real_interval[lo,hi])
                          (\x. x rpow al i * w x) * c i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. (\x. x rpow (al:num->real) i * (w:real->real) x) real_integrable_on
        real_interval[lo,hi]`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[lo,hi])
      (\x. sum(1..m) (\i. (c:num->real) i * x rpow (al:num->real) i) *
           (w:real->real) x) =
    real_integral (real_interval[lo,hi])
      (\x. sum(1..m) (\i. (x rpow al i * w x) * c i))`
  SUBST1_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; GSYM SUM_RMUL] THEN
    GEN_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i x. ((x:real) rpow (al:num->real) i * (w:real->real) x) *
           (c:num->real) i`;
    `real_interval[lo,hi]`; `1..m`] REAL_INTEGRAL_SUM) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_INTEGRABLE_RMUL THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC REAL_INTEGRAL_RMUL THEN ASM_REWRITE_TAC[]);;

(* Components of the product of transp(lambda i k. g i k) with a vector c.  *)

let NS_TRANSP_LAMBDA_MUL_COMPONENT = prove
 (`!(g:num->num->real) (c:real^N) j.
     1 <= j /\ j <= dimindex(:N)
     ==> (transp((lambda i k. g i k):real^N^N) ** c)$j =
         sum(1..dimindex(:N)) (\i. g i j * c$i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; TRANSP_COMPONENT] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[LAMBDA_BETA]);;

(* ------------------------------------------------------------------------- *)
(* Target 2 (paper Lemma A.1): for distinct exponents al_i and nonnegative,  *)
(* continuous, not identically zero weights b_j on ordered disjoint compact  *)
(* intervals [lo_j,hi_j] of (0,oo), the moment matrix with entries the       *)
(* integral of x rpow al_i times b_j x over [lo_j,hi_j] is invertible.       *)
(* ------------------------------------------------------------------------- *)

let NS_POWER_MOMENT_DET = prove
 (`!(al:real^N) (b:num->real->real) (lo:real^N) (hi:real^N).
     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
            al$i = al$j ==> i = j) /\
     (!j. 1 <= j /\ j <= dimindex(:N) ==> &0 < lo$j /\ lo$j < hi$j) /\
     (!j. 1 <= j /\ j < dimindex(:N) ==> hi$j < lo$(j + 1)) /\
     (!j. 1 <= j /\ j <= dimindex(:N)
          ==> (b j) real_continuous_on real_interval[lo$j,hi$j] /\
              (!x. x IN real_interval[lo$j,hi$j] ==> &0 <= b j x) /\
              (?x. x IN real_interval[lo$j,hi$j] /\ ~(b j x = &0)))
     ==> ~(det((lambda i j. real_integral (real_interval[lo$j,hi$j])
                                          (\x. x rpow al$i * b j x))
              :real^N^N) = &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC(MESON[th]
     `!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
            ~(i = j) ==> ~((al:real^N)$i = al$j)`))
   STRIP_ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[GSYM DET_TRANSP] THEN
  REWRITE_TAC[GSYM HOMOGENEOUS_LINEAR_EQUATIONS_DET] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real^N` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= dimindex(:N)
        ==> real_integral (real_interval[(lo:real^N)$j,(hi:real^N)$j])
              (\x. sum(1..dimindex(:N))
                     (\i. (c:real^N)$i * x rpow (al:real^N)$i) *
                   (b:num->real->real) j x) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\i. (c:real^N)$i`; `\i. (al:real^N)$i`;
                   `(b:num->real->real) j`; `(lo:real^N)$j`; `(hi:real^N)$j`;
                   `dimindex(:N)`] NS_MOMENT_COMBINATION) THEN
    BETA_TAC THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`\i j. real_integral (real_interval[(lo:real^N)$j,(hi:real^N)$j])
                           (\x. x rpow (al:real^N)$i * (b:num->real->real) j x)`;
      `c:real^N`; `j:num`] NS_TRANSP_LAMBDA_MUL_COMPONENT) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[VEC_COMPONENT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= dimindex(:N)
        ==> ?z. z IN real_interval[(lo:real^N)$j,(hi:real^N)$j] /\
                sum(1..dimindex(:N))
                  (\i. (c:real^N)$i * z rpow (al:real^N)$i) = &0`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (lo:real^N)$j /\ lo$j < (hi:real^N)$j`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z. sum(1..dimindex(:N)) (\i. (c:real^N)$i * z rpow (al:real^N)$i)`;
      `(b:num->real->real) j`; `(lo:real^N)$j`; `(hi:real^N)$j`]
     NS_INTEGRAL_WEIGHT_ROOT) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; IN_REAL_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->real` (LABEL_TAC "z")) THEN
  MP_TAC(ISPECL [`dimindex(:N)`; `\i. (c:real^N)$i`; `\i. (al:real^N)$i`;
                 `z:num->real`] NS_POWER_SUM_NO_ZERO_CHAIN) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      UNDISCH_TAC `~(c:real^N = vec 0)` THEN
      REWRITE_TAC[CART_EQ; VEC_COMPONENT];
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 < (lo:real^N)$k /\ lo$k <= (z:num->real) k` MP_TAC THENL
       [CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          USE_THEN "z" (MP_TAC o SPEC `k:num`) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]];
        REAL_ARITH_TAC];
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(z:num->real) k <= (hi:real^N)$k /\ hi$k < (lo:real^N)$(k + 1) /\
        lo$(k + 1) <= z(k + 1)` MP_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "z" (MP_TAC o SPEC `k:num`) THEN
          ANTS_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC];
          ASM_SIMP_TAC[];
          USE_THEN "z" (MP_TAC o SPEC `k + 1`) THEN
          ANTS_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC]];
        REAL_ARITH_TAC]];
    USE_THEN "z" (fun th -> MESON_TAC[th])]);;

