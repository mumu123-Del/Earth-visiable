(* ========================================================================= *)
(* Energy bound for blowup candidates (paper, Lemma 10.4).                   *)
(*                                                                           *)
(* For a blowup candidate (u,p,f,K) at viscosity nu >= 0 the kinetic energy  *)
(* E(t) = integral of |u(x,t)|^2 over R^3 is bounded on [0,1).  Route: K is  *)
(* compact, so it lies in a box Q; for t < 1 everything vanishes outside K,  *)
(* so E(t) is the integral over Q.  E is differentiable (Leibniz rule), the  *)
(* equations and integration by parts for compactly supported functions     *)
(* give E' <= 2 int u.f <= E + int |f|^2 <= E + M, and E(0) = 0, so a        *)
(* Gronwall argument gives E(t) <= (exp t - 1) M <= e M.                     *)
(* ========================================================================= *)

needs "src/ns_periodic_uniq.ml";;
needs "src/ns_bridge.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Part 0: integration by parts along a coordinate for functions vanishing   *)
(* outside a box, by the shift trick of NSPU_PERIODIC_INTEGRAL_DERIVATIVE    *)
(* (ns_periodic_uniq), with translation invariance of the integral over the  *)
(* whole space in place of periodicity.                                      *)
(* ------------------------------------------------------------------------- *)

let NSE_BOX_ESCAPE = prove
 (`!(a:real^N) b x c.
     ~(x IN interval[a - vec 1,b + vec 1]) /\ norm c <= &1
     ==> ~(x + c IN interval[a,b])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INTERVAL; NOT_FORALL_THM; NOT_IMP] THEN
  REWRITE_TAC[VECTOR_SUB_COMPONENT; VECTOR_ADD_COMPONENT; VEC_COMPONENT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:real^N`; `i:num`] COMPONENT_LE_NORM) THEN
  ASM_REAL_ARITH_TAC);;

let NSE_INTEGRAL_TRANSLATE_BOX = prove
 (`!(g:real^N->real) a b c.
     (\x. lift(g x)) integrable_on interval[a,b] /\
     (!x. ~(x IN interval[a,b]) ==> g x = &0) /\ norm c <= &1
     ==> integral (interval[a - vec 1,b + vec 1]) (\x. lift(g(x + c))) =
         integral (interval[a,b]) (\x. lift(g x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  ABBREV_TAC `i = integral (interval[a,b]) (\x. lift((g:real^N->real) x))` THEN
  SUBGOAL_THEN `((\x. lift((g:real^N->real) x)) has_integral i) (:real^N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_ON_SUPERSET THEN
    EXISTS_TAC `interval[a:real^N,b]` THEN ASM_SIMP_TAC[SUBSET_UNIV; LIFT_NUM] THEN
    EXPAND_TAC "i" THEN ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\x. lift((g:real^N->real)(x + c))) has_integral i) (:real^N)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\y:real^N. lift((g:real^N->real) y)`; `i:real^1`;
                   `(:real^N)`; `c:real^N`] HAS_INTEGRAL_TRANSLATION) THEN
    ASM_REWRITE_TAC[TRANSLATION_UNIV] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC[VECTOR_ADD_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. lift((g:real^N->real)(x + c))`;
                 `interval[a - vec 1:real^N,b + vec 1]`; `i:real^1`]
         HAS_INTEGRAL_RESTRICT_UNIV) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HAS_INTEGRAL_EQ THEN
  EXISTS_TAC `\x. lift((g:real^N->real)(x + c))` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(g:real^N->real)(x + c) = &0` (fun th -> REWRITE_TAC[th; LIFT_NUM]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC NSE_BOX_ESCAPE THEN
  ASM_REWRITE_TAC[]);;

let NSE_INTEGRAL_DERIVATIVE_COMPACT = prove
 (`!(g:real^N->real) g' j a b.
     1 <= j /\ j <= dimindex(:N) /\
     (!x. g real_continuous (at x)) /\ (!x. g' real_continuous (at x)) /\
     (!x. ((\s. g(x + s % basis j)) has_real_derivative g' x) (atreal (&0))) /\
     (!x. ~(x IN interval[a,b]) ==> g x = &0 /\ g' x = &0)
     ==> integral (interval[a,b]) (\x. lift(g' x)) = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. ~(x IN interval[a,b]) ==> (g:real^N->real) x = &0`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. ~(x IN interval[a,b]) ==> (g':real^N->real) x = &0`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^N s. (g:real^N->real)(x + s % basis j)`;
                 `\x:real^N s. (g':real^N->real)(x + s % basis j)`;
                 `a - vec 1:real^N`; `b + vec 1:real^N`; `-- &1`; `&1`; `&0`]
         NSPU_REAL_PARAMETRIC_INTEGRAL) THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC NSPU_LINE_DERIV_SHIFT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NSPU_RCONT_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[linear; FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
                  DROP_ADD; DROP_CMUL] THEN
      VECTOR_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC NSPU_RCONT_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
      REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `((\s. drop(integral (interval[a - vec 1,b + vec 1])
                 (\x. lift((g:real^N->real)(x + s % basis j)))))
     has_real_derivative &0) (atreal (&0) within real_interval[-- &1,&1])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC
     [`\s:real. drop(integral (interval[a,b]) (\x. lift((g:real^N->real) x)))`;
      `&1`] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_LT_01; IN_REAL_INTERVAL] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NSE_INTEGRAL_TRANSLATE_BOX THEN
    ASM_SIMP_TAC[NSPU_RCONT_INTEGRABLE; NORM_MUL; NORM_BASIS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. drop(integral (interval[a - vec 1,b + vec 1])
                (\x. lift((g:real^N->real)(x + s % basis j))))`;
    `real_interval[-- &1,&1]`; `&0`;
    `drop(integral (interval[a - vec 1,b + vec 1])
            (\x. lift((g':real^N->real) x)))`;
    `&0`] NS_REAL_DERIVATIVE_UNIQUE_WITHIN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[TRIVIAL_LIMIT_WITHIN_REALINTERVAL; IS_REALINTERVAL_INTERVAL;
             IN_REAL_INTERVAL; REAL_ARITH `-- &1 <= &0`; REAL_POS] THEN
    REWRITE_TAC[EXTENSION; IN_REAL_INTERVAL; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `&1`) THEN REAL_ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `integral (interval[a,b]) (\x. lift((g':real^N->real) x)) =
    integral (interval[a - vec 1,b + vec 1]) (\x. lift(g' x))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    MATCH_MP_TAC HAS_INTEGRAL_ON_SUPERSET THEN
    EXISTS_TAC `interval[a:real^N,b]` THEN
    ASM_SIMP_TAC[LIFT_NUM; GSYM HAS_INTEGRAL_INTEGRAL; NSPU_RCONT_INTEGRABLE] THEN
    REWRITE_TAC[SUBSET_INTERVAL; VECTOR_SUB_COMPONENT; VECTOR_ADD_COMPONENT;
                VEC_COMPONENT] THEN
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM DROP_EQ; DROP_VEC]]);;

(* ------------------------------------------------------------------------- *)
(* A Gronwall-type inequality: e(0) = 0 and e' <= e + M on [0,tmax] give     *)
(* e(t) <= (exp t - 1) M there (cf. NSPU_GRONWALL_ZERO in ns_periodic_uniq). *)
(* ------------------------------------------------------------------------- *)

let NSE_GRONWALL_AFFINE = prove
 (`!(e:real->real) e' M tmax.
     e(&0) = &0 /\
     (!t. t IN real_interval[&0,tmax]
          ==> (e has_real_derivative e' t) (atreal t within real_interval[&0,tmax]) /\
              e' t <= e t + M)
     ==> !t. t IN real_interval[&0,tmax] ==> e t <= (exp t - &1) * M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. --(exp(--x) * ((e:real->real) x + M))`;
                 `\x. --(exp(--x) * ((e':real->real) x - e x - M))`;
                 `real_interval[&0,tmax]`; `&0`; `t:real`]
         HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      NSPU_DIFF_TAC [ASSUME `((e:real->real) has_real_derivative e' x)
                             (atreal x within real_interval[&0,tmax])`] THEN
      REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= a * (y + m - x) ==> &0 <= --(a * (x - y - m))`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      ASM_REAL_ARITH_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_NEG_0; REAL_EXP_0; REAL_MUL_LID; REAL_ADD_LID] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < exp t` ASSUME_TAC THENL [REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `exp t * (exp(--t) * ((e:real->real) t + M)) <= exp t * M` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_MUL_ASSOC; REAL_EXP_NEG_MUL; REAL_MUL_LID] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 1: fixed-time views of space-time fields.  For a time t, nse_vel u t *)
(* i is the i-th component of u at time t as a function of the space point, *)
(* nse_dvel u t j i its partial along coordinate j (j = 4 is time),          *)
(* nse_ddvel u t j i the second partial twice along j, and nse_pr, nse_dpr   *)
(* the same for a scalar (real^1-valued) pressure.                           *)
(* ------------------------------------------------------------------------- *)

let nse_vel = new_definition
 `nse_vel (u:real^(3,1)finite_sum->real^3) t i (y:real^3) =
    u(pastecart y (lift t))$i`;;

let nse_dvel = new_definition
 `nse_dvel (u:real^(3,1)finite_sum->real^3) t j i (y:real^3) =
    partial_derivative j u (pastecart y (lift t))$i`;;

let nse_ddvel = new_definition
 `nse_ddvel (u:real^(3,1)finite_sum->real^3) t j i (y:real^3) =
    partial_derivative j (partial_derivative j u) (pastecart y (lift t))$i`;;

let nse_pr = new_definition
 `nse_pr (p:real^(3,1)finite_sum->real^1) t (y:real^3) =
    drop(p(pastecart y (lift t)))`;;

let nse_dpr = new_definition
 `nse_dpr (p:real^(3,1)finite_sum->real^1) t j (y:real^3) =
    drop(partial_derivative j p (pastecart y (lift t)))`;;

(* The energy flux of one field at time t (the flux of ns_periodic_uniq    *)
(* with the second field and pressure set to zero), and its derivative.    *)
let nse_flux = new_definition
 `nse_flux nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
           t j =
    nspu_flux nu (nse_vel u t) (\i y. &0) (nse_dvel u t) (\j i y. &0)
              (nse_pr p t) (\y. &0) j`;;

let nse_flux_deriv = new_definition
 `nse_flux_deriv nu (u:real^(3,1)finite_sum->real^3)
                 (p:real^(3,1)finite_sum->real^1) t j =
    nspu_flux_deriv nu (nse_vel u t) (\i y. &0) (nse_dvel u t) (\j i y. &0)
                    (nse_ddvel u t) (\j i y. &0) (nse_pr p t) (\y. &0)
                    (nse_dpr p t) (\j y. &0) j`;;

(* ------------------------------------------------------------------------- *)
(* Line derivatives and continuity of components of space-time maps.        *)
(* ------------------------------------------------------------------------- *)

let NSE_LIFT_COMPONENT_DIFFERENTIABLE = prove
 (`!(G:real^M->real^N) i z.
     G differentiable (at z) ==> (\x. lift(G x$i)) differentiable (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. lift((G:real^M->real^N) x$i)) = (\v:real^N. lift(v$i)) o G`
  SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF];
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
    ASM_REWRITE_TAC[DIFFERENTIABLE_LIFT_COMPONENT]]);;

let NSE_COMP_DERIV_SPACE = prove
 (`!(G:real^(3,1)finite_sum->real^N) i k y t.
     1 <= k /\ k <= 3 /\ G differentiable (at (pastecart y (lift t)))
     ==> ((\r. G(pastecart (y + r % basis k) (lift t))$i) has_real_derivative
          partial_derivative k G (pastecart y (lift t))$i) (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. lift((G:real^(3,1)finite_sum->real^N) z$i)`; `k:num`;
                 `y:real^3`; `t:real`] NS_HAS_REAL_DERIVATIVE_SPACE) THEN
  ASM_SIMP_TAC[NSE_LIFT_COMPONENT_DIFFERENTIABLE; PARTIAL_DERIVATIVE_COMPONENT;
               LIFT_DROP]);;

let NSE_COMP_DERIV_TIME = prove
 (`!(G:real^(3,1)finite_sum->real^N) i x t.
     G differentiable (at (pastecart x (lift t)))
     ==> ((\r. G(pastecart x (lift r))$i) has_real_derivative
          partial_derivative 4 G (pastecart x (lift t))$i) (atreal t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. lift((G:real^(3,1)finite_sum->real^N) z$i)`;
                 `x:real^3`; `t:real`] NS_HAS_REAL_DERIVATIVE_TIME) THEN
  ASM_SIMP_TAC[NSE_LIFT_COMPONENT_DIFFERENTIABLE; PARTIAL_DERIVATIVE_COMPONENT;
               LIFT_DROP]);;

let NSE_COMP_RCONT = prove
 (`!s (G:real^(3,1)finite_sum->real^N) i t y.
     open s /\ G continuous_on s /\ pastecart y (lift t) IN s
     ==> (\y. G(pastecart y (lift t))$i) real_continuous (at y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_LIFT_COMPONENT_COMPOSE THEN
  SUBGOAL_THEN `(\y. (G:real^(3,1)finite_sum->real^N)(pastecart y (lift t))) =
                G o (\y:real^3. pastecart y (lift t))` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_AT_ID; CONTINUOUS_CONST];
    ASM_MESON_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT]]);;

(* ------------------------------------------------------------------------- *)
(* The fixed-time fields of smooth maps: line derivatives, continuity,      *)
(* and vanishing where the maps vanish on an open set.                      *)
(* ------------------------------------------------------------------------- *)

let NSE_FIELDS_DERIV = prove
 (`!s (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) t.
     open s /\ smooth_map_on s u /\ smooth_map_on s p /\
     (!y. pastecart y (lift t) IN s)
     ==> (!i j y. 1 <= j /\ j <= 3
                  ==> ((\r. nse_vel u t i (y + r % basis j)) has_real_derivative
                       nse_dvel u t j i y) (atreal (&0)) /\
                      ((\r. nse_dvel u t j i (y + r % basis j)) has_real_derivative
                       nse_ddvel u t j i y) (atreal (&0))) /\
         (!j y. 1 <= j /\ j <= 3
                ==> ((\r. nse_pr p t (y + r % basis j)) has_real_derivative
                     nse_dpr p t j y) (atreal (&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[nse_vel; nse_dvel; nse_ddvel; nse_pr; nse_dpr] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NSE_COMP_DERIV_SPACE THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE];
    MATCH_MP_TAC NSE_COMP_DERIV_SPACE THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    MATCH_MP_TAC NS_HAS_REAL_DERIVATIVE_SPACE THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]]);;

let NSE_FIELDS_CONT = prove
 (`!s (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) t.
     open s /\ smooth_map_on s u /\ smooth_map_on s p /\
     (!y. pastecart y (lift t) IN s)
     ==> (!i j y. nse_vel u t i real_continuous (at y) /\
                  nse_dvel u t j i real_continuous (at y) /\
                  nse_ddvel u t j i real_continuous (at y) /\
                  nse_dpr p t j real_continuous (at y)) /\
         (!y. nse_pr p t real_continuous (at y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i. nse_vel (u:real^(3,1)finite_sum->real^3) t i =
         \y. u(pastecart y (lift t))$i) /\
    (!j i. nse_dvel (u:real^(3,1)finite_sum->real^3) t j i =
           \y. partial_derivative j u (pastecart y (lift t))$i) /\
    (!j i. nse_ddvel (u:real^(3,1)finite_sum->real^3) t j i =
           \y. partial_derivative j (partial_derivative j u) (pastecart y (lift t))$i) /\
    (!j. nse_dpr (p:real^(3,1)finite_sum->real^1) t j =
         \y. partial_derivative j p (pastecart y (lift t))$1) /\
    nse_pr (p:real^(3,1)finite_sum->real^1) t = \y. p(pastecart y (lift t))$1`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; nse_vel; nse_dvel; nse_ddvel; nse_dpr; nse_pr; drop];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSE_COMP_RCONT THEN
  EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

let NSE_FIELDS_VANISH = prove
 (`!w (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) t y.
     open w /\ (!z. z IN w ==> u z = vec 0 /\ p z = vec 0) /\
     pastecart y (lift t) IN w
     ==> (!i. nse_vel u t i y = &0) /\
         (!j i. nse_dvel u t j i y = &0) /\
         (!j i. nse_ddvel u t j i y = &0) /\
         nse_pr p t y = &0 /\
         (!j. nse_dpr p t j y = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!l z. z IN w ==> iterated_partial l (u:real^(3,1)finite_sum->real^3) z = vec 0) /\
    (!l z. z IN w ==> iterated_partial l (p:real^(3,1)finite_sum->real^1) z = vec 0)`
  MP_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC ITERATED_PARTIAL_VANISH_OPEN THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "U") (LABEL_TAC "P")) THEN
  REWRITE_TAC[nse_vel; nse_dvel; nse_ddvel; nse_pr; nse_dpr] THEN
  REMOVE_THEN "U" (fun th ->
    MP_TAC(REWRITE_RULE[iterated_partial] (ISPEC `[]:num list` th)) THEN
    MP_TAC(GEN `j:num` (REWRITE_RULE[iterated_partial] (ISPEC `[j:num]` th))) THEN
    MP_TAC(GEN `j:num` (REWRITE_RULE[iterated_partial] (ISPEC `[j:num; j]` th)))) THEN
  REMOVE_THEN "P" (fun th ->
    MP_TAC(REWRITE_RULE[iterated_partial] (ISPEC `[]:num list` th)) THEN
    MP_TAC(GEN `j:num` (REWRITE_RULE[iterated_partial] (ISPEC `[j:num]` th)))) THEN
  ASM_SIMP_TAC[VEC_COMPONENT; DROP_VEC]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: the energy flux at a fixed time: continuity, line derivative,     *)
(* vanishing, and zero integral over a box outside which the fields vanish.  *)
(* ------------------------------------------------------------------------- *)

let NSE_FLUX_FACTS = prove
 (`!s nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) t j.
     open s /\ smooth_map_on s u /\ smooth_map_on s p /\
     (!y. pastecart y (lift t) IN s) /\ 1 <= j /\ j <= 3
     ==> (!y. nse_flux nu u p t j real_continuous (at y) /\
              nse_flux_deriv nu u p t j real_continuous (at y)) /\
         (!y. ((\r. nse_flux nu u p t j (y + r % basis j)) has_real_derivative
               nse_flux_deriv nu u p t j y) (atreal (&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `p:real^(3,1)finite_sum->real^1`; `t:real`] NSE_FIELDS_CONT) THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `p:real^(3,1)finite_sum->real^1`; `t:real`] NSE_FIELDS_DERIV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[nse_flux; nse_flux_deriv] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSPU_FLUX_CONT THEN
    ASM_REWRITE_TAC[REAL_CONTINUOUS_CONST];
    MATCH_MP_TAC NSPU_FLUX_DERIV THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_CONST]]);;

let NSE_FLUX_ZERO = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) t j y.
     (!i. nse_vel u t i y = &0) /\ (!j i. nse_dvel u t j i y = &0) /\
     (!j i. nse_ddvel u t j i y = &0) /\ nse_pr p t y = &0 /\
     (!j. nse_dpr p t j y = &0)
     ==> nse_flux nu u p t j y = &0 /\ nse_flux_deriv nu u p t j y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[nse_flux; nse_flux_deriv; nspu_flux; nspu_flux_deriv] THEN
  REWRITE_TAC[SUM_3] THEN REAL_ARITH_TAC);;

let NSE_FLUX_INTEGRAL_ZERO = prove
 (`!s w nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
     t j a b.
     open s /\ smooth_map_on s u /\ smooth_map_on s p /\
     (!y. pastecart y (lift t) IN s) /\
     open w /\ (!z. z IN w ==> u z = vec 0 /\ p z = vec 0) /\
     (!y. ~(y IN interval[a,b]) ==> pastecart y (lift t) IN w) /\
     1 <= j /\ j <= 3
     ==> integral (interval[a,b]) (\y. lift(nse_flux_deriv nu u p t j y)) = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `nu:real`;
                 `u:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                 `t:real`; `j:num`] NSE_FLUX_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NSE_INTEGRAL_DERIVATIVE_COMPACT THEN
  EXISTS_TAC `nse_flux nu (u:real^(3,1)finite_sum->real^3)
                (p:real^(3,1)finite_sum->real^1) t j` THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[DIMINDEX_3; ETA_AX] THEN
  X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN MATCH_MP_TAC NSE_FLUX_ZERO THEN
  MATCH_MP_TAC NSE_FIELDS_VANISH THEN EXISTS_TAC `w:real^(3,1)finite_sum->bool` THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pointwise energy inequality for one field with forcing: by the        *)
(* equations and the divergence condition,                                   *)
(*   u . du/dt = u . f + div(flux) - nu |grad u|^2 <= u . f + div(flux),     *)
(* and 2 u . f <= |u|^2 + |f|^2.                                             *)
(* ------------------------------------------------------------------------- *)

let NSE_POINTWISE_ENERGY = prove
 (`!nu (U:num->real^3->real) (DU:num->num->real^3->real)
     (DDU:num->num->real^3->real) (P:real^3->real) (DP:num->real^3->real)
     (TU:num->real^3->real) (FF:num->real^3->real) y.
     &0 <= nu /\
     (!i. 1 <= i /\ i <= 3
          ==> TU i y + sum(1..3) (\j. U j y * DU j i y) -
              nu * sum(1..3) (\j. DDU j i y) + DP i y = FF i y) /\
     sum(1..3) (\i. DU i i y) = &0
     ==> &2 * sum(1..3) (\i. U i y * TU i y) <=
         sum(1..3) (\i. U i y pow 2) + sum(1..3) (\i. FF i y pow 2) +
         &2 * sum(1..3) (\j. nspu_flux_deriv nu U (\i y. &0) DU (\j i y. &0) DDU
                               (\j i y. &0) P (\y. &0) DP (\j y. &0) j y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= 3
          ==> (TU:num->real^3->real) i y =
              (FF:num->real^3->real) i y -
              sum(1..3) (\j. (U:num->real^3->real) j y *
                             (DU:num->num->real^3->real) j i y) +
              nu * sum(1..3) (\j. (DDU:num->num->real^3->real) j i y) -
              (DP:num->real^3->real) i y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MP_TAC(SPEC `i:num` th) THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      ALL_TAC]) THEN
  SUBGOAL_THEN `(DU:num->num->real^3->real) 3 3 y = --(DU 1 1 y) - DU 2 2 y`
  ASSUME_TAC THENL
   [UNDISCH_TAC `sum(1..3) (\i. (DU:num->num->real^3->real) i i y) = &0` THEN
    REWRITE_TAC[SUM_3] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= nu * sum(1..3) (\i. sum(1..3)
                 (\j. (DU:num->num->real^3->real) j i y pow 2))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPEC `(U:num->real^3->real) 1 y - (FF:num->real^3->real) 1 y`
    REAL_LE_POW_2) THEN
  MP_TAC(SPEC `(U:num->real^3->real) 2 y - (FF:num->real^3->real) 2 y`
    REAL_LE_POW_2) THEN
  MP_TAC(SPEC `(U:num->real^3->real) 3 y - (FF:num->real^3->real) 3 y`
    REAL_LE_POW_2) THEN
  REWRITE_TAC[nspu_flux_deriv; SUM_3] THEN
  ASM_SIMP_TAC[ARITH; SUM_3] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Integrating the pointwise inequality over a region where the flux        *)
(* derivatives have zero integral.                                          *)
(* ------------------------------------------------------------------------- *)

let NSE_INTEGRAL_LE_FLUX = prove
 (`!(h:real^N->real) (d:num->real^N->real) e1 e2 s.
     (\x. lift(h x)) integrable_on s /\ (\x. lift(e1 x)) integrable_on s /\
     (\x. lift(e2 x)) integrable_on s /\
     (!k. 1 <= k /\ k <= 3 ==> ((\x. lift(d k x)) has_integral vec 0) s) /\
     (!x. x IN s ==> h x <= e1 x + e2 x + &2 * sum(1..3) (\k. d k x))
     ==> drop(integral s (\x. lift(h x))) <=
         drop(integral s (\x. lift(e1 x))) + drop(integral s (\x. lift(e2 x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\x. lift((e1:real^N->real) x + e2 x +
               &2 * sum(1..3) (\k. (d:num->real^N->real) k x))) has_integral
     (integral s (\x. lift(e1 x)) + integral s (\x. lift(e2 x)) +
      &2 % (vec 0 + vec 0 + vec 0))) s`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUM_3; LIFT_ADD; LIFT_CMUL] THEN
    MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
    REPEAT(MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral s (\x. lift((e1:real^N->real) x + e2 x +
                 &2 * sum(1..3) (\k. (d:num->real^N->real) k x))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_LE THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[integrable_on] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[LIFT_DROP]];
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    REWRITE_TAC[DROP_ADD; DROP_CMUL; DROP_VEC] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: the energy inequality at a fixed time for solutions of the       *)
(* forced equations whose velocity and pressure vanish near the complement   *)
(* of a box: integral over the box of 2 u . du/dt is at most the integral   *)
(* of |u|^2 plus the integral of |f|^2.                                      *)
(* ------------------------------------------------------------------------- *)

let NSE_ENERGY_DERIV_LE = prove
 (`!nu ss w (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
     (f:real^(3,1)finite_sum->real^3) t a b.
     &0 <= nu /\ open ss /\ smooth_map_on ss u /\ smooth_map_on ss p /\
     f continuous_on (:real^(3,1)finite_sum) /\
     (!y. pastecart y (lift t) IN ss) /\
     open w /\ (!z. z IN w ==> u z = vec 0 /\ p z = vec 0) /\
     (!y. ~(y IN interval[a,b]) ==> pastecart y (lift t) IN w) /\
     (!y. ns_residual nu u p (pastecart y (lift t)) = f(pastecart y (lift t)) /\
          ns_div u (pastecart y (lift t)) = &0)
     ==> drop(integral (interval[a,b])
               (\y. lift(&2 * sum(1..3) (\i. nse_vel u t i y * nse_dvel u t 4 i y)))) <=
         drop(integral (interval[a,b])
               (\y. lift(sum(1..3) (\i. nse_vel u t i y pow 2)))) +
         drop(integral (interval[a,b])
               (\y. lift(sum(1..3) (\i. nse_vel f t i y pow 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ss:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `p:real^(3,1)finite_sum->real^1`; `t:real`] NSE_FIELDS_CONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i y. nse_vel (f:real^(3,1)finite_sum->real^3) t i real_continuous (at y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN `nse_vel (f:real^(3,1)finite_sum->real^3) t i =
                  \y. f(pastecart y (lift t))$i` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; nse_vel]; ALL_TAC] THEN
    MATCH_MP_TAC NSE_COMP_RCONT THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k y. 1 <= k /\ k <= 3
          ==> nse_flux_deriv nu (u:real^(3,1)finite_sum->real^3)
                (p:real^(3,1)finite_sum->real^1) t k real_continuous (at y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ss:real^(3,1)finite_sum->bool`; `nu:real`;
                   `u:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                   `t:real`; `k:num`] NSE_FLUX_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NSE_INTEGRAL_LE_FLUX THEN
  EXISTS_TAC `\k. nse_flux_deriv nu (u:real^(3,1)finite_sum->real^3)
                    (p:real^(3,1)finite_sum->real^1) t k` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NSPU_RCONT_INTEGRABLE THEN GEN_TAC THEN
    REWRITE_TAC[SUM_3] THEN NSPU_RCONT_SIMP_TAC;
    MATCH_MP_TAC NSPU_RCONT_INTEGRABLE THEN GEN_TAC THEN
    REWRITE_TAC[SUM_3] THEN NSPU_RCONT_SIMP_TAC;
    MATCH_MP_TAC NSPU_RCONT_INTEGRABLE THEN GEN_TAC THEN
    REWRITE_TAC[SUM_3] THEN NSPU_RCONT_SIMP_TAC;
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ss:real^(3,1)finite_sum->bool`; `w:real^(3,1)finite_sum->bool`;
                   `nu:real`; `u:real^(3,1)finite_sum->real^3`;
                   `p:real^(3,1)finite_sum->real^1`; `t:real`; `k:num`;
                   `a:real^3`; `b:real^3`] NSE_FLUX_INTEGRAL_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC NSPU_RCONT_INTEGRABLE THEN ASM_SIMP_TAC[ETA_AX];
    X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN REWRITE_TAC[nse_flux_deriv] THEN
    MATCH_MP_TAC NSE_POINTWISE_ENERGY THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[nse_vel; nse_dvel; nse_ddvel; nse_dpr] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`nu:real`; `u:real^(3,1)finite_sum->real^3`;
                     `p:real^(3,1)finite_sum->real^1`;
                     `pastecart (y:real^3) (lift t)`; `i:num`] NS_RESIDUAL_COMPONENT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      REWRITE_TAC[GSYM ns_div] THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: the time derivative of the energy over a box (Leibniz rule).     *)
(* ------------------------------------------------------------------------- *)

let NSE_ENERGY_HAS_DERIV = prove
 (`!ss (u:real^(3,1)finite_sum->real^3) a b tmax t.
     open ss /\ smooth_map_on ss u /\
     (!y r. &0 <= r /\ r <= tmax ==> pastecart y (lift r) IN ss) /\
     t IN real_interval[&0,tmax]
     ==> ((\r. drop(integral (interval[a,b])
                      (\y. lift(sum(1..3) (\i. nse_vel u r i y pow 2)))))
          has_real_derivative
          drop(integral (interval[a,b])
                 (\y. lift(&2 * sum(1..3) (\i. nse_vel u t i y * nse_dvel u t 4 i y)))))
         (atreal t within real_interval[&0,tmax])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\y:real^3 r. sum(1..3) (\i. nse_vel (u:real^(3,1)finite_sum->real^3) r i y pow 2)`;
    `\y:real^3 r. &2 * sum(1..3) (\i. nse_vel (u:real^(3,1)finite_sum->real^3) r i y *
                                       nse_dvel u r 4 i y)`;
    `a:real^3`; `b:real^3`; `&0`; `tmax:real`; `t:real`]
   NSPU_REAL_PARAMETRIC_INTEGRAL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:real^3`; `r:real`] THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN
     `!i. ((\r. nse_vel (u:real^(3,1)finite_sum->real^3) r i y) has_real_derivative
           nse_dvel u r 4 i y) (atreal r)`
    MP_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[nse_vel; nse_dvel] THEN
      MATCH_MP_TAC NSE_COMP_DERIV_TIME THEN
      ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
    REPEAT DISCH_TAC THEN REWRITE_TAC[SUM_3] THEN NSPU_DIFF_ASM_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN
     `(\z. lift(&2 * sum(1..3)
              (\i. nse_vel (u:real^(3,1)finite_sum->real^3) (drop(sndcart z)) i (fstcart z) *
                   nse_dvel u (drop(sndcart z)) 4 i (fstcart z)))) =
      (\z. &2 % lift(u z dot partial_derivative 4 u z))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; nse_vel; nse_dvel; LIFT_DROP; PASTECART_FST_SND;
                  DOT_3; SUM_3; LIFT_CMUL];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `ss:real^(3,1)finite_sum->bool` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_LIFT_DOT2 THEN REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
      REWRITE_TAC[SUBSET; FORALL_PASTECART; PASTECART_IN_PCROSS; IN_INTERVAL_1;
                  FORALL_LIFT; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `r:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MATCH_MP_TAC NSPU_RCONT_INTEGRABLE THEN GEN_TAC THEN
    SUBGOAL_THEN
     `!i y. nse_vel (u:real^(3,1)finite_sum->real^3) r i real_continuous (at y)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN `nse_vel (u:real^(3,1)finite_sum->real^3) r i =
                    \y. u(pastecart y (lift r))$i` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; nse_vel]; ALL_TAC] THEN
      MATCH_MP_TAC NSE_COMP_RCONT THEN EXISTS_TAC `ss:real^(3,1)finite_sum->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
      ALL_TAC] THEN
    REWRITE_TAC[SUM_3] THEN NSPU_RCONT_SIMP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: auxiliary facts for the main theorem: the energy density as a sum *)
(* of squares, integrals over the whole space of functions vanishing         *)
(* outside a box, a uniform bound for the force energy, and open sets.       *)
(* ------------------------------------------------------------------------- *)

let NSE_NORM_POW2_VEL = prove
 (`!(u:real^(3,1)finite_sum->real^3) t y.
     norm(u(pastecart y (lift t))) pow 2 = sum(1..3) (\i. nse_vel u t i y pow 2)`,
  REWRITE_TAC[NORM_POW_2; DOT_3; SUM_3; nse_vel; REAL_POW_2]);;

let NSE_INTEGRAL_UNIV_BOX = prove
 (`!(g:real^N->real) a b.
     (!x. g real_continuous (at x)) /\ (!x. ~(x IN interval[a,b]) ==> g x = &0)
     ==> (\x. lift(g x)) integrable_on (:real^N) /\
         integral (:real^N) (\x. lift(g x)) = integral (interval[a,b]) (\x. lift(g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((\x. lift((g:real^N->real) x)) has_integral
     integral (interval[a,b]) (\x. lift(g x))) (:real^N)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_ON_SUPERSET THEN EXISTS_TAC `interval[a:real^N,b]` THEN
    ASM_SIMP_TAC[SUBSET_UNIV; LIFT_NUM; GSYM HAS_INTEGRAL_INTEGRAL;
                 NSPU_RCONT_INTEGRABLE];
    MESON_TAC[integrable_on; INTEGRAL_UNIQUE]]);;

let NSE_FORCE_BOUND = prove
 (`!(f:real^(3,1)finite_sum->real^3) a b.
     f continuous_on (:real^(3,1)finite_sum)
     ==> ?M. &0 <= M /\
             !t. &0 <= t /\ t <= &1
                 ==> drop(integral (interval[a,b])
                            (\y. lift(sum(1..3) (\i. nse_vel f t i y pow 2)))) <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^(3,1)finite_sum->real^3`;
                 `interval[a:real^3,b] PCROSS interval[lift(&0),lift(&1)]`]
    CONTINUOUS_COMPACT_NORM_BOUND) THEN
  ANTS_TAC THENL
   [SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^(3,1)finite_sum)` THEN ASM_REWRITE_TAC[SUBSET_UNIV];
    DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `content(interval[a:real^3,b]) * B pow 2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[CONTENT_POS_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (interval[a:real^3,b]) (\y. lift(B pow 2)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_LE THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NSPU_RCONT_INTEGRABLE THEN GEN_TAC THEN
      SUBGOAL_THEN
       `!i y. nse_vel (f:real^(3,1)finite_sum->real^3) t i real_continuous (at y)`
      ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN
        SUBGOAL_THEN `nse_vel (f:real^(3,1)finite_sum->real^3) t i =
                      \y. f(pastecart y (lift t))$i` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; nse_vel]; ALL_TAC] THEN
        MATCH_MP_TAC NSE_COMP_RCONT THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
        ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
        ALL_TAC] THEN
      REWRITE_TAC[SUM_3] THEN NSPU_RCONT_SIMP_TAC;
      REWRITE_TAC[INTEGRABLE_CONST];
      X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
      REWRITE_TAC[GSYM NSE_NORM_POW2_VEL] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[PASTECART_IN_PCROSS; IN_INTERVAL_1; LIFT_DROP]];
    REWRITE_TAC[INTEGRAL_CONST; DROP_CMUL; LIFT_DROP; REAL_LE_REFL]]);;

(* Provenance: the proof of NS_OPEN_BEFORE_ONE in ns_endgame_d.ml, copied   *)
(* to avoid loading that unit.                                              *)
let NSE_OPEN_BEFORE_ONE = prove
 (`open {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`,
  MP_TAC(ISPECL [`pastecart (vec 0:real^3) (lift(&1))`; `&1`] OPEN_HALFSPACE_LT) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN
  ONCE_REWRITE_TAC[GSYM PASTECART_FST_SND] THEN
  REWRITE_TAC[DOT_PASTECART; FSTCART_PASTECART; SNDCART_PASTECART; DOT_LZERO;
              REAL_ADD_LID; DOT_1; LIFT_DROP; DROP_VEC] THEN
  REWRITE_TAC[GSYM drop; LIFT_DROP; REAL_MUL_LID]);;

let NSE_OPEN_BEFORE_ONE_OUTSIDE = prove
 (`!K:real^3->bool.
     closed K
     ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ~(fstcart z IN K)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ~(fstcart z IN K)} =
    {z | drop(sndcart z) < &1} INTER {z | ~(fstcart z IN K)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM];
    MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[NSE_OPEN_BEFORE_ONE; NS_OPEN_SPACE_NOTIN]]);;

(* ------------------------------------------------------------------------- *)
(* Part 6: the energy bound over a box containing K, by Gronwall, and the    *)
(* main theorem (paper, Lemma 10.4).                                         *)
(* ------------------------------------------------------------------------- *)

let NSE_BOX_ENERGY_BOUND = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
     (f:real^(3,1)finite_sum->real^3) (K:real^3->bool) a b M t.
     &0 <= nu /\ ns_blowup_candidate nu u p f K /\ K SUBSET interval[a,b] /\
     (!r. &0 <= r /\ r <= &1
          ==> drop(integral (interval[a,b])
                     (\y. lift(sum(1..3) (\i. nse_vel f r i y pow 2)))) <= M) /\
     &0 <= t /\ t < &1
     ==> drop(integral (interval[a,b])
                (\y. lift(sum(1..3) (\i. nse_vel u t i y pow 2)))) <=
         (exp t - &1) * M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_blowup_candidate] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ~(fstcart z IN K)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSE_OPEN_BEFORE_ONE_OUTSIDE THEN ASM_SIMP_TAC[COMPACT_IMP_CLOSED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\r. drop(integral (interval[a,b])
                (\y. lift(sum(1..3) (\i. nse_vel (u:real^(3,1)finite_sum->real^3)
                                           r i y pow 2))))`;
    `\r. drop(integral (interval[a,b])
                (\y. lift(&2 * sum(1..3) (\i. nse_vel (u:real^(3,1)finite_sum->real^3)
                                                r i y * nse_dvel u r 4 i y))))`;
    `M:real`; `t:real`] NSE_GRONWALL_AFFINE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `!y i. nse_vel (u:real^(3,1)finite_sum->real^3) (&0) i y = &0`
      (fun th -> REWRITE_TAC[th]) THENL
       [REPEAT GEN_TAC THEN REWRITE_TAC[nse_vel] THEN
        SUBGOAL_THEN `(u:real^(3,1)finite_sum->real^3) (pastecart y (lift(&0))) = vec 0`
        (fun th -> REWRITE_TAC[th; VEC_COMPONENT]) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (y:real^3) (lift(&0))` o
          check (fun th -> can (find_term ((=) `t0:real`)) (concl th) &&
                           is_forall (concl th))) THEN
        REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP] THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[SUM_3] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC[LIFT_NUM; INTEGRAL_0; DROP_VEC];
      ALL_TAC] THEN
    X_GEN_TAC `r:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `r < &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSE_ENERGY_HAS_DERIV THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_REWRITE_TAC[NSE_OPEN_BEFORE_ONE; IN_REAL_INTERVAL; IN_ELIM_THM;
                      SNDCART_PASTECART; LIFT_DROP] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `drop(integral (interval[a,b])
             (\y. lift(sum(1..3) (\i. nse_vel (u:real^(3,1)finite_sum->real^3)
                                        r i y pow 2)))) +
      drop(integral (interval[a,b])
             (\y. lift(sum(1..3) (\i. nse_vel (f:real^(3,1)finite_sum->real^3)
                                        r i y pow 2))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSE_ENERGY_DERIV_LE THEN
      MAP_EVERY EXISTS_TAC
       [`nu:real`; `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
        `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ~(fstcart z IN K)}`;
        `p:real^(3,1)finite_sum->real^1`] THEN
      ASM_SIMP_TAC[NSE_OPEN_BEFORE_ONE; SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
      REWRITE_TAC[IN_ELIM_THM; SNDCART_PASTECART; FSTCART_PASTECART; LIFT_DROP] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o
          check (fun th -> can (find_term ((=) `t0:real`)) (concl th) &&
                           is_forall (concl th))) THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `(K:real^3->bool) SUBSET interval[a,b]` THEN SET_TAC[];
        GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP]];
      MATCH_MP_TAC(REAL_ARITH `y <= m ==> x + y <= x + m`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `t:real`) THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]]);;

let NS_CANDIDATE_ENERGY_BOUND = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
     (f:real^(3,1)finite_sum->real^3) K.
     &0 <= nu /\ ns_blowup_candidate nu u p f K
     ==> ?C. !t. &0 <= t /\ t < &1
             ==> (\x. lift(norm(u(pastecart x (lift t))) pow 2)) integrable_on (:real^3) /\
                 drop(integral (:real^3) (\x. lift(norm(u(pastecart x (lift t))) pow 2))) <= C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_blowup_candidate]) THEN
  SUBGOAL_THEN `?a b:real^3. (K:real^3->bool) SUBSET interval[a,b]`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC BOUNDED_SUBSET_CLOSED_INTERVAL THEN
    ASM_SIMP_TAC[COMPACT_IMP_BOUNDED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^(3,1)finite_sum->real^3`; `a:real^3`; `b:real^3`]
    NSE_FORCE_BOUND) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `exp(&1) * M` THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  REWRITE_TAC[NSE_NORM_POW2_VEL] THEN
  MP_TAC(ISPECL
   [`\y. sum(1..3) (\i. nse_vel (u:real^(3,1)finite_sum->real^3) t i y pow 2)`;
    `a:real^3`; `b:real^3`] NSE_INTEGRAL_UNIV_BOX) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN
       `!i y. nse_vel (u:real^(3,1)finite_sum->real^3) t i real_continuous (at y)`
      ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN
        SUBGOAL_THEN `nse_vel (u:real^(3,1)finite_sum->real^3) t i =
                      \y. u(pastecart y (lift t))$i` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; nse_vel]; ALL_TAC] THEN
        MATCH_MP_TAC NSE_COMP_RCONT THEN
        EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
        ASM_SIMP_TAC[NSE_OPEN_BEFORE_ONE; SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
        ASM_REWRITE_TAC[IN_ELIM_THM; SNDCART_PASTECART; LIFT_DROP];
        ALL_TAC] THEN
      REWRITE_TAC[SUM_3] THEN NSPU_RCONT_SIMP_TAC;
      X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN REWRITE_TAC[nse_vel] THEN
      SUBGOAL_THEN `(u:real^(3,1)finite_sum->real^3) (pastecart y (lift t)) = vec 0`
      (fun th -> REWRITE_TAC[th; VEC_COMPONENT; SUM_3]) THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (y:real^3) (lift t)` o
          check (fun th -> can (find_term ((=) `t0:real`)) (concl th) &&
                           is_forall (concl th))) THEN
        REWRITE_TAC[SNDCART_PASTECART; FSTCART_PASTECART; LIFT_DROP] THEN
        ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
        CONV_TAC REAL_RAT_REDUCE_CONV]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(exp t - &1) * M` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSE_BOX_ENERGY_BOUND THEN
      MAP_EVERY EXISTS_TAC [`nu:real`; `p:real^(3,1)finite_sum->real^1`;
                            `f:real^(3,1)finite_sum->real^3`; `K:real^3->bool`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y ==> x - &1 <= y`) THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC]]);;

