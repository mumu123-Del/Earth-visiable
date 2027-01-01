needs "src/ns_spacetime.ml";;
type_invention_error := true;;

(* ========================================================================= *)
(* Uniqueness of periodic classical solutions of the Navier-Stokes system    *)
(* on R^3 x [0,tmax] by the energy method (the classical uniqueness behind   *)
(* Clay alternative (D), end of Corollary 10.6 of the paper).                *)
(*                                                                           *)
(* Plan: w = u1 - u2, E(t) = integral over the unit cube Q of the sum of     *)
(* the squares of the components of w.  E is differentiable in t (Leibniz   *)
(* rule), periodic integration by parts kills the transport, viscous-cross  *)
(* and pressure terms, the stretching term is bounded by M E, so E' <= 2M E *)
(* with E(0) = 0 and E >= 0, hence E = 0, hence w = 0 on Q and by           *)
(* periodicity everywhere.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Differentiation under the integral sign (Leibniz integral rule).          *)
(* Adapted from earlier HOL Light work; only library lemmas are used.       *)
(* ------------------------------------------------------------------------- *)

let SLICE_CONTINUOUS_FST = prove
 (`!(k:real^M->real^P->real^N) a b c d t.
     (\z. k (fstcart z) (sndcart z)) continuous_on
       interval[pastecart a c,pastecart b d] /\
     t IN interval[c,d]
     ==> (\s. k s t) continuous_on interval[a,b]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\s. (k:real^M->real^P->real^N) s t) =
                (\z. k (fstcart z) (sndcart z)) o (\s. pastecart s t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[pastecart (a:real^M) (c:real^P),pastecart b d]` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GSYM PCROSS_INTERVAL;
                    PASTECART_IN_PCROSS] THEN
    ASM_SIMP_TAC[]]);;

let ONORM_DROP_CMUL_LE = prove
 (`!v:real^N B. norm v <= B ==> onorm(\h:real^1. drop h % v) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\h:real^1. drop h % (v:real^N)` ONORM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
  X_GEN_TAC `h:real^1` THEN REWRITE_TAC[NORM_MUL] THEN
  SIMP_TAC[NORM_REAL; GSYM drop] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[REAL_ABS_POS]);;

let LEIBNIZ_ARITH = prove
 (`!e n C. &0 < e /\ &0 <= n /\ &0 <= C ==> (e / (C + &1) * n) * C <= e * n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(e / (C + &1) * n) * C = e * n - (e * n) / (C + &1)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 <= C` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x - y <= x`) THEN
  MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let PARAMETRIC_MVT_BOUND = prove
 (`!(g:real^1->real^N) g' v t0 t B.
     (!tau. tau IN segment[t0,t]
            ==> (g has_vector_derivative g' tau) (at tau within segment[t0,t])) /\
     (!tau. tau IN segment[t0,t] ==> norm(g' tau - v) <= B)
     ==> norm(g t - g t0 - drop(t - t0) % v) <= B * norm(t - t0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\tau. (g:real^1->real^N) tau - drop tau % v`;
                 `\tau h. drop h % ((g':real^1->real^N) tau - v)`;
                 `segment[t0:real^1,t]`; `B:real`] DIFFERENTIABLE_BOUND) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CONVEX_SEGMENT] THEN CONJ_TAC THEN
    X_GEN_TAC `tau:real^1` THEN DISCH_TAC THENL
     [REWRITE_TAC[GSYM has_vector_derivative] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[has_vector_derivative] THEN
      MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
      MATCH_MP_TAC ONORM_DROP_CMUL_LE THEN ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`t:real^1`; `t0:real^1`]) THEN
    REWRITE_TAC[ENDS_IN_SEGMENT; DROP_SUB] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    VECTOR_ARITH_TAC]);;

let HAS_VECTOR_DERIVATIVE_PARAMETRIC_INTEGRAL = prove
 (`!(f:real^M->real^1->real^N) ft a b c d t0.
     (!s t. s IN interval[a,b] /\ t IN interval[c,d]
            ==> ((\t. f s t) has_vector_derivative ft s t)
                (at t within interval[c,d])) /\
     (\z. ft (fstcart z) (sndcart z)) continuous_on
        interval[pastecart a c,pastecart b d] /\
     (!t. t IN interval[c,d] ==> (\s. f s t) integrable_on interval[a,b]) /\
     t0 IN interval[c,d]
     ==> ((\t. integral (interval[a,b]) (\s. f s t)) has_vector_derivative
          integral (interval[a,b]) (\s. ft s t0))
         (at t0 within interval[c,d])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN interval[c,d]
        ==> (\s. (ft:real^M->real^1->real^N) s t) integrable_on interval[a,b]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC SLICE_CONTINUOUS_FST THEN
    MAP_EVERY EXISTS_TAC [`c:real^1`; `d:real^1`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[has_vector_derivative; HAS_DERIVATIVE_WITHIN_ALT] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `C = content(interval[a:real^M,b])` THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[CONTENT_POS_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. (ft:real^M->real^1->real^N) (fstcart z) (sndcart z)`;
                 `interval[pastecart (a:real^M) (c:real^1),pastecart b d]`]
    COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ASM_REWRITE_TAC[COMPACT_INTERVAL; uniformly_continuous_on] THEN
  DISCH_THEN(MP_TAC o SPEC `e / (C + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= C ==> &0 < C + &1`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `del:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real^1` THEN STRIP_TAC THEN
  SUBGOAL_THEN `segment[t0:real^1,t] SUBSET interval[c,d]` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:real^1`; `d:real^1`] CONVEX_INTERVAL) THEN
    REWRITE_TAC[CONVEX_CONTAINS_SEGMENT] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN interval[a,b]
        ==> norm((f:real^M->real^1->real^N) s t - f s t0 -
                 drop(t - t0) % ft s t0) <= e / (C + &1) * norm(t - t0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:real^M` THEN DISCH_TAC THEN
    MATCH_MP_TAC PARAMETRIC_MVT_BOUND THEN
    EXISTS_TAC `(ft:real^M->real^1->real^N) s` THEN CONJ_TAC THEN
    X_GEN_TAC `tau:real^1` THEN DISCH_TAC THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_WITHIN_SUBSET THEN
      EXISTS_TAC `interval[c:real^1,d]` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (fun t -> try fst(dest_const t) = "has_vector_derivative"
                                 with Failure _ -> false)) (concl th))) THEN
      ASM SET_TAC[];
      MATCH_MP_TAC REAL_LT_IMP_LE THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart (s:real^M) (t0:real^1)`;
                                    `pastecart (s:real^M) (tau:real^1)`]) THEN
      REWRITE_TAC[GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS; FSTCART_PASTECART;
                  SNDCART_PASTECART; DIST_PASTECART_CANCEL] THEN
      REWRITE_TAC[dist] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`t0:real^1`; `t:real^1`; `tau:real^1`]
        DIST_IN_CLOSED_SEGMENT) THEN
      ASM_REWRITE_TAC[dist] THEN
      MP_TAC(ISPECL [`t0:real^1`; `t:real^1`] NORM_SUB) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. (f:real^M->real^1->real^N) s t - f s t0 - drop(t - t0) % ft s t0`;
    `a:real^M`; `b:real^M`;
    `integral (interval[a,b]) (\s. (f:real^M->real^1->real^N) s t) -
     integral (interval[a,b]) (\s. f s t0) -
     drop(t - t0) % integral (interval[a,b]) (\s. ft s t0)`;
    `e / (C + &1) * norm(t - t0:real^1)`] HAS_INTEGRAL_BOUND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THEN
        MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
        MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MATCH_MP_TAC LEIBNIZ_ARITH THEN ASM_REWRITE_TAC[NORM_POS_LE]);;


(* Real-valued form of the Leibniz rule, parameter in a real interval.     *)

let NSPU_REAL_PARAMETRIC_INTEGRAL = prove
 (`!(h:real^M->real->real) h' a b c d t0.
     (!x s. x IN interval[a,b] /\ s IN real_interval[c,d]
            ==> ((\s. h x s) has_real_derivative h' x s)
                (atreal s within real_interval[c,d])) /\
     (\z. lift(h' (fstcart z) (drop(sndcart z)))) continuous_on
        (interval[a,b] PCROSS interval[lift c,lift d]) /\
     (!s. s IN real_interval[c,d]
          ==> (\x. lift(h x s)) integrable_on interval[a,b]) /\
     t0 IN real_interval[c,d]
     ==> ((\s. drop(integral (interval[a,b]) (\x. lift(h x s))))
          has_real_derivative
          drop(integral (interval[a,b]) (\x. lift(h' x t0))))
         (atreal t0 within real_interval[c,d])`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_WITHIN; IMAGE_LIFT_REAL_INTERVAL] THEN
  REWRITE_TAC[o_DEF; LIFT_DROP] THEN
  MP_TAC(ISPECL [`\x:real^M t:real^1. lift((h:real^M->real->real) x (drop t))`;
                 `\x:real^M t:real^1. lift((h':real^M->real->real) x (drop t))`;
                 `a:real^M`; `b:real^M`; `lift c`; `lift d`; `lift t0`]
         HAS_VECTOR_DERIVATIVE_PARAMETRIC_INTEGRAL) THEN
  REWRITE_TAC[LIFT_DROP; GSYM PCROSS_INTERVAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HAS_REAL_VECTOR_DERIVATIVE_WITHIN;
                              IMAGE_LIFT_REAL_INTERVAL; o_DEF]) THEN
  ASM_REWRITE_TAC[FORALL_LIFT; IN_INTERVAL_1; LIFT_DROP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN
  ASM_SIMP_TAC[]);;

(* Continuity everywhere of a real-valued function on R^N gives continuity *)
(* of its lift on any set, hence integrability on boxes.                   *)

let NSPU_RCONT_CONTINUOUS_ON = prove
 (`!(g:real^N->real) s. (!x. g real_continuous (at x))
                        ==> (\x. lift(g x)) continuous_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^N`) THEN
  REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF]);;

let NSPU_RCONT_INTEGRABLE = prove
 (`!(g:real^N->real) a b. (!x. g real_continuous (at x))
                          ==> (\x. lift(g x)) integrable_on interval[a,b]`,
  SIMP_TAC[INTEGRABLE_CONTINUOUS; NSPU_RCONT_CONTINUOUS_ON]);;


(* ========================================================================= *)
(* Periodic functions on the unit cube: translation invariance of the       *)
(* integral and periodic integration by parts along a coordinate.           *)
(* ========================================================================= *)

let NSPU_UNIT_CUBE_SPLIT = prove
 (`!j h. 1 <= j /\ j <= dimindex(:N) /\ &0 <= h /\ h <= &1
         ==> interval[vec 0,vec 1] INTER {x:real^N | x$j <= h} =
             interval[vec 0,(lambda i. if i = j then h else &1)] /\
             interval[vec 0,vec 1] INTER {x:real^N | x$j >= h} =
             interval[h % basis j,vec 1] /\
             interval[h % basis j,h % basis j + vec 1] INTER
               {x:real^N | x$j <= &1} =
             interval[h % basis j,vec 1] /\
             interval[h % basis j,h % basis j + vec 1] INTER
               {x:real^N | x$j >= &1} =
             interval[basis j,h % basis j + vec 1] /\
             interval[basis j:real^N,h % basis j + vec 1] =
             IMAGE (\x. basis j + x)
                   (interval[vec 0,(lambda i. if i = j then h else &1)])`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INTERVAL_SPLIT] THEN
  REWRITE_TAC[GSYM INTERVAL_TRANSLATION; VECTOR_ADD_RID] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ; CONS_11] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; VEC_COMPONENT; VECTOR_MUL_COMPONENT;
           VECTOR_ADD_COMPONENT; BASIS_COMPONENT] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BASIS_COMPONENT] THEN
  REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

let NSPU_PERIODIC_INTEGRAL_SHIFT = prove
 (`!(g:real^N->real) j h.
     1 <= j /\ j <= dimindex(:N) /\ &0 <= h /\ h <= &1 /\
     (!x. g real_continuous (at x)) /\
     (!x. g(x + basis j) = g x)
     ==> integral (interval[vec 0,vec 1]) (\x. lift(g(x + h % basis j))) =
         integral (interval[vec 0,vec 1]) (\x. lift(g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:num`; `h:real`] NSPU_UNIT_CUBE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c:real^N = lambda i. if i = j then h else &1` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!a b:real^N. (\x. lift((g:real^N->real) x)) integrable_on interval[a,b]`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NSPU_RCONT_INTEGRABLE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. lift((g:real^N->real) x)) has_integral
     (integral (interval[vec 0,c]) (\x. lift(g x)) +
      integral (interval[h % basis j,vec 1]) (\x. lift(g x))))
    (interval[vec 0,vec 1])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_SPLIT THEN
    MAP_EVERY EXISTS_TAC [`j:num`; `h:real`] THEN
    ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. lift((g:real^N->real) x)) has_integral
     (integral (interval[h % basis j,vec 1]) (\x. lift(g x)) +
      integral (interval[vec 0,c]) (\x. lift(g x))))
    (interval[h % basis j,h % basis j + vec 1])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_SPLIT THEN
    MAP_EVERY EXISTS_TAC [`j:num`; `&1`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL]; ALL_TAC] THEN
    REWRITE_TAC[GSYM HAS_INTEGRAL_TRANSLATION] THEN
    ONCE_REWRITE_TAC[VECTOR_ADD_SYM] THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^N. lift((g:real^N->real) x)`;
                 `interval[vec 0:real^N,vec 1]`;
                 `h % basis j:real^N`] INTEGRAL_TRANSLATION) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\x. lift((g:real^N->real)(x + h % basis j))) =
                (\x. lift(g(h % basis j + x)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[VECTOR_ADD_SYM]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INTERVAL_TRANSLATION; VECTOR_ADD_RID] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  MATCH_ACCEPT_TAC VECTOR_ADD_SYM);;

let NSPU_LINE_DERIV_SHIFT = prove
 (`!(g:real^N->real) g' e x s.
     (!y. ((\r. g(y + r % e)) has_real_derivative g' y) (atreal (&0)))
     ==> ((\r. g(x + r % e)) has_real_derivative g'(x + s % e)) (atreal s)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x + s % e:real^N`) THEN DISCH_TAC THEN
  MP_TAC(INST [`\y:real. (g':real^N->real)(x + s % e)`,`g':real->real`;
               `&1`,`f':real`]
    (ISPECL [`\y:real. y = &0`; `\r:real. r - s`;
             `\r. (g:real^N->real)((x + s % e) + r % e)`]
         HAS_REAL_DERIVATIVE_CHAIN)) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:real` o CONJUNCT2) THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LID] THEN
  ANTS_TAC THENL [REAL_DIFF_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `r:real` THEN AP_TERM_TAC THEN
  VECTOR_ARITH_TAC);;

let NSPU_RCONT_COMPOSE = prove
 (`!(g:real^N->real) (k:real^M->real^N) s.
     (!x. g real_continuous (at x)) /\ k continuous_on s
     ==> (\z. lift(g(k z))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. lift((g:real^N->real)((k:real^M->real^N) z))) =
                (\y. lift(g y)) o k`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_SIMP_TAC[NSPU_RCONT_CONTINUOUS_ON]);;

let NSPU_PERIODIC_INTEGRAL_DERIVATIVE = prove
 (`!(g:real^N->real) g' j.
     1 <= j /\ j <= dimindex(:N) /\
     (!x. g real_continuous (at x)) /\ (!x. g' real_continuous (at x)) /\
     (!x. ((\s. g(x + s % basis j)) has_real_derivative g' x) (atreal (&0))) /\
     (!x. g(x + basis j) = g x)
     ==> integral (interval[vec 0,vec 1]) (\x. lift(g' x)) = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^N s. (g:real^N->real)(x + s % basis j)`;
                 `\x:real^N s. (g':real^N->real)(x + s % basis j)`;
                 `vec 0:real^N`; `vec 1:real^N`; `&0`; `&1`; `&0`]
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
   `((\s. drop(integral (interval[vec 0,vec 1])
                 (\x. lift((g:real^N->real)(x + s % basis j)))))
     has_real_derivative &0) (atreal (&0) within real_interval[&0,&1])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC
     [`\s:real. drop(integral (interval[vec 0,vec 1])
                       (\x. lift((g:real^N->real) x)))`; `&1`] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_LT_01; IN_REAL_INTERVAL] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NSPU_PERIODIC_INTEGRAL_SHIFT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. drop(integral (interval[vec 0,vec 1])
                (\x. lift((g:real^N->real)(x + s % basis j))))`;
    `real_interval[&0,&1]`; `&0`;
    `drop(integral (interval[vec 0,vec 1]) (\x. lift((g':real^N->real) x)))`;
    `&0`] NS_REAL_DERIVATIVE_UNIQUE_WITHIN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[TRIVIAL_LIMIT_WITHIN_REALINTERVAL; IS_REALINTERVAL_INTERVAL;
             IN_REAL_INTERVAL; REAL_POS; REAL_LE_REFL] THEN
    REWRITE_TAC[EXTENSION; IN_REAL_INTERVAL; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `&1`) THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM DROP_EQ; DROP_VEC]]);;

(* ========================================================================= *)
(* A derivative tactic, the Gronwall-type lemma, vanishing of a continuous  *)
(* nonnegative function with zero integral, and periodic extension.        *)
(* ========================================================================= *)

(* A variant of REAL_DIFF_CONV and REAL_DIFF_TAC from realanalysis.ml that  *)
(* also uses a list of local derivative facts about abstract functions.     *)
let NSPU_ETA_EXPAND th =
  let th = SPEC_ALL th in
  let tm = concl th in
  let f = lhand(rator tm) in
  if is_abs f then th else
  let ty = fst(dest_fun_ty(type_of f)) in
  let x = variant (frees tm) (mk_var("x",ty)) in
  let eth = ETA_CONV(mk_abs(x,mk_comb(f,x))) in
  CONV_RULE (RATOR_CONV(RATOR_CONV(RAND_CONV(K(SYM eth))))) th;;

let NSPU_DIFF_CONV ths =
  let ths = map NSPU_ETA_EXPAND ths in
  let partfn tm = let l,r = dest_comb tm in mk_pair(lhand l,r)
  and is_deriv = can (term_match [] `(f has_real_derivative f') net`) in
  let rec DIFF_CONV tm =
    try tryfind (fun th -> PART_MATCH partfn th (partfn tm))
                (ths @ !real_differentiation_theorems)
    with Failure _ ->
        let ith = tryfind (fun th ->
         PART_MATCH (partfn o repeat (snd o dest_imp)) th (partfn tm))
                    (!real_differentiation_theorems) in
        DIFF_ELIM ith
  and DIFF_ELIM th =
    let tm = concl th in
    if not(is_imp tm) then th else
    let t = lhand tm in
    if not(is_deriv t) then UNDISCH th
    else DIFF_ELIM (MATCH_MP th (DIFF_CONV t)) in
  DIFF_CONV;;

let NSPU_DIFF_TAC ths =
  let pth = MESON[]
   `(f has_real_derivative f') net
    ==> f' = g'
        ==> (f has_real_derivative g') net` in
  W(fun (asl,w) ->
    let th = MATCH_MP pth (NSPU_DIFF_CONV ths w) in
    let asms = map (concl o snd) asl in
    let hs = filter (fun h -> not (mem h asms)) (hyp th) in
    MATCH_MP_TAC(repeat (GEN_REWRITE_RULE I [IMP_IMP]) (itlist DISCH hs th)));;


let NSPU_GRONWALL_ZERO = prove
 (`!(e:real->real) e' c tmax.
     e(&0) = &0 /\
     (!t. t IN real_interval[&0,tmax]
          ==> &0 <= e t /\
              (e has_real_derivative e' t)
              (atreal t within real_interval[&0,tmax]) /\
              e' t <= c * e t)
     ==> !t. t IN real_interval[&0,tmax] ==> e t = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. --(exp(--(c * x)) * (e:real->real) x)`;
                 `\x. --(exp(--(c * x)) * ((e':real->real) x - c * e x))`;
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
       `&0 <= a * (c * y - x) ==> &0 <= --(a * (x - c * y))`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      ASM_REAL_ARITH_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `--(c * t)` REAL_EXP_POS_LT) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= exp(--(c * t)) * (e:real->real) t` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `exp(--(c * t)) * (e:real->real) t = &0` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ENTIRE; REAL_EXP_NZ]);;

let NSPU_INTEGRAL_EQ_0_CONTINUOUS = prove
 (`!(g:real^N->real).
     (!x. g real_continuous (at x)) /\
     (!x. x IN interval[vec 0,vec 1] ==> &0 <= g x) /\
     integral (interval[vec 0,vec 1]) (\x. lift(g x)) = vec 0
     ==> !x. x IN interval[vec 0,vec 1] ==> g x = &0`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `((\x. lift((g:real^N->real) x)) has_integral vec 0)
                (interval[vec 0,vec 1])` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`g:real^N->real`; `vec 0:real^N`; `vec 1:real^N`]
      NSPU_RCONT_INTEGRABLE) THEN
    ASM_REWRITE_TAC[HAS_INTEGRAL_INTEGRAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. lift((g:real^N->real) x)`;
                 `interval[vec 0:real^N,vec 1]`] HAS_INTEGRAL_NEGLIGIBLE_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DIMINDEX_1] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM drop; LIFT_DROP] THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `{x:real^N | x IN interval(vec 0,vec 1) /\
                            lift(g x) IN (:real^1) DIFF {vec 0}} = {}`
  MP_TAC THENL
   [MATCH_MP_TAC(MESON[OPEN_NOT_NEGLIGIBLE]
      `open (s:real^N->bool) /\ negligible s ==> s = {}`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
      ASM_SIMP_TAC[NSPU_RCONT_CONTINUOUS_ON; OPEN_INTERVAL; OPEN_DIFF;
                   OPEN_UNIV; CLOSED_SING];
      MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
      EXISTS_TAC `{x:real^N | x IN interval[vec 0,vec 1] /\
                              ~(lift(g x) = vec 0)}` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING] THEN
      MESON_TAC[SUBSET; INTERVAL_OPEN_SUBSET_CLOSED]];
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; IN_DIFF; IN_UNIV;
                IN_SING] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `~(interval(vec 0:real^N,vec 1) = {})` ASSUME_TAC THENL
   [REWRITE_TAC[INTERVAL_NE_EMPTY; VEC_COMPONENT; REAL_LT_01]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. lift((g:real^N->real) x)`; `interval(vec 0:real^N,vec 1)`;
                 `vec 0:real^1`] CONTINUOUS_CONSTANT_ON_CLOSURE) THEN
  ASM_SIMP_TAC[NSPU_RCONT_CONTINUOUS_ON; CLOSURE_INTERVAL] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ]);;

let NSPU_PERIODIC_NUM = prove
 (`!(g:real^N->A) v.
     (!x. g(x + v) = g x)
     ==> !n x. g(x + &n % v) = g x /\ g(x - &n % v) = g x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID; VECTOR_SUB_RZERO] THEN
  X_GEN_TAC `x:real^N` THEN REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `x + &n % v:real^N`
      (ASSUME `!x:real^N. (g:real^N->A)(x + v) = g x`)) THEN
    REWRITE_TAC[VECTOR_ARITH `(x + &n % v) + v = x + (&n + &1) % v:real^N`] THEN
    ASM_MESON_TAC[];
    MP_TAC(SPEC `x - (&n + &1) % v:real^N`
      (ASSUME `!x:real^N. (g:real^N->A)(x + v) = g x`)) THEN
    REWRITE_TAC[VECTOR_ARITH `(x - (&n + &1) % v) + v = x - &n % v:real^N`] THEN
    ASM_MESON_TAC[]]);;

let NSPU_PERIODIC_INTEGER = prove
 (`!(g:real^N->A) v k x.
     (!x. g(x + v) = g x) /\ integer k ==> g(x + k % v) = g x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INTEGER_CASES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LNEG; GSYM VECTOR_SUB] THEN
  ASM_MESON_TAC[NSPU_PERIODIC_NUM]);;

let NSPU_PERIODIC_EXTEND = prove
 (`!(g:real^3->A) c.
     (!x j. 1 <= j /\ j <= 3 ==> g(x + basis j) = g x) /\
     (!x. x IN interval[vec 0,vec 1] ==> g x = c)
     ==> !x. g x = c`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_TAC THEN X_GEN_TAC `x:real^3` THEN
  SUBGOAL_THEN `!j k z. 1 <= j /\ j <= 3 /\ integer k
                        ==> (g:real^3->A)(z + k % basis j) = g z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSPU_PERIODIC_INTEGER THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `y:real^3 = lambda i. (x:real^3)$i - floor(x$i)` THEN
  SUBGOAL_THEN `(g:real^3->A) x = g y` SUBST1_TAC THENL
   [SUBGOAL_THEN `x:real^3 = ((y + floor(x$1) % basis 1) +
                              floor(x$2) % basis 2) + floor(x$3) % basis 3`
    SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3; FORALL_3;
               VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
               ARITH] THEN
      REAL_ARITH_TAC;
      ASM_SIMP_TAC[FLOOR; ARITH]];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "y" THEN
  SIMP_TAC[IN_INTERVAL; LAMBDA_BETA; DIMINDEX_3; FORALL_3; VEC_COMPONENT;
           ARITH] THEN
  MP_TAC(SPEC `(x:real^3)$1` FLOOR) THEN MP_TAC(SPEC `(x:real^3)$2` FLOOR) THEN
  MP_TAC(SPEC `(x:real^3)$3` FLOOR) THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Interface to the classical partial derivatives of ns_statement.ml and to *)
(* the regularity notion ns_regular_upto of ns_spacetime.ml.                *)
(* ========================================================================= *)

let NSPU_REGULAR_HAS_PARTIAL = prove
 (`!m tmax (g:real^3->real->real) l k x t.
     ns_regular_upto m tmax g /\ ALL (\k. k <= 3) l /\ LENGTH l < m /\
     k <= 3 /\ &0 <= t /\ t <= tmax
     ==> ns_has_partial k (ns_iter_partial l g) x t
                        (ns_partial k (ns_iter_partial l g) x t)`,
  REWRITE_TAC[ns_regular_upto] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN
  ASM_SIMP_TAC[LT_IMP_LE] THEN
  DISCH_THEN(MP_TAC o SPECL [`k:num`; `x:real^3`; `t:real`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ns_partial] THEN DISCH_TAC THEN
  CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC[]);;

let NSPU_REGULAR_CONT = prove
 (`!m tmax (g:real^3->real->real) l.
     ns_regular_upto m tmax g /\ ALL (\k. k <= 3) l /\ LENGTH l <= m
     ==> (lift o (\z. ns_iter_partial l g (fstcart z) (drop(sndcart z))))
          continuous_on {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                                  drop(sndcart z) <= tmax}`,
  SIMP_TAC[ns_regular_upto]);;

let NSPU_SPACE_PARTIAL = prove
 (`!m tmax (g:real^3->real->real) l j x t.
     ns_regular_upto m tmax g /\ ALL (\k. k <= 3) l /\ LENGTH l < m /\
     1 <= j /\ j <= 3 /\ &0 <= t /\ t <= tmax
     ==> ((\s. ns_iter_partial l g (x + s % basis j) t) has_real_derivative
          ns_partial j (ns_iter_partial l g) x t) (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `tmax:real`; `g:real^3->real->real`; `l:num list`;
                `j:num`; `x:real^3`; `t:real`] NSPU_REGULAR_HAS_PARTIAL) THEN
  ASM_REWRITE_TAC[ns_has_partial] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= j ==> ~(j = 0)`]);;

let NSPU_TIME_PARTIAL = prove
 (`!m tmax (g:real^3->real->real) x t.
     ns_regular_upto m tmax g /\ 0 < m /\ &0 <= t /\ t <= tmax
     ==> ((\s. g x s) has_real_derivative ns_partial 0 g x t)
         (atreal t within real_interval[&0,tmax])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `tmax:real`; `g:real^3->real->real`; `[]:num list`;
                `0`; `x:real^3`; `t:real`] NSPU_REGULAR_HAS_PARTIAL) THEN
  ASM_REWRITE_TAC[ns_has_partial; ns_iter_partial; ALL; LENGTH; LE_0] THEN
  DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
  EXISTS_TAC `{s:real | &0 <= s}` THEN
  ASM_REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN
  REAL_ARITH_TAC);;

let NSPU_PARTIAL_PERIODIC = prove
 (`!(g:real^3->real->real) j v t.
     1 <= j /\ (!x. g (x + v) t = g x t)
     ==> !x. ns_partial j g (x + v) t = ns_partial j g x t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_partial; ns_has_partial] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= j ==> ~(j = 0)`] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:real` THEN
  REWRITE_TAC[VECTOR_ARITH `(x + v) + s % e = (x + s % e) + v:real^3`] THEN
  ASM_REWRITE_TAC[]);;

let NSPU_STRIP_CONT_AT_TIME = prove
 (`!(h:real^3->real->real) tmax t.
     (lift o (\z. h (fstcart z) (drop(sndcart z)))) continuous_on
       {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                 drop(sndcart z) <= tmax} /\
     &0 <= t /\ t <= tmax
     ==> !y. (\y. h y t) real_continuous (at y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1] THEN
  SUBGOAL_THEN `(lift o (\y. (h:real^3->real->real) y t)) continuous_on (:real^3)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `lift o (\y. (h:real^3->real->real) y t) =
      (lift o (\z. h (fstcart z) (drop(sndcart z)))) o
      (\y. pastecart y (lift t))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART;
                  LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; SNDCART_PASTECART;
                  LIFT_DROP; IN_UNIV] THEN
      ASM_REWRITE_TAC[]];
    SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]]);;

let NSPU_STRIP_CONT_WITHIN = prove
 (`!(h:real^3->real->real) tmax k z.
     (lift o (\z. h (fstcart z) (drop(sndcart z)))) continuous_on
       {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                 drop(sndcart z) <= tmax} /\
     k SUBSET {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                        drop(sndcart z) <= tmax} /\
     z IN k
     ==> (\z. h (fstcart z) (drop(sndcart z))) real_continuous (at z within k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1] THEN
  SUBGOAL_THEN
   `(lift o (\z. (h:real^3->real->real) (fstcart z) (drop(sndcart z))))
    continuous_on k`
  MP_TAC THENL [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN ASM_SIMP_TAC[]);;

let NSPU_RCONT_WITHIN_ON = prove
 (`!(f:real^M->real) s.
     (!z. z IN s ==> f real_continuous (at z within s))
     ==> (\z. lift(f z)) continuous_on s`,
  REWRITE_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; REAL_CONTINUOUS_CONTINUOUS1;
              o_DEF]);;

(* A recursive continuity tactic for polynomial expressions in functions   *)
(* whose continuity is given in the list ths.                               *)
let NSPU_RCONT_TAC ths =
  let ths' = map (REWRITE_RULE[ETA_AX]) ths in
  let base = REWRITE_TAC[ETA_AX] THEN
             FIRST (map MATCH_ACCEPT_TAC (ths' @ [REAL_CONTINUOUS_CONST])) in
  let rec tac g =
    (base ORELSE
     (MATCH_MP_TAC REAL_CONTINUOUS_NEG THEN tac) ORELSE
     (MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC REAL_CONTINUOUS_POW THEN tac) ORELSE
     (MATCH_MP_TAC REAL_CONTINUOUS_ABS THEN tac)) g in
  tac;;

(* ========================================================================= *)
(* The energy flux.  For fields U, V (velocities at a fixed time), their    *)
(* spatial partials DU j i (derivative of U i along basis j), the second    *)
(* partials DDU j i (twice along basis j) and pressures P1, P2 with partials *)
(* DP1, DP2, nspu_flux ... j is the j-th component of                        *)
(*   nu (grad w)^T w - U |w|^2 / 2 - w q      (w = U - V, q = P1 - P2)       *)
(* and nspu_flux_deriv ... j its derivative along basis j.  The integral of  *)
(* each such derivative over the unit cube vanishes by periodicity.         *)
(* ========================================================================= *)

let nspu_flux = new_definition
 `nspu_flux nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
            (P1:real^3->real) P2 j =
    \y:real^3. nu * sum(1..3) (\i. (U i y - V i y) * (DU j i y - DV j i y)) -
               U j y * sum(1..3) (\i. (U i y - V i y) pow 2) / &2 -
               (U j y - V j y) * (P1 y - P2 y)`;;

let nspu_flux_deriv = new_definition
 `nspu_flux_deriv nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
                  (DDU:num->num->real^3->real) DDV (P1:real^3->real) P2
                  (DP1:num->real^3->real) DP2 j =
    \y:real^3. nu * sum(1..3) (\i. (DU j i y - DV j i y) pow 2 +
                                   (U i y - V i y) * (DDU j i y - DDV j i y)) -
               (DU j j y * sum(1..3) (\i. (U i y - V i y) pow 2) / &2 +
                U j y * sum(1..3) (\i. (U i y - V i y) * (DU j i y - DV j i y))) -
               ((DU j j y - DV j j y) * (P1 y - P2 y) +
                (U j y - V j y) * (DP1 j y - DP2 j y))`;;


let NSPU_DIFF_ASM_TAC =
  let is_deriv = can (term_match [] `(f has_real_derivative f') net`) in
  W(fun (asl,w) -> NSPU_DIFF_TAC (filter (is_deriv o concl) (map snd asl)));;

let NSPU_FLUX_DERIV = prove
 (`!nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P1:real^3->real) P2
     (DP1:num->real^3->real) DP2 j.
     1 <= j /\ j <= 3 /\
     (!i y. 1 <= i /\ i <= 3
            ==> ((\s. U i (y + s % basis j)) has_real_derivative DU j i y)
                (atreal (&0)) /\
                ((\s. V i (y + s % basis j)) has_real_derivative DV j i y)
                (atreal (&0)) /\
                ((\s. DU j i (y + s % basis j)) has_real_derivative DDU j i y)
                (atreal (&0)) /\
                ((\s. DV j i (y + s % basis j)) has_real_derivative DDV j i y)
                (atreal (&0))) /\
     (!y. ((\s. P1 (y + s % basis j)) has_real_derivative DP1 j y)
          (atreal (&0)) /\
          ((\s. P2 (y + s % basis j)) has_real_derivative DP2 j y)
          (atreal (&0)))
     ==> !y. ((\s. nspu_flux nu U V DU DV P1 P2 j (y + s % basis j))
              has_real_derivative
              nspu_flux_deriv nu U V DU DV DDU DDV P1 P2 DP1 DP2 j y)
             (atreal (&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "D") (LABEL_TAC "P")))) THEN
  X_GEN_TAC `y:real^3` THEN
  REWRITE_TAC[nspu_flux; nspu_flux_deriv; SUM_3] THEN
  USE_THEN "P" (STRIP_ASSUME_TAC o SPEC `y:real^3`) THEN
  USE_THEN "D" (fun th ->
    MAP_EVERY (fun i -> STRIP_ASSUME_TAC
                 (REWRITE_RULE[ARITH] (SPECL [i; `y:real^3`] th)))
              [`1`; `2`; `3`]) THEN
  USE_THEN "D" (fun th -> STRIP_ASSUME_TAC
    (MP (SPECL [`j:num`; `y:real^3`] th)
        (CONJ (ASSUME `1 <= j`) (ASSUME `j <= 3`)))) THEN
  NSPU_DIFF_ASM_TAC THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RING);;

let NSPU_RCONT_ASM_TAC =
  let is_rc = can (term_match [] `(f:real^3->real) real_continuous net`) in
  W(fun (asl,w) -> NSPU_RCONT_TAC (filter (is_rc o concl) (map snd asl)));;

let NSPU_FLUX_CONT = prove
 (`!nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P1:real^3->real) P2
     (DP1:num->real^3->real) DP2 j.
     1 <= j /\ j <= 3 /\
     (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
              ==> U i real_continuous (at y) /\ V i real_continuous (at y) /\
                  DU j i real_continuous (at y) /\
                  DV j i real_continuous (at y) /\
                  DDU j i real_continuous (at y) /\
                  DDV j i real_continuous (at y) /\
                  DP1 j real_continuous (at y) /\
                  DP2 j real_continuous (at y)) /\
     (!y. P1 real_continuous (at y) /\ P2 real_continuous (at y))
     ==> !y. nspu_flux nu U V DU DV P1 P2 j real_continuous (at y) /\
             nspu_flux_deriv nu U V DU DV DDU DDV P1 P2 DP1 DP2 j
               real_continuous (at y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "C") (LABEL_TAC "P")))) THEN
  X_GEN_TAC `y:real^3` THEN
  REWRITE_TAC[nspu_flux; nspu_flux_deriv; SUM_3; real_div] THEN
  USE_THEN "P" (STRIP_ASSUME_TAC o SPEC `y:real^3`) THEN
  USE_THEN "C" (fun th ->
    MAP_EVERY (fun i -> STRIP_ASSUME_TAC
                 (REWRITE_RULE[ARITH; ASSUME `1 <= j`; ASSUME `j <= 3`]
                    (SPECL [i; `j:num`; `y:real^3`] th)))
              [`1`; `2`; `3`; `j:num`]) THEN
  CONJ_TAC THEN NSPU_RCONT_ASM_TAC);;

let NSPU_FLUX_PERIODIC = prove
 (`!nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (P1:real^3->real) P2 j.
     1 <= j /\ j <= 3 /\
     (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
              ==> U i (y + basis j) = U i y /\ V i (y + basis j) = V i y /\
                  DU j i (y + basis j) = DU j i y /\
                  DV j i (y + basis j) = DV j i y) /\
     (!j y. 1 <= j /\ j <= 3
            ==> P1 (y + basis j) = P1 y /\ P2 (y + basis j) = P2 y)
     ==> !y. nspu_flux nu U V DU DV P1 P2 j (y + basis j) =
             nspu_flux nu U V DU DV P1 P2 j y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:real^3` THEN
  REWRITE_TAC[nspu_flux; SUM_3] THEN ASM_SIMP_TAC[ARITH]);;

let NSPU_FLUX_INTEGRAL_ZERO = prove
 (`!nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P1:real^3->real) P2
     (DP1:num->real^3->real) DP2 j.
     1 <= j /\ j <= 3 /\
     (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
              ==> ((\s. U i (y + s % basis j)) has_real_derivative DU j i y)
                  (atreal (&0)) /\
                  ((\s. V i (y + s % basis j)) has_real_derivative DV j i y)
                  (atreal (&0)) /\
                  ((\s. DU j i (y + s % basis j)) has_real_derivative
                   DDU j i y) (atreal (&0)) /\
                  ((\s. DV j i (y + s % basis j)) has_real_derivative
                   DDV j i y) (atreal (&0))) /\
     (!j y. 1 <= j /\ j <= 3
            ==> ((\s. P1 (y + s % basis j)) has_real_derivative DP1 j y)
                (atreal (&0)) /\
                ((\s. P2 (y + s % basis j)) has_real_derivative DP2 j y)
                (atreal (&0))) /\
     (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
              ==> U i real_continuous (at y) /\ V i real_continuous (at y) /\
                  DU j i real_continuous (at y) /\
                  DV j i real_continuous (at y) /\
                  DDU j i real_continuous (at y) /\
                  DDV j i real_continuous (at y) /\
                  DP1 j real_continuous (at y) /\
                  DP2 j real_continuous (at y)) /\
     (!y. P1 real_continuous (at y) /\ P2 real_continuous (at y)) /\
     (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
              ==> U i (y + basis j) = U i y /\ V i (y + basis j) = V i y /\
                  DU j i (y + basis j) = DU j i y /\
                  DV j i (y + basis j) = DV j i y) /\
     (!j y. 1 <= j /\ j <= 3
            ==> P1 (y + basis j) = P1 y /\ P2 (y + basis j) = P2 y)
     ==> integral (interval[vec 0,vec 1])
           (\y. lift(nspu_flux_deriv nu U V DU DV DDU DDV P1 P2 DP1 DP2 j y)) =
         vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NSPU_PERIODIC_INTEGRAL_DERIVATIVE THEN
  EXISTS_TAC `nspu_flux nu (U:num->real^3->real) V
                (DU:num->num->real^3->real) DV (P1:real^3->real) P2 j` THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[DIMINDEX_3; ETA_AX] THEN
  MP_TAC(SPECL [`nu:real`; `U:num->real^3->real`; `V:num->real^3->real`;
                `DU:num->num->real^3->real`; `DV:num->num->real^3->real`;
                `DDU:num->num->real^3->real`; `DDV:num->num->real^3->real`;
                `P1:real^3->real`; `P2:real^3->real`;
                `DP1:num->real^3->real`; `DP2:num->real^3->real`; `j:num`]
         NSPU_FLUX_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(SPECL [`nu:real`; `U:num->real^3->real`; `V:num->real^3->real`;
                `DU:num->num->real^3->real`; `DV:num->num->real^3->real`;
                `P1:real^3->real`; `P2:real^3->real`; `j:num`]
         NSPU_FLUX_PERIODIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC NSPU_FLUX_DERIV THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* The energy inequality at a fixed time, for abstract fields: the energy   *)
(* identity (a ring identity using the equations and the divergence-free    *)
(* conditions), the bound for the stretching term, and the integrated       *)
(* inequality  integral w.(dt w) <= M integral |w|^2  over the unit cube.   *)
(* ========================================================================= *)

let NSPU_ENERGY_IDENTITY = prove
 (`!nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P1:real^3->real) P2
     (DP1:num->real^3->real) DP2 y.
     sum(1..3) (\i. (U i y - V i y) *
         ((nu * sum(1..3) (\j. DDU j i y) - DP1 i y -
           sum(1..3) (\j. U j y * DU j i y)) -
          (nu * sum(1..3) (\j. DDV j i y) - DP2 i y -
           sum(1..3) (\j. V j y * DV j i y)))) =
     sum(1..3) (\j. nspu_flux_deriv nu U V DU DV DDU DDV P1 P2 DP1 DP2 j y) -
     nu * sum(1..3) (\i. sum(1..3) (\j. (DU j i y - DV j i y) pow 2)) -
     sum(1..3) (\i. sum(1..3) (\j. (U i y - V i y) * (U j y - V j y) *
                                    DV j i y)) +
     sum(1..3) (\i. DU i i y) * (sum(1..3) (\i. (U i y - V i y) pow 2) / &2) +
     (sum(1..3) (\i. DU i i y) - sum(1..3) (\i. DV i i y)) * (P1 y - P2 y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nspu_flux_deriv; SUM_3] THEN
  CONV_TAC REAL_RING);;

let NSPU_ENERGY_ALGEBRA = prove
 (`!nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P1:real^3->real) P2
     (DP1:num->real^3->real) DP2 (TU:num->real^3->real) TV
     (FF:num->real^3->real) y.
     (!i. 1 <= i /\ i <= 3
          ==> TU i y + sum(1..3) (\j. U j y * DU j i y) =
              nu * sum(1..3) (\j. DDU j i y) - DP1 i y + FF i y /\
              TV i y + sum(1..3) (\j. V j y * DV j i y) =
              nu * sum(1..3) (\j. DDV j i y) - DP2 i y + FF i y) /\
     sum(1..3) (\i. DU i i y) = &0 /\ sum(1..3) (\i. DV i i y) = &0
     ==> sum(1..3) (\i. (U i y - V i y) * (TU i y - TV i y)) =
         sum(1..3) (\j. nspu_flux_deriv nu U V DU DV DDU DDV P1 P2 DP1 DP2 j y) -
         nu * sum(1..3) (\i. sum(1..3) (\j. (DU j i y - DV j i y) pow 2)) -
         sum(1..3) (\i. sum(1..3) (\j. (U i y - V i y) * (U j y - V j y) *
                                        DV j i y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sum(1..3) (\i. ((U:num->real^3->real) i y - V i y) *
                   ((TU:num->real^3->real) i y - TV i y)) =
    sum(1..3) (\i. (U i y - V i y) *
         ((nu * sum(1..3) (\j. (DDU:num->num->real^3->real) j i y) -
           (DP1:num->real^3->real) i y -
           sum(1..3) (\j. U j y * (DU:num->num->real^3->real) j i y)) -
          (nu * sum(1..3) (\j. (DDV:num->num->real^3->real) j i y) -
           (DP2:num->real^3->real) i y -
           sum(1..3) (\j. V j y * (DV:num->num->real^3->real) j i y))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NSPU_ENERGY_IDENTITY] THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

let NSPU_QUAD_BOUND = prove
 (`!(w:num->real) (b:num->num->real).
     --(sum(1..3) (\i. sum(1..3) (\j. abs(b j i))) *
        sum(1..3) (\i. w i pow 2)) <=
     sum(1..3) (\i. sum(1..3) (\j. w i * w j * b j i))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `S = sum(1..3) (\i. (w:num->real) i pow 2)` THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 3 ==> (w:num->real) i pow 2 <= S`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUM_3] THEN
    REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 3 <=> i = 1 \/ i = 2 \/ i = 3`] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `(w:num->real) 1` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `(w:num->real) 2` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `(w:num->real) 3` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
          ==> --(abs((b:num->num->real) j i) * S) <= (w:num->real) i * w j * b j i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `abs((w:num->real) i) * abs(w j) <= S` ASSUME_TAC THENL
     [SUBGOAL_THEN `(w:num->real) i pow 2 <= S /\ w j pow 2 <= S` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC `abs((w:num->real) i) - abs(w j)` REAL_LE_POW_2) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `abs(x) <= y ==> --y <= x`) THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..3) (\i. sum(1..3) (\j. --(abs((b:num->num->real) j i) * S)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUM_NEG; SUM_RMUL; REAL_LE_REFL];
    MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[]]);;

let NSPU_POINTWISE_ENERGY = prove
 (`!nu M (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P1:real^3->real) P2
     (DP1:num->real^3->real) DP2 (TU:num->real^3->real) TV
     (FF:num->real^3->real) y.
     &0 < nu /\
     (!i. 1 <= i /\ i <= 3
          ==> TU i y + sum(1..3) (\j. U j y * DU j i y) =
              nu * sum(1..3) (\j. DDU j i y) - DP1 i y + FF i y /\
              TV i y + sum(1..3) (\j. V j y * DV j i y) =
              nu * sum(1..3) (\j. DDV j i y) - DP2 i y + FF i y) /\
     sum(1..3) (\i. DU i i y) = &0 /\ sum(1..3) (\i. DV i i y) = &0 /\
     sum(1..3) (\i. sum(1..3) (\j. abs(DV j i y))) <= M
     ==> sum(1..3) (\i. (U i y - V i y) * (TU i y - TV i y)) <=
         sum(1..3) (\j. nspu_flux_deriv nu U V DU DV DDU DDV P1 P2 DP1 DP2 j y) +
         M * sum(1..3) (\i. (U i y - V i y) pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`nu:real`; `U:num->real^3->real`; `V:num->real^3->real`;
                `DU:num->num->real^3->real`; `DV:num->num->real^3->real`;
                `DDU:num->num->real^3->real`; `DDV:num->num->real^3->real`;
                `P1:real^3->real`; `P2:real^3->real`;
                `DP1:num->real^3->real`; `DP2:num->real^3->real`;
                `TU:num->real^3->real`; `TV:num->real^3->real`;
                `FF:num->real^3->real`; `y:real^3`] NSPU_ENERGY_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`\i. (U:num->real^3->real) i y - V i y`;
                 `\j i. (DV:num->num->real^3->real) j i y`] NSPU_QUAD_BOUND) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&0 <= nu * sum(1..3) (\i. sum(1..3) (\j. ((DU:num->num->real^3->real) j i y -
                                              (DV:num->num->real^3->real) j i y) pow 2))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum(1..3) (\i. sum(1..3) (\j. abs((DV:num->num->real^3->real) j i y))) *
    sum(1..3) (\i. ((U:num->real^3->real) i y - V i y) pow 2) <=
    M * sum(1..3) (\i. (U i y - V i y) pow 2)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NSPU_RCONT_HAS_INTEGRAL = prove
 (`!(g:real^N->real) a b.
     (!x. g real_continuous (at x))
     ==> ((\x. lift(g x)) has_integral
          integral (interval[a,b]) (\x. lift(g x))) (interval[a,b])`,
  SIMP_TAC[GSYM HAS_INTEGRAL_INTEGRAL; NSPU_RCONT_INTEGRABLE]);;

let NSPU_INTEGRAL_LE_BOUND3 = prove
 (`!(f:real^N->real) d1 d2 d3 s M.
     (!x. f real_continuous (at x)) /\ (!x. d1 real_continuous (at x)) /\
     (!x. d2 real_continuous (at x)) /\ (!x. d3 real_continuous (at x)) /\
     (!x. s real_continuous (at x)) /\
     integral (interval[vec 0,vec 1]) (\x. lift(d1 x)) = vec 0 /\
     integral (interval[vec 0,vec 1]) (\x. lift(d2 x)) = vec 0 /\
     integral (interval[vec 0,vec 1]) (\x. lift(d3 x)) = vec 0 /\
     (!x. x IN interval[vec 0,vec 1]
          ==> f x <= d1 x + d2 x + d3 x + M * s x)
     ==> drop(integral (interval[vec 0,vec 1]) (\x. lift(f x))) <=
         M * drop(integral (interval[vec 0,vec 1]) (\x. lift(s x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`d1:real^N->real`; `vec 0:real^N`; `vec 1:real^N`]
    NSPU_RCONT_HAS_INTEGRAL) THEN
  MP_TAC(ISPECL [`d2:real^N->real`; `vec 0:real^N`; `vec 1:real^N`]
    NSPU_RCONT_HAS_INTEGRAL) THEN
  MP_TAC(ISPECL [`d3:real^N->real`; `vec 0:real^N`; `vec 1:real^N`]
    NSPU_RCONT_HAS_INTEGRAL) THEN
  MP_TAC(ISPECL [`s:real^N->real`; `vec 0:real^N`; `vec 1:real^N`]
    NSPU_RCONT_HAS_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `((\x. lift((d1:real^N->real) x + d2 x + d3 x + M * s x)) has_integral
     (vec 0 + vec 0 + vec 0 +
      M % integral (interval[vec 0,vec 1]) (\x. lift(s x))))
    (interval[vec 0,vec 1])`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN
    REPEAT(MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[HAS_INTEGRAL_CMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (interval[vec 0,vec 1])
                 (\x. lift((d1:real^N->real) x + d2 x + d3 x + M * s x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_LE THEN
    ASM_SIMP_TAC[NSPU_RCONT_INTEGRABLE; LIFT_DROP] THEN
    REWRITE_TAC[integrable_on] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    REWRITE_TAC[DROP_ADD; DROP_CMUL; DROP_VEC] THEN REAL_ARITH_TAC]);;

let NSPU_INTEGRAL_LE_BOUND = prove
 (`!(f:real^N->real) (d:num->real^N->real) s M.
     (!x. f real_continuous (at x)) /\
     (!k x. 1 <= k /\ k <= 3 ==> d k real_continuous (at x)) /\
     (!x. s real_continuous (at x)) /\
     (!k. 1 <= k /\ k <= 3
          ==> integral (interval[vec 0,vec 1]) (\x. lift(d k x)) = vec 0) /\
     (!x. x IN interval[vec 0,vec 1]
          ==> f x <= sum(1..3) (\k. d k x) + M * s x)
     ==> drop(integral (interval[vec 0,vec 1]) (\x. lift(f x))) <=
         M * drop(integral (interval[vec 0,vec 1]) (\x. lift(s x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSPU_INTEGRAL_LE_BOUND3 THEN
  MAP_EVERY EXISTS_TAC [`(d:num->real^N->real) 1`; `(d:num->real^N->real) 2`;
                        `(d:num->real^N->real) 3`] THEN
  ASM_SIMP_TAC[ARITH] THEN
  X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^N`) THEN ASM_REWRITE_TAC[SUM_3] THEN
  REAL_ARITH_TAC);;

(* The same continuity tactic, closing the leaves by conditional rewriting  *)
(* with the (universally quantified) assumptions.                           *)
let NSPU_RCONT_SIMP_TAC =
  let base = REWRITE_TAC[ETA_AX] THEN
             (MATCH_ACCEPT_TAC REAL_CONTINUOUS_CONST ORELSE
              (ASM_SIMP_TAC[ARITH] THEN NO_TAC)) in
  let rec tac g =
    ((MATCH_MP_TAC REAL_CONTINUOUS_NEG THEN tac) ORELSE
     (MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC REAL_CONTINUOUS_POW THEN tac) ORELSE
     (MATCH_MP_TAC REAL_CONTINUOUS_ABS THEN tac) ORELSE
     base) g in
  tac;;

let NSPU_ENERGY_ABSTRACT = prove
 (`!nu M (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P1:real^3->real) P2
     (DP1:num->real^3->real) DP2 (TU:num->real^3->real) TV
     (FF:num->real^3->real).
     &0 < nu /\
     (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
              ==> ((\s. U i (y + s % basis j)) has_real_derivative DU j i y)
                  (atreal (&0)) /\
                  ((\s. V i (y + s % basis j)) has_real_derivative DV j i y)
                  (atreal (&0)) /\
                  ((\s. DU j i (y + s % basis j)) has_real_derivative
                   DDU j i y) (atreal (&0)) /\
                  ((\s. DV j i (y + s % basis j)) has_real_derivative
                   DDV j i y) (atreal (&0))) /\
     (!j y. 1 <= j /\ j <= 3
            ==> ((\s. P1 (y + s % basis j)) has_real_derivative DP1 j y)
                (atreal (&0)) /\
                ((\s. P2 (y + s % basis j)) has_real_derivative DP2 j y)
                (atreal (&0))) /\
     (!i y. 1 <= i /\ i <= 3
            ==> U i real_continuous (at y) /\ V i real_continuous (at y) /\
                TU i real_continuous (at y) /\ TV i real_continuous (at y)) /\
     (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
              ==> DU j i real_continuous (at y) /\
                  DV j i real_continuous (at y) /\
                  DDU j i real_continuous (at y) /\
                  DDV j i real_continuous (at y)) /\
     (!j y. 1 <= j /\ j <= 3
            ==> DP1 j real_continuous (at y) /\ DP2 j real_continuous (at y)) /\
     (!y. P1 real_continuous (at y) /\ P2 real_continuous (at y)) /\
     (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
              ==> U i (y + basis j) = U i y /\ V i (y + basis j) = V i y /\
                  DU j i (y + basis j) = DU j i y /\
                  DV j i (y + basis j) = DV j i y) /\
     (!j y. 1 <= j /\ j <= 3
            ==> P1 (y + basis j) = P1 y /\ P2 (y + basis j) = P2 y) /\
     (!i y. 1 <= i /\ i <= 3
            ==> TU i y + sum(1..3) (\j. U j y * DU j i y) =
                nu * sum(1..3) (\j. DDU j i y) - DP1 i y + FF i y /\
                TV i y + sum(1..3) (\j. V j y * DV j i y) =
                nu * sum(1..3) (\j. DDV j i y) - DP2 i y + FF i y) /\
     (!y. sum(1..3) (\i. DU i i y) = &0 /\ sum(1..3) (\i. DV i i y) = &0) /\
     (!y. y IN interval[vec 0,vec 1]
          ==> sum(1..3) (\i. sum(1..3) (\j. abs(DV j i y))) <= M)
     ==> drop(integral (interval[vec 0,vec 1])
                (\y. lift(sum(1..3) (\i. (U i y - V i y) * (TU i y - TV i y))))) <=
         M * drop(integral (interval[vec 0,vec 1])
                    (\y. lift(sum(1..3) (\i. (U i y - V i y) pow 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
            ==> (U:num->real^3->real) i real_continuous (at y) /\
                (V:num->real^3->real) i real_continuous (at y) /\
                (DU:num->num->real^3->real) j i real_continuous (at y) /\
                (DV:num->num->real^3->real) j i real_continuous (at y) /\
                (DDU:num->num->real^3->real) j i real_continuous (at y) /\
                (DDV:num->num->real^3->real) j i real_continuous (at y) /\
                (DP1:num->real^3->real) j real_continuous (at y) /\
                (DP2:num->real^3->real) j real_continuous (at y)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NSPU_INTEGRAL_LE_BOUND THEN
  EXISTS_TAC `nspu_flux_deriv nu (U:num->real^3->real) V
                (DU:num->num->real^3->real) DV (DDU:num->num->real^3->real) DDV
                (P1:real^3->real) P2 (DP1:num->real^3->real) DP2` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:real^3` THEN REWRITE_TAC[SUM_3] THEN NSPU_RCONT_SIMP_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`nu:real`; `U:num->real^3->real`; `V:num->real^3->real`;
                  `DU:num->num->real^3->real`; `DV:num->num->real^3->real`;
                  `DDU:num->num->real^3->real`; `DDV:num->num->real^3->real`;
                  `P1:real^3->real`; `P2:real^3->real`;
                  `DP1:num->real^3->real`; `DP2:num->real^3->real`; `k:num`]
           NSPU_FLUX_CONT) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `y:real^3` THEN REWRITE_TAC[SUM_3] THEN NSPU_RCONT_SIMP_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NSPU_FLUX_INTEGRAL_ZERO THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
    MATCH_MP_TAC NSPU_POINTWISE_ENERGY THEN
    EXISTS_TAC `FF:num->real^3->real` THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* The energy method for two periodic classical solutions: the time         *)
(* derivative of the energy, the fixed-time energy inequality (instance of  *)
(* NSPU_ENERGY_ABSTRACT), a uniform bound for the gradient of u2 on the     *)
(* compact Q x [0,tmax], and the uniqueness theorem.                        *)
(* ========================================================================= *)

let NSPU_COMP_SPACE0 = prove
 (`!tmax (u:real^3->real->real^3) i j y t.
     ns_regular_upto 2 tmax (\x t. u x t$i) /\ 1 <= j /\ j <= 3 /\
     &0 <= t /\ t <= tmax
     ==> ((\s. u (y + s % basis j) t$i) has_real_derivative
          ns_partial j (\x t. u x t$i) y t) (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`2`; `tmax:real`; `\x:real^3 t:real. (u:real^3->real->real^3) x t$i`;
                           `[]:num list`; `j:num`; `y:real^3`; `t:real`]
                          NSPU_SPACE_PARTIAL)) THEN
  ASM_REWRITE_TAC[ns_iter_partial; ALL; LENGTH; ARITH]);;

let NSPU_COMP_SPACE1 = prove
 (`!tmax (u:real^3->real->real^3) i j y t.
     ns_regular_upto 2 tmax (\x t. u x t$i) /\ 1 <= j /\ j <= 3 /\
     &0 <= t /\ t <= tmax
     ==> ((\s. ns_partial j (\x t. u x t$i) (y + s % basis j) t)
          has_real_derivative
          ns_partial j (ns_partial j (\x t. u x t$i)) y t) (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`2`; `tmax:real`; `\x:real^3 t:real. (u:real^3->real->real^3) x t$i`;
                 `[j]:num list`; `j:num`; `y:real^3`; `t:real`]
                NSPU_SPACE_PARTIAL) THEN
  ASM_REWRITE_TAC[ns_iter_partial; ALL; LENGTH; ARITH]);;

let NSPU_SCALAR_SPACE0 = prove
 (`!tmax (p:real^3->real->real) j y t.
     ns_regular_upto 1 tmax p /\ 1 <= j /\ j <= 3 /\ &0 <= t /\ t <= tmax
     ==> ((\s. p (y + s % basis j) t) has_real_derivative ns_partial j p y t)
         (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`1`; `tmax:real`; `p:real^3->real->real`;
                 `[]:num list`; `j:num`; `y:real^3`; `t:real`]
                NSPU_SPACE_PARTIAL) THEN
  ASM_REWRITE_TAC[ns_iter_partial; ALL; LENGTH; ARITH]);;

let NSPU_COMP_TIME = prove
 (`!tmax (u:real^3->real->real^3) i x t.
     ns_regular_upto 2 tmax (\x t. u x t$i) /\ &0 <= t /\ t <= tmax
     ==> ((\s. u x s$i) has_real_derivative ns_partial 0 (\x t. u x t$i) x t)
         (atreal t within real_interval[&0,tmax])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`2`; `tmax:real`; `\x:real^3 t:real. (u:real^3->real->real^3) x t$i`;
                           `x:real^3`; `t:real`] NSPU_TIME_PARTIAL)) THEN
  ASM_REWRITE_TAC[ARITH]);;

let NSPU_REGULAR_CONT_AT_TIME = prove
 (`!m tmax (g:real^3->real->real) l t.
     ns_regular_upto m tmax g /\ ALL (\k. k <= 3) l /\ LENGTH l <= m /\
     &0 <= t /\ t <= tmax
     ==> !y. (\y. ns_iter_partial l g y t) real_continuous (at y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NSPU_STRIP_CONT_AT_TIME THEN EXISTS_TAC `tmax:real` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NSPU_REGULAR_CONT THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]);;

let NSPU_COMP_CONT = prove
 (`!tmax (u:real^3->real->real^3) i j k t.
     ns_regular_upto 2 tmax (\x t. u x t$i) /\ j <= 3 /\ k <= 3 /\
     &0 <= t /\ t <= tmax
     ==> (!y. (\y. u y t$i) real_continuous (at y)) /\
         (!y. (\y. ns_partial k (\x t. u x t$i) y t) real_continuous (at y)) /\
         (!y. (\y. ns_partial j (ns_partial k (\x t. u x t$i)) y t)
              real_continuous (at y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL [`2`; `tmax:real`;
       `\x:real^3 t:real. (u:real^3->real->real^3) x t$i`; `[]:num list`; `t:real`]
       NSPU_REGULAR_CONT_AT_TIME));
    MP_TAC(ISPECL [`2`; `tmax:real`;
       `\x:real^3 t:real. (u:real^3->real->real^3) x t$i`; `[k]:num list`; `t:real`]
       NSPU_REGULAR_CONT_AT_TIME);
    MP_TAC(ISPECL [`2`; `tmax:real`;
       `\x:real^3 t:real. (u:real^3->real->real^3) x t$i`; `[j;k]:num list`; `t:real`]
       NSPU_REGULAR_CONT_AT_TIME)] THEN
  ASM_REWRITE_TAC[ns_iter_partial; ALL; LENGTH; ARITH]);;

let NSPU_SCALAR_CONT = prove
 (`!tmax (p:real^3->real->real) k t.
     ns_regular_upto 1 tmax p /\ k <= 3 /\ &0 <= t /\ t <= tmax
     ==> (!y. (\y. p y t) real_continuous (at y)) /\
         (!y. (\y. ns_partial k p y t) real_continuous (at y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`1`; `tmax:real`; `p:real^3->real->real`; `[]:num list`; `t:real`]
       NSPU_REGULAR_CONT_AT_TIME);
    MP_TAC(ISPECL [`1`; `tmax:real`; `p:real^3->real->real`; `[k]:num list`; `t:real`]
       NSPU_REGULAR_CONT_AT_TIME)] THEN
  ASM_REWRITE_TAC[ns_iter_partial; ALL; LENGTH; ARITH]);;

let NSPU_ENERGY_INEQ_AT = prove
 (`!nu tmax (f:real^3->real->real^3) (u1:real^3->real->real^3)
     (p1:real^3->real->real) (u2:real^3->real->real^3)
     (p2:real^3->real->real) M t.
     &0 < nu /\
     (!i. 1 <= i /\ i <= 3 ==> ns_regular_upto 2 tmax (\x t. u1 x t$i) /\
                               ns_regular_upto 2 tmax (\x t. u2 x t$i)) /\
     ns_regular_upto 1 tmax p1 /\ ns_regular_upto 1 tmax p2 /\
     ns_equations_upto nu tmax f u1 p1 /\ ns_equations_upto nu tmax f u2 p2 /\
     (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t /\ t <= tmax
              ==> u1 (x + basis j) t = u1 x t /\ u2 (x + basis j) t = u2 x t /\
                  p1 (x + basis j) t = p1 x t /\ p2 (x + basis j) t = p2 x t) /\
     (!x. x IN interval[vec 0,vec 1]
          ==> sum(1..3) (\i. sum(1..3)
                (\j. abs(ns_partial j (\x t. u2 x t$i) x t))) <= M) /\
     &0 <= t /\ t <= tmax
     ==> drop(integral (interval[vec 0,vec 1])
                (\x. lift(sum(1..3) (\i. (u1 x t$i - u2 x t$i) *
                                         (ns_partial 0 (\x t. u1 x t$i) x t -
                                          ns_partial 0 (\x t. u2 x t$i) x t))))) <=
         M * drop(integral (interval[vec 0,vec 1])
                    (\x. lift(sum(1..3) (\i. (u1 x t$i - u2 x t$i) pow 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_equations_upto]) THEN
  SUBGOAL_THEN
   `!i y. 1 <= i /\ i <= 3
          ==> (\y. (u1:real^3->real->real^3) y t$i) real_continuous (at y) /\
              (\y. (u2:real^3->real->real^3) y t$i) real_continuous (at y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(SPECL [`tmax:real`; `u1:real^3->real->real^3`; `i:num`; `0`; `0`;
                    `t:real`] NSPU_COMP_CONT);
      MP_TAC(SPECL [`tmax:real`; `u2:real^3->real->real^3`; `i:num`; `0`; `0`;
                    `t:real`] NSPU_COMP_CONT)] THEN
    ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i k y. 1 <= i /\ i <= 3 /\ k <= 3
            ==> (\y. ns_partial k (\x t. (u1:real^3->real->real^3) x t$i) y t)
                real_continuous (at y) /\
                (\y. ns_partial k (\x t. (u2:real^3->real->real^3) x t$i) y t)
                real_continuous (at y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(SPECL [`tmax:real`; `u1:real^3->real->real^3`; `i:num`; `0`; `k:num`;
                    `t:real`] NSPU_COMP_CONT);
      MP_TAC(SPECL [`tmax:real`; `u2:real^3->real->real^3`; `i:num`; `0`; `k:num`;
                    `t:real`] NSPU_COMP_CONT)] THEN
    ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j k y. 1 <= i /\ i <= 3 /\ j <= 3 /\ k <= 3
              ==> (\y. ns_partial j (ns_partial k
                     (\x t. (u1:real^3->real->real^3) x t$i)) y t)
                  real_continuous (at y) /\
                  (\y. ns_partial j (ns_partial k
                     (\x t. (u2:real^3->real->real^3) x t$i)) y t)
                  real_continuous (at y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(SPECL [`tmax:real`; `u1:real^3->real->real^3`; `i:num`; `j:num`;
                    `k:num`; `t:real`] NSPU_COMP_CONT);
      MP_TAC(SPECL [`tmax:real`; `u2:real^3->real->real^3`; `i:num`; `j:num`;
                    `k:num`; `t:real`] NSPU_COMP_CONT)] THEN
    ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. (\y. (p1:real^3->real->real) y t) real_continuous (at y) /\
         (\y. (p2:real^3->real->real) y t) real_continuous (at y)) /\
    (!k y. k <= 3
           ==> (\y. ns_partial k p1 y t) real_continuous (at y) /\
               (\y. ns_partial k p2 y t) real_continuous (at y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN TRY DISCH_TAC THENL
     [MP_TAC(SPECL [`tmax:real`; `p1:real^3->real->real`; `0`; `t:real`]
             NSPU_SCALAR_CONT) THEN
      MP_TAC(SPECL [`tmax:real`; `p2:real^3->real->real`; `0`; `t:real`]
             NSPU_SCALAR_CONT);
      MP_TAC(SPECL [`tmax:real`; `p1:real^3->real->real`; `k:num`; `t:real`]
             NSPU_SCALAR_CONT) THEN
      MP_TAC(SPECL [`tmax:real`; `p2:real^3->real->real`; `k:num`; `t:real`]
             NSPU_SCALAR_CONT)] THEN
    ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`nu:real`; `M:real`;
    `\i y. (u1:real^3->real->real^3) y t$i`;
    `\i y. (u2:real^3->real->real^3) y t$i`;
    `\j i y. ns_partial j (\x t. (u1:real^3->real->real^3) x t$i) y t`;
    `\j i y. ns_partial j (\x t. (u2:real^3->real->real^3) x t$i) y t`;
    `\j i y. ns_partial j (ns_partial j
               (\x t. (u1:real^3->real->real^3) x t$i)) y t`;
    `\j i y. ns_partial j (ns_partial j
               (\x t. (u2:real^3->real->real^3) x t$i)) y t`;
    `\y. (p1:real^3->real->real) y t`;
    `\y. (p2:real^3->real->real) y t`;
    `\j y. ns_partial j (p1:real^3->real->real) y t`;
    `\j y. ns_partial j (p2:real^3->real->real) y t`;
    `\i y. ns_partial 0 (\x t. (u1:real^3->real->real^3) x t$i) y t`;
    `\i y. ns_partial 0 (\x t. (u2:real^3->real->real^3) x t$i) y t`;
    `\i y. (f:real^3->real->real^3) y t$i`] NSPU_ENERGY_ABSTRACT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  FIRST
   [ASM_SIMP_TAC[ARITH] THEN NO_TAC;
    MATCH_MP_TAC NSPU_COMP_SPACE0 THEN EXISTS_TAC `tmax:real` THEN
    ASM_SIMP_TAC[] THEN NO_TAC;
    MATCH_MP_TAC NSPU_COMP_SPACE1 THEN EXISTS_TAC `tmax:real` THEN
    ASM_SIMP_TAC[] THEN NO_TAC;
    MATCH_MP_TAC NSPU_SCALAR_SPACE0 THEN EXISTS_TAC `tmax:real` THEN
    ASM_SIMP_TAC[] THEN NO_TAC;
    MP_TAC(BETA_RULE(ISPECL
      [`\x:real^3 t:real. (u1:real^3->real->real^3) x t$i`; `j:num`;
       `basis j:real^3`; `t:real`] NSPU_PARTIAL_PERIODIC)) THEN
    ASM_SIMP_TAC[] THEN NO_TAC;
    MP_TAC(BETA_RULE(ISPECL
      [`\x:real^3 t:real. (u2:real^3->real->real^3) x t$i`; `j:num`;
       `basis j:real^3`; `t:real`] NSPU_PARTIAL_PERIODIC)) THEN
    ASM_SIMP_TAC[] THEN NO_TAC]);;

let NSPU_SQ_CONT_AT_TIME = prove
 (`!tmax (u1:real^3->real->real^3) (u2:real^3->real->real^3) t.
     (!i. 1 <= i /\ i <= 3 ==> ns_regular_upto 2 tmax (\x t. u1 x t$i) /\
                               ns_regular_upto 2 tmax (\x t. u2 x t$i)) /\
     &0 <= t /\ t <= tmax
     ==> !x. (\x. sum(1..3) (\i. (u1 x t$i - u2 x t$i) pow 2))
             real_continuous (at x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i y. 1 <= i /\ i <= 3
          ==> (\y. (u1:real^3->real->real^3) y t$i) real_continuous (at y) /\
              (\y. (u2:real^3->real->real^3) y t$i) real_continuous (at y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(SPECL [`tmax:real`; `u1:real^3->real->real^3`; `i:num`; `0`; `0`;
                    `t:real`] NSPU_COMP_CONT);
      MP_TAC(SPECL [`tmax:real`; `u2:real^3->real->real^3`; `i:num`; `0`; `0`;
                    `t:real`] NSPU_COMP_CONT)] THEN
    ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^3` THEN REWRITE_TAC[SUM_3] THEN NSPU_RCONT_SIMP_TAC);;

let NSPU_ENERGY_DERIV = prove
 (`!tmax (u1:real^3->real->real^3) (u2:real^3->real->real^3) t.
     (!i. 1 <= i /\ i <= 3 ==> ns_regular_upto 2 tmax (\x t. u1 x t$i) /\
                               ns_regular_upto 2 tmax (\x t. u2 x t$i)) /\
     &0 <= t /\ t <= tmax
     ==> ((\t. drop(integral (interval[vec 0,vec 1])
                 (\x. lift(sum(1..3) (\i. (u1 x t$i - u2 x t$i) pow 2)))))
          has_real_derivative
          &2 * drop(integral (interval[vec 0,vec 1])
                 (\x. lift(sum(1..3) (\i. (u1 x t$i - u2 x t$i) *
                                          (ns_partial 0 (\x t. u1 x t$i) x t -
                                           ns_partial 0 (\x t. u2 x t$i) x t))))))
         (atreal t within real_interval[&0,tmax])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `K = interval[vec 0:real^3,vec 1] PCROSS
                  interval[lift(&0),lift tmax]` THEN
  SUBGOAL_THEN `K SUBSET {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                                   drop(sndcart z) <= tmax}`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    REWRITE_TAC[SUBSET; FORALL_PASTECART; PASTECART_IN_PCROSS; IN_ELIM_THM;
                SNDCART_PASTECART; IN_INTERVAL_1; LIFT_DROP] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i z. 1 <= i /\ i <= 3 /\ z IN K
          ==> (\z. (u1:real^3->real->real^3) (fstcart z) (drop(sndcart z))$i)
              real_continuous (at z within K) /\
              (\z. (u2:real^3->real->real^3) (fstcart z) (drop(sndcart z))$i)
              real_continuous (at z within K) /\
              (\z. ns_partial 0 (\x t. u1 x t$i) (fstcart z) (drop(sndcart z)))
              real_continuous (at z within K) /\
              (\z. ns_partial 0 (\x t. u2 x t$i) (fstcart z) (drop(sndcart z)))
              real_continuous (at z within K)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL
        [`\x:real^3 t:real. (u1:real^3->real->real^3) x t$i`; `tmax:real`;
         `K:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`]
        NSPU_STRIP_CONT_WITHIN)) THEN
      MP_TAC(BETA_RULE(ISPECL [`2`; `tmax:real`;
        `\x:real^3 t:real. (u1:real^3->real->real^3) x t$i`; `[]:num list`]
        NSPU_REGULAR_CONT));
      MP_TAC(BETA_RULE(ISPECL
        [`\x:real^3 t:real. (u2:real^3->real->real^3) x t$i`; `tmax:real`;
         `K:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`]
        NSPU_STRIP_CONT_WITHIN)) THEN
      MP_TAC(BETA_RULE(ISPECL [`2`; `tmax:real`;
        `\x:real^3 t:real. (u2:real^3->real->real^3) x t$i`; `[]:num list`]
        NSPU_REGULAR_CONT));
      MP_TAC(ISPECL
        [`ns_partial 0 (\x:real^3 t:real. (u1:real^3->real->real^3) x t$i)`;
         `tmax:real`; `K:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`]
        NSPU_STRIP_CONT_WITHIN) THEN
      MP_TAC(ISPECL [`2`; `tmax:real`;
        `\x:real^3 t:real. (u1:real^3->real->real^3) x t$i`; `[0]:num list`]
        NSPU_REGULAR_CONT);
      MP_TAC(ISPECL
        [`ns_partial 0 (\x:real^3 t:real. (u2:real^3->real->real^3) x t$i)`;
         `tmax:real`; `K:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`]
        NSPU_STRIP_CONT_WITHIN) THEN
      MP_TAC(ISPECL [`2`; `tmax:real`;
        `\x:real^3 t:real. (u2:real^3->real->real^3) x t$i`; `[0]:num list`]
        NSPU_REGULAR_CONT)] THEN
    ASM_SIMP_TAC[ns_iter_partial; ALL; LENGTH; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real^3 s:real. sum(1..3) (\i. ((u1:real^3->real->real^3) x s$i -
                                       (u2:real^3->real->real^3) x s$i) pow 2)`;
    `\x:real^3 s:real. &2 * sum(1..3) (\i. ((u1:real^3->real->real^3) x s$i -
                                       (u2:real^3->real->real^3) x s$i) *
                         (ns_partial 0 (\x t. u1 x t$i) x s -
                          ns_partial 0 (\x t. u2 x t$i) x s))`;
    `vec 0:real^3`; `vec 1:real^3`; `&0`; `tmax:real`; `t:real`]
   NSPU_REAL_PARAMETRIC_INTEGRAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:real^3`; `s:real`] THEN STRIP_TAC THEN
      REWRITE_TAC[SUM_3] THEN
      MAP_EVERY (fun tm -> MP_TAC(SPECL [`tmax:real`; tm; `1`; `x:real^3`; `s:real`]
                                       NSPU_COMP_TIME) THEN
                           MP_TAC(SPECL [`tmax:real`; tm; `2`; `x:real^3`; `s:real`]
                                       NSPU_COMP_TIME) THEN
                           MP_TAC(SPECL [`tmax:real`; tm; `3`; `x:real^3`; `s:real`]
                                       NSPU_COMP_TIME))
                [`u1:real^3->real->real^3`; `u2:real^3->real->real^3`] THEN
      ASM_SIMP_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
      NSPU_DIFF_ASM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RING;
      MATCH_MP_TAC NSPU_RCONT_WITHIN_ON THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      REWRITE_TAC[SUM_3] THEN NSPU_RCONT_SIMP_TAC;
      X_GEN_TAC `s:real` THEN STRIP_TAC THEN
      MATCH_MP_TAC NSPU_RCONT_INTEGRABLE THEN
      MP_TAC(SPECL [`tmax:real`; `u1:real^3->real->real^3`;
                    `u2:real^3->real->real^3`; `s:real`] NSPU_SQ_CONT_AT_TIME) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC(MESON[DROP_CMUL] `x = c % y ==> drop x = c * drop y`) THEN
  MATCH_MP_TAC INTEGRAL_CMUL THEN
  MATCH_MP_TAC NSPU_RCONT_INTEGRABLE THEN
  X_GEN_TAC `x:real^3` THEN REWRITE_TAC[SUM_3] THEN
  SUBGOAL_THEN
   `!i y. 1 <= i /\ i <= 3
          ==> (\y. (u1:real^3->real->real^3) y t$i) real_continuous (at y) /\
              (\y. (u2:real^3->real->real^3) y t$i) real_continuous (at y) /\
              (\y. ns_partial 0 (\x t. u1 x t$i) y t) real_continuous (at y) /\
              (\y. ns_partial 0 (\x t. u2 x t$i) y t) real_continuous (at y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(SPECL [`tmax:real`; `u1:real^3->real->real^3`; `i:num`; `0`; `0`;
                    `t:real`] NSPU_COMP_CONT);
      MP_TAC(SPECL [`tmax:real`; `u2:real^3->real->real^3`; `i:num`; `0`; `0`;
                    `t:real`] NSPU_COMP_CONT);
      MP_TAC(SPECL [`tmax:real`; `u1:real^3->real->real^3`; `i:num`; `0`; `0`;
                    `t:real`] NSPU_COMP_CONT);
      MP_TAC(SPECL [`tmax:real`; `u2:real^3->real->real^3`; `i:num`; `0`; `0`;
                    `t:real`] NSPU_COMP_CONT)] THEN
    ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  NSPU_RCONT_SIMP_TAC);;

let NSPU_COMPACT_BOUND = prove
 (`!(f:real^M->real) s.
     compact s /\ (!z. z IN s ==> f real_continuous (at z within s))
     ==> ?B. !z. z IN s ==> f z <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. lift((f:real^M->real) z)`; `s:real^M->bool`]
         COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_SIMP_TAC[NSPU_RCONT_WITHIN_ON] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; NORM_LIFT] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN
  STRIP_TAC THEN X_GEN_TAC `z:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:real^M`) THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

let NSPU_UNIFORM_BOUND = prove
 (`!tmax (u2:real^3->real->real^3).
     (!i. 1 <= i /\ i <= 3 ==> ns_regular_upto 2 tmax (\x t. u2 x t$i))
     ==> ?M. !x t. x IN interval[vec 0,vec 1] /\ &0 <= t /\ t <= tmax
                   ==> sum(1..3) (\i. sum(1..3)
                         (\j. abs(ns_partial j (\x t. u2 x t$i) x t))) <= M`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = interval[vec 0:real^3,vec 1] PCROSS
                  interval[lift(&0),lift tmax]` THEN
  SUBGOAL_THEN `K SUBSET {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                                   drop(sndcart z) <= tmax}`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    REWRITE_TAC[SUBSET; FORALL_PASTECART; PASTECART_IN_PCROSS; IN_ELIM_THM;
                SNDCART_PASTECART; IN_INTERVAL_1; LIFT_DROP] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j z. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ z IN K
            ==> (\z. ns_partial j (\x t. (u2:real^3->real->real^3) x t$i)
                       (fstcart z) (drop(sndcart z)))
                real_continuous (at z within K)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
      [`ns_partial j (\x:real^3 t:real. (u2:real^3->real->real^3) x t$i)`;
       `tmax:real`; `K:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`]
      NSPU_STRIP_CONT_WITHIN) THEN
    MP_TAC(ISPECL [`2`; `tmax:real`;
      `\x:real^3 t:real. (u2:real^3->real->real^3) x t$i`; `[j]:num list`]
      NSPU_REGULAR_CONT) THEN
    ASM_SIMP_TAC[ns_iter_partial; ALL; LENGTH; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. sum(1..3) (\i. sum(1..3) (\j. abs(ns_partial j
          (\x t. (u2:real^3->real->real^3) x t$i) (fstcart z) (drop(sndcart z)))))`;
    `K:real^(3,1)finite_sum->bool`] NSPU_COMPACT_BOUND) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "K" THEN SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL];
      X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      REWRITE_TAC[SUM_3] THEN NSPU_RCONT_SIMP_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:real` THEN DISCH_TAC THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (x:real^3) (lift t)`) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "K" THEN
  REWRITE_TAC[PASTECART_IN_PCROSS; IN_INTERVAL_1; LIFT_DROP] THEN
  ASM_REWRITE_TAC[]);;

let NSPU_SUM_SQ_EQ_0 = prove
 (`!a b c. a pow 2 + b pow 2 + c pow 2 = &0 ==> a = &0 /\ b = &0 /\ c = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `a pow 2 = &0 /\ b pow 2 = &0 /\ c pow 2 = &0` MP_TAC THENL
   [MP_TAC(SPEC `a:real` REAL_LE_POW_2) THEN MP_TAC(SPEC `b:real` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `c:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ]]);;

let NS_PERIODIC_UNIQUENESS = prove
 (`!nu tmax (f:real^3->real->real^3) (u1:real^3->real->real^3) (p1:real^3->real->real)
          (u2:real^3->real->real^3) (p2:real^3->real->real).
     &0 < nu /\ &0 <= tmax /\
     (!i. 1 <= i /\ i <= 3 ==> ns_regular_upto 2 tmax (\x t. u1 x t$i) /\
                               ns_regular_upto 2 tmax (\x t. u2 x t$i)) /\
     ns_regular_upto 1 tmax p1 /\ ns_regular_upto 1 tmax p2 /\
     ns_equations_upto nu tmax f u1 p1 /\ ns_equations_upto nu tmax f u2 p2 /\
     (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t /\ t <= tmax
              ==> u1 (x + basis j) t = u1 x t /\ u2 (x + basis j) t = u2 x t /\
                  p1 (x + basis j) t = p1 x t /\ p2 (x + basis j) t = p2 x t) /\
     (!x. u1 x (&0) = u2 x (&0))
     ==> !x t. &0 <= t /\ t <= tmax ==> u1 x t = u2 x t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`] NSPU_UNIFORM_BOUND) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(X_CHOOSE_TAC `M:real`)] THEN
  SUBGOAL_THEN
   `!t. t IN real_interval[&0,tmax]
        ==> (\t. drop(integral (interval[vec 0,vec 1])
                   (\x. lift(sum(1..3) (\i. ((u1:real^3->real->real^3) x t$i -
                                             (u2:real^3->real->real^3) x t$i)
                                            pow 2))))) t = &0`
  MP_TAC THENL
   [MATCH_MP_TAC NSPU_GRONWALL_ZERO THEN
    MAP_EVERY EXISTS_TAC
     [`\t. &2 * drop(integral (interval[vec 0,vec 1])
                 (\x. lift(sum(1..3) (\i. ((u1:real^3->real->real^3) x t$i -
                                           (u2:real^3->real->real^3) x t$i) *
                                          (ns_partial 0 (\x t. u1 x t$i) x t -
                                           ns_partial 0 (\x t. u2 x t$i) x t)))))`;
      `&2 * M`] THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_SUB_REFL] THEN
      REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; SUM_0; LIFT_NUM; INTEGRAL_0;
                  DROP_VEC];
      ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DROP_POS THEN REWRITE_TAC[LIFT_DROP] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NSPU_RCONT_INTEGRABLE THEN
        MATCH_MP_TAC NSPU_SQ_CONT_AT_TIME THEN EXISTS_TAC `tmax:real` THEN
        ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
        REWRITE_TAC[REAL_LE_POW_2]];
      MATCH_MP_TAC NSPU_ENERGY_DERIV THEN ASM_SIMP_TAC[];
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC NSPU_ENERGY_INEQ_AT THEN
      MAP_EVERY EXISTS_TAC [`nu:real`; `tmax:real`; `f:real^3->real->real^3`;
                            `p1:real^3->real->real`; `p2:real^3->real->real`] THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN interval[vec 0,vec 1]
        ==> sum(1..3) (\i. ((u1:real^3->real->real^3) y t$i -
                            (u2:real^3->real->real^3) y t$i) pow 2) = &0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSPU_INTEGRAL_EQ_0_CONTINUOUS THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NSPU_SQ_CONT_AT_TIME THEN EXISTS_TAC `tmax:real` THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
      REWRITE_TAC[REAL_LE_POW_2];
      ASM_REWRITE_TAC[GSYM DROP_EQ; DROP_VEC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. (u1:real^3->real->real^3) x t - (u2:real^3->real->real^3) x t`;
                 `vec 0:real^3`] NSPU_PERIODIC_EXTEND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:real^3`) THEN ASM_REWRITE_TAC[SUM_3] THEN
      DISCH_THEN(MP_TAC o MATCH_MP NSPU_SUM_SQ_EQ_0) THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_SUB_COMPONENT;
                  VEC_COMPONENT] THEN
      REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `x:real^3`) THEN REWRITE_TAC[VECTOR_SUB_EQ]]);;


