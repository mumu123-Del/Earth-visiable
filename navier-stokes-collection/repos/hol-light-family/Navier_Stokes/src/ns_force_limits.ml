(* ========================================================================= *)
(* Derivative limits of the localized force at the terminal time (paper,   *)
(* Lemma 10.2): every iterated partial of the force of the localization    *)
(* has a uniform limit on all of space as t tends to 1 from below.          *)
(* Route: every iterated partial is bounded near t = 1 (finite cover of the *)
(* support; near the origin by flatness of the residual, elsewhere by the   *)
(* endpoint bounds or the explicit heat exterior), then a bounded time      *)
(* derivative gives uniform Cauchy limits.                                   *)
(* ========================================================================= *)

needs "src/ns_loc_iface.ml";;
needs "src/ns_vcalc.ml";;
needs "src/ns_qscale.ml";;
needs "src/ns_scaling.ml";;
needs "src/ns_bridge.ml";;
needs "src/ns_localize.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Part 1. Iterated partials on open sets: locality and linearity, and the  *)
(* classes ns_bdd_upto n s f (f smooth on s, all iterated partials of order *)
(* at most n bounded on s) and ns_bdd s f (all orders), with their closure  *)
(* rules: sums, linear images, products, partials, compositions with real   *)
(* functions given by bounded derivative sequences.                         *)
(* ------------------------------------------------------------------------- *)

let NS_FL_ITERATED_PARTIAL_LOCAL = prove
 (`!l s (f:real^M->real^N) g x.
      open s /\ x IN s /\ (!y. y IN s ==> f y = g y)
      ==> iterated_partial l f x = iterated_partial l g x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THENL
   [MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_MESON_TAC[]]);;

let NS_FL_PARTIAL_DERIVATIVE_LINEAR_O = prove
 (`!i (f:real^M->real^N) (L:real^N->real^P) x.
      f differentiable (at x) /\ linear L
      ==> partial_derivative i (\y. L(f y)) x = L(partial_derivative i f x)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `((\y. (L:real^N->real^P)((f:real^M->real^N) y)) has_derivative
                 (L o frechet_derivative f (at x))) (at x)` MP_TAC THENL
   [SUBGOAL_THEN `(\y. (L:real^N->real^P)((f:real^M->real^N) y)) = L o f`
     SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR];
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE th]) THEN
    REWRITE_TAC[partial_derivative; o_THM]]);;

let NS_FL_ITERATED_PARTIAL_LINEAR = prove
 (`!l s (f:real^M->real^N) (L:real^N->real^P) x.
      open s /\ smooth_map_on s f /\ linear L /\ x IN s
      ==> iterated_partial l (\y. L(f y)) x = L(iterated_partial l f x)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `partial_derivative h
                (\y. (L:real^N->real^P)(iterated_partial t (f:real^M->real^N) y)) x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC NS_FL_PARTIAL_DERIVATIVE_LINEAR_O THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

let NS_FL_ITERATED_PARTIAL_ADD = prove
 (`!l s (f:real^M->real^N) g x.
      open s /\ smooth_map_on s f /\ smooth_map_on s g /\ x IN s
      ==> iterated_partial l (\y. f y + g y) x =
          iterated_partial l f x + iterated_partial l g x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `partial_derivative h
                (\y. iterated_partial t (f:real^M->real^N) y + iterated_partial t g y) x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

let NS_FL_ITERATED_PARTIAL_CONST = prove
 (`!l (c:real^N). ?d. iterated_partial l (\x:real^M. c) = (\x. d)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THENL
   [MESON_TAC[];
    GEN_TAC THEN FIRST_X_ASSUM(X_CHOOSE_TAC `d:real^N` o SPEC `c:real^N`) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `vec 0:real^N` THEN
    REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]]);;

let NS_FL_LIST_SNOC_CASES = prove
 (`!l:num list. l = [] \/ ?m i. l = APPEND m [i]`,
  MESON_TAC[APPEND_BUTLAST_LAST]);;

let NS_FL_ITERATED_PARTIAL_SNOC = prove
 (`!m i (f:real^M->real^N).
      iterated_partial (APPEND m [i]) f = iterated_partial m (partial_derivative i f)`,
  REWRITE_TAC[ITERATED_PARTIAL_APPEND; iterated_partial]);;

let ns_bdd_upto = new_definition
 `ns_bdd_upto n (s:real^M->bool) (f:real^M->real^N) <=>
    smooth_map_on s f /\
    !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= n
        ==> ?B. !x. x IN s ==> norm(iterated_partial l f x) <= B`;;

let ns_bdd = new_definition
 `ns_bdd (s:real^M->bool) (f:real^M->real^N) <=> !n. ns_bdd_upto n s f`;;

let NS_BDD_UPTO_IMP_SMOOTH = prove
 (`!n s (f:real^M->real^N). ns_bdd_upto n s f ==> smooth_map_on s f`,
  SIMP_TAC[ns_bdd_upto]);;

let NS_BDD_UPTO_BOUND = prove
 (`!n s (f:real^M->real^N) l.
      ns_bdd_upto n s f /\ ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= n
      ==> ?B. !x. x IN s ==> norm(iterated_partial l f x) <= B`,
  MESON_TAC[ns_bdd_upto]);;

let NS_BDD_UPTO_BOUND0 = prove
 (`!n s (f:real^M->real^N).
      ns_bdd_upto n s f ==> ?B. !x. x IN s ==> norm(f x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `s:real^M->bool`; `f:real^M->real^N`; `[]:num list`]
         NS_BDD_UPTO_BOUND) THEN
  ASM_REWRITE_TAC[ALL; LENGTH; LE_0; iterated_partial]);;

let NS_BDD_UPTO_0 = prove
 (`!s (f:real^M->real^N).
      ns_bdd_upto 0 s f <=> smooth_map_on s f /\ ?B. !x. x IN s ==> norm(f x) <= B`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[NS_BDD_UPTO_IMP_SMOOTH; NS_BDD_UPTO_BOUND0];
    STRIP_TAC THEN ASM_REWRITE_TAC[ns_bdd_upto; LE; LENGTH_EQ_NIL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[iterated_partial] THEN ASM_MESON_TAC[]]);;

let NS_BDD_UPTO_SUC = prove
 (`!n s (f:real^M->real^N).
      open s
      ==> (ns_bdd_upto (SUC n) s f <=>
           smooth_map_on s f /\ (?B. !x. x IN s ==> norm(f x) <= B) /\
           !i. 1 <= i /\ i <= dimindex(:M) ==> ns_bdd_upto n s (partial_derivative i f))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bdd_upto] THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
      REWRITE_TAC[ALL; LENGTH; LE_0; iterated_partial];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
      X_GEN_TAC `m:num list` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `APPEND (m:num list) [i]`) THEN
      ASM_REWRITE_TAC[NS_FL_ITERATED_PARTIAL_SNOC; ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num list` THEN
    DISJ_CASES_THEN STRIP_ASSUME_TAC (SPEC `l:num list` NS_FL_LIST_SNOC_CASES) THEN
    ASM_REWRITE_TAC[iterated_partial; ALL; LENGTH; LE_0] THENL
     [ASM_MESON_TAC[];
      REWRITE_TAC[NS_FL_ITERATED_PARTIAL_SNOC; ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `m:num list` o CONJUNCT2) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let NS_BDD_UPTO_MONO = prove
 (`!m n s (f:real^M->real^N). m <= n /\ ns_bdd_upto n s f ==> ns_bdd_upto m s f`,
  REWRITE_TAC[ns_bdd_upto] THEN MESON_TAC[LE_TRANS]);;

let NS_BDD_UPTO_PARTIAL = prove
 (`!n s (f:real^M->real^N) i.
      open s /\ 1 <= i /\ i <= dimindex(:M) /\ ns_bdd_upto (SUC n) s f
      ==> ns_bdd_upto n s (partial_derivative i f)`,
  MESON_TAC[NS_BDD_UPTO_SUC]);;

let NS_BDD_UPTO_EQ = prove
 (`!n s (f:real^M->real^N) g.
      open s /\ (!x. x IN s ==> f x = g x) /\ ns_bdd_upto n s f
      ==> ns_bdd_upto n s g`,
  REWRITE_TAC[ns_bdd_upto] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_EQ_OPEN];
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:real^M` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= B ==> b <= B`) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC NS_FL_ITERATED_PARTIAL_LOCAL THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[]]);;

let NS_BDD_UPTO_SUBSET = prove
 (`!n s t (f:real^M->real^N).
      t SUBSET s /\ ns_bdd_upto n s f ==> ns_bdd_upto n t f`,
  REWRITE_TAC[ns_bdd_upto] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_SUBSET]; ASM_MESON_TAC[SUBSET]]);;

let NS_BDD_UPTO_CONST = prove
 (`!n s (c:real^N). ns_bdd_upto n (s:real^M->bool) (\x. c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bdd_upto; SMOOTH_MAP_ON_CONST] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `c:real^N`] NS_FL_ITERATED_PARTIAL_CONST) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real^N` SUBST1_TAC) THEN
  EXISTS_TAC `norm(d:real^N)` THEN REWRITE_TAC[REAL_LE_REFL]);;

let NS_BDD_UPTO_ADD = prove
 (`!n s (f:real^M->real^N) g.
      open s /\ ns_bdd_upto n s f /\ ns_bdd_upto n s g
      ==> ns_bdd_upto n s (\x. f x + g x)`,
  REWRITE_TAC[ns_bdd_upto] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_ADD_OPEN];
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `B2:real`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `B1:real`) THEN
    EXISTS_TAC `B1 + B2:real` THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `f:real^M->real^N`;
                   `g:real^M->real^N`; `x:real^M`] NS_FL_ITERATED_PARTIAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NORM_TRIANGLE_LE THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
    ASM_SIMP_TAC[]]);;

let NS_BDD_UPTO_LINEAR = prove
 (`!n s (f:real^M->real^N) (L:real^N->real^P).
      open s /\ linear L /\ ns_bdd_upto n s f ==> ns_bdd_upto n s (\x. L(f x))`,
  REWRITE_TAC[ns_bdd_upto] THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `(\x. (L:real^N->real^P)((f:real^M->real^N) x)) = L o f` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ASM_SIMP_TAC[SMOOTH_MAP_ON_LINEAR_O]];
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    FIRST_ASSUM(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC o MATCH_MP LINEAR_BOUNDED_POS) THEN
    EXISTS_TAC `C * B:real` THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `f:real^M->real^N`;
                   `L:real^N->real^P`; `x:real^M`] NS_FL_ITERATED_PARTIAL_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `C * norm(iterated_partial l (f:real^M->real^N) x)` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE]]);;

let NS_BDD_UPTO_NEG = prove
 (`!n s (f:real^M->real^N).
      open s /\ ns_bdd_upto n s f ==> ns_bdd_upto n s (\x. --(f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `s:real^M->bool`; `f:real^M->real^N`; `(--):real^N->real^N`]
         NS_BDD_UPTO_LINEAR) THEN
  ASM_REWRITE_TAC[LINEAR_NEGATION]);;

let NS_BDD_UPTO_CMUL = prove
 (`!n s c (f:real^M->real^N).
      open s /\ ns_bdd_upto n s f ==> ns_bdd_upto n s (\x. c % f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `s:real^M->bool`; `f:real^M->real^N`; `\v:real^N. c % v`]
         NS_BDD_UPTO_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[linear] THEN VECTOR_ARITH_TAC; REWRITE_TAC[]]);;

let NS_BDD_UPTO_COMPONENT = prove
 (`!n s (f:real^M->real^N) k.
      open s /\ ns_bdd_upto n s f ==> ns_bdd_upto n s (\x. lift(f x$k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `s:real^M->bool`; `f:real^M->real^N`; `\v:real^N. lift(v$k)`]
         NS_BDD_UPTO_LINEAR) THEN
  ASM_REWRITE_TAC[LINEAR_LIFT_VECTOR_COMPONENT]);;

let NS_BDD_UPTO_SUB = prove
 (`!n s (f:real^M->real^N) g.
      open s /\ ns_bdd_upto n s f /\ ns_bdd_upto n s g
      ==> ns_bdd_upto n s (\x. f x - g x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VECTOR_SUB] THEN
  MATCH_MP_TAC NS_BDD_UPTO_ADD THEN ASM_SIMP_TAC[NS_BDD_UPTO_NEG; ETA_AX]);;

let NS_BDD_UPTO_VSUM = prove
 (`!n s (f:A->real^M->real^N) k.
      open s /\ FINITE k /\ (!a. a IN k ==> ns_bdd_upto n s (f a))
      ==> ns_bdd_upto n s (\x. vsum k (\a. f a x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`k:A->bool`,`k:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; NOT_IN_EMPTY; NS_BDD_UPTO_CONST] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BDD_UPTO_ADD THEN
  ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[IN_INSERT]]);;

let NS_FL_MUL_BOUND = prove
 (`!s (a:real^M->real^1) (g:real^M->real^N) B1 B2.
      (!x. x IN s ==> norm(a x) <= B1) /\ (!x. x IN s ==> norm(g x) <= B2)
      ==> !x. x IN s ==> norm(drop(a x) % g x) <= B1 * B2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE]);;

let NS_BDD_UPTO_MUL_BOUND0 = prove
 (`!n s (a:real^M->real^1) (g:real^M->real^N).
      ns_bdd_upto n s a /\ ns_bdd_upto n s g
      ==> ?B. !x. x IN s ==> norm(drop(a x) % g x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `s:real^M->bool`; `a:real^M->real^1`] NS_BDD_UPTO_BOUND0) THEN
  MP_TAC(ISPECL [`n:num`; `s:real^M->bool`; `g:real^M->real^N`] NS_BDD_UPTO_BOUND0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `B2:real`) THEN DISCH_THEN(X_CHOOSE_TAC `B1:real`) THEN
  EXISTS_TAC `B1 * B2:real` THEN MATCH_MP_TAC NS_FL_MUL_BOUND THEN ASM_REWRITE_TAC[]);;

let NS_BDD_UPTO_MUL = prove
 (`!n s (a:real^M->real^1) (g:real^M->real^N).
      open s /\ ns_bdd_upto n s a /\ ns_bdd_upto n s g
      ==> ns_bdd_upto n s (\x. drop(a x) % g x)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `smooth_map_on s (a:real^M->real^1) /\ smooth_map_on s (g:real^M->real^N)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[NS_BDD_UPTO_IMP_SMOOTH]; ALL_TAC]) THEN
  (SUBGOAL_THEN `?B. !x. x IN s ==> norm(drop((a:real^M->real^1) x) % (g:real^M->real^N) x) <= B`
   ASSUME_TAC THENL [MATCH_MP_TAC NS_BDD_UPTO_MUL_BOUND0 THEN ASM_MESON_TAC[]; ALL_TAC]) THEN
  ASM_SIMP_TAC[NS_BDD_UPTO_0; NS_BDD_UPTO_SUC; SMOOTH_MAP_ON_MUL_DROP_OPEN] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_bdd_upto n s (a:real^M->real^1) /\ ns_bdd_upto n s (g:real^M->real^N) /\
                ns_bdd_upto n s (partial_derivative i a) /\
                ns_bdd_upto n s (partial_derivative i g)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_BDD_UPTO_MONO THEN EXISTS_TAC `SUC n` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC NS_BDD_UPTO_MONO THEN EXISTS_TAC `SUC n` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC NS_BDD_UPTO_PARTIAL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_BDD_UPTO_PARTIAL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_BDD_UPTO_EQ THEN
  EXISTS_TAC `\x. drop((a:real^M->real^1) x) % partial_derivative i (g:real^M->real^N) x +
                  drop(partial_derivative i a x) % g x` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_MUL THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_BDD_UPTO_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]]);;

let NS_FL_PARTIAL_DERIVATIVE_REAL_COMPOSE = prove
 (`!i (g:real^M->real^1) (H:real->real) H' x.
      g differentiable (at x) /\ (H has_real_derivative H') (atreal (drop(g x)))
      ==> partial_derivative i (\y. lift(H(drop(g y)))) x = H' % partial_derivative i g x`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HAS_REAL_FRECHET_DERIVATIVE_AT]) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `((\y. lift((H:real->real)(drop((g:real^M->real^1) y)))) has_derivative
                 ((\v. H' % v) o frechet_derivative g (at x))) (at x)` MP_TAC THENL
   [SUBGOAL_THEN `(\y. lift((H:real->real)(drop((g:real^M->real^1) y)))) =
                  (lift o H o drop) o g`
     SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE th]) THEN
    REWRITE_TAC[partial_derivative; o_THM]]);;

let NS_BDD_UPTO_COMPOSE_REAL = prove
 (`!n (s:real^M->bool) (g:real^M->real^1).
      open s /\ ns_bdd_upto n s g
      ==> !(Hs:num->real->real) t.
            real_open t /\ (!x. x IN s ==> drop(g x) IN t) /\
            (!k y. y IN t ==> (Hs k has_real_derivative Hs (SUC k) y) (atreal y)) /\
            (!k. ?M. !y. y IN t ==> abs(Hs k y) <= M)
            ==> ns_bdd_upto n s (\x. lift(Hs 0 (drop(g x))))`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `smooth_map_on s (g:real^M->real^1)` ASSUME_TAC THENL
    [ASM_MESON_TAC[NS_BDD_UPTO_IMP_SMOOTH]; ALL_TAC]) THEN
  (SUBGOAL_THEN `smooth_map_on s (\x. lift((Hs:num->real->real) 0 (drop((g:real^M->real^1) x))))`
   ASSUME_TAC THENL
    [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPOSE_1D THEN EXISTS_TAC `IMAGE lift t` THEN
     ASM_REWRITE_TAC[GSYM REAL_OPEN; IN_IMAGE_LIFT_DROP] THEN
     MP_TAC(ISPECL [`t:real->bool`; `Hs:num->real->real`] SMOOTH_MAP_ON_REAL_SEQUENCE) THEN
     ASM_SIMP_TAC[];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `?B. !x. x IN s ==>
                   norm(lift((Hs:num->real->real) 0 (drop((g:real^M->real^1) x)))) <= B`
   ASSUME_TAC THENL
    [FIRST_ASSUM(X_CHOOSE_TAC `M:real` o SPEC `0`) THEN EXISTS_TAC `M:real` THEN
     ASM_SIMP_TAC[NORM_LIFT];
     ALL_TAC]) THEN
  ASM_SIMP_TAC[NS_BDD_UPTO_0; NS_BDD_UPTO_SUC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_BDD_UPTO_EQ THEN
  EXISTS_TAC `\x. drop((\x. lift((Hs:num->real->real) (SUC 0) (drop((g:real^M->real^1) x)))) x) %
                  partial_derivative i g x` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_FL_PARTIAL_DERIVATIVE_REAL_COMPOSE THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[ETA_AX]];
    MATCH_MP_TAC NS_BDD_UPTO_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`s:real^M->bool`; `g:real^M->real^1`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_BDD_UPTO_MONO THEN
        EXISTS_TAC `SUC n` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`\k. (Hs:num->real->real) (SUC k)`; `t:real->bool`]) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_BDD_UPTO_PARTIAL THEN ASM_REWRITE_TAC[]]]);;

let NS_BDD_UPTO_COMPONENTWISE = prove
 (`!n s (f:real^M->real^N).
      open s /\ (!k. 1 <= k /\ k <= dimindex(:N) ==> ns_bdd_upto n s (\x. lift(f x$k)))
      ==> ns_bdd_upto n s f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on s (f:real^M->real^N)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:real^M->bool`; `f:real^M->real^N`] SMOOTH_MAP_ON_COMPONENTWISE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_MESON_TAC[NS_BDD_UPTO_IMP_SMOOTH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_bdd_upto] THEN X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. ?B. 1 <= k /\ k <= dimindex(:N)
            ==> !x. x IN s ==> norm(iterated_partial l (\x. lift((f:real^M->real^N) x$k)) x) <= B`
  MP_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_BDD_UPTO_BOUND THEN EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `B:num->real`)] THEN
  EXISTS_TAC `sum(1..dimindex(:N)) B` THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..dimindex(:N)) (\k. abs(iterated_partial l (f:real^M->real^N) x$k))` THEN
  REWRITE_TAC[NORM_LE_L1] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `f:real^M->real^N`;
                 `\v:real^N. lift(v$k)`; `x:real^M`] NS_FL_ITERATED_PARTIAL_LINEAR) THEN
  ASM_REWRITE_TAC[LINEAR_LIFT_VECTOR_COMPONENT] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM NORM_LIFT] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

let NS_BDD_COMPACT = prove
 (`!s c u (f:real^M->real^N).
      open s /\ compact c /\ u SUBSET c /\ c SUBSET s /\ smooth_map_on s f
      ==> ns_bdd u f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bdd; ns_bdd_upto] THEN GEN_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_SUBSET; SUBSET_TRANS];
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`iterated_partial l (f:real^M->real^N)`; `c:real^M->bool`]
                  CONTINUOUS_COMPACT_NORM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
      ASM_MESON_TAC[SUBSET]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2. The class ns_bdd: closure rules, and the curl and the momentum    *)
(* residual of space-time fields with bounded iterated partials.            *)
(* ------------------------------------------------------------------------- *)

let NS_BDD_IMP_SMOOTH = prove
 (`!s (f:real^M->real^N). ns_bdd s f ==> smooth_map_on s f`,
  MESON_TAC[ns_bdd; NS_BDD_UPTO_IMP_SMOOTH]);;

let NS_BDD_BOUND = prove
 (`!s (f:real^M->real^N) l.
      ns_bdd s f /\ ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
      ==> ?B. !x. x IN s ==> norm(iterated_partial l f x) <= B`,
  MESON_TAC[ns_bdd; NS_BDD_UPTO_BOUND; LE_REFL]);;

let NS_BDD_EQ = prove
 (`!s (f:real^M->real^N) g.
      open s /\ (!x. x IN s ==> f x = g x) /\ ns_bdd s f ==> ns_bdd s g`,
  REWRITE_TAC[ns_bdd] THEN MESON_TAC[NS_BDD_UPTO_EQ]);;

let NS_BDD_SUBSET = prove
 (`!s t (f:real^M->real^N). t SUBSET s /\ ns_bdd s f ==> ns_bdd t f`,
  REWRITE_TAC[ns_bdd] THEN MESON_TAC[NS_BDD_UPTO_SUBSET]);;

let NS_BDD_CONST = prove
 (`!s (c:real^N). ns_bdd (s:real^M->bool) (\x. c)`,
  REWRITE_TAC[ns_bdd; NS_BDD_UPTO_CONST]);;

let NS_BDD_ADD = prove
 (`!s (f:real^M->real^N) g.
      open s /\ ns_bdd s f /\ ns_bdd s g ==> ns_bdd s (\x. f x + g x)`,
  REWRITE_TAC[ns_bdd] THEN MESON_TAC[NS_BDD_UPTO_ADD]);;

let NS_BDD_SUB = prove
 (`!s (f:real^M->real^N) g.
      open s /\ ns_bdd s f /\ ns_bdd s g ==> ns_bdd s (\x. f x - g x)`,
  REWRITE_TAC[ns_bdd] THEN MESON_TAC[NS_BDD_UPTO_SUB]);;

let NS_BDD_NEG = prove
 (`!s (f:real^M->real^N). open s /\ ns_bdd s f ==> ns_bdd s (\x. --(f x))`,
  REWRITE_TAC[ns_bdd] THEN MESON_TAC[NS_BDD_UPTO_NEG]);;

let NS_BDD_CMUL = prove
 (`!s c (f:real^M->real^N). open s /\ ns_bdd s f ==> ns_bdd s (\x. c % f x)`,
  REWRITE_TAC[ns_bdd] THEN MESON_TAC[NS_BDD_UPTO_CMUL]);;

let NS_BDD_LINEAR = prove
 (`!s (f:real^M->real^N) (L:real^N->real^P).
      open s /\ linear L /\ ns_bdd s f ==> ns_bdd s (\x. L(f x))`,
  REWRITE_TAC[ns_bdd] THEN MESON_TAC[NS_BDD_UPTO_LINEAR]);;

let NS_BDD_COMPONENT = prove
 (`!s (f:real^M->real^N) k. open s /\ ns_bdd s f ==> ns_bdd s (\x. lift(f x$k))`,
  REWRITE_TAC[ns_bdd] THEN MESON_TAC[NS_BDD_UPTO_COMPONENT]);;

let NS_BDD_VSUM = prove
 (`!s (f:A->real^M->real^N) k.
      open s /\ FINITE k /\ (!a. a IN k ==> ns_bdd s (f a))
      ==> ns_bdd s (\x. vsum k (\a. f a x))`,
  REWRITE_TAC[ns_bdd] THEN MESON_TAC[NS_BDD_UPTO_VSUM]);;

let NS_BDD_PARTIAL = prove
 (`!s (f:real^M->real^N) i.
      open s /\ 1 <= i /\ i <= dimindex(:M) /\ ns_bdd s f
      ==> ns_bdd s (partial_derivative i f)`,
  REWRITE_TAC[ns_bdd] THEN MESON_TAC[NS_BDD_UPTO_PARTIAL]);;

let NS_BDD_MUL = prove
 (`!s (a:real^M->real^1) (g:real^M->real^N).
      open s /\ ns_bdd s a /\ ns_bdd s g ==> ns_bdd s (\x. drop(a x) % g x)`,
  REWRITE_TAC[ns_bdd] THEN MESON_TAC[NS_BDD_UPTO_MUL]);;

let NS_BDD_COMPOSE_REAL = prove
 (`!s (g:real^M->real^1) (Hs:num->real->real) t.
      open s /\ ns_bdd s g /\ real_open t /\ (!x. x IN s ==> drop(g x) IN t) /\
      (!k y. y IN t ==> (Hs k has_real_derivative Hs (SUC k) y) (atreal y)) /\
      (!k. ?M. !y. y IN t ==> abs(Hs k y) <= M)
      ==> ns_bdd s (\x. lift(Hs 0 (drop(g x))))`,
  REWRITE_TAC[ns_bdd] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `s:real^M->bool`; `g:real^M->real^1`] NS_BDD_UPTO_COMPOSE_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `t:real->bool` THEN
  ASM_REWRITE_TAC[]);;

let NS_BDD_COMPONENTWISE = prove
 (`!s (f:real^M->real^N).
      open s /\ (!k. 1 <= k /\ k <= dimindex(:N) ==> ns_bdd s (\x. lift(f x$k)))
      ==> ns_bdd s f`,
  REWRITE_TAC[ns_bdd] THEN MESON_TAC[NS_BDD_UPTO_COMPONENTWISE]);;

let NS_BDD_LIFT_MUL = prove
 (`!s (a:real^M->real^1) (b:real^M->real^1).
      open s /\ ns_bdd s a /\ ns_bdd s b ==> ns_bdd s (\x. lift(drop(a x) * drop(b x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `a:real^M->real^1`; `b:real^M->real^1`] NS_BDD_MUL) THEN
  ASM_REWRITE_TAC[]);;

(* Space-time fields: dimension 4, and the rules for curl and residual.     *)
let NS_FL_DIMINDEX_ST = prove
 (`dimindex(:(3,1)finite_sum) = 4`,
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1] THEN ARITH_TAC);;

let NS_BDD_ST_PARTIAL = prove
 (`!s (f:real^(3,1)finite_sum->real^N) i.
      open s /\ 1 <= i /\ i <= 4 /\ ns_bdd s f ==> ns_bdd s (partial_derivative i f)`,
  MESON_TAC[NS_BDD_PARTIAL; NS_FL_DIMINDEX_ST]);;

let NS_BDD_CURL = prove
 (`!s (a:real^(3,1)finite_sum->real^3).
      open s /\ ns_bdd s a ==> ns_bdd s (ns_curl a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BDD_COMPONENTWISE THEN
  ASM_REWRITE_TAC[DIMINDEX_3] THEN
  SUBGOAL_THEN `!i k. 1 <= i /\ i <= 4
                      ==> ns_bdd s (\z. lift(partial_derivative i (a:real^(3,1)finite_sum->real^3) z$k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_BDD_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_BDD_ST_PARTIAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `1 <= k /\ k <= 3 <=> k = 1 \/ k = 2 \/ k = 3`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_curl; VECTOR_3; LIFT_SUB] THEN
  MATCH_MP_TAC NS_BDD_SUB THEN ASM_SIMP_TAC[ARITH]);;

let NS_BDD_RESIDUAL = prove
 (`!s nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1).
      open s /\ ns_bdd s u /\ ns_bdd s p ==> ns_bdd s (ns_residual nu u p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 4 ==> ns_bdd s (partial_derivative i (u:real^(3,1)finite_sum->real^3))`
  ASSUME_TAC THENL [ASM_MESON_TAC[NS_BDD_ST_PARTIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_residual nu u p =
    (\z. partial_derivative 4 u z +
         vsum(1..3) (\j. drop(lift((u:real^(3,1)finite_sum->real^3) z$j)) %
                         partial_derivative j u z) -
         nu % vsum(1..3) (\j. partial_derivative j (partial_derivative j u) z) +
         ns_grad p z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_residual; ns_laplacian; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC NS_BDD_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_BDD_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_BDD_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_BDD_VSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_BDD_MUL THEN ASM_SIMP_TAC[NS_BDD_COMPONENT; ETA_AX] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC NS_BDD_CMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_BDD_VSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; ETA_AX] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_BDD_ST_PARTIAL THEN
      REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    MATCH_MP_TAC NS_BDD_COMPONENTWISE THEN ASM_REWRITE_TAC[DIMINDEX_3] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_BDD_EQ THEN
    EXISTS_TAC `partial_derivative k (p:real^(3,1)finite_sum->real^1)` THEN
    ASM_SIMP_TAC[ns_grad; LAMBDA_BETA; DIMINDEX_3; LIFT_DROP] THEN
    MATCH_MP_TAC NS_BDD_ST_PARTIAL THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 3. Real derivative sequences: the Leibniz rule for products, and    *)
(* the averaging operator ns_tavg a f z = z^(-a) times the integral of      *)
(* w^(a-1) f(w) over [0,z].  Its derivative is ns_tavg (a+1) f', and it is   *)
(* bounded by sup|f| / a, so it keeps bounded derivatives up to z = 0.       *)
(* ------------------------------------------------------------------------- *)

let NS_FL_SUM_SHIFT = prove
 (`!(f:num->real) n. sum(0..SUC n) f = f 0 + sum(0..n) (\k. f(SUC k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MATCH_MP (ISPECL [`f:num->real`; `0`; `SUC n`] SUM_CLAUSES_LEFT)
                       (SPEC `SUC n` LE_0)] THEN
  MP_TAC(ISPECL [`1`; `f:num->real`; `0`; `n:num`] SUM_OFFSET) THEN
  REWRITE_TAC[ADD_CLAUSES; ADD1] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let NS_FL_PASCAL_SUM = prove
 (`!(b:num->real) n.
     sum(0..n) (\k. &(binom(n,k)) * b k) + sum(0..n) (\k. &(binom(n,k)) * b (SUC k)) =
     sum(0..SUC n) (\k. &(binom(SUC n,k)) * b k)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `sum(0..n) (\k. &(binom(n,k)) * (b:num->real) k) =
                b 0 + sum(0..n) (\k. &(binom(n,SUC k)) * b (SUC k))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\k. &(binom(n,k)) * (b:num->real) k`; `n:num`] NS_FL_SUM_SHIFT) THEN
    SIMP_TAC[SUM_CLAUSES_NUMSEG; LE_0; BINOM_LT; ARITH_RULE `n < SUC n`; binom] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[NS_FL_SUM_SHIFT; binom; GSYM REAL_OF_NUM_ADD; REAL_ADD_RDISTRIB;
                SUM_ADD_NUMSEG] THEN
    REAL_ARITH_TAC]);;

let NS_FL_LEIBNIZ_STEP = prove
 (`!(f:num->real->real) g s x n.
     (!m. (f m has_real_derivative f (SUC m) x) (atreal x within s)) /\
     (!m. (g m has_real_derivative g (SUC m) x) (atreal x within s))
     ==> ((\y. sum(0..n) (\k. &(binom(n,k)) * f k y * g (n - k) y)) has_real_derivative
          sum(0..SUC n) (\k. &(binom(SUC n,k)) * f k x * g (SUC n - k) x))
         (atreal x within s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum(0..SUC n) (\k. &(binom(SUC n,k)) * (f:num->real->real) k x * g (SUC n - k) x) =
    sum(0..n) (\k. &(binom(n,k)) * (f k x * g (SUC(n - k)) x + f (SUC k) x * g (n - k) x))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\k. (f:num->real->real) k x * g (SUC n - k) x`; `n:num`]
                  NS_FL_PASCAL_SUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_ADD_LDISTRIB; SUM_ADD_NUMSEG] THEN
    BINOP_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `SUC n - SUC k = n - k`] THEN
    ASM_SIMP_TAC[ARITH_RULE `k <= n ==> SUC n - k = SUC(n - k)`];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_WITHIN THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_WITHIN THEN ASM_REWRITE_TAC[ETA_AX]]);;

let NS_FL_LEIBNIZ_SEQ = prove
 (`!(f:num->real->real) g s.
     (!m x. x IN s ==> (f m has_real_derivative f (SUC m) x) (atreal x within s)) /\
     (!m x. x IN s ==> (g m has_real_derivative g (SUC m) x) (atreal x within s))
     ==> !n x. x IN s
               ==> ((\y. sum(0..n) (\k. &(binom(n,k)) * f k y * g (n - k) y))
                    has_real_derivative
                    sum(0..SUC n) (\k. &(binom(SUC n,k)) * f k x * g (SUC n - k) x))
                   (atreal x within s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_FL_LEIBNIZ_STEP THEN ASM_SIMP_TAC[]);;

let NS_FL_LEIBNIZ_BOUND = prove
 (`!(f:num->real->real) g s.
     (!m. ?M. !x. x IN s ==> abs(f m x) <= M) /\
     (!m. ?M. !x. x IN s ==> abs(g m x) <= M)
     ==> !n. ?M. !x. x IN s
                     ==> abs(sum(0..n) (\k. &(binom(n,k)) * f k x * g (n - k) x)) <= M`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `Mf:num->real` o REWRITE_RULE[SKOLEM_THM])
                             (X_CHOOSE_TAC `Mg:num->real` o REWRITE_RULE[SKOLEM_THM])) THEN
  X_GEN_TAC `n:num` THEN
  EXISTS_TAC `sum(0..n) (\k. &(binom(n,k)) * abs(Mf k) * abs(Mg(n - k)))` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(0..n) (\k. abs(&(binom(n,k)) * (f:num->real->real) k x * g (n - k) x))` THEN
  REWRITE_TAC[SUM_ABS_NUMSEG] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
  ASM_MESON_TAC[REAL_ABS_LE; REAL_LE_TRANS]);;

(* The averaging operator. *)
let ns_tavg = new_definition
 `ns_tavg a (ff:real->real) z =
    z rpow (--a) * real_integral (real_interval[&0,z]) (\w. w rpow (a - &1) * ff w)`;;

let NS_FL_INTEGRAL_RPOW = prove
 (`!a z. &0 < a /\ &0 <= z
         ==> ((\w. w rpow (a - &1)) has_real_integral (z rpow a / a)) (real_interval[&0,z])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\w. w rpow a / a`; `\w. w rpow (a - &1)`; `&0`; `z:real`]
                REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR) THEN
  REWRITE_TAC[RPOW_ZERO] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; real_div; REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `w:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`w:real`; `a:real`] HAS_REAL_DERIVATIVE_RPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `inv a:real` o MATCH_MP HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(REAL_FIELD `~(a = &0) ==> (a * x) * inv a = x`) THEN
    ASM_REAL_ARITH_TAC]);;

let NS_TAVG_BOUND = prove
 (`!a (ff:real->real) M z.
      &1 <= a /\ &0 < z /\ ff real_continuous_on real_interval[&0,z] /\
      (!w. w IN real_interval[&0,z] ==> abs(ff w) <= M)
      ==> abs(ns_tavg a ff z) <= M / a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_tavg] THEN
  SUBGOAL_THEN `(\w. w rpow (a - &1)) real_continuous_on real_interval[&0,z]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(real_integral (real_interval[&0,z]) (\w. w rpow (a - &1) * (ff:real->real) w))
    <= real_integral (real_interval[&0,z]) (\w. w rpow (a - &1) * M)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `w:real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
      SUBGOAL_THEN `&0 <= w` ASSUME_TAC THENL
       [ASM_MESON_TAC[IN_REAL_INTERVAL]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ABS_RPOW; RPOW_POS_LE; real_abs] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[RPOW_POS_LE] THEN
      ASM_MESON_TAC[real_abs]];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,z]) (\w. w rpow (a - &1) * M) = z rpow a / a * M`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    MP_TAC(ISPECL [`a:real`; `z:real`] NS_FL_INTEGRAL_RPOW) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `M:real` o MATCH_MP HAS_REAL_INTEGRAL_RMUL) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs(z rpow --a) = z rpow --a /\ &0 < z rpow --a` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; REAL_ABS_REFL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `z rpow --a * z rpow a / a * M` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  SUBGOAL_THEN `z rpow --a * z rpow a = &1` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN REWRITE_TAC[REAL_ADD_LINV; RPOW_0]; ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING);;

let NS_FL_INTEGRAL_DERIV_RIGHT = prove
 (`!(h:real->real) z.
      &0 < z /\ h real_continuous_on {w | &0 <= w}
      ==> ((\u. real_integral (real_interval[&0,u]) h) has_real_derivative h z) (atreal z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real->real`; `&0`; `z + &1`] REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `{w:real | &0 <= w}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:real`) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_DERIVATIVE_WITHIN_SUBSET)) THEN
  DISCH_THEN(MP_TAC o SPEC `real_interval(&0,z + &1)`) THEN
  REWRITE_TAC[REAL_INTERVAL_OPEN_SUBSET_CLOSED] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN THEN
  REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC);;

let NS_FL_RPOW_MUL_CONTINUOUS = prove
 (`!b (ff:real->real) s.
      &0 <= b /\ ff real_continuous_on s
      ==> (\w. w rpow b * ff w) real_continuous_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
  ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
  ASM_REWRITE_TAC[]);;

let NS_TAVG_IBP = prove
 (`!a (ff:real->real) ff' z.
      &1 <= a /\ &0 < z /\
      ff real_continuous_on {w | &0 <= w} /\ ff' real_continuous_on {w | &0 <= w} /\
      (!w. &0 < w ==> (ff has_real_derivative ff' w) (atreal w))
      ==> real_integral (real_interval[&0,z]) (\w. w rpow a * ff' w) =
          z rpow a * ff z -
          a * real_integral (real_interval[&0,z]) (\w. w rpow (a - &1) * ff w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `real_interval[&0,z] SUBSET {w:real | &0 <= w}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(\w. w rpow a * (ff':real->real) w) real_integrable_on real_interval[&0,z] /\
                (\w. w rpow (a - &1) * (ff:real->real) w) real_integrable_on real_interval[&0,z]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC NS_FL_RPOW_MUL_CONTINUOUS THEN
    (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[REAL_CONTINUOUS_ON_SUBSET]]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\w. w rpow a * (ff:real->real) w`;
                 `\w. w rpow a * (ff':real->real) w + (a * w rpow (a - &1)) * ff w`;
                 `&0`; `z:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_FL_RPOW_MUL_CONTINUOUS THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[REAL_CONTINUOUS_ON_SUBSET]];
      X_GEN_TAC `w:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN
      ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_RPOW]];
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_ZERO] THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 <= a ==> ~(a = &0)`; REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MP_TAC(ISPECL [`\w. w rpow a * (ff':real->real) w`;
                 `\w. a * w rpow (a - &1) * (ff:real->real) w`;
                 `real_interval[&0,z]`] REAL_INTEGRAL_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\w. a * w rpow (a - &1) * (ff:real->real) w) =
                  (\w. a * (\w. w rpow (a - &1) * ff w) w)` SUBST1_TAC THENL
     [REWRITE_TAC[]; MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`\w. w rpow (a - &1) * (ff:real->real) w`; `a:real`;
                 `real_interval[&0,z]`] REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

let NS_TAVG_DERIV = prove
 (`!a (ff:real->real) ff' z.
      &1 <= a /\ &0 < z /\
      ff real_continuous_on {w | &0 <= w} /\ ff' real_continuous_on {w | &0 <= w} /\
      (!w. &0 < w ==> (ff has_real_derivative ff' w) (atreal w))
      ==> (ns_tavg a ff has_real_derivative ns_tavg (a + &1) ff' z) (atreal z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_tavg a (ff:real->real) =
                (\u. u rpow --a *
                     real_integral (real_interval[&0,u]) (\w. w rpow (a - &1) * ff w))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_tavg]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_tavg (a + &1) ff' z =
    z rpow --a * z rpow (a - &1) * (ff:real->real) z +
    (--a * z rpow (--a - &1)) *
    real_integral (real_interval[&0,z]) (\w. w rpow (a - &1) * ff w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_tavg; REAL_ARITH `(a + &1) - &1 = a`] THEN
    MP_TAC(ISPECL [`a:real`; `ff:real->real`; `ff':real->real`; `z:real`] NS_TAVG_IBP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `z rpow --a * z rpow (a - &1) = z rpow --(a + &1) * z rpow a /\
                  z rpow (--a - &1) = z rpow --(a + &1)`
    MP_TAC THENL
     [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN CONJ_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      CONV_TAC REAL_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_RPOW];
    MATCH_MP_TAC NS_FL_INTEGRAL_DERIV_RIGHT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_FL_RPOW_MUL_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 4. The exterior pressure integral (paper, (10.8)): for tau > 0 and   *)
(* r > 0 the integral of K(rho,tau)^2 / rho over rho >= r, with             *)
(* K = rho^(-a) H(tau / rho^2), equals (1/2) r^(-2a) ns_tavg a (H^2) at      *)
(* tau / r^2.  Proof: both sides have the same derivative in r and tend to  *)
(* zero as r tends to infinity.                                              *)
(* ------------------------------------------------------------------------- *)

let NS_FL_RPOW_DIV_SQ = prove
 (`!t x b. &0 < x ==> (t / x pow 2) rpow b = t rpow b * x rpow (--(&2 * b))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_DIV; RPOW_NEG; real_div] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM RPOW_POW] THEN ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE]);;

let NS_FL_TAVG_SCALE = prove
 (`!a (ff:real->real) t x.
      &0 < t /\ &0 < x
      ==> x rpow (--(&2 * a)) * ns_tavg a ff (t / x pow 2) =
          t rpow (--a) *
          real_integral (real_interval[&0,t / x pow 2]) (\w. w rpow (a - &1) * ff w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_tavg] THEN
  ASM_SIMP_TAC[NS_FL_RPOW_DIV_SQ] THEN
  SUBGOAL_THEN `x rpow (--(&2 * a)) * x rpow (--(&2 * --a)) = &1` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
    REWRITE_TAC[REAL_ARITH `--(&2 * a) + --(&2 * --a) = &0`; RPOW_0];
    CONV_TAC REAL_RING]);;

let NS_FL_DERIV_T_OVER_SQ = prove
 (`!t x. &0 < x ==> ((\x. t / x pow 2) has_real_derivative --(&2 * t / x pow 3)) (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(DISCH_ALL(REAL_DIFF_CONV `((\x. t / x pow 2) has_real_derivative f) (atreal x)`)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_POW_EQ_0; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD);;

let NS_FL_PRESSURE_S_DERIV = prove
 (`!a (ff:real->real) t x.
      &1 <= a /\ &0 < t /\ &0 < x /\ ff real_continuous_on {w | &0 <= w}
      ==> ((\x. inv(&2) * t rpow --a *
                real_integral (real_interval[&0,t / x pow 2]) (\w. w rpow (a - &1) * ff w))
           has_real_derivative --((x rpow --a) pow 2 * ff(t / x pow 2) / x)) (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t / x pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\u. real_integral (real_interval[&0,u]) (\w. w rpow (a - &1) * (ff:real->real) w)) o
     (\x. t / x pow 2) has_real_derivative
     ((t / x pow 2) rpow (a - &1) * ff(t / x pow 2)) * --(&2 * t / x pow 3)) (atreal x)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN ASM_SIMP_TAC[NS_FL_DERIV_T_OVER_SQ] THEN
    MP_TAC(ISPECL [`\w. w rpow (a - &1) * (ff:real->real) w`; `t / x pow 2`]
                  NS_FL_INTEGRAL_DERIV_RIGHT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_FL_RPOW_MUL_CONTINUOUS THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(&2) * t rpow --a` o MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
  REWRITE_TAC[o_DEF; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[NS_FL_RPOW_DIV_SQ] THEN
  SUBGOAL_THEN `x rpow --(&2 * (a - &1)) = x rpow --a * x rpow --a * x pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RPOW_POW] THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `t rpow --a * t rpow (a - &1) = inv t` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
    REWRITE_TAC[REAL_ARITH `--a + a - &1 = --(&1)`; RPOW_NEG] THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < t` THEN UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD);;

let NS_FL_INTEGRAL_SPLIT_RAY = prove
 (`!(g:real->real) r rho0.
      r <= rho0 /\ g real_integrable_on real_interval[r,rho0] /\
      g real_integrable_on {x | rho0 <= x}
      ==> real_integral {x | r <= x} g =
          real_integral (real_interval[r,rho0]) g + real_integral {x | rho0 <= x} g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  SUBGOAL_THEN `{x:real | r <= x} = real_interval[r,rho0] UNION {x | rho0 <= x}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{rho0:real}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_INTER; IN_SING; IN_ELIM_THM;
              IN_REAL_INTERVAL] THEN
  REAL_ARITH_TAC);;

let NS_FL_INTEGRAL_TAIL_LIM = prove
 (`!(g:real->real) r.
      (!x. r <= x ==> &0 <= g x) /\
      (!rho0. r <= rho0 ==> g real_integrable_on {x | rho0 <= x})
      ==> ((\n. real_integral {x | &n <= x} g) ---> &0) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n x. if x IN {x | max r (&n) <= x} then (g:real->real) x else &0`;
                 `\x:real. &0`; `g:real->real`; `{x:real | r <= x}`]
                REAL_DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN REWRITE_TAC[REAL_INTEGRABLE_RESTRICT_INTER] THEN
      SUBGOAL_THEN `{x | max r (&n) <= x} INTER {x:real | r <= x} = {x | max r (&n) <= x}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN REAL_ARITH_TAC];
      FIRST_X_ASSUM MATCH_MP_TAC THEN REAL_ARITH_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_ABS_NUM; real_abs; REAL_LE_REFL];
      X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC REALLIM_EVENTUALLY THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
      MP_TAC(SPEC `x + &1` REAL_ARCH_SIMPLE) THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `N:num` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `&N <= &n` MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[REAL_INTEGRAL_0] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REALLIM_TRANSFORM_EVENTUALLY) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  MP_TAC(SPEC `r:real` REAL_ARCH_SIMPLE) THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `r <= &n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `max r (&n) = &n` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_RESTRICT THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  ASM_REAL_ARITH_TAC);;

let NS_FL_INTEGRAL_DERIV_INTERVAL = prove
 (`!(g:real->real) a b x.
      g real_continuous_on real_interval[a,b] /\ x IN real_interval[a,b]
      ==> ((\u. real_integral (real_interval[a,u]) g) has_real_derivative g x)
          (atreal x within real_interval[a,b])`,
  MESON_TAC[REAL_INTEGRAL_HAS_REAL_DERIVATIVE]);;

let NS_FL_RAY_INTEGRAL_EQ = prove
 (`!(g:real->real) S r.
      (!x. r <= x ==> &0 <= g x) /\
      (!x. r <= x ==> g real_continuous (atreal x)) /\
      (!rho0. r <= rho0 ==> g real_integrable_on {x | rho0 <= x}) /\
      (!x. r <= x ==> (S has_real_derivative --(g x)) (atreal x)) /\
      ((\n. S(&n)) ---> &0) sequentially
      ==> real_integral {x | r <= x} g = S r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!b. r <= b ==> g real_continuous_on real_interval[r,b]` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. r <= b ==> real_integral (real_interval[r,b]) g + S b = (S:real->real) r`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\u. real_integral (real_interval[r,u]) (g:real->real) + S u`;
                   `r:real`; `b:real`; `{}:real->bool`; `(S:real->real) r`]
                  HAS_REAL_DERIVATIVE_ZERO_UNIQUE_STRONG_INTERVAL) THEN
    REWRITE_TAC[COUNTABLE_EMPTY; DIFF_EMPTY; REAL_INTEGRAL_REFL; REAL_ADD_LID] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC THENL
         [REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
          X_GEN_TAC `x:real` THEN DISCH_TAC THEN
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_WITHINREAL THEN
          EXISTS_TAC `(g:real->real) x` THEN
          MATCH_MP_TAC NS_FL_INTEGRAL_DERIV_INTERVAL THEN ASM_SIMP_TAC[];
          REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
          X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
          MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
          EXISTS_TAC `--((g:real->real) x)` THEN ASM_SIMP_TAC[]];
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        SUBGOAL_THEN `&0 = (g:real->real) x + --(g x)` SUBST1_TAC THENL
         [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_FL_INTEGRAL_DERIV_INTERVAL THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN
          RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN ASM_REAL_ARITH_TAC]];
      DISCH_THEN(MP_TAC o SPEC `b:real`) THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. r <= b ==> real_integral {x | r <= x} g - (S:real->real) r =
                   real_integral {x | b <= x} g - S b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`g:real->real`; `r:real`; `b:real`] NS_FL_INTEGRAL_SPLIT_RAY) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_INTEGRABLE_CONTINUOUS]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `!i l s1 s2. i + s2 = s1 ==> (i + l) - s1 = l - s2`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\n. real_integral {x | &n <= x} g - (S:real->real) (&n)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_EVENTUALLY THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    MP_TAC(SPEC `r:real` REAL_ARCH_SIMPLE) THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_SUB_RZERO] THEN
    MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_FL_INTEGRAL_TAIL_LIM THEN EXISTS_TAC `r:real` THEN
    ASM_REWRITE_TAC[]]);;

let NS_FL_SWIRL_SQ_CONTINUOUS = prove
 (`!a (H:real->real) tau x.
      &0 < tau /\ &0 < x /\ (!w. &0 < w ==> H real_continuous (atreal w))
      ==> (\rho. (rho rpow --a * H(tau / rho pow 2)) pow 2 / rho) real_continuous (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\rho. (H:real->real)(tau / rho pow 2)) real_continuous (atreal x)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\rho. (H:real->real)(tau / rho pow 2)) = H o (\rho. tau / rho pow 2)`
     SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
      EXISTS_TAC `--(&2 * tau / x pow 3)` THEN ASM_SIMP_TAC[NS_FL_DERIV_T_OVER_SQ];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_DIV_ATREAL THEN
  REWRITE_TAC[REAL_CONTINUOUS_AT_ID] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_POW THEN MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_CONTINUOUS_AT_RPOW THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_FL_RPOW_NEG_LE_INV = prove
 (`!a n. &1 <= a /\ 1 <= n ==> &n rpow (--(&2 * a)) <= inv(&n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `inv(&n) = &n rpow (--(&1))` SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
  MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC);;

let NS_FL_HALF_PROD_BOUND = prove
 (`!u v w z. &0 <= u /\ u <= v /\ abs w <= z
             ==> abs(inv(&2) * u * w) <= (inv(&2) * z) * v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs u = u` SUBST1_TAC THENL [ASM_REWRITE_TAC[REAL_ABS_REFL]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_INV; REAL_ABS_NUM] THEN
  SUBGOAL_THEN `u * abs w <= v * z` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_FL_PRESSURE_IDENTITY = prove
 (`!a (H:real->real) M tau r.
      &1 <= a /\ &0 < tau /\ &0 < r /\
      H real_continuous_on {w | &0 <= w} /\
      (!w. &0 < w ==> H real_continuous (atreal w)) /\
      (!w. &0 <= w ==> abs(H w) <= M) /\
      (!rho0. r <= rho0
              ==> (\rho. (rho rpow --a * H(tau / rho pow 2)) pow 2 / rho)
                  real_integrable_on {rho | rho0 <= rho})
      ==> real_integral {rho | r <= rho}
                        (\rho. (rho rpow --a * H(tau / rho pow 2)) pow 2 / rho) =
          inv(&2) * r rpow (--(&2 * a)) * ns_tavg a (\w. H w pow 2) (tau / r pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. (H:real->real) w pow 2) real_continuous_on {w | &0 <= w}` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 < x
        ==> inv(&2) * x rpow (--(&2 * a)) *
            ns_tavg a (\w. (H:real->real) w pow 2) (tau / x pow 2) =
            inv(&2) * tau rpow --a *
            real_integral (real_interval[&0,tau / x pow 2]) (\w. w rpow (a - &1) * H w pow 2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`a:real`; `\w. (H:real->real) w pow 2`; `tau:real`; `x:real`]
                  NS_FL_TAVG_SCALE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`\rho. (rho rpow --a * (H:real->real)(tau / rho pow 2)) pow 2 / rho`;
                 `\x. inv(&2) * tau rpow --a *
                      real_integral (real_interval[&0,tau / x pow 2])
                                    (\w. w rpow (a - &1) * (H:real->real) w pow 2)`;
                 `r:real`] NS_FL_RAY_INTEGRAL_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_FL_SWIRL_SQ_CONTINUOUS THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:real`; `\w. (H:real->real) w pow 2`; `tau:real`; `x:real`]
                  NS_FL_PRESSURE_S_DERIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL; real_div; REAL_MUL_ASSOC];
    MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
    EXISTS_TAC `\n. (inv(&2) * M pow 2 / a) * inv(&n)` THEN CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `&n`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`a:real`; `\w. (H:real->real) w pow 2`; `M pow 2`; `tau / &n pow 2`]
                    NS_TAVG_BOUND) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT] THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
          EXISTS_TAC `{w:real | &0 <= w}` THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC;
          X_GEN_TAC `w:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
          REWRITE_TAC[REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
          ASM_SIMP_TAC[REAL_ABS_POS]];
        ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `&n rpow (--(&2 * a)) <= inv(&n) /\ &0 <= &n rpow (--(&2 * a))`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[NS_FL_RPOW_NEG_LE_INV; RPOW_POS_LE; REAL_POS]; ALL_TAC] THEN
      MATCH_MP_TAC NS_FL_HALF_PROD_BOUND THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_N]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 5. A bounded time derivative near t = 1 gives a limit as t tends to *)
(* 1 from below, uniform in space (Cauchy criterion along the time lines).  *)
(* ------------------------------------------------------------------------- *)

let NS_FL_HAS_DERIVATIVE_TIME_LINE = prove
 (`!(ph:real^(3,1)finite_sum->real^N) (x:real^3) u.
     ph differentiable (at (pastecart x u))
     ==> ((\v. ph(pastecart x v)) has_derivative
          (\h. drop h % partial_derivative 4 ph (pastecart x u))) (at u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\h:real^1. drop h % partial_derivative 4 (ph:real^(3,1)finite_sum->real^N) (pastecart x u)) =
    frechet_derivative ph (at (pastecart x u)) o (\h. pastecart (vec 0) h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; partial_derivative] THEN X_GEN_TAC `h:real^1` THEN
    SUBGOAL_THEN `pastecart (vec 0:real^3) (h:real^1) = drop h % basis 4` SUBST1_TAC THENL
     [REWRITE_TAC[NS_ST_BASIS_TIME; GSYM PASTECART_CMUL; VECTOR_MUL_RZERO;
                  GSYM LIFT_CMUL; REAL_MUL_RID; LIFT_DROP];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LINEAR_CMUL THEN
    MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\v. (ph:real^(3,1)finite_sum->real^N)(pastecart x v)) = ph o (\v. pastecart x v)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_ID];
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]]);;

let NS_FL_TIME_LIPSCHITZ = prove
 (`!(ph:real^(3,1)finite_sum->real^N) a b M x s1 s2.
     (!s. a < s /\ s < b
          ==> ph differentiable (at (pastecart x (lift s))) /\
              norm(partial_derivative 4 ph (pastecart x (lift s))) <= M) /\
     a < s1 /\ s1 <= s2 /\ s2 < b
     ==> norm(ph(pastecart x (lift s2)) - ph(pastecart x (lift s1))) <= M * (s2 - s1)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s1:real = s2` THENL
   [ASM_REWRITE_TAC[VECTOR_SUB_REFL; NORM_0; REAL_SUB_REFL; REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\v. (ph:real^(3,1)finite_sum->real^N)(pastecart x v)`;
                 `\u:real^1 h:real^1.
                    drop h % partial_derivative 4 (ph:real^(3,1)finite_sum->real^N) (pastecart x u)`;
                 `lift s1`; `lift s2`] MVT_GENERAL) THEN
  REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_ON THEN REWRITE_TAC[differentiable_on] THEN
      X_GEN_TAC `u:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
      MATCH_MP_TAC DIFFERENTIABLE_AT_WITHIN THEN REWRITE_TAC[differentiable] THEN
      EXISTS_TAC `\h:real^1. drop h % partial_derivative 4 (ph:real^(3,1)finite_sum->real^N)
                                                         (pastecart x u)` THEN
      MATCH_MP_TAC NS_FL_HAS_DERIVATIVE_TIME_LINE THEN
      SUBGOAL_THEN `u = lift(drop u)` SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `drop u`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      X_GEN_TAC `u:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_FL_HAS_DERIVATIVE_TIME_LINE THEN
      SUBGOAL_THEN `u = lift(drop u)` SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `drop u`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real^1` (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
  REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; DROP_SUB; NORM_MUL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs(s2 - s1) *
              norm(partial_derivative 4 (ph:real^(3,1)finite_sum->real^N) (pastecart x u))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs(s2 - s1) = s2 - s1` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `u = lift(drop u)` SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `drop u`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

let NS_FL_TIME_LIPSCHITZ_ABS = prove
 (`!(ph:real^(3,1)finite_sum->real^N) a b M x s1 s2.
     (!s. a < s /\ s < b
          ==> ph differentiable (at (pastecart x (lift s))) /\
              norm(partial_derivative 4 ph (pastecart x (lift s))) <= M) /\
     a < s1 /\ s1 < b /\ a < s2 /\ s2 < b
     ==> norm(ph(pastecart x (lift s2)) - ph(pastecart x (lift s1))) <= abs M * abs(s2 - s1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. a < s /\ s < b
        ==> (ph:real^(3,1)finite_sum->real^N) differentiable (at (pastecart x (lift s))) /\
            norm(partial_derivative 4 ph (pastecart x (lift s))) <= abs M`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_ABS_LE; REAL_LE_TRANS]; ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH `s1 <= s2 \/ s2 <= s1`) THENL
   [SUBGOAL_THEN `abs(s2 - s1) = s2 - s1` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_FL_TIME_LIPSCHITZ THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `b:real`] THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[NORM_SUB] THEN
    SUBGOAL_THEN `abs(s2 - s1) = s1 - s2` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_FL_TIME_LIPSCHITZ THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `b:real`] THEN ASM_REWRITE_TAC[]]);;

let NS_FL_TIME_SEQ_LIM = prove
 (`!d. &0 < d ==> ((\n. &1 - d / (&n + &2)) ---> &1) sequentially`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [REAL_ARITH `&1 = &1 - &0`] THEN
  MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC[REALLIM_CONST] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REALLIM_NULL_LMUL THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN EXISTS_TAC `\n. inv(&n)` THEN
  REWRITE_TAC[REALLIM_1_OVER_N; EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_INV] THEN
  SUBGOAL_THEN `abs(&n + &2) = &n + &2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC);;

let NS_FL_TIME_SEQ_RANGE = prove
 (`!d n. &0 < d ==> &1 - d < &1 - d / (&n + &2) /\ &1 - d / (&n + &2) < &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < d / (&n + &2) /\ d / (&n + &2) < d` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &n + &2`; REAL_LT_LDIV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < d /\ &0 <= d * &n ==> d < d * (&n + &2)`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_POS];
    REAL_ARITH_TAC]);;

let NS_FL_ARITH_LIP = prove
 (`!M e u. &0 < e /\ &0 <= u /\ u < e / (abs M + &1) ==> abs M * u < e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u * (abs M + &1) < e` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ; REAL_ARITH `&0 < abs M + &1`]; ALL_TAC] THEN
  MP_TAC(SPEC `M:real` REAL_ABS_POS) THEN UNDISCH_TAC `&0 <= u` THEN
  REAL_ARITH_TAC);;

let NS_FL_UNIFORM_TIME_LIMIT = prove
 (`!(ph:real^(3,1)finite_sum->real^N) d M.
     &0 < d /\
     (!z. &1 - d < drop(sndcart z) /\ drop(sndcart z) < &1
          ==> ph differentiable (at z) /\ norm(partial_derivative 4 ph z) <= M)
     ==> ?G:real^3->real^N.
           !e. &0 < e
               ==> ?d'. &0 < d' /\
                        !z. &1 - d' < drop(sndcart z) /\ drop(sndcart z) < &1
                            ==> norm(ph z - G(fstcart z)) < e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x s1 s2. &1 - d < s1 /\ s1 < &1 /\ &1 - d < s2 /\ s2 < &1
              ==> norm((ph:real^(3,1)finite_sum->real^N)(pastecart x (lift s2)) -
                       ph(pastecart x (lift s1))) <= abs M * abs(s2 - s1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_FL_TIME_LIPSCHITZ_ABS THEN
    MAP_EVERY EXISTS_TAC [`&1 - d`; `&1`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ?l. ((\n. (ph:real^(3,1)finite_sum->real^N)
                    (pastecart x (lift(&1 - d / (&n + &2))))) --> l) sequentially`
  MP_TAC THENL
   [X_GEN_TAC `x:real^3` THEN REWRITE_TAC[CONVERGENT_EQ_CAUCHY; cauchy] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPEC `d:real` NS_FL_TIME_SEQ_LIM) THEN ASM_REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
    DISCH_THEN(MP_TAC o SPEC `e / (abs M + &1) / &2`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN REWRITE_TAC[GE] THEN STRIP_TAC THEN
    REWRITE_TAC[dist] THEN MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `abs M * abs((&1 - d / (&m + &2)) - (&1 - d / (&n + &2)))` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_FL_TIME_SEQ_RANGE];
      MATCH_MP_TAC NS_FL_ARITH_LIP THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
      FIRST_ASSUM(MP_TAC o SPEC `m:num`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `G:real^3->real^N` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. &1 - d < drop(sndcart z) /\ drop(sndcart z) < &1
        ==> norm((ph:real^(3,1)finite_sum->real^N) z - G(fstcart z)) <=
            abs M * (&1 - drop(sndcart z))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
    EXISTS_TAC `\n. (ph:real^(3,1)finite_sum->real^N) z -
                    ph(pastecart (fstcart z) (lift(&1 - d / (&n + &2))))` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `d:real` NS_FL_TIME_SEQ_LIM) THEN ASM_REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
    DISCH_THEN(MP_TAC o SPEC `&1 - drop(sndcart(z:real^(3,1)finite_sum))`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`d:real`; `n:num`] NS_FL_TIME_SEQ_RANGE) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(ph:real^(3,1)finite_sum->real^N) z =
                  ph(pastecart (fstcart z) (lift(drop(sndcart z))))` SUBST1_TAC THENL
     [REWRITE_TAC[LIFT_DROP; PASTECART_FST_SND]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs M * abs(drop(sndcart(z:real^(3,1)finite_sum)) - (&1 - d / (&n + &2)))` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `min d (e / (abs M + &1))` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_DIV; REAL_ARITH `&0 < abs M + &1`]; ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `abs M * (&1 - drop(sndcart(z:real^(3,1)finite_sum)))` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_FL_ARITH_LIP THEN ASM_REAL_ARITH_TAC]);;

(* A local bound near t = 1 at every point of a compact set is uniform.     *)
let NS_FL_FINITE_MIN_MAX = prove
 (`!(D:A->real) (Mf:A->real) k.
     FINITE k /\ (!x. x IN k ==> &0 < D x)
     ==> ?d M. &0 < d /\ !x. x IN k ==> d <= D x /\ Mf x <= M`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN
    REWRITE_TAC[NOT_IN_EMPTY; REAL_LT_01];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_INSERT] THEN DISCH_THEN(fun ih -> DISCH_TAC THEN MP_TAC ih) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`min d ((D:A->real) a)`; `max M ((Mf:A->real) a)`] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[REAL_LT_MIN]; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_THEN DISJ_CASES_TAC THENL
   [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let NS_FL_COMPACT_TIME_BOUND = prove
 (`!(K:real^3->bool) (P:real^(3,1)finite_sum->real).
     compact K /\
     (!x0. x0 IN K
           ==> ?r d M. &0 < r /\ &0 < d /\
                       !z. dist(fstcart z,x0) < r /\ &1 - d < drop(sndcart z) /\
                           drop(sndcart z) < &1
                           ==> P z <= M)
     ==> ?d M. &0 < d /\
               !z. fstcart z IN K /\ &1 - d < drop(sndcart z) /\ drop(sndcart z) < &1
                   ==> P z <= M`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `R:real^3->real` (X_CHOOSE_THEN `D:real^3->real`
       (X_CHOOSE_THEN `Mf:real^3->real` (LABEL_TAC "loc"))) o
     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  FIRST_ASSUM(MP_TAC o SPEC `IMAGE (\x:real^3. ball(x,R x)) K` o
              MATCH_MP COMPACT_IMP_HEINE_BOREL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; OPEN_BALL; SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN EXISTS_TAC `x:real^3` THEN
    ASM_SIMP_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':(real^3->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\x:real^3. ball(x,R x)`; `K:real^3->bool`; `f':(real^3->bool)->bool`]
                FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^3->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`D:real^3->real`; `Mf:real^3->real`; `k:real^3->bool`]
                NS_FL_FINITE_MIN_MAX) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x:real^3. x IN k /\ fstcart(z:real^(3,1)finite_sum) IN ball(x,R x)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(K:real^3->bool) SUBSET UNIONS f'` THEN
    ASM_REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `d <= (D:real^3->real) x /\ (Mf:real^3->real) x <= M` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:real^3) IN K` ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(Mf:real^3->real) x` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "loc" (MP_TAC o SPEC `x:real^3`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_BALL]) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[DIST_SYM]; ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 6. The heat exterior.  On an open set U of the local domain where    *)
(* X >= Xext, contained in a compact set C on which r > 0, the fields       *)
(* A = 0, Bth = K e_theta and p = -(pressure integral) have bounded         *)
(* iterated partials (paper, (10.7)-(10.8)).                                 *)
(* ------------------------------------------------------------------------- *)

let NS_FL_RR2_SMOOTH = prove
 (`smooth_map_on (:real^(3,1)finite_sum) (\z. lift(ns_rr2 z))`,
  MP_TAC(ISPECL [`(:real^(3,1)finite_sum)`; `ns_axi_map`; `1`]
                SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
  REWRITE_TAC[OPEN_UNIV; NS_AXI_MAP_SMOOTH; ns_axi_map; VECTOR_3; ns_rr2]);;

let NS_FL_TAU_SMOOTH = prove
 (`smooth_map_on (:real^(3,1)finite_sum) (\z. lift(&1 - drop(sndcart z)))`,
  MP_TAC(ISPECL [`(:real^(3,1)finite_sum)`; `ns_axi_map`; `3`]
                SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
  REWRITE_TAC[OPEN_UNIV; NS_AXI_MAP_SMOOTH; ns_axi_map; VECTOR_3] THEN
  DISCH_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST]);;

let NS_FL_AZI_SMOOTH = prove
 (`smooth_map_on (:real^(3,1)finite_sum)
                 (\z. vector[--(fstcart z$2); fstcart z$1; &0]:real^3)`,
  MP_TAC(ISPECL [`(:real^(3,1)finite_sum)`;
                 `\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_3; ARITH_RULE `1 <= k /\ k <= 3 <=> k = 1 \/ k = 2 \/ k = 3`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_3] THEN
  SIMP_TAC[NS_FSTCART_COMPONENT; ARITH; LIFT_NEG; SMOOTH_MAP_ON_CONST] THEN
  TRY(MATCH_MP_TAC SMOOTH_MAP_ON_NEG_OPEN) THEN
  SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; OPEN_UNIV]);;

let NS_FL_OPEN_RR2_POS = prove
 (`open {z:real^(3,1)finite_sum | &0 < ns_rr2 z}`,
  MP_TAC(ISPECL [`(:real^(3,1)finite_sum)`; `\z:real^(3,1)finite_sum. lift(ns_rr2 z)`; `&0`]
                NS_LOC_OPEN_GT) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[NS_FL_RR2_SMOOTH]);;

let NS_FL_RR2_RPOW_SMOOTH = prove
 (`!c. smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} (\z. lift(ns_rr2 z rpow c))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`;
                 `\z:real^(3,1)finite_sum. lift(ns_rr2 z)`; `c:real`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS; LIFT_DROP; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[SUBSET_UNIV; NS_FL_RR2_SMOOTH]);;

let NS_FL_TAU_RR2_SMOOTH = prove
 (`smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z}
                 (\z. lift((&1 - drop(sndcart z)) / ns_rr2 z))`,
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`;
                 `\z:real^(3,1)finite_sum. lift(&1 - drop(sndcart z))`;
                 `\z:real^(3,1)finite_sum. lift(ns_rr2 z)`] SMOOTH_MAP_ON_LIFT_DIV) THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS; LIFT_DROP; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    REWRITE_TAC[SUBSET_UNIV; NS_FL_TAU_SMOOTH];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    REWRITE_TAC[SUBSET_UNIV; NS_FL_RR2_SMOOTH];
    REAL_ARITH_TAC]);;

(* Real derivative sequences on [0,oo): interior derivatives, continuity.   *)
let NS_FL_DSEQ_INTERIOR = prove
 (`!(Fs:num->real->real).
      (!n x. &0 <= x
             ==> (Fs n has_real_derivative Fs (SUC n) x) (atreal x within {s | &0 <= s}))
      ==> (!n x. &0 < x ==> (Fs n has_real_derivative Fs (SUC n) x) (atreal x)) /\
          (!n. Fs n real_continuous_on {s | &0 <= s}) /\
          (!n x. &0 < x ==> Fs n real_continuous (atreal x))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n x. &0 < x ==> ((Fs:num->real->real) n has_real_derivative Fs (SUC n) x)
                                 (atreal x)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(Fs:num->real->real) n`; `Fs (SUC n) (x:real):real`; `x:real`;
                   `{s:real | &0 < s}`] HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; REWRITE_RULE[real_gt] REAL_OPEN_HALFSPACE_GT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
    EXISTS_TAC `{s:real | &0 <= s}` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_WITHINREAL THEN
    EXISTS_TAC `(Fs:num->real->real) (SUC n) x` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
    EXISTS_TAC `(Fs:num->real->real) (SUC n) x` THEN ASM_SIMP_TAC[]]);;

let NS_FL_TAVG_SEQ = prove
 (`!a (Fs:num->real->real).
      &1 <= a /\
      (!n x. &0 <= x
             ==> (Fs n has_real_derivative Fs (SUC n) x) (atreal x within {s | &0 <= s})) /\
      (!n. ?M. !x. &0 <= x ==> abs(Fs n x) <= M)
      ==> (!n z. &0 < z ==> (ns_tavg (a + &n) (Fs n) has_real_derivative
                             ns_tavg (a + &(SUC n)) (Fs (SUC n)) z) (atreal z)) /\
          (!n. ?M. !z. &0 < z ==> abs(ns_tavg (a + &n) (Fs n) z) <= M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_FL_DSEQ_INTERIOR) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ADD_ASSOC] THEN
    MATCH_MP_TAC NS_TAVG_DERIV THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&1 <= a /\ &0 <= b ==> &1 <= a + b`) THEN
    ASM_REWRITE_TAC[REAL_POS];
    X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(X_CHOOSE_TAC `M:real` o SPEC `n:num`) THEN
    EXISTS_TAC `M / (a + &n)` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_TAVG_BOUND THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&1 <= a /\ &0 <= b ==> &1 <= a + b`) THEN
      ASM_REWRITE_TAC[REAL_POS];
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `{s:real | &0 <= s}` THEN
      ASM_REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_MESON_TAC[]]]);;

(* The explicit exterior swirl field. *)
let NS_FL_SWIRL_EXT = prove
 (`!h (H:real->real) (z:real^(3,1)finite_sum).
     &0 < ns_rr2 z
     ==> ns_swirl (ns_heat_swirl h H (sqrt(ns_rr2 z)) (&1 - drop(sndcart z))) (fstcart z) =
         (ns_rr2 z rpow (--(&1 + h)) * H((&1 - drop(sndcart z)) / ns_rr2 z)) %
         vector[--(fstcart z$2); fstcart z$1; &0]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_swirl; ns_heat_swirl; GSYM ns_rr2] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
  ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE; RPOW_RPOW] THEN
  MATCH_MP_TAC(REAL_FIELD `~(c = &0) /\ a = d * c ==> (a * b) / c = d * b`) THEN
  ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_NZ; GSYM RPOW_ADD] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* The explicit exterior pressure integral. *)
let NS_FL_PRESSURE_EXT = prove
 (`!h (H:real->real) M (z:real^(3,1)finite_sum).
     &0 < h /\ &0 < ns_rr2 z /\ drop(sndcart z) < &1 /\
     H real_continuous_on {w | &0 <= w} /\ (!w. &0 < w ==> H real_continuous (atreal w)) /\
     (!w. &0 <= w ==> abs(H w) <= M) /\
     (!rho0. sqrt(ns_rr2 z) <= rho0
             ==> (\rho. ns_heat_swirl h H rho (&1 - drop(sndcart z)) pow 2 / rho)
                 real_integrable_on {rho | rho0 <= rho})
     ==> real_integral {rho | sqrt(ns_rr2 z) <= rho}
           (\rho. ns_heat_swirl h H rho (&1 - drop(sndcart z)) pow 2 / rho) =
         inv(&2) * ns_rr2 z rpow (--(&1 + &2 * h)) *
         ns_tavg (&1 + &2 * h) (\w. H w pow 2) ((&1 - drop(sndcart z)) / ns_rr2 z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&1 + &2 * h`; `H:real->real`; `M:real`; `&1 - drop(sndcart(z:real^(3,1)finite_sum))`;
                 `sqrt(ns_rr2 z)`] NS_FL_PRESSURE_IDENTITY) THEN
  REWRITE_TAC[ns_heat_swirl] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT] THEN
    REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ns_heat_swirl]) THEN REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
  ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE; RPOW_RPOW] THEN
  SUBGOAL_THEN `&1 / &2 * --(&2 * (&1 + &2 * h)) = --(&1 + &2 * h)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; REFL_TAC]);;

(* Facts of ns_local_field used below. *)
let NS_FL_LF_BASIC = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
     ==> &0 < h /\ h < &1 / &2 /\ &0 < qstar /\ &0 < Xext /\
         (!n x. &0 <= x
                ==> (Hd n has_real_derivative Hd (SUC n) x) (atreal x within {s | &0 <= s})) /\
         (!n. ?M. !x. &0 <= x ==> abs(Hd n x) <= M)`,
  REWRITE_TAC[ns_local_field] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let NS_FL_LF_EXT = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p z.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p /\
     z IN ns_local_domain h qstar /\ Xext <= ns_XX h z
     ==> A z = vec 0 /\
         Bth z = ns_swirl (ns_heat_swirl h (Hd 0) (sqrt(ns_rr2 z)) (&1 - drop(sndcart z)))
                          (fstcart z) /\
         (\rho. ns_heat_swirl h (Hd 0) rho (&1 - drop(sndcart z)) pow 2 / rho)
           real_integrable_on {rho | sqrt(ns_rr2 z) <= rho} /\
         p z = lift(--(real_integral {rho | sqrt(ns_rr2 z) <= rho}
                         (\rho. ns_heat_swirl h (Hd 0) rho (&1 - drop(sndcart z)) pow 2 / rho)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_local_field] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

let NS_FL_EXT_INTEGRABLE = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p (z:real^(3,1)finite_sum) rho0.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p /\
     z IN ns_local_domain h qstar /\ Xext <= ns_XX h z /\ sqrt(ns_rr2 z) <= rho0
     ==> (\rho. ns_heat_swirl h (Hd 0) rho (&1 - drop(sndcart z)) pow 2 / rho)
         real_integrable_on {rho | rho0 <= rho}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_FL_LF_BASIC) THEN
  ABBREV_TAC `z' = pastecart (vector[rho0; &0; &0]:real^3) (sndcart(z:real^(3,1)finite_sum))` THEN
  SUBGOAL_THEN `drop(sndcart(z':real^(3,1)finite_sum)) = drop(sndcart(z:real^(3,1)finite_sum)) /\
                ns_rr2 z' = rho0 pow 2 /\ fstcart z'$3 = &0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z'" THEN
    REWRITE_TAC[ns_rr2; SNDCART_PASTECART; FSTCART_PASTECART; VECTOR_3] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= rho0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt(ns_rr2 z)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SQRT_POS_LE THEN
    REWRITE_TAC[ns_rr2] THEN MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_local_domain; IN_ELIM_THM]) THEN
  SUBGOAL_THEN `&0 < &1 - drop(sndcart(z:real^(3,1)finite_sum))` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_qq h z' = &1 - drop(sndcart(z:real^(3,1)finite_sum))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_qq] THEN MATCH_MP_TAC NS_Q_ZERO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 - drop(sndcart(z:real^(3,1)finite_sum)) <= ns_qq h z` ASSUME_TAC THENL
   [REWRITE_TAC[ns_qq] THEN MP_TAC(ISPECL [`h:real`; `fstcart(z:real^(3,1)finite_sum)$3`;
                        `&1 - drop(sndcart(z:real^(3,1)finite_sum))`] NS_Q_LOWER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_rr2 z /\ ns_rr2 z <= rho0 pow 2` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= ns_rr2 z` ASSUME_TAC THENL
     [REWRITE_TAC[ns_rr2] THEN MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP SQRT_POW_2 th)]) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[SQRT_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `qstar:real`; `Xa:real`; `Xext:real`; `Xin:real`; `e0:real`;
                 `Hd:num->real->real`; `A:real^(3,1)finite_sum->real^3`;
                 `Bth:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                 `z':real^(3,1)finite_sum`] NS_FL_LF_EXT) THEN
  ASM_REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[POW_2_SQRT] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `Xext <= ns_XX h z` THEN ASM_REWRITE_TAC[ns_XX] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    SIMP_TAC[]]);;

(* The Leibniz sequence of Hd times Hd, and its averages. *)
let NS_FL_HD_SQ_SEQ = prove
 (`!(Hd:num->real->real).
     (!n x. &0 <= x
            ==> (Hd n has_real_derivative Hd (SUC n) x) (atreal x within {s | &0 <= s})) /\
     (!n. ?M. !x. &0 <= x ==> abs(Hd n x) <= M)
     ==> (!n x. &0 <= x
                ==> ((\x. sum(0..n) (\k. &(binom(n,k)) * Hd k x * Hd (n - k) x))
                     has_real_derivative
                     (\x. sum(0..SUC n) (\k. &(binom(SUC n,k)) * Hd k x * Hd (SUC n - k) x)) x)
                    (atreal x within {s | &0 <= s})) /\
         (!n. ?M. !x. &0 <= x
                      ==> abs((\x. sum(0..n) (\k. &(binom(n,k)) * Hd k x * Hd (n - k) x)) x)
                          <= M) /\
         (\x. sum(0..0) (\k. &(binom(0,k)) * Hd k x * Hd (0 - k) x)) = (\w. Hd 0 w pow 2)`,
  GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`Hd:num->real->real`; `Hd:num->real->real`; `{s:real | &0 <= s}`]
                  NS_FL_LEIBNIZ_SEQ) THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    MP_TAC(ISPECL [`Hd:num->real->real`; `Hd:num->real->real`; `{s:real | &0 <= s}`]
                  NS_FL_LEIBNIZ_BOUND) THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    REWRITE_TAC[FUN_EQ_THM; SUM_SING_NUMSEG; binom; SUB_0] THEN REAL_ARITH_TAC]);;

let NS_FL_EXT_FIELDS_BDD = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p (U:real^(3,1)finite_sum->bool) C.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p /\
     open U /\ compact C /\ U SUBSET C /\ (!z. z IN C ==> &0 < ns_rr2 z) /\
     (!z. z IN U ==> z IN ns_local_domain h qstar /\ Xext <= ns_XX h z)
     ==> ns_bdd U A /\ ns_bdd U Bth /\ ns_bdd U p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_FL_LF_BASIC) THEN
  SUBGOAL_THEN `!z:real^(3,1)finite_sum. z IN U ==> drop(sndcart z) < &1 /\ &0 < ns_rr2 z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
      ASM_SIMP_TAC[ns_local_domain; IN_ELIM_THM];
      ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `C SUBSET {z:real^(3,1)finite_sum | &0 < ns_rr2 z}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. ns_bdd U (\z:real^(3,1)finite_sum. lift(ns_rr2 z rpow c))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_BDD_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`;
                          `C:real^(3,1)finite_sum->bool`] THEN
    ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_FL_RR2_RPOW_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bdd U (\z:real^(3,1)finite_sum. lift((&1 - drop(sndcart z)) / ns_rr2 z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_BDD_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`;
                          `C:real^(3,1)finite_sum->bool`] THEN
    ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_FL_TAU_RR2_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bdd U (\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_BDD_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`(:real^(3,1)finite_sum)`; `C:real^(3,1)finite_sum->bool`] THEN
    ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_FL_AZI_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^(3,1)finite_sum. x IN U
        ==> drop(lift((&1 - drop(sndcart x)) / ns_rr2 x)) IN {s | &0 < s}`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_DROP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_SUB_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_open {s:real | &0 < s}` ASSUME_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[real_gt] REAL_OPEN_HALFSPACE_GT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* A vanishes *)
    MATCH_MP_TAC NS_BDD_EQ THEN EXISTS_TAC `\z:real^(3,1)finite_sum. vec 0:real^3` THEN
    ASM_REWRITE_TAC[NS_BDD_CONST] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`h:real`; `qstar:real`; `Xa:real`; `Xext:real`; `Xin:real`; `e0:real`;
                   `Hd:num->real->real`; `A:real^(3,1)finite_sum->real^3`;
                   `Bth:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                   `z:real^(3,1)finite_sum`] NS_FL_LF_EXT) THEN
    ASM_SIMP_TAC[];
    (* Bth: the swirl of the heat profile *)
    SUBGOAL_THEN `ns_bdd U (\x:real^(3,1)finite_sum.
                     lift((Hd:num->real->real) 0
                            (drop(lift((&1 - drop(sndcart x)) / ns_rr2 x)))))`
    MP_TAC THENL
     [MATCH_MP_TAC NS_BDD_COMPOSE_REAL THEN EXISTS_TAC `{s:real | &0 < s}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_FL_DSEQ_INTERIOR) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC] THEN
    MATCH_MP_TAC NS_BDD_EQ THEN
    EXISTS_TAC `\z:real^(3,1)finite_sum.
                  drop(lift(ns_rr2 z rpow --(&1 + h))) %
                  (drop(lift((Hd:num->real->real) 0 ((&1 - drop(sndcart z)) / ns_rr2 z))) %
                   vector[--(fstcart z$2); fstcart z$1; &0]:real^3)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:real`; `qstar:real`; `Xa:real`; `Xext:real`; `Xin:real`; `e0:real`;
                     `Hd:num->real->real`; `A:real^(3,1)finite_sum->real^3`;
                     `Bth:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                     `z:real^(3,1)finite_sum`] NS_FL_LF_EXT) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      ASM_SIMP_TAC[NS_FL_SWIRL_EXT; LIFT_DROP; VECTOR_MUL_ASSOC];
      MATCH_MP_TAC NS_BDD_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_BDD_MUL THEN ASM_REWRITE_TAC[]];
    (* p: the pressure integral *)
    ALL_TAC] THEN
  MP_TAC(ISPEC `Hd:num->real->real` NS_FL_HD_SQ_SEQ) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&1 + &2 * h`;
                 `\n x. sum(0..n) (\k. &(binom(n,k)) * (Hd:num->real->real) k x * Hd (n - k) x)`]
                NS_FL_TAVG_SEQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ns_bdd U (\x:real^(3,1)finite_sum.
      lift((\k. ns_tavg ((&1 + &2 * h) + &k)
                  ((\n x. sum(0..n) (\k. &(binom(n,k)) * (Hd:num->real->real) k x *
                                                Hd (n - k) x)) k)) 0
             (drop(lift((&1 - drop(sndcart x)) / ns_rr2 x)))))`
  MP_TAC THENL
   [MATCH_MP_TAC NS_BDD_COMPOSE_REAL THEN EXISTS_TAC `{s:real | &0 < s}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; LIFT_DROP] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_BDD_EQ THEN
  EXISTS_TAC `\z:real^(3,1)finite_sum.
                --(inv(&2)) %
                (drop(lift(ns_rr2 z rpow --(&1 + &2 * h))) %
                 lift(ns_tavg (&1 + &2 * h) (\w. (Hd:num->real->real) 0 w pow 2)
                              ((&1 - drop(sndcart z)) / ns_rr2 z)))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `qstar:real`; `Xa:real`; `Xext:real`; `Xin:real`; `e0:real`;
                   `Hd:num->real->real`; `A:real^(3,1)finite_sum->real^3`;
                   `Bth:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                   `z:real^(3,1)finite_sum`] NS_FL_LF_EXT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_FL_DSEQ_INTERIOR) THEN
    X_CHOOSE_TAC `M0:real`
      (SPEC `0` (ASSUME `!n. ?M. !x. &0 <= x ==> abs((Hd:num->real->real) n x) <= M`)) THEN
    MP_TAC(ISPECL [`h:real`; `(Hd:num->real->real) 0`; `M0:real`; `z:real^(3,1)finite_sum`]
                  NS_FL_PRESSURE_EXT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN X_GEN_TAC `rho0:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_FL_EXT_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC [`qstar:real`; `Xa:real`; `Xext:real`; `Xin:real`; `e0:real`;
                            `A:real^(3,1)finite_sum->real^3`;
                            `Bth:real^(3,1)finite_sum->real^3`;
                            `p:real^(3,1)finite_sum->real^1`] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL; LIFT_NEG; VECTOR_MUL_LNEG] THEN
    AP_TERM_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC];
    MATCH_MP_TAC NS_BDD_CMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_BDD_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 7. Local bounds for the derivatives of the localized force near     *)
(* t = 1: the q-scale estimates, the force on open sets of the local domain *)
(* where the local fields have bounded iterated partials, and the three     *)
(* cases of the paper (endpoint bounds for z /= 0, heat exterior for z = 0  *)
(* and r > 0, flatness of the residual at the origin).                      *)
(* ------------------------------------------------------------------------- *)

let NS_FL_RPOW_SMALL = prove
 (`!h Q x. &0 < h /\ h < &1 / &2 /\ &0 < Q /\
           abs x <= Q rpow (&1 / &2 - h) / sqrt(&2)
           ==> (sqrt(&2) * abs x) rpow (&2 / (&1 - &2 * h)) <= Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Q = (Q rpow (&1 / &2 - h)) rpow (&2 / (&1 - &2 * h))`
  (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THENL
   [ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `(&1 / &2 - h) * &2 / (&1 - &2 * h) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC(REAL_FIELD `~(&1 - &2 * h = &0) ==> (&1 / &2 - h) * &2 / (&1 - &2 * h) = &1`) THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[RPOW_POW; REAL_POW_1]];
    ALL_TAC] THEN
  MATCH_MP_TAC RPOW_LE2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC SQRT_POS_LE THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < sqrt(&2)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `abs x <= Q rpow (&1 / &2 - h) / sqrt(&2)` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]);;

let NS_FL_RPOW_SMALL_POS = prove
 (`!h Q. &0 < h /\ h < &1 / &2 /\ &0 < Q ==> &0 < Q rpow (&1 / &2 - h) / sqrt(&2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC);;

let NS_FL_QQ_BOUNDS = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> &1 - drop(sndcart z) <= ns_qq h z /\
         abs(fstcart z$3) rpow (&2 / (&1 - &2 * h)) <= ns_qq h z /\
         ns_qq h z <= &2 * (&1 - drop(sndcart z)) +
                      (sqrt(&2) * abs(fstcart z$3)) rpow (&2 / (&1 - &2 * h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_qq] THEN
  MP_TAC(ISPECL [`h:real`; `fstcart(z:real^(3,1)finite_sum)$3`;
                 `&1 - drop(sndcart(z:real^(3,1)finite_sum))`] NS_Q_LOWER) THEN
  MP_TAC(ISPECL [`h:real`; `fstcart(z:real^(3,1)finite_sum)$3`;
                 `&1 - drop(sndcart(z:real^(3,1)finite_sum))`] NS_Q_UPPER) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN SIMP_TAC[]);;

let NS_FL_RESIDUAL_LOCAL = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) u' p' s z.
      open s /\ z IN s /\ (!y. y IN s ==> u y = u' y /\ p y = p' y)
      ==> ns_residual nu u p z = ns_residual nu u' p' z`,
  MESON_TAC[NS_RESIDUAL_LOCAL]);;

(* The localized force on an open set of the local domain where A, Bth, p   *)
(* have bounded iterated partials.                                           *)
let NS_FL_FORCE_BDD_LOCAL = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p (U:real^(3,1)finite_sum->bool).
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p /\
     open U /\ bounded U /\ U SUBSET ns_local_domain h qstar /\
     ns_bdd U A /\ ns_bdd U Bth /\ ns_bdd U p
     ==> ns_bdd U (ns_loc_force h qstar A Bth p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_FL_LF_BASIC) THEN
  SUBGOAL_THEN `ns_bdd U (\z:real^(3,1)finite_sum. lift(ns_loc_cutoff h qstar z))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_BDD_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`(:real^(3,1)finite_sum)`; `closure(U:real^(3,1)finite_sum->bool)`] THEN
    ASM_SIMP_TAC[OPEN_UNIV; COMPACT_CLOSURE; CLOSURE_SUBSET; SUBSET_UNIV; NS_LOC_CUTOFF_SMOOTH];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_BDD_EQ THEN
  EXISTS_TAC `ns_residual (&1)
                (\z. ns_curl (\y. drop(lift(ns_loc_cutoff h qstar y)) % A y) z +
                     drop(lift(ns_loc_cutoff h qstar z)) % Bth z)
                (\z. drop(lift(ns_loc_cutoff h qstar z)) % (p:real^(3,1)finite_sum->real^1) z)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[LIFT_DROP; NS_LOC_FORCE_ALT] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_FL_RESIDUAL_LOCAL THEN
    EXISTS_TAC `U:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:real^(3,1)finite_sum) IN ns_local_domain h qstar` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ns_loc_velocity; ns_loc_pressure];
    MATCH_MP_TAC NS_BDD_RESIDUAL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_BDD_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_BDD_CURL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC NS_BDD_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_BDD_MUL THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC NS_BDD_MUL THEN ASM_REWRITE_TAC[]]]);;

let NS_FL_LF_CLAUSE = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
     ==> smooth_map_on (ns_local_domain h qstar) A /\
         smooth_map_on (ns_local_domain h qstar) Bth /\
         smooth_map_on (ns_local_domain h qstar) p /\
         (!K0 c c' l.
            compact K0 /\ &0 < c /\ c <= c' /\ c' < qstar /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?M. !z. z IN ns_local_domain h qstar /\ fstcart z IN K0 /\
                        c <= ns_qq h z /\ ns_qq h z <= c'
                        ==> norm(iterated_partial l A z) <= M /\
                            norm(iterated_partial l Bth z) <= M /\
                            norm(iterated_partial l p z) <= M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_local_field] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let NS_FL_BDD_FROM_CLAUSE = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p (U:real^(3,1)finite_sum->bool) K0 c c'.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p /\
     U SUBSET ns_local_domain h qstar /\ compact K0 /\
     &0 < c /\ c <= c' /\ c' < qstar /\
     (!z. z IN U ==> fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c')
     ==> ns_bdd U A /\ ns_bdd U Bth /\ ns_bdd U p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_FL_LF_CLAUSE) THEN
  SUBGOAL_THEN
   `!l. ALL (\i. 1 <= i /\ i <= dimindex(:(3,1)finite_sum)) l
        ==> ?M. !z. z IN (U:real^(3,1)finite_sum->bool)
                    ==> norm(iterated_partial l (A:real^(3,1)finite_sum->real^3) z) <= M /\
                        norm(iterated_partial l (Bth:real^(3,1)finite_sum->real^3) z) <= M /\
                        norm(iterated_partial l (p:real^(3,1)finite_sum->real^1) z) <= M`
  ASSUME_TAC THENL
   [REWRITE_TAC[NS_FL_DIMINDEX_ST] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`K0:real^3->bool`; `c:real`; `c':real`; `l:num list`]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:real` THEN
    DISCH_TAC THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[ns_bdd; ns_bdd_upto] THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
  (CONJ_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_SUBSET]; ALL_TAC]) THEN
  X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

(* The neighbourhoods ball(x0,r) x (1-d,1) of the terminal slice.           *)
let NS_FL_NBHD_OPEN = prove
 (`!(x0:real^3) r d.
     open {z:real^(3,1)finite_sum | dist(fstcart z,x0) < r /\
                                    &1 - d < drop(sndcart z) /\ drop(sndcart z) < &1}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{z:real^(3,1)finite_sum | dist(fstcart z,x0) < r /\
                              &1 - d < drop(sndcart z) /\ drop(sndcart z) < &1} =
    {z | fstcart z IN ball(x0,r)} INTER {z | &1 - d < drop(sndcart z)} INTER
    {z | drop(sndcart z) < &1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_BALL] THEN MESON_TAC[DIST_SYM];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  REWRITE_TAC[NS_OPEN_TIME_GT; NS_TIME_LT_OPEN] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[OPEN_BALL] THEN GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
  REWRITE_TAC[LINEAR_FSTCART]);;

let NS_FL_NBHD_COMPACT = prove
 (`!(x0:real^3) r d.
     {z:real^(3,1)finite_sum | dist(fstcart z,x0) < r /\
                               &1 - d < drop(sndcart z) /\ drop(sndcart z) < &1}
     SUBSET (cball(x0,r) PCROSS interval[lift(&1 - d),lift(&1)]) /\
     compact (cball(x0,r) PCROSS interval[lift(&1 - d),lift(&1)]) /\
     bounded {z:real^(3,1)finite_sum | dist(fstcart z,x0) < r /\
                                       &1 - d < drop(sndcart z) /\ drop(sndcart z) < &1}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{z:real^(3,1)finite_sum | dist(fstcart z,x0) < r /\
                              &1 - d < drop(sndcart z) /\ drop(sndcart z) < &1}
    SUBSET (cball(x0,r) PCROSS interval[lift(&1 - d),lift(&1)]) /\
    compact (cball(x0,r) PCROSS interval[lift(&1 - d),lift(&1)])`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[COMPACT_PCROSS; COMPACT_CBALL; COMPACT_INTERVAL] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[GSYM PASTECART_FST_SND] THEN
    REWRITE_TAC[PASTECART_IN_PCROSS; IN_CBALL; IN_INTERVAL_1; LIFT_DROP] THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[BOUNDED_SUBSET; COMPACT_IMP_BOUNDED]]);;

let NS_FL_COMPONENT3_DIST = prove
 (`!(x:real^3) x0. abs(x$3 - x0$3) <= dist(x,x0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dist; GSYM VECTOR_SUB_COMPONENT; COMPONENT_LE_NORM]);;

let NS_FL_NBHD_BOUND = prove
 (`!(x0:real^3) r d (f:real^(3,1)finite_sum->real^3) l.
     ALL (\i. 1 <= i /\ i <= 4) l /\
     ns_bdd {z:real^(3,1)finite_sum | dist(fstcart z,x0) < r /\
                                      &1 - d < drop(sndcart z) /\ drop(sndcart z) < &1} f
     ==> ?M. !z. dist(fstcart z,x0) < r /\ &1 - d < drop(sndcart z) /\ drop(sndcart z) < &1
                 ==> norm(iterated_partial l f z) <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | dist(fstcart z,x0) < r /\
                                           &1 - d < drop(sndcart z) /\ drop(sndcart z) < &1}`;
                 `f:real^(3,1)finite_sum->real^3`; `l:num list`] NS_BDD_BOUND) THEN
  ASM_REWRITE_TAC[NS_FL_DIMINDEX_ST; IN_ELIM_THM]);;

let NS_FL_Z0_POS = prove
 (`!h qstar. &0 < h /\ h < &1 / &2 /\ &0 < qstar ==> &0 < ns_loc_z0 h qstar`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_loc_z0] THEN MATCH_MP_TAC NS_FL_RPOW_SMALL_POS THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_FL_QQ_SMALL = prove
 (`!h qstar (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\
     &1 - qstar / &16 < drop(sndcart z) /\ drop(sndcart z) < &1 /\
     abs(fstcart z$3) <= ns_loc_z0 h qstar
     ==> ns_qq h z <= qstar / &4 /\ z IN ns_local_domain h qstar`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_FL_QQ_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `qstar / &8`; `fstcart(z:real^(3,1)finite_sum)$3`] NS_FL_RPOW_SMALL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ns_loc_z0] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `ns_qq h z <= qstar / &4` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC);;

let NS_FL_CASE_Z_NONZERO = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p (x0:real^3) l.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p /\
     x0 IN ns_loc_support h qstar /\ ~(x0$3 = &0) /\ ALL (\i. 1 <= i /\ i <= 4) l
     ==> ?r d M. &0 < r /\ &0 < d /\
                 !z. dist(fstcart z,x0) < r /\ &1 - d < drop(sndcart z) /\
                     drop(sndcart z) < &1
                     ==> norm(iterated_partial l (ns_loc_force h qstar A Bth p) z) <= M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_FL_LF_BASIC) THEN
  SUBGOAL_THEN `&0 < ns_loc_z0 h qstar` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_FL_Z0_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs((x0:real^3)$3) < &3 / &4 * ns_loc_z0 h qstar` ASSUME_TAC THENL
   [UNDISCH_TAC `(x0:real^3) IN ns_loc_support h qstar` THEN
    REWRITE_TAC[ns_loc_support; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&3 / &4 * ns_loc_z0 h qstar = abs(&3 / &4 * ns_loc_z0 h qstar)`
    SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_LT_SQUARE_ABS] THEN
    SUBGOAL_THEN `&0 < ns_loc_z0 h qstar pow 2` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    UNDISCH_TAC `(x0:real^3)$3 pow 2 <= ns_loc_z0 h qstar pow 2 / &2` THEN
    REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abs((x0:real^3)$3)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `r = min (abs((x0:real^3)$3) / &2) (ns_loc_z0 h qstar / &4)` THEN
  SUBGOAL_THEN `&0 < r /\ r <= abs((x0:real^3)$3) / &2 /\ r <= ns_loc_z0 h qstar / &4`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `U = {z:real^(3,1)finite_sum | dist(fstcart z,x0) < r /\
                                            &1 - qstar / &16 < drop(sndcart z) /\
                                            drop(sndcart z) < &1}` THEN
  SUBGOAL_THEN
   `!z:real^(3,1)finite_sum.
      z IN U ==> z IN ns_local_domain h qstar /\ fstcart z IN cball(x0,r) /\
                 min ((abs((x0:real^3)$3) / &2) rpow (&2 / (&1 - &2 * h))) (qstar / &4)
                 <= ns_qq h z /\ ns_qq h z <= qstar / &4`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real^(3,1)finite_sum` THEN EXPAND_TAC "U" THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CBALL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`fstcart(z:real^(3,1)finite_sum)`; `x0:real^3`] NS_FL_COMPONENT3_DIST) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `abs(fstcart(z:real^(3,1)finite_sum)$3) <= ns_loc_z0 h qstar /\
                  abs((x0:real^3)$3) / &2 <= abs(fstcart(z:real^(3,1)finite_sum)$3)`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `qstar:real`; `z:real^(3,1)finite_sum`] NS_FL_QQ_SMALL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= q ==> min a b <= q`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(fstcart(z:real^(3,1)finite_sum)$3) rpow (&2 / (&1 - &2 * h))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
      MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_FL_QQ_BOUNDS) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `open (U:real^(3,1)finite_sum->bool) /\ bounded U` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[NS_FL_NBHD_OPEN; NS_FL_NBHD_COMPACT]; ALL_TAC] THEN
  SUBGOAL_THEN `(U:real^(3,1)finite_sum->bool) SUBSET ns_local_domain h qstar` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < min ((abs((x0:real^3)$3) / &2) rpow (&2 / (&1 - &2 * h))) (qstar / &4)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bdd U (A:real^(3,1)finite_sum->real^3) /\
                ns_bdd U (Bth:real^(3,1)finite_sum->real^3) /\
                ns_bdd U (p:real^(3,1)finite_sum->real^1)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_FL_BDD_FROM_CLAUSE THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `qstar:real`; `Xa:real`; `Xext:real`; `Xin:real`; `e0:real`;
      `Hd:num->real->real`; `cball(x0:real^3,r)`;
      `min ((abs((x0:real^3)$3) / &2) rpow (&2 / (&1 - &2 * h))) (qstar / &4)`;
      `qstar / &4`] THEN
    ASM_SIMP_TAC[COMPACT_CBALL; REAL_ARITH `min (a:real) b <= b`;
                 REAL_ARITH `&0 < q ==> q / &4 < q`];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bdd U (ns_loc_force h qstar A Bth p)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_FL_FORCE_BDD_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xext:real`; `Xin:real`; `e0:real`; `Hd:num->real->real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`x0:real^3`; `r:real`; `qstar / &16`;
                 `ns_loc_force h qstar A Bth p`; `l:num list`] NS_FL_NBHD_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  MAP_EVERY EXISTS_TAC [`r:real`; `qstar / &16`; `M:real`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_FL_RR2_LOWER = prove
 (`!(x:real^3) x0.
     x0$1 pow 2 + x0$2 pow 2 <= &2 * (x$1 pow 2 + x$2 pow 2) + &2 * dist(x,x0) pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dist; NORM_POW_2; DOT_3; VECTOR_SUB_COMPONENT] THEN
  MP_TAC(SPEC `&2 * (x:real^3)$1 - (x0:real^3)$1` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `&2 * (x:real^3)$2 - (x0:real^3)$2` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `(x:real^3)$3 - (x0:real^3)$3` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

let NS_FL_CASE_EXTERIOR = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p (x0:real^3) l.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p /\
     x0$3 = &0 /\ &0 < x0$1 pow 2 + x0$2 pow 2 /\ ALL (\i. 1 <= i /\ i <= 4) l
     ==> ?r d M. &0 < r /\ &0 < d /\
                 !z. dist(fstcart z,x0) < r /\ &1 - d < drop(sndcart z) /\
                     drop(sndcart z) < &1
                     ==> norm(iterated_partial l (ns_loc_force h qstar A Bth p) z) <= M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_FL_LF_BASIC) THEN
  ABBREV_TAC `R0 = (x0:real^3)$1 pow 2 + x0$2 pow 2` THEN
  ABBREV_TAC `Q = min (R0 / (&8 * Xext)) (qstar / &2)` THEN
  SUBGOAL_THEN `&0 < Q /\ Q <= R0 / (&8 * Xext) /\ Q <= qstar / &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `r = min (sqrt R0 / &2) ((Q / &2) rpow (&1 / &2 - h) / sqrt(&2))` THEN
  SUBGOAL_THEN `&0 < r /\ r <= sqrt R0 / &2 /\ r <= (Q / &2) rpow (&1 / &2 - h) / sqrt(&2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[SQRT_POS_LT] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_FL_RPOW_SMALL_POS THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `r pow 2 <= R0 / &4` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(sqrt R0 / &2) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_POW_DIV; SQRT_POW_2; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `C = cball(x0:real^3,r) PCROSS interval[lift(&1 - Q / &4),lift(&1)]` THEN
  ABBREV_TAC `U = {z:real^(3,1)finite_sum | dist(fstcart z,x0) < r /\
                                            &1 - Q / &4 < drop(sndcart z) /\
                                            drop(sndcart z) < &1}` THEN
  SUBGOAL_THEN `open (U:real^(3,1)finite_sum->bool) /\ bounded U /\ U SUBSET C /\
                compact (C:real^(3,1)finite_sum->bool)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U"; "C"] THEN REWRITE_TAC[NS_FL_NBHD_OPEN; NS_FL_NBHD_COMPACT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:real^(3,1)finite_sum. z IN C ==> R0 / &4 <= ns_rr2 z` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS; IN_CBALL] THEN
    REWRITE_TAC[ns_rr2; FSTCART_PASTECART] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`x:real^3`; `x0:real^3`] NS_FL_RR2_LOWER) THEN
    SUBGOAL_THEN `dist(x:real^3,x0) pow 2 <= r pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[DIST_POS_LE] THEN
      ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:real^(3,1)finite_sum.
                  z IN U ==> z IN ns_local_domain h qstar /\ Xext <= ns_XX h z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    SUBGOAL_THEN `R0 / &4 <= ns_rr2 z` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    UNDISCH_TAC `(z:real^(3,1)finite_sum) IN U` THEN EXPAND_TAC "U" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`fstcart(z:real^(3,1)finite_sum)`; `x0:real^3`] NS_FL_COMPONENT3_DIST) THEN
    ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_FL_QQ_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Q / &2`; `fstcart(z:real^(3,1)finite_sum)$3`] NS_FL_RPOW_SMALL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `ns_qq h z < Q /\ &0 < ns_qq h z` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM; ns_XX] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < q ==> &0 < &2 * q`] THEN
    SUBGOAL_THEN `ns_qq h z * (&8 * Xext) <= R0` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Q * (&8 * Xext)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `Q <= R0 / (&8 * Xext)` THEN
        ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < x ==> &0 < &8 * x`]];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `qstar:real`; `Xa:real`; `Xext:real`; `Xin:real`; `e0:real`;
                 `Hd:num->real->real`; `A:real^(3,1)finite_sum->real^3`;
                 `Bth:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                 `U:real^(3,1)finite_sum->bool`; `C:real^(3,1)finite_sum->bool`]
                NS_FL_EXT_FIELDS_BDD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `!a b. &0 < a /\ a <= b ==> &0 < b`) THEN
    EXISTS_TAC `R0 / &4` THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `ns_bdd U (ns_loc_force h qstar A Bth p)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_FL_FORCE_BDD_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xext:real`; `Xin:real`; `e0:real`; `Hd:num->real->real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`x0:real^3`; `r:real`; `Q / &4`;
                 `ns_loc_force h qstar A Bth p`; `l:num list`] NS_FL_NBHD_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  MAP_EVERY EXISTS_TAC [`r:real`; `Q / &4`; `M:real`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* The origin: the force is the local residual, which is flat.              *)
let NS_FL_LF_EXT_RES = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p z.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p /\
     z IN ns_local_domain h qstar /\ Xext <= ns_XX h z
     ==> ns_residual (&1) (\z. ns_curl A z + Bth z) p z = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_local_field] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

let NS_FL_LF_FLAT = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
     ==> !l N X1.
           ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?C q1. &0 < q1 /\
                      !z. z IN ns_local_domain h qstar /\ ns_XX h z <= X1 /\ ns_qq h z <= q1
                          ==> norm(iterated_partial l
                                     (\z. ns_residual (&1) (\z. ns_curl A z + Bth z) p z) z)
                              <= C * ns_qq h z pow N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_local_field] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_FL_OPEN_EXT_REGION = prove
 (`!h qstar Xext.
     &0 < h /\ h < &1 / &2
     ==> open {z:real^(3,1)finite_sum | z IN ns_local_domain h qstar /\ Xext < ns_XX h z}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_local_domain h qstar`; `\z:real^(3,1)finite_sum. lift(ns_XX h z)`;
                 `Xext:real`] NS_LOC_OPEN_GT) THEN
  ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[ns_XX] THEN
    MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                   `\z:real^(3,1)finite_sum. lift(ns_rr2 z)`;
                   `\z:real^(3,1)finite_sum. lift(&2 * ns_qq h z)`] SMOOTH_MAP_ON_LIFT_DIV) THEN
    REWRITE_TAC[LIFT_DROP; NS_TIME_LT_OPEN; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
      REWRITE_TAC[SUBSET_UNIV; NS_FL_RR2_SMOOTH];
      MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`; `&2`;
                     `\z:real^(3,1)finite_sum. lift(ns_qq h z)`] SMOOTH_MAP_ON_LIFT_CMUL) THEN
      ASM_SIMP_TAC[NS_TIME_LT_OPEN; NS_QQ_SMOOTH; LIFT_DROP];
      X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_FL_QQ_BOUNDS) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[SUBSET; ns_local_domain; IN_ELIM_THM] THEN SIMP_TAC[]]);;

let NS_FL_CASE_ORIGIN = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p l.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p /\ ALL (\i. 1 <= i /\ i <= 4) l
     ==> ?r d M. &0 < r /\ &0 < d /\
                 !z. dist(fstcart z,vec 0) < r /\ &1 - d < drop(sndcart z) /\
                     drop(sndcart z) < &1
                     ==> norm(iterated_partial l (ns_loc_force h qstar A Bth p) z) <= M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_FL_LF_BASIC) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`l:num list`; `0`; `Xext:real`] o MATCH_MP NS_FL_LF_FLAT) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `q1:real` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_LOC_AGREE) THEN
  SUBGOAL_THEN `&0 < ns_loc_z0 h qstar /\ &0 < ns_loc_tau0 qstar` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_FL_Z0_POS; ns_loc_tau0; REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `r = min (&1 / &2)
                      (min (ns_loc_z0 h qstar / &2) ((q1 / &2) rpow (&1 / &2 - h) / sqrt(&2)))` THEN
  SUBGOAL_THEN `&0 < r /\ r <= &1 / &2 /\ r <= ns_loc_z0 h qstar / &2 /\
                r <= (q1 / &2) rpow (&1 / &2 - h) / sqrt(&2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN
    REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_FL_RPOW_SMALL_POS THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `d = min (ns_loc_tau0 qstar / &2) (q1 / &4)` THEN
  SUBGOAL_THEN `&0 < d /\ d <= ns_loc_tau0 qstar / &2 /\ d <= q1 / &4` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`r:real`; `d:real`; `abs C`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN REWRITE_TAC[DIST_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN `norm(fstcart(z:real^(3,1)finite_sum)) pow 2 < r pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `r pow 2 <= &1 / &4 /\ r pow 2 <= ns_loc_z0 h qstar pow 2 / &4`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &2) pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(ns_loc_z0 h qstar / &2) pow 2` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_POW_DIV] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 - ns_loc_tau0 qstar / &2 < drop(sndcart(z:real^(3,1)finite_sum)) /\
    drop(sndcart z) < &1 /\
    fstcart z$1 pow 2 + fstcart z$2 pow 2 < &1 / &4 /\
    fstcart z$3 pow 2 < ns_loc_z0 h qstar pow 2 / &4`
  ASSUME_TAC THENL
   [UNDISCH_TAC `norm(fstcart(z:real^(3,1)finite_sum)) pow 2 < r pow 2` THEN
    REWRITE_TAC[NORM_POW_2; DOT_3] THEN
    MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$1` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$2` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$3` REAL_LE_POW_2) THEN
    REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN ns_local_domain h qstar` ASSUME_TAC THENL
   [UNDISCH_TAC `{z:real^(3,1)finite_sum | &1 - ns_loc_tau0 qstar / &2 < drop(sndcart z) /\
                                            drop(sndcart z) < &1 /\
                                            fstcart z$1 pow 2 + fstcart z$2 pow 2 < &1 / &4 /\
                                            fstcart z$3 pow 2 < ns_loc_z0 h qstar pow 2 / &4}
                 SUBSET ns_local_domain h qstar` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial l (ns_loc_force h qstar A Bth p) z =
    iterated_partial l (\z. ns_residual (&1) (\z. ns_curl A z + Bth z) p z) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_FL_ITERATED_PARTIAL_LOCAL THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | &1 - ns_loc_tau0 qstar / &2 < drop(sndcart z) /\
                                         drop(sndcart z) < &1 /\
                                         fstcart z$1 pow 2 + fstcart z$2 pow 2 < &1 / &4 /\
                                         fstcart z$3 pow 2 < ns_loc_z0 h qstar pow 2 / &4}` THEN
    REWRITE_TAC[NS_LOC_AGREE_OPEN; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_XX h z <= Xext` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C:real` THEN
    REWRITE_TAC[REAL_ABS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_FL_QQ_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `q1 / &2`; `fstcart(z:real^(3,1)finite_sum)$3`] NS_FL_RPOW_SMALL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm(fstcart(z:real^(3,1)finite_sum))` THEN
      ASM_SIMP_TAC[COMPONENT_LE_NORM; REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC];
    MP_TAC(ISPECL [`l:num list`; `\z. ns_residual (&1) (\z. ns_curl A z + Bth z) p z`;
                   `{z:real^(3,1)finite_sum | z IN ns_local_domain h qstar /\ Xext < ns_XX h z}`]
                  ITERATED_PARTIAL_VANISH_OPEN) THEN
    ASM_SIMP_TAC[NS_FL_OPEN_EXT_REGION; IN_ELIM_THM] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_FL_LF_EXT_RES THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `qstar:real`; `Xa:real`; `Xext:real`; `Xin:real`;
                            `e0:real`; `Hd:num->real->real`] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
      ASM_REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[NORM_0; REAL_ABS_POS]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 8. Assembly: every iterated partial of the localized force is       *)
(* bounded near t = 1 (finite cover of the support, vanishing outside it),  *)
(* and therefore has a uniform limit as t tends to 1 (paper, Lemma 10.2).   *)
(* ------------------------------------------------------------------------- *)

let NS_FL_LOCAL_BOUND = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p (x0:real^3) l.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p /\
     x0 IN ns_loc_support h qstar /\ ALL (\i. 1 <= i /\ i <= 4) l
     ==> ?r d M. &0 < r /\ &0 < d /\
                 !z. dist(fstcart z,x0) < r /\ &1 - d < drop(sndcart z) /\
                     drop(sndcart z) < &1
                     ==> norm(iterated_partial l (ns_loc_force h qstar A Bth p) z) <= M`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x0:real^3 = vec 0` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC NS_FL_CASE_ORIGIN THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xext:real`; `Xin:real`; `e0:real`; `Hd:num->real->real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(x0:real^3)$3 = &0` THENL
   [MATCH_MP_TAC NS_FL_CASE_EXTERIOR THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xext:real`; `Xin:real`; `e0:real`; `Hd:num->real->real`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 <= b /\ ~(a + b = &0) ==> &0 < a + b`) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x0:real^3)$1 pow 2 = &0 /\ x0$2 pow 2 = &0` MP_TAC THENL
     [MP_TAC(SPEC `(x0:real^3)$1` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `(x0:real^3)$2` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ] THEN STRIP_TAC] THEN
    UNDISCH_TAC `~(x0:real^3 = vec 0)` THEN REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3] THEN
    ASM_REWRITE_TAC[VEC_COMPONENT];
    MATCH_MP_TAC NS_FL_CASE_Z_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xext:real`; `Xin:real`; `e0:real`; `Hd:num->real->real`] THEN
    ASM_REWRITE_TAC[]]);;

let NS_LOC_FORCE_DERIV_BOUND = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
     ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
     ==> !l. ALL (\i. 1 <= i /\ i <= 4) l
             ==> ?d M. &0 < d /\
                       !z. &1 - d < drop(sndcart z) /\ drop(sndcart z) < &1
                           ==> norm(iterated_partial l (ns_loc_force h qstar A Bth p) z) <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_loc_support h qstar`;
                 `\z. norm(iterated_partial l (ns_loc_force h qstar A Bth p) z)`]
                NS_FL_COMPACT_TIME_BOUND) THEN
  REWRITE_TAC[NS_LOC_SUPPORT_COMPACT] THEN ANTS_TAC THENL
   [X_GEN_TAC `x0:real^3` THEN DISCH_TAC THEN MATCH_MP_TAC NS_FL_LOCAL_BOUND THEN
    MAP_EVERY EXISTS_TAC [`Xa:real`; `Xext:real`; `Xin:real`; `e0:real`; `Hd:num->real->real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`d:real`; `max M (&0)`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  ASM_CASES_TAC `fstcart(z:real^(3,1)finite_sum) IN ns_loc_support h qstar` THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= M ==> x <= max M (&0)`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `ns_loc_force h qstar A Bth p`;
                 `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                                            ~(fstcart z IN ns_loc_support h qstar)}`]
                ITERATED_PARTIAL_VANISH_OPEN) THEN
  REWRITE_TAC[NS_LOC_OPEN_OUTSIDE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP NS_LOC_FORCE_VANISH) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_0] THEN REAL_ARITH_TAC]);;

let NS_LOC_FORCE_LIMITS = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
    ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
    ==> !l. ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?G:real^3->real^3.
                  !e. &0 < e
                      ==> ?d. &0 < d /\
                              !z. &1 - d < drop(sndcart z) /\ drop(sndcart z) < &1
                                  ==> norm(iterated_partial l (ns_loc_force h qstar A Bth p) z -
                                           G(fstcart z)) < e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `CONS 4 l` o MATCH_MP NS_LOC_FORCE_DERIV_BOUND) THEN
  ASM_REWRITE_TAC[ALL] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`iterated_partial l (ns_loc_force h qstar A Bth p)`; `d:real`; `M:real`]
                NS_FL_UNIFORM_TIME_LIMIT) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[NS_TIME_LT_OPEN; IN_ELIM_THM] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN REWRITE_TAC[NS_TIME_LT_OPEN] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NS_LOC_FIELDS_SMOOTH) THEN SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
    ASM_REWRITE_TAC[iterated_partial]]);;

