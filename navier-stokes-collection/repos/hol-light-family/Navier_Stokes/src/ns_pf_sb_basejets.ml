(* ========================================================================= *)
(* ns_pf_sb_basejets.ml (part of unit ns_pf_stagebounds), shared by the      *)
(* Section 9 units: jets of the base field in band charts on the base-jet    *)
(* regions ns_pf_phase_wreg, uniformly in ALL bands.                         *)
(* NS_PF_SB_BCHART_BAND_JETS: per-band jets of the base chart field (from    *)
(* the compact clause of the base field); NS_PF_SB_FG_BAND_JETS and          *)
(* NS_PF_SB_FG_ALL_JETS: jets of bF and bG, per band and uniformly in all    *)
(* bands; NS_PF_SB_BB_ALL_JETS_EPS: the eps form for bb in all bands;        *)
(* NS_PF_SB_PH_FINITE_UNIFORM: a uniform constant over a finite set.         *)
(* ========================================================================= *)

needs "src/ns_pf_stagebounds_l97.ml";;
needs "src/ns_pf_phase_l71.ml";;
needs "src/ns_pf_phase_jr.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_PF_SB_PH_PD_CHAIN_SUM = prove
 (`!i (g:real^M->real^K) (f:real^K->real^N) x.
     g differentiable at x /\ f differentiable at (g x)
     ==> partial_derivative i (f o g) x =
         vsum (1..dimindex(:K))
              (\k. drop(partial_derivative i (\y. lift(g y$k)) x) % partial_derivative k f (g x))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
  SUBGOAL_THEN `linear(frechet_derivative (f:real^K->real^N) (at (g(x:real^M))))` ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LINEAR_VSUM_MUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT; LIFT_DROP; partial_derivative]);;

(* Jets of a component.                                                       *)
let NS_PF_SB_PH_ITERATED_PARTIAL_COMPONENT = prove
 (`!l s (g:real^M->real^N) k x.
     open s /\ smooth_map_on s g /\ x IN s
     ==> iterated_partial l (\y. lift(g y$k)) x = lift(iterated_partial l g x$k)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `partial_derivative h (iterated_partial t (\y. lift((g:real^M->real^N) y$k))) x =
                partial_derivative h (\y. lift(iterated_partial t g y$k)) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_COMPONENT THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]);;

let NS_PF_SB_PH_JET_COMPONENT = prove
 (`!m s (g:real^M->real^N) k A.
     open s /\ smooth_map_on s g /\ ns_jet_bound m s g A
     ==> ns_jet_bound m s (\y. lift(g y$k)) A`,
  REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `g:real^M->real^N`; `k:num`; `x:real^M`]
         NS_PF_SB_PH_ITERATED_PARTIAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm(iterated_partial l (g:real^M->real^N) x)` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`iterated_partial l (g:real^M->real^N) x`; `k:num`] COMPONENT_LE_NORM) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `?k'. 1 <= k' /\ k' <= dimindex(:N) /\ !z:real^N. z$k = z$k'` STRIP_ASSUME_TAC THENL
   [MESON_TAC[FINITE_INDEX_INRANGE]; ALL_TAC] THEN
  ASM_MESON_TAC[COMPONENT_LE_NORM]);;

(* Jets of a finite vector sum.                                               *)
let NS_PF_SB_PH_JET_VSUM = prove
 (`!m s (f:num->real^M->real^N) A n.
     open s /\ (!k. 1 <= k /\ k <= n ==> smooth_map_on s (f k) /\ ns_jet_bound m s (f k) A)
     ==> ns_jet_bound m s (\x. vsum(1..n) (\k. f k x)) (&n * A)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`n:num`, `n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH; REAL_MUL_LZERO] THEN
    DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!l. iterated_partial l (\x:real^M. vec 0:real^N) = (\x. vec 0)`
      (fun th -> REWRITE_TAC[th; NORM_0; REAL_LE_REFL]) THEN
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[iterated_partial] THEN
    REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST];
    DISCH_THEN(LABEL_TAC "h") THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`; GSYM REAL_OF_NUM_SUC] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
    SUBGOAL_THEN `!k. 1 <= k /\ k <= n ==> smooth_map_on s ((f:num->real^M->real^N) k) /\
                                          ns_jet_bound m s (f k) A`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN USE_THEN "h" MATCH_MP_TAC THEN
      POP_ASSUM MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on s ((f:num->real^M->real^N) (SUC n)) /\ ns_jet_bound m s (f (SUC n)) A`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "h" MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_JET_BOUND_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
      (FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[])]]);;

let NS_PF_SB_PH_LE_CAP = prove
 (`!C A P. &1 <= C /\ &0 <= A /\ &1 <= P ==> A <= C * A * P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 * &1 <= C * P` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `A * &1 <= A * (C * P)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* Jets of the components of a partial derivative of g, from nonempty jets  *)
(* of g of one more order.                                                    *)
let NS_PF_SB_PH_JET_PD_COMPONENT = prove
 (`!m s (g:real^M->real^K) i k B.
     open s /\ smooth_map_on s g /\ 1 <= i /\ i <= dimindex(:M) /\
     (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= SUC m /\ x IN s
            ==> norm(iterated_partial l g x) <= B)
     ==> ns_jet_bound m s (partial_derivative i (\y. lift(g y$k))) B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
  EXISTS_TAC `\y. lift(partial_derivative i (g:real^M->real^K) y$k)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_COMPONENT THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SB_PH_JET_COMPONENT THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
  UNDISCH_TAC `!l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= SUC m /\
                     x IN s ==> norm(iterated_partial l (g:real^M->real^K) x) <= B` THEN
  REWRITE_TAC[NS_JET_NONEMPTY_SUC] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Jet bounds of a composition f o g of smooth maps between open sets of     *)
(* Euclidean spaces (a multivariate Faa di Bruno bound, by induction on the *)
(* order): jets of f up to order m bounded by A on g(s), nonempty jets of g  *)
(* up to order m bounded by B on s.                                          *)
let NS_PF_SB_PH_JET_COMPOSE = prove
 (`!m. ?C. &1 <= C /\
     !(s:real^M->bool) (t:real^K->bool) (g:real^M->real^K) (f:real^K->real^N) A B.
       open s /\ open t /\ (!x. x IN s ==> g x IN t) /\ smooth_map_on s g /\ smooth_map_on t f /\
       (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:K)) l /\ LENGTH l <= m /\ x IN s
              ==> norm(iterated_partial l f (g x)) <= A) /\
       (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= m /\ x IN s
              ==> norm(iterated_partial l g x) <= B) /\
       &0 <= A /\ &0 <= B
       ==> ns_jet_bound m s (f o g) (C * A * (&1 + B) pow m)`,
  INDUCT_TAC THENL
   [EXISTS_TAC `&1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[NS_JET_BOUND_0; o_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`[]:num list`; `x:real^M`] th) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[ALL; LENGTH; LE_REFL] THEN NO_TAC; ALL_TAC]) THEN
    REWRITE_TAC[iterated_partial; real_pow] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
  EXISTS_TAC `C0 + &(dimindex(:K)) * &2 pow m * C0` THEN
  SUBGOAL_THEN `&0 <= &(dimindex(:K)) * &2 pow m * C0` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_POS] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:real^M->bool`; `t:real^K->bool`; `g:real^M->real^K`;
                       `f:real^K->real^N`; `A:real`; `B:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "fA") (CONJUNCTS_THEN2 (LABEL_TAC "gB") STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `&1 <= (&1 + B) pow (SUC m) /\ &0 <= (&1 + B) pow m /\
                (&1 + B) pow (SUC m) = (&1 + B) * (&1 + B) pow m`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_pow]];
    ALL_TAC] THEN
  REWRITE_TAC[NS_JET_BOUND_SUC] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A:real` THEN CONJ_TAC THENL
     [USE_THEN "fA" (MP_TAC o SPECL [`[]:num list`; `x:real^M`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[ALL; LENGTH; LE_0]; REWRITE_TAC[iterated_partial]];
      MATCH_MP_TAC NS_PF_SB_PH_LE_CAP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
  EXISTS_TAC `\x. vsum(1..dimindex(:K))
                    (\k. drop(partial_derivative i (\y. lift((g:real^M->real^K) y$k)) x) %
                         partial_derivative k (f:real^K->real^N) (g x))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_PF_SB_PH_PD_CHAIN_SUM THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THENL
     [EXISTS_TAC `s:real^M->bool`; EXISTS_TAC `t:real^K->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `&(dimindex(:K)) * (&2 pow m * B * (C0 * A * (&1 + B) pow m))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_PH_JET_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `smooth_map_on s (partial_derivative i (\y. lift((g:real^M->real^K) y$k))) /\
                  smooth_map_on s (\x. partial_derivative k (f:real^K->real^N) (g x))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT];
        REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
        EXISTS_TAC `t:real^K->bool` THEN
        ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    MATCH_MP_TAC NS_JET_BOUND_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_PH_JET_PD_COMPONENT THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN USE_THEN "gB" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM o_DEF] THEN
    USE_THEN "ih" (MP_TAC o SPECL [`s:real^M->bool`; `t:real^K->bool`; `g:real^M->real^K`;
                                   `partial_derivative k (f:real^K->real^N)`; `A:real`; `B:real`]) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN USE_THEN "fA" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "gB" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= A * (&1 + B) pow m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&(dimindex(:K)) * &2 pow m * B * C0 * A * (&1 + B) pow m <=
                (&(dimindex(:K)) * &2 pow m * C0) * (&1 + B) * (A * (&1 + B) pow m)`
  MP_TAC THENL
   [SUBGOAL_THEN `&(dimindex(:K)) * &2 pow m * B * C0 * A * (&1 + B) pow m =
                  (&(dimindex(:K)) * &2 pow m * C0) * B * (A * (&1 + B) pow m)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C0 * (&1 + B) * (A * (&1 + B) pow m)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* Copied from ns_pf_classes.ml, renamed.                                    *)
let NS_PF_SB_PH_MULTI_FINITE = prove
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

(* A family of bounds indexed by a finite set has a common bound.            *)
let NS_PF_SB_PH_FINITE_UNIFORM = prove
 (`!(P:A->real->bool) s.
     FINITE s /\ (!a C C'. P a C /\ C <= C' ==> P a C') /\ (!a. a IN s ==> ?C. P a C)
     ==> ?C. !a. a IN s ==> P a C`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `f:A->real`) THEN
  EXISTS_TAC `sum s (\a. abs((f:A->real) a))` THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `(f:A->real) a` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`\a. abs((f:A->real) a)`; `s:A->bool`; `a:A`] SUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= sum (s DELETE (a:A)) (\a. abs((f:A->real) a))` MP_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* Pointwise bounds of all multi-indices give jet bounds of every order.    *)
let NS_PF_SB_PH_JET_OF_ALL = prove
 (`!s (f:real^M->real^N).
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
          ==> ?C. !x. x IN s ==> norm(iterated_partial l f x) <= C)
     ==> !m. ?A. ns_jet_bound m s f A`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_jet_bound] THEN
  MP_TAC(ISPECL
   [`\(l:num list) C. !x:real^M. x IN s ==> norm(iterated_partial l (f:real^M->real^N) x) <= C`;
    `{l:num list | ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m}`]
   NS_PF_SB_PH_FINITE_UNIFORM) THEN
  REWRITE_TAC[NS_PF_SB_PH_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [MESON_TAC[REAL_LE_TRANS]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  MESON_TAC[]);;

let NS_PF_SB_ITER_LINEAR_IMAGE = prove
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

let NS_PF_SB_JET_LINEAR_IMAGE = prove
 (`!m s (f:real^M->real^N) (L:real^N->real^P) A K.
     open s /\ smooth_map_on s f /\ linear L /\ &0 <= K /\ (!v. norm(L v) <= K * norm v) /\
     ns_jet_bound m s f A
     ==> ns_jet_bound m s (\x. L(f x)) (K * A)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_jet_bound] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `f:real^M->real^N`; `L:real^N->real^P`]
         NS_PF_SB_ITER_LINEAR_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  TRANS_TAC REAL_LE_TRANS `K * norm(iterated_partial l (f:real^M->real^N) x)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_jet_bound]) THEN ASM_SIMP_TAC[]);;

let NS_PF_SB_NORM_BASIS_LE = prove
 (`!i. norm(basis i:real^N) <= &1`,
  GEN_TAC THEN ASM_CASES_TAC `i IN 1..dimindex(:N)` THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN ASM_SIMP_TAC[NORM_BASIS; REAL_LE_REFL];
    SUBGOAL_THEN `basis i:real^N = vec 0` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[BASIS_EQ_0]; REWRITE_TAC[NORM_0; REAL_POS]]]);;

let NS_PF_SB_LINEAR_JETS = prove
 (`!(L:real^M->real^N) K l x.
     linear L /\ (!v. norm(L v) <= K * norm v) /\ &0 <= K /\ ~(l = [])
     ==> norm(iterated_partial l L x) <= K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:num list` NS_JET_LIST_CASES_SNOC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l':num list` (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC)) THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_LINEAR] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[NORM_0] THEN
  TRANS_TAC REAL_LE_TRANS `K * norm(basis i:real^M)` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[NS_PF_SB_NORM_BASIS_LE]);;

let NS_PF_SB_AFFINE_ITER = prove
 (`!(L:real^M->real^N) (c:real^N) l x.
     linear L /\ ~(l = []) ==> iterated_partial l (\x. L x + c) x = iterated_partial l L x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `(:real^M)`; `L:real^M->real^N`; `\x:real^M. c:real^N`]
         NS_JET_ITERATED_PARTIAL_ADD) THEN
  ASM_SIMP_TAC[OPEN_UNIV; NS_PF_SB_PH_SMOOTH_LINEAR; SMOOTH_MAP_ON_CONST; IN_UNIV; ETA_AX] THEN
  DISCH_THEN(K ALL_TAC) THEN
  ASM_REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST; VECTOR_ADD_RID]);;

let NS_PF_SB_AFFINE_JETS = prove
 (`!(L:real^M->real^N) (c:real^N) K l x.
     linear L /\ (!v. norm(L v) <= K * norm v) /\ &0 <= K /\ ~(l = [])
     ==> norm(iterated_partial l (\x. L x + c) x) <= K`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_SB_AFFINE_ITER] THEN
  MATCH_MP_TAC NS_PF_SB_LINEAR_JETS THEN ASM_REWRITE_TAC[]);;

let NS_PF_SB_BQ_SCALES = prove
 (`!h n. &0 < h /\ h < &1 / &2
         ==> &0 < ns_bQ n /\ ns_bQ n <= &1 /\
             inv(sqrt(ns_bQ n)) <= inv(ns_bQ n) /\ inv(ns_bQ n rpow ns_dexp h) <= inv(ns_bQ n) /\
             &0 < sqrt(ns_bQ n) /\ &0 < ns_bQ n rpow ns_dexp h /\ &1 <= inv(ns_bQ n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_bQ n <= &1` ASSUME_TAC THENL [REWRITE_TAC[NS_PF_CLASSES_BQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_POS_LT; RPOW_POS_LT] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
    REWRITE_TAC[REAL_POW_2] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN REWRITE_TAC[GSYM RPOW_POW] THEN
    MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[ns_dexp] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[]]);;

let NS_PF_SB_DIMINDEX_31 = prove
 (`dimindex(:(3,1)finite_sum) = 4`,
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1] THEN ARITH_TAC);;

(* The base-jet regions are open.                                            *)
let NS_PF_SB_WREG_OPEN = prove
 (`!h r1 r2 ze t1 c1 c2. &0 < h /\ h < &1 / &2 ==> open(ns_pf_phase_wreg h r1 r2 ze t1 c1 c2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_phase_wreg h r1 r2 ze t1 c1 c2 =
                {x:real^3 | x IN {x | &0 < x$3} /\
                            (\x. pastecart x (lift(ns_qs h x))) x IN ns_pf_phase_vbox r1 r2 ze t1 c1 c2}`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_phase_wreg; ns_pf_phase_gam; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  REWRITE_TAC[NS_PF_CLASSES_OPEN_T; ns_pf_phase_vbox] THEN
  SIMP_TAC[OPEN_PCROSS; OPEN_INTERVAL] THEN
  MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_ID] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_SIMP_TAC[NS_PF_CLASSES_QS_SMOOTH]);;

let NS_PF_SB_WREG_POS = prove
 (`!h r1 r2 ze t1 c1 c2 (x:real^3).
     &0 <= r1 /\ x IN ns_pf_phase_wreg h r1 r2 ze t1 c1 c2
     ==> &0 < x$1 /\ &0 < x$3 /\ r1 < x$1 /\ x$1 < r2 /\ abs(x$2) < ze /\
         c1 < ns_qs h x /\ ns_qs h x < c2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_pf_phase_wreg; ns_pf_phase_gam; ns_pf_phase_vbox; IN_ELIM_THM; PASTECART_IN_PCROSS;
              IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3; DIMINDEX_1; FORALL_1; GSYM drop; LIFT_DROP] THEN
  REAL_ARITH_TAC);;

let NS_PF_SB_JET_BOUND_SUBSET = prove
 (`!m s t (f:real^M->real^N) A. ns_jet_bound m s f A /\ t SUBSET s ==> ns_jet_bound m t f A`,
  REWRITE_TAC[ns_jet_bound; SUBSET] THEN MESON_TAC[]);;

let NS_PF_SB_JET_RSCALE = prove
 (`!m s (f:real^M->real^N) A k.
     open s /\ smooth_map_on s f /\ ns_jet_bound m s f A
     ==> ns_jet_bound m s (\x. k % f x) (abs k * A)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `s:real^M->bool`; `f:real^M->real^N`; `\v:real^N. k % v`; `A:real`;
                 `abs k`] NS_PF_SB_JET_LINEAR_IMAGE) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; NORM_MUL; REAL_LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[linear] THEN VECTOR_ARITH_TAC);;

let ns_pf_sb_k1 = new_definition `ns_pf_sb_k1 (v:real^3) = vector[&0; --(v$3); v$2]:real^3`;;

let ns_pf_sb_k2 = new_definition `ns_pf_sb_k2 (v:real^3) = vector[v$3; &0; --(v$1)]:real^3`;;

let ns_pf_sb_k3 = new_definition `ns_pf_sb_k3 (v:real^3) = vector[--(v$2); v$1; &0]:real^3`;;

let NS_PF_SB_CURL_EQ = prove
 (`!(A:real^(3,1)finite_sum->real^3).
     ns_curl A =
     (\z. ns_pf_sb_k1 (partial_derivative 1 A z) + ns_pf_sb_k2 (partial_derivative 2 A z) +
          ns_pf_sb_k3 (partial_derivative 3 A z))`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_curl; ns_pf_sb_k1; ns_pf_sb_k2; ns_pf_sb_k3] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_SB_CURL_LIN = prove
 (`linear ns_pf_sb_k1 /\ linear ns_pf_sb_k2 /\ linear ns_pf_sb_k3 /\
   (!v. norm(ns_pf_sb_k1 v) <= &1 * norm v) /\ (!v. norm(ns_pf_sb_k2 v) <= &1 * norm v) /\
   (!v. norm(ns_pf_sb_k3 v) <= &1 * norm v)`,
  REWRITE_TAC[linear; ns_pf_sb_k1; ns_pf_sb_k2; ns_pf_sb_k3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; REAL_MUL_LID] THEN
  REPEAT CONJ_TAC THEN TRY REAL_ARITH_TAC THEN GEN_TAC THEN
  REWRITE_TAC[NORM_LE; DOT_3; VECTOR_3] THEN
  MAP_EVERY (fun t -> MP_TAC(SPEC t REAL_LE_SQUARE))
   [`(v:real^3)$1`; `(v:real^3)$2`; `(v:real^3)$3`] THEN REAL_ARITH_TAC);;

let NS_PF_SB_CURL_JETS = prove
 (`!m s (A:real^(3,1)finite_sum->real^3) J.
     open s /\ smooth_map_on s A /\ ns_jet_bound (SUC m) s A J
     ==> smooth_map_on s (ns_curl A) /\ ns_jet_bound m s (ns_curl A) (&1 * J + &1 * J + &1 * J)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL] THEN
  UNDISCH_TAC `ns_jet_bound (SUC m) s (A:real^(3,1)finite_sum->real^3) J` THEN
  REWRITE_TAC[NS_JET_BOUND_SUC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 3 ==> smooth_map_on s (partial_derivative i (A:real^(3,1)finite_sum->real^3)) /\
                                       ns_jet_bound m s (partial_derivative i A) J`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NS_PF_SB_DIMINDEX_31] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_SB_CURL_EQ] THEN
  MP_TAC NS_PF_SB_CURL_LIN THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(Lk:real^3->real^3) ik. linear Lk /\ (!v. norm(Lk v) <= &1 * norm v) /\ 1 <= ik /\ ik <= 3
       ==> smooth_map_on s (\z. Lk(partial_derivative ik (A:real^(3,1)finite_sum->real^3) z)) /\
           ns_jet_bound m s (\z. Lk(partial_derivative ik A z)) (&1 * J)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`Lk:real^3->real^3`; `ik:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ik:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\z. (Lk:real^3->real^3)(partial_derivative ik (A:real^(3,1)finite_sum->real^3) z)) =
                    Lk o partial_derivative ik A` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_SB_JET_LINEAR_IMAGE THEN ASM_REWRITE_TAC[REAL_POS; ETA_AX]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_ADD THEN ASM_SIMP_TAC[ARITH] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_ADD THEN ASM_SIMP_TAC[ARITH]);;

(* The compact clause of the base field, extracted.                          *)
let NS_PF_SB_BASE_COMPACT = prove
 (`!(c:ns69ctx) K0 c1 c2 l.
     ns69_fixed c /\ compact K0 /\ &0 < c1 /\ c1 <= c2 /\ ALL (\i. 1 <= i /\ i <= 4) l
     ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                 c1 <= ns_qq (ns69_h c) z /\ ns_qq (ns69_h c) z <= c2
                 ==> norm(iterated_partial l (ns69_AB c) z) <= M /\
                     norm(iterated_partial l (ns69_BB c) z) <= M /\
                     norm(iterated_partial l (ns69_pB c) z) <= M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] o
    check (fun th -> try (let v,_ = dest_forall(concl th) in fst(dest_var v) = "K0") with _ -> false)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

let ns_pf_sb_preg = new_definition
 `ns_pf_sb_preg h rho c1 c2 =
    {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ norm(fstcart z) < rho /\
                              c1 < ns_qq h z /\ ns_qq h z < c2}`;;

let NS_PF_SB_PREG_OPEN = prove
 (`!h rho c1 c2. &0 < h /\ h < &1 / &2 ==> open(ns_pf_sb_preg h rho c1 c2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_sb_preg h rho c1 c2 =
                {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ c1 < ns_qq h z /\ ns_qq h z < c2} INTER
                {z | fstcart z IN ball(vec 0,rho)}` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_sb_preg; EXTENSION; IN_INTER; IN_ELIM_THM; IN_BALL_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_QBAND] THEN
  MATCH_MP_TAC NS_PF_SB_OPEN_FST_PRE THEN REWRITE_TAC[OPEN_BALL]);;

let NS_PF_SB_BASE_PREG_JETS = prove
 (`!(c:ns69ctx) rho c1 c2. ns69_fixed c /\ &0 < c1 /\ c1 <= c2
     ==> !m. ?A. ns_jet_bound m (ns_pf_sb_preg (ns69_h c) rho c1 c2) (ns69_AB c) A /\
                 ns_jet_bound m (ns_pf_sb_preg (ns69_h c) rho c1 c2) (ns69_BB c) A /\
                 ns_jet_bound m (ns_pf_sb_preg (ns69_h c) rho c1 c2) (ns69_pB c) A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  SUBGOAL_THEN `!l. ALL (\i. 1 <= i /\ i <= dimindex(:(3,1)finite_sum)) l
                    ==> ?M. !z. z IN ns_pf_sb_preg (ns69_h c) rho c1 c2
                                ==> norm(iterated_partial l (ns69_AB c) z) <= M /\
                                    norm(iterated_partial l (ns69_BB c) z) <= M /\
                                    norm(iterated_partial l (ns69_pB c) z) <= M`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num list` THEN REWRITE_TAC[NS_PF_SB_DIMINDEX_31] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `cball(vec 0:real^3,rho)`; `c1:real`; `c2:real`; `l:num list`]
           NS_PF_SB_BASE_COMPACT) THEN
    ASM_REWRITE_TAC[COMPACT_CBALL] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:real` THEN
    DISCH_TAC THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN REWRITE_TAC[ns_pf_sb_preg; IN_ELIM_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_CBALL_0; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(?A1. ns_jet_bound m (ns_pf_sb_preg (ns69_h c) rho c1 c2) (ns69_AB c) A1) /\
                (?A2. ns_jet_bound m (ns_pf_sb_preg (ns69_h c) rho c1 c2) (ns69_BB c) A2) /\
                (?A3. ns_jet_bound m (ns_pf_sb_preg (ns69_h c) rho c1 c2) (ns69_pB c) A3)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] NS_PF_SB_PH_JET_OF_ALL) THEN
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `A1:real`)
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `A2:real`) (X_CHOOSE_TAC `A3:real`))) THEN
  EXISTS_TAC `abs A1 + abs A2 + abs A3` THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THENL
   [EXISTS_TAC `A1:real`; EXISTS_TAC `A2:real`; EXISTS_TAC `A3:real`] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* The base velocity has bounded jets on physical regions away from the      *)
(* singular point.                                                            *)
let NS_PF_SB_UB_PREG_JETS = prove
 (`!(c:ns69ctx) rho c1 c2. ns69_fixed c /\ &0 < c1 /\ c1 <= c2
     ==> !m. ?A. smooth_map_on (ns_pf_sb_preg (ns69_h c) rho c1 c2) (ns69_uB c) /\
                 ns_jet_bound m (ns_pf_sb_preg (ns69_h c) rho c1 c2) (ns69_uB c) A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `Pr = ns_pf_sb_preg (ns69_h c) rho c1 c2` THEN
  SUBGOAL_THEN `open (Pr:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Pr" THEN ASM_SIMP_TAC[NS_PF_SB_PREG_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on Pr (ns69_AB c) /\ smooth_map_on Pr (ns69_BB c)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(Pr:real^(3,1)finite_sum->bool) SUBSET {z | drop(sndcart z) < &1}` ASSUME_TAC THENL
     [EXPAND_TAC "Pr" THEN REWRITE_TAC[ns_pf_sb_preg; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ns69_fixed c` THEN REWRITE_TAC[ns69_fixed; ns_base_field; LET_DEF; LET_END_DEF] THEN
    STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `rho:real`; `c1:real`; `c2:real`] NS_PF_SB_BASE_PREG_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `A1:real` STRIP_ASSUME_TAC o SPEC `SUC m`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `A2:real` STRIP_ASSUME_TAC o SPEC `m:num`) THEN
  MP_TAC(ISPECL [`m:num`; `Pr:real^(3,1)finite_sum->bool`; `ns69_AB c`; `A1:real`] NS_PF_SB_CURL_JETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `(&1 * A1 + &1 * A1 + &1 * A1) + A2` THEN
  SUBGOAL_THEN `ns69_uB c = (\z. ns_curl (ns69_AB c) z + ns69_BB c z)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns69_uB]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC NS_JET_BOUND_ADD THEN ASM_REWRITE_TAC[ETA_AX]]);;

let NS_PF_SB_CHART_UNCHART = prove
 (`!h n (x:real^3). ns_chart h n (ns_unchart h n x) = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_unchart; ns_chart; VECTOR_3; CART_EQ; DIMINDEX_3; FORALL_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(ns_bQ n) /\ &0 < ns_bQ n rpow ns_dexp h` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; RPOW_POS_LT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let NS_PF_SB_MER_PPT = prove
 (`!h n (x:real^3). &0 <= x$1 ==> ns_mer (ns_pf_sb_ppt h n x) = ns_unchart h n x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_mer; ns_pf_sb_ppt; ns_rr2; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REWRITE_TAC[REAL_ARITH `x pow 2 + &0 pow 2 = x pow 2`; ns_unchart; VECTOR_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  MATCH_MP_TAC POW_2_SQRT THEN MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE]);;

let NS_PF_SB_QQ_PPT = prove
 (`!h n (x:real^3). &0 < h /\ h < &1 / &2 /\ &0 <= x$1 /\ &0 < x$3
     ==> ns_qq h (ns_pf_sb_ppt h n x) = ns_bQ n * ns_qs h x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `ns_pf_sb_ppt h n x`] NS_PF_SB_QS_CHART) THEN
  ASM_SIMP_TAC[NS_PF_SB_PPT_T1; NS_PF_SB_MER_PPT; NS_PF_SB_CHART_UNCHART] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `&0 < ns_bQ n` THEN CONV_TAC REAL_FIELD);;

(* ppt_n is affine with partials of norm at most 3.                          *)
let ns_pf_sb_plin = new_definition
 `ns_pf_sb_plin h n (x:real^3) =
    pastecart (vector[sqrt(ns_bQ n) * x$1; &0; ns_bQ n rpow ns_dexp h * x$2]:real^3)
              (lift(--(ns_bQ n * x$3))):real^(3,1)finite_sum`;;

let NS_PF_SB_PPT_EQ = prove
 (`!h n. ns_pf_sb_ppt h n = (\x. ns_pf_sb_plin h n x + pastecart (vec 0:real^3) (lift(&1)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; ns_pf_sb_ppt; ns_pf_sb_plin; ns_unchart; VECTOR_3; PASTECART_ADD; PASTECART_INJ] THEN
  GEN_TAC THEN REWRITE_TAC[GSYM LIFT_ADD; LIFT_EQ] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VEC_COMPONENT; VECTOR_3] THEN
  REAL_ARITH_TAC);;

let NS_PF_SB_PLIN_LINEAR = prove
 (`!h n. linear (ns_pf_sb_plin h n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[linear; ns_pf_sb_plin] THEN
  REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
  REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_3] THEN
  REAL_ARITH_TAC);;

let NS_PF_SB_PLIN_NORM = prove
 (`!h n (v:real^3). &0 < h /\ h < &1 / &2 ==> norm(ns_pf_sb_plin h n v) <= &3 * norm v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_sb_plin] THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_SB_BQ_SCALES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `sqrt(ns_bQ n) <= &1 /\ ns_bQ n rpow ns_dexp h <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_1_LE THEN ASM_REWRITE_TAC[ns_dexp] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((v:real^3)$1) <= norm v /\ abs(v$2) <= norm v /\ abs(v$3) <= norm v`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[COMPONENT_LE_NORM]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm(vector[sqrt(ns_bQ n) * (v:real^3)$1; &0; ns_bQ n rpow ns_dexp h * v$2]:real^3) +
    norm(lift(--(ns_bQ n * v$3)))` THEN
  REWRITE_TAC[NORM_PASTECART_LE] THEN REWRITE_TAC[NORM_LIFT] THEN
  MATCH_MP_TAC(GEN_ALL(REAL_ARITH `a <= x1 + x2 + x3 /\ x1 <= n /\ x2 = &0 /\ x3 <= n /\ b <= n
                                   ==> a + b <= &3 * n`)) THEN
  EXISTS_TAC `abs(sqrt(ns_bQ n) * (v:real^3)$1)` THEN EXISTS_TAC `abs(&0)` THEN
  EXISTS_TAC `abs(ns_bQ n rpow ns_dexp h * (v:real^3)$2)` THEN REPEAT CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH lhand NORM_LE_L1 o lhand o snd) THEN
    REWRITE_TAC[DIMINDEX_3; SUM_3; VECTOR_3];
    REWRITE_TAC[REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`];
    REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`];
    REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`]]);;

let NS_PF_SB_PPT_INTO = prove
 (`!h n r1 r2 ze t1 c1 c2 (x:real^3).
     &0 < h /\ h < &1 / &2 /\ &0 <= r1 /\ x IN ns_pf_phase_wreg h r1 r2 ze t1 c1 c2
     ==> ns_pf_sb_ppt h n x IN
         ns_pf_sb_preg h (sqrt(ns_bQ n) * abs r2 + ns_bQ n rpow ns_dexp h * abs ze + &1)
                       (ns_bQ n * c1) (ns_bQ n * c2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`; `x:real^3`]
         NS_PF_SB_WREG_POS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_SB_BQ_SCALES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_sb_preg; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[NS_PF_SB_PPT_T1; NS_PF_SB_QQ_PPT; REAL_LT_IMP_LE; REAL_LT_LMUL_EQ] THEN
  REWRITE_TAC[ns_pf_sb_ppt; FSTCART_PASTECART; ns_unchart; VECTOR_3] THEN
  SUBGOAL_THEN `sqrt(ns_bQ n) * abs((x:real^3)$1) <= sqrt(ns_bQ n) * abs r2 /\
                ns_bQ n rpow ns_dexp h * abs(x$2) <= ns_bQ n rpow ns_dexp h * abs ze`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH lhand NORM_LE_L1 o lhand o snd) THEN
  REWRITE_TAC[DIMINDEX_3; SUM_3; VECTOR_3; REAL_ABS_0; REAL_ADD_LID; REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_SB_BCHART_BAND_JETS = prove
 (`!(c:ns69ctx) n r1 r2 ze t1 c1 c2 m.
     ns69_fixed c /\ &0 <= r1 /\ &0 < c1 /\ c1 <= c2
     ==> ?A. smooth_map_on (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (ns_bchart c n) /\
             ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (ns_bchart c n) A`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `open(ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) /\
    open(ns_pf_sb_preg (ns69_h c)
           (sqrt(ns_bQ n) * abs r2 + ns_bQ n rpow ns_dexp (ns69_h c) * abs ze + &1)
           (ns_bQ n * c1) (ns_bQ n * c2)) /\
    (!x. x IN ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2
         ==> ns_pf_sb_ppt (ns69_h c) n x IN
             ns_pf_sb_preg (ns69_h c)
               (sqrt(ns_bQ n) * abs r2 + ns_bQ n rpow ns_dexp (ns69_h c) * abs ze + &1)
               (ns_bQ n * c1) (ns_bQ n * c2))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_WREG_OPEN; NS_PF_SB_PREG_OPEN] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`ns69_h c`; `n:num`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                  `x:real^3`] NS_PF_SB_PPT_INTO) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Wr = ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2` THEN
  MP_TAC(SPECL [`c:ns69ctx`; `sqrt(ns_bQ n) * abs r2 + ns_bQ n rpow ns_dexp (ns69_h c) * abs ze + &1`;
                `ns_bQ n * c1`; `ns_bQ n * c2`] NS_PF_SB_UB_PREG_JETS) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_LE_LMUL_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `Au:real` STRIP_ASSUME_TAC o SPEC `m:num`) THEN
  ABBREV_TAC `Pr = ns_pf_sb_preg (ns69_h c)
                     (sqrt(ns_bQ n) * abs r2 + ns_bQ n rpow ns_dexp (ns69_h c) * abs ze + &1)
                     (ns_bQ n * c1) (ns_bQ n * c2)` THEN
  MP_TAC(SPEC `m:num` (INST_TYPE [`:3`,`:M`; `:(3,1)finite_sum`,`:K`; `:3`,`:N`] NS_PF_SB_PH_JET_COMPOSE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Wr:real^3->bool`; `Pr:real^(3,1)finite_sum->bool`;
                                `ns_pf_sb_ppt (ns69_h c) n`; `ns69_uB c`; `abs Au`; `&3`]) THEN
  ASM_SIMP_TAC[NS_PF_SB_PPT_SMOOTH; REAL_ABS_POS; REAL_POS] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^3`] THEN STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS `Au:real` THEN REWRITE_TAC[REAL_ABS_LE] THEN
      UNDISCH_TAC `ns_jet_bound m Pr (ns69_uB c) Au` THEN REWRITE_TAC[ns_jet_bound] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_SB_PPT_EQ] THEN
      MATCH_MP_TAC NS_PF_SB_AFFINE_JETS THEN
      ASM_SIMP_TAC[NS_PF_SB_PLIN_LINEAR; NS_PF_SB_PLIN_NORM; REAL_POS; ETA_AX]];
    DISCH_TAC] THEN
  SUBGOAL_THEN `ns_bchart c n = (\x. ns_bQ n rpow ns_aexp (ns69_h c) % (ns69_uB c o ns_pf_sb_ppt (ns69_h c) n) x)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; NS_PF_SB_BCHART_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on Wr (ns69_uB c o ns_pf_sb_ppt (ns69_h c) n)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `Pr:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[NS_PF_SB_PPT_SMOOTH; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  EXISTS_TAC `abs(ns_bQ n rpow ns_aexp (ns69_h c)) * C0 * abs Au * (&1 + &3) pow m` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC NS_PF_SB_JET_RSCALE THEN ASM_REWRITE_TAC[ETA_AX]]);;

(* Jets of x$1 rpow e on a slab of real^3.                                  *)
let NS_PF_SB_X1_RPOW_JETS = prove
 (`!e R1 R2 m. &0 < R1 /\ R1 < R2
     ==> ?J. &0 <= J /\
             ns_jet_bound m {x:real^3 | R1 < x$1 /\ x$1 < R2} (\x. lift(x$1 rpow e)) J`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `B = sum(0..m) (\k. abs(product(1..k) (\j. e - &j + &1)) *
                                  (R1 rpow (e - &k) + R2 rpow (e - &k)))` THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `open {x:real^3 | R1 < x$1 /\ x$1 < R2}` ASSUME_TAC THENL
   [SUBGOAL_THEN `{x:real^3 | R1 < x$1 /\ x$1 < R2} = {x | x$1 > R1} INTER {x | x$1 < R2}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
    SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `{x:real^3 | R1 < x$1 /\ x$1 < R2}`;
    `real_interval(R1,R2)`; `\x:real^3. lift(x$1)`;
    `\k x. product(1..k) (\j. e - &j + &1) * x rpow (e - &k)`; `&1`; `B:real`]
   NS_JET_BOUND_COMPOSE_REAL_EXPLICIT) THEN
  ASM_REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; LIFT_DROP; REAL_POS] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[];
      SIMP_TAC[IN_ELIM_THM; IN_REAL_INTERVAL];
      REPEAT GEN_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_PF_CLASSES_RPOW_SEQ THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "B" THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_SEQ_BOUND THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_LINEAR_JETS THEN
      ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID; NORM_LIFT; COMPONENT_LE_NORM] THEN
      REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL]];
    ALL_TAC] THEN
  REWRITE_TAC[PRODUCT_CLAUSES_NUMSEG; ARITH_EQ; REAL_SUB_RZERO; REAL_MUL_LID] THEN
  DISCH_TAC THEN EXISTS_TAC `&2 pow (m * m) * B * (&1 + &1) pow m` THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
  MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC);;

(* bF and bG of a fixed band have bounded jets on base-jet regions.          *)
let NS_PF_SB_FG_BAND_JETS = prove
 (`!(c:ns69ctx) n r1 r2 ze t1 c1 c2 m.
     ns69_fixed c /\ &0 < r1 /\ r1 < r2 /\ &0 < c1 /\ c1 <= c2
     ==> ?A. ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (lift o ns_bF c n) A /\
             ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (lift o ns_bG c n) A`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                `m:num`] NS_PF_SB_BCHART_BAND_JETS) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN(X_CHOOSE_THEN `Ab:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`--(&1)`; `r1:real`; `r2:real`; `m:num`] NS_PF_SB_X1_RPOW_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Jr:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Wr = ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2` THEN
  SUBGOAL_THEN `open (Wr:real^3->bool) /\ Wr SUBSET {x:real^3 | r1 < x$1 /\ x$1 < r2}` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Wr" THEN ASM_SIMP_TAC[NS_PF_SB_WREG_OPEN] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ns69_h c`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                  `x:real^3`] NS_PF_SB_WREG_POS) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on Wr (\x:real^3. lift(x$1 rpow --(&1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | r1 < x$1 /\ x$1 < r2}` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`{x:real^3 | r1 < x$1 /\ x$1 < r2}`; `\x:real^3. lift(x$1)`; `--(&1)`]
           SMOOTH_MAP_ON_LIFT_RPOW) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `{x:real^3 | r1 < x$1 /\ x$1 < r2} = {x | x$1 > r1} INTER {x | x$1 < r2}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT];
      CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN
        SUBGOAL_THEN `{x:real^3 | r1 < x$1 /\ x$1 < r2} = {x | x$1 > r1} INTER {x | x$1 < r2}` SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
        SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT];
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_jet_bound m Wr (\x:real^3. lift(x$1 rpow --(&1))) Jr` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_JET_BOUND_SUBSET THEN
    EXISTS_TAC `{x:real^3 | r1 < x$1 /\ x$1 < r2}` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. smooth_map_on Wr (\x:real^3. lift(ns_bchart c n x$k)) /\
                    ns_jet_bound m Wr (\x:real^3. lift(ns_bchart c n x$k)) Ab` ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC NS_PF_SB_PH_JET_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  EXISTS_TAC `abs(&2 pow m * Jr * Ab) + abs Ab` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
    EXISTS_TAC `\x:real^3. drop(lift(x$1 rpow --(&1))) % lift(ns_bchart c n x$2)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 < (x:real^3)$1` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3` o REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[o_THM; ns_bF; LIFT_DROP; GSYM LIFT_CMUL; LIFT_EQ] THEN
      ASM_SIMP_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1] THEN REWRITE_TAC[real_div; REAL_MUL_SYM];
      MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `&2 pow m * Jr * Ab` THEN
      CONJ_TAC THENL [MATCH_MP_TAC NS_JET_BOUND_MUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]];
    MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN EXISTS_TAC `\x:real^3. lift(ns_bchart c n x$3)` THEN
    ASM_REWRITE_TAC[o_THM; ns_bG] THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `Ab:real` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* F and G jets on a base-jet region, uniformly in ALL bands: the eventual   *)
(* bound NS_PF_PHASE_BASE_JETS plus finitely many low bands.                 *)
let NS_PF_SB_FG_ALL_JETS = prove
 (`!(c:ns69ctx) r1 r2 ze t1 c1 c2 m.
     ns69_fixed c /\ &0 < r1 /\ r1 < r2 /\ &0 < c1 /\ c1 < c2
     ==> ?A. &0 <= A /\
             !n. ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (lift o ns_bF c n) A /\
                 ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (lift o ns_bG c n) A`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`]
         NS_PF_PHASE_BASE_JETS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A1:real` (X_CHOOSE_THEN `N:num` (LABEL_TAC "hi")) o SPEC `m:num`) THEN
  MP_TAC(ISPECL
   [`\n A. ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (lift o ns_bF c n) A /\
           ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (lift o ns_bG c n) A`;
    `{n:num | n < N}`] NS_PF_SB_PH_FINITE_UNIFORM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
      EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_PF_SB_FG_BAND_JETS THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `A2:real` (LABEL_TAC "lo"))] THEN
  EXISTS_TAC `abs A1 + abs A2` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `N <= n:num` THENL
   [USE_THEN "hi" (MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `A1:real` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    USE_THEN "lo" (MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL
     [UNDISCH_TAC `~(N <= n:num)` THEN ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `A2:real` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* The eps form of the radial base component bb = bchart$1, uniformly in    *)
(* ALL bands: the eventual bound NS_PF_PHASE_BASE_JETS_R_EPS plus finitely   *)
(* many low bands (per-band compact-clause jets).                            *)
let NS_PF_SB_BB_ALL_JETS_EPS = prove
 (`!(c:ns69ctx) r1 r2 ze t1 c1 c2 m.
     ns69_fixed c /\ &0 < r1 /\ &0 < c1 /\ c1 < c2
     ==> ?A. &0 <= A /\
             !n. ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
                   (\x. lift(ns_bb c n x)) (A * ns_beps (ns69_h c) n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `!n. &0 < ns_beps (ns69_h c) n` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_beps] THEN MATCH_MP_TAC RPOW_POS_LT THEN
    REWRITE_TAC[NS_PF_LABELS_BQ_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`]
         NS_PF_PHASE_BASE_JETS_R_EPS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A1:real` (X_CHOOSE_THEN `N:num` (LABEL_TAC "hi")) o SPEC `m:num`) THEN
  MP_TAC(ISPECL
   [`\n A. ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (\x. lift(ns_bb c n x))
             (A * ns_beps (ns69_h c) n)`;
    `{n:num | n < N}`] NS_PF_SB_PH_FINITE_UNIFORM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`n:num`; `C:real`; `C':real`] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `C * ns_beps (ns69_h c) n` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`;
                    `c2:real`; `m:num`] NS_PF_SB_BCHART_BAND_JETS) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `B / ns_beps (ns69_h c) n` THEN
      ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ] THEN REWRITE_TAC[ns_bb] THEN
      MATCH_MP_TAC NS_PF_SB_PH_JET_COMPONENT THEN ASM_SIMP_TAC[NS_PF_SB_WREG_OPEN; ETA_AX]];
    DISCH_THEN(X_CHOOSE_THEN `A2:real` (LABEL_TAC "lo"))] THEN
  EXISTS_TAC `abs A1 + abs A2` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `N <= n:num` THENL
   [USE_THEN "hi" (MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `A1 * ns_beps (ns69_h c) n` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REAL_ARITH_TAC;
    USE_THEN "lo" (MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL
     [UNDISCH_TAC `~(N <= n:num)` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `A2 * ns_beps (ns69_h c) n` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REAL_ARITH_TAC]);;

print_string "NS_PF_SB_BASEJETS_LOADED\n";;
