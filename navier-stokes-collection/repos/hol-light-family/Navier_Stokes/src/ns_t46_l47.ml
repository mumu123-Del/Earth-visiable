needs "src/ns_t46_base.ml";;
needs "src/ns_jet_bounds.ml";;
needs "src/ns_time_ext.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Unit ns_t46_l47: Lemma 4.7, second half, i.e. Lemma A.2 with (A.3) of the *)
(* paper: the small-data solve of B(eta) c + Q_eta(c, c) = d(eta) on [-1, 1] *)
(* with jet bounds.                                                          *)
(* Route (differs from the paper and the Lean, which contract in C^k):      *)
(*   (1) pointwise contraction in a fixed ball, uniqueness there;           *)
(*   (2) smoothness of the pointwise solution from the smooth inverse       *)
(*       function theorem of ns_smooth.ml plus uniqueness;                   *)
(*   (3) jet bounds by induction on the order: the derivative c' solves a   *)
(*       linear equation whose top-order term has a small coefficient, and  *)
(*       is absorbed (sup argument);                                         *)
(*   (4) reduction of a general invertible B to B = identity.               *)
(* Fragment f0: definitions and jet-bound infrastructure.                    *)
(* ========================================================================= *)

(* Columns of a bilinear family given by coefficients: the vector with      *)
(* entries q_ijl for fixed j, l.                                             *)
let ns_t46l47_qcol = new_definition
 `ns_t46l47_qcol (q:real^M->real^N^N^N) j l (x:real^M) =
    (lambda i. q x$i$j$l):real^N`;;

(* The coefficient family whose columns are the partial derivatives of the  *)
(* columns of q.                                                             *)
let ns_t46l47_dq = new_definition
 `ns_t46l47_dq i (q:real^M->real^N^N^N) (x:real^M) =
    (lambda a j l. (partial_derivative i (ns_t46l47_qcol q j l) x)$a):real^N^N^N`;;

(* The map (x, y) to (x, y + Q_x(y, y)) whose local inverses give the       *)
(* smoothness of the solution.                                               *)
let ns_t46l47_phi = new_definition
 `ns_t46l47_phi (q:real^M->real^N^N^N) (z:real^(M,N)finite_sum) =
    pastecart (fstcart z)
              (sndcart z + ns_bp_qform (q (fstcart z)) (sndcart z) (sndcart z))`;;

(* ------------------------------------------------------------------------- *)
(* Jet bounds on a subset t of an open set s on which the maps are smooth.  *)
(* NS_T46L47_JET_EQ, _ADD, _SUB, _VSUM, _LINEAR, _COMPONENT, _SUBSET are     *)
(* copies of NS_PF_SUM_JET_EQ_OPEN_SUB, _ADD_SUB, _SUB_SUB, _VSUM_SUB,       *)
(* _LINEAR_SUB, _COMPONENT_SUB, _SUBSET of ns_pf_sum.ml; the two linearity  *)
(* lemmas are copies of NS_FL_PARTIAL_DERIVATIVE_LINEAR_O and                *)
(* NS_FL_ITERATED_PARTIAL_LINEAR of ns_force_limits.ml (both units load     *)
(* far more than this unit needs).                                           *)
(* ------------------------------------------------------------------------- *)

let NS_T46L47_JET_EQ = prove
 (`!m s t (f:real^M->real^N) g A.
      open s /\ t SUBSET s /\ (!x. x IN s ==> f x = g x) /\ ns_jet_bound m t f A
      ==> ns_jet_bound m t g A`,
  REWRITE_TAC[ns_jet_bound; SUBSET] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (g:real^M->real^N) x = iterated_partial l f x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_T46L47_JET_ADD = prove
 (`!m s t (f:real^M->real^N) g A B.
    open s /\ t SUBSET s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_jet_bound m t f A /\ ns_jet_bound m t g B
    ==> ns_jet_bound m t (\x. f x + g x) (A + B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_jet_bound; SUBSET] THEN STRIP_TAC THEN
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

let NS_T46L47_JET_SUB = prove
 (`!m s t (f:real^M->real^N) g A B.
    open s /\ t SUBSET s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_jet_bound m t f A /\ ns_jet_bound m t g B
    ==> ns_jet_bound m t (\x. f x - g x) (A + B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_jet_bound; SUBSET] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (\x. (f:real^M->real^N) x - g x) x =
    iterated_partial l f x - iterated_partial l g x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `f:real^M->real^N`;
                   `g:real^M->real^N`] TEXT_ITERATED_PARTIAL_SUB_OPEN) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:real^N) <= A /\ norm(b:real^N) <= B ==> norm(a - b) <= A + B`) THEN
    ASM_SIMP_TAC[]]);;

let NS_T46L47_JET_VSUM = prove
 (`!m s t (f:A->real^M->real^N) B k.
    open s /\ t SUBSET s /\ FINITE k /\
    (!a. a IN k ==> smooth_map_on s (f a) /\ ns_jet_bound m t (f a) (B a))
    ==> ns_jet_bound m t (\x. vsum k (\a. f a x)) (sum k B)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`k:A->bool`,`k:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; SUM_CLAUSES; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_jet_bound; TEXT_ITERATED_PARTIAL_ZERO; NORM_0; REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `k:A->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; SUM_CLAUSES] THEN
  MATCH_MP_TAC NS_T46L47_JET_ADD THEN EXISTS_TAC `s:real^M->bool` THEN
  SUBGOAL_THEN
   `!a. a IN k ==> smooth_map_on s ((f:A->real^M->real^N) a) /\ ns_jet_bound m t (f a) (B a)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ETA_AX; SMOOTH_MAP_ON_VSUM_OPEN]);;

let NS_T46L47_PARTIAL_LINEAR = prove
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

let NS_T46L47_ITERATED_PARTIAL_LINEAR = prove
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
    MATCH_MP_TAC NS_T46L47_PARTIAL_LINEAR THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

let NS_T46L47_JET_LINEAR = prove
 (`!m s t (f:real^M->real^N) (L:real^N->real^P) K A.
    open s /\ t SUBSET s /\ smooth_map_on s f /\ linear L /\ &0 <= K /\
    (!v. norm(L v) <= K * norm v) /\ ns_jet_bound m t f A
    ==> ns_jet_bound m t (\x. L(f x)) (K * A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_jet_bound; SUBSET] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (\x. (L:real^N->real^P) ((f:real^M->real^N) x)) x =
    L(iterated_partial l f x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46L47_ITERATED_PARTIAL_LINEAR THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `K * norm(iterated_partial l (f:real^M->real^N) x)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]);;

let NS_T46L47_JET_COMPONENT = prove
 (`!m s t (f:real^M->real^N) k A.
    open s /\ t SUBSET s /\ smooth_map_on s f /\ ns_jet_bound m t f A
    ==> ns_jet_bound m t (\x. lift(f x$k)) A`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `s:real^M->bool`; `t:real^M->bool`; `f:real^M->real^N`;
                 `\v:real^N. lift(v$k)`; `&1`; `A:real`] NS_T46L47_JET_LINEAR) THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID; NORM_LIFT; COMPONENT_LE_NORM;
                  LINEAR_LIFT_COMPONENT]);;

let NS_T46L47_JET_SUBSET = prove
 (`!m s t (f:real^M->real^N) A. ns_jet_bound m s f A /\ t SUBSET s ==> ns_jet_bound m t f A`,
  REWRITE_TAC[ns_jet_bound; SUBSET] THEN MESON_TAC[]);;

let NS_T46L47_JET_PARTIAL = prove
 (`!m t (f:real^M->real^N) i A.
    ns_jet_bound (SUC m) t f A /\ 1 <= i /\ i <= dimindex(:M)
    ==> ns_jet_bound m t (partial_derivative i f) A`,
  MESON_TAC[NS_JET_BOUND_SUC]);;

let NS_T46L47_JET_NONNEG = prove
 (`!m t (f:real^M->real^N) A x. ns_jet_bound m t f A /\ x IN t ==> &0 <= A`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `0`; `t:real^M->bool`; `f:real^M->real^N`; `A:real`; `A:real`]
         NS_JET_BOUND_MONO) THEN
  ASM_REWRITE_TAC[LE_0; REAL_LE_REFL; NS_JET_BOUND_0] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `(f:real^M->real^N) x` NORM_POS_LE) THEN REAL_ARITH_TAC);;

(* Smooth maps have jet bounds of every order on compact subsets (adapted   *)
(* from NS_P55P53_COMPACT_JET and NS_P55P53_JET_FROM_LISTS of ns_p55_p53).  *)
let NS_T46L47_COMPACT_JET = prove
 (`!(f:real^M->real^N) s t.
     open s /\ smooth_map_on s f /\ compact t /\ t SUBSET s
     ==> !m. ?A. ns_jet_bound m t f A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. ?M. !x. x IN t ==> norm(iterated_partial l (f:real^M->real^N) x) <= M`
  MP_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `bounded(IMAGE (iterated_partial l (f:real^M->real^N)) t)` MP_TAC THENL
     [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
      REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `Mb:(num)list->real` o REWRITE_RULE[SKOLEM_THM])] THEN
  X_GEN_TAC `m:num` THEN
  ABBREV_TAC `L = {l:num list | LENGTH l <= m /\ ALL (\i. 1 <= i /\ i <= dimindex(:M)) l}` THEN
  SUBGOAL_THEN `FINITE (L:(num)list->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[TEXT_FINITE_LISTS]; ALL_TAC] THEN
  EXISTS_TAC `sum L (\l. abs((Mb:(num)list->real) l))` THEN
  REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `abs((Mb:(num)list->real) l)` THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(Mb:(num)list->real) l` THEN
    REWRITE_TAC[REAL_ABS_LE] THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`\l. abs((Mb:(num)list->real) l)`; `sum L (\l. abs((Mb:(num)list->real) l))`;
                   `L:(num)list->bool`] SUM_POS_BOUND) THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXPAND_TAC "L" THEN ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* A uniform bound for finitely many monotone bound properties.             *)
let NS_T46L47_FINITE_UNIFORM = prove
 (`!(P:A->real->bool) k.
     FINITE k /\ (!a. a IN k ==> ?A. P a A) /\
     (!a A B. P a A /\ A <= B ==> P a B)
     ==> ?A. &0 <= A /\ !a. a IN k ==> P a A`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `&0` THEN REWRITE_TAC[REAL_LE_REFL; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `k:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(LABEL_TAC "ex") THEN DISCH_THEN(LABEL_TAC "mono") THEN
  REMOVE_THEN "IH" MP_TAC THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "ex" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  ANTS_TAC THENL [USE_THEN "mono" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A1:real` STRIP_ASSUME_TAC) THEN
  USE_THEN "ex" (MP_TAC o SPEC `c:A`) THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_TAC `A2:real`) THEN
  EXISTS_TAC `max A1 A2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THENL
   [USE_THEN "mono" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP] o
                      SPECL [`a:A`; `A2:real`; `max A1 A2`]) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    USE_THEN "mono" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP] o
                      SPECL [`a:A`; `A1:real`; `max A1 A2`]) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Bilinear maps: the product rule for partial derivatives and the Leibniz  *)
(* jet bound.                                                                *)
(* ------------------------------------------------------------------------- *)

let NS_T46L47_PARTIAL_BILINEAR = prove
 (`!i (b:real^N->real^P->real^Q) (f:real^M->real^N) (g:real^M->real^P) x.
      bilinear b /\ f differentiable (at x) /\ g differentiable (at x)
      ==> partial_derivative i (\x. b (f x) (g x)) x =
          b (f x) (partial_derivative i g x) + b (partial_derivative i f x) (g x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`b:real^N->real^P->real^Q`; `f:real^M->real^N`; `g:real^M->real^P`;
                 `frechet_derivative (f:real^M->real^N) (at x)`;
                 `frechet_derivative (g:real^M->real^P) (at x)`; `x:real^M`]
         HAS_DERIVATIVE_BILINEAR_AT) THEN
  ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE th]) THEN
  REWRITE_TAC[partial_derivative]);;

let NS_T46L47_BILINEAR_ARITH0 = prove
 (`!m Kb a b A B. &0 <= Kb /\ &0 <= a /\ a <= A /\ &0 <= b /\ b <= B
                  ==> Kb * a * b <= &2 pow m * Kb * A * B`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `Kb * A * B:real` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW2] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L47_JET_BILINEAR = prove
 (`!m (b:real^N->real^P->real^Q) Kb s t (f:real^M->real^N) (g:real^M->real^P) A B.
    bilinear b /\ &0 <= Kb /\ (!u v. norm(b u v) <= Kb * norm u * norm v) /\
    open s /\ t SUBSET s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_jet_bound m t f A /\ ns_jet_bound m t g B
    ==> ns_jet_bound m t (\x. b (f x) (g x)) (&2 pow m * Kb * A * B)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[NS_JET_BOUND_0] THEN REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
      `Kb * norm((f:real^M->real^N) x) * norm((g:real^M->real^P) x)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L47_BILINEAR_ARITH0 THEN
    ASM_SIMP_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH") THEN
  MAP_EVERY X_GEN_TAC
   [`b:real^N->real^P->real^Q`; `Kb:real`; `s:real^M->bool`; `t:real^M->bool`;
    `f:real^M->real^N`; `g:real^M->real^P`; `A:real`; `B:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_jet_bound m t (f:real^M->real^N) A /\
    ns_jet_bound m t (g:real^M->real^P) B`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_JET_BOUND_SUC_IMP]; ALL_TAC] THEN
  UNDISCH_TAC `ns_jet_bound (SUC m) t (g:real^M->real^P) B` THEN
  UNDISCH_TAC `ns_jet_bound (SUC m) t (f:real^M->real^N) A` THEN
  REWRITE_TAC[NS_JET_BOUND_SUC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f0") (LABEL_TAC "f1")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0") (LABEL_TAC "g1")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS
      `Kb * norm((f:real^M->real^N) x) * norm((g:real^M->real^P) x)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L47_BILINEAR_ARITH0 THEN
    ASM_SIMP_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46L47_JET_EQ THEN
  EXISTS_TAC `s:real^M->bool` THEN
  EXISTS_TAC
   `\x. (b:real^N->real^P->real^Q) ((f:real^M->real^N) x)
                                    (partial_derivative i (g:real^M->real^P) x) +
        b (partial_derivative i f x) (g x)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_T46L47_PARTIAL_BILINEAR THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow SUC m * Kb * A * B = &2 pow m * Kb * A * B + &2 pow m * Kb * A * B`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L47_JET_ADD THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_BILINEAR_OPEN; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN
  CONJ_TAC THEN USE_THEN "IH" MATCH_MP_TAC THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Absorption: if every jet bound A of f gives the jet bound a + b A with    *)
(* b < 1, then a / (1 - b) is a jet bound (sup argument).                    *)
(* ------------------------------------------------------------------------- *)

let NS_T46L47_JET_ABSORB = prove
 (`!m t (f:real^M->real^N) a b.
     (?A. ns_jet_bound m t f A) /\ &0 <= b /\ b < &1 /\
     (!A. ns_jet_bound m t f A ==> ns_jet_bound m t f (a + b * A))
     ==> ns_jet_bound m t f (a / (&1 - b))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `A0:real`) STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `S = {norm(iterated_partial l (f:real^M->real^N) x) | l,x |
         ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m /\ x IN t}` THEN
  SUBGOAL_THEN `!B. ns_jet_bound m t (f:real^M->real^N) B <=> !y. y IN S ==> y <= B`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[ns_jet_bound; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `S:real->bool = {}` THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_jet_bound m t (f:real^M->real^N) (sup S)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC ELEMENT_LE_SUP THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sup S <= a + b * sup S` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_SUP_LE THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `sup S <= a / (&1 - b)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_SUB_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `m:num`; `t:real^M->bool`; `f:real^M->real^N`;
                 `sup S`; `a / (&1 - b)`] NS_JET_BOUND_MONO) THEN
  ASM_REWRITE_TAC[LE_REFL]);;

(* ========================================================================= *)
(* Fragment f1: the quadratic form ns_bp_qform through its columns:         *)
(* representation, smoothness, pointwise bound, jet bound and the product   *)
(* rule for partial derivatives.                                             *)
(* ========================================================================= *)

let NS_T46L47_QFORM_COLS = prove
 (`!(q:real^N^N^N) u v.
     ns_bp_qform q u v =
     vsum (1..dimindex(:N))
          (\j. vsum (1..dimindex(:N))
                    (\l. (u$j * v$l) % ((lambda i. q$i$j$l):real^N)))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; ns_bp_qform; LAMBDA_BETA; VSUM_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  BETA_TAC THEN REAL_ARITH_TAC);;

let NS_T46L47_QFORM_FUN = prove
 (`!(q:real^M->real^N^N^N) (u:real^M->real^N) (v:real^M->real^N).
     (\x. ns_bp_qform (q x) (u x) (v x)) =
     (\x. vsum (1..dimindex(:N))
               (\j. vsum (1..dimindex(:N))
                         (\l. drop(lift(u x$j * v x$l)) % ns_t46l47_qcol q j l x)))`,
  REWRITE_TAC[FUN_EQ_THM; NS_T46L47_QFORM_COLS; ns_t46l47_qcol; LIFT_DROP]);;

let NS_T46L47_BILINEAR_DROP_MUL = prove
 (`bilinear (\(a:real^1) (w:real^N). drop a % w)`,
  REWRITE_TAC[bilinear; linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC);;

let NS_T46L47_BILINEAR_LIFT_MUL = prove
 (`!j l. bilinear (\(u:real^N) (v:real^N). lift(u$j * v$l))`,
  REWRITE_TAC[bilinear; linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
  REAL_ARITH_TAC);;

let NS_T46L47_JET_MUL = prove
 (`!m s t (f:real^M->real^1) (g:real^M->real^N) A B.
    open s /\ t SUBSET s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_jet_bound m t f A /\ ns_jet_bound m t g B
    ==> ns_jet_bound m t (\x. drop(f x) % g x) (&2 pow m * A * B)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `\(a:real^1) (w:real^N). drop a % w`; `&1`;
                 `s:real^M->bool`; `t:real^M->bool`; `f:real^M->real^1`;
                 `g:real^M->real^N`; `A:real`; `B:real`] NS_T46L47_JET_BILINEAR) THEN
  ASM_REWRITE_TAC[NS_T46L47_BILINEAR_DROP_MUL; REAL_POS; REAL_MUL_LID;
                  NORM_MUL; GSYM NORM_1; REAL_LE_REFL]);;

let NS_T46L47_JET_LIFT_MUL = prove
 (`!m s t (u:real^M->real^N) (v:real^M->real^N) j l U V.
    open s /\ t SUBSET s /\ smooth_map_on s u /\ smooth_map_on s v /\
    ns_jet_bound m t u U /\ ns_jet_bound m t v V
    ==> ns_jet_bound m t (\x. lift(u x$j * v x$l)) (&2 pow m * U * V)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `\(u:real^N) (v:real^N). lift(u$j * v$l)`; `&1`;
                 `s:real^M->bool`; `t:real^M->bool`; `u:real^M->real^N`;
                 `v:real^M->real^N`; `U:real`; `V:real`] NS_T46L47_JET_BILINEAR) THEN
  ASM_REWRITE_TAC[NS_T46L47_BILINEAR_LIFT_MUL; REAL_POS; REAL_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[NORM_LIFT; REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_ABS_POS; COMPONENT_LE_NORM]);;

let NS_T46L47_QFORM_SMOOTH = prove
 (`!s (q:real^M->real^N^N^N) (u:real^M->real^N) (v:real^M->real^N).
     open s /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on s (ns_t46l47_qcol q j l)) /\
     smooth_map_on s u /\ smooth_map_on s v
     ==> smooth_map_on s (\x. ns_bp_qform (q x) (u x) (v x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46L47_QFORM_FUN] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_SIMP_TAC[ETA_AX] THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\(u:real^N) (v:real^N). lift(u$j * v$l)`;
                 `u:real^M->real^N`; `v:real^M->real^N`] SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
  ASM_REWRITE_TAC[NS_T46L47_BILINEAR_LIFT_MUL]);;

(* Pointwise bound through the column norms.                                 *)
let NS_T46L47_QFORM_BOUND = prove
 (`!(q:real^N^N^N) u v.
     norm(ns_bp_qform q u v) <=
     sum(1..dimindex(:N)) (\j. sum(1..dimindex(:N)) (\l. norm((lambda i. q$i$j$l):real^N))) *
     norm u * norm v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_T46L47_QFORM_COLS] THEN
  REWRITE_TAC[GSYM SUM_RMUL] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_MUL] THEN
  TRANS_TAC REAL_LE_TRANS
   `(norm(u:real^N) * norm(v:real^N)) * norm((lambda i. (q:real^N^N^N)$i$j$l):real^N)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS; COMPONENT_LE_NORM];
    REAL_ARITH_TAC]);;

let NS_T46L47_POW4 = prove
 (`!m Aq U V. &2 pow m * (&2 pow m * U * V) * Aq = &4 pow m * Aq * U * V`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_ARITH `&4 = &2 * &2`; REAL_POW_MUL] THEN
  REAL_ARITH_TAC);;

let NS_T46L47_QFORM_JET = prove
 (`!m s t (q:real^M->real^N^N^N) (u:real^M->real^N) (v:real^M->real^N) Aq U V.
     open s /\ t SUBSET s /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on s (ns_t46l47_qcol q j l) /\
                ns_jet_bound m t (ns_t46l47_qcol q j l) Aq) /\
     smooth_map_on s u /\ smooth_map_on s v /\
     ns_jet_bound m t u U /\ ns_jet_bound m t v V
     ==> ns_jet_bound m t (\x. ns_bp_qform (q x) (u x) (v x))
                          (&(dimindex(:N)) * &(dimindex(:N)) * &4 pow m * Aq * U * V)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46L47_QFORM_FUN] THEN
  SUBGOAL_THEN
   `&(dimindex(:N)) * &(dimindex(:N)) * &4 pow m * Aq * U * V =
    sum(1..dimindex(:N)) (\j. sum(1..dimindex(:N)) (\l. &4 pow m * Aq * U * V))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SUM_CONST_NUMSEG; ADD_SUB] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L47_JET_VSUM THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. 1 <= l /\ l <= dimindex(:N)
        ==> smooth_map_on s (\x. drop(lift((u:real^M->real^N) x$j * (v:real^M->real^N) x$l)) %
                                 ns_t46l47_qcol (q:real^M->real^N^N^N) j l x) /\
            ns_jet_bound m t (\x. drop(lift(u x$j * v x$l)) % ns_t46l47_qcol q j l x)
                         (&4 pow m * Aq * U * V)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `smooth_map_on s (\x. lift((u:real^M->real^N) x$j * (v:real^M->real^N) x$l))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`s:real^M->bool`; `\(u:real^N) (v:real^N). lift(u$j * v$l)`;
                     `u:real^M->real^N`; `v:real^M->real^N`] SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
      ASM_REWRITE_TAC[NS_T46L47_BILINEAR_LIFT_MUL];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    REWRITE_TAC[GSYM NS_T46L47_POW4] THEN
    MATCH_MP_TAC NS_T46L47_JET_MUL THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_T46L47_JET_LIFT_MUL THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG];
    MATCH_MP_TAC NS_T46L47_JET_VSUM THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]]);;

(* Columns of the derivative family.                                         *)
let NS_T46L47_DQ_COL = prove
 (`!i (q:real^M->real^N^N^N) j l.
     1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
     ==> ns_t46l47_qcol (ns_t46l47_dq i q) j l =
         partial_derivative i (ns_t46l47_qcol q j l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^M` THEN
  GEN_REWRITE_TAC LAND_CONV [ns_t46l47_qcol] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ns_t46l47_dq] THEN ASM_SIMP_TAC[LAMBDA_BETA]);;

let NS_T46L47_DQ_SMOOTH = prove
 (`!i s (q:real^M->real^N^N^N).
     open s /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on s (ns_t46l47_qcol q j l))
     ==> (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
                ==> smooth_map_on s (ns_t46l47_qcol (ns_t46l47_dq i q) j l))`,
  SIMP_TAC[NS_T46L47_DQ_COL; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

(* The product rule for the quadratic form.                                  *)
let NS_T46L47_QFORM_PARTIAL = prove
 (`!i s (q:real^M->real^N^N^N) (u:real^M->real^N) (v:real^M->real^N) x.
     open s /\ x IN s /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on s (ns_t46l47_qcol q j l)) /\
     smooth_map_on s u /\ smooth_map_on s v
     ==> partial_derivative i (\x. ns_bp_qform (q x) (u x) (v x)) x =
         ns_bp_qform (ns_t46l47_dq i q x) (u x) (v x) +
         ns_bp_qform (q x) (partial_derivative i u x) (v x) +
         ns_bp_qform (q x) (u x) (partial_derivative i v x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
          ==> smooth_map_on s (\x. lift((u:real^M->real^N) x$j * (v:real^M->real^N) x$l))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`s:real^M->bool`; `\(u:real^N) (v:real^N). lift(u$j * v$l)`;
                   `u:real^M->real^N`; `v:real^M->real^N`] SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
    ASM_REWRITE_TAC[NS_T46L47_BILINEAR_LIFT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
          ==> smooth_map_on s (\x. drop(lift((u:real^M->real^N) x$j * (v:real^M->real^N) x$l)) %
                                   ns_t46l47_qcol (q:real^M->real^N^N^N) j l x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= dimindex(:N)
        ==> smooth_map_on s
             (\x. vsum (1..dimindex(:N))
                    (\l. drop(lift((u:real^M->real^N) x$j * (v:real^M->real^N) x$l)) %
                         ns_t46l47_qcol (q:real^M->real^N^N^N) j l x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG];
    ALL_TAC] THEN
  REWRITE_TAC[NS_T46L47_QFORM_FUN] THEN
  MP_TAC(ISPECL
   [`i:num`;
    `\j x. vsum (1..dimindex(:N))
             (\l. drop(lift((u:real^M->real^N) x$j * (v:real^M->real^N) x$l)) %
                  ns_t46l47_qcol (q:real^M->real^N^N^N) j l x)`;
    `1..dimindex(:N)`; `x:real^M`] PARTIAL_DERIVATIVE_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NS_T46L47_QFORM_COLS] THEN
  REWRITE_TAC[GSYM VSUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  BETA_TAC THEN
  MP_TAC(ISPECL
   [`i:num`;
    `\l x. drop(lift((u:real^M->real^N) x$j * (v:real^M->real^N) x$l)) %
           ns_t46l47_qcol (q:real^M->real^N^N^N) j l x`;
    `1..dimindex(:N)`; `x:real^M`] PARTIAL_DERIVATIVE_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM VSUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  BETA_TAC THEN
  MP_TAC(ISPECL [`i:num`; `\(a:real^1) (w:real^N). drop a % w`;
                 `\x. lift((u:real^M->real^N) x$j * (v:real^M->real^N) x$l)`;
                 `ns_t46l47_qcol (q:real^M->real^N^N^N) j l`; `x:real^M`]
                NS_T46L47_PARTIAL_BILINEAR) THEN
  REWRITE_TAC[NS_T46L47_BILINEAR_DROP_MUL] THEN ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`i:num`; `\(u:real^N) (v:real^N). lift(u$j * v$l)`;
                 `u:real^M->real^N`; `v:real^M->real^N`; `x:real^M`]
                NS_T46L47_PARTIAL_BILINEAR) THEN
  REWRITE_TAC[NS_T46L47_BILINEAR_LIFT_MUL] THEN ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM NS_T46L47_DQ_COL] THEN
  REWRITE_TAC[ns_t46l47_qcol; DROP_ADD; LIFT_DROP] THEN
  VECTOR_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f2: the pointwise problem y + Q(y, y) = dv in the ball of       *)
(* radius r = 1 / (4 kap), kap a bilinear bound of Q: existence (Banach     *)
(* fixed point theorem), uniqueness and the bounds |y| <= 2 |dv|, |y| < r   *)
(* under 8 kap |dv| <= 1 (the paper's 8 beta0^2 kappa0 d0 <= 1, beta0 = 1). *)
(* ========================================================================= *)

let NS_T46L47_QFORM_BILINEAR = prove
 (`!q:real^N^N^N. bilinear (ns_bp_qform q)`,
  GEN_TAC THEN REWRITE_TAC[bilinear; linear] THEN
  SIMP_TAC[CART_EQ; ns_bp_qform; LAMBDA_BETA; VECTOR_ADD_COMPONENT;
           VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[GSYM SUM_ADD_NUMSEG; GSYM SUM_LMUL] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC) THEN
  REAL_ARITH_TAC);;

let NS_T46L47_QDIFF = prove
 (`!(qm:real^N^N^N) y1 y2.
     ns_bp_qform qm y1 y1 - ns_bp_qform qm y2 y2 =
     ns_bp_qform qm (y1 - y2) y1 + ns_bp_qform qm y2 (y1 - y2)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `qm:real^N^N^N` NS_T46L47_QFORM_BILINEAR) THEN
  SIMP_TAC[BILINEAR_LSUB; BILINEAR_RSUB] THEN DISCH_TAC THEN VECTOR_ARITH_TAC);;

let NS_T46L47_KAP_ARITH = prove
 (`!kap r a b. &0 < kap /\ &4 * kap * r = &1 /\ &0 <= a /\ b <= r
               ==> kap * a * b <= a / &4 /\ kap * b * a <= a / &4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `kap * a * r = a / &4` ASSUME_TAC THENL
   [SUBGOAL_THEN `kap * a * r = (a * (&4 * kap * r)) / &4` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ASM_REWRITE_TAC[REAL_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `kap * a * b <= kap * a * r` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `kap * b * a = kap * a * b` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NS_T46L47_PTWISE_LIP = prove
 (`!(qm:real^N^N^N) kap r y1 y2.
     &0 < kap /\ &4 * kap * r = &1 /\
     (!u v. norm(ns_bp_qform qm u v) <= kap * norm u * norm v) /\
     norm y1 <= r /\ norm y2 <= r
     ==> norm(ns_bp_qform qm y1 y1 - ns_bp_qform qm y2 y2) <= norm(y1 - y2) / &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46L47_QDIFF] THEN
  TRANS_TAC REAL_LE_TRANS
   `kap * norm(y1 - y2:real^N) * norm(y1:real^N) +
    kap * norm(y2:real^N) * norm(y1 - y2:real^N)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `norm(a:real^N) <= x /\ norm(b:real^N) <= y ==> norm(a + b) <= x + y`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kap:real`; `r:real`; `norm(y1 - y2:real^N)`; `norm(y1:real^N)`]
         NS_T46L47_KAP_ARITH) THEN
  MP_TAC(ISPECL [`kap:real`; `r:real`; `norm(y1 - y2:real^N)`; `norm(y2:real^N)`]
         NS_T46L47_KAP_ARITH) THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC);;

let NS_T46L47_PTWISE_SELF = prove
 (`!(qm:real^N^N^N) kap r y.
     &0 < kap /\ &4 * kap * r = &1 /\
     (!u v. norm(ns_bp_qform qm u v) <= kap * norm u * norm v) /\
     norm y <= r
     ==> norm(ns_bp_qform qm y y) <= norm y / &4`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `kap * norm(y:real^N) * norm(y:real^N)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`kap:real`; `r:real`; `norm(y:real^N)`; `norm(y:real^N)`]
         NS_T46L47_KAP_ARITH) THEN
  ASM_SIMP_TAC[NORM_POS_LE]);;

let NS_T46L47_PTWISE = prove
 (`!(qm:real^N^N^N) (dv:real^N) kap r.
     &0 < kap /\ &4 * kap * r = &1 /\
     (!u v. norm(ns_bp_qform qm u v) <= kap * norm u * norm v) /\
     &8 * kap * norm dv <= &1
     ==> (?y. norm y <= r /\ y + ns_bp_qform qm y y = dv) /\
         (!y1 y2. norm y1 <= r /\ norm y2 <= r /\
                  y1 + ns_bp_qform qm y1 y1 = dv /\ y2 + ns_bp_qform qm y2 y2 = dv
                  ==> y1 = y2) /\
         (!y. norm y <= r /\ y + ns_bp_qform qm y y = dv
              ==> norm y <= &2 * norm dv /\ norm y < r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [SUBGOAL_THEN `r = inv(&4 * kap)` SUBST1_TAC THENL
     [UNDISCH_TAC `&4 * kap * r = &1` THEN UNDISCH_TAC `&0 < kap` THEN
      CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * norm(dv:real^N) <= r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`&2 * norm(dv:real^N)`; `r:real`; `&4 * kap`] REAL_LE_LMUL_EQ) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `&8 * kap * norm(dv:real^N) <= &1` THEN
    UNDISCH_TAC `&4 * kap * r = &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2:real^N. norm y1 <= r /\ norm y2 <= r
                   ==> norm(ns_bp_qform (qm:real^N^N^N) y1 y1 - ns_bp_qform qm y2 y2)
                       <= norm(y1 - y2) / &2`
  (LABEL_TAC "lip") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L47_PTWISE_LIP THEN
    MAP_EVERY EXISTS_TAC [`kap:real`; `r:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:real^N. norm y <= r ==> norm(ns_bp_qform (qm:real^N^N^N) y y) <= norm y / &4`
  (LABEL_TAC "self") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L47_PTWISE_SELF THEN
    MAP_EVERY EXISTS_TAC [`kap:real`; `r:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\y:real^N. dv - ns_bp_qform (qm:real^N^N^N) y y`;
                   `cball(vec 0:real^N,r)`; `&1 / &2`] BANACH_FIX) THEN
    REWRITE_TAC[COMPLETE_EQ_CLOSED; CLOSED_CBALL; CBALL_EQ_EMPTY; SUBSET;
                FORALL_IN_IMAGE; IN_CBALL_0; dist] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC;
        REAL_ARITH_TAC;
        X_GEN_TAC `y:real^N` THEN DISCH_TAC THEN
        USE_THEN "self" (MP_TAC o SPEC `y:real^N`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `norm(y:real^N) <= r` THEN
        UNDISCH_TAC `&2 * norm(dv:real^N) <= r` THEN
        NORM_ARITH_TAC;
        MAP_EVERY X_GEN_TAC [`y1:real^N`; `y2:real^N`] THEN STRIP_TAC THEN
        USE_THEN "lip" (MP_TAC o SPECL [`y2:real^N`; `y1:real^N`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[VECTOR_ARITH `(dv - a) - (dv - b):real^N = b - a`] THEN
        REWRITE_TAC[NORM_SUB] THEN REAL_ARITH_TAC];
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:real^N` STRIP_ASSUME_TAC o CONJUNCT1) THEN
      EXISTS_TAC `y:real^N` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `dv - ns_bp_qform (qm:real^N^N^N) y y = y` THEN VECTOR_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`y1:real^N`; `y2:real^N`] THEN STRIP_TAC THEN
    USE_THEN "lip" (MP_TAC o SPECL [`y1:real^N`; `y2:real^N`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_bp_qform (qm:real^N^N^N) y1 y1 - ns_bp_qform qm y2 y2 = --(y1 - y2:real^N)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `y1 + ns_bp_qform (qm:real^N^N^N) y1 y1 = dv` THEN
      UNDISCH_TAC `y2 + ns_bp_qform (qm:real^N^N^N) y2 y2 = dv` THEN
      VECTOR_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[NORM_NEG] THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[GSYM VECTOR_SUB_EQ] THEN REWRITE_TAC[GSYM NORM_EQ_0] THEN
    MP_TAC(ISPEC `y1 - y2:real^N` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `y:real^N` THEN STRIP_TAC THEN
    USE_THEN "self" (MP_TAC o SPEC `y:real^N`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `norm(y:real^N) <= norm(dv:real^N) + norm(ns_bp_qform (qm:real^N^N^N) y y)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `y:real^N = dv - ns_bp_qform (qm:real^N^N^N) y y`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [UNDISCH_TAC `y + ns_bp_qform (qm:real^N^N^N) y y = dv` THEN VECTOR_ARITH_TAC;
        NORM_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPEC `dv:real^N` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f3: smoothness of the pointwise solution.  The map              *)
(* phi(x, y) = (x, y + Q_x(y, y)) is smooth with invertible derivative at   *)
(* (x0, c(x0)) when 4 kap |c(x0)| <= 1; its smooth local inverse            *)
(* (SMOOTH_INVERSE_FUNCTION_THEOREM of ns_smooth.ml) gives a smooth local   *)
(* solution, which equals c near x0 by uniqueness in the ball.              *)
(* ========================================================================= *)

let NS_T46L47_PHI_SMOOTH = prove
 (`!(q:real^M->real^N^N^N) O.
     open O /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on O (ns_t46l47_qcol q j l))
     ==> smooth_map_on (O PCROSS (:real^N)) (ns_t46l47_phi q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open((O:real^M->bool) PCROSS (:real^N))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[OPEN_PCROSS; OPEN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_t46l47_phi (q:real^M->real^N^N^N) =
    (\z. pastecart (fstcart z)
                   (sndcart z + ns_bp_qform (q (fstcart z)) (sndcart z) (sndcart z)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_t46l47_phi]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on ((O:real^M->bool) PCROSS (:real^N)) (fstcart:real^(M,N)finite_sum->real^M) /\
    smooth_map_on ((O:real^M->bool) PCROSS (:real^N)) (sndcart:real^(M,N)finite_sum->real^N)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[smooth_map_on] THEN CONJ_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    ASM_REWRITE_TAC[LINEAR_FSTCART; LINEAR_SNDCART];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MP_TAC(ISPECL [`(O:real^M->bool) PCROSS (:real^N)`;
                 `\z:real^(M,N)finite_sum. (q:real^M->real^N^N^N) (fstcart z)`;
                 `sndcart:real^(M,N)finite_sum->real^N`;
                 `sndcart:real^(M,N)finite_sum->real^N`] NS_T46L47_QFORM_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_t46l47_qcol (\z:real^(M,N)finite_sum. (q:real^M->real^N^N^N) (fstcart z)) j l =
    ns_t46l47_qcol q j l o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_t46l47_qcol]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `O:real^M->bool` THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS; FSTCART_PASTECART] THEN
  SIMP_TAC[]);;

let NS_T46L47_PHI_DET = prove
 (`!(q:real^M->real^N^N^N) O x0 y0 kap r.
     open O /\ x0 IN O /\ &0 < kap /\ &4 * kap * r = &1 /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on O (ns_t46l47_qcol q j l)) /\
     (!u v. norm(ns_bp_qform (q x0) u v) <= kap * norm u * norm v) /\
     norm y0 <= r
     ==> ~(det(matrix(frechet_derivative (ns_t46l47_phi q)
                                         (at (pastecart x0 y0)))) = &0)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `D = frechet_derivative (ns_t46l47_phi (q:real^M->real^N^N^N))
                           (at (pastecart (x0:real^M) (y0:real^N)))` THEN
  SUBGOAL_THEN
   `ns_t46l47_phi (q:real^M->real^N^N^N) differentiable (at (pastecart x0 y0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(O:real^M->bool) PCROSS (:real^N)` THEN
    ASM_SIMP_TAC[NS_T46L47_PHI_SMOOTH; OPEN_PCROSS; OPEN_UNIV; PASTECART_IN_PCROSS;
                 IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ns_t46l47_phi (q:real^M->real^N^N^N) has_derivative D) (at (pastecart x0 y0))`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]; ALL_TAC] THEN
  SUBGOAL_THEN `linear(D:real^(M,N)finite_sum->real^(M,N)finite_sum)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. fstcart((D:real^(M,N)finite_sum->real^(M,N)finite_sum) h) = fstcart h`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(fstcart:real^(M,N)finite_sum->real^M) o
      (D:real^(M,N)finite_sum->real^(M,N)finite_sum) = fstcart`
    MP_TAC THENL
     [MATCH_MP_TAC FRECHET_DERIVATIVE_UNIQUE_AT THEN
      EXISTS_TAC `fstcart:real^(M,N)finite_sum->real^M` THEN
      EXISTS_TAC `pastecart (x0:real^M) (y0:real^N)` THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(fstcart:real^(M,N)finite_sum->real^M) =
          fstcart o ns_t46l47_phi (q:real^M->real^N^N^N)`
        (fun th -> GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [th]) THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_t46l47_phi; FSTCART_PASTECART]; ALL_TAC] THEN
        MATCH_MP_TAC DIFF_CHAIN_AT THEN
        ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR; LINEAR_FSTCART];
        SIMP_TAC[HAS_DERIVATIVE_LINEAR; LINEAR_FSTCART]];
      REWRITE_TAC[FUN_EQ_THM; o_THM] THEN DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:real^N. (D:real^(M,N)finite_sum->real^(M,N)finite_sum) (pastecart (vec 0) h) =
               pastecart (vec 0) (h + ns_bp_qform ((q:real^M->real^N^N^N) x0) y0 h +
                                  ns_bp_qform (q x0) h y0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(D:real^(M,N)finite_sum->real^(M,N)finite_sum) o (\h:real^N. pastecart (vec 0) h) =
      (\h. pastecart (vec 0) (h + ns_bp_qform ((q:real^M->real^N^N^N) x0) y0 h +
                              ns_bp_qform (q x0) h y0))`
    MP_TAC THENL
     [MATCH_MP_TAC FRECHET_DERIVATIVE_UNIQUE_AT THEN
      EXISTS_TAC
       `\y:real^N. pastecart (x0:real^M) (y + ns_bp_qform ((q:real^M->real^N^N^N) x0) y y)` THEN
      EXISTS_TAC `y0:real^N` THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\y:real^N. pastecart (x0:real^M) (y + ns_bp_qform ((q:real^M->real^N^N^N) x0) y y)) =
          ns_t46l47_phi q o (\y. pastecart x0 y)`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_t46l47_phi; FSTCART_PASTECART;
                      SNDCART_PASTECART];
          ALL_TAC] THEN
        MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`at (y0:real^N)`; `\y:real^N. (x0:real^M)`; `\y:real^N. y`;
                       `\h:real^N. vec 0:real^M`; `\h:real^N. h`]
                      HAS_DERIVATIVE_PASTECART) THEN
        REWRITE_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_ID];
        MP_TAC(ISPECL [`at (y0:real^N)`; `\y:real^N. (x0:real^M)`;
                       `\y:real^N. y + ns_bp_qform ((q:real^M->real^N^N^N) x0) y y`;
                       `\h:real^N. vec 0:real^M`;
                       `\h:real^N. h + ns_bp_qform ((q:real^M->real^N^N^N) x0) y0 h +
                                   ns_bp_qform (q x0) h y0`]
                      HAS_DERIVATIVE_PASTECART) THEN
        REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_DERIVATIVE_ID] THEN
        MP_TAC(ISPECL [`ns_bp_qform ((q:real^M->real^N^N^N) x0)`; `\y:real^N. y`;
                       `\y:real^N. y`; `\h:real^N. h`; `\h:real^N. h`; `y0:real^N`]
                      HAS_DERIVATIVE_BILINEAR_AT) THEN
        REWRITE_TAC[HAS_DERIVATIVE_ID; NS_T46L47_QFORM_BILINEAR]];
      REWRITE_TAC[FUN_EQ_THM; o_THM] THEN DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `det(matrix(D:real^(M,N)finite_sum->real^(M,N)finite_sum)) = &0` THEN
  REWRITE_TAC[GSYM HOMOGENEOUS_LINEAR_EQUATIONS_DET] THEN
  ASM_SIMP_TAC[MATRIX_WORKS] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:real^(M,N)finite_sum` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `fstcart(z:real^(M,N)finite_sum) = vec 0` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `fstcart:real^(M,N)finite_sum->real^M`
      (ASSUME `(D:real^(M,N)finite_sum->real^(M,N)finite_sum) z = vec 0`)) THEN
    ASM_REWRITE_TAC[FSTCART_VEC];
    ALL_TAC] THEN
  ABBREV_TAC `h2 = sndcart(z:real^(M,N)finite_sum)` THEN
  SUBGOAL_THEN `z:real^(M,N)finite_sum = pastecart (vec 0) h2` SUBST_ALL_TAC THENL
   [EXPAND_TAC "h2" THEN
    UNDISCH_TAC `fstcart(z:real^(M,N)finite_sum) = vec 0` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
    REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h2 + ns_bp_qform ((q:real^M->real^N^N^N) x0) y0 h2 + ns_bp_qform (q x0) h2 y0 = vec 0`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(D:real^(M,N)finite_sum->real^(M,N)finite_sum) (pastecart (vec 0) (h2:real^N)) = vec 0` THEN
    ASM_REWRITE_TAC[PASTECART_EQ_VEC];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(h2:real^N) <= norm h2 / &4 + norm h2 / &4` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `kap * norm(y0:real^N) * norm(h2:real^N) + kap * norm h2 * norm y0` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `h2 + ns_bp_qform ((q:real^M->real^N^N^N) x0) y0 h2 + ns_bp_qform (q x0) h2 y0 = vec 0` THEN
      MATCH_MP_TAC(NORM_ARITH
       `norm a <= x /\ norm b <= y ==> h + a + b = vec 0 ==> norm(h:real^N) <= x + y`) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`kap:real`; `r:real`; `norm(h2:real^N)`; `norm(y0:real^N)`]
             NS_T46L47_KAP_ARITH) THEN
      ASM_REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `h2:real^N = vec 0` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NORM_LE_0] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(pastecart (vec 0) (h2:real^N) = vec 0:real^(M,N)finite_sum)` THEN
  ASM_REWRITE_TAC[PASTECART_VEC]);;

(* The local step: near each point the solution is a smooth local solution. *)
let NS_T46L47_SOL_LOCAL = prove
 (`!(q:real^M->real^N^N^N) O (d:real^M->real^N) U c kap r x0.
     open O /\ open U /\ U SUBSET O /\ &0 < kap /\ &4 * kap * r = &1 /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on O (ns_t46l47_qcol q j l)) /\
     smooth_map_on U d /\
     (!x u v. x IN U ==> norm(ns_bp_qform (q x) u v) <= kap * norm u * norm v) /\
     (!x. x IN U ==> norm(c x) < r /\ c x + ns_bp_qform (q x) (c x) (c x) = d x) /\
     (!x y. x IN U /\ norm y <= r /\ y + ns_bp_qform (q x) y y = d x ==> y = c x) /\
     x0 IN U
     ==> ?V. open V /\ x0 IN V /\ V SUBSET U /\ smooth_map_on V c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x0:real^M) IN O` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((c:real^M->real^N) x0) < r /\
    c x0 + ns_bp_qform ((q:real^M->real^N^N^N) x0) (c x0) (c x0) = (d:real^M->real^N) x0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_t46l47_phi (q:real^M->real^N^N^N)`;
                 `(O:real^M->bool) PCROSS (:real^N)`;
                 `pastecart (x0:real^M) ((c:real^M->real^N) x0)`]
                SMOOTH_INVERSE_FUNCTION_THEOREM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_PCROSS; OPEN_UNIV; PASTECART_IN_PCROSS; IN_UNIV;
                 NS_T46L47_PHI_SMOOTH] THEN
    MATCH_MP_TAC NS_T46L47_PHI_DET THEN
    MAP_EVERY EXISTS_TAC [`O:real^M->bool`; `kap:real`; `r:real`] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[diffeomorphism_on] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real^(M,N)finite_sum->bool`
   (X_CHOOSE_THEN `u:real^(M,N)finite_sum->bool`
    (X_CHOOSE_THEN `g:real^(M,N)finite_sum->real^(M,N)finite_sum` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ns_t46l47_phi (q:real^M->real^N^N^N) (pastecart x0 ((c:real^M->real^N) x0)) =
    pastecart x0 ((d:real^M->real^N) x0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_t46l47_phi; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on U (\x:real^M. pastecart x ((d:real^M->real^N) x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; ETA_AX];
    ALL_TAC] THEN
  ABBREV_TAC
   `V1 = {x:real^M | x IN U /\ pastecart x ((d:real^M->real^N) x) IN u}` THEN
  SUBGOAL_THEN `open(V1:real^M->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "V1" THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    ALL_TAC] THEN
  SUBGOAL_THEN `(V1:real^M->bool) SUBSET U` ASSUME_TAC THENL
   [EXPAND_TAC "V1" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on V1
      (\x:real^M. sndcart((g:real^(M,N)finite_sum->real^(M,N)finite_sum)
                            (pastecart x ((d:real^M->real^N) x))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\x:real^M. sndcart((g:real^(M,N)finite_sum->real^(M,N)finite_sum)
                            (pastecart x ((d:real^M->real^N) x)))) =
      sndcart o (g o (\x. pastecart x (d x)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SNDCART_OPEN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `u:real^(M,N)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "V1" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `U:real^M->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `V = {x:real^M | x IN V1 /\
                    sndcart((g:real^(M,N)finite_sum->real^(M,N)finite_sum)
                              (pastecart x ((d:real^M->real^N) x))) IN ball(vec 0,r)}` THEN
  EXISTS_TAC `V:real^M->bool` THEN
  SUBGOAL_THEN `(V:real^M->bool) SUBSET V1` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN SET_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "V" THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; OPEN_BALL];
    EXPAND_TAC "V" THEN EXPAND_TAC "V1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `(g:real^(M,N)finite_sum->real^(M,N)finite_sum) (pastecart x0 ((d:real^M->real^N) x0)) =
      pastecart x0 ((c:real^M->real^N) x0) /\
      pastecart x0 ((d:real^M->real^N) x0) IN (u:real^(M,N)finite_sum->bool)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ns_t46l47_phi (q:real^M->real^N^N^N) (pastecart x0 ((c:real^M->real^N) x0)) =
                   pastecart x0 ((d:real^M->real^N) x0)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SNDCART_PASTECART; IN_BALL_0];
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC
   `\x:real^M. sndcart((g:real^(M,N)finite_sum->real^(M,N)finite_sum)
                         (pastecart x ((d:real^M->real^N) x)))` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "V" THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; OPEN_BALL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V1:real^M->bool` THEN
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `(x:real^M) IN V1 /\ x IN U` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `pastecart (x:real^M) ((d:real^M->real^N) x) IN u` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^M) IN V1` THEN EXPAND_TAC "V1" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(sndcart((g:real^(M,N)finite_sum->real^(M,N)finite_sum)
                   (pastecart x ((d:real^M->real^N) x)))) < r`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^M) IN V` THEN EXPAND_TAC "V" THEN
    REWRITE_TAC[IN_ELIM_THM; IN_BALL_0] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = (g:real^(M,N)finite_sum->real^(M,N)finite_sum) (pastecart x ((d:real^M->real^N) x))` THEN
  SUBGOAL_THEN
   `ns_t46l47_phi (q:real^M->real^N^N^N) w = pastecart x ((d:real^M->real^N) x)`
  MP_TAC THENL [EXPAND_TAC "w" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_t46l47_phi; PASTECART_INJ] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ASSUME
   `!x y. x IN U /\ norm y <= r /\
          y + ns_bp_qform ((q:real^M->real^N^N^N) x) y y = (d:real^M->real^N) x
          ==> y = (c:real^M->real^N) x`) THEN
  ASM_MESON_TAC[REAL_LT_IMP_LE]);;

let NS_T46L47_SOL_SMOOTH = prove
 (`!(q:real^M->real^N^N^N) O (d:real^M->real^N) U c kap r.
     open O /\ open U /\ U SUBSET O /\ &0 < kap /\ &4 * kap * r = &1 /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on O (ns_t46l47_qcol q j l)) /\
     smooth_map_on U d /\
     (!x u v. x IN U ==> norm(ns_bp_qform (q x) u v) <= kap * norm u * norm v) /\
     (!x. x IN U ==> norm(c x) < r /\ c x + ns_bp_qform (q x) (c x) (c x) = d x) /\
     (!x y. x IN U /\ norm y <= r /\ y + ns_bp_qform (q x) y y = d x ==> y = c x)
     ==> smooth_map_on U c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN] THEN
  X_GEN_TAC `x0:real^M` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:real^M->real^N^N^N`; `O:real^M->bool`; `d:real^M->real^N`;
                 `U:real^M->bool`; `c:real^M->real^N`; `kap:real`; `r:real`; `x0:real^M`]
                NS_T46L47_SOL_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[smooth_map_on]);;

(* ========================================================================= *)
(* Fragment f4: jet bounds of the solution by induction on the order.  The  *)
(* derivative c' solves c' = d' - (Q'(c, c) + Q(c', c) + Q(c, c')), whose   *)
(* top-order part has the small coefficient |c| <= C eps; absorption        *)
(* (NS_T46L47_JET_ABSORB) then bounds the jets of c' by a constant times    *)
(* eps.  This replaces the C^k contraction of the paper and the Lean.       *)
(* ========================================================================= *)

let NS_T46L47_COLS_JET = prove
 (`!(q:real^M->real^N^N^N) s t m.
     open s /\ compact t /\ t SUBSET s /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on s (ns_t46l47_qcol q j l))
     ==> ?A. &0 <= A /\
             !j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
                   ==> ns_jet_bound m t (ns_t46l47_qcol q j l) A`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\j A. !l. 1 <= l /\ l <= dimindex(:N)
               ==> ns_jet_bound m t (ns_t46l47_qcol (q:real^M->real^N^N^N) j l) A`;
    `1..dimindex(:N)`] NS_T46L47_FINITE_UNIFORM) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`\l A. ns_jet_bound m t (ns_t46l47_qcol (q:real^M->real^N^N^N) j l) A`;
        `1..dimindex(:N)`] NS_T46L47_FINITE_UNIFORM) THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
          MP_TAC(ISPECL [`ns_t46l47_qcol (q:real^M->real^N^N^N) j l`; `s:real^M->bool`;
                         `t:real^M->bool`] NS_T46L47_COMPACT_JET) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o SPEC `m:num`)];
          MESON_TAC[NS_JET_BOUND_LE]];
        MESON_TAC[]];
      MESON_TAC[NS_JET_BOUND_LE]];
    MESON_TAC[]]);;

(* The derivative identity on U.                                             *)
let NS_T46L47_DERIV_ID = prove
 (`!i (q:real^M->real^N^N^N) O U (c:real^M->real^N) d.
     open O /\ open U /\ U SUBSET O /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on O (ns_t46l47_qcol q j l)) /\
     smooth_map_on U c /\ smooth_map_on U d /\
     (!x. x IN U ==> c x + ns_bp_qform (q x) (c x) (c x) = d x)
     ==> !x. x IN U
             ==> partial_derivative i c x =
                 partial_derivative i d x -
                 (ns_bp_qform (ns_t46l47_dq i q x) (c x) (c x) +
                  ns_bp_qform (q x) (partial_derivative i c x) (c x) +
                  ns_bp_qform (q x) (c x) (partial_derivative i c x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
          ==> smooth_map_on U (ns_t46l47_qcol (q:real^M->real^N^N^N) j l)`
  ASSUME_TAC THENL [ASM_MESON_TAC[SMOOTH_MAP_ON_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on U (\x. ns_bp_qform ((q:real^M->real^N^N^N) x)
                                     ((c:real^M->real^N) x) (c x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L47_QFORM_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative i (\x. (c:real^M->real^N) x +
                              ns_bp_qform ((q:real^M->real^N^N^N) x) (c x) (c x)) x =
    partial_derivative i (d:real^M->real^N) x`
  MP_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `U:real^M->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `c:real^M->real^N`;
                 `\x. ns_bp_qform ((q:real^M->real^N^N^N) x) ((c:real^M->real^N) x) (c x)`;
                 `x:real^M`] PARTIAL_DERIVATIVE_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `U:real^M->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MP_TAC(ISPECL [`i:num`; `U:real^M->bool`; `q:real^M->real^N^N^N`;
                 `c:real^M->real^N`; `c:real^M->real^N`; `x:real^M`]
                NS_T46L47_QFORM_PARTIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC VECTOR_ARITH);;

(* The jet bound of c' in terms of an assumed jet bound A of c'.            *)
let NS_T46L47_DERIV_JET = prove
 (`!i (q:real^M->real^N^N^N) O t U (c:real^M->real^N) d m Aq Aq' Cm eps A.
     open O /\ open U /\ t SUBSET U /\ U SUBSET O /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on O (ns_t46l47_qcol q j l) /\
                ns_jet_bound m t (ns_t46l47_qcol q j l) Aq /\
                ns_jet_bound m t (ns_t46l47_qcol (ns_t46l47_dq i q) j l) Aq') /\
     smooth_map_on U c /\ smooth_map_on U d /\
     (!x. x IN U ==> c x + ns_bp_qform (q x) (c x) (c x) = d x) /\
     ns_jet_bound m t (partial_derivative i d) eps /\
     ns_jet_bound m t c (Cm * eps) /\
     ns_jet_bound m t (partial_derivative i c) A
     ==> ns_jet_bound m t (partial_derivative i c)
           (eps +
            &(dimindex(:N)) * &(dimindex(:N)) * &4 pow m * Aq' * (Cm * eps) * (Cm * eps) +
            &(dimindex(:N)) * &(dimindex(:N)) * &4 pow m * Aq * A * (Cm * eps) +
            &(dimindex(:N)) * &(dimindex(:N)) * &4 pow m * Aq * (Cm * eps) * A)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
          ==> smooth_map_on U (ns_t46l47_qcol (q:real^M->real^N^N^N) j l) /\
              smooth_map_on U (ns_t46l47_qcol (ns_t46l47_dq i q) j l)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SMOOTH_MAP_ON_SUBSET];
      ASM_SIMP_TAC[NS_T46L47_DQ_COL] THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
      ASM_MESON_TAC[SMOOTH_MAP_ON_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on U (partial_derivative i (c:real^M->real^N)) /\
    smooth_map_on U (partial_derivative i (d:real^M->real^N))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on U (\x. ns_bp_qform (ns_t46l47_dq i (q:real^M->real^N^N^N) x)
                                     ((c:real^M->real^N) x) (c x)) /\
    smooth_map_on U (\x. ns_bp_qform ((q:real^M->real^N^N^N) x)
                                     (partial_derivative i (c:real^M->real^N) x) (c x)) /\
    smooth_map_on U (\x. ns_bp_qform ((q:real^M->real^N^N^N) x)
                                     ((c:real^M->real^N) x) (partial_derivative i c x))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46L47_QFORM_SMOOTH THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L47_JET_EQ THEN EXISTS_TAC `U:real^M->bool` THEN
  EXISTS_TAC
   `\x. partial_derivative i (d:real^M->real^N) x -
        (ns_bp_qform (ns_t46l47_dq i (q:real^M->real^N^N^N) x)
                     ((c:real^M->real^N) x) (c x) +
         ns_bp_qform (q x) (partial_derivative i c x) (c x) +
         ns_bp_qform (q x) (c x) (partial_derivative i c x))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`i:num`; `q:real^M->real^N^N^N`; `O:real^M->bool`; `U:real^M->bool`;
                   `c:real^M->real^N`; `d:real^M->real^N`] NS_T46L47_DERIV_ID) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L47_JET_SUB THEN EXISTS_TAC `U:real^M->bool` THEN
  ASM_SIMP_TAC[ETA_AX; SMOOTH_MAP_ON_ADD_OPEN] THEN
  MATCH_MP_TAC NS_T46L47_JET_ADD THEN EXISTS_TAC `U:real^M->bool` THEN
  ASM_SIMP_TAC[ETA_AX; SMOOTH_MAP_ON_ADD_OPEN] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L47_QFORM_JET THEN EXISTS_TAC `U:real^M->bool` THEN
    ASM_SIMP_TAC[ETA_AX];
    MATCH_MP_TAC NS_T46L47_JET_ADD THEN EXISTS_TAC `U:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_T46L47_QFORM_JET THEN EXISTS_TAC `U:real^M->bool` THEN
    ASM_SIMP_TAC[ETA_AX]]);;

let NS_T46L47_ABSORB_ARITH = prove
 (`!a b. &0 <= a /\ &0 <= b /\ b <= &1 / &2 ==> a / (&1 - b) <= &2 * a`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `b <= &1 / &2 ==> &0 < &1 - b`] THEN
  MP_TAC(ISPECL [`a:real`; `b:real`; `&1 / &2`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_T46L47_STEP_ARITH = prove
 (`!eps K. &0 <= eps /\ eps <= &1 /\ &0 <= K
           ==> eps + K * eps * eps <= (&1 + K) * eps`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `eps * eps <= eps * &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `K * eps * eps <= K * eps * &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L47_SMALL_ARITH = prove
 (`!X eps. &0 <= X /\ &0 <= eps /\ eps <= &1 / (&4 * X + &1)
           ==> &2 * X * eps <= &1 / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `eps * (&4 * X + &1) <= &1` ASSUME_TAC THENL
   [UNDISCH_TAC `eps <= &1 / (&4 * X + &1)` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 <= X ==> &0 < &4 * X + &1`];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L47_NONNEG_PROD = prove
 (`!m Aq Cm. &0 <= Aq /\ &0 <= Cm
             ==> &0 <= &(dimindex(:N)) * &(dimindex(:N)) * &4 pow m * Aq * Cm /\
                 &0 <= &(dimindex(:N)) * &(dimindex(:N)) * &4 pow m * Aq * Cm * Cm`,
  REPEAT STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[REAL_POS; REAL_POW_LE]);;

let NS_T46L47_JETS = prove
 (`!(q:real^1->real^N^N^N) O t k.
     open O /\ compact t /\ ~(t = {}) /\ t SUBSET O /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on O (ns_t46l47_qcol q j l))
     ==> !m. m <= k
             ==> ?C del. &0 < del /\ &0 <= C /\
                   !c d U eps.
                     open U /\ t SUBSET U /\ U SUBSET O /\
                     smooth_map_on U c /\ smooth_map_on U d /\
                     (!x. x IN U ==> c x + ns_bp_qform (q x) (c x) (c x) = d x) /\
                     ns_jet_bound k t d eps /\ ns_jet_bound 0 t c (&2 * eps) /\
                     eps <= del
                     ==> ns_jet_bound m t c (C * eps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`&2`; `&1`] THEN
    REWRITE_TAC[REAL_LT_01; REAL_POS] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cm:real` (X_CHOOSE_THEN `dm:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`q:real^1->real^N^N^N`; `O:real^1->bool`; `t:real^1->bool`; `m:num`]
                NS_T46L47_COLS_JET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Aq:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ns_t46l47_dq 1 (q:real^1->real^N^N^N)`; `O:real^1->bool`;
                 `t:real^1->bool`; `m:num`] NS_T46L47_COLS_JET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L47_DQ_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Aq':real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m:num`; `Aq:real`; `Cm:real`] NS_T46L47_NONNEG_PROD) THEN
  MP_TAC(ISPECL [`m:num`; `Aq':real`; `Cm:real`] NS_T46L47_NONNEG_PROD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `K = &(dimindex(:N)) * &(dimindex(:N)) * &4 pow m * Aq' * Cm * Cm` THEN
  ABBREV_TAC `Y = &(dimindex(:N)) * &(dimindex(:N)) * &4 pow m * Aq * Cm` THEN
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `max Cm (&2 * (&1 + K))` THEN
  EXISTS_TAC `min dm (min (&1) (&1 / (&4 * Y + &1)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN; REAL_LT_01] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:real^1->real^N`; `d:real^1->real^N`; `U:real^1->bool`;
                       `eps:real`] THEN
  REWRITE_TAC[REAL_LE_MIN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= eps` ASSUME_TAC THENL
   [UNDISCH_TAC `~(t:real^1->bool = {})` THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `x0:real^1`) THEN
    MP_TAC(ISPECL [`0`; `t:real^1->bool`; `c:real^1->real^N`; `&2 * eps`; `x0:real^1`]
                  NS_T46L47_JET_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_jet_bound m t (c:real^1->real^N) (Cm * eps)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `d:real^1->real^N` THEN
    EXISTS_TAC `U:real^1->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_jet_bound m t (partial_derivative 1 (d:real^1->real^N)) eps`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L47_JET_PARTIAL THEN REWRITE_TAC[DIMINDEX_1; LE_REFL] THEN
    MATCH_MP_TAC NS_JET_BOUND_MONO THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `eps:real`] THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_jet_bound m t (partial_derivative 1 (c:real^1->real^N)) (&2 * (&1 + K) * eps)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:num`; `t:real^1->bool`; `partial_derivative 1 (c:real^1->real^N)`;
                   `eps + K * eps * eps`; `&2 * Y * eps`] NS_T46L47_JET_ABSORB) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`partial_derivative 1 (c:real^1->real^N)`; `U:real^1->bool`;
                       `t:real^1->bool`] NS_T46L47_COMPACT_JET) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
          DISCH_THEN(ACCEPT_TAC o SPEC `m:num`)];
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`Y:real`; `eps:real`] NS_T46L47_SMALL_ARITH) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        X_GEN_TAC `A:real` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`1`; `q:real^1->real^N^N^N`; `O:real^1->bool`; `t:real^1->bool`;
                       `U:real^1->bool`; `c:real^1->real^N`; `d:real^1->real^N`;
                       `m:num`; `Aq:real`; `Aq':real`; `Cm:real`; `eps:real`; `A:real`]
                      NS_T46L47_DERIV_JET) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
        FIRST_ASSUM(fun th -> EXISTS_TAC (rand(concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        MAP_EVERY EXPAND_TAC ["K"; "Y"] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
    EXISTS_TAC `(eps + K * eps * eps) / (&1 - &2 * Y * eps)` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `&2 * (eps + K * eps * eps)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L47_ABSORB_ARITH THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]);
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_T46L47_SMALL_ARITH THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`eps:real`; `K:real`] NS_T46L47_STEP_ARITH) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NS_JET_BOUND_SUC; DIMINDEX_1] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:num`; `0`; `t:real^1->bool`; `c:real^1->real^N`; `Cm * eps`;
                   `Cm * eps`] NS_JET_BOUND_MONO) THEN
    ASM_REWRITE_TAC[LE_0; REAL_LE_REFL; NS_JET_BOUND_0] THEN
    DISCH_THEN(MP_TAC o SPEC `x:real^1`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_THEN(fun th ->
      SUBST1_TAC(ARITH_RULE `1 <= i /\ i <= 1 ==> i = 1` |> C MP th)) THEN
    MATCH_MP_TAC NS_JET_BOUND_LE THEN
    EXISTS_TAC `&2 * (&1 + K) * eps` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f5: the core statement for B = identity, on a nonempty compact  *)
(* t in real^1 (in f6 t = [-1, 1]): a uniform bilinear bound kap on an open *)
(* neighbourhood, the pointwise solution c(x) in the ball of radius         *)
(* 1 / (4 kap), its smoothness (f3) and its jet bounds (f4).                 *)
(* ========================================================================= *)

let NS_T46L47_KAPPA = prove
 (`!(q:real^M->real^N^N^N) O t.
     open O /\ compact t /\ t SUBSET O /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on O (ns_t46l47_qcol q j l))
     ==> ?kap O2. &0 < kap /\ open O2 /\ t SUBSET O2 /\ O2 SUBSET O /\
                  !x u v. x IN O2
                          ==> norm(ns_bp_qform (q x) u v) <= kap * norm u * norm v`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `S = \x:real^M. sum(1..dimindex(:N))
                     (\j. sum(1..dimindex(:N))
                            (\l. norm(ns_t46l47_qcol (q:real^M->real^N^N^N) j l x)))` THEN
  SUBGOAL_THEN `(\x:real^M. lift(S x)) continuous_on O` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[LIFT_SUM; o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_VSUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_VSUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `bounded(IMAGE (\x:real^M. lift(S x)) t)` MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `O:real^M->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; NORM_LIFT] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B + &1` THEN
  EXISTS_TAC `{x:real^M | x IN O /\ lift(S x) IN ball(vec 0,B + &1)}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_REWRITE_TAC[OPEN_BALL];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_BALL_0; NORM_LIFT] THEN
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM SET_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    SET_TAC[];
    REWRITE_TAC[IN_ELIM_THM; IN_BALL_0; NORM_LIFT] THEN
    MAP_EVERY X_GEN_TAC [`x:real^M`; `u:real^N`; `v:real^N`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(q:real^M->real^N^N^N) x`; `u:real^N`; `v:real^N`]
                  NS_T46L47_QFORM_BOUND) THEN
    SUBGOAL_THEN
     `sum(1..dimindex(:N))
        (\j. sum(1..dimindex(:N))
               (\l. norm((lambda i. (q:real^M->real^N^N^N) x$i$j$l):real^N))) =
      (S:real^M->real) x`
    SUBST1_TAC THENL [EXPAND_TAC "S" THEN REWRITE_TAC[ns_t46l47_qcol]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_LE_MUL; NORM_POS_LE] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L47_CORE = prove
 (`!(q:real^1->real^N^N^N) O t k.
     open O /\ compact t /\ ~(t = {}) /\ t SUBSET O /\
     (!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> smooth_map_on O (ns_t46l47_qcol q j l))
     ==> ?del C. &0 < del /\ &0 <= C /\
           !d eps O'. open O' /\ t SUBSET O' /\ smooth_map_on O' d /\
                      ns_jet_bound k t d eps /\ eps <= del
                      ==> ?c U. open U /\ t SUBSET U /\ smooth_map_on U c /\
                                (!x. x IN U
                                     ==> c x + ns_bp_qform (q x) (c x) (c x) = d x) /\
                                ns_jet_bound k t c (C * eps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:real^1->real^N^N^N`; `O:real^1->bool`; `t:real^1->bool`]
                NS_T46L47_KAPPA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap:real` (X_CHOOSE_THEN `O2:real^1->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kap"))))))) THEN
  MP_TAC(ISPECL [`q:real^1->real^N^N^N`; `O:real^1->bool`; `t:real^1->bool`; `k:num`]
                NS_T46L47_JETS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ck:real` (X_CHOOSE_THEN `dk:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jets"))))) THEN
  EXISTS_TAC `min dk (&1 / (&16 * kap))` THEN EXISTS_TAC `Ck:real` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`d:real^1->real^N`; `eps:real`; `O':real^1->bool`] THEN
  REWRITE_TAC[REAL_LE_MIN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN t ==> norm((d:real^1->real^N) x) <= eps` (LABEL_TAC "dbd") THENL
   [MP_TAC(ISPECL [`k:num`; `0`; `t:real^1->bool`; `d:real^1->real^N`; `eps:real`;
                   `eps:real`] NS_JET_BOUND_MONO) THEN
    ASM_REWRITE_TAC[LE_0; REAL_LE_REFL; NS_JET_BOUND_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= eps` ASSUME_TAC THENL
   [UNDISCH_TAC `~(t:real^1->bool = {})` THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `x0:real^1`) THEN
    MP_TAC(ISPEC `(d:real^1->real^N) x0` NORM_POS_LE) THEN
    USE_THEN "dbd" (fun th -> MP_TAC(MP (SPEC `x0:real^1` th) (ASSUME `(x0:real^1) IN t`))) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `r = &1 / (&4 * kap)` THEN
  SUBGOAL_THEN `&4 * kap * r = &1` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN UNDISCH_TAC `&0 < kap` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ABBREV_TAC
   `U = {x:real^1 | x IN O2 INTER O' /\
                    (d:real^1->real^N) x IN ball(vec 0,&1 / (&8 * kap))}` THEN
  SUBGOAL_THEN `open(U:real^1->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `O':real^1->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:real^1->bool) SUBSET O2 /\ U SUBSET O'` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / (&16 * kap) < &1 / (&8 * kap)` ASSUME_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LT_INV2 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:real^1->bool) SUBSET U` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INTER; IN_BALL_0] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL [ASM SET_TAC[]; ASM SET_TAC[]; ALL_TAC] THEN
    TRANS_TAC REAL_LET_TRANS `eps:real` THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN U ==> &8 * kap * norm((d:real^1->real^N) x) <= &1`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM; IN_BALL_0] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`norm((d:real^1->real^N) x)`; `&1`; `&8 * kap`] REAL_LT_RDIV_EQ) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> UNDISCH_TAC `norm((d:real^1->real^N) x) < &1 / (&8 * kap)` THEN
                         REWRITE_TAC[th]) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN U
        ==> (?y. norm y <= r /\
                 y + ns_bp_qform ((q:real^1->real^N^N^N) x) y y = (d:real^1->real^N) x) /\
            (!y1 y2. norm y1 <= r /\ norm y2 <= r /\
                     y1 + ns_bp_qform (q x) y1 y1 = d x /\
                     y2 + ns_bp_qform (q x) y2 y2 = d x
                     ==> y1 = y2) /\
            (!y. norm y <= r /\ y + ns_bp_qform (q x) y y = d x
                 ==> norm y <= &2 * norm(d x) /\ norm y < r)`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46L47_PTWISE THEN
    EXISTS_TAC `kap:real` THEN ASM_SIMP_TAC[] THEN
    REPEAT GEN_TAC THEN USE_THEN "kap" MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = \x:real^1. @y:real^N. norm y <= r /\
                              y + ns_bp_qform ((q:real^1->real^N^N^N) x) y y =
                              (d:real^1->real^N) x` THEN
  SUBGOAL_THEN
   `!x. x IN U
        ==> norm((c:real^1->real^N) x) <= r /\
            c x + ns_bp_qform ((q:real^1->real^N^N^N) x) (c x) (c x) = (d:real^1->real^N) x`
  (LABEL_TAC "ceq") THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN EXPAND_TAC "c" THEN BETA_TAC THEN
    CONV_TAC SELECT_CONV THEN
    USE_THEN "pt" (fun th -> MP_TAC(MP (SPEC `x:real^1` th) (ASSUME `(x:real^1) IN U`))) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN U
        ==> norm((c:real^1->real^N) x) <= &2 * norm((d:real^1->real^N) x) /\
            norm(c x) < r`
  (LABEL_TAC "cbd") THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    USE_THEN "pt" (fun th -> MP_TAC(MP (SPEC `x:real^1` th) (ASSUME `(x:real^1) IN U`))) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "ceq" (fun th -> ACCEPT_TAC(MP (SPEC `x:real^1` th) (ASSUME `(x:real^1) IN U`)));
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:real^1->bool) SUBSET O` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `O2:real^1->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on U (d:real^1->real^N)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `O':real^1->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on U (c:real^1->real^N)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q:real^1->real^N^N^N`; `O:real^1->bool`; `d:real^1->real^N`;
                   `U:real^1->bool`; `c:real^1->real^N`; `kap:real`; `r:real`]
                  NS_T46L47_SOL_SMOOTH) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:real^1`; `u:real^N`; `v:real^N`] THEN DISCH_TAC THEN
      USE_THEN "kap" MATCH_MP_TAC THEN
      UNDISCH_TAC `(U:real^1->bool) SUBSET O2` THEN
      UNDISCH_TAC `(x:real^1) IN U` THEN SET_TAC[];
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "cbd" (fun th -> REWRITE_TAC[MP (SPEC `x:real^1` th) (ASSUME `(x:real^1) IN U`)]);
        USE_THEN "ceq" (fun th -> REWRITE_TAC[MP (SPEC `x:real^1` th) (ASSUME `(x:real^1) IN U`)])];
      MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^N`] THEN STRIP_TAC THEN
      USE_THEN "pt" (fun th -> MP_TAC(MP (SPEC `x:real^1` th) (ASSUME `(x:real^1) IN U`))) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      USE_THEN "ceq" (fun th -> REWRITE_TAC[MP (SPEC `x:real^1` th) (ASSUME `(x:real^1) IN U`)]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `c:real^1->real^N` THEN EXISTS_TAC `U:real^1->bool` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    USE_THEN "ceq" (fun th -> REWRITE_TAC[MP (SPEC `x:real^1` th) (ASSUME `(x:real^1) IN U`)]);
    USE_THEN "jets" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`d:real^1->real^N`; `U:real^1->bool`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
      USE_THEN "ceq" (fun th -> REWRITE_TAC[MP (SPEC `x:real^1` th) (ASSUME `(x:real^1) IN U`)]);
      ASM_REWRITE_TAC[];
      REWRITE_TAC[NS_JET_BOUND_0] THEN X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:real^1) IN U` ASSUME_TAC THENL
       [UNDISCH_TAC `(t:real^1->bool) SUBSET U` THEN UNDISCH_TAC `(x:real^1) IN t` THEN
        SET_TAC[];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&2 * norm((d:real^1->real^N) x)` THEN CONJ_TAC THENL
       [USE_THEN "cbd" (fun th -> REWRITE_TAC[MP (SPEC `x:real^1` th) (ASSUME `(x:real^1) IN U`)]);
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
        USE_THEN "dbd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Fragment f6: reduction of a general invertible B(eta) to B = identity     *)
(* (multiply by B^-1: q~ = B^-1 q, d~ = B^-1 d) and NS_LEMMA_4_7 on [-1, 1]  *)
(* = cball(vec 0, 1) in real^1.                                              *)
(* ========================================================================= *)

let NS_T46L47_MATVEC_COLS = prove
 (`!(A:real^N^N) (w:real^N).
     A ** w = vsum (1..dimindex(:N)) (\m. w$m % ((lambda i. A$i$m):real^N))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; matrix_vector_mul; LAMBDA_BETA; VSUM_COMPONENT;
           VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN REAL_ARITH_TAC);;

let NS_T46L47_MATVEC_COL_SMOOTH = prove
 (`!s (A:real^M->real^N^N) m.
     open s /\
     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
            ==> smooth_map_on s (\x. lift((A x)$i$j))) /\
     1 <= m /\ m <= dimindex(:N)
     ==> smooth_map_on s (\x. (lambda i. A x$i$m):real^N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x. (lambda i. (A:real^M->real^N^N) x$i$m):real^N`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\x. lift(((A:real^M->real^N^N) x)$k$m)` THEN
  ASM_SIMP_TAC[LAMBDA_BETA]);;

let NS_T46L47_MATVEC_SMOOTH = prove
 (`!s (A:real^M->real^N^N) (w:real^M->real^N).
     open s /\
     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
            ==> smooth_map_on s (\x. lift((A x)$i$j))) /\
     smooth_map_on s w
     ==> smooth_map_on s (\x. A x ** w x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46L47_MATVEC_COLS] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. ((w:real^M->real^N) x)$m % ((lambda i. (A:real^M->real^N^N) x$i$m):real^N)) =
    (\x. drop(lift(w x$m)) % (lambda i. A x$i$m))`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT; NS_T46L47_MATVEC_COL_SMOOTH]);;

let NS_T46L47_MATVEC_JET = prove
 (`!k s t (A:real^M->real^N^N) (w:real^M->real^N) Aa W.
     open s /\ t SUBSET s /\
     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
            ==> smooth_map_on s (\x. lift((A x)$i$j))) /\
     (!m. 1 <= m /\ m <= dimindex(:N)
          ==> ns_jet_bound k t (\x. (lambda i. A x$i$m):real^N) Aa) /\
     smooth_map_on s w /\ ns_jet_bound k t w W
     ==> ns_jet_bound k t (\x. A x ** w x) (&(dimindex(:N)) * &2 pow k * W * Aa)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46L47_MATVEC_COLS] THEN
  SUBGOAL_THEN
   `&(dimindex(:N)) * &2 pow k * W * Aa =
    sum(1..dimindex(:N)) (\m. &2 pow k * W * Aa)`
  SUBST1_TAC THENL [REWRITE_TAC[SUM_CONST_NUMSEG; ADD_SUB]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L47_JET_VSUM THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. ((w:real^M->real^N) x)$m % ((lambda i. (A:real^M->real^N^N) x$i$m):real^N)) =
    (\x. drop(lift(w x$m)) % (lambda i. A x$i$m))`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT; NS_T46L47_MATVEC_COL_SMOOTH];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L47_JET_MUL THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT; NS_T46L47_MATVEC_COL_SMOOTH] THEN
  MATCH_MP_TAC NS_T46L47_JET_COMPONENT THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_REWRITE_TAC[]);;

(* The quadratic form of the family M q.                                     *)
let NS_T46L47_QFORM_LMUL = prove
 (`!(M:real^N^N) (Q:real^N^N^N) u v.
     ns_bp_qform ((lambda i j l. sum(1..dimindex(:N)) (\m. M$i$m * Q$m$j$l)):real^N^N^N)
                 u v =
     M ** ns_bp_qform Q u v`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; ns_bp_qform; matrix_vector_mul; LAMBDA_BETA] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum(1..dimindex(:N))
      (\j. sum(1..dimindex(:N))
             (\l. sum(1..dimindex(:N))
                    (\m. (M:real^N^N)$i$m * ((Q:real^N^N^N)$m$j$l * (u:real^N)$j * (v:real^N)$l))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[LAMBDA_BETA] THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum(1..dimindex(:N))
      (\j. sum(1..dimindex(:N))
             (\m. sum(1..dimindex(:N))
                    (\l. (M:real^N^N)$i$m * ((Q:real^N^N^N)$m$j$l * (u:real^N)$j * (v:real^N)$l))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [SUM_SWAP_NUMSEG] THEN REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [SUM_SWAP_NUMSEG] THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN REWRITE_TAC[SUM_LMUL]);;

let NS_T46L47_QT_COL = prove
 (`!(Bi:real^M->real^N^N) (q:real^M->real^N^N^N) j l x.
     1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
     ==> ns_t46l47_qcol
           (\x. (lambda i j l. sum(1..dimindex(:N)) (\m. Bi x$i$m * q x$m$j$l)):real^N^N^N)
           j l x =
         Bi x ** ns_t46l47_qcol q j l x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_t46l47_qcol] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; matrix_vector_mul] THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA]);;

(* Lists of ones and the closed interval.                                    *)
let NS_T46L47_ALL_ONES = prove
 (`!l. ALL (\i. 1 <= i /\ i <= 1) l ==> l = REPLICATE (LENGTH l) 1`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; LENGTH; REPLICATE; CONS_11] THEN
  REPEAT STRIP_TAC THENL
   [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_T46L47_ALL_REPLICATE = prove
 (`!r. ALL (\i. 1 <= i /\ i <= dimindex(:1)) (REPLICATE r 1)`,
  REWRITE_TAC[GSYM ALL_MEM; MEM_REPLICATE; DIMINDEX_1] THEN ARITH_TAC);;

let NS_T46L47_CBALL1 = prove
 (`!P. (!e. abs e <= &1 ==> P(lift e)) <=> (!x:real^1. x IN cball(vec 0,&1) ==> P x)`,
  GEN_TAC THEN REWRITE_TAC[IN_CBALL_0] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [FORALL_LIFT] THEN
  REWRITE_TAC[NORM_LIFT]);;

let NS_T46L47_JET_FROM_COMPONENTS = prove
 (`!(d:real^1->real^N) k eps.
     (!r e i. r <= k /\ abs e <= &1 /\ 1 <= i /\ i <= dimindex(:N)
              ==> abs((iterated_partial (REPLICATE r 1) d (lift e))$i) <= eps)
     ==> ns_jet_bound k (cball(vec 0,&1)) d (&(dimindex(:N)) * eps)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_jet_bound; DIMINDEX_1] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^1`] THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP NS_T46L47_ALL_ONES) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..dimindex(:N))
      (\i. abs((iterated_partial (REPLICATE (LENGTH (l:num list)) 1) (d:real^1->real^N) x)$i))` THEN
  REWRITE_TAC[NORM_LE_L1] THEN
  MP_TAC(ISPECL [`1..dimindex(:N)`;
                 `\i. abs((iterated_partial (REPLICATE (LENGTH (l:num list)) 1) (d:real^1->real^N) x)$i)`;
                 `eps:real`] SUM_BOUND) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; IN_NUMSEG] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `x = lift(drop x)` SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(x:real^1) IN cball(vec 0,&1)` THEN
  REWRITE_TAC[IN_CBALL_0; NORM_1]);;

let NS_T46L47_QCOL_SMOOTH = prove
 (`!s (q:real^M->real^N^N^N) j l.
     open s /\
     (!i j l. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
              1 <= l /\ l <= dimindex(:N)
              ==> smooth_map_on s (\t. lift((q t)$i$j$l))) /\
     1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
     ==> smooth_map_on s (ns_t46l47_qcol q j l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `ns_t46l47_qcol (q:real^M->real^N^N^N) j l`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\t. lift(((q:real^M->real^N^N^N) t)$k$j$l)` THEN
  ASM_SIMP_TAC[ns_t46l47_qcol; LAMBDA_BETA]);;

let NS_T46L47_DET_OPEN = prove
 (`!(B:real^M->real^N^N) O.
     open O /\
     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
            ==> smooth_map_on O (\t. lift((B t)$i$j)))
     ==> open {x | x IN O /\ ~(det(B x) = &0)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN O /\ ~(det((B:real^M->real^N^N) x) = &0)} =
    {x | x IN O /\ (\x. lift(det(B x))) x IN ((:real^1) DIFF {vec 0})}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING; GSYM LIFT_NUM;
                LIFT_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  ASM_SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING] THEN
  REWRITE_TAC[GSYM CONTINUOUSLY_DIFFERENTIABLE_0] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_DET_OPEN THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[smooth_map_on]);;

let NS_T46L47_INV_SMOOTH = prove
 (`!(B:real^M->real^N^N) O.
     open O /\
     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
            ==> smooth_map_on O (\t. lift((B t)$i$j))) /\
     (!x. x IN O ==> ~(det(B x) = &0))
     ==> !i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
               ==> smooth_map_on O (\x. lift(matrix_inv(B x)$i$j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MATRIX_INV_ENTRY_OPEN THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[smooth_map_on]);;

let NS_T46L47_BINV_ALG = prove
 (`!(Bm:real^N^N) (Q:real^N^N^N) u v w.
     invertible Bm
     ==> Bm ** ns_bp_qform ((lambda i j l. sum(1..dimindex(:N))
                                              (\m. matrix_inv Bm$i$m * Q$m$j$l)):real^N^N^N)
                           u v =
         ns_bp_qform Q u v /\
         Bm ** (matrix_inv Bm ** w) = w`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[NS_T46L47_QFORM_LMUL; MATRIX_VECTOR_MUL_ASSOC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP MATRIX_INV th)]) THEN
  REWRITE_TAC[MATRIX_VECTOR_MUL_LID]);;

(* ========================================================================= *)
(* Fragment f7: the theorem NS_LEMMA_4_7.                                    *)
(* ========================================================================= *)

let NS_LEMMA_4_7 = prove
 (`!(B:real^1->real^N^N) (q:real^1->real^N^N^N) k.
     (?O. open O /\ (!e. abs e <= &1 ==> lift e IN O) /\
          (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
                 ==> smooth_map_on O (\t. lift((B t)$i$j))) /\
          (!i j l. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
                   1 <= l /\ l <= dimindex(:N)
                   ==> smooth_map_on O (\t. lift((q t)$i$j$l)))) /\
     (!e. abs e <= &1 ==> invertible(B(lift e)))
     ==> ?del C. &0 < del /\ &0 <= C /\
           !(d:real^1->real^N) eps.
             (?O. open O /\ (!e. abs e <= &1 ==> lift e IN O) /\ smooth_map_on O d) /\
             (!r e i. r <= k /\ abs e <= &1 /\ 1 <= i /\ i <= dimindex(:N)
                      ==> abs((iterated_partial (REPLICATE r 1) d (lift e))$i) <= eps) /\
             eps <= del
             ==> ?c:real^1->real^N.
                   (?O. open O /\ (!e. abs e <= &1 ==> lift e IN O) /\ smooth_map_on O c) /\
                   (!e. abs e <= &1
                        ==> B(lift e) ** c(lift e) +
                            ns_bp_qform (q(lift e)) (c(lift e)) (c(lift e)) = d(lift e)) /\
                   (!r e i. r <= k /\ abs e <= &1 /\ 1 <= i /\ i <= dimindex(:N)
                            ==> abs((iterated_partial (REPLICATE r 1) c (lift e))$i) <= C * eps)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `O:real^1->bool` STRIP_ASSUME_TAC) (LABEL_TAC "inv")) THEN
  SUBGOAL_THEN `cball(vec 0:real^1,&1) SUBSET O` ASSUME_TAC THENL
   [UNDISCH_TAC `!e. abs e <= &1 ==> lift e IN (O:real^1->bool)` THEN
    REWRITE_TAC[NS_T46L47_CBALL1; SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `O1 = {x | x IN O /\ ~(det((B:real^1->real^N^N) x) = &0)}` THEN
  SUBGOAL_THEN `open(O1:real^1->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "O1" THEN MATCH_MP_TAC NS_T46L47_DET_OPEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(O1:real^1->bool) SUBSET O` ASSUME_TAC THENL
   [EXPAND_TAC "O1" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN O1 ==> ~(det((B:real^1->real^N^N) x) = &0)` ASSUME_TAC THENL
   [EXPAND_TAC "O1" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `cball(vec 0:real^1,&1) SUBSET O1` ASSUME_TAC THENL
   [EXPAND_TAC "O1" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `cball(vec 0:real^1,&1) SUBSET O` THEN
      UNDISCH_TAC `(x:real^1) IN cball(vec 0,&1)` THEN SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INVERTIBLE_DET_NZ] THEN
    SUBGOAL_THEN `x = lift(drop x)` SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
    USE_THEN "inv" MATCH_MP_TAC THEN
    UNDISCH_TAC `(x:real^1) IN cball(vec 0,&1)` THEN REWRITE_TAC[IN_CBALL_0; NORM_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real^1->real^N^N`; `O1:real^1->bool`] NS_T46L47_INV_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `O:real^1->bool` THEN ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
          ==> smooth_map_on O (ns_t46l47_qcol (q:real^1->real^N^N^N) j l)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L47_QCOL_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `qt = \x:real^1. (lambda i j l. sum(1..dimindex(:N))
                       (\m. matrix_inv((B:real^1->real^N^N) x)$i$m *
                            (q:real^1->real^N^N^N) x$m$j$l)):real^N^N^N` THEN
  SUBGOAL_THEN
   `!j l. 1 <= j /\ j <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
          ==> smooth_map_on O1 (ns_t46l47_qcol (qt:real^1->real^N^N^N) j l)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ns_t46l47_qcol (qt:real^1->real^N^N^N) j l =
      (\x. matrix_inv((B:real^1->real^N^N) x) ** ns_t46l47_qcol (q:real^1->real^N^N^N) j l x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN EXPAND_TAC "qt" THEN
      MP_TAC(ISPECL [`\x:real^1. matrix_inv((B:real^1->real^N^N) x)`; `q:real^1->real^N^N^N`;
                     `j:num`; `l:num`; `x:real^1`] NS_T46L47_QT_COL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L47_MATVEC_SMOOTH THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `O:real^1->bool` THEN
      ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qt:real^1->real^N^N^N`; `O1:real^1->bool`; `cball(vec 0:real^1,&1)`;
                 `k:num`] NS_T46L47_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPACT_CBALL; CBALL_EQ_EMPTY] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `del0:real` (X_CHOOSE_THEN `C0:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "core"))))) THEN
  SUBGOAL_THEN
   `?Ab. &0 <= Ab /\
         !m. 1 <= m /\ m <= dimindex(:N)
             ==> ns_jet_bound k (cball(vec 0:real^1,&1))
                   (\x. (lambda i. matrix_inv((B:real^1->real^N^N) x)$i$m):real^N) Ab`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\m Ab. ns_jet_bound k (cball(vec 0:real^1,&1))
               (\x. (lambda i. matrix_inv((B:real^1->real^N^N) x)$i$m):real^N) Ab`;
      `1..dimindex(:N)`] NS_T46L47_FINITE_UNIFORM) THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`\x. (lambda i. matrix_inv((B:real^1->real^N^N) x)$i$m):real^N`;
                     `O1:real^1->bool`; `cball(vec 0:real^1,&1)`] NS_T46L47_COMPACT_JET) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[COMPACT_CBALL] THEN
        MP_TAC(ISPECL [`O1:real^1->bool`; `\x. matrix_inv((B:real^1->real^N^N) x)`; `m:num`]
                      NS_T46L47_MATVEC_COL_SMOOTH) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(ACCEPT_TAC o SPEC `k:num`)];
      MESON_TAC[NS_JET_BOUND_LE]];
    ALL_TAC] THEN
  ABBREV_TAC `Lam = &(dimindex(:N)) * &2 pow k * &(dimindex(:N)) * Ab` THEN
  SUBGOAL_THEN `&0 <= Lam` ASSUME_TAC THENL
   [EXPAND_TAC "Lam" THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POS; REAL_POW_LE];
    ALL_TAC] THEN
  EXISTS_TAC `del0 / (Lam + &1)` THEN EXISTS_TAC `C0 * Lam` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`d:real^1->real^N`; `eps:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Od:real^1->bool` STRIP_ASSUME_TAC)
                             (CONJUNCTS_THEN2 (LABEL_TAC "dcomp") ASSUME_TAC)) THEN
  SUBGOAL_THEN `cball(vec 0:real^1,&1) SUBSET Od` ASSUME_TAC THENL
   [UNDISCH_TAC `!e. abs e <= &1 ==> lift e IN (Od:real^1->bool)` THEN
    REWRITE_TAC[NS_T46L47_CBALL1; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= eps` ASSUME_TAC THENL
   [USE_THEN "dcomp" (MP_TAC o SPECL [`0`; `&0`; `1`]) THEN
    REWRITE_TAC[LE_0; REAL_ABS_0; REAL_POS; LE_REFL; DIMINDEX_GE_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_jet_bound k (cball(vec 0:real^1,&1)) (d:real^1->real^N) (&(dimindex(:N)) * eps)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L47_JET_FROM_COMPONENTS THEN USE_THEN "dcomp" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (O1 INTER Od) (d:real^1->real^N)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Od:real^1->bool` THEN
    ASM_REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
          ==> smooth_map_on (O1 INTER Od)
                (\x. lift(matrix_inv((B:real^1->real^N^N) x)$i$j))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `O1:real^1->bool` THEN ASM_SIMP_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `dt = \x:real^1. matrix_inv((B:real^1->real^N^N) x) ** (d:real^1->real^N) x` THEN
  SUBGOAL_THEN `smooth_map_on (O1 INTER Od) (dt:real^1->real^N)` ASSUME_TAC THENL
   [EXPAND_TAC "dt" THEN MATCH_MP_TAC NS_T46L47_MATVEC_SMOOTH THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[OPEN_INTER];
      REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_jet_bound k (cball(vec 0:real^1,&1)) (dt:real^1->real^N) (Lam * eps)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_JET_BOUND_LE THEN
    EXISTS_TAC `&(dimindex(:N)) * &2 pow k * (&(dimindex(:N)) * eps) * Ab` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "dt" THEN MATCH_MP_TAC NS_T46L47_MATVEC_JET THEN
      EXISTS_TAC `O1 INTER Od:real^1->bool` THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[OPEN_INTER];
        ASM_REWRITE_TAC[SUBSET_INTER];
        REWRITE_TAC[] THEN ASM_SIMP_TAC[];
        REWRITE_TAC[] THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      EXPAND_TAC "Lam" THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `Lam * eps <= del0` ASSUME_TAC THENL
   [UNDISCH_TAC `eps <= del0 / (Lam + &1)` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 <= Lam ==> &0 < Lam + &1`] THEN
    UNDISCH_TAC `&0 <= eps` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "core" (MP_TAC o SPECL [`dt:real^1->real^N`; `Lam * eps`;
                                   `O1 INTER Od:real^1->bool`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[OPEN_INTER; SUBSET_INTER]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real^1->real^N` (X_CHOOSE_THEN `U:real^1->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "ceq") (LABEL_TAC "cjet"))))))) THEN
  EXISTS_TAC `c:real^1->real^N` THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `U:real^1->bool` THEN ASM_REWRITE_TAC[NS_T46L47_CBALL1; GSYM SUBSET];
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `lift e IN (U:real^1->bool)` ASSUME_TAC THENL
     [UNDISCH_TAC `cball(vec 0:real^1,&1) SUBSET U` THEN
      REWRITE_TAC[SUBSET; IN_CBALL_0] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[NORM_LIFT];
      ALL_TAC] THEN
    SUBGOAL_THEN `invertible((B:real^1->real^N^N)(lift e))` ASSUME_TAC THENL
     [USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "ceq" (MP_TAC o C MP (ASSUME `lift e IN (U:real^1->bool)`) o SPEC `lift e`) THEN
    MAP_EVERY EXPAND_TAC ["qt"; "dt"] THEN
    DISCH_THEN(MP_TAC o AP_TERM `matrix_vector_mul ((B:real^1->real^N^N)(lift e))`) THEN
    MP_TAC(ISPECL [`(B:real^1->real^N^N)(lift e)`; `(q:real^1->real^N^N^N)(lift e)`;
                   `(c:real^1->real^N)(lift e)`; `(c:real^1->real^N)(lift e)`;
                   `(d:real^1->real^N)(lift e)`] NS_T46L47_BINV_ALG) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[MATRIX_VECTOR_MUL_ADD_LDISTRIB];
    MAP_EVERY X_GEN_TAC [`r:num`; `e:real`; `i:num`] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `norm(iterated_partial (REPLICATE r 1) (c:real^1->real^N) (lift e))` THEN
    REWRITE_TAC[COMPONENT_LE_NORM] THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    USE_THEN "cjet" (MP_TAC o REWRITE_RULE[ns_jet_bound]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[NS_T46L47_ALL_REPLICATE; LENGTH_REPLICATE; IN_CBALL_0; NORM_LIFT] THEN
    ASM_REWRITE_TAC[]]);;

