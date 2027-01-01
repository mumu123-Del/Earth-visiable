needs "src/ns_smooth_elem.ml";;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* Unit ns_jet_bounds: uniform bounds on all iterated partial derivatives    *)
(* up to a given order (jet bounds) on a set, and their behaviour under      *)
(* sums, products by real^1-valued maps and composition with a real          *)
(* function of one variable given through its sequence of derivatives.       *)
(* ========================================================================= *)

let ns_jet_bound = new_definition
 `ns_jet_bound m (s:real^M->bool) (f:real^M->real^N) A <=>
    !l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m /\ x IN s
          ==> norm(iterated_partial l f x) <= A`;;

(* ------------------------------------------------------------------------- *)
(* Lists: peeling off the innermost derivative.                              *)
(* ------------------------------------------------------------------------- *)

let NS_JET_LIST_CASES_SNOC = prove
 (`!l:num list. l = [] \/ ?l' i. l = APPEND l' [i]`,
  GEN_TAC THEN ASM_CASES_TAC `l:num list = []` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`BUTLAST l:num list`; `LAST l:num`] THEN
  ASM_SIMP_TAC[APPEND_BUTLAST_LAST]);;

let NS_JET_ITERATED_PARTIAL_SNOC = prove
 (`!l i (f:real^M->real^N).
      iterated_partial (APPEND l [i]) f = iterated_partial l (partial_derivative i f)`,
  REWRITE_TAC[ITERATED_PARTIAL_APPEND; iterated_partial]);;

(* Iterated partials only depend on the function on an open set.  Adapted    *)
(* from TEXT_ITERATED_PARTIAL_LOCAL_OPEN of ns_time_ext.ml.                  *)

let NS_JET_ITERATED_PARTIAL_LOCAL_OPEN = prove
 (`!l s (f:real^M->real^N) g.
      open s /\ (!y. y IN s ==> f y = g y)
      ==> !x. x IN s ==> iterated_partial l f x = iterated_partial l g x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THENL
   [MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_MESON_TAC[]]);;

let NS_JET_ITERATED_PARTIAL_LOCAL_AT = prove
 (`!l s (f:real^M->real^N) g x.
      open s /\ x IN s /\ (!y. y IN s ==> f y = g y)
      ==> iterated_partial l f x = iterated_partial l g x`,
  MESON_TAC[NS_JET_ITERATED_PARTIAL_LOCAL_OPEN]);;

(* ------------------------------------------------------------------------- *)
(* Iterated partials of a sum of smooth maps on an open set.                 *)
(* ------------------------------------------------------------------------- *)

let NS_JET_ITERATED_PARTIAL_ADD = prove
 (`!l s (f:real^M->real^N) g.
      open s /\ smooth_map_on s f /\ smooth_map_on s g
      ==> !x. x IN s
              ==> iterated_partial l (\x. f x + g x) x =
                  iterated_partial l f x + iterated_partial l g x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  MAP_EVERY X_GEN_TAC
   [`s:real^M->bool`; `f:real^M->real^N`; `g:real^M->real^N`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h
      (\y. iterated_partial t (f:real^M->real^N) y + iterated_partial t g y)
      (x:real^M)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_ADD THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

(* ------------------------------------------------------------------------- *)
(* Elementary properties of jet bounds.                                      *)
(* ------------------------------------------------------------------------- *)

let NS_JET_BOUND_MONO = prove
 (`!m n s (f:real^M->real^N) A B.
      ns_jet_bound m s f A /\ n <= m /\ A <= B ==> ns_jet_bound n s f B`,
  REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `A:real` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let NS_JET_BOUND_LE = prove
 (`!m s (f:real^M->real^N) A B.
      ns_jet_bound m s f A /\ A <= B ==> ns_jet_bound m s f B`,
  MESON_TAC[NS_JET_BOUND_MONO; LE_REFL]);;

let NS_JET_BOUND_SUC_IMP = prove
 (`!m s (f:real^M->real^N) A.
      ns_jet_bound (SUC m) s f A ==> ns_jet_bound m s f A`,
  MESON_TAC[NS_JET_BOUND_MONO; REAL_LE_REFL; ARITH_RULE `m <= SUC m`]);;

let NS_JET_BOUND_EQ_OPEN = prove
 (`!m s (f:real^M->real^N) g A.
      open s /\ (!x. x IN s ==> f x = g x) /\ ns_jet_bound m s f A
      ==> ns_jet_bound m s g A`,
  REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (g:real^M->real^N) x = iterated_partial l f x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_JET_BOUND_0 = prove
 (`!s (f:real^M->real^N) A.
      ns_jet_bound 0 s f A <=> !x. x IN s ==> norm(f x) <= A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_jet_bound; LE; LENGTH_EQ_NIL] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `x:real^M`]) THEN
    ASM_REWRITE_TAC[ALL; iterated_partial];
    ASM_SIMP_TAC[ALL; iterated_partial]]);;

let NS_JET_BOUND_SUC = prove
 (`!m s (f:real^M->real^N) A.
      ns_jet_bound (SUC m) s f A <=>
      (!x. x IN s ==> norm(f x) <= A) /\
      (!i. 1 <= i /\ i <= dimindex(:M)
           ==> ns_jet_bound m s (partial_derivative i f) A)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[ns_jet_bound] THEN DISCH_TAC THEN CONJ_TAC THENL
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
    REWRITE_TAC[ns_jet_bound] THEN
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
       `ns_jet_bound m s (partial_derivative i (f:real^M->real^N)) A`
      MP_TAC THENL
       [USE_THEN "d" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ns_jet_bound] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* The hypothesis form used for the inner map of a composition: bounds on   *)
(* the iterated partials of nonempty order only.                            *)

let NS_JET_NONEMPTY_SUC = prove
 (`!m s (g:real^M->real^N) A.
      (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\
             LENGTH l <= SUC m /\ x IN s
             ==> norm(iterated_partial l g x) <= A) <=>
      (!i. 1 <= i /\ i <= dimindex(:M)
           ==> ns_jet_bound m s (partial_derivative i g) A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_jet_bound] THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH;
                    APPEND_EQ_NIL; NOT_CONS_NIL] THEN
    ASM_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "d") THEN
    MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN
    DISJ_CASES_THEN MP_TAC (SPEC `l:num list` NS_JET_LIST_CASES_SNOC) THENL
     [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `l':num list`
        (X_CHOOSE_THEN `i:num` SUBST1_TAC)) THEN
      REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH;
                  NS_JET_ITERATED_PARTIAL_SNOC] THEN
      STRIP_TAC THEN
      USE_THEN "d" (MP_TAC o C MATCH_MP
        (CONJ (ASSUME `1 <= i`) (ASSUME `i <= dimindex(:M)`))) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Jet bounds of sums.                                                       *)
(* ------------------------------------------------------------------------- *)

let NS_JET_BOUND_ADD = prove
 (`!m s (f:real^M->real^N) g A B.
    open s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_jet_bound m s f A /\ ns_jet_bound m s g B
    ==> ns_jet_bound m s (\x. f x + g x) (A + B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_jet_bound] THEN STRIP_TAC THEN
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

(* ------------------------------------------------------------------------- *)
(* Jet bounds of products with a real^1-valued map (Leibniz rule bound).     *)
(* ------------------------------------------------------------------------- *)

let NS_JET_PARTIAL_MUL_OPEN = prove
 (`!s (f:real^M->real^1) (g:real^M->real^N) i x.
      open s /\ smooth_map_on s f /\ smooth_map_on s g /\ x IN s
      ==> partial_derivative i (\x. drop(f x) % g x) x =
          drop(f x) % partial_derivative i g x +
          drop(partial_derivative i f x) % g x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_MUL THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[]);;

let NS_JET_MUL_ARITH0 = prove
 (`!m a b A B. &0 <= a /\ a <= A /\ &0 <= b /\ b <= B
               ==> a * b <= &2 pow m * A * B`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `A * B:real` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW2] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

let NS_JET_BOUND_MUL = prove
 (`!m s (f:real^M->real^1) (g:real^M->real^N) A B.
    open s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_jet_bound m s f A /\ ns_jet_bound m s g B
    ==> ns_jet_bound m s (\x. drop(f x) % g x) (&2 pow m * A * B)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[NS_JET_BOUND_0; real_pow; REAL_MUL_LID] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE; GSYM NORM_1] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH") THEN
  MAP_EVERY X_GEN_TAC
   [`s:real^M->bool`; `f:real^M->real^1`; `g:real^M->real^N`;
    `A:real`; `B:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_jet_bound m s (f:real^M->real^1) A /\
    ns_jet_bound m s (g:real^M->real^N) B`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_JET_BOUND_SUC_IMP]; ALL_TAC] THEN
  UNDISCH_TAC `ns_jet_bound (SUC m) s (g:real^M->real^N) B` THEN
  UNDISCH_TAC `ns_jet_bound (SUC m) s (f:real^M->real^1) A` THEN
  REWRITE_TAC[NS_JET_BOUND_SUC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f0") (LABEL_TAC "f1")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0") (LABEL_TAC "g1")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `norm((f:real^M->real^1) x) <= A /\ norm((g:real^M->real^N) x) <= B`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
    MATCH_MP_TAC NS_JET_MUL_ARITH0 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
  EXISTS_TAC
   `\x. drop((f:real^M->real^1) x) % partial_derivative i (g:real^M->real^N) x +
        drop(partial_derivative i f x) % g x` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_JET_PARTIAL_MUL_OPEN THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow SUC m * A * B = &2 pow m * A * B + &2 pow m * A * B`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_ADD THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_MUL_DROP_OPEN; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE;
               ETA_AX] THEN
  CONJ_TAC THEN USE_THEN "IH" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Composition with a real function of one variable given by its sequence   *)
(* of derivatives phi 0, phi 1, ... on an open set t.                        *)
(* ------------------------------------------------------------------------- *)

let NS_JET_SMOOTH_COMPOSE_SEQ = prove
 (`!s t (g:real^M->real^1) (phi:num->real->real) k.
      open s /\ real_open t /\ smooth_map_on s g /\
      (!x. x IN s ==> drop(g x) IN t) /\
      (!k x. x IN t ==> (phi k has_real_derivative phi (SUC k) x) (atreal x))
      ==> smooth_map_on s (\x. lift(phi k (drop(g x))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPOSE_1D THEN
  EXISTS_TAC `IMAGE lift t` THEN
  ASM_REWRITE_TAC[GSYM REAL_OPEN; IN_IMAGE_LIFT_DROP] THEN
  MP_TAC(ISPECL [`t:real->bool`; `phi:num->real->real`]
    SMOOTH_MAP_ON_REAL_SEQUENCE) THEN
  ASM_SIMP_TAC[]);;

(* The chain rule for the first partial derivatives.                         *)

let NS_JET_PARTIAL_COMPOSE_SEQ = prove
 (`!s t (g:real^M->real^1) (phi:num->real->real) k i y.
      open s /\ smooth_map_on s g /\
      (!x. x IN s ==> drop(g x) IN t) /\
      (!k x. x IN t ==> (phi k has_real_derivative phi (SUC k) x) (atreal x)) /\
      y IN s
      ==> partial_derivative i (\x. lift(phi k (drop(g x)))) y =
          phi (SUC k) (drop(g y)) % partial_derivative i g y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((g:real^M->real^1) has_derivative frechet_derivative g (at y)) (at y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:real^M->bool`; `g:real^M->real^1`]
      SMOOTH_MAP_ON_HAS_DERIVATIVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((lift o (phi:num->real->real) k o drop) has_derivative
     (\v. phi (SUC k) (drop((g:real^M->real^1) y)) % v)) (at (g y))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `((phi:num->real->real) k has_real_derivative
       phi (SUC k) (drop((g:real^M->real^1) y))) (atreal (drop(g y)))`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT; LIFT_DROP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift((phi:num->real->real) k (drop((g:real^M->real^1) x)))) =
    (lift o phi k o drop) o g`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:real^M->real^1`; `lift o (phi:num->real->real) k o drop`;
    `frechet_derivative (g:real^M->real^1) (at y)`;
    `\v:real^1. phi (SUC k) (drop((g:real^M->real^1) y)) % v`;
    `y:real^M`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num` o
    MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_THM; partial_derivative]);;

(* Arithmetic for the constants 2 pow (m times m).                           *)

let NS_JET_COMPOSE_ARITH0 = prove
 (`!X P B. &1 <= X /\ &1 <= P /\ &0 <= B ==> B <= X * B * P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (X - &1) * (B * P) /\ &0 <= B * (P - &1)` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_JET_COMPOSE_ARITH1 = prove
 (`!m A B. &0 <= A /\ &0 <= B
           ==> &2 pow m * (&2 pow (m * m) * B * (&1 + A) pow m) * A <=
               &2 pow (SUC m * SUC m) * B * (&1 + A) pow (SUC m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `SUC m * SUC m = (m * m + m) + SUC m` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD; real_pow] THEN
  MP_TAC(SPEC `m:num` REAL_LE_POW2) THEN
  MP_TAC(SPEC `(m:num) * m` REAL_LE_POW2) THEN
  MP_TAC(SPECL [`m:num`; `&1 + (A:real)`] REAL_POW_LE_1) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`(&1 + (A:real)) pow m`, `P:real`) THEN
  SPEC_TAC(`&2 pow ((m:num) * m)`, `b:real`) THEN
  SPEC_TAC(`&2 pow (m:num)`, `a:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (a * b * B * P) * (&2 * a * (&1 + A) - A)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 <= (a - &1) * A` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    REAL_ARITH_TAC]);;

(* The composition bound with an explicit constant, by induction on m: the  *)
(* first partials of phi 0 o g are (phi 1 o g) times the partials of g, so  *)
(* the product bound applies at order m to the shifted sequence.            *)

let NS_JET_BOUND_COMPOSE_REAL_EXPLICIT = prove
 (`!m s t (g:real^M->real^1) (phi:num->real->real) A B.
        open s /\ real_open t /\ smooth_map_on s g /\
        (!x. x IN s ==> drop(g x) IN t) /\
        (!k x. x IN t ==> (phi k has_real_derivative phi (SUC k) x) (atreal x)) /\
        (!k x. k <= m /\ x IN t ==> abs(phi k x) <= B) /\ &0 <= B /\
        (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\
               LENGTH l <= m /\ x IN s
               ==> norm(iterated_partial l g x) <= A) /\ &0 <= A
        ==> ns_jet_bound m s (\x. lift(phi 0 (drop(g x))))
                         (&2 pow (m * m) * B * (&1 + A) pow m)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[NS_JET_BOUND_0; MULT_CLAUSES; real_pow; REAL_MUL_LID;
                REAL_MUL_RID; NORM_LIFT] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LE_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH") THEN
  MAP_EVERY X_GEN_TAC
   [`s:real^M->bool`; `t:real->bool`; `g:real^M->real^1`;
    `phi:num->real->real`; `A:real`; `B:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_jet_bound m s
      (\x. lift((phi:num->real->real) (SUC 0) (drop((g:real^M->real^1) x))))
      (&2 pow (m * m) * B * (&1 + A) pow m)`
  ASSUME_TAC THENL
   [REMOVE_THEN "IH" (MP_TAC o SPECL
     [`s:real^M->bool`; `t:real->bool`; `g:real^M->real^1`;
      `\k. (phi:num->real->real) (SUC k)`; `A:real`; `B:real`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:M)
        ==> ns_jet_bound m s (partial_derivative i (g:real^M->real^1)) A`
  (LABEL_TAC "dg") THENL
   [REWRITE_TAC[GSYM NS_JET_NONEMPTY_SUC] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NS_JET_BOUND_SUC] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
    TRANS_TAC REAL_LE_TRANS `B:real` THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[LE_0];
      MATCH_MP_TAC NS_JET_COMPOSE_ARITH0 THEN
      ASM_REWRITE_TAC[REAL_LE_POW2] THEN
      MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
  EXISTS_TAC
   `\x. drop(lift((phi:num->real->real) (SUC 0)
                   (drop((g:real^M->real^1) x)))) %
        partial_derivative i g x` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_JET_PARTIAL_COMPOSE_SEQ THEN
    MAP_EVERY EXISTS_TAC [`s:real^M->bool`; `t:real->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `&2 pow m * (&2 pow (m * m) * B * (&1 + A) pow m) * A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_JET_BOUND_MUL THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN
    MATCH_MP_TAC NS_JET_SMOOTH_COMPOSE_SEQ THEN
    EXISTS_TAC `t:real->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_JET_COMPOSE_ARITH1 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The composition bound in the form used downstream.                        *)
(* ------------------------------------------------------------------------- *)

let NS_JET_BOUND_COMPOSE_REAL = prove
 (`!m. ?C. &0 < C /\
      !s t (g:real^M->real^1) (phi:num->real->real) A B.
        open s /\ real_open t /\ smooth_map_on s g /\ (!x. x IN s ==> drop(g x) IN t) /\
        (!k x. x IN t ==> (phi k has_real_derivative phi (SUC k) x) (atreal x)) /\
        (!k x. k <= m /\ x IN t ==> abs(phi k x) <= B) /\ &0 <= B /\
        (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= m /\ x IN s
               ==> norm(iterated_partial l g x) <= A) /\ &0 <= A
        ==> ns_jet_bound m s (\x. lift(phi 0 (drop(g x)))) (C * B * (&1 + A) pow m)`,
  GEN_TAC THEN EXISTS_TAC `&2 pow (m * m)` THEN
  REWRITE_TAC[REAL_LT_POW2] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_COMPOSE_REAL_EXPLICIT THEN
  EXISTS_TAC `t:real->bool` THEN ASM_REWRITE_TAC[]);;

