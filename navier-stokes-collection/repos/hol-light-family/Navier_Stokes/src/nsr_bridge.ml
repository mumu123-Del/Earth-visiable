(* ========================================================================= *)
(* Unit nsr_bridge, for the comparison lemma on R^3 (paper Lemma 10.5):      *)
(* the bridges B1-B5 from the classical slab hypotheses of                   *)
(* ns_regular_upto to the smooth_map_on calculus, the time derivative of     *)
(* spatially compactly supported pairings, the standing bounds of the        *)
(* proof, and the difference equation (E1).  Labels such as B1 and (E1)      *)
(* name steps of the proof of Lemma 10.5, not equations of the paper.        *)
(*                                                                           *)
(* Fragment f0: B1, continuous coordinate partials on an open set give a   *)
(* Frechet derivative (NSR_C1_FROM_PARTIALS), by the mean value theorem    *)
(* along coordinate segments, changing one coordinate at a time.          *)
(* ========================================================================= *)

needs "src/ns_m6_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* A derivative along a line at a shifted base point is the derivative of  *)
(* the line function at the shifted parameter.                             *)
let NSR_BRIDGE_LINE_SHIFT = prove
 (`!(f:real^N->real) D (y:real^N) e s.
     ((\r. f((y + s % e) + r % e)) has_real_derivative D) (atreal (&0))
     ==> ((\r. f(y + r % e)) has_real_derivative D) (atreal s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\r:real. r - s`; `\r. (f:real^N->real)((y + s % e) + r % e)`;
                 `&1`; `D:real`; `s:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RID] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `r:real` THEN AP_TERM_TAC THEN
  VECTOR_ARITH_TAC);;

(* Mean value bound along a coordinate segment: the derivative of the     *)
(* line function stays within B of D on the segment from 0 to a.         *)
let NSR_BRIDGE_SEGMENT_BOUND = prove
 (`!(f:real^N->real) (g:real^N->real) (y:real^N) e a D B.
     (!r. r IN real_interval[min (&0) a,max (&0) a]
          ==> ((\r'. f((y + r % e) + r' % e)) has_real_derivative g(y + r % e))
              (atreal (&0)) /\
              abs(g(y + r % e) - D) <= B)
     ==> abs(f(y + a % e) - f y - a * D) <= B * abs a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\r. (f:real^N->real)(y + r % e) - r * D`;
                 `\r. (g:real^N->real)(y + r % e) - D`;
                 `real_interval[min (&0) a,max (&0) a]`; `B:real`]
         REAL_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN ANTS_TAC THENL
   [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:real`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC NSR_BRIDGE_LINE_SHIFT THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`\r:real. r`; `&1`; `D:real`; `r:real`]
             HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_LID]];
    DISCH_THEN(MP_TAC o SPECL [`a:real`; `&0`]) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
    REAL_ARITH_TAC]);;

(* Zeroing the last active coordinate of h.                              *)
let NSR_BRIDGE_DROP_LAST = prove
 (`!m (h:real^N).
     SUC m <= dimindex(:N) /\
     (!i. SUC m < i /\ i <= dimindex(:N) ==> h$i = &0)
     ==> (!i. m < i /\ i <= dimindex(:N)
              ==> (h - h$(SUC m) % basis(SUC m))$i = &0) /\
         (!k. 1 <= k /\ k <= m ==> (h - h$(SUC m) % basis(SUC m))$k = h$k) /\
         norm(h - h$(SUC m) % basis(SUC m)) <= &2 * norm h /\
         abs(h$(SUC m)) <= norm h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs((h:real^N)$(SUC m)) <= norm h` ASSUME_TAC THENL
   [REWRITE_TAC[COMPONENT_LE_NORM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `1 <= i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT] THEN
    ASM_CASES_TAC `i = SUC m` THEN ASM_REWRITE_TAC[] THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `k <= dimindex(:N) /\ ~(k = SUC m)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC(NORM_ARITH `norm(c:real^N) <= norm h ==> norm(h - c) <= &2 * norm h`) THEN
    REWRITE_TAC[NORM_MUL] THEN
    SUBGOAL_THEN `norm(basis(SUC m):real^N) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC NORM_BASIS THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_MUL_RID]]);;

(* The telescoping estimate over the first m coordinates, by induction    *)
(* on m (the vector h has zero coordinates beyond m).                    *)
let NSR_BRIDGE_TELESCOPE = prove
 (`!m (f:real^N->real) (d:num->real^N->real) s x.
     m <= dimindex(:N) /\ open s /\ x IN s /\
     (!k y. 1 <= k /\ k <= dimindex(:N) /\ y IN s
            ==> ((\r. f(y + r % basis k)) has_real_derivative d k y) (atreal (&0))) /\
     (!k. 1 <= k /\ k <= dimindex(:N) ==> (d k) real_continuous (at x))
     ==> !e. &0 < e
             ==> ?del. &0 < del /\
                       !h. norm h < del /\
                           (!i. m < i /\ i <= dimindex(:N) ==> h$i = &0)
                           ==> abs(f(x + h) - f x - sum(1..m) (\k. h$k * d k x))
                               <= e * norm h`,
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
    X_GEN_TAC `h:real^N` THEN STRIP_TAC THEN
    SUBGOAL_THEN `h:real^N = vec 0` SUBST1_TAC THENL
     [REWRITE_TAC[CART_EQ; VEC_COMPONENT] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      SIMP_TAC[VECTOR_ADD_RID; SUM_TRIV_NUMSEG; ARITH; NORM_0] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:real^N->real`; `d:num->real^N->real`;
                       `s:real^N->bool`; `x:real^N`] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:real^N->real`; `d:num->real^N->real`;
                                `s:real^N->bool`; `x:real^N`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &4`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
  SUBGOAL_THEN `(d:num->real^N->real) (SUC m) real_continuous (at x)` MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; continuous_at; o_THM; DIST_LIFT] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cont"))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:real^N` o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d3:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (d1 / &2) (min d2 d3 / &3)` THEN
  CONJ_TAC THENL [REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `h:real^N` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `h:real^N`] NSR_BRIDGE_DROP_LAST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abs((f:real^N->real)(x + (h - h$(SUC m) % basis(SUC m))) - f x -
        sum(1..m) (\k. h$k * (d:num->real^N->real) k x))
    <= e / &2 * norm(h:real^N)`
  ASSUME_TAC THENL
   [REMOVE_THEN "ih" (MP_TAC o SPEC `h - (h:real^N)$(SUC m) % basis(SUC m)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `sum(1..m) (\k. (h - (h:real^N)$(SUC m) % basis(SUC m))$k *
                     (d:num->real^N->real) k x) =
      sum(1..m) (\k. h$k * d k x)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC(REAL_ARITH `x <= e / &4 * (&2 * n) ==> x <= e / &2 * n`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs((f:real^N->real)(x + h) - f(x + (h - h$(SUC m) % basis(SUC m))) -
        h$(SUC m) * (d:num->real^N->real) (SUC m) x)
    <= e / &2 * abs((h:real^N)$(SUC m))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `x + h:real^N = (x + (h - h$(SUC m) % basis(SUC m))) +
                                  h$(SUC m) % basis(SUC m)`
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o LAND_CONV o RAND_CONV) [th])
    THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NSR_BRIDGE_SEGMENT_BOUND THEN
    EXISTS_TAC `(d:num->real^N->real) (SUC m)` THEN
    X_GEN_TAC `r:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `norm(((x + (h - (h:real^N)$(SUC m) % basis(SUC m))) + r % basis(SUC m)) - x)
      < min d2 d3`
    ASSUME_TAC THENL
     [REWRITE_TAC[VECTOR_ARITH `((x + y) + z) - x:real^N = y + z`] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `norm(h - (h:real^N)$(SUC m) % basis(SUC m)) + abs r` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(NORM_ARITH `norm(b:real^N) <= c ==> norm(a + b) <= norm a + c`) THEN
        REWRITE_TAC[NORM_MUL] THEN
        SUBGOAL_THEN `norm(basis(SUC m):real^N) = &1` SUBST1_TAC THENL
         [MATCH_MP_TAC NORM_BASIS THEN ASM_ARITH_TAC; ALL_TAC] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `abs r <= abs((h:real^N)$(SUC m))` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [ARITH_TAC; ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[IN_BALL; dist] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN USE_THEN "cont" MATCH_MP_TAC THEN
    REWRITE_TAC[dist] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `e / &2 * abs((h:real^N)$(SUC m)) <= e / &2 * norm h` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC m`] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!a e2. abs(a - b - c) <= e / &2 * n /\ abs(fh - a - hd) <= e2 /\ e2 <= e / &2 * n
         ==> abs(fh - b - (c + hd)) <= e * n`) THEN
  EXISTS_TAC `(f:real^N->real)(x + (h - h$(SUC m) % basis(SUC m)))` THEN
  EXISTS_TAC `e / &2 * abs((h:real^N)$(SUC m))` THEN
  ASM_REWRITE_TAC[]);;

(* B1.                                                                    *)
let NSR_C1_FROM_PARTIALS = prove
 (`!(f:real^N->real) (d:num->real^N->real) s.
     open s /\
     (!k x. 1 <= k /\ k <= dimindex(:N) /\ x IN s
            ==> ((\r. f(x + r % basis k)) has_real_derivative d k x) (atreal (&0))) /\
     (!k x. 1 <= k /\ k <= dimindex(:N) /\ x IN s ==> (d k) real_continuous (at x))
     ==> !x. x IN s
             ==> ((\y. lift(f y)) has_derivative
                  (\h. lift(sum(1..dimindex(:N)) (\k. h$k * d k x)))) (at x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN
  REWRITE_TAC[HAS_DERIVATIVE_AT_ALT] THEN CONJ_TAC THENL
   [REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB; SUM_ADD_NUMSEG; GSYM REAL_MUL_ASSOC; SUM_LMUL;
                LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`dimindex(:N)`; `f:real^N->real`; `d:num->real^N->real`;
                 `s:real^N->bool`; `x:real^N`] NSR_BRIDGE_TELESCOPE) THEN
  ASM_SIMP_TAC[LE_REFL] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `del:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^N` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y - x:real^N`) THEN
  ASM_REWRITE_TAC[VECTOR_ARITH `x + (y - x):real^N = y`] THEN
  ANTS_TAC THENL [REPEAT STRIP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM LIFT_SUB; NORM_LIFT]);;

(* ========================================================================= *)
(* Fragment f1: B2, every time slice of a function that is C-infinity up to *)
(* the closed slab is smooth_map_on the whole space, and its iterated       *)
(* partial derivatives along spatial coordinates are the classical ones    *)
(* (NSR_SLICE_SMOOTH), with the vector field version (NSR_SLICE_SMOOTH_FIELD). *)
(* ========================================================================= *)

let NSR_BRIDGE_ALL_SPATIAL = prove
 (`!l. ALL (\k. 1 <= k /\ k <= 3) l ==> ALL (\k. k <= 3) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN ASM_MESON_TAC[]);;

let NSR_BRIDGE_SLICE_HAS_DERIVATIVE = prove
 (`!tmax (g:real^3->real->real) t l x.
     (!m. ns_regular_upto m tmax g) /\ &0 <= t /\ t <= tmax /\ ALL (\k. k <= 3) l
     ==> ((\y. lift(ns_iter_partial l g y t)) has_derivative
          (\h. lift(sum(1..3) (\k. h$k * ns_iter_partial (CONS k l) g x t)))) (at x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:real^3. ns_iter_partial l (g:real^3->real->real) y t`;
                 `\k (y:real^3). ns_iter_partial (CONS k l) (g:real^3->real->real) y t`;
                 `(:real^3)`] NSR_C1_FROM_PARTIALS) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; DIMINDEX_3] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`k:num`; `y:real^3`] THEN STRIP_TAC THENL
     [REWRITE_TAC[ns_iter_partial] THEN
      MP_TAC(ISPECL [`SUC(LENGTH(l:num list))`; `tmax:real`; `g:real^3->real->real`;
                     `l:num list`; `k:num`; `y:real^3`; `t:real`] NSPU_SPACE_PARTIAL) THEN
      ASM_REWRITE_TAC[LT];
      MP_TAC(ISPECL [`SUC(LENGTH(l:num list))`; `tmax:real`; `g:real^3->real->real`;
                     `CONS (k:num) l`; `t:real`] NSPU_REGULAR_CONT_AT_TIME) THEN
      ASM_REWRITE_TAC[ALL; LENGTH; LE_REFL] THEN SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `x:real^3`) THEN REWRITE_TAC[]]);;

let NSR_BRIDGE_SLICE_CD = prove
 (`!tmax (g:real^3->real->real) t.
     (!m. ns_regular_upto m tmax g) /\ &0 <= t /\ t <= tmax
     ==> !n l. ALL (\k. k <= 3) l
               ==> continuously_differentiable n (:real^3)
                     (\y. lift(ns_iter_partial l g y t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_0] THEN
    MATCH_MP_TAC NSPU_RCONT_CONTINUOUS_ON THEN
    MATCH_MP_TAC NSPU_REGULAR_CONT_AT_TIME THEN
    MAP_EVERY EXISTS_TAC [`LENGTH(l:num list)`; `tmax:real`] THEN
    ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_UNIV] THEN
  EXISTS_TAC `\x (h:real^3). lift(sum(1..3) (\k. h$k *
                ns_iter_partial (CONS k l) (g:real^3->real->real) x t))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^3` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NSR_BRIDGE_SLICE_HAS_DERIVATIVE THEN
    EXISTS_TAC `tmax:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `h:real^3` THEN REWRITE_TAC[SUM_3; LIFT_ADD; LIFT_CMUL] THEN
  REPEAT(MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_ADD_OPEN THEN
         REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC) THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_CMUL_OPEN THEN REWRITE_TAC[OPEN_UNIV] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ALL] THEN ARITH_TAC);;

let NSR_BRIDGE_SLICE_ITER = prove
 (`!tmax (g:real^3->real->real) t.
     (!m. ns_regular_upto m tmax g) /\ &0 <= t /\ t <= tmax
     ==> !l. ALL (\k. 1 <= k /\ k <= 3) l
             ==> iterated_partial l (\x. lift(g x t)) =
                 (\x. lift(ns_iter_partial l g x t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[iterated_partial; ns_iter_partial]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num list`] THEN
  REWRITE_TAC[ALL] THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `iterated_partial l (\x. lift((g:real^3->real->real) x t)) =
                (\x. lift(ns_iter_partial l g x t))` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[iterated_partial; FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
  MP_TAC(ISPECL [`tmax:real`; `g:real^3->real->real`; `t:real`; `l:num list`;
                 `x:real^3`] NSR_BRIDGE_SLICE_HAS_DERIVATIVE) THEN
  ASM_SIMP_TAC[NSR_BRIDGE_ALL_SPATIAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE th]) THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[SUM_3; BASIS_COMPONENT; DIMINDEX_3; ARITH; ns_iter_partial] THEN
  REAL_ARITH_TAC);;

let NSR_SLICE_SMOOTH = prove
 (`!tmax (g:real^3->real->real) t.
     (!m. ns_regular_upto m tmax g) /\ &0 <= t /\ t <= tmax
     ==> smooth_map_on (:real^3) (\x. lift(g x t)) /\
         !l x. ALL (\k. 1 <= k /\ k <= 3) l
               ==> iterated_partial l (\x. lift(g x t)) x = lift(ns_iter_partial l g x t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[smooth_map_on] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`tmax:real`; `g:real^3->real->real`; `t:real`]
           NSR_BRIDGE_SLICE_CD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`n:num`; `[]:num list`]) THEN
    REWRITE_TAC[ALL; ns_iter_partial];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`tmax:real`; `g:real^3->real->real`; `t:real`]
           NSR_BRIDGE_SLICE_ITER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let NSR_BRIDGE_SMOOTH_COMPONENTS = prove
 (`!(v:real^3->real^3).
     (!i. 1 <= i /\ i <= 3 ==> smooth_map_on (:real^3) (\x. lift(v x$i)))
     ==> smooth_map_on (:real^3) v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(v:real^3->real^3) =
                (\x. vsum(1..3) (\i. drop(lift(v x$i)) % basis i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP] THEN X_GEN_TAC `x:real^3` THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM BASIS_EXPANSION] THEN REWRITE_TAC[DIMINDEX_3];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(:real^3)`;
                 `\(i:num) (x:real^3). drop(lift((v:real^3->real^3) x$i)) % (basis i:real^3)`;
                 `1..3`] SMOOTH_MAP_ON_VSUM_OPEN) THEN
  REWRITE_TAC[OPEN_UNIV; FINITE_NUMSEG; IN_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^3)`; `\x. lift((v:real^3->real^3) x$i)`;
                 `\x:real^3. (basis i:real^3)`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  ASM_SIMP_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST]);;

let NSR_SLICE_SMOOTH_FIELD = prove
 (`!tmax (u:real^3->real->real^3) t.
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u x t$i)) /\
     &0 <= t /\ t <= tmax
     ==> smooth_map_on (:real^3) (\x. u x t) /\
         (!j i x. 1 <= j /\ j <= 3 /\ 1 <= i /\ i <= 3
                  ==> partial_derivative j (\x. u x t) x$i =
                      ns_partial j (\x t. u x t$i) x t) /\
         (!j k i x. 1 <= j /\ j <= 3 /\ 1 <= k /\ k <= 3 /\ 1 <= i /\ i <= 3
                    ==> partial_derivative k (partial_derivative j (\x. u x t)) x$i =
                        ns_partial k (ns_partial j (\x t. u x t$i)) x t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> smooth_map_on (:real^3) (\x. lift((u:real^3->real->real^3) x t$i)) /\
            !l x. ALL (\k. 1 <= k /\ k <= 3) l
                  ==> iterated_partial l (\x. lift(u x t$i)) x =
                      lift(ns_iter_partial l (\x t. u x t$i) x t)`
  (LABEL_TAC "comp") THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`tmax:real`;
                             `\x:real^3 t:real. (u:real^3->real->real^3) x t$i`;
                             `t:real`] NSR_SLICE_SMOOTH)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\x. (u:real^3->real->real^3) x t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_BRIDGE_SMOOTH_COMPONENTS THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j i x. 1 <= j /\ j <= 3 /\ 1 <= i /\ i <= 3
            ==> partial_derivative j (\x. (u:real^3->real->real^3) x t) x$i =
                ns_partial j (\x t. u x t$i) x t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`j:num`; `i:num`; `\x. (u:real^3->real->real^3) x t`;
                             `x:real^3`] PARTIAL_DERIVATIVE_COMPONENT)) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o REWRITE_RULE[LIFT_DROP] o AP_TERM `drop`) THEN
    USE_THEN "comp" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`[j:num]`; `x:real^3`] o CONJUNCT2) THEN
    REWRITE_TAC[ALL; iterated_partial; ns_iter_partial] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `i:num`;
                 `partial_derivative j (\x. (u:real^3->real->real^3) x t)`;
                 `x:real^3`] PARTIAL_DERIVATIVE_COMPONENT) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE;
                  OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o REWRITE_RULE[LIFT_DROP] o AP_TERM `drop`) THEN
  SUBGOAL_THEN
   `(\y. lift(partial_derivative j (\x. (u:real^3->real->real^3) x t) y$i)) =
    partial_derivative j (\x. lift(u x t$i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN CONV_TAC SYM_CONV THEN
    MP_TAC(BETA_RULE(ISPECL [`j:num`; `i:num`; `\x. (u:real^3->real->real^3) x t`;
                             `y:real^3`] PARTIAL_DERIVATIVE_COMPONENT)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  USE_THEN "comp" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`[k:num; j]`; `x:real^3`] o CONJUNCT2) THEN
  REWRITE_TAC[ALL; iterated_partial; ns_iter_partial] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_DROP]);;

(* ========================================================================= *)
(* Fragment f2: B3, the time derivative of a pairing of a slab function     *)
(* with a continuous test of bounded support, within [0,tmax] (one-sided   *)
(* at the ends), and the continuity of both pairings in time.              *)
(* ========================================================================= *)

let NSR_BRIDGE_ITER_APPEND = prove
 (`!l l' (g:real^3->real->real).
     ns_iter_partial l (ns_iter_partial l' g) = ns_iter_partial (APPEND l l') g`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ns_iter_partial; APPEND]);;

let NSR_BRIDGE_REGULAR_PARTIAL = prove
 (`!m tmax (g:real^3->real->real) k.
     k <= 3 /\ ns_regular_upto (SUC m) tmax g
     ==> ns_regular_upto m tmax (ns_partial k g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_regular_upto] THEN STRIP_TAC THEN
  X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_iter_partial l (ns_partial k (g:real^3->real->real)) =
                ns_iter_partial (APPEND l [k]) g` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM NSR_BRIDGE_ITER_APPEND; ns_iter_partial]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `APPEND l [k:num]`) THEN
  ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let NSR_BRIDGE_PAIRING_BOX = prove
 (`!(h:real^3->real) (phi:real^3->real^1) a b.
     {x | ~(phi x = vec 0)} SUBSET interval[a,b]
     ==> integral (:real^3) (\x. h x % phi x) =
         integral (interval[a,b]) (\x. lift(h x * drop(phi x)))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
  SUBGOAL_THEN `(phi:real^3->real^1) x = vec 0` SUBST1_TAC THENL
   [ASM SET_TAC[]; REWRITE_TAC[VECTOR_MUL_RZERO]]);;

let NSR_BRIDGE_RCONT_DROP = prove
 (`!(phi:real^3->real^1) x. phi continuous_on (:real^3)
                            ==> (\x. drop(phi x)) real_continuous (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1] THEN
  REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
  ASM_MESON_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]);;

let NSR_PAIRING_HAS_DERIV = prove
 (`!tmax (g:real^3->real->real) (phi:real^3->real^1) t.
     (!m. ns_regular_upto m tmax g) /\ phi continuous_on (:real^3) /\
     bounded {x | ~(phi x = vec 0)} /\ &0 <= t /\ t <= tmax
     ==> ((\s. drop(integral (:real^3) (\x. g x s % phi x))) has_real_derivative
          drop(integral (:real^3) (\x. ns_partial 0 g x t % phi x)))
         (atreal t within real_interval[&0,tmax])`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:real^3` (X_CHOOSE_TAC `b:real^3`) o
                MATCH_MP BOUNDED_SUBSET_CLOSED_INTERVAL) THEN
  ASM_SIMP_TAC[NSR_BRIDGE_PAIRING_BOX] THEN
  MP_TAC(ISPECL [`\x s. (g:real^3->real->real) x s * drop((phi:real^3->real^1) x)`;
                 `\x s. ns_partial 0 (g:real^3->real->real) x s *
                        drop((phi:real^3->real^1) x)`;
                 `a:real^3`; `b:real^3`; `&0`; `tmax:real`; `t:real`]
                NSPU_REAL_PARAMETRIC_INTEGRAL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:real^3`; `s:real`] THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_WITHIN THEN
    MATCH_MP_TAC NSPU_TIME_PARTIAL THEN EXISTS_TAC `1` THEN ASM_REWRITE_TAC[ARITH];
    REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                            drop(sndcart z) <= tmax}` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`1`; `tmax:real`; `g:real^3->real->real`; `[0]`]
                      NSPU_REGULAR_CONT) THEN
        ASM_REWRITE_TAC[ALL; LENGTH; ARITH; ns_iter_partial];
        REWRITE_TAC[SUBSET; FORALL_PASTECART; PASTECART_IN_PCROSS; IN_ELIM_THM;
                    SNDCART_PASTECART; IN_INTERVAL_1; LIFT_DROP; DROP_VEC] THEN
        SIMP_TAC[]];
      SUBGOAL_THEN `(\z:real^(3,1)finite_sum. (phi:real^3->real^1)(fstcart z)) =
                    phi o fstcart` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART] THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN MATCH_MP_TAC NSPU_RCONT_INTEGRABLE THEN
    X_GEN_TAC `x:real^3` THEN
    MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN ASM_SIMP_TAC[NSR_BRIDGE_RCONT_DROP] THEN
    MP_TAC(ISPECL [`0`; `tmax:real`; `g:real^3->real->real`; `[]:num list`;
                   `s:real`] NSPU_REGULAR_CONT_AT_TIME) THEN
    ASM_REWRITE_TAC[ALL; LENGTH; LE_REFL; ns_iter_partial] THEN SIMP_TAC[]]);;

let NSR_PAIRING_CONTINUOUS = prove
 (`!tmax (g:real^3->real->real) (phi:real^3->real^1).
     (!m. ns_regular_upto m tmax g) /\ phi continuous_on (:real^3) /\
     bounded {x | ~(phi x = vec 0)}
     ==> (\s. drop(integral (:real^3) (\x. g x s % phi x)))
           real_continuous_on real_interval[&0,tmax] /\
         (\s. drop(integral (:real^3) (\x. ns_partial 0 g x s % phi x)))
           real_continuous_on real_interval[&0,tmax]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!h:real^3->real->real.
      (!m. ns_regular_upto m tmax h)
      ==> (\s. drop(integral (:real^3) (\x. h x s % (phi:real^3->real^1) x)))
            real_continuous_on real_interval[&0,tmax]`
  (fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
    X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_WITHINREAL THEN
    EXISTS_TAC `drop(integral (:real^3)
                  (\x. ns_partial 0 (h:real^3->real->real) x s %
                       (phi:real^3->real^1) x))` THEN
    MATCH_MP_TAC NSR_PAIRING_HAS_DERIV THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ETA_AX] THEN GEN_TAC THEN MATCH_MP_TAC NSR_BRIDGE_REGULAR_PARTIAL THEN
    ASM_REWRITE_TAC[LE_0]]);;

(* ========================================================================= *)
(* Fragment f3: B4, the standing bounds of the proof                         *)
(* (NSR_COMPACT_FIELD_BOUNDS for the compactly supported reference field,  *)
(* NSR_L2_BOUNDS for the difference and the tensor), and B5, the           *)
(* difference equation (E1) at every slab point (NSR_DIFFERENCE_EQUATION). *)
(* ========================================================================= *)

(* A classical spatial partial vanishes where the function vanishes on a   *)
(* neighbourhood of the point.                                             *)
let NSR_BRIDGE_PARTIAL_LOCAL_ZERO = prove
 (`!(g:real^3->real->real) m tmax j x t r.
     ns_regular_upto m tmax g /\ 0 < m /\ 1 <= j /\ j <= 3 /\
     &0 <= t /\ t <= tmax /\ &0 < r /\
     (!y. norm(y - x) < r ==> g y t = &0)
     ==> ns_partial j g x t = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `tmax:real`; `g:real^3->real->real`; `[]:num list`;
                 `j:num`; `x:real^3`; `t:real`] NSPU_SPACE_PARTIAL) THEN
  ASM_REWRITE_TAC[ALL; LENGTH; ns_iter_partial] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\s. (g:real^3->real->real) (x + s % basis j) t`; `&0`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\s:real. &0`; `r:real`] THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[VECTOR_ARITH `(x + y) - x:real^3 = y`; NORM_MUL] THEN
  SUBGOAL_THEN `norm(basis j:real^3) = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC NORM_BASIS THEN ASM_REWRITE_TAC[DIMINDEX_3]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* Bounds of the components and of the first spatial partials of a field  *)
(* on a closed ball times [0,tmax], by compactness.                      *)
let NSR_BRIDGE_SLAB_BOUND = prove
 (`!tmax (u:real^3->real->real^3) R.
     (!i. 1 <= i /\ i <= 3 ==> ns_regular_upto 2 tmax (\x t. u x t$i))
     ==> ?U G. !x t. norm x <= R /\ &0 <= t /\ t <= tmax
                     ==> sum(1..3) (\i. abs(u x t$i)) <= U /\
                         sum(1..3) (\i. sum(1..3)
                           (\j. abs(ns_partial j (\x t. u x t$i) x t))) <= G`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `C = cball(vec 0:real^3,R) PCROSS interval[lift(&0),lift tmax]` THEN
  SUBGOAL_THEN `C SUBSET {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                                   drop(sndcart z) <= tmax}`
  ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN
    REWRITE_TAC[SUBSET; FORALL_PASTECART; PASTECART_IN_PCROSS; IN_ELIM_THM;
                SNDCART_PASTECART; IN_INTERVAL_1; LIFT_DROP] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `compact(C:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL; COMPACT_CBALL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i z. 1 <= i /\ i <= 3 /\ z IN C
          ==> (\z. (u:real^3->real->real^3) (fstcart z) (drop(sndcart z))$i)
              real_continuous (at z within C)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
      [`\x:real^3 t:real. (u:real^3->real->real^3) x t$i`;
       `tmax:real`; `C:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`]
      NSPU_STRIP_CONT_WITHIN)) THEN
    MP_TAC(BETA_RULE(ISPECL [`2`; `tmax:real`;
      `\x:real^3 t:real. (u:real^3->real->real^3) x t$i`; `[]:num list`]
      NSPU_REGULAR_CONT)) THEN
    ASM_SIMP_TAC[ns_iter_partial; ALL; LENGTH; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j z. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ z IN C
            ==> (\z. ns_partial j (\x t. (u:real^3->real->real^3) x t$i)
                       (fstcart z) (drop(sndcart z)))
                real_continuous (at z within C)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
      [`ns_partial j (\x:real^3 t:real. (u:real^3->real->real^3) x t$i)`;
       `tmax:real`; `C:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`]
      NSPU_STRIP_CONT_WITHIN) THEN
    MP_TAC(ISPECL [`2`; `tmax:real`;
      `\x:real^3 t:real. (u:real^3->real->real^3) x t$i`; `[j]:num list`]
      NSPU_REGULAR_CONT) THEN
    ASM_SIMP_TAC[ns_iter_partial; ALL; LENGTH; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. sum(1..3) (\i. abs((u:real^3->real->real^3) (fstcart z)
                                (drop(sndcart z))$i))`;
    `C:real^(3,1)finite_sum->bool`] NSPU_COMPACT_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[SUM_3] THEN NSPU_RCONT_SIMP_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:real` (LABEL_TAC "U")) THEN
  MP_TAC(ISPECL
   [`\z. sum(1..3) (\i. sum(1..3) (\j. abs(ns_partial j
          (\x t. (u:real^3->real->real^3) x t$i) (fstcart z) (drop(sndcart z)))))`;
    `C:real^(3,1)finite_sum->bool`] NSPU_COMPACT_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[SUM_3] THEN NSPU_RCONT_SIMP_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:real` (LABEL_TAC "G")) THEN
  MAP_EVERY EXISTS_TAC [`U:real`; `G:real`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `pastecart (x:real^3) (lift t) IN C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN
    REWRITE_TAC[PASTECART_IN_PCROSS; IN_CBALL_0; IN_INTERVAL_1; LIFT_DROP] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "U" (MP_TAC o SPEC `pastecart (x:real^3) (lift t)`);
    REMOVE_THEN "G" (MP_TAC o SPEC `pastecart (x:real^3) (lift t)`)] THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]);;

(* Far from the support the field and its first spatial partials vanish.  *)
let NSR_BRIDGE_FAR_ZERO = prove
 (`!tmax (u:real^3->real->real^3) K B.
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u x t$i)) /\
     (!x t. &0 <= t /\ t <= tmax /\ ~(x IN K) ==> u x t = vec 0) /\
     (!x. x IN K ==> norm x <= B)
     ==> !x t. &0 <= t /\ t <= tmax /\ B + &1 <= norm x
               ==> u x t = vec 0 /\
                   !i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
                         ==> ns_partial j (\x t. u x t$i) x t = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y:real^3. norm(y - x) < &1 ==> (u:real^3->real->real^3) y t = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real^3`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`x:real^3`; `y:real^3`] NORM_TRIANGLE_SUB) THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_SUB_REFL; NORM_0] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_BRIDGE_PARTIAL_LOCAL_ZERO THEN
  MAP_EVERY EXISTS_TAC [`1`; `tmax:real`; `&1`] THEN
  ASM_SIMP_TAC[ARITH; REAL_LT_01; VEC_COMPONENT]);;

let NSR_COMPACT_FIELD_BOUNDS = prove
 (`!tmax (u:real^3->real->real^3) K.
     compact K /\
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u x t$i)) /\
     (!x t. &0 <= t /\ t <= tmax /\ ~(x IN K) ==> u x t = vec 0)
     ==> ?U G R0. &1 <= R0 /\ (!x. x IN K ==> norm x < R0) /\
                  !x t. &0 <= t /\ t <= tmax
                        ==> norm(u x t) <= U /\
                            sum(1..3) (\i. sum(1..3)
                              (\j. abs(ns_partial j (\x t. u x t$i) x t))) <= G /\
                            (R0 <= norm x
                             ==> u x t = vec 0 /\
                                 !i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
                                       ==> ns_partial j (\x t. u x t$i) x t = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "KB"))) THEN
  MP_TAC(ISPECL [`tmax:real`; `u:real^3->real->real^3`; `K:real^3->bool`; `B:real`]
         NSR_BRIDGE_FAR_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "far") THEN
  MP_TAC(ISPECL [`tmax:real`; `u:real^3->real->real^3`; `B + &1`]
         NSR_BRIDGE_SLAB_BOUND) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:real` (X_CHOOSE_THEN `G:real` (LABEL_TAC "slab"))) THEN
  MAP_EVERY EXISTS_TAC [`max U (&0)`; `max G (&0)`; `B + &1`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    USE_THEN "KB" (MP_TAC o SPEC `x:real^3`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `B + &1 <= norm(x:real^3)` THENL
   [REMOVE_THEN "far" (MP_TAC o SPECL [`x:real^3`; `t:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[NORM_0] THEN
    REWRITE_TAC[SUM_3] THEN ASM_SIMP_TAC[ARITH; REAL_ABS_0] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "slab" (MP_TAC o SPECL [`x:real^3`; `t:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `(u:real^3->real->real^3) x t` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_3] THEN ASM_REAL_ARITH_TAC);;

(* B5.                                                                    *)
let NSR_DIFFERENCE_EQUATION = prove
 (`!nu tmax (f:real^3->real->real^3) (u1:real^3->real->real^3) (p1:real^3->real->real)
      (u2:real^3->real->real^3) (p2:real^3->real->real) x t i.
     ns_equations_upto nu tmax f u1 p1 /\ ns_equations_upto nu tmax f u2 p2 /\
     &0 <= t /\ t <= tmax /\ 1 <= i /\ i <= 3
     ==> (ns_partial 0 (\x t. u2 x t$i) x t - ns_partial 0 (\x t. u1 x t$i) x t) +
         sum(1..3) (\j. u2 x t$j * (ns_partial j (\x t. u2 x t$i) x t -
                                    ns_partial j (\x t. u1 x t$i) x t)) +
         sum(1..3) (\j. (u2 x t$j - u1 x t$j) * ns_partial j (\x t. u1 x t$i) x t) =
         nu * sum(1..3) (\j. ns_partial j (ns_partial j (\x t. u2 x t$i)) x t -
                             ns_partial j (ns_partial j (\x t. u1 x t$i)) x t) -
         (ns_partial i p2 x t - ns_partial i p1 x t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_equations_upto] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1")
    (CONJUNCTS_THEN2 (LABEL_TAC "e2") STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "e1" (MP_TAC o SPECL [`x:real^3`; `t:real`]) THEN
  REMOVE_THEN "e2" (MP_TAC o SPECL [`x:real^3`; `t:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th2 -> DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN
                        ASM_REWRITE_TAC[] THEN MP_TAC th2) THEN
  REWRITE_TAC[SUM_3] THEN REAL_ARITH_TAC);;

let NSR_BRIDGE_PRODUCT_BOUND = prove
 (`!(v:real^3) (w:real^3) i j.
     abs(v$i * v$j - w$i * w$j) <= norm v pow 2 + norm w pow 2`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `abs(x) <= a /\ abs(y) <= b ==> abs(x - y) <= a + b`) THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_POW_2] THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS; COMPONENT_LE_NORM]);;

(* Continuous fields of bounded support are in every lspace of integer    *)
(* order, with explicit integral and norm bounds.                         *)
let NSR_BRIDGE_COMPACT_LSPACE = prove
 (`!(v:real^3->real^3) U a b n.
     v continuous_on (:real^3) /\ (!x. norm(v x) <= U) /\
     (!x. ~(x IN interval[a,b]) ==> v x = vec 0) /\ 1 <= n
     ==> (\x. lift(norm(v x) pow n)) integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(norm(v x) pow n))) <=
         drop(integral (interval[a,b]) (\x. lift(U pow n))) /\
         &0 <= drop(integral (interval[a,b]) (\x. lift(U pow n))) /\
         v IN lspace (:real^3) (&n) /\
         lnorm (:real^3) (&n) v <=
         drop(integral (interval[a,b]) (\x. lift(U pow n))) rpow inv(&n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= U` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm((v:real^3->real^3) (vec 0))` THEN
    ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. (\x. norm((v:real^3->real^3) x) pow n) real_continuous (at x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_POW THEN
    REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
    ASM_MESON_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. norm((v:real^3->real^3) x) pow n`; `a:real^3`; `b:real^3`]
         NSE_INTEGRAL_UNIV_BOX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NORM_0; REAL_POW_ZERO; ARITH_RULE `1 <= n ==> ~(n = 0)`];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `drop(integral (:real^3) (\x. lift(norm((v:real^3->real^3) x) pow n))) <=
    drop(integral (interval[a:real^3,b]) (\x. lift(U pow n)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_DROP_LE THEN
    ASM_SIMP_TAC[NSPU_RCONT_INTEGRABLE; INTEGRABLE_CONST; LIFT_DROP] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= drop(integral (:real^3) (\x. lift(norm((v:real^3->real^3) x) pow n)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    ASM_SIMP_TAC[LIFT_DROP; REAL_POW_LE; NORM_POS_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[REAL_LE_TRANS];
    ASM_SIMP_TAC[lspace; IN_ELIM_THM; CONTINUOUS_IMP_MEASURABLE_ON; RPOW_POW];
    REWRITE_TAC[lnorm; RPOW_POW] THEN MATCH_MP_TAC RPOW_LE2 THEN
    ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS]]);;

let NSR_L2_BOUNDS = prove
 (`!tmax (u1:real^3->real->real^3) (u2:real^3->real->real^3) K M.
     compact K /\
     (!m i. 1 <= i /\ i <= 3
            ==> ns_regular_upto m tmax (\x t. u1 x t$i) /\
                ns_regular_upto m tmax (\x t. u2 x t$i)) /\
     (!x t. &0 <= t /\ t <= tmax /\ ~(x IN K) ==> u1 x t = vec 0) /\
     (!t. &0 <= t /\ t <= tmax
          ==> (\x. lift(norm(u2 x t) pow 2)) integrable_on (:real^3) /\
              drop(integral (:real^3) (\x. lift(norm(u2 x t) pow 2))) <= M)
     ==> ?m G1 U3. &0 <= m /\ &0 <= G1 /\ &0 <= U3 /\
           !t. &0 <= t /\ t <= tmax
               ==> (\x. u2 x t - u1 x t) IN lspace (:real^3) (&2) /\
                   lnorm (:real^3) (&2) (\x. u2 x t - u1 x t) <= m /\
                   (\x. u1 x t) IN lspace (:real^3) (&3) /\
                   lnorm (:real^3) (&3) (\x. u1 x t) <= U3 /\
                   !i j. (\x. lift(u2 x t$i * u2 x t$j - u1 x t$i * u1 x t$j))
                           absolutely_integrable_on (:real^3) /\
                         drop(integral (:real^3)
                           (\x. lift(abs(u2 x t$i * u2 x t$j - u1 x t$i * u1 x t$j))))
                         <= G1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "M")))) THEN
  MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `K:real^3->bool`]
         NSR_COMPACT_FIELD_BOUNDS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:real` (X_CHOOSE_THEN `G:real`
    (X_CHOOSE_THEN `R0:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "u1b")))))) THEN
  MP_TAC(ISPEC `cball(vec 0:real^3,R0)` BOUNDED_SUBSET_CLOSED_INTERVAL) THEN
  REWRITE_TAC[BOUNDED_CBALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real^3` (X_CHOOSE_TAC `b:real^3`)) THEN
  SUBGOAL_THEN
   `!t. &0 <= t /\ t <= tmax
        ==> (\x. (u1:real^3->real->real^3) x t) continuous_on (:real^3) /\
            (\x. (u2:real^3->real->real^3) x t) continuous_on (:real^3) /\
            (!x. norm(u1 x t) <= max U (&0)) /\
            (!x. ~(x IN interval[a,b]) ==> u1 x t = vec 0)`
  (LABEL_TAC "facts") THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `t:real`]
                    NSR_SLICE_SMOOTH_FIELD) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `t:real`]
                    NSR_SLICE_SMOOTH_FIELD) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:real^3` THEN
      USE_THEN "u1b" (MP_TAC o SPECL [`x:real^3`; `t:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REAL_ARITH_TAC;
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      USE_THEN "u1b" (MP_TAC o SPECL [`x:real^3`; `t:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      SUBGOAL_THEN `~((x:real^3) IN cball(vec 0,R0))` MP_TAC THENL
       [ASM SET_TAC[]; REWRITE_TAC[IN_CBALL_0] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `C2 = drop(integral (interval[a:real^3,b]) (\x. lift(max U (&0) pow 2)))` THEN
  ABBREV_TAC `C3 = drop(integral (interval[a:real^3,b]) (\x. lift(max U (&0) pow 3)))` THEN
  SUBGOAL_THEN `&0 <= C2 /\ &0 <= C3` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["C2"; "C3"] THEN CONJ_TAC THEN
    MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    REWRITE_TAC[INTEGRABLE_CONST; LIFT_DROP] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`max M (&0) rpow inv(&2) + C2 rpow inv(&2)`;
                        `max M (&0) + C2`; `C3 rpow inv(&3)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  REMOVE_THEN "facts" (MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (u1:real^3->real->real^3) x t`; `max U (&0)`;
                 `a:real^3`; `b:real^3`; `2`] NSR_BRIDGE_COMPACT_LSPACE) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (u1:real^3->real->real^3) x t`; `max U (&0)`;
                 `a:real^3`; `b:real^3`; `3`] NSR_BRIDGE_COMPACT_LSPACE) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  USE_THEN "M" (MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (u2:real^3->real->real^3) x t) IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[lspace; IN_ELIM_THM; CONTINUOUS_IMP_MEASURABLE_ON; RPOW_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `lnorm (:real^3) (&2) (\x. (u2:real^3->real->real^3) x t) <=
                max M (&0) rpow inv(&2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[lnorm; RPOW_POW] THEN MATCH_MP_TAC RPOW_LE2 THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DROP_POS THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
      SIMP_TAC[REAL_POW_LE; NORM_POS_LE];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LSPACE_SUB THEN ASM_REWRITE_TAC[REAL_POS];
    REWRITE_TAC[VECTOR_SUB] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `lnorm (:real^3) (&2) (\x. (u2:real^3->real->real^3) x t) +
                lnorm (:real^3) (&2) (\x. --((u1:real^3->real->real^3) x t))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LNORM_TRIANGLE THEN ASM_SIMP_TAC[LSPACE_NEG] THEN REAL_ARITH_TAC;
      REWRITE_TAC[LNORM_NEG] THEN ASM_REAL_ARITH_TAC];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  SUBGOAL_THEN
   `(\x. lift((u2:real^3->real->real^3) x t$i * u2 x t$j -
              (u1:real^3->real->real^3) x t$i * u1 x t$j))
    absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `\x. lift(norm((u2:real^3->real->real^3) x t) pow 2) +
                    lift(norm((u1:real^3->real->real^3) x t) pow 2)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
      REWRITE_TAC[LIFT_SUB; LIFT_CMUL] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
      REWRITE_TAC[o_DEF] THEN ASM_SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE];
      MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      REWRITE_TAC[NORM_LIFT; DROP_ADD; LIFT_DROP; NSR_BRIDGE_PRODUCT_BOUND]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^3)
                (\x. lift(norm((u2:real^3->real->real^3) x t) pow 2) +
                     lift(norm((u1:real^3->real->real^3) x t) pow 2)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_LE THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_LIFT_NORM_INTEGRABLE) THEN
      REWRITE_TAC[NORM_LIFT];
      MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[DROP_ADD; LIFT_DROP; NSR_BRIDGE_PRODUCT_BOUND]];
    ASM_SIMP_TAC[INTEGRAL_ADD; DROP_ADD] THEN ASM_REAL_ARITH_TAC]);;

