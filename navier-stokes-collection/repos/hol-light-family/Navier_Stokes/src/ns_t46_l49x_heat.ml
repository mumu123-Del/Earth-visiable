(* ========================================================================= *)
(* Unit ns_t46_l49x_heat: the smooth extension of the heat factor H of       *)
(* Lemma A.6 across Z = 0, NS_T46L49_HEAT_EXT (part of Group X of            *)
(* Lemma 4.9; the rest is in ns_t46_l49x.ml, which loads this file). Used    *)
(* by ns_t46_l49x and ns_t46_l49h (Prop A.7).                                *)
(*                                                                           *)
(* Route: a one-variable Borel lemma (from BOREL_EXTENSION_PARAMETRIC of    *)
(* ns_time_ext with one dummy space variable) gives b with the jets of H at *)
(* 0 (NS_HEAT_H_DERIVATIVES), and the map equal to H for Z >= 0 and to b    *)
(* for Z < 0 has a derivative sequence on the whole line (one-sided         *)
(* derivatives glue at 0), hence is smooth by                                *)
(* TEXT_SMOOTH_REAL_SEQUENCE_UNIV.                                           *)
(* ========================================================================= *)

needs "src/ns_t46_l49_base.ml";;
needs "src/ns_time_ext.ml";;
needs "src/ns_jet_bounds.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* One-sided real limits and derivatives combine over a union of sets.      *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_REALLIM_WITHIN_UNION = prove
 (`!f l a s t. (f ---> l) (atreal a within s) /\ (f ---> l) (atreal a within t)
               ==> (f ---> l) (atreal a within (s UNION t))`,
  REWRITE_TAC[REALLIM_WITHINREAL; IN_UNION] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s") (LABEL_TAC "t")) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "s" (MP_TAC o C MATCH_MP (ASSUME `&0 < e`) o SPEC `e:real`) THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "t" (MP_TAC o C MATCH_MP (ASSUME `&0 < e`) o SPEC `e:real`) THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d1 d2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  ASM_MESON_TAC[]);;

let NS_T46L49X_HAS_REAL_DERIVATIVE_WITHIN_UNION = prove
 (`!f f' a s t. (f has_real_derivative f') (atreal a within s) /\
                (f has_real_derivative f') (atreal a within t)
                ==> (f has_real_derivative f') (atreal a within (s UNION t))`,
  REWRITE_TAC[HAS_REAL_DERIVATIVE_WITHINREAL] THEN
  MESON_TAC[NS_T46L49X_REALLIM_WITHIN_UNION]);;

let NS_T46L49X_GLUE_DERIV_1D = prove
 (`!(f:num->real->real) (g:num->real->real).
     (!n x. &0 <= x
            ==> (f n has_real_derivative f (SUC n) x) (atreal x within {s | &0 <= s})) /\
     (!n x. (g n has_real_derivative g (SUC n) x) (atreal x)) /\
     (!n. f n (&0) = g n (&0))
     ==> !n x. ((\t. if &0 <= t then f n t else g n t) has_real_derivative
                (if &0 <= x then f (SUC n) x else g (SUC n) x)) (atreal x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f") (CONJUNCTS_THEN2 (LABEL_TAC "g") (LABEL_TAC "0"))) THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:real`] THEN
  ASM_CASES_TAC `&0 < x` THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`(f:num->real->real) n`; `x:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= y` (fun th -> REWRITE_TAC[th]) THEN ASM_REAL_ARITH_TAC;
      MP_TAC(ISPECL [`(f:num->real->real) n`; `(f:num->real->real) (SUC n) x`;
                     `x:real`; `{s:real | s > &0}`] HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; REAL_OPEN_HALFSPACE_GT; real_gt] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
      EXISTS_TAC `{s:real | &0 <= s}` THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; SUBSET; IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_CASES_TAC `x < &0` THENL
   [ASM_SIMP_TAC[REAL_ARITH `x < &0 ==> ~(&0 <= x)`] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`(g:num->real->real) n`; `--x:real`] THEN
    ASM_REWRITE_TAC[REAL_NEG_GT0] THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(&0 <= y)` (fun th -> REWRITE_TAC[th]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x = &0` SUBST_ALL_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_REFL] THEN
  ONCE_REWRITE_TAC[GSYM WITHINREAL_UNIV] THEN
  SUBGOAL_THEN `(:real) = {s | &0 <= s} UNION {s | s <= &0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_UNION; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_HAS_REAL_DERIVATIVE_WITHIN_UNION THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`(f:num->real->real) n`; `&1`] THEN
    REWRITE_TAC[REAL_LT_01; IN_ELIM_THM; REAL_LE_REFL] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "f" MATCH_MP_TAC THEN REWRITE_TAC[REAL_LE_REFL];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`(g:num->real->real) n`; `&1`] THEN
    REWRITE_TAC[REAL_LT_01; IN_ELIM_THM; REAL_LE_REFL] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:real` THEN STRIP_TAC THEN
      ASM_CASES_TAC `y = &0` THENL
       [ASM_REWRITE_TAC[REAL_LE_REFL];
        SUBGOAL_THEN `~(&0 <= y)` (fun th -> REWRITE_TAC[th]) THEN ASM_REAL_ARITH_TAC];
      USE_THEN "0" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      USE_THEN "g" (fun th -> REWRITE_TAC[th])]]);;

(* ------------------------------------------------------------------------- *)
(* The slice t -> G(0, t) of a map on real^(1,1)finite_sum and Borel's      *)
(* lemma in one variable: any sequence c n of prescribed derivatives at 0.  *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49X_PASTECART_BASIS2 = prove
 (`!v:real^1. pastecart (vec 0:real^1) v = drop v % (basis 2:real^(1,1)finite_sum)`,
  GEN_TAC THEN
  SUBGOAL_THEN `basis 2:real^(1,1)finite_sum = pastecart (vec 0) (lift(&1))` SUBST1_TAC THENL
   [MP_TAC(ISPEC `1` (INST_TYPE [`:1`,`:M`; `:1`,`:N`] TEXT_BASIS_HIGH)) THEN
    REWRITE_TAC[DIMINDEX_1; LE_REFL; TEXT_BASIS_1_LIFT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM PASTECART_FST_SND] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM PASTECART_CMUL; VECTOR_MUL_RZERO; PASTECART_INJ] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP; REAL_MUL_RID]]);;

let NS_T46L49X_SLICE2_DERIV = prove
 (`!(G:real^(1,1)finite_sum->real^1) t.
     G differentiable (at (pastecart (vec 0) (lift t)))
     ==> ((\s. drop(G(pastecart (vec 0) (lift s)))) has_real_derivative
          drop(partial_derivative 2 G (pastecart (vec 0) (lift t)))) (atreal t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT] THEN
  SUBGOAL_THEN `lift o (\s. drop((G:real^(1,1)finite_sum->real^1)(pastecart (vec 0) (lift s)))) o drop =
                G o (\v:real^1. pastecart (vec 0:real^1) v)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\v:real^1. pastecart (vec 0:real^1) v`; `G:real^(1,1)finite_sum->real^1`;
                 `\v:real^1. pastecart (vec 0:real^1) v`;
                 `frechet_derivative (G:real^(1,1)finite_sum->real^1) (at (pastecart (vec 0) (lift t)))`;
                 `lift t`] DIFF_CHAIN_AT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_PASTECART_VEC0_R];
      ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `v:real^1` THEN
  SUBGOAL_THEN `pastecart (vec 0:real^1) v = drop v % (basis 2:real^(1,1)finite_sum)`
  SUBST1_TAC THENL [REWRITE_TAC[NS_T46L49X_PASTECART_BASIS2]; ALL_TAC] THEN
  SUBGOAL_THEN `linear(frechet_derivative (G:real^(1,1)finite_sum->real^1) (at (pastecart (vec 0) (lift t))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LINEAR_CMUL] THEN REWRITE_TAC[GSYM partial_derivative] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL] THEN REAL_ARITH_TAC);;

let NS_T46L49X_FILTER_REPLICATE2 = prove
 (`!n. FILTER (\i. ~(i = 2)) (REPLICATE n 2) = [] /\
       LENGTH(FILTER (\i. i = 2) (REPLICATE n 2)) = n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; FILTER; LENGTH]);;

let NS_T46L49X_BOREL_1D = prove
 (`!c:num->real. ?b:num->real->real.
       (!n x. (b n has_real_derivative b (SUC n) x) (atreal x)) /\
       (!n. b n (&0) = c n)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`smooth_bump (&1 / &2) (&1):real^1->real`;
                 `\j:num (x:real^1). (c:num->real) j % lift(smooth_bump (&1 / &2) (&1) x)`;
                 `cball(vec 0:real^1,&1)`; `&0`] BOREL_EXTENSION_PARAMETRIC) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_CBALL] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_BUMP_SMOOTH THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_BUMP_1 THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_BUMP_0 THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN REWRITE_TAC[OPEN_UNIV] THEN
      MATCH_MP_TAC SMOOTH_BUMP_SMOOTH THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      REWRITE_TAC[IN_CBALL_0; REAL_NOT_LE] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `smooth_bump (&1 / &2) (&1) (x:real^1) = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC SMOOTH_BUMP_0 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        ASM_REAL_ARITH_TAC;
        REWRITE_TAC[LIFT_NUM; VECTOR_MUL_RZERO]]];
    ALL_TAC] THEN
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real^(1,1)finite_sum->real^1` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n:num t:real. drop(iterated_partial (REPLICATE n 2) (B:real^(1,1)finite_sum->real^1)
                                (pastecart (vec 0) (lift t)))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `t:real`] THEN
    REWRITE_TAC[REPLICATE; iterated_partial] THEN
    MATCH_MP_TAC NS_T46L49X_SLICE2_DERIV THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^(1,1)finite_sum)` THEN
    ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_MAP_ON_ITERATED_PARTIAL];
    X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`REPLICATE n 2`; `vec 0:real^1`]) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC TEXT_ALL_REPLICATE THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NS_T46L49X_FILTER_REPLICATE2; iterated_partial] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `smooth_bump (&1 / &2) (&1) (vec 0:real^1) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC SMOOTH_BUMP_1 THEN REWRITE_TAC[NORM_0] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      REWRITE_TAC[DROP_CMUL; LIFT_DROP; REAL_MUL_RID]]]);;

(* ------------------------------------------------------------------------- *)
(* NS_T46L49_HEAT_EXT: a smooth extension of the heat factor across Z = 0.   *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49_HEAT_EXT = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> ?Hx:real->real. smooth_map_on (:real^1) (lift o Hx o drop) /\
                           (!Z. &0 <= Z ==> Hx Z = ns_heat_H h Z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_HEAT_H_DERIVATIVES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Hd:num->real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `\n:num. (Hd:num->real->real) n (&0)` NS_T46L49X_BOREL_1D) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Hd:num->real->real`; `b:num->real->real`] NS_T46L49X_GLUE_DERIV_1D) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC `\t:real. if &0 <= t then (Hd:num->real->real) 0 t else (b:num->real->real) 0 t` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `\n:num t:real. if &0 <= t then (Hd:num->real->real) n t
                                 else (b:num->real->real) n t`
            TEXT_SMOOTH_REAL_SEQUENCE_UNIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `0`)] THEN
    REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

